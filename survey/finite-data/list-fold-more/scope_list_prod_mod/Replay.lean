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
s 83
+ 84 2
v n9
* 83 86
s 87
= 85 88
imp 89 10
all 90
imp 91 10
v n10
* 2 88
+ 94 83
= 93 95
imp 96 10
all 97
imp 98 10
imp 99 10
imp 92 100
imp 101 10
* 83 33
s 103
= 85 104
imp 105 10
all 106
imp 107 10
* 2 104
+ 109 83
= 40 110
imp 111 10
all 112
imp 113 10
imp 114 10
imp 108 115
imp 116 10
+ 5 2
s 26
* 119 86
s 120
= 118 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 4
= 93 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
* 119 33
s 135
= 3 136
imp 137 10
all 138
imp 139 10
* 2 136
+ 141 0
= 40 142
imp 143 10
all 144
imp 145 10
imp 146 10
imp 140 147
imp 148 10
= 3 86
imp 150 10
all 151
imp 152 10
v n12
* 1 154
s 155
= 25 156
imp 157 10
all 158
imp 159 10
v n13
* 2 156
+ 162 14
= 161 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 160 168
imp 169 10
* 1 93
s 171
= 32 172
imp 173 10
all 174
imp 175 10
v n11
* 2 172
+ 178 6
= 177 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 176 184
imp 185 10
= 86 82
= 2 6
imp 187 188
+ 83 2
= 190 93
imp 191 10
all 192
imp 193 10
= 32 93
imp 195 10
all 196
imp 197 10
* 93 2
+ 199 6
= 200 14
imp 201 10
all 202
imp 203 10
imp 204 10
imp 198 205
imp 206 10
imp 194 207
imp 208 10
imp 189 209
imp 210 10
* 4 14
s 212
+ 213 2
v n5
s 215
s 216
v n14
* 217 218
s 219
= 214 220
imp 221 10
all 222
imp 223 10
v n15
* 2 220
+ 226 212
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 0 6
s 235
+ 236 2
* 217 154
s 238
= 237 239
imp 240 10
all 241
imp 242 10
* 2 239
+ 244 235
= 161 245
imp 246 10
all 247
imp 248 10
imp 249 10
imp 243 250
imp 251 10
imp 252 10
imp 234 253
imp 254 10
imp 255 10
imp 211 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 186 264
imp 170 265
imp 153 266
all 267
all 268
all 269
= 4 82
= 6 0
imp 271 272
= 190 215
imp 274 10
all 275
imp 276 10
= 25 215
imp 278 10
all 279
imp 280 10
* 215 2
+ 282 14
= 283 4
imp 284 10
all 285
imp 286 10
imp 287 10
imp 281 288
imp 289 10
imp 277 290
imp 291 10
imp 273 292
imp 293 10
= 2 14
imp 271 295
= 32 215
imp 297 10
all 298
imp 299 10
+ 282 6
= 301 0
imp 302 10
all 303
imp 304 10
imp 305 10
imp 300 306
imp 307 10
imp 277 308
imp 309 10
imp 296 310
imp 311 10
= 6 2
imp 312 313
imp 294 314
imp 270 315
imp 149 316
imp 134 317
imp 117 318
imp 102 319
all 320
all 321
all 322
all 323
all 324
all 325
all 326
all 327
all 328
all 329
imp 330 10
imp 81 331
imp 332 10"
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
+ 151 767
+ 353 770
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
* 17 132
+ 1123 767
* 17 117
+ 1125 770
= 1124 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 787 1133
all 1134
all 1135
all 1136
all 1137
+ 117 1086
+ 17 1088
= 1139 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
* 369 117
+ 1148 1086
+ 151 1088
= 1149 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1147 1157
imp 1096 1158
all 1159
all 1160
all 1161
all 1162
all 1163
s 51
+ 1165 1
* 51 524
s 1167
= 1166 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 51
= 695 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
* 51 369
s 1182
= 1166 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 51
= 517 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
* 566 524
s 1197
= 174 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 17
= 695 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
* 566 369
s 1212
= 7 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 5
= 517 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
= 670 524
imp 1227 89
all 1228
imp 1229 89
v n10
* 288 1231
s 1232
= 174 1233
imp 1234 89
all 1235
imp 1236 89
v n11
* 1 1233
+ 1239 17
= 1238 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1237 1245
imp 1246 89
* 288 695
s 1248
= 7 1249
imp 1250 89
all 1251
imp 1252 89
v n9
* 1 1249
+ 1255 5
= 1254 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1253 1261
imp 1262 89
= 524 0
= 1 5
imp 1264 1265
= 221 695
imp 1267 89
all 1268
imp 1269 89
= 7 695
imp 1271 89
all 1272
imp 1273 89
* 695 1
+ 1275 5
= 1276 17
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1270 1283
imp 1284 89
imp 1266 1285
imp 1286 89
s 151
+ 1288 1
s 568
v n12
* 1290 1291
s 1292
= 1289 1293
imp 1294 89
all 1295
imp 1296 89
v n13
* 1 1293
+ 1299 151
= 1298 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1297 1305
imp 1306 89
s 153
+ 1308 1
* 1290 1231
s 1310
= 1309 1311
imp 1312 89
all 1313
imp 1314 89
* 1 1311
+ 1316 153
= 1238 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1315 1322
imp 1323 89
imp 1324 89
imp 1307 1325
imp 1326 89
imp 1327 89
imp 1287 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1263 1336
imp 1247 1337
imp 1230 1338
all 1339
all 1340
all 1341
imp 1342 803
imp 1226 1343
imp 1211 1344
imp 1196 1345
imp 1181 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
all 1353
all 1354
* 51 1254
s 1356
= 1166 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 51
= 1231 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
s 517
* 1371 1254
s 1372
= 567 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 132
= 1231 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
* 1371 524
s 1387
= 670 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 117
= 695 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
= 670 1254
imp 1402 89
all 1403
imp 1404 89
* 288 1291
s 1406
= 174 1407
imp 1408 89
all 1409
imp 1410 89
* 1 1407
+ 1412 17
= 1298 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1411 1418
imp 1419 89
= 7 1233
imp 1421 89
all 1422
imp 1423 89
+ 1239 5
= 1238 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
= 1254 0
imp 1433 1265
= 221 1231
imp 1435 89
all 1436
imp 1437 89
= 7 1231
imp 1439 89
all 1440
imp 1441 89
* 1231 1
+ 1443 5
= 1444 17
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1442 1449
imp 1450 89
imp 1438 1451
imp 1452 89
imp 1434 1453
imp 1454 89
v n14
* 1290 1456
s 1457
= 1289 1458
imp 1459 89
all 1460
imp 1461 89
v n15
* 1 1458
+ 1464 151
= 1463 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1462 1470
imp 1471 89
= 1309 1293
imp 1473 89
all 1474
imp 1475 89
+ 1299 153
= 1298 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1484 89
imp 1472 1485
imp 1486 89
imp 1487 89
imp 1455 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1432 1496
imp 1420 1497
imp 1405 1498
all 1499
all 1500
all 1501
imp 1085 109
imp 1072 1503
imp 1502 1504
imp 1401 1505
imp 1386 1506
imp 1181 1507
imp 1370 1508
all 1509
all 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
all 1518
hyp
mp 721 1520 1520
mp 1519 1521 1520
intro 1522
intro 1523
= 369 0
= 17 132
imp 1525 1526
= 221 517
imp 1528 89
all 1529
imp 1530 89
= 670 517
imp 1532 89
all 1533
imp 1534 89
+ 1088 117
= 1536 369
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 1531 1543
imp 1544 89
imp 1527 1545
imp 1546 89
imp 1525 974
= 7 517
imp 1549 89
all 1550
imp 1551 89
+ 1088 5
= 1553 132
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1531 1560
imp 1561 89
imp 1548 1562
imp 1563 89
* 524 5
+ 517 1565
* 524 1
+ 369 1567
= 1566 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 962
imp 962 1575
imp 1577 89
imp 1576 1578
imp 1579 89
imp 1564 1580
imp 1547 1581
= 517 0
= 5 369
imp 1583 1584
= 221 524
imp 1586 89
all 1587
imp 1588 89
= 174 524
imp 1590 89
all 1591
imp 1592 89
+ 1567 17
= 1594 517
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
imp 1589 1601
imp 1602 89
imp 1585 1603
imp 1604 89
= 1 132
imp 1583 1606
= 7 524
imp 1608 89
all 1609
imp 1610 89
+ 1567 5
= 1612 369
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1589 1619
imp 1620 89
imp 1607 1621
imp 1622 89
* 695 5
+ 524 1624
+ 517 1275
= 1625 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 109
imp 109 1633
imp 1635 89
imp 1634 1636
imp 1637 89
imp 1623 1638
imp 1605 1639
all 1640
= 5 517
imp 1264 1642
= 174 695
imp 1644 89
all 1645
imp 1646 89
+ 1275 17
= 1648 524
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 1270 1655
imp 1656 89
imp 1643 1657
imp 1658 89
imp 1264 1001
= 1276 117
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1274 1665
imp 1666 89
imp 1270 1667
imp 1668 89
imp 1660 1669
imp 1670 89
* 1254 5
+ 695 1672
* 1254 1
+ 132 1674
= 1673 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 109
imp 109 1682
imp 1684 89
imp 1683 1685
imp 1686 89
imp 1671 1687
imp 1659 1688
all 1689
all 1690
= 695 0
imp 1692 1055
= 221 1254
imp 1694 89
all 1695
imp 1696 89
= 174 1254
imp 1698 89
all 1699
imp 1700 89
+ 1674 17
= 1702 132
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1701 1707
imp 1708 89
imp 1697 1709
imp 1710 89
imp 1693 1711
imp 1712 89
imp 1692 1001
= 7 1254
imp 1715 89
all 1716
imp 1717 89
+ 1674 5
= 1719 117
imp 1720 89
all 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 1697 1726
imp 1727 89
imp 1714 1728
imp 1729 89
* 1231 5
+ 369 1731
+ 132 1443
= 1732 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 109
imp 109 1740
imp 1742 89
imp 1741 1743
imp 1744 89
imp 1730 1745
imp 1713 1746
all 1747
all 1748
all 1749
spec 1107 132 1520
spec 1750 117 1751
spec 1691 17 1752
spec 1641 5 1753
spec 1582 1 1754
mp 1072 1755 1520
mp 1085 1756 1520
mp 1097 1520 1520
intro 1758
intro 1759
mp 1100 1757 1760
intro 1761
dne 1762
* 51 1231
s 1764
= 1166 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 51
= 1238 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
* 51 695
s 1779
= 1166 1780
imp 1781 89
all 1782
imp 1783 89
* 1 1780
+ 1785 51
= 1254 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
+ 568 1
s 524
* 1795 1231
s 1796
= 1794 1797
imp 1798 89
all 1799
imp 1800 89
* 1 1797
+ 1802 369
= 1238 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1801 1808
imp 1809 89
* 1795 695
s 1811
= 7 1812
imp 1813 89
all 1814
imp 1815 89
* 1 1812
+ 1817 5
= 1254 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1816 1823
imp 1824 89
= 670 1231
imp 1826 89
all 1827
imp 1828 89
* 288 1298
s 1830
= 174 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 17
= 1456 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
* 288 1238
s 1845
= 7 1846
imp 1847 89
all 1848
imp 1849 89
* 1 1846
+ 1851 5
= 1291 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
= 1231 0
imp 1860 1265
= 221 1238
imp 1862 89
all 1863
imp 1864 89
= 7 1238
imp 1866 89
all 1867
imp 1868 89
* 1238 1
+ 1870 5
= 1871 17
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1869 1876
imp 1877 89
imp 1865 1878
imp 1879 89
imp 1861 1880
imp 1881 89
* 1290 1463
s 1883
= 1289 1884
imp 1885 89
all 1886
imp 1887 89
v n16
* 1 1884
+ 1890 151
= 1889 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1888 1896
imp 1897 89
* 1290 1298
s 1899
= 1309 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 153
= 1456 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 89
imp 1898 1914
imp 1915 89
imp 1916 89
imp 1882 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1859 1925
imp 1844 1926
imp 1829 1927
all 1928
all 1929
all 1930
+ 17 1567
= 1566 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1931 1939
imp 1825 1940
imp 1810 1941
imp 1793 1942
imp 1778 1943
* 51 1238
s 1945
= 1166 1946
imp 1947 89
all 1948
imp 1949 89
* 1 1946
+ 1951 51
= 1291 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1950 1957
imp 1958 89
s 695
* 1960 1238
s 1961
= 174 1962
imp 1963 89
all 1964
imp 1965 89
* 1 1962
+ 1967 17
= 1291 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1966 1973
imp 1974 89
* 1960 1254
s 1976
= 7 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 5
= 1231 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
= 670 1238
imp 1991 89
all 1992
imp 1993 89
* 288 1456
s 1995
= 174 1996
imp 1997 89
all 1998
imp 1999 89
* 1 1996
+ 2001 17
= 1463 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2000 2007
imp 2008 89
= 7 1407
imp 2010 89
all 2011
imp 2012 89
+ 1412 5
= 1298 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
= 1238 0
imp 2022 1265
= 221 1291
imp 2024 89
all 2025
imp 2026 89
= 7 1291
imp 2028 89
all 2029
imp 2030 89
* 1291 1
+ 2032 5
= 2033 17
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2027 2040
imp 2041 89
imp 2023 2042
imp 2043 89
* 1290 1889
s 2045
= 1289 2046
imp 2047 89
all 2048
imp 2049 89
v n17
* 1 2046
+ 2052 151
= 2051 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2050 2058
imp 2059 89
= 1309 1458
imp 2061 89
all 2062
imp 2063 89
+ 1464 153
= 1463 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 2072 89
imp 2060 2073
imp 2074 89
imp 2075 89
imp 2044 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2021 2084
imp 2009 2085
imp 1994 2086
all 2087
all 2088
all 2089
+ 117 1624
+ 17 1275
= 2091 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2090 2099
imp 1990 2100
imp 1975 2101
imp 1370 2102
imp 1959 2103
all 2104
* 51 1291
s 2106
= 1166 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 51
= 1298 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
s 1254
* 2121 1291
s 2122
= 174 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 17
= 1298 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
* 2121 1231
s 2137
= 7 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 5
= 1238 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 670 1291
imp 2152 89
all 2153
imp 2154 89
* 288 1463
s 2156
= 174 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 17
= 1889 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
= 7 1831
imp 2171 89
all 2172
imp 2173 89
+ 1836 5
= 1456 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
* 1290 2051
s 2183
= 1289 2184
imp 2185 89
all 2186
imp 2187 89
v n18
* 1 2184
+ 2190 151
= 2189 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2188 2196
imp 2197 89
= 1309 1884
imp 2199 89
all 2200
imp 2201 89
+ 1890 153
= 1889 2203
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 2202 2208
imp 2209 89
imp 2210 89
imp 2198 2211
imp 2212 89
imp 2213 89
imp 1287 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2182 2222
imp 2170 2223
imp 2155 2224
all 2225
all 2226
all 2227
imp 2228 803
imp 2151 2229
imp 2136 2230
imp 1778 2231
imp 2120 2232
all 2233
all 2234
* 51 1298
s 2236
= 1166 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 51
= 1456 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
* 566 1298
s 2251
= 174 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 17
= 1456 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
* 566 1238
s 2266
= 7 2267
imp 2268 89
all 2269
imp 2270 89
* 1 2267
+ 2272 5
= 1291 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2271 2278
imp 2279 89
* 288 1889
s 2281
= 174 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 17
= 2051 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
= 7 1996
imp 2296 89
all 2297
imp 2298 89
+ 2001 5
= 1463 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2299 2305
imp 2306 89
* 1290 2189
s 2308
= 1289 2309
imp 2310 89
all 2311
imp 2312 89
v n19
* 1 2309
+ 2315 151
= 2314 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2313 2321
imp 2322 89
= 1309 2046
imp 2324 89
all 2325
imp 2326 89
+ 2052 153
= 2051 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 2335 89
imp 2323 2336
imp 2337 89
imp 2338 89
imp 1287 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2307 2347
imp 2295 2348
imp 1230 2349
all 2350
all 2351
all 2352
imp 2353 803
imp 2280 2354
imp 2265 2355
imp 1959 2356
imp 2250 2357
all 2358
all 2359
all 2360
* 51 1456
s 2362
= 1166 2363
imp 2364 89
all 2365
imp 2366 89
* 1 2363
+ 2368 51
= 1463 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2367 2374
imp 2375 89
= 1298 1189
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 1187 2381
imp 2382 89
* 566 1456
s 2384
= 174 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 17
= 1463 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
= 1298 1219
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 1217 2403
imp 2404 89
* 288 2051
s 2406
= 174 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 17
= 2189 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
= 1889 1256
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 1253 2425
imp 2426 89
* 1290 2314
s 2428
= 1289 2429
imp 2430 89
all 2431
imp 2432 89
v n20
* 1 2429
+ 2435 151
= 2434 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2433 2441
imp 2442 89
= 2189 1317
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 1315 2448
imp 2449 89
imp 2450 89
imp 2443 2451
imp 2452 89
imp 2453 89
imp 1287 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2427 2462
imp 2420 2463
imp 1230 2464
all 2465
all 2466
all 2467
imp 2468 803
imp 2405 2469
imp 2398 2470
imp 2383 2471
imp 2376 2472
all 2473
all 2474
all 2475
all 2476
* 51 1463
s 2478
= 1166 2479
imp 2480 89
all 2481
imp 2482 89
* 1 2479
+ 2484 51
= 1889 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2483 2490
imp 2491 89
* 566 1463
s 2493
= 174 2494
imp 2495 89
all 2496
imp 2497 89
* 1 2494
+ 2499 17
= 1889 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2498 2505
imp 2506 89
* 288 2189
s 2508
= 174 2509
imp 2510 89
all 2511
imp 2512 89
* 1 2509
+ 2514 17
= 2314 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
* 1290 2434
s 2523
= 1289 2524
imp 2525 89
all 2526
imp 2527 89
v n21
* 1 2524
+ 2530 151
= 2529 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2528 2536
imp 2537 89
imp 2538 1325
imp 2539 89
imp 2540 89
imp 1287 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1263 2549
imp 2522 2550
imp 1230 2551
all 2552
all 2553
all 2554
imp 2555 803
imp 1226 2556
imp 2507 2557
imp 1196 2558
imp 2492 2559
all 2560
all 2561
all 2562
all 2563
all 2564
= 2051 1174
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 1172 2570
imp 2571 89
= 2051 1204
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 1202 2577
imp 2578 89
= 2434 1240
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 1237 2584
imp 2585 89
v n22
= 2587 1300
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 1297 2592
imp 2593 89
imp 2594 1325
imp 2595 89
imp 2596 89
imp 1287 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 1263 2605
imp 2586 2606
imp 1230 2607
all 2608
all 2609
all 2610
imp 2611 803
imp 1226 2612
imp 2579 2613
imp 1196 2614
imp 2572 2615
all 2616
all 2617
all 2618
all 2619
all 2620
all 2621
spec 1354 1254 1520
spec 2622 695 2623
spec 2565 524 2624
spec 2477 517 2625
spec 2361 369 2626
spec 2235 132 2627
spec 2105 117 2628
spec 1944 17 2629
mp 1370 2630 1520
mp 1181 2631 1520
mp 1386 2632 1520
mp 1401 2633 1520
mp 1502 2634 1520
mp 1096 1763 2635
intro 2636
intro 2637
intro 2638
intro 2639
intro 2640
intro 2641
intro 2642
gen 2643
gen 2644
gen 2645
gen 2646
gen 2647
gen 2648
gen 2649
gen 2650
gen 2651
gen 2652
mp 1519 1524 2653
intro 2654
= 8 369
imp 2656 89
all 2657
imp 2658 89
+ 117 1565
= 2660 1932
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 1263 2667
imp 1247 2668
all 2669
all 2670
imp 2659 2671
all 2672
* 568 695
s 2674
= 670 2675
imp 2676 89
all 2677
imp 2678 89
* 1 2675
+ 2680 117
= 1254 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2679 2686
imp 2687 89
* 568 517
s 2689
= 7 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 5
= 524 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 887
imp 2688 2704
= 174 1373
imp 2706 89
all 2707
imp 2708 89
+ 1378 17
= 1231 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2709 2715
imp 2716 89
= 7 1388
imp 2718 89
all 2719
imp 2720 89
+ 1393 5
= 695 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 1147
imp 2717 2730
all 2731
= 133 132
imp 2733 89
all 2734
imp 2735 89
spec 2672 117 1520
spec 97 117 1520
mp 2736 2737 2738
spec 2732 5 2739
spec 2705 1 2740
mp 1211 2741 1520
mp 1226 2742 1520
intro 2743
s 288
* 2745 1231
s 2746
= 174 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 17
= 1238 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
* 2745 695
s 2761
= 7 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 5
= 1254 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
imp 2775 2667
imp 2760 2776
all 2777
all 2778
imp 955 2779
imp 2672 2780
all 2781
= 2 132
imp 2783 89
all 2784
imp 2785 89
= 174 1357
imp 2787 89
all 2788
imp 2789 89
+ 1362 17
= 1231 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2790 2796
imp 2797 89
= 7 1168
imp 2799 89
all 2800
imp 2801 89
+ 1173 5
= 695 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2802 2808
imp 2809 89
imp 2810 1147
imp 2798 2811
all 2812
all 2813
imp 2786 2814
ind 2672
+ 17 1565
+ 117 1567
= 2817 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
= 670 1765
imp 2826 89
all 2827
imp 2828 89
+ 1770 117
= 1238 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
= 7 1765
imp 2838 89
all 2839
imp 2840 89
+ 1770 5
= 1238 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 962
imp 2837 2850
= 174 1946
imp 2852 89
all 2853
imp 2854 89
+ 1951 17
= 1291 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
= 7 1946
imp 2864 89
all 2865
imp 2866 89
+ 1951 5
= 1291 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2867 2873
imp 2874 89
imp 2875 109
imp 2863 2876
all 2877
imp 2021 109
imp 1420 2879
all 2880
all 2881
= 1456 467
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 465 2887
imp 2888 89
= 1456 622
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 621 2894
imp 2895 89
imp 2896 109
imp 2889 2897
all 2898
all 2899
all 2900
spec 635 1254 1520
spec 2901 695 2902
spec 2882 0 2903
spec 2878 5 2904
spec 2851 51 2905
mp 2798 2906 1520
mp 1370 2907 1520
refl 5
law 2909
subst 1001 5 51 2908 2910
+ 51 1565
= 2912 1932
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 174 1780
imp 2920 89
all 2921
imp 2922 89
+ 1785 17
= 1254 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
= 7 1780
imp 2932 89
all 2933
imp 2934 89
+ 1785 5
= 1254 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2935 2941
imp 2942 89
imp 2943 109
imp 2931 2944
= 7 1357
imp 2946 89
all 2947
imp 2948 89
+ 1362 5
= 1231 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 109
imp 2798 2958
all 2959
imp 1432 109
imp 1247 2961
all 2962
all 2963
= 1291 467
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 465 2969
imp 2970 89
= 1291 622
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 621 2976
imp 2977 89
imp 2978 109
imp 2971 2979
all 2980
all 2981
all 2982
spec 635 524 1520
spec 2983 517 2984
spec 2964 0 2985
spec 2960 1 2986
spec 2945 51 2987
mp 2810 2988 1520
mp 1181 2989 1520
refl 1
law 2991
subst 1265 1 51 2990 2992
= 2817 1932
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
spec 1035 132 1520
spec 3000 51 3001
subst 2919 51 1 2993 3002
subst 2825 51 5 2911 3003
intro 3004
intro 3005
gen 3006
gen 3007
intro 3008
mp 2815 2816 3009
imp 2280 89
all 3011
* 173 1291
s 3013
= 7 3014
imp 3015 89
all 3016
imp 3017 89
* 1 3014
+ 3019 5
= 1298 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3018 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
= 1456 323
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 312 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
all 3040
spec 340 1231 1520
spec 3041 1254 3042
spec 3030 17 3043
+ 132 1624
+ 117 1275
= 3045 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
* 568 1231
s 3054
= 7 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 5
= 1238 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
all 3069
* 173 1238
s 3071
= 7 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 5
= 1291 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 1298 323
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 312 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
all 3098
spec 340 1254 1520
spec 3099 695 3100
spec 3088 117 3101
+ 369 1672
= 3103 1675
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
s 1795
* 3111 1456
s 3112
= 1289 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 151
= 1463 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
* 3111 1291
s 3127
= 1309 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 153
= 1298 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
imp 3141 89
imp 3126 3142
imp 3143 89
imp 3144 89
imp 1455 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
* 568 1291
s 3153
= 174 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 17
= 1298 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
= 1794 1254
imp 3168 89
all 3169
imp 3170 89
+ 1371 1
= 3172 1231
imp 3173 89
all 3174
imp 3175 89
* 1371 1298
s 3177
= 670 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 117
= 1456 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
* 1371 1238
s 3192
= 7 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 5
= 1291 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
* 369 17
s 3207
+ 3208 1
s 1960
* 3210 1463
s 3211
= 3209 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 3207
= 1889 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
* 3210 1298
s 3226
= 1309 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 153
= 1456 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
imp 3240 89
imp 3225 3241
imp 3242 89
imp 3243 89
imp 1882 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3206 3252
imp 3191 3253
imp 3176 3254
+ 1795 1
= 3256 1238
imp 3257 89
all 3258
imp 3259 89
* 1795 1456
s 3261
= 174 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 17
= 1463 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
* 1795 1291
s 3276
= 7 3277
imp 3278 89
all 3279
imp 3280 89
* 1 3277
+ 3282 5
= 1298 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3281 3288
imp 3289 89
s 2121
* 3291 1889
s 3292
= 1289 3293
imp 3294 89
all 3295
imp 3296 89
* 1 3293
+ 3298 151
= 2051 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3297 3304
imp 3305 89
* 3291 1456
s 3307
= 1309 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 153
= 1463 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 3306 3322
imp 3323 89
imp 3324 89
imp 2044 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3290 3333
imp 3275 3334
imp 3260 3335
all 3336
= 1291 0
imp 3338 1265
= 221 1298
imp 3340 89
all 3341
imp 3342 89
= 7 1298
imp 3344 89
all 3345
imp 3346 89
* 1298 1
+ 3348 5
= 3349 17
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3343 3356
imp 3357 89
imp 3339 3358
imp 3359 89
imp 3360 2214
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 2182 3368
imp 2170 3369
imp 2155 3370
all 3371
all 3372
spec 3373 132 1520
spec 3337 5 3374
spec 3255 1 3375
mp 3171 3376 1520
mp 3167 3377 1520
mp 3068 3378 1520
+ 517 1731
+ 369 1443
= 3380 3381
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
* 1238 5
+ 524 3389
+ 517 1870
= 3390 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
* 1291 5
+ 17 3399
+ 524 2032
= 3400 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
= 3172 3113
imp 3409 89
all 3410
imp 3411 89
+ 3118 517
= 1463 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
s 1148
+ 3421 1
= 3422 3212
imp 3423 89
all 3424
imp 3425 89
+ 3217 1148
= 1889 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
= 7 3212
imp 3435 89
all 3436
imp 3437 89
+ 3217 5
= 1889 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
= 151 1
imp 3446 3447
imp 3434 3448
= 174 3293
imp 3450 89
all 3451
imp 3452 89
+ 3298 17
= 2051 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
= 7 3293
imp 3462 89
all 3463
imp 3464 89
+ 3298 5
= 2051 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
imp 3473 109
imp 3461 3474
all 3475
= 7 2407
imp 3477 89
all 3478
imp 3479 89
+ 2412 5
= 2189 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 109
imp 2420 3489
all 3490
all 3491
= 2314 467
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 465 3497
imp 3498 89
= 2314 622
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 621 3504
imp 3505 89
imp 3506 109
imp 3499 3507
all 3508
all 3509
all 3510
spec 635 1456 1520
spec 3511 1298 3512
spec 3492 1371 3513
spec 3476 153 3514
spec 3449 369 3515
mp 3126 3516 1520
mp 3420 3517 1520
* 517 132
+ 3519 3399
+ 17 2032
= 3520 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 1794 3128
imp 3529 89
all 3530
imp 3531 89
+ 3133 369
= 1298 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
= 1289 3227
imp 3541 89
all 3542
imp 3543 89
+ 3232 151
= 1456 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
= 7 3227
imp 3553 89
all 3554
imp 3555 89
+ 3232 5
= 1456 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3556 3562
imp 3563 89
= 153 1
imp 3564 3565
imp 3552 3566
= 174 3308
imp 3568 89
all 3569
imp 3570 89
+ 3313 17
= 1463 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3571 3577
imp 3578 89
= 7 3308
imp 3580 89
all 3581
imp 3582 89
+ 3313 5
= 1463 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
imp 3591 109
imp 3579 3592
all 3593
= 7 2157
imp 3595 89
all 3596
imp 3597 89
+ 2162 5
= 1889 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3598 3604
imp 3605 89
imp 3606 109
imp 2170 3607
all 3608
all 3609
= 2051 467
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 465 3615
imp 3616 89
= 2051 622
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 621 3622
imp 3623 89
imp 3624 109
imp 3617 3625
all 3626
all 3627
all 3628
spec 635 1291 1520
spec 3629 1238 3630
spec 3610 1371 3631
spec 3594 70 3632
spec 3567 132 3633
mp 3141 3634 1520
mp 3540 3635 1520
+ 117 3389
+ 17 1870
= 3637 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
+ 369 3389
+ 132 1870
= 3646 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
+ 517 3399
+ 369 2032
= 3655 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
+ 132 3399
= 3664 3521
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
+ 3207 2032
= 3520 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3671 3679
imp 3663 3680
* 1298 5
+ 524 3682
+ 517 3348
= 3683 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 117 3682
+ 17 3348
= 3692 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
* 524 117
+ 3701 3682
* 517 17
+ 3703 3348
= 3702 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3700 3711
imp 3691 3712
all 3713
* 1456 5
+ 695 3715
* 1456 1
+ 132 3717
= 3716 3718
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
+ 117 3715
+ 17 3717
= 3726 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
* 695 117
+ 3735 3715
+ 151 3717
= 3736 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3734 3744
imp 3725 3745
all 3746
all 3747
* 1463 5
+ 369 3749
* 1463 1
+ 132 3751
= 3750 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
+ 117 3749
+ 17 3751
= 3760 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
+ 1148 3749
+ 151 3751
= 3769 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3768 3777
imp 3759 3778
all 3779
all 3780
all 3781
spec 1163 1254 1520
spec 3782 117 3783
spec 3748 17 3784
spec 3714 5 3785
spec 3681 1 3786
= 670 3277
imp 3788 89
all 3789
imp 3790 89
+ 3282 117
= 1298 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
= 567 3262
imp 3800 89
all 3801
imp 3802 89
+ 3267 132
= 1463 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3803 3809
imp 3810 89
* 1960 1463
s 3812
= 1794 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 369
= 1889 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
* 1960 1298
s 3827
= 7 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 5
= 1456 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
= 3655 3521
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3841 3848
imp 3826 3849
* 2121 1889
s 3851
= 174 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 17
= 2051 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
* 2121 1456
s 3866
= 7 3867
imp 3868 89
all 3869
imp 3870 89
* 1 3867
+ 3872 5
= 1463 3873
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 3700
imp 3865 3881
all 3882
+ 524 1
= 3884 1238
imp 3885 89
all 3886
imp 3887 89
= 3884 1795
imp 3889 89
all 3890
imp 3891 89
+ 695 1
= 3893 1960
imp 3894 89
all 3895
imp 3896 89
+ 1960 1
= 3898 5
imp 3899 89
all 3900
imp 3901 89
= 3893 5
imp 3903 89
all 3904
imp 3905 89
imp 3902 3906
imp 3897 3907
+ 1254 1
= 3909 17
imp 3910 89
all 3911
imp 3912 89
= 3909 5
imp 3914 89
all 3915
imp 3916 89
imp 113 3917
imp 3913 3918
all 3919
spec 130 517 1520
spec 3920 1371 3921
spec 3908 1231 3922
spec 107 517 1520
mp 3892 3923 3924
mp 3260 3925 1520
mp 3888 1520 3926
spec 3883 117 3927
spec 3850 17 3928
mp 3811 3929 1520
mp 3799 3930 1520
mp 3654 3787 3931
+ 17 3389
+ 117 1870
= 3933 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
+ 117 3399
= 3942 3521
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
+ 117 2032
= 3400 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3949 3957
+ 17 3682
+ 117 3348
= 3959 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3700 3967
all 3968
spec 815 1254 1520
spec 3969 1 3970
spec 3958 5 3971
imp 1860 1001
= 1871 117
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 1869 3978
imp 3979 89
imp 1865 3980
imp 3981 89
imp 3973 3982
imp 3983 89
+ 132 2032
= 3400 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3984 3992
imp 909 974
= 1003 132
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 384 3999
imp 4000 89
imp 230 4001
imp 4002 89
imp 3994 4003
imp 4004 89
+ 369 243
= 754 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4005 4013
all 4014
spec 1025 5 1520
spec 4015 1254 4016
spec 3993 1 4017
mp 1455 4018 1520
mp 3941 3972 4019
mp 3645 3932 4020
subst 3528 70 132 3636 4021
subst 3408 153 369 3518 4022
intro 4023
mp 3141 1520 1520
intro 4025
intro 4026
mp 3143 1520 4027
intro 4028
dne 4029
mp 3141 4024 4030
intro 4031
mp 3126 1520 1520
intro 4033
intro 4034
mp 3143 1520 4035
intro 4036
dne 4037
mp 3126 4032 4038
intro 4039
mp 3144 1520 1520
intro 4041
intro 4042
mp 3146 1520 4043
intro 4044
dne 4045
mp 3144 4040 4046
intro 4047
mp 1455 1520 1520
intro 4049
intro 4050
mp 3146 1520 4051
intro 4052
dne 4053
mp 1455 4048 4054
intro 4055
mp 3147 4056 1520
mp 3398 1520 4057
intro 4058
gen 4059
mp 3149 1520 4060
intro 4061
dne 4062
mp 3388 1520 4063
intro 4064
gen 4065
mp 3152 3379 4066
intro 4067
dne 4068
mp 3110 1520 4069
intro 4070
gen 4071
mp 3070 3102 4072
intro 4073
dne 4074
mp 3053 1520 4075
intro 4076
gen 4077
mp 3012 3044 4078
intro 4079
dne 4080
intro 4081
intro 4082
gen 4083
gen 4084
intro 4085
intro 4086
gen 4087
mp 2782 3010 4088
mp 2673 2744 4089
intro 4090
intro 4091
intro 4092
intro 4093
intro 4094
gen 4095
gen 4096
gen 4097
gen 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 1355 2655 4103
intro 4104
+ 946 1086
= 4106 1150
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
+ 946 1088
= 1149 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
+ 3519 1565
* 369 132
+ 4123 1567
= 4122 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
+ 4123 1565
= 4132 1932
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
= 4122 1932
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4139 4146
imp 4131 4147
* 524 369
+ 4149 1624
= 4150 3046
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 4150 2092
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 2099 4164
imp 4157 4165
all 4166
+ 132 1672
+ 117 1674
= 4168 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
+ 117 1672
+ 17 1674
= 4177 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 4168 4178
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4185 4192
imp 4176 4193
all 4194
all 4195
spec 892 132 1520
spec 4196 153 4197
spec 4167 69 4198
spec 4148 70 4199
+ 3703 1565
+ 3207 1567
= 4201 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 1575 4209
= 1625 3046
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
* 524 17
+ 4218 1624
+ 353 1275
= 4219 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4217 4227
all 4228
+ 151 1672
+ 353 1674
= 4230 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4176 4238
all 4239
all 4240
spec 1121 132 1520
spec 4241 117 4242
spec 4229 17 4243
spec 4210 5 4244
mp 1096 4245 1520
mp 4121 4200 4246
+ 132 1565
= 4248 2818
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
+ 1123 1565
+ 1125 1567
= 4256 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4255 4264
+ 369 1624
= 4266 3046
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
* 17 369
+ 4274 1624
+ 1125 1275
= 4275 4276
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4273 4283
all 4284
+ 1123 1672
+ 1125 1674
= 4286 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4176 4294
all 4295
all 4296
spec 1137 132 1520
spec 4297 5 4298
spec 4285 1 4299
spec 4265 17 4300
mp 1147 4301 1520
mp 4113 4247 4302
intro 4303
intro 4304
gen 4305
gen 4306
gen 4307
gen 4308
gen 4309
mp 1164 4105 4310
intro 4311
* 117 369
+ 4313 1086
* 117 132
+ 4315 1088
= 4314 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
* 132 517
+ 4324 1565
* 132 369
+ 4326 1567
= 4325 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
* 517 353
+ 4313 4335
= 4336 4316
imp 4337 89
all 4338
imp 4339 89
spec 4332 69 1520
* 369 69
+ 1123 4342
* 369 70
+ 1125 4344
= 4343 4345
spec 4338 70 1520
= 4336 1
* 17 779
+ 369 3703
* 117 4350
= 4351 1
* 17 780
+ 132 1086
* 117 4354
= 4355 1
* 1 4274
+ 4357 1125
* 517 153
+ 4315 4359
= 1 4360
= 4360 1
+ 1125 4357
+ 4315 1
+ 1 4315
= 4364 4365
spec 15 1125 1520
spec 4366 4357 4367
= 4360 4364
= 4359 1
* 1 17
* 369 4371
* 5 117
* 517 4373
= 4374 1
* 1 3207
* 517 117
* 5 4377
= 4378 59
* 1 517
= 1088 4380
spec 66 369 1520
spec 4381 17 4382
refl 4376
law 4384
subst 4379 3207 4274 4383 4385
* 1 369
* 4387 17
* 5 517
* 4389 1
* 5 1088
= 4390 4391
spec 86 1 1520
spec 85 369 4393
spec 4392 17 4394
* 770 17
* 1086 117
* 1 117
= 4397 4398
spec 4381 1 4382
refl 4396
law 4401
subst 4399 770 4387 4400 4402
= 1 4397
* 1086 1
* 517 59
= 4405 4406
* 1565 1
* 524 59
= 4408 4409
all 4410
spec 86 369 1520
spec 4411 1 4412
spec 4407 17 4413
subst 4404 4396 4372 4414 4402
subst 4375 4396 4388 4403 4415
subst 4375 4388 4376 4395 4416
subst 4375 4376 4357 4386 4417
= 4359 1088
= 243 4398
spec 66 17 1520
spec 4420 1 4421
refl 4344
law 4423
subst 4419 70 4371 4422 4424
subst 4370 4372 4357 4418 4425
refl 4345
law 4427
subst 4369 4344 4357 4426 4428
subst 4362 4363 4358 4368 4429
subst 4361 4345 4358 4430 4428
+ 4387 117
* 17 4432
+ 4389 132
* 117 4434
= 4435 1
* 17 4387
+ 4437 1125
* 117 4389
+ 4439 4315
= 4440 4365
= 4439 1
* 4371 369
* 4373 1
* 5 243
= 4444 4445
spec 85 17 4393
spec 4446 369 4447
* 70 369
* 153 517
= 4450 4380
refl 4449
law 4452
subst 4451 70 4371 4422 4453
= 1 4450
* 153 1
* 117 59
= 4456 4457
* 793 1
* 132 59
= 4459 4460
all 4461
spec 86 17 1520
spec 4462 1 4463
spec 4458 369 4464
subst 4455 4449 4437 4465 4453
subst 4442 4449 4443 4454 4466
subst 4442 4443 4357 4448 4467
refl 4438
law 4469
subst 4441 4437 4357 4468 4470
+ 4389 1
* 117 4472
+ 4439 243
= 4473 4474
* 132 8
+ 793 795
= 4476 4477
all 4478
spec 74 17 1520
spec 4479 4387 4480
spec 4475 117 4481
subst 4436 4438 4358 4471 4482
= 4355 243
= 4354 1
+ 117 4387
+ 1 132
= 133 4487
spec 15 117 1520
spec 4488 4387 4489
= 4354 133
refl 780
law 4492
subst 4491 770 4387 4400 4493
subst 4485 4486 4432 4490 4494
refl 4353
law 4496
subst 4484 780 4432 4495 4497
subst 4356 4433 4358 4483 4498
subst 4356 4358 4345 4431 4499
= 4351 243
refl 4349
law 4502
subst 4501 779 780 1520 4503
subst 4352 4353 4345 4500 4504
* 5 4274
+ 4506 1123
= 1 4351
* 5 369
+ 4509 132
* 17 4510
* 17 517
+ 4512 369
* 117 4513
= 4514 1
* 17 4509
+ 4516 1123
* 117 4512
+ 4518 4313
+ 1 4313
= 4519 4520
= 4518 1
* 5 17
* 4523 369
* 1125 1
* 17 243
= 4525 4526
all 4458
spec 86 5 1520
spec 4528 17 4529
spec 4527 369 4530
* 69 369
* 353 517
= 4533 4380
spec 4420 5 4421
refl 4532
law 4536
subst 4534 69 4523 4535 4537
= 1 4533
* 353 1
* 117 70
= 4540 4541
spec 4462 5 4463
spec 4542 369 4543
subst 4539 4532 4516 4544 4537
subst 4522 4532 4524 4538 4545
subst 4522 4524 4506 4531 4546
refl 4517
law 4548
subst 4521 4516 4506 4547 4549
+ 4512 1
* 117 4551
+ 4518 243
= 4552 4553
spec 4479 4509 4480
spec 4554 132 4555
subst 4515 4517 4507 4550 4556
= 4350 1
+ 132 4509
+ 369 1
+ 1 369
= 4560 4561
spec 15 132 1520
spec 4562 4509 4563
= 4350 4560
spec 4381 5 4382
refl 779
law 4567
subst 4565 767 4509 4566 4568
subst 4558 4559 4510 4564 4569
subst 4501 779 4510 4570 4503
subst 4352 4511 4507 4557 4571
subst 4508 4349 4507 4572 4503
+ 1123 4506
+ 4313 1
= 4575 4520
spec 15 1123 1520
spec 4576 4506 4577
= 4336 4575
= 4335 1
* 369 4523
* 517 1125
= 4582 1
* 5 3207
* 17 4377
= 4585 70
refl 4584
law 4587
subst 4586 3207 4274 4383 4588
* 4509 17
* 4512 1
* 17 1088
= 4591 4592
spec 4528 369 4529
spec 4593 17 4594
* 767 17
* 3703 117
= 4597 4398
refl 4596
law 4599
subst 4598 767 4509 4566 4600
= 1 4597
* 3703 1
* 517 70
= 4603 4604
spec 4411 5 4412
spec 4605 17 4606
subst 4602 4596 4581 4607 4600
subst 4583 4596 4590 4601 4608
subst 4583 4590 4584 4595 4609
subst 4583 4584 4506 4589 4610
= 4335 1088
refl 4342
law 4613
subst 4612 69 4523 4535 4614
subst 4580 4581 4506 4611 4615
refl 4343
law 4617
subst 4579 4342 4506 4616 4618
subst 4348 4574 4507 4578 4619
subst 4348 4507 4349 4573 4620
subst 4348 4349 4345 4505 4621
mp 4346 4347 4622
intro 4623
mp 4340 4341 4624
intro 4625
mp 4334 1520 4626
intro 4627
gen 4628
mp 783 1520 4629
intro 4630
dne 4631
mp 4323 1520 4632
intro 4633
gen 4634
mp 786 1520 4635
intro 4636
dne 4637
intro 4638
gen 4639
gen 4640
gen 4641
gen 4642
mp 1138 4312 4643
intro 4644
+ 1148 4335
= 4646 4114
imp 4647 89
all 4648
imp 4649 89
spec 4129 69 1520
+ 151 4342
+ 353 4344
= 4652 4653
spec 4648 70 1520
= 4646 1
* 779 17
* 4350 117
= 4658 1
* 780 17
* 4354 117
= 4661 1
+ 946 4359
= 1 4663
= 4663 1
+ 1 4359
= 4663 4666
* 1 132
= 795 4668
spec 66 117 1520
spec 4669 17 4670
refl 4653
law 4672
subst 4667 353 1125 4671 4673
subst 4665 4345 4363 4429 4674
subst 4665 4363 4358 4368 4675
subst 4664 4653 4358 4676 4673
* 4432 17
* 4434 117
= 4679 1
+ 4388 353
* 4389 117
+ 4682 946
= 4683 1
+ 4357 353
* 117 517
* 5 4686
+ 4687 946
+ 4687 1
= 4688 4689
refl 4685
law 4691
subst 4690 353 1125 4671 4692
+ 1 946
= 4683 4694
= 4682 1
subst 4696 4376 4357 4386 4395
refl 4681
law 4698
subst 4695 4388 4357 4697 4699
subst 4684 4685 4358 4693 4700
* 4434 1
+ 4390 795
= 4702 4703
* 17 524
+ 4705 5
* 4706 1
* 4705 1
+ 4708 59
= 4707 4709
all 4710
spec 80 4387 1520
spec 4711 117 4712
spec 4704 17 4713
subst 4680 4681 4358 4701 4714
= 4661 4398
refl 4660
law 4717
subst 4716 780 4432 4495 4718
subst 4662 4678 4358 4715 4719
subst 4662 4358 4653 4677 4720
= 4658 4398
refl 4657
law 4723
subst 4722 779 780 1520 4724
subst 4659 4660 4653 4721 4725
= 1 4658
* 4510 17
* 4513 117
= 4729 1
+ 4590 151
* 4512 117
+ 4732 1148
= 4733 1
+ 4506 151
* 17 4686
+ 4736 1148
+ 4736 1
= 4737 4738
= 770 4387
spec 66 132 1520
spec 4740 17 4741
refl 4735
law 4743
subst 4739 151 1123 4742 4744
+ 1 1148
= 4733 4746
= 4732 1
subst 4748 4584 4506 4589 4595
refl 4731
law 4750
subst 4747 4590 4506 4749 4751
subst 4734 4735 4507 4745 4752
* 4513 1
+ 4591 770
= 4754 4755
* 117 524
+ 4757 5
* 4758 1
* 4757 1
+ 4760 59
= 4759 4761
all 4762
spec 80 4509 1520
spec 4763 132 4764
spec 4756 17 4765
subst 4730 4731 4507 4753 4766
subst 4722 779 4510 4570 4724
subst 4659 4728 4507 4767 4768
subst 4727 4657 4507 4769 4724
+ 1 4335
= 4646 4771
refl 4652
law 4773
subst 4772 151 1123 4742 4774
subst 4656 4343 4574 4619 4775
subst 4656 4574 4507 4578 4776
subst 4656 4507 4657 4770 4777
subst 4656 4657 4653 4726 4778
mp 4654 4655 4779
intro 4780
mp 4650 4651 4781
intro 4782
mp 4131 1520 4783
intro 4784
gen 4785
mp 783 1520 4786
intro 4787
dne 4788
mp 4121 1520 4789
intro 4790
gen 4791
mp 786 1520 4792
intro 4793
dne 4794
intro 4795
gen 4796
gen 4797
gen 4798
gen 4799
mp 1122 4645 4800
intro 4801
imp 1054 89
= 4248 1932
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 1552 962
imp 1535 4811
imp 4810 4812
imp 1611 109
imp 1593 4814
imp 2099 4815
all 4816
spec 870 132 1520
spec 4817 5 4818
spec 4813 1 4819
= 1087 1140
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
+ 369 1088
= 1139 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
+ 517 1567
= 4248 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 1939 4810
imp 4843 4844
= 4266 2092
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 2099 4852
imp 4273 4853
all 4854
spec 4196 5 4197
spec 4855 117 4856
spec 4845 1 4857
imp 1525 1606
= 1553 369
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 1552 4864
imp 4865 89
imp 1531 4866
imp 4867 89
imp 4859 4868
imp 4869 89
= 2817 4836
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4870 4877
= 1 369
imp 909 4879
= 1003 517
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 384 4885
imp 4886 89
imp 230 4887
imp 4888 89
imp 4880 4889
imp 4890 89
+ 524 243
= 754 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4891 4899
all 4900
spec 1025 117 1520
spec 4901 132 4902
spec 4878 5 4903
mp 1072 4904 1520
mp 4835 4858 4905
= 4354 1140
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
+ 369 1565
= 4914 1932
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 1939
imp 1575 4922
= 1625 2092
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 2099 4930
imp 4217 4931
all 4932
spec 4196 117 4197
spec 4933 17 4934
spec 4923 1 4935
mp 1096 4936 1520
+ 17 1086
= 4938 1089
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 2667 2825
+ 17 1624
= 4947 3046
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 2099 4954
all 4955
spec 815 132 1520
spec 4956 1 4957
spec 4946 17 4958
= 2817 1568
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 1564 4966
imp 909 1606
= 1003 369
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 384 4973
imp 4974 89
imp 230 4975
imp 4976 89
imp 4968 4977
imp 4978 89
+ 517 243
= 754 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4979 4987
all 4988
spec 1025 17 1520
spec 4989 132 4990
spec 4967 1 4991
mp 1085 4992 1520
mp 4945 4959 4993
mp 4913 4937 4994
mp 4827 4906 4995
mp 1147 4820 4996
mp 1069 1520 1520
intro 4998
intro 4999
mp 1071 1520 5000
intro 5001
dne 5002
= 0 132
imp 5004 89
= 2 369
imp 5006 89
all 5007
imp 5008 89
= 0 1
imp 5010 89
imp 5011 234
imp 102 5012
spec 215 0 1520
spec 5013 132 5014
spec 102 132 1520
mp 5009 5015 5016
refl 0
law 5018
subst 196 0 132 1520 5019
mp 1054 1520 5020
intro 5021
mp 5005 5017 5022
mp 1060 5003 5023
mp 516 1520 1520
intro 5025
intro 5026
mp 1067 5024 5027
intro 5028
dne 5029
mp 516 4997 5030
mp 1082 1520 1520
intro 5032
intro 5033
mp 1084 1520 5034
intro 5035
dne 5036
mp 1060 5037 5023
mp 955 1520 1520
intro 5039
intro 5040
mp 1080 5038 5041
intro 5042
dne 5043
mp 955 5031 5044
mp 109 1520 5045
intro 5046
= 132 1
mp 1073 1520 1520
intro 5049
intro 5050
mp 1084 1520 5051
intro 5052
dne 5053
mp 1054 5054 1520
subst 1265 1 17 5055 2992
+ 369 1037
+ 132 48
= 5057 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
= 117 17
imp 5065 5066
imp 5066 5065
imp 5068 89
imp 5067 5069
+ 517 1037
= 5071 1039
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 5048
imp 5048 5078
imp 5080 89
imp 5079 5081
imp 5082 89
spec 1052 117 1520
spec 5083 17 5084
mp 5067 1520 1520
intro 5086
intro 5087
mp 5070 5085 5088
intro 5089
dne 5090
+ 517 69
+ 369 70
= 5092 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
subst 5100 132 0 1520 1520
mp 5065 5091 5101
subst 5048 17 1 5056 5102
mp 1056 1520 1520
intro 5104
intro 5105
mp 1071 1520 5106
intro 5107
dne 5108
mp 1054 5109 1520
subst 962 117 1 5103 5110
mp 109 1520 5111
intro 5112
mp 4803 5047 5113
intro 5114
dne 5115
intro 5116
mp 1097 1520 5117
= 1139 1089
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
+ 117 1088
= 1087 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
+ 132 1567
= 1566 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
imp 4810 1939
imp 5141 5142
spec 4933 5 4934
spec 5143 17 5144
= 2817 5134
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 4810 5152
spec 4956 5 4957
spec 5153 117 5154
mp 4835 5155 4905
mp 5133 5145 5156
subst 1001 5 1 1520 2910
subst 4966 1 5 5158 4993
mp 5125 5157 5159
intro 5160
mp 1098 5118 5161
intro 5162
intro 5163
intro 5164
gen 5165
gen 5166
gen 5167
gen 5168
gen 5169
mp 1108 4802 5170
intro 5171
* 0 17
+ 132 5173
= 5174 1
= 1038 1
+ 17 0
add0 17
law 5178
= 1038 118
spec 49 1 1520
refl 1039
law 5182
subst 5180 48 0 5181 5183
subst 5176 5177 17 5179 5184
subst 5175 1039 17 5185 1520
= 1 5174
+ 117 0
add0 117
law 5189
= 5174 133
spec 49 5 1520
refl 1038
law 5193
subst 5191 1037 0 5192 5194
subst 5175 5188 117 5190 5195
subst 5187 1038 117 5196 5194
subst 5048 1038 17 5186 5197
mp 5066 1520 5198
intro 5199
gen 5200
mp 1042 1520 5201
intro 5202
dne 5203
mp 37 1520 5204
intro 5205
gen 5206
mp 1045 1520 5207
intro 5208
dne 5209
intro 5210
mp 1047 1520 5211
+ 132 1037
= 5213 1039
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
+ 17 1037
= 5221 1039
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
spec 1035 0 1520
spec 5228 5 5229
subst 5220 5 1 1520 5230
intro 5231
mp 1048 5212 5232
intro 5233
gen 5234
gen 5235
mp 1053 5172 5236
intro 5237
* 17 0
+ 5 5239
+ 5 70
= 5240 5241
imp 5242 89
all 5243
imp 5244 89
spec 1032 0 1520
* 5 0
+ 1 5247
= 5248 5248
spec 5243 0 1520
refl 5248
law 5251
mp 5249 5250 5252
intro 5253
mp 5245 5246 5254
intro 5255
gen 5256
gen 5257
mp 1036 5238 5258
intro 5259
imp 908 196
+ 153 1
= 5262 132
imp 5263 89
imp 914 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 498 5269
imp 5270 89
imp 5261 5271
imp 5272 89
imp 5273 89
all 5274
= 894 369
imp 5276 89
imp 428 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 230 5282
imp 5283 89
imp 932 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
spec 940 17 1520
spec 5289 5 5290
+ 369 795
= 794 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
spec 5297 1 1520
+ 117 5239
= 5241 5301
spec 1017 0 1520
= 754 1
+ 153 17
= 5305 1
* 117 0
+ 132 5307
= 1 5308
= 5308 1
= 5308 133
mul0 17
law 5312
refl 5301
law 5314
subst 5311 5239 0 5313 5315
subst 5310 5188 117 5190 5316
subst 5309 5301 117 5317 5315
imp 908 1055
+ 243 17
= 5320 132
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 865 5325
imp 5326 89
imp 498 5327
imp 5328 89
imp 5319 5329
imp 5330 89
= 117 0
imp 5332 909
= 152 369
imp 5334 89
imp 955 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 364 5340
imp 5341 89
imp 5333 5342
imp 5343 89
imp 5332 1606
+ 795 5
= 5346 369
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 914 5351
imp 5352 89
imp 364 5353
imp 5354 89
imp 5345 5355
imp 5356 89
imp 5357 5263
imp 5344 5358
imp 1054 909
+ 3207 1
= 5361 517
imp 5362 89
imp 1552 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 1060 5368
imp 5369 89
imp 5360 5370
imp 5371 89
imp 1054 4879
= 1074 517
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 955 5378
imp 5379 89
imp 1060 5380
imp 5381 89
imp 5373 5382
imp 5383 89
imp 5384 957
imp 5372 5385
all 5386
= 915 524
imp 5388 89
imp 914 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 498 5394
imp 5395 89
imp 910 5396
imp 5397 89
= 1 517
imp 908 5399
= 976 524
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 428 5405
imp 5406 89
imp 498 5407
imp 5408 89
imp 5400 5409
imp 5410 89
= 894 517
imp 5411 5412
imp 5398 5413
all 5414
all 5415
spec 999 117 1520
spec 5416 17 5417
spec 5387 1 5418
spec 5359 5 5419
mp 5273 5420 1520
mp 5331 5421 1520
subst 5306 117 5301 5318 5422
+ 4371 5
= 1 5305
= 5305 42
refl 1003
law 5427
subst 5426 70 4371 4422 5428
subst 5425 1003 5424 5429 5428
+ 5 4371
= 25 42
spec 15 5 1520
spec 5432 4371 5433
= 754 25
refl 5241
law 5436
subst 5435 70 4371 4422 5437
subst 5304 5431 5424 5434 5438
subst 5304 5424 1003 5430 5439
subst 5304 1003 5301 5423 5440
mp 5302 5303 5441
intro 5442
mp 1019 5300 5443
intro 5444
mp 5299 1520 5445
intro 5446
gen 5447
mp 5275 5291 5448
intro 5449
dne 5450
intro 5451
gen 5452
gen 5453
gen 5454
mp 1026 5260 5455
intro 5456
imp 908 89
imp 5332 908
+ 946 1
= 5460 369
imp 5461 89
imp 955 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 364 5467
imp 5468 89
imp 5459 5469
imp 5470 89
imp 5357 919
imp 5471 5472
imp 364 5473
imp 5384 960
imp 5372 5475
imp 1060 5476
all 5477
imp 5412 89
imp 428 5479
imp 5480 89
imp 5411 5481
imp 5398 5482
imp 498 5483
all 5484
all 5485
spec 993 117 1520
spec 5486 17 5487
spec 5478 5 5488
spec 5474 1 5489
= 0 17
imp 5491 89
= 2 117
imp 5493 89
all 5494
imp 5495 89
spec 5013 17 5014
spec 102 17 1520
mp 5496 5497 5498
subst 196 0 17 1520 5019
mp 908 1520 5500
intro 5501
mp 5492 5499 5502
mp 498 5490 5503
mp 926 5504 1520
mp 987 5505 1520
mp 895 1520 1520
intro 5507
intro 5508
mp 897 5506 5509
intro 5510
dne 5511
mp 895 1520 5512
intro 5513
= 450 1
mp 975 1520 1520
intro 5516
intro 5517
mp 986 1520 5518
intro 5519
dne 5520
mp 908 5521 1520
spec 3 1 1520
= 450 13
= 353 1
= 353 4371
refl 69
law 5527
subst 5526 17 0 1520 5528
subst 5525 1037 0 5192 5529
refl 894
law 5531
subst 5524 69 0 5530 5532
subst 5515 2 1 5523 5533
subst 5515 1 117 5522 5534
mp 895 1520 5535
intro 5536
mp 5458 5514 5537
intro 5538
dne 5539
intro 5540
intro 5541
gen 5542
gen 5543
gen 5544
gen 5545
mp 1000 5457 5546
intro 5547
mp 923 1520 1520
intro 5549
intro 5550
mp 925 1520 5551
intro 5552
dne 5553
mp 498 5554 1520
= 174 132
imp 5556 89
all 5557
imp 5558 89
= 450 132
imp 5560 89
imp 5559 5561
imp 5562 89
+ 795 17
= 5564 369
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5559 5569
imp 5570 89
imp 945 5566
imp 5572 89
+ 4123 1
= 5574 517
imp 5575 89
imp 1552 5576
imp 5577 89
= 117 1
= 5 17
imp 5580 89
imp 5579 5581
+ 946 5
= 5583 369
imp 5584 89
imp 516 5585
imp 5586 89
+ 4123 17
= 5588 517
imp 5589 89
imp 1535 5590
imp 5591 89
+ 767 1
= 5593 517
imp 5594 89
imp 1552 5595
imp 5596 89
= 132 5
imp 5598 963
imp 5599 89
imp 5597 5600
imp 5592 5601
= 567 524
imp 5603 89
all 5604
imp 5605 89
* 517 369
+ 5607 117
= 5608 524
imp 5609 89
imp 5606 5610
imp 5611 89
+ 1086 1
= 5613 524
imp 5614 89
imp 1611 5615
imp 5616 89
= 369 5
imp 5579 89
imp 5618 5619
imp 5620 89
imp 5617 5621
imp 5612 5622
all 5623
= 670 695
imp 5625 89
all 5626
imp 5627 89
* 524 517
+ 5629 17
= 5630 695
imp 5631 89
imp 5628 5632
imp 5633 89
+ 1565 1
= 5635 695
imp 5636 89
imp 1274 5637
imp 5638 89
= 517 5
imp 5640 963
imp 5641 89
imp 5639 5642
imp 5634 5643
all 5644
all 5645
+ 3735 17
= 5647 1254
imp 5648 89
imp 1405 5649
imp 5650 89
+ 1624 1
= 5652 1254
imp 5653 89
imp 1718 5654
imp 5655 89
imp 5656 965
imp 5651 5657
all 5658
all 5659
all 5660
= 947 1231
imp 5662 89
imp 945 5663
imp 5664 89
= 956 1231
imp 5666 89
imp 955 5667
imp 5668 89
imp 5669 965
imp 5665 5670
all 5671
all 5672
all 5673
all 5674
spec 972 369 1520
spec 5675 132 5676
spec 5661 117 5677
spec 5646 5 5678
spec 5624 1 5679
spec 5602 17 5680
mp 5587 5681 1520
mp 5573 5682 1520
mp 5580 1520 1520
intro 5684
intro 5685
mp 5582 5683 5686
intro 5687
dne 5688
subst 5578 5 17 5689 1520
intro 5690
mp 945 1520 1520
mp 5565 5692 1520
intro 5693
mp 5573 5691 5694
mp 951 1520 5695
intro 5696
gen 5697
mp 5567 1520 5698
intro 5699
dne 5700
intro 5701
mp 5568 1520 1520
intro 5703
intro 5704
mp 5570 1520 5705
intro 5706
dne 5707
mp 5568 5702 5708
intro 5709
mp 5559 1520 1520
intro 5711
intro 5712
mp 5570 1520 5713
intro 5714
dne 5715
mp 5559 5710 5716
intro 5717
= 5 132
imp 5332 5719
imp 364 5571
imp 5721 89
imp 5720 5722
mp 5721 1520 1520
intro 5724
intro 5725
mp 5723 1520 5726
intro 5727
dne 5728
mp 364 5729 1520
mp 5571 5718 5730
intro 5731
mp 916 1520 1520
intro 5733
intro 5734
mp 918 1520 5735
intro 5736
dne 5737
mp 916 5732 5738
intro 5739
mp 914 1520 1520
intro 5741
intro 5742
mp 918 1520 5743
intro 5744
dne 5745
mp 914 5740 5746
intro 5747
mp 919 5748 1520
mp 5563 1520 5749
intro 5750
gen 5751
mp 921 5555 5752
intro 5753
dne 5754
intro 5755
intro 5756
intro 5757
gen 5758
gen 5759
gen 5760
gen 5761
mp 994 5548 5762
intro 5763
= 369 198
imp 5765 89
all 5766
spec 342 132 1520
= 221 288
imp 5769 89
all 5770
imp 5771 89
= 221 566
imp 5773 89
all 5774
imp 5775 89
= 567 5
imp 5777 89
all 5778
imp 5779 89
imp 5780 234
imp 5776 5781
imp 113 234
imp 230 5783
all 5784
spec 130 51 1520
spec 5785 173 5786
spec 5782 132 5787
imp 102 225
spec 180 0 1520
spec 5789 17 5790
mp 5496 5791 5498
mp 5772 5788 5792
intro 5692
intro 5794
mp 950 1520 5795
intro 5796
dne 5797
mp 945 5793 5798
mp 1060 5768 5799
= 132 17
imp 961 89
imp 5801 5802
imp 5803 89
= 567 6
imp 5805 89
all 5806
imp 5807 89
* 198 132
+ 5809 117
= 5810 517
imp 5811 89
imp 5808 5812
imp 5813 89
* 198 17
+ 5815 5
= 5816 517
imp 5817 89
imp 178 5818
imp 5819 89
= 118 369
imp 5821 89
all 5822
imp 5823 89
= 4560 117
imp 5825 89
all 5826
imp 5827 89
+ 517 1
= 5829 5
imp 5830 89
all 5831
imp 5832 89
= 8 517
imp 5834 89
all 5835
imp 5836 89
= 369 1
imp 5837 5838
imp 5833 5839
spec 219 132 1520
spec 5840 17 5841
= 670 173
imp 5843 89
all 5844
imp 5845 89
* 6 117
+ 5847 17
= 5848 524
+ 58 132
= 5850 524
imp 5851 368
imp 5849 5852
imp 5846 5853
= 567 288
imp 5855 89
all 5856
imp 5857 89
* 173 5
+ 5859 117
= 5860 695
* 173 1
+ 5862 369
= 5863 695
imp 5864 209
imp 5861 5865
imp 5858 5866
all 5867
= 1794 566
imp 5869 89
all 5870
imp 5871 89
* 288 5
+ 5873 132
= 5874 1254
= 592 1254
imp 5876 209
imp 5875 5877
imp 5872 5878
all 5879
all 5880
= 574 1231
= 577 1231
imp 5883 209
imp 5882 5884
imp 572 5885
all 5886
all 5887
all 5888
= 574 1238
= 577 1238
imp 5891 209
imp 5890 5892
imp 572 5893
all 5894
all 5895
all 5896
all 5897
spec 586 517 1520
spec 5898 1 5899
spec 5889 5 5900
spec 5881 117 5901
spec 5868 17 5902
spec 5854 132 5903
mp 178 5904 1520
mp 5817 5905 1520
mp 5811 5906 1520
mp 5828 5842 5907
= 1794 173
imp 5909 89
all 5910
imp 5911 89
* 6 369
+ 5913 132
= 5914 524
+ 58 17
= 5916 524
imp 5917 5837
imp 5915 5918
imp 5912 5919
= 3172 288
imp 5921 89
all 5922
imp 5923 89
+ 5859 369
= 5925 695
+ 5862 117
= 5927 695
imp 5928 209
imp 5926 5929
imp 5924 5930
all 5931
= 3256 566
imp 5933 89
all 5934
imp 5935 89
+ 5873 517
= 5937 1254
imp 5938 5877
imp 5936 5939
all 5940
all 5941
spec 5889 117 5900
spec 5942 5 5943
spec 5932 132 5944
spec 5920 17 5945
mp 5808 5946 1520
mp 5811 5947 1520
mp 5817 5948 1520
mp 5824 5908 5949
mp 5801 1520 5950
+ 5809 5
= 5810 5952
= 4487 42
imp 5954 5801
= 4561 13
imp 5956 5618
all 5957
spec 46 117 1520
spec 5958 5 5959
spec 5955 5809 5960
= 5914 1
= 524 1
= 5848 5916
refl 132
law 5965
subst 4879 132 17 5950 5966
refl 5816
law 5968
subst 5964 17 132 5967 5969
= 1 5848
subst 5971 5816 517 1520 5969
subst 5963 5816 5952 5970 5972
subst 5962 517 5952 5973 1520
mp 5953 5961 5974
mp 961 5951 5975
intro 5976
intro 5977
mp 5817 1520 1520
intro 5979
intro 5980
mp 5819 1520 5981
intro 5982
dne 5983
mp 5817 5978 5984
intro 5985
mp 178 1520 1520
intro 5987
intro 5988
mp 5819 1520 5989
intro 5990
dne 5991
mp 178 5986 5992
intro 5993
= 670 5
imp 5995 89
all 5996
imp 5997 89
+ 4398 17
= 5999 524
imp 6000 89
imp 5998 6001
imp 6002 89
subst 6003 369 198 1520 1520
mp 5820 5994 6004
intro 6005
mp 5811 1520 1520
intro 6007
intro 6008
mp 5813 1520 6009
intro 6010
dne 6011
mp 5811 6006 6012
intro 6013
mp 5808 1520 1520
intro 6015
intro 6016
mp 5813 1520 6017
intro 6018
dne 6019
mp 5808 6014 6020
intro 6021
= 1794 5
imp 6023 89
all 6024
imp 6025 89
+ 4387 132
= 6027 524
imp 6028 89
imp 6026 6029
imp 6030 89
subst 6031 369 198 1520 1520
mp 5814 6022 6032
mp 5804 1520 6033
intro 6034
gen 6035
mp 5767 5800 6036
intro 6037
dne 6038
intro 6039
intro 6040
gen 6041
gen 6042
gen 6043
gen 6044
gen 6045
gen 6046
mp 973 5764 6047
intro 6048
= 894 132
imp 6050 89
imp 428 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 234 6059
spec 906 5 1520
spec 6060 1 6061
spec 5013 1 5014
spec 102 1 1520
mp 102 6063 6064
subst 196 0 1 1520 5019
mp 196 1520 6066
intro 6067
mp 5011 6065 6068
mp 234 6062 6069
imp 5275 89
imp 5332 196
imp 960 89
all 6073
imp 6074 89
imp 364 6075
imp 6076 89
imp 6072 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
spec 6080 5 1520
imp 919 5471
imp 960 5372
all 6085
imp 5481 5398
all 6087
all 6088
spec 930 117 1520
spec 6089 17 6090
spec 6086 5 6091
spec 6084 1 6092
mp 898 6093 1520
mp 926 6083 6094
intro 6095
mp 6082 1520 6096
intro 6097
gen 6098
mp 900 1520 6099
intro 6100
dne 6101
mp 6071 1520 6102
intro 6103
gen 6104
mp 903 6070 6105
intro 6106
dne 6107
mp 939 1520 6108
intro 6109
= 0 0
imp 196 6111
+ 5247 1
= 6113 17
imp 6114 89
imp 384 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 234 6120
imp 6121 89
imp 6112 6122
imp 6123 89
spec 937 0 1520
intro 5019
mp 6112 1520 6126
imp 234 5011
spec 194 0 1520
spec 6128 1 6129
mp 234 6130 1520
subst 1265 1 0 1520 2992
mp 5010 6131 6132
intro 6133
dne 6134
intro 6135
mp 6121 6127 6136
intro 6137
mp 6124 6125 6138
intro 6139
mp 939 1520 6140
intro 6141
mp 197 6110 6142
intro 6143
dne 6144
gen 6145
gen 6146
mp 941 6049 6147
intro 6148
spec 6128 17 6129
= 221 173
imp 6151 89
all 6152
imp 6153 89
imp 191 234
imp 6154 6155
spec 5785 198 5786
spec 6156 17 6157
spec 5789 1 5790
mp 102 6159 6064
mp 225 6158 6160
mp 428 1520 1520
intro 6162
intro 6163
mp 897 1520 6164
intro 6165
dne 6166
mp 428 6161 6167
mp 498 6150 6168
refl 17
law 6170
subst 974 17 0 1520 6171
mp 5491 6169 6172
intro 6173
dne 6174
intro 6175
mp 910 1520 6176
spec 920 1 1520
mp 898 6178 1520
intro 6179
intro 6180
mp 923 6177 6181
intro 6182
intro 6183
gen 6184
gen 6185
gen 6186
gen 6187
mp 931 6149 6188
intro 6189
spec 342 1 1520
mp 234 6191 1520
imp 5269 89
all 6193
imp 6194 89
imp 5282 89
all 6196
imp 6197 89
subst 1001 5 198 1520 2910
= 7 173
imp 6200 89
all 6201
imp 6202 89
+ 5862 5
= 6204 132
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6203 6209
imp 6210 89
imp 6211 89
all 6212
spec 305 1 1520
spec 304 17 6214
= 7 566
imp 6216 89
all 6217
imp 6218 89
+ 5873 1
= 6220 369
imp 6221 89
imp 6219 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
= 7 568
imp 6231 89
all 6232
imp 6233 89
+ 573 1
= 6235 517
imp 6236 89
imp 6234 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
spec 6243 1 1520
imp 591 6206
imp 6247 89
spec 6225 5 1520
mp 591 1520 1520
mp 6205 6250 1520
intro 6251
mp 6248 6249 6252
intro 6253
mp 6227 6246 6254
intro 6255
mp 6245 1520 6256
intro 6257
gen 6258
mp 6207 1520 6259
intro 6260
dne 6261
intro 6262
mp 6208 1520 1520
intro 6264
intro 6265
mp 6210 1520 6266
intro 6267
dne 6268
mp 6208 6263 6269
intro 6270
mp 6203 1520 1520
intro 6272
intro 6273
mp 6210 1520 6274
intro 6275
dne 6276
mp 6203 6271 6277
intro 6278
mp 6211 6279 1520
mp 6230 1520 6280
intro 6281
gen 6282
mp 6213 6215 6283
intro 6284
dne 6285
subst 6198 198 5 6199 6286
mp 6195 1520 6287
intro 6288
gen 6289
mp 201 6192 6290
intro 6291
dne 6292
intro 6293
gen 6294
gen 6295
mp 907 6190 6296
intro 6297
= 4914 5134
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
+ 369 1275
= 1625 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
+ 517 1674
= 1673 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
* 695 138
+ 524 6321
= 6322 6305
imp 6323 89
all 6324
imp 6325 89
spec 6318 140 1520
* 524 140
+ 517 6328
* 524 25
+ 132 6330
= 6329 6331
spec 6324 25 1520
= 6322 1
+ 517 3701
+ 6335 1565
* 695 132
+ 524 6337
* 695 17
+ 6338 6339
= 6340 1
+ 369 4218
+ 6342 1565
+ 517 3735
+ 6344 6339
= 6345 1
+ 4914 4218
+ 517 6339
+ 6348 3735
= 6349 1
+ 5134 4218
+ 4266 3735
= 6352 1
* 1 524
+ 4705 132
+ 6354 6355
* 695 140
+ 369 6357
= 1 6358
= 6358 1
+ 6354 4705
+ 132 6361
* 5 695
* 117 695
+ 6363 6364
+ 369 6365
= 6366 1
+ 132 4705
+ 6354 6368
+ 369 6364
+ 6363 6370
+ 6363 1
= 6371 6372
spec 4562 4705 4563
refl 6369
law 6375
subst 6373 6368 6355 6374 6376
+ 369 6372
+ 6363 4560
= 6378 6379
+ 517 8
+ 5 5829
= 6381 6382
all 6383
spec 34 132 1520
spec 6384 6354 6385
spec 6380 4705 6386
subst 6367 6369 6356 6377 6387
= 6358 4560
= 6357 1
* 524 42
* 695 852
= 6392 1
+ 1567 4218
+ 1624 3735
= 6395 1
+ 6354 4218
+ 6363 3735
= 6398 6372
* 1 695
= 1275 6400
spec 66 524 1520
spec 6401 17 6402
refl 6397
law 6404
subst 6399 4218 4705 6403 6405
+ 1 3735
= 6395 6407
spec 6401 1 6402
refl 6394
law 6410
subst 6408 1567 6354 6409 6411
subst 6396 6397 6361 6406 6412
* 695 8
+ 1624 1275
= 6414 6415
* 1254 8
+ 1672 1674
= 6417 6418
all 6419
spec 74 524 1520
spec 6420 1 6421
spec 6416 17 6422
subst 6393 6394 6361 6413 6423
= 6357 1275
+ 1 117
= 118 6426
spec 15 17 1520
spec 6427 1 6428
refl 6330
law 6430
subst 6425 25 42 6429 6431
subst 6390 6391 6361 6424 6432
refl 6331
law 6434
subst 6389 6330 6361 6433 6435
subst 6360 6362 6356 6388 6436
subst 6359 6331 6356 6437 6435
+ 6354 132
+ 6439 4705
+ 6363 369
+ 6441 6364
= 6442 1
+ 6441 1
= 6444 6379
* 17 1254
+ 6446 5
+ 6447 1
+ 6446 8
= 6448 6449
all 6450
spec 23 6354 1520
spec 6451 132 6452
spec 6445 4705 6453
subst 6443 6369 6356 6377 6454
+ 6439 4218
+ 6441 3735
= 6457 6444
refl 6456
law 6459
subst 6458 4218 4705 6403 6460
= 6352 6407
= 4266 1
+ 132 6354
spec 4562 6354 4563
= 4266 4560
refl 5134
law 6467
subst 6466 1567 6354 6409 6468
subst 6463 6464 6439 6465 6469
refl 6351
law 6471
subst 6462 5134 6439 6470 6472
subst 6353 6456 6440 6461 6473
subst 6353 6440 6356 6455 6474
subst 6353 6356 6331 6438 6475
= 6349 6407
refl 6347
law 6478
subst 6477 4914 5134 1520 6479
subst 6350 6351 6331 6476 6480
* 5 524
+ 4705 369
+ 6482 6483
= 1 6349
+ 6482 369
+ 6486 4705
* 17 695
+ 6488 517
+ 6489 6364
= 6490 1
+ 369 4705
+ 6482 6492
+ 517 6364
+ 6488 6494
+ 6488 1
= 6495 6496
+ 1 517
= 5829 6498
spec 15 369 1520
spec 6499 4705 6500
refl 6493
law 6502
subst 6497 6492 6483 6501 6503
+ 6489 1
+ 6488 5829
= 6505 6506
* 117 1254
+ 6508 5
+ 6509 1
+ 6508 8
= 6510 6511
all 6512
spec 23 6482 1520
spec 6513 369 6514
spec 6507 4705 6515
subst 6491 6493 6484 6504 6516
+ 6486 4218
+ 6489 3735
= 6519 6505
refl 6518
law 6521
subst 6520 4218 4705 6403 6522
= 6348 1
+ 369 6482
spec 6499 6482 6500
= 6348 5829
spec 6401 5 6402
refl 4914
law 6529
subst 6527 1565 6482 6528 6530
subst 6524 6525 6486 6526 6531
subst 6477 4914 6486 6532 6479
subst 6350 6518 6487 6523 6533
subst 6350 6487 6484 6517 6534
subst 6485 6347 6484 6535 6479
+ 6483 6482
+ 6364 517
+ 6538 6488
= 6539 1
+ 4705 6486
+ 6364 6496
+ 6364 1
+ 6488 6543
= 6542 6544
* 132 1254
+ 6546 8
+ 6546 1
+ 5 6548
= 6547 6549
all 6550
spec 34 4705 1520
spec 6551 6482 6552
spec 6545 369 6553
+ 4705 6525
+ 517 6488
+ 6364 6556
= 6557 6543
refl 6555
law 6559
subst 6558 6525 6486 6526 6560
+ 6538 1
+ 6364 5829
= 6562 6563
+ 6546 5
+ 6565 1
= 6566 6547
all 6567
spec 23 4705 1520
spec 6568 369 6569
spec 6564 6482 6570
subst 6540 6555 6541 6561 6571
subst 6540 6541 6484 6554 6572
+ 6483 1565
+ 6538 6339
= 6575 6562
refl 6574
law 6577
subst 6576 1565 6482 6528 6578
+ 1 6339
= 6345 6580
= 6344 1
= 6344 5829
refl 6342
law 6584
subst 6583 4218 4705 6403 6585
subst 6582 6492 6483 6501 6586
refl 6343
law 6588
subst 6581 6342 6483 6587 6589
subst 6346 6574 6537 6579 6590
subst 6346 6537 6484 6573 6591
subst 6346 6484 6347 6536 6592
subst 6346 6347 6331 6481 6593
= 6340 6580
refl 6336
law 6596
subst 6595 6335 6342 1520 6597
subst 6341 6343 6331 6594 6598
+ 4757 517
+ 6482 6600
= 1 6340
+ 6600 6482
* 132 695
+ 6604 524
+ 6605 6488
= 6606 1
+ 6482 517
+ 4757 6608
+ 6604 6496
+ 6604 1
+ 6488 6611
= 6610 6612
* 369 1254
+ 6614 8
+ 6614 1
+ 5 6616
= 6615 6617
all 6618
spec 34 4757 1520
spec 6619 6482 6620
spec 6613 517 6621
+ 517 6482
+ 4757 6623
+ 524 6488
+ 6604 6625
= 6626 6611
+ 1 524
= 3884 6628
spec 15 517 1520
spec 6629 6482 6630
refl 6624
law 6632
subst 6627 6623 6608 6631 6633
+ 6605 1
+ 6604 3884
= 6635 6636
+ 6614 5
+ 6638 1
= 6639 6615
all 6640
spec 23 4757 1520
spec 6641 517 6642
spec 6637 6482 6643
subst 6607 6624 6609 6634 6644
subst 6607 6609 6601 6622 6645
+ 6600 1565
+ 6605 6339
= 6648 6635
refl 6647
law 6650
subst 6649 1565 6482 6528 6651
= 6338 1
+ 517 4757
spec 6629 4757 6630
= 6338 3884
spec 6401 117 6402
refl 6335
law 6658
subst 6656 3701 4757 6657 6659
subst 6653 6654 6600 6655 6660
subst 6595 6335 6600 6661 6597
subst 6341 6647 6603 6652 6662
subst 6341 6603 6601 6646 6663
subst 6602 6336 6601 6664 6597
+ 6482 4757
+ 517 6666
+ 6488 6604
+ 524 6668
= 6669 1
+ 6482 6654
+ 524 6604
+ 6488 6672
= 6673 6496
refl 6671
law 6675
subst 6674 6654 6600 6655 6676
+ 524 6496
+ 6488 3884
= 6678 6679
+ 695 8
+ 5 3893
= 6681 6682
all 6683
spec 34 517 1520
spec 6684 6482 6685
spec 6680 4757 6686
subst 6670 6671 6601 6677 6687
= 6322 3884
= 6321 1
* 524 852
* 695 766
= 6692 1
+ 1565 3701
+ 6339 6337
= 6695 1
+ 6482 3701
+ 6488 6337
= 6698 6496
refl 6697
law 6700
subst 6699 3701 4757 6657 6701
+ 1 6337
= 6695 6703
refl 6694
law 6705
subst 6704 1565 6482 6528 6706
subst 6696 6697 6666 6702 6707
* 695 25
+ 6339 1275
= 6709 6710
spec 6420 5 6421
spec 6711 117 6712
subst 6693 6694 6666 6708 6713
= 6321 1275
spec 4488 5 4489
refl 6328
law 6717
subst 6715 140 852 6716 6718
subst 6690 6691 6666 6714 6719
refl 6329
law 6721
subst 6689 6328 6666 6720 6722
subst 6334 6667 6601 6688 6723
subst 6334 6601 6336 6665 6724
subst 6334 6336 6331 6599 6725
mp 6332 6333 6726
intro 6727
mp 6326 6327 6728
intro 6729
mp 6320 1520 6730
intro 6731
gen 6732
mp 6301 1520 6733
intro 6734
dne 6735
mp 6312 1520 6736
intro 6737
gen 6738
mp 6304 1520 6739
intro 6740
dne 6741
mp 5141 1520 6742
intro 6743
gen 6744
mp 783 1520 6745
intro 6746
dne 6747
mp 5133 1520 6748
intro 6749
gen 6750
mp 786 1520 6751
intro 6752
dne 6753
intro 6754
intro 6755
gen 6756
gen 6757
gen 6758
gen 6759
mp 893 6298 6760
intro 6761
imp 269 962
imp 126 6763
spec 219 5 1520
spec 6764 1 6765
+ 5 132
= 670 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 126
imp 887 6772
+ 5 369
= 174 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 113
imp 1147 6779
all 6780
spec 860 17 1520
spec 6781 5 6782
spec 6773 1 6783
mp 803 6784 1520
= 118 852
imp 6786 89
all 6787
imp 6788 89
= 670 132
imp 6790 89
all 6791
imp 6792 89
imp 640 5998
imp 6793 6794
= 567 17
imp 6796 89
all 6797
imp 6798 89
imp 113 5780
imp 6799 6800
all 6801
spec 130 6 1520
spec 6802 17 6803
spec 6795 42 6804
mp 865 6805 1520
spec 6787 1 1520
mp 5432 6807 6429
intro 6808
mp 6789 6806 6809
mp 856 6785 6810
mp 113 6766 6811
= 7 769
imp 6813 89
all 6814
imp 6815 89
= 174 6767
imp 6817 89
all 6818
imp 6819 89
imp 6820 113
imp 880 6821
spec 6781 1 6782
spec 6822 5 6823
+ 17 767
+ 132 770
= 6825 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 887 6833
= 4938 5126
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 1147 6841
all 6842
spec 815 17 1520
spec 6843 5 6844
spec 6834 1 6845
mp 803 6846 1520
mp 812 6824 6847
= 118 769
imp 6849 89
all 6850
imp 6851 89
imp 640 191
imp 5559 6853
+ 5 17
= 670 17
imp 6856 89
all 6857
imp 6858 89
imp 113 5998
imp 6859 6860
all 6861
spec 130 198 1520
spec 6862 17 6863
spec 6854 6855 6864
mp 428 6865 1520
= 18 6855
spec 6850 5 1520
spec 6427 5 6428
mp 6867 6868 6869
intro 6870
mp 6852 6866 6871
mp 6816 6848 6872
mp 209 6812 6873
intro 6874
intro 6875
intro 6876
gen 6877
gen 6878
gen 6879
mp 871 6762 6880
intro 6881
= 174 17
imp 6883 89
all 6884
imp 6885 89
spec 186 5 1520
+ 852 1
= 6888 17
imp 6889 89
all 6890
imp 6891 89
= 670 766
imp 6893 89
all 6894
imp 6895 89
+ 766 1
= 6897 5
imp 6898 89
all 6899
imp 6900 89
imp 6901 5998
imp 6896 6902
spec 6802 42 6803
spec 6903 5 6904
mp 856 6905 1520
imp 191 6901
imp 880 6907
+ 17 369
+ 6909 1
= 6910 5
imp 6911 89
all 6912
imp 6913 89
imp 191 6914
imp 1147 6915
all 6916
spec 850 17 1520
spec 6917 1 6918
spec 6908 5 6919
mp 812 6920 6847
imp 277 428
spec 564 5 1520
spec 6922 1 6923
mp 205 6924 1520
mp 384 6921 6925
mp 6892 6906 6926
mp 6886 6887 6927
intro 6928
dne 6929
intro 6930
intro 6931
gen 6932
gen 6933
gen 6934
mp 861 6882 6935
intro 6936
= 25 173
imp 6938 89
all 6939
imp 6940 89
= 118 288
imp 6942 89
all 6943
imp 6944 89
imp 5998 126
imp 6945 6946
= 133 17
imp 6948 89
all 6949
imp 6950 89
imp 113 640
imp 6951 6952
all 6953
spec 130 5 1520
spec 6954 6 6955
spec 6947 1 6956
spec 107 5 1520
mp 6941 6957 6958
mp 191 6959 1520
+ 117 132
+ 6961 1
= 6962 17
imp 6963 89
all 6964
imp 6965 89
= 164 17
imp 6967 89
all 6968
imp 6969 89
= 6962 140
imp 6971 89
all 6972
imp 6973 89
+ 132 369
+ 6975 1
= 6976 138
imp 6977 89
all 6978
imp 6979 89
= 139 5
imp 6981 89
all 6982
imp 6983 89
= 6976 5
imp 6985 89
all 6986
imp 6987 89
imp 6984 6988
imp 6980 6989
+ 369 517
+ 6991 1
= 6992 17
imp 6993 89
all 6994
imp 6995 89
= 6992 5
imp 6997 89
all 6998
imp 6999 89
imp 113 7000
imp 6996 7001
all 7002
spec 130 769 1520
spec 7003 25 7004
spec 6990 5 7005
= 118 117
imp 7007 89
all 7008
imp 7009 89
= 4560 5
imp 7011 89
all 7012
imp 7013 89
+ 132 5
= 6976 7015
imp 7016 89
all 7017
imp 7018 89
imp 7014 7019
imp 2736 7020
= 4560 369
imp 7022 89
all 7023
imp 7024 89
+ 369 17
+ 7026 1
= 7027 480
imp 7028 89
all 7029
imp 7030 89
imp 113 7031
imp 7025 7032
all 7033
= 5829 117
imp 7035 89
all 7036
imp 7037 89
+ 517 17
+ 7039 1
= 7040 140
imp 7041 89
all 7042
imp 7043 89
imp 113 7044
imp 7038 7045
all 7046
all 7047
spec 149 17 1520
spec 7048 17 7049
spec 7034 117 7050
spec 7021 1 7051
spec 97 17 1520
mp 7010 7052 7053
= 795 5
imp 7055 89
all 7056
imp 7057 89
= 770 5
imp 7059 89
all 7060
imp 7061 89
imp 197 7014
imp 7062 7063
spec 728 117 1520
spec 7064 1 7065
+ 138 770
= 779 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 7058
imp 7058 7074
imp 7076 89
imp 7075 7077
+ 7026 1088
= 1087 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 7062
imp 7062 7086
imp 7088 89
imp 7087 7089
imp 7090 89
+ 825 1567
= 2660 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
= 1088 5
imp 7100 89
all 7101
imp 7102 89
imp 7099 7103
imp 7103 7099
imp 7105 89
imp 7104 7106
imp 7107 89
all 7108
spec 840 117 1520
spec 7109 17 7110
spec 7091 1 7111
mp 7075 1520 1520
intro 7113
intro 7114
mp 7078 7112 7115
intro 7116
dne 7117
= 1 140
refl 25
law 7120
subst 7119 25 5 1520 7121
subst 4827 5 25 7122 1520
mp 7074 7118 7123
mp 7058 7066 7124
mp 197 7125 1520
mp 640 7054 7126
mp 6974 7006 7127
= 140 1
imp 7129 6984
spec 115 25 1520
spec 7130 5 7131
mp 110 7132 1520
mp 6970 7128 7133
intro 7134
imp 5780 5619
spec 194 17 1520
spec 7136 5 7137
mp 6859 7138 1520
= 5188 1
= 5188 118
refl 5177
law 7142
subst 7141 0 1 6132 7143
subst 7140 25 5 1520 7144
= 1 5188
subst 7146 5177 17 5179 7143
subst 5579 5177 5 7145 7147
mp 37 7139 7148
intro 7149
mp 197 7135 7150
mp 6966 1520 7151
intro 7152
gen 7153
mp 112 6960 7154
intro 7155
dne 7156
intro 7157
intro 7158
gen 7159
gen 7160
gen 7161
mp 851 6937 7162
intro 7163
+ 0 795
= 804 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
+ 0 770
= 6825 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 7058
spec 764 17 1520
spec 7181 1 7182
+ 825 793
+ 5188 795
= 7184 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
+ 769 767
+ 5177 770
= 7193 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
= 872 7173
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7201 7208
+ 766 1086
+ 769 1088
= 7210 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
= 4354 5126
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7218 7225
all 7226
+ 766 1565
+ 769 1567
= 7228 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 4255
all 7237
all 7238
spec 791 17 1520
spec 7239 1 7240
spec 7227 0 7241
spec 7209 5 7242
+ 132 117
+ 7244 767
= 7245 873
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
+ 5 0
= 1 5177
add0 5
law 7255
refl 7253
law 7257
subst 7254 7253 5 7256 7258
refl 8
law 7260
spec 6834 8 6845
mp 833 7262 1520
subst 6833 8 8 7261 7263
subst 7252 5 7253 7259 7264
mp 7192 7243 7265
mp 7172 7183 7266
intro 7267
mp 834 1520 7268
= 7184 805
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
+ 7244 770
= 6825 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7252 7284
spec 6843 8 6844
spec 7285 5 7286
+ 132 0
+ 7288 770
= 6825 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7208 7201
imp 7225 7218
all 7298
imp 4255 7236
all 7300
all 7301
spec 820 17 1520
spec 7302 1 7303
spec 7299 0 7304
spec 7297 5 7305
imp 7058 7180
spec 823 17 1520
spec 7307 1 7308
mp 743 7309 1520
mp 7172 7306 7310
subst 7296 8 8 7261 7311
subst 7252 7253 5 7256 7312
mp 7276 7287 7313
intro 7314
mp 835 7269 7315
intro 7316
gen 7317
gen 7318
gen 7319
mp 841 7164 7320
intro 7321
= 794 7165
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
+ 17 5307
= 7330 755
imp 7331 89
all 7332
imp 7333 89
spec 7327 0 1520
+ 0 70
= 5240 7336
spec 7332 1 1520
= 7330 1
+ 0 153
= 1 7340
= 7340 1
+ 0 4371
spec 3 4371 1520
= 7340 2
refl 7336
law 7346
subst 7345 70 4371 4422 7347
subst 7342 7343 4371 7344 7348
subst 7341 7336 4371 7349 7347
subst 3565 4371 7336 7350 4422
= 1 153
refl 70
law 7353
subst 7352 70 5 1520 7354
subst 962 70 7336 7351 7355
= 7330 25
refl 5240
law 7358
subst 7357 5239 0 5313 7359
subst 7339 7253 5 7256 7360
subst 7339 5 7336 7356 7361
mp 7337 7338 7362
intro 7363
mp 7334 7335 7364
intro 7365
mp 7329 1520 7366
intro 7367
gen 7368
mp 724 1520 7369
intro 7370
dne 7371
intro 7372
gen 7373
gen 7374
mp 824 7322 7375
intro 7376
+ 117 369
+ 7378 1086
+ 6961 1088
= 7379 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
+ 132 517
+ 7388 1565
+ 6975 1567
= 7389 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
+ 7378 3703
= 7398 7380
imp 7399 89
all 7400
imp 7401 89
spec 7395 5 1520
spec 7400 1 1520
= 7398 1
+ 17 779
+ 117 4350
= 7407 1
+ 17 780
+ 117 4354
= 7410 1
+ 4387 769
+ 6961 1086
= 1 7413
= 7413 1
+ 769 4387
+ 6961 4389
= 7417 1
+ 17 4432
+ 117 4472
+ 4389 118
= 7420 7421
+ 132 8
+ 5 133
= 7423 7424
all 7425
spec 34 17 1520
spec 7426 4387 7427
spec 7422 117 7428
+ 17 4486
+ 132 4389
+ 117 7431
= 7432 118
refl 7430
law 7434
subst 7433 4486 4432 4490 7435
+ 117 133
= 6962 7437
+ 7015 1
= 7439 7423
all 7440
spec 23 17 1520
spec 7441 117 7442
spec 7438 4387 7443
subst 7418 7430 7419 7436 7444
subst 7418 7419 7412 7429 7445
= 7413 6962
refl 771
law 7448
subst 7447 770 4387 4400 7449
subst 7415 7416 7412 7446 7450
subst 7414 771 7412 7451 7449
= 7410 118
refl 7409
law 7454
subst 7453 780 4432 4495 7455
subst 7411 7419 7412 7429 7456
subst 7411 7412 771 7452 7457
= 7407 118
refl 7406
law 7460
subst 7459 779 780 1520 7461
subst 7408 7409 771 7458 7462
+ 4509 766
= 1 7407
+ 17 4510
+ 117 4551
+ 4512 118
= 7467 7468
spec 7426 4509 7427
spec 7469 132 7470
subst 7459 779 4510 4570 7461
subst 7408 7466 7464 7471 7472
subst 7465 7406 7464 7473 7461
+ 766 4509
+ 7378 4512
= 7476 1
+ 17 4559
+ 369 4512
+ 117 7479
= 7480 118
refl 7478
law 7482
subst 7481 4559 4510 4564 7483
+ 7378 1
+ 117 4560
= 7485 7486
spec 7441 132 7442
spec 7487 4509 7488
subst 7477 7478 7466 7484 7489
subst 7477 7466 7464 7471 7490
= 7398 7485
refl 768
law 7493
subst 7492 767 4509 4566 7494
subst 7405 7475 7464 7491 7495
subst 7405 7464 7406 7474 7496
subst 7405 7406 771 7463 7497
mp 772 7404 7498
intro 7499
mp 7402 7403 7500
intro 7501
mp 7397 1520 7502
intro 7503
gen 7504
mp 783 1520 7505
intro 7506
dne 7507
mp 7387 1520 7508
intro 7509
gen 7510
mp 786 1520 7511
intro 7512
dne 7513
intro 7514
gen 7515
gen 7516
gen 7517
gen 7518
mp 821 7377 7519
intro 7520
= 872 6826
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
= 4354 4828
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
spec 7533 1 1520
= 796 794
spec 7523 5 1520
+ 132 3207
= 1 7539
refl 794
law 7541
subst 7540 794 796 1520 7542
mp 7537 7538 7543
intro 7544
mp 7525 7536 7545
intro 7546
mp 7535 1520 7547
intro 7548
gen 7549
mp 799 1520 7550
intro 7551
dne 7552
mp 7528 1520 7553
intro 7554
gen 7555
mp 802 1520 7556
intro 7557
dne 7558
intro 7559
gen 7560
gen 7561
gen 7562
mp 816 7521 7563
intro 7564
= 4350 1089
imp 7566 89
all 7567
imp 7568 89
spec 1573 5 1520
spec 7567 1 1520
= 7406 7409
+ 1 4350
+ 1 4354
= 7573 7574
= 4350 4354
imp 7575 7576
+ 1 6335
= 7578 13
= 6335 5
imp 7579 7580
all 7581
spec 46 779 1520
spec 7582 780 7583
spec 7577 17 7584
= 1 7410
subst 7586 7409 7412 7457 7455
subst 7415 7412 7409 7587 7451
subst 7405 771 7409 7588 1520
= 1 7398
subst 7590 768 7464 7496 7494
subst 7408 7464 768 7591 7473
subst 7408 768 7409 7589 7592
mp 7572 7585 7593
mp 781 7571 7594
intro 7595
mp 7569 7570 7596
intro 7597
mp 1575 1520 7598
intro 7599
gen 7600
mp 774 1520 7601
intro 7602
dne 7603
mp 1096 1520 7604
intro 7605
gen 7606
mp 777 1520 7607
intro 7608
dne 7609
intro 7610
gen 7611
gen 7612
gen 7613
gen 7614
mp 792 7565 7615
intro 7616
= 795 117
imp 7618 89
all 7619
imp 7620 89
+ 117 151
= 795 7622
imp 7623 89
all 7624
imp 7625 89
= 795 151
imp 7627 89
all 7628
imp 7629 89
= 770 7015
imp 7631 89
all 7632
imp 7633 89
= 770 132
imp 7635 89
all 7636
imp 7637 89
imp 7634 7638
imp 7062 7639
= 1088 18
imp 7641 89
all 7642
imp 7643 89
= 1088 17
imp 7645 89
all 7646
imp 7647 89
imp 7644 7648
imp 7103 7649
all 7650
spec 752 117 1520
spec 7651 17 7652
spec 7640 153 7653
= 153 153
spec 7628 5 1520
refl 153
law 7657
mp 7655 7656 7658
intro 7659
mp 7630 7654 7660
= 243 754
spec 7624 1 1520
= 793 1
= 1 7622
refl 754
law 7666
subst 7665 754 755 1520 7667
+ 0 793
= 1 7669
= 7669 1
+ 0 4398
spec 3 4398 1520
= 7669 2
spec 4669 1 4670
refl 755
law 7676
subst 7674 243 4398 7675 7677
subst 7671 7672 4398 7673 7678
subst 7670 755 4398 7679 7677
subst 7664 4398 755 7680 7675
subst 7664 755 754 7668 7681
mp 7662 7663 7682
intro 7683
mp 7626 7661 7684
mp 7621 1520 7685
intro 7686
gen 7687
mp 758 1520 7688
intro 7689
dne 7690
mp 247 1520 7691
intro 7692
gen 7693
mp 761 1520 7694
intro 7695
dne 7696
intro 7697
gen 7698
gen 7699
mp 765 7617 7700
intro 7701
= 243 6855
imp 7703 89
all 7704
imp 7705 89
= 795 17
imp 7707 89
all 7708
imp 7709 89
= 795 18
imp 7711 89
all 7712
imp 7713 89
imp 7714 7058
imp 7710 7715
= 770 17
imp 7717 89
all 7718
imp 7719 89
= 770 18
imp 7721 89
all 7722
imp 7723 89
imp 7724 7062
imp 7720 7725
all 7726
spec 747 17 1520
spec 7727 1 7728
spec 7716 5 7729
mp 743 7730 1520
spec 5432 1 5433
subst 7058 8 13 7732 1520
mp 7706 7731 7733
intro 7734
intro 7735
gen 7736
gen 7737
gen 7738
mp 753 7702 7739
intro 7740
= 795 825
imp 7742 89
all 7743
= 770 117
imp 7745 89
all 7746
imp 7747 89
+ 7244 1
= 7749 132
imp 7750 89
all 7751
imp 7752 89
spec 92 132 1520
subst 7103 0 17 6172 7754
intro 7755
= 118 0
imp 7757 89
all 7758
imp 7759 89
spec 734 17 1520
+ 0 132
= 6962 7762
imp 7763 89
all 7764
imp 7765 89
+ 0 5
= 7439 7767
imp 7768 89
all 7769
imp 7770 89
= 133 0
imp 7772 89
all 7773
imp 7774 89
imp 7771 7775
+ 480 1
= 7777 18
imp 7778 89
all 7779
imp 7780 89
= 4560 17
imp 7782 89
all 7783
imp 7784 89
imp 7781 7785
all 7786
spec 171 17 1520
spec 7787 0 7788
spec 7776 117 7789
= 7749 7762
imp 7791 89
all 7792
imp 7793 89
= 6962 7244
imp 7795 89
all 7796
imp 7797 89
+ 369 132
= 6976 7799
imp 7800 89
all 7801
imp 7802 89
+ 7799 1
= 7804 5
imp 7805 89
all 7806
imp 7807 89
imp 7808 6988
imp 7803 7809
+ 0 117
spec 7003 825 7004
spec 7810 7811 7812
= 769 825
= 6961 1
imp 7815 6988
spec 115 769 1520
spec 7816 825 7817
= 1 7244
spec 4488 17 4489
refl 825
law 7821
subst 7819 825 769 7820 7822
mp 7814 7818 7823
mp 7798 7813 7824
= 133 7762
imp 7826 89
all 7827
imp 7828 89
= 7804 369
imp 7830 89
all 7831
imp 7832 89
imp 7014 7808
imp 7833 7834
+ 517 369
+ 7836 1
= 7837 17
imp 7838 89
all 7839
imp 7840 89
= 7837 5
imp 7842 89
all 7843
imp 7844 89
imp 113 7845
imp 7841 7846
all 7847
spec 130 825 1520
spec 7848 117 7849
spec 7835 7811 7850
mp 7753 7851 1520
= 117 7811
imp 5048 7014
spec 115 117 1520
spec 7854 7811 7855
= 1 7762
spec 3 117 1520
refl 7811
law 7859
subst 7857 7811 117 7858 7860
mp 7853 7856 7861
mp 7829 7852 7862
mp 7794 7825 7863
mp 7766 7790 7864
mp 7760 7761 7865
mp 908 7756 7866
intro 7867
= 5593 132
imp 7869 89
all 7870
imp 7871 89
= 7749 767
imp 7873 89
all 7874
imp 7875 89
= 7804 3703
imp 7877 89
all 7878
imp 7879 89
+ 3703 1
= 7881 5
imp 7882 89
all 7883
imp 7884 89
imp 7885 7808
imp 7880 7886
spec 7848 795 7849
spec 7887 117 7888
= 825 795
= 7244 1
imp 7891 7808
spec 115 825 1520
spec 7892 795 7893
= 1 767
refl 795
law 7896
subst 7895 795 825 1520 7897
mp 7890 7894 7898
mp 7876 7889 7899
= 5361 132
imp 7901 89
all 7902
imp 7903 89
= 5593 3207
imp 7905 89
all 7906
imp 7907 89
= 7881 4377
imp 7909 89
all 7910
imp 7911 89
+ 4377 1
= 7913 5
imp 7914 89
all 7915
imp 7916 89
imp 7917 7885
imp 7912 7918
+ 3701 1
= 7920 17
imp 7921 89
all 7922
imp 7923 89
= 7920 5
imp 7925 89
all 7926
imp 7927 89
imp 113 7928
imp 7924 7929
all 7930
spec 130 795 1520
spec 7931 793 7932
spec 7919 117 7933
= 5829 517
imp 7935 89
all 7936
imp 7937 89
= 7881 1086
imp 7939 89
all 7940
imp 7941 89
imp 113 7942
imp 7938 7943
= 3884 524
imp 7945 89
all 7946
imp 7947 89
+ 4218 1
= 7949 1565
imp 7950 89
all 7951
imp 7952 89
imp 113 7953
imp 7948 7954
all 7955
= 3893 117
imp 7957 89
all 7958
imp 7959 89
+ 6339 1
= 7961 153
imp 7962 89
all 7963
imp 7964 89
imp 113 7965
imp 7960 7966
all 7967
all 7968
spec 162 132 1520
spec 7969 132 7970
spec 7956 1 7971
spec 7944 5 7972
spec 97 132 1520
mp 7025 7973 7974
imp 277 269
spec 211 5 1520
spec 7976 1 7977
mp 205 7978 1520
mp 209 7975 7979
mp 7908 7934 7980
= 793 117
= 3207 1
imp 7983 7917
spec 115 793 1520
spec 7984 117 7985
mp 7982 7986 1520
mp 7904 7981 7987
mp 7872 7900 7988
mp 7753 7868 7989
mp 7748 1520 7990
intro 7991
= 1088 132
imp 7993 89
all 7994
imp 7995 89
spec 7994 1 1520
= 6826 7244
+ 1 1086
= 7999 4487
= 1086 132
imp 8000 8001
+ 1 4218
= 8003 13
= 4218 5
imp 8004 8005
all 8006
spec 46 770 1520
spec 8007 117 8008
spec 8002 132 8009
= 1087 1
+ 3207 770
+ 4377 1086
= 8013 1
* 369 25
* 517 140
= 8016 1
= 8016 1088
refl 8015
law 8019
subst 8018 25 5 1520 8020
subst 8017 767 7244 1520 8021
= 1 8016
* 517 118
+ 4377 1088
= 8024 8025
* 524 8
+ 1565 1567
= 8027 8028
all 8029
spec 74 369 1520
spec 8030 17 8031
spec 8026 1 8032
subst 8023 8015 8012 8033 8020
subst 8014 8015 7244 8022 8034
= 1087 7999
= 1 4377
refl 3207
law 8038
subst 8037 3207 132 1520 8039
refl 6826
law 8041
subst 8036 132 3207 8040 8042
subst 8011 8012 7244 8035 8043
mp 7998 8010 8044
mp 7745 7997 8045
intro 8046
mp 7996 1520 8047
intro 8048
gen 8049
mp 112 1520 8050
intro 8051
dne 8052
mp 7748 1520 8053
intro 8054
mp 205 7992 8055
intro 8056
dne 8057
mp 7748 1520 8058
intro 8059
gen 8060
mp 7744 1520 8061
intro 8062
dne 8063
mp 7710 1520 8064
intro 8065
gen 8066
mp 246 1520 8067
intro 8068
dne 8069
intro 8070
intro 8071
gen 8072
gen 8073
gen 8074
mp 748 7741 8075
intro 8076
spec 219 1 1520
spec 218 0 8078
mp 733 8079 1520
mp 102 8080 6064
intro 8081
gen 8082
mp 735 8077 8083
intro 8084
= 5262 17
imp 8086 89
all 8087
imp 8088 89
= 118 153
imp 8090 89
all 8091
imp 8092 89
= 133 151
imp 8094 89
all 8095
imp 8096 89
= 152 5
imp 8098 89
all 8099
imp 8100 89
imp 8101 640
imp 8097 8102
imp 113 7014
imp 7785 8104
all 8105
spec 130 17 1520
spec 8106 70 8107
spec 8103 5 8108
= 133 793
imp 8110 89
all 8111
imp 8112 89
imp 234 8113
spec 264 17 1520
spec 8114 1 8115
mp 234 8116 6069
mp 8093 8109 8117
imp 3565 8101
spec 115 70 1520
spec 8119 5 8120
mp 722 8121 1520
mp 8089 8118 8122
intro 8123
= 153 243
subst 8125 1 0 1520 7354
subst 3565 5239 0 5313 8126
subst 962 70 0 8127 7355
mp 909 1520 8128
intro 8129
mp 197 8124 8130
mp 122 1520 8131
intro 8132
gen 8133
mp 724 1520 8134
intro 8135
dne 8136
intro 8137
intro 8138
gen 8139
gen 8140
mp 729 8085 8141
intro 8142
imp 368 273
imp 234 8144
all 8145
= 7027 5
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8146 8151
imp 8152 89
imp 8153 89
imp 234 8154
imp 8155 89
imp 8156 89
all 8157
+ 517 117
+ 8159 1
= 8160 5
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 276 8165
imp 8166 89
imp 8167 89
imp 234 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
spec 286 118 1520
spec 8173 5 8174
* 568 5
s 8176
= 567 8177
imp 8178 89
all 8179
imp 8180 89
* 1 8177
+ 8182 132
= 17 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8181 8188
imp 8189 89
* 173 695
s 8191
= 7 8192
imp 8193 89
all 8194
imp 8195 89
* 1 8192
+ 8197 5
= 1254 8198
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
imp 8196 8203
imp 8204 89
imp 8205 330
imp 1593 8206
all 8207
all 8208
imp 8209 89
imp 8190 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 704 655
imp 688 8219
all 8220
all 8221
imp 8222 89
all 8223
imp 2659 273
imp 234 8225
all 8226
imp 8205 655
imp 1593 8228
all 8229
all 8230
imp 8231 89
all 8232
imp 8233 89
imp 5833 8234
imp 8227 8235
imp 234 8236
= 3884 5
imp 8238 89
all 8239
imp 8240 89
* 173 1254
s 8242
= 7 8243
imp 8244 89
all 8245
imp 8246 89
* 1 8243
+ 8248 5
= 1231 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8247 8254
imp 8255 89
imp 8256 655
imp 516 8257
all 8258
all 8259
imp 8260 89
all 8261
imp 8262 89
imp 8241 8263
imp 276 8264
imp 234 8265
all 8266
= 1238 526
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 523 8272
imp 8273 89
imp 8274 655
imp 516 8275
all 8276
all 8277
imp 8278 89
all 8279
imp 8280 89
imp 3906 8281
imp 276 8282
imp 234 8283
all 8284
all 8285
spec 668 132 1520
spec 8286 117 8287
spec 8267 17 8288
spec 8237 1 8289
mp 234 8290 1520
mp 8146 8291 1520
= 4560 7026
imp 8293 89
all 8294
imp 8295 89
= 5829 8159
imp 8297 89
all 8298
imp 8299 89
imp 8164 5833
imp 8300 8301
= 3884 17
imp 8303 89
all 8304
imp 8305 89
imp 113 8241
imp 8306 8307
all 8308
spec 130 132 1520
spec 8309 7015 8310
spec 8302 1 8311
= 7015 7015
spec 8294 5 1520
refl 7015
law 8315
mp 8313 8314 8316
intro 8317
mp 8296 8312 8318
mp 8150 8319 1520
mp 7014 8292 8320
* 1371 5
s 8322
= 1794 8323
imp 8324 89
all 8325
imp 8326 89
* 1 8323
+ 8328 369
= 17 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8327 8334
imp 8335 89
imp 8256 330
imp 1647 8337
all 8338
all 8339
imp 8340 89
imp 8336 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
* 568 117
s 8350
= 567 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 132
= 5 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
= 7 386
imp 8365 89
all 8366
imp 8367 89
* 1 386
+ 8369 5
= 132 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
= 117 8370
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8368 8382
imp 8383 89
imp 8377 8384
imp 1593 8385
all 8386
all 8387
imp 8388 89
imp 8364 8389
imp 8390 89
imp 8391 89
all 8392
imp 2659 421
imp 234 8394
all 8395
imp 5837 502
imp 234 8397
all 8398
* 1371 132
s 8400
= 174 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 17
= 5 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
= 369 526
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 523 8419
imp 8420 89
imp 8421 540
imp 1647 8422
all 8423
all 8424
imp 8425 89
imp 8414 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 269 8431
imp 8399 8432
imp 498 8433
imp 269 373
imp 234 8435
all 8436
= 174 389
imp 8438 89
all 8439
imp 8440 89
* 1 389
+ 8442 17
= 5 8443
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 8441 8448
imp 8449 89
= 517 697
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 694 8455
imp 8456 89
= 117 697
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 694 8462
imp 8463 89
imp 8457 8464
imp 516 8465
all 8466
all 8467
imp 8468 89
imp 8450 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 368 8474
imp 8437 8475
imp 364 8476
all 8477
spec 556 1 1520
spec 555 5 8479
spec 8478 117 8480
spec 8434 17 8481
mp 230 8482 1520
mp 8396 8483 1520
= 8160 17
imp 8485 89
all 8486
imp 8487 89
= 118 8159
imp 8489 89
all 8490
imp 8491 89
+ 524 132
= 133 8493
imp 8494 89
all 8495
imp 8496 89
+ 8493 1
= 8498 5
imp 8499 89
all 8500
imp 8501 89
imp 8502 640
imp 8497 8503
spec 8106 7026 8107
spec 8504 5 8505
= 6909 7026
spec 8490 369 1520
spec 6427 369 6428
mp 8507 8508 8509
intro 8510
mp 8492 8506 8511
mp 8488 8512 1520
mp 122 8484 8513
* 1795 5
s 8515
= 3172 8516
imp 8517 89
all 8518
imp 8519 89
* 1 8516
+ 8521 517
= 17 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 8520 8527
imp 8528 89
* 173 1231
s 8530
= 7 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 5
= 1238 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
imp 8544 330
imp 1701 8545
all 8546
all 8547
imp 8548 89
imp 8529 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
spec 8555 1 1520
imp 8205 8384
imp 1593 8559
all 8560
all 8561
imp 8562 89
imp 8364 8563
imp 8564 89
spec 8344 17 1520
mp 8364 1520 1520
* 288 517
s 8568
= 7 8569
imp 8570 89
all 8571
imp 8572 89
* 1 8569
+ 8574 5
= 369 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8573 8580
imp 8581 89
= 132 8575
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8573 8587
imp 8588 89
imp 8582 8589
imp 5628 8590
= 369 697
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 694 8596
imp 8597 89
imp 8457 8598
imp 1701 8599
all 8600
spec 8601 5 1520
spec 8591 1 8602
mp 1593 8603 1520
* 288 1254
s 8605
= 7 8606
imp 8607 89
all 8608
imp 8609 89
* 1 8606
+ 8611 5
= 1231 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8610 8617
imp 8618 89
imp 8619 8582
imp 5628 8620
imp 8544 8457
imp 1701 8622
all 8623
spec 8624 5 1520
spec 8621 1 8625
mp 1593 8626 1520
mp 8205 8627 1520
mp 8377 8604 8628
intro 8629
intro 8630
gen 8631
gen 8632
mp 8562 8567 8633
intro 8634
mp 8565 8566 8635
intro 8636
mp 8346 8558 8637
intro 8638
intro 8639
mp 8388 1520 1520
intro 8641
intro 8642
mp 8390 1520 8643
intro 8644
dne 8645
mp 8388 8640 8646
intro 8647
intro 8567
intro 8649
mp 8390 1520 8650
intro 8651
dne 8652
mp 8364 8648 8653
intro 8654
mp 8391 8655 1520
mp 8557 1520 8656
intro 8657
gen 8658
mp 8393 8514 8659
intro 8660
dne 8661
mp 8349 1520 8662
intro 8663
gen 8664
mp 8224 8321 8665
intro 8666
dne 8667
intro 8668
mp 8150 1520 1520
intro 8670
intro 8671
mp 8152 1520 8672
intro 8673
dne 8674
mp 8150 8669 8675
intro 8676
mp 8146 1520 1520
intro 8678
intro 8679
mp 8152 1520 8680
intro 8681
dne 8682
mp 8146 8677 8683
intro 8684
mp 8153 1520 1520
intro 8686
intro 8687
mp 8155 1520 8688
intro 8689
dne 8690
mp 8153 8685 8691
intro 8692
mp 234 1520 1520
intro 8694
intro 8695
mp 8155 1520 8696
intro 8697
dne 8698
mp 234 8693 8699
intro 8700
mp 8156 8701 1520
mp 8218 1520 8702
intro 8703
gen 8704
mp 8158 8175 8705
intro 8706
dne 8707
gen 8708
gen 8709
gen 8710
gen 8711
mp 721 8143 8712
intro 8713
imp 704 8384
imp 5559 8715
all 8716
all 8717
imp 8718 89
all 8719
imp 8720 89
imp 269 8721
all 8722
= 25 17
imp 8724 89
all 8725
imp 8726 89
spec 8722 5 1520
spec 97 5 1520
mp 8727 8728 8729
intro 8730
= 174 566
imp 8732 89
all 8733
imp 8734 89
imp 8735 8715
all 8736
all 8737
imp 8738 89
all 8739
imp 8740 89
imp 428 8741
imp 8722 8742
all 8743
= 2 17
imp 8745 89
all 8746
imp 8747 89
= 174 0
imp 8749 89
all 8750
imp 8751 89
imp 8752 656
all 8753
all 8754
imp 8755 89
all 8756
imp 8757 89
imp 8748 8758
ind 8722
= 517 8370
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 8368 8765
imp 8766 89
= 0 323
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 312 8772
imp 8773 89
imp 8767 8774
imp 8752 8775
all 8776
all 8777
spec 8756 0 1520
= 670 0
imp 8780 89
all 8781
imp 8782 89
imp 102 5998
imp 8783 8784
spec 6802 0 6803
spec 8785 5 8786
mp 8752 8787 1520
spec 102 5 1520
mp 8748 8788 8789
mp 6886 6887 8790
intro 8791
dne 8792
intro 8793
intro 8794
gen 8795
gen 8796
mp 8778 8779 8797
intro 8798
intro 8799
mp 8759 8760 8800
mp 269 1520 1520
= 174 568
imp 8803 89
all 8804
imp 8805 89
imp 8205 540
imp 8806 8807
all 8808
all 8809
imp 8810 89
all 8811
imp 8812 89
= 524 8575
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 8573 8818
imp 8819 89
imp 8820 89
all 8821
imp 704 89
all 8823
imp 8824 89
= 1254 323
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 312 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
all 8835
spec 340 369 1520
spec 8836 132 8837
spec 8825 5 8838
= 174 1371
imp 8840 89
all 8841
imp 8842 89
imp 8256 8464
imp 8843 8844
all 8845
all 8846
imp 8847 89
all 8848
imp 8849 89
= 174 1213
imp 8851 89
all 8852
imp 8853 89
+ 1218 17
= 5 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
imp 8598 8464
imp 688 8863
all 8864
all 8865
imp 8866 89
imp 8862 8867
imp 8868 89
imp 8869 89
all 8870
= 59 517
imp 8872 89
all 8873
imp 8874 89
imp 2659 8875
imp 234 8876
all 8877
= 174 2690
imp 8879 89
all 8880
imp 8881 89
+ 2695 17
= 5 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
= 517 8198
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8196 8895
imp 8896 89
= 117 8198
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
imp 8196 8902
imp 8903 89
imp 8897 8904
imp 1593 8905
all 8906
all 8907
imp 8908 89
imp 8890 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 2659 8914
imp 8878 8915
imp 1060 8916
= 59 524
imp 8918 89
all 8919
imp 8920 89
imp 269 8921
imp 234 8922
all 8923
* 288 524
s 8925
= 174 8926
imp 8927 89
all 8928
imp 8929 89
* 1 8926
+ 8931 17
= 5 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
= 524 8249
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 8247 8944
imp 8945 89
= 117 8249
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8247 8951
imp 8952 89
imp 8946 8953
imp 516 8954
all 8955
all 8956
imp 8957 89
imp 8939 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 5837 8963
imp 8924 8964
imp 1531 8965
all 8966
= 695 526
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 523 8972
imp 8973 89
imp 8974 540
imp 516 8975
all 8976
all 8977
imp 8978 89
imp 512 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 269 8984
imp 505 8985
imp 498 8986
all 8987
all 8988
spec 556 5 1520
spec 8989 117 8990
spec 8967 17 8991
spec 8917 1 8992
mp 364 8993 1520
= 8 524
imp 8995 89
all 8996
imp 8997 89
imp 8998 8875
imp 234 8999
spec 9000 1 1520
mp 234 9001 1520
= 133 517
imp 9003 89
all 9004
imp 9005 89
= 25 369
imp 9007 89
all 9008
imp 9009 89
imp 7014 113
imp 9010 9011
spec 130 1 1520
spec 129 117 9013
spec 9012 369 9014
mp 368 9015 1520
mp 9006 9016 1520
mp 5837 9002 9017
intro 9018
intro 9019
gen 9020
mp 376 8994 9021
= 3884 132
imp 9023 89
all 9024
imp 9025 89
= 25 695
imp 9027 89
all 9028
imp 9029 89
imp 3906 113
imp 9030 9031
spec 129 517 9013
spec 9032 117 9033
= 7 1198
imp 9035 89
all 9036
imp 9037 89
+ 1203 5
= 695 9039
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9038 9044
imp 9045 89
= 8 695
imp 9047 89
all 9048
imp 9049 89
imp 9046 9050
= 8 1254
imp 9052 89
all 9053
imp 9054 89
imp 8205 9055
all 9056
= 1231 323
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 312 9062
imp 9063 89
= 8 1231
imp 9065 89
all 9066
imp 9067 89
imp 9064 9068
all 9069
all 9070
spec 561 517 1520
spec 9071 369 9072
spec 9057 17 9073
spec 9051 1 9074
mp 8820 9075 1520
mp 8998 9034 9076
mp 9026 9077 1520
mp 368 9022 9078
= 174 1795
imp 9080 89
all 9081
imp 9082 89
imp 8544 8904
imp 9083 9084
all 9085
all 9086
imp 9087 89
all 9088
imp 9089 89
spec 9088 1 1520
imp 1584 89
= 517 1256
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 1253 9097
imp 9098 89
= 132 1256
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 1253 9104
imp 9105 89
imp 9099 9106
imp 1230 9107
= 369 8249
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 8247 9113
imp 9114 89
imp 8946 9115
imp 1647 9116
all 9117
spec 9118 5 1520
spec 9108 1 9119
mp 688 9120 1520
imp 1432 9099
imp 1230 9122
imp 3085 8946
imp 1647 9124
all 9125
spec 9126 5 1520
spec 9123 1 9127
mp 688 9128 1520
mp 8256 9129 1520
mp 8598 9121 9130
intro 9131
= 25 517
imp 9133 89
all 9134
imp 9135 89
imp 963 5998
imp 126 9137
spec 215 5 1520
spec 9138 369 9139
= 670 6
imp 9141 89
all 9142
imp 9143 89
imp 9144 126
spec 257 5 1520
spec 9145 369 9146
mp 8843 9147 1520
mp 9136 9140 9148
mp 9092 9149 1520
mp 688 9132 9150
mp 8464 1520 9151
intro 9152
* 6 695
s 9154
= 174 9155
imp 9156 89
all 9157
imp 9158 89
* 1 9155
+ 9160 17
= 132 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9159 9166
imp 9167 89
subst 1001 5 369 1520 2910
= 7 1373
imp 9170 89
all 9171
imp 9172 89
+ 1378 5
= 1231 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9173 9179
imp 9180 89
= 132 1818
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 1816 9186
imp 9187 89
= 7 1797
imp 9189 89
all 9190
imp 9191 89
+ 1802 5
= 1238 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9192 9198
imp 9199 89
imp 9200 5048
imp 1810 9201
= 7 1962
imp 9203 89
all 9204
imp 9205 89
+ 1967 5
= 1291 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
imp 9206 9212
imp 9213 89
imp 9214 109
imp 1975 9215
all 9216
spec 2882 369 2903
spec 9217 117 9218
spec 9202 1 9219
mp 1386 9220 1520
mp 9181 9221 1520
subst 9188 117 1 9222 1520
intro 9223
* 6 1231
s 9225
= 174 9226
imp 9227 89
all 9228
imp 9229 89
* 1 9226
+ 9231 17
= 1238 9232
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
imp 9230 9237
imp 9238 89
refl 369
law 9240
subst 5399 369 5 9169 9241
subst 9239 5 369 9242 1520
mp 9181 9224 9243
subst 9168 369 5 9169 9244
mp 8464 1520 9245
intro 9246
mp 9092 9153 9247
intro 9248
dne 9249
intro 9250
intro 9251
gen 9252
gen 9253
mp 8847 9091 9254
intro 9255
intro 9256
mp 8866 1520 1520
intro 9258
intro 9259
mp 8868 1520 9260
intro 9261
dne 9262
mp 8866 9257 9263
intro 9264
mp 8862 1520 1520
intro 9266
intro 9267
mp 8868 1520 9268
intro 9269
dne 9270
mp 8862 9265 9271
intro 9272
mp 8869 9273 1520
mp 9090 1520 9274
intro 9275
gen 9276
mp 8871 9079 9277
intro 9278
dne 9279
mp 8850 1520 9280
intro 9281
gen 9282
mp 8822 8839 9283
intro 9284
dne 9285
mp 8813 1520 9286
intro 9287
gen 9288
mp 8720 8802 9289
intro 9290
dne 9291
intro 9292
imp 191 113
imp 6941 9294
spec 129 198 9013
spec 9295 17 9296
spec 107 1 1520
mp 107 9297 9298
mp 428 9299 1520
mp 269 9293 9300
intro 9301
intro 9302
gen 9303
mp 8744 8801 9304
mp 8723 8731 9305
intro 9306
intro 9307
intro 9308
gen 9309
gen 9310
gen 9311
gen 9312
mp 669 8714 9313
intro 9314
+ 475 5
= 9316 369
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 621 9321
imp 9322 89
+ 475 17
= 9324 369
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 465 9329
imp 9330 89
= 670 1213
imp 9332 89
all 9333
imp 9334 89
* 1213 1
+ 9336 117
= 9337 517
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9335 9342
imp 9343 89
+ 9336 5
= 9345 517
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 1217 9350
imp 9351 89
imp 9352 962
imp 9344 9353
* 2690 1
+ 9355 17
= 9356 524
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 8882 9361
imp 9362 89
+ 9355 5
= 9364 524
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 2694 9369
imp 9370 89
imp 9371 109
imp 9363 9372
all 9373
= 592 695
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 591 9379
imp 9380 89
= 294 695
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 292 9386
imp 9387 89
imp 9388 109
imp 9381 9389
all 9390
all 9391
spec 611 132 1520
spec 9392 307 9393
spec 9374 5 9394
spec 9354 1 9395
imp 1226 9352
* 519 1
+ 9398 5
= 9399 524
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 523 9404
imp 9405 89
imp 533 9406
all 9407
= 695 323
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 312 9413
imp 9414 89
= 314 695
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 312 9420
imp 9421 89
imp 9415 9422
all 9423
all 9424
spec 616 132 1520
spec 9425 117 9426
spec 9408 17 9427
spec 9397 5 9428
mp 474 9429 1520
mp 9331 9396 9430
spec 9397 1 9428
mp 629 9432 1520
mp 9323 9431 9433
intro 9434
intro 9435
gen 9436
gen 9437
gen 9438
gen 9439
gen 9440
mp 636 9315 9441
intro 9442
mp 312 1520 1520
intro 9444
intro 9445
mp 329 1520 9446
intro 9447
dne 9448
mp 312 1520 9449
mp 327 1520 1520
intro 9451
intro 9452
mp 329 1520 9453
intro 9454
dne 9455
spec 9326 1 1520
* 433 5
+ 9458 17
= 9459 1
subst 4879 132 323 1520 5966
= 9459 42
= 475 466
spec 66 308 1520
spec 9463 1 9464
refl 314
law 9466
subst 9462 313 322 9465 9467
subst 9460 323 132 9461 9468
mp 315 9457 9469
intro 9470
mp 9328 1520 9471
intro 9472
gen 9473
mp 326 9456 9474
intro 9475
dne 9476
mp 318 9450 9477
intro 9478
intro 9479
gen 9480
gen 9481
gen 9482
gen 9483
mp 617 9443 9484
intro 9485
imp 578 89
all 9487
+ 573 17
= 574 9489
= 4487 6426
= 132 117
imp 9491 9492
spec 5958 17 5959
spec 9493 573 9494
* 568 17
+ 9496 132
= 9497 1
= 517 1
* 568 1
+ 9500 117
+ 9496 117
= 9501 9502
= 670 568
imp 9504 89
all 9505
imp 9506 89
= 567 1371
imp 9508 89
all 9509
imp 9510 89
+ 8176 117
= 9512 517
+ 9500 132
= 9514 517
imp 9515 209
imp 9513 9516
imp 9511 9517
= 1794 1795
imp 9519 89
all 9520
imp 9521 89
+ 8322 132
= 9523 524
* 1371 1
+ 9525 369
= 9526 524
imp 9527 209
imp 9524 9528
imp 9522 9529
all 9530
= 3172 1960
imp 9532 89
all 9533
imp 9534 89
+ 8515 369
= 9536 695
* 1795 1
+ 9538 17
= 9539 695
imp 9540 209
imp 9537 9541
imp 9535 9542
all 9543
all 9544
= 567 2121
imp 9546 89
all 9547
imp 9548 89
* 1960 5
+ 9550 117
= 9551 1254
* 1960 1
+ 9553 17
= 9554 1254
imp 9555 209
imp 9552 9556
imp 9549 9557
all 9558
all 9559
all 9560
all 5889
spec 586 369 1520
spec 9562 132 9563
spec 9561 17 9564
spec 9545 117 9565
spec 9531 1 9566
spec 9518 5 9567
mp 9507 9568 1520
mp 578 9569 1520
mp 575 9570 1520
mp 113 6766 9571
= 1794 1371
imp 9573 89
all 9574
imp 9575 89
= 9497 517
= 9501 517
imp 9578 269
imp 9577 9579
imp 9576 9580
= 3172 1795
imp 9582 89
all 9583
imp 9584 89
+ 8322 369
= 9586 524
+ 9525 132
= 9588 524
imp 9589 209
imp 9587 9590
imp 9585 9591
all 9592
= 3256 1960
imp 9594 89
all 9595
imp 9596 89
+ 8515 517
= 9598 695
imp 9599 9541
imp 9597 9600
all 9601
all 9602
spec 9561 117 9564
spec 9603 17 9604
spec 9593 5 9605
spec 9581 1 9606
mp 572 9607 1520
mp 575 9608 1520
mp 578 9609 1520
mp 209 9572 9610
subst 1001 5 1 9611 2910
subst 1265 1 5 9612 2992
refl 9489
law 9614
subst 9503 5 1 9613 9615
= 1 9512
refl 577
law 9618
subst 9617 577 369 1520 9619
subst 9499 577 9489 9616 9620
subst 9498 369 9489 9621 1520
mp 9490 9495 9622
mp 5066 1520 9623
intro 9624
gen 9625
mp 9488 1520 9626
intro 9627
dne 9628
mp 37 1520 9629
intro 9630
gen 9631
mp 595 1520 9632
intro 9633
dne 9634
intro 9635
mp 603 1520 1520
intro 9637
intro 9638
mp 605 1520 9639
intro 9640
dne 9641
mp 603 9636 9642
intro 9643
mp 292 1520 1520
intro 9645
intro 9646
mp 605 1520 9647
intro 9648
dne 9649
mp 292 9644 9650
intro 9651
mp 606 9652 1520
intro 9653
mp 596 1520 1520
intro 9655
intro 9656
mp 598 1520 9657
intro 9658
dne 9659
mp 596 9654 9660
intro 9661
intro 6250
intro 9663
mp 598 1520 9664
intro 9665
dne 9666
mp 591 9662 9667
intro 9668
mp 599 9669 1520
intro 9670
intro 9671
gen 9672
gen 9673
gen 9674
gen 9675
mp 612 9486 9676
intro 9677
s 9497
+ 9679 1
= 9680 9497
imp 9681 89
all 9682
imp 9683 89
spec 186 574 1520
+ 9512 1
= 9686 9497
imp 9687 89
all 9688
imp 9689 89
= 9680 9512
imp 9691 89
all 9692
imp 9693 89
* 1371 117
+ 9695 369
s 9696
+ 9697 1
* 1371 17
+ 9699 132
= 9698 9700
imp 9701 89
all 9702
imp 9703 89
+ 9700 1
= 9705 5
imp 9706 89
all 9707
imp 9708 89
= 9698 5
imp 9710 89
all 9711
imp 9712 89
imp 9709 9713
imp 9704 9714
* 1795 132
+ 9716 517
s 9717
+ 9718 1
= 9719 17
imp 9720 89
all 9721
imp 9722 89
= 9719 5
imp 9724 89
all 9725
imp 9726 89
imp 113 9727
imp 9723 9728
all 9729
s 574
spec 130 9731 1520
spec 9730 577 9732
spec 9715 574 9733
+ 9496 568
+ 9735 1
= 9736 9512
imp 9737 89
all 9738
imp 9739 89
= 9680 9735
imp 9741 89
all 9742
imp 9743 89
+ 9695 1371
= 9698 9745
imp 9746 89
all 9747
imp 9748 89
+ 9745 1
= 9750 5
imp 9751 89
all 9752
imp 9753 89
imp 9754 9713
imp 9749 9755
+ 573 566
spec 9730 9757 9732
spec 9756 577 9758
+ 9496 566
+ 9760 1
= 9761 9735
imp 9762 89
all 9763
imp 9764 89
= 9680 9760
imp 9766 89
all 9767
imp 9768 89
+ 9695 568
= 9698 9770
imp 9771 89
all 9772
imp 9773 89
+ 9770 1
= 9775 5
imp 9776 89
all 9777
imp 9778 89
imp 9779 9713
imp 9774 9780
+ 573 288
spec 9730 9782 9732
spec 9781 9757 9783
= 9731 9782
= 9679 1
imp 9786 9713
spec 115 9731 1520
spec 9787 9782 9788
= 1 9760
addS 573 117
law 9791
refl 9782
law 9793
subst 9790 9782 9731 9792 9794
mp 9785 9789 9795
mp 9769 9784 9796
+ 9496 1
= 9798 9496
imp 9799 89
all 9800
imp 9801 89
+ 9695 1
= 9803 9695
imp 9804 89
all 9805
imp 9806 89
+ 9695 5
= 9775 9808
imp 9809 89
all 9810
imp 9811 89
imp 6026 9812
imp 9807 9813
+ 9716 1
= 9815 9716
imp 9816 89
all 9817
imp 9818 89
+ 9716 17
+ 9820 1
+ 9716 5
= 9821 9822
imp 9823 89
all 9824
imp 9825 89
imp 113 9826
imp 9819 9827
all 9828
* 1960 369
+ 9830 1
= 9831 117
imp 9832 89
all 9833
imp 9834 89
+ 9830 17
+ 9836 1
= 9837 140
imp 9838 89
all 9839
imp 9840 89
imp 113 9841
imp 9835 9842
all 9843
all 9844
spec 149 573 1520
spec 9845 573 9846
spec 9829 288 9847
spec 9814 566 9848
spec 97 573 1520
mp 9802 9849 9850
mp 572 9851 1520
mp 9765 9797 9852
mp 9744 9759 9853
+ 8176 1
= 9855 9512
imp 9856 89
all 9857
imp 9858 89
= 9736 8176
imp 9860 89
all 9861
imp 9862 89
= 9750 9699
imp 9864 89
all 9865
imp 9866 89
+ 9699 1
= 9868 5
imp 9869 89
all 9870
imp 9871 89
imp 9872 9754
imp 9867 9873
+ 9716 1795
+ 9875 1
= 9876 17
imp 9877 89
all 9878
imp 9879 89
= 9876 5
imp 9881 89
all 9882
imp 9883 89
imp 113 9884
imp 9880 9885
all 9886
spec 130 9757 1520
spec 9887 576 9888
spec 9874 577 9889
* 568 173
+ 9891 1
= 9892 8176
imp 9893 89
all 9894
imp 9895 89
= 9736 9891
imp 9897 89
all 9898
imp 9899 89
* 1371 288
= 9750 9901
imp 9902 89
all 9903
imp 9904 89
+ 9901 1
= 9906 5
imp 9907 89
all 9908
imp 9909 89
imp 9910 9754
imp 9905 9911
* 566 6
spec 9887 9913 9888
spec 9912 576 9914
= 9757 9913
= 9735 1
imp 9917 9754
spec 115 9757 1520
spec 9918 9913 9919
= 1 9891
mulS 566 5
law 9922
refl 9913
law 9924
subst 9921 9913 9757 9923 9925
mp 9916 9920 9926
mp 9900 9915 9927
= 1794 568
imp 9929 89
all 9930
imp 9931 89
= 3172 1371
imp 9933 89
all 9934
imp 9935 89
= 9906 8322
imp 9937 89
all 9938
imp 9939 89
imp 5998 9940
imp 9936 9941
= 3256 1795
imp 9943 89
all 9944
imp 9945 89
* 1795 17
+ 9947 1
= 9948 8515
imp 9949 89
all 9950
imp 9951 89
imp 113 9952
imp 9946 9953
all 9954
= 3898 117
imp 9956 89
all 9957
imp 9958 89
* 1960 17
+ 9960 1
= 9961 153
imp 9962 89
all 9963
imp 9964 89
imp 113 9965
imp 9959 9966
all 9967
all 9968
spec 162 566 1520
spec 9969 566 9970
spec 9955 6 9971
spec 9942 1 9972
spec 97 566 1520
mp 9932 9973 9974
mp 191 9975 1520
mp 9896 9928 9976
mp 9863 9890 9977
= 577 577
spec 9857 17 1520
mp 9979 9980 9619
intro 9981
mp 9859 9978 9982
mp 9740 9854 9983
mp 9694 9734 9984
= 577 574
= 9512 1
imp 9987 9709
spec 115 577 1520
spec 9988 574 9989
= 1 9497
refl 574
law 9992
subst 9991 574 369 1520 9993
subst 9987 369 574 9994 1520
mp 9986 9990 9995
mp 9690 9985 9996
mp 9684 9685 9997
intro 9998
imp 209 89
spec 564 1 1520
spec 563 5 10001
mp 10000 10002 1520
mp 191 9999 10003
intro 10004
dne 10005
intro 10006
intro 10007
intro 10008
gen 10009
gen 10010
gen 10011
gen 10012
gen 10013
gen 10014
mp 587 9678 10015
intro 10016
imp 1265 89
spec 215 1 1520
spec 214 5 10019
mp 209 10020 7979
imp 962 126
spec 115 5 1520
spec 10022 1 10023
subst 1265 1 5 1520 2992
mp 109 10024 10025
mp 113 1520 10026
intro 10027
mp 10018 10021 10028
intro 10029
gen 10030
gen 10031
mp 565 10017 10032
intro 10033
+ 5 322
= 10035 132
spec 9008 322 1520
* 5 433
+ 17 10038
= 10039 1
spec 5432 322 5433
subst 10040 323 132 9461 10041
mp 10036 10037 10042
intro 10043
mp 9010 1520 10044
intro 10045
gen 10046
mp 326 9456 10047
intro 10048
dne 10049
intro 10050
gen 10051
gen 10052
gen 10053
gen 10054
mp 562 10034 10055
intro 10056
s 5913
* 10058 1
* 1213 17
s 10060
= 10059 10061
imp 10062 89
all 10063
imp 10064 89
imp 914 10065
all 10066
imp 10067 89
all 10068
imp 209 373
imp 234 10070
all 10071
* 6 517
s 10073
* 10074 1
* 8569 17
s 10076
= 10075 10077
imp 10078 89
all 10079
imp 10080 89
imp 428 10081
all 10082
imp 10083 89
all 10084
imp 10085 89
imp 10072 10086
imp 364 10087
spec 447 17 1520
spec 10088 5 10089
mp 498 10090 1520
mp 505 10091 1520
+ 1218 117
= 5 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 9335 10098
imp 10099 89
imp 704 8464
imp 688 10101
all 10102
all 10103
imp 10104 89
imp 10100 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
s 9458
* 432 369
+ 10112 17
* 10111 10113
+ 369 10114
= 10115 467
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 465 10120
imp 10121 89
* 2690 117
s 10123
* 2689 524
+ 10125 132
* 10124 10126
+ 524 10127
= 10128 526
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 523 10133
imp 10134 89
imp 533 10135
imp 516 10136
all 10137
all 10138
imp 10139 89
imp 10122 10140
imp 10141 89
s 313
* 307 132
+ 10144 5
* 10143 10145
+ 132 10146
spec 10108 10147 1520
= 25 432
imp 10149 89
all 10150
imp 10151 89
imp 126 9144
spec 180 5 1520
spec 10153 307 10154
= 133 432
imp 10156 89
all 10157
imp 10158 89
= 25 132
imp 10160 89
all 10161
imp 10162 89
imp 7014 126
imp 5824 10164
spec 6954 117 6955
spec 10165 307 10166
mp 10163 10167 1520
* 51 132
+ 10169 1
= 10170 432
imp 10171 89
all 10172
imp 10173 89
= 133 10169
imp 10175 89
all 10176
imp 10177 89
= 4560 1182
imp 10179 89
all 10180
imp 10181 89
+ 1182 1
= 10183 5
imp 10184 89
all 10185
imp 10186 89
imp 10187 7014
imp 10182 10188
= 5829 17
imp 10190 89
all 10191
imp 10192 89
imp 113 5833
imp 10193 10194
all 10195
* 51 117
spec 130 117 1520
spec 10196 10197 10198
spec 10189 307 10199
= 117 10197
spec 7854 10197 7855
= 1 10169
spec 56 117 1520
refl 10197
law 10205
subst 10203 10197 117 10204 10206
mp 10201 10202 10207
mp 10178 10200 10208
= 10183 573
imp 10210 89
all 10211
imp 10212 89
imp 7014 10213
imp 5776 10214
= 221 568
imp 10216 89
all 10217
imp 10218 89
* 51 17
+ 10220 1
= 10221 8176
imp 10222 89
all 10223
imp 10224 89
imp 113 10225
imp 10219 10226
all 10227
= 10221 153
imp 10229 89
all 10230
imp 10231 89
imp 113 10232
imp 498 10233
all 10234
all 10235
spec 162 51 1520
spec 10236 173 10237
spec 10228 117 10238
spec 10215 117 10239
spec 225 17 1520
mp 5772 10240 10241
mp 2736 10242 2738
mp 10174 10209 10243
mp 10159 10168 10244
mp 10152 10155 10245
mp 465 1520 10246
* 1 10145
+ 10248 132
* 10249 308
+ 10250 5
= 10147 10251
spec 10117 10249 1520
s 475
* 10254 10113
+ 369 10255
* 1 10113
+ 10257 369
* 10258 433
+ 10259 17
= 10256 10260
s 9336
* 1212 517
+ 10263 5
* 10262 10264
+ 517 10265
* 1 10264
+ 10267 517
* 10268 1213
+ 10269 5
= 10266 10270
all 10271
s 9355
* 2689 17
+ 10274 5
* 10273 10275
+ 17 10276
* 1 10275
+ 10278 17
* 10279 2690
+ 10280 5
= 10277 10281
all 10282
all 10283
spec 460 307 1520
spec 10284 132 10285
spec 10272 5 10286
spec 10261 1 10287
mp 10252 10253 10288
intro 10289
mp 10119 10247 10290
intro 10291
mp 10122 1520 10292
= 9398 10127
imp 10294 89
all 10295
imp 10296 89
= 695 8932
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 8930 10302
imp 10303 89
* 8926 1
= 10305 5
imp 10306 89
all 10307
imp 10308 89
+ 695 5
= 10310 8932
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 8930 10315
imp 10316 89
imp 10309 10317
imp 10304 10318
+ 10263 117
* 10061 10320
* 566 695
s 10322
= 174 10323
imp 10324 89
all 10325
imp 10326 89
* 1 10323
+ 10328 17
= 1254 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10327 10334
imp 10335 89
* 10323 1
= 10337 5
imp 10338 89
all 10339
imp 10340 89
+ 1254 5
= 10342 10329
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
imp 10327 10347
imp 10348 89
imp 10341 10349
imp 10336 10350
all 10351
= 174 8606
imp 10353 89
all 10354
imp 10355 89
+ 8611 17
= 1231 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10356 10362
imp 10363 89
* 8606 1
= 10365 5
imp 10366 89
all 10367
imp 10368 89
+ 1231 5
= 10370 10357
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10356 10375
imp 10376 89
imp 10369 10377
imp 10364 10378
all 10379
all 10380
= 1238 467
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 465 10386
imp 10387 89
+ 1238 5
= 10389 467
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 465 10394
imp 10395 89
imp 479 10396
imp 10388 10397
all 10398
all 10399
all 10400
spec 493 517 1520
spec 10401 369 10402
spec 10381 5 10403
spec 10352 1 10404
spec 10319 10321 10405
mp 533 10406 1520
= 9398 10124
imp 10408 89
all 10409
imp 10410 89
* 1388 132
s 10412
= 10305 10413
imp 10414 89
all 10415
imp 10416 89
* 10413 5
= 10305 10418
imp 10419 89
all 10420
imp 10421 89
imp 10417 10422
= 10337 17
imp 10424 89
all 10425
imp 10426 89
= 10337 69
imp 10428 89
all 10429
imp 10430 89
imp 10427 10431
all 10432
spec 254 10058 1520
spec 10433 10061 10434
spec 10423 10320 10435
* 6 524
s 10437
* 10438 1
= 10439 10413
imp 10440 89
all 10441
imp 10442 89
imp 1552 10443
spec 10444 5 1520
mp 516 10445 1520
mp 10411 10436 10446
mp 10297 10407 10447
intro 10448
intro 10449
gen 10450
gen 10451
mp 10139 10293 10452
intro 10453
mp 10142 10148 10454
intro 10455
mp 10110 1520 10456
intro 10457
gen 10458
mp 10069 10092 10459
intro 10460
dne 10461
intro 10462
intro 10463
intro 10464
gen 10465
gen 10466
gen 10467
gen 10468
mp 557 10057 10469
intro 10470
mp 465 1520 1520
intro 10472
intro 10473
mp 473 1520 10474
intro 10475
dne 10476
mp 465 1520 10477
mp 471 1520 1520
intro 10479
intro 10480
mp 473 1520 10481
intro 10482
dne 10483
= 7039 10093
imp 10485 89
all 10486
imp 10487 89
= 9336 17
imp 10489 89
all 10490
+ 524 117
+ 2695 132
= 10492 10493
imp 10494 89
all 10495
imp 10496 89
* 8 1213
+ 10498 117
= 7039 10499
spec 10495 8 1520
* 18 2690
+ 10502 132
= 6426 10503
* 5 1213
+ 10505 117
= 1 524
refl 517
law 10508
subst 10507 517 10506 1520 10509
* 17 2690
+ 10511 132
+ 10512 1
= 10513 10503
* 2690 5
= 1 10515
refl 9336
law 10517
subst 10516 9336 17 1520 10518
subst 974 17 9336 10519 6171
+ 10512 10515
= 10521 1
* 1 4326
* 5 4326
+ 4509 117
+ 10524 10525
+ 5 10526
+ 4387 10527
+ 10523 10528
+ 1 10529
= 1 10503
= 10503 1
+ 10524 4509
+ 5 10533
+ 4387 10534
+ 10523 10535
+ 1 10536
+ 10537 117
* 369 517
* 5 10539
* 17 10539
+ 10541 4512
+ 17 10542
+ 4389 10543
+ 10540 10544
+ 5 10545
+ 10546 132
= 10547 1
+ 10536 117
+ 1 10549
+ 10545 132
+ 5 10551
= 10552 8
= 10551 1
+ 10535 117
+ 10523 10555
+ 10544 132
+ 10540 10557
+ 10540 1
= 10558 10559
= 10557 1
+ 10534 117
+ 4387 10562
+ 10543 132
+ 4389 10564
= 10565 4472
= 10564 1
+ 10533 117
+ 5 10568
+ 10542 132
+ 17 10570
= 10571 25
+ 10542 1
+ 10541 4551
= 10573 10574
* 517 524
* 117 10576
+ 10577 5
+ 10578 1
+ 10577 8
= 10579 10580
all 10581
spec 23 10524 1520
spec 10582 4509 10583
spec 10575 117 10584
refl 10569
law 10586
subst 10572 10568 10526 10585 10587
+ 10543 1
+ 17 10573
= 10589 10590
+ 117 8
= 164 10592
all 10593
spec 23 5 1520
spec 10594 10533 10595
spec 10591 117 10596
subst 10567 10569 10527 10588 10597
refl 10563
law 10599
subst 10566 10562 10527 10598 10600
+ 10544 1
+ 4389 10589
= 10602 10603
+ 4706 1
+ 4705 8
= 10605 10606
all 10607
spec 23 4387 1520
spec 10608 10534 10609
spec 10604 117 10610
subst 10561 10563 10528 10601 10611
refl 10556
law 10613
subst 10560 10555 10528 10612 10614
+ 10545 1
+ 10540 10602
= 10616 10617
* 17 10576
+ 10619 5
+ 10620 1
+ 10619 8
= 10621 10622
all 10623
spec 23 10523 1520
spec 10624 10535 10625
spec 10618 117 10626
subst 10554 10556 10529 10615 10627
refl 10550
law 10629
subst 10553 10549 10529 10628 10630
+ 10546 1
+ 5 10616
= 10632 10633
spec 23 1 1520
spec 22 10536 10635
spec 10634 117 10636
subst 10548 10550 10530 10631 10637
= 10503 4487
= 10502 1
+ 4326 369
+ 51 10641
* 13 10642
+ 10539 517
+ 51 10644
* 6855 10645
= 10646 1
+ 10523 4387
+ 1 10648
+ 10649 10534
+ 10540 4389
+ 5 10651
+ 10652 10543
= 10653 1
+ 10648 10534
+ 1 10655
+ 10651 10543
+ 5 10657
= 10658 8
+ 10651 1
+ 10540 4472
= 10660 10661
spec 10624 4387 10625
spec 10662 10534 10663
refl 10656
law 10665
subst 10659 10655 10536 10664 10666
+ 10652 1
+ 5 10660
= 10668 10669
spec 22 10648 10635
spec 10670 10534 10671
subst 10654 10656 10537 10667 10672
* 1 10642
* 5 10642
+ 10674 10675
* 5 10645
* 17 10645
+ 10677 10678
= 10679 1
+ 10649 10675
+ 10652 10678
= 10682 10668
= 10678 1
* 5 51
* 5 10641
+ 10685 10686
* 17 51
* 17 10644
+ 10688 10689
= 10690 1
+ 5 10686
+ 17 10689
= 10693 25
+ 10539 1
* 17 10695
+ 10541 70
= 10696 10697
* 117 8
+ 153 243
= 10699 10700
all 10701
spec 74 5 1520
spec 10702 4326 10703
spec 10698 369 10704
refl 10692
law 10706
subst 10694 10686 10533 10705 10707
+ 1 10689
= 10690 10709
spec 53 5 1520
refl 10687
law 10712
subst 10710 10685 5 10711 10713
subst 10691 10692 10534 10708 10714
* 17 221
+ 10688 70
= 10716 10717
spec 10702 51 10703
spec 10718 10641 10719
subst 10684 10687 10534 10715 10720
refl 10681
law 10722
subst 10683 10675 10534 10721 10723
+ 1 10678
= 10679 10725
= 10677 1
* 1 10641
+ 52 10728
* 5 10644
+ 10685 10730
= 10731 1
+ 1 10728
+ 5 10730
= 10734 8
* 5 10695
+ 10540 59
= 10736 10737
spec 74 1 1520
spec 73 4326 10739
spec 10738 369 10740
refl 10733
law 10742
subst 10735 10728 10648 10741 10743
+ 1 10730
= 10731 10745
spec 53 1 1520
refl 10729
law 10748
subst 10746 52 1 10747 10749
subst 10732 10733 10649 10744 10750
* 5 221
+ 10685 59
= 10752 10753
spec 73 51 10739
spec 10754 10641 10755
subst 10727 10729 10649 10751 10756
refl 10676
law 10758
subst 10726 10674 10649 10757 10759
subst 10680 10681 10650 10724 10760
* 6855 1
+ 59 70
= 10762 10763
spec 80 1 1520
spec 79 5 10765
spec 10764 10642 10766
subst 10647 10676 10650 10761 10767
subst 10647 10650 10537 10673 10768
* 13 1213
* 6855 2690
= 10771 10762
= 2690 1
+ 10641 51
+ 10644 51
= 10775 1
+ 51 369
+ 4326 10777
+ 10539 221
+ 51 10695
= 10779 10780
+ 10576 8
+ 10576 1
+ 5 10783
= 10782 10784
all 10785
spec 34 4326 1520
spec 10786 51 10787
spec 10781 369 10788
+ 369 51
+ 4326 10790
+ 517 51
+ 10539 10792
= 10793 10695
spec 6499 51 6500
refl 10791
law 10796
subst 10794 10790 10777 10795 10797
+ 10644 1
+ 10539 5829
= 10799 10800
+ 10576 5
+ 10802 1
= 10803 10782
all 10804
spec 23 4326 1520
spec 10805 369 10806
spec 10801 51 10807
subst 10776 10791 10778 10798 10808
subst 10776 10778 10642 10789 10809
s 10641
= 1 10775
+ 10641 0
s 10813
+ 10644 0
s 10815
= 10816 198
add0 10641
law 10818
refl 10814
law 10820
subst 10817 10813 10641 10819 10821
addS 10641 0
law 10823
subst 10776 10814 10811 10822 10824
refl 10774
law 10826
subst 10812 10774 10811 10825 10827
= 2690 198
= 2689 1
+ 51 132
* 10831 369
* 10777 517
= 10833 1
+ 369 4326
spec 6499 4326 6500
+ 1182 4326
* 51 517
+ 10838 10539
+ 1 10539
= 10839 10840
spec 56 369 1520
refl 10837
law 10843
subst 10841 1182 369 10842 10844
* 10777 1
+ 55 770
= 10846 10847
+ 51 5
* 10849 1
+ 55 59
= 10850 10851
all 10852
spec 80 51 1520
spec 10853 132 10854
spec 10848 369 10855
subst 10834 10837 10835 10845 10856
subst 10834 10835 10641 10836 10857
= 2689 4380
= 568 1
+ 132 51
spec 4562 51 4563
= 1 10790
= 10790 1
s 7288
+ 369 0
s 10866
= 10867 198
add0 132
law 10869
refl 10865
law 10871
subst 10868 7288 132 10870 10872
addS 132 0
law 10874
subst 10864 10865 566 10873 10875
refl 10861
law 10877
subst 10863 10861 566 10876 10878
subst 10860 10861 10831 10862 10879
refl 1212
law 10881
subst 10859 566 10831 10880 10882
subst 10830 10832 10641 10858 10883
refl 1213
law 10885
subst 10829 1212 10641 10884 10886
subst 10773 10811 10774 10828 10887
subst 10773 10774 10642 10810 10888
refl 10770
law 10890
subst 10772 1213 10642 10889 10891
= 10502 2695
refl 10498
law 10894
subst 10893 8 13 7732 10895
subst 10640 10770 10643 10892 10896
subst 10640 10643 10537 10769 10897
refl 10499
law 10899
subst 10639 10498 10537 10898 10900
subst 10532 10538 10530 10638 10901
subst 10531 10499 10530 10902 10900
+ 10527 10649
+ 4512 132
+ 10541 10905
+ 17 10906
+ 10907 10652
= 10908 1
+ 4387 10526
+ 10523 10910
+ 1 10911
+ 5 10912
+ 4389 10906
+ 10540 10914
+ 5 10915
+ 17 10916
= 10917 1
+ 5 10911
+ 1 10919
+ 17 10915
+ 5 10921
= 10922 8
= 10921 1
+ 5 10910
+ 10523 10925
+ 17 10914
+ 10540 10927
= 10928 10559
+ 17 4472
+ 4389 25
= 10930 10931
+ 5 118
= 10592 10933
all 10934
spec 34 5 1520
spec 10935 4387 10936
spec 10932 10526 10937
refl 10926
law 10939
subst 10929 10925 10528 10938 10940
+ 17 10559
+ 10540 25
= 10942 10943
spec 10935 10523 10936
spec 10944 10910 10945
subst 10924 10926 10529 10941 10946
refl 10920
law 10948
subst 10923 10919 10529 10947 10949
spec 10935 1 10936
spec 32 10911 10951
subst 10918 10920 10530 10950 10952
+ 10526 10649
+ 5 10954
+ 10906 10652
+ 17 10956
= 10957 25
= 10956 1
+ 4387 10525
+ 10523 10960
+ 1 10961
+ 10524 10962
+ 4389 10905
+ 10540 10964
+ 5 10965
+ 10541 10966
= 10967 1
+ 10524 10961
+ 1 10969
+ 10541 10965
+ 5 10971
= 10972 8
= 10971 1
+ 10524 10960
+ 10523 10975
+ 10541 10964
+ 10540 10977
= 10978 10559
+ 10541 4472
+ 10541 1
+ 4389 10981
= 10980 10982
+ 10577 1
+ 5 10984
= 10580 10985
all 10986
spec 34 10524 1520
spec 10987 4387 10988
spec 10983 10525 10989
refl 10976
law 10991
subst 10979 10975 10910 10990 10992
+ 10541 10559
+ 10540 10981
= 10994 10995
spec 10987 10523 10988
spec 10996 10960 10997
subst 10974 10976 10911 10993 10998
refl 10970
law 11000
subst 10973 10969 10911 10999 11001
+ 10541 8
+ 5 10981
= 11003 11004
spec 10987 1 10988
spec 11005 10961 11006
subst 10968 10970 10912 11002 11007
+ 10525 10649
+ 10524 11009
+ 10905 10652
+ 10541 11011
= 11012 10981
= 11011 1
+ 10523 4432
+ 1 11015
+ 4509 11016
+ 10540 4434
+ 5 11018
+ 4512 11019
= 11020 1
+ 4509 11015
+ 1 11022
+ 4512 11018
+ 5 11024
= 11025 8
= 11024 1
+ 4509 4432
+ 10523 11028
+ 4512 4434
+ 10540 11030
= 11031 10559
+ 4512 4472
+ 4389 4551
= 11033 11034
+ 4757 8
+ 4757 1
+ 5 11037
= 11036 11038
all 11039
spec 34 4509 1520
spec 11040 4387 11041
spec 11035 117 11042
refl 11029
law 11044
subst 11032 11028 10960 11043 11045
+ 4512 10559
+ 10540 4551
= 11047 11048
spec 11040 10523 11041
spec 11049 4432 11050
subst 11027 11029 10961 11046 11051
refl 11023
law 11053
subst 11026 11022 10961 11052 11054
+ 4512 8
+ 5 4551
= 11056 11057
spec 11040 1 11041
spec 11058 11015 11059
subst 11021 11023 10962 11055 11060
+ 117 10649
+ 4509 11062
+ 132 10652
+ 4512 11064
= 11065 4551
= 11064 1
+ 117 10648
+ 1 11068
+ 132 10651
+ 5 11070
= 11071 8
= 11070 1
+ 10523 4486
+ 10540 7431
= 11075 10559
refl 11074
law 11077
subst 11076 4486 4432 4490 11078
+ 132 10559
+ 10540 133
= 11080 11081
+ 369 8
+ 5 4560
= 11083 11084
all 11085
spec 34 117 1520
spec 11086 10523 11087
spec 11082 4387 11088
subst 11073 11074 11015 11079 11089
refl 11069
law 11091
subst 11072 11068 11015 11090 11092
spec 11086 1 11087
spec 7425 10648 11094
subst 11067 11069 11016 11093 11095
refl 11063
law 11097
subst 11066 11062 11016 11096 11098
+ 10905 1
+ 4512 133
= 11100 11101
+ 4758 1
= 11103 11036
all 11104
spec 23 4509 1520
spec 11105 117 11106
spec 11102 10649 11107
subst 11014 11063 11017 11099 11108
subst 11014 11017 10962 11061 11109
refl 11010
law 11111
subst 11013 11009 10962 11110 11112
+ 10906 1
+ 10541 11100
= 11114 11115
spec 10582 10525 10583
spec 11116 10649 11117
subst 10959 11010 10963 11113 11118
subst 10959 10963 10912 11008 11119
refl 10955
law 11121
subst 10958 10954 10912 11120 11122
+ 10907 1
+ 17 11114
= 11124 11125
spec 10594 10526 10595
spec 11126 10649 11127
subst 10909 10955 10913 11123 11128
subst 10909 10913 10530 10953 11129
+ 10527 9336
+ 10907 10515
= 11132 11124
= 10515 1
* 10642 1
* 10645 5
= 11136 1
* 10641 1
+ 55 11138
* 51 5
* 10644 5
+ 11140 11141
= 11142 1
+ 1 11138
+ 5 11141
= 11145 8
= 11141 1
* 4326 1
+ 11148 770
* 10539 5
+ 11150 1086
= 11151 1
+ 10523 770
+ 10540 1086
= 11154 10559
refl 11153
law 11156
subst 11155 770 4387 4400 11157
= 11151 7999
= 11150 1
* 132 4387
* 369 4389
= 11162 1
* 4668 369
* 4509 1
* 5 770
= 11165 11166
spec 85 132 4393
spec 11167 369 11168
* 795 369
* 767 517
= 11171 4380
spec 4740 1 4741
refl 11170
law 11174
subst 11172 795 4668 11173 11175
= 1 11171
* 767 1
* 369 59
= 11178 11179
all 4407
spec 86 132 1520
spec 11181 1 11182
spec 11180 369 11183
subst 11177 11170 11161 11184 11175
subst 11163 11170 11164 11176 11185
subst 11163 11164 10523 11169 11186
* 132 770
* 369 1086
= 11189 770
refl 11188
law 11191
subst 11190 770 4387 4400 11192
* 10539 1
* 369 1088
= 11194 11195
spec 11181 369 11182
spec 11196 1 11197
subst 11160 11188 11161 11193 11198
subst 11160 11161 10523 11187 11199
refl 11149
law 11201
subst 11159 11148 10523 11200 11202
subst 11152 11153 10648 11158 11203
* 10644 1
+ 11194 1088
= 11205 11206
* 10802 1
* 10576 1
+ 11209 59
= 11208 11210
all 11211
spec 80 4326 1520
spec 11212 369 11213
spec 11207 1 11214
subst 11147 11149 10648 11204 11215
refl 11144
law 11217
subst 11146 11138 10648 11216 11218
+ 1 11141
= 11142 11220
spec 56 1 1520
refl 11139
law 11223
subst 11221 55 1 11222 11224
subst 11143 11144 10649 11219 11225
* 10645 1
+ 55 11205
= 11227 11228
spec 10853 10641 10854
spec 11229 1 11230
subst 11137 11139 10649 11226 11231
= 10515 64
subst 11233 1213 10642 10889 10518
subst 11134 11135 10649 11232 11234
refl 11131
law 11236
subst 11133 9336 10649 11235 11237
+ 1 10515
= 10521 11239
= 10512 1
= 10512 4487
= 10511 1
= 10511 70
refl 10505
law 11245
subst 11244 1213 10642 10889 11246
subst 11243 10675 10534 10721 11247
refl 10506
law 11249
subst 11242 10505 10534 11248 11250
subst 11241 10562 10527 10598 11251
+ 10506 9336
refl 11253
law 11254
subst 11240 10506 10527 11252 11255
subst 10522 11131 10904 11238 11256
subst 10522 10904 10530 11130 11257
subst 10522 10530 10499 10903 11258
subst 10514 9336 17 10520 11259
subst 10504 10506 517 10510 11260
mp 10500 10501 11261
intro 11262
mp 10497 1520 11263
intro 11264
gen 11265
mp 10491 1520 11266
intro 11267
dne 11268
mp 10488 1520 11269
intro 11270
gen 11271
mp 470 10484 11272
intro 11273
dne 11274
mp 484 10478 11275
intro 11276
intro 11277
intro 11278
gen 11279
gen 11280
gen 11281
gen 11282
gen 11283
mp 494 10471 11284
intro 11285
* 671 947
+ 117 11287
= 11288 1
* 1 4373
* 1 1125
* 117 117
* 17 11292
* 1 11293
+ 17 1125
+ 5 11295
+ 11294 11296
+ 11291 11297
+ 11290 11298
+ 64 11299
* 5 947
+ 11301 117
* 11302 566
+ 11303 17
= 1 11304
= 11304 1
+ 11294 11295
+ 11291 11307
+ 11290 11308
+ 64 11309
+ 11310 5
* 5 1123
* 5 4315
* 132 132
* 117 11314
* 5 11315
+ 117 4315
+ 11316 11317
+ 11313 11318
+ 11312 11319
+ 4523 11320
+ 11321 17
= 11322 1
+ 11309 5
+ 64 11324
+ 11320 17
+ 4523 11326
+ 4523 1
= 11327 11328
= 11326 1
+ 11308 5
+ 11290 11331
+ 11319 17
+ 11312 11333
+ 11312 1
= 11334 11335
= 11333 1
+ 11307 5
+ 11291 11338
+ 11318 17
+ 11313 11340
+ 11313 1
= 11341 11342
= 11340 1
+ 11295 5
+ 11294 11345
+ 11317 17
+ 11316 11347
+ 11316 1
= 11348 11349
= 11347 1
+ 5 1125
+ 17 11352
+ 117 25
+ 17 118
= 11354 11355
spec 7426 5 7427
spec 11356 1125 11357
+ 1125 5
+ 17 11359
+ 4315 17
+ 117 11361
= 11362 118
spec 4366 5 4367
refl 11360
law 11365
subst 11363 11359 11352 11364 11366
+ 11317 1
+ 117 4364
= 11368 11369
spec 7441 1125 7442
spec 11370 5 11371
subst 11351 11360 11353 11367 11372
subst 11351 11353 11296 11358 11373
refl 11346
law 11375
subst 11350 11345 11296 11374 11376
+ 11318 1
+ 11316 11368
= 11378 11379
* 369 369
* 132 11381
* 17 11382
+ 11383 5
+ 11384 1
+ 11383 8
= 11385 11386
all 11387
spec 23 11294 1520
spec 11388 11295 11389
spec 11380 5 11390
subst 11344 11346 11297 11377 11391
refl 11339
law 11393
subst 11343 11338 11297 11392 11394
+ 11319 1
+ 11313 11378
= 11396 11397
* 17 4326
+ 11399 5
+ 11400 1
+ 11399 8
= 11401 11402
all 11403
spec 23 11291 1520
spec 11404 11307 11405
spec 11398 5 11406
subst 11337 11339 11298 11395 11407
refl 11332
law 11409
subst 11336 11331 11298 11408 11410
+ 11320 1
+ 11312 11396
= 11412 11413
* 17 4313
+ 11415 5
+ 11416 1
+ 11415 8
= 11417 11418
all 11419
spec 23 11290 1520
spec 11420 11308 11421
spec 11414 5 11422
subst 11330 11332 11299 11411 11423
refl 11325
law 11425
subst 11329 11324 11299 11424 11426
+ 11321 1
+ 4523 11412
= 11428 11429
+ 11359 1
+ 1125 8
= 11431 11432
all 11433
spec 23 64 1520
spec 11434 11309 11435
spec 11430 5 11436
subst 11323 11325 11300 11427 11437
= 11304 42
= 11303 1
+ 11291 17
+ 64 11441
+ 51 117
* 11442 11443
+ 11313 117
+ 4523 11445
* 11446 10831
= 11447 1
+ 64 11290
+ 11449 11308
+ 4523 11312
+ 11451 1
+ 4523 11335
= 11452 11453
spec 11434 11290 11435
spec 11454 11308 11455
* 64 11443
* 11441 11443
+ 11457 11458
* 4523 10831
* 11445 10831
+ 11460 11461
= 11462 1
+ 11449 11458
+ 11451 11461
= 11465 11452
= 11461 1
+ 11291 11294
+ 11468 11295
+ 11313 11316
+ 11470 1
+ 11313 11349
= 11471 11472
spec 11404 11294 11405
spec 11473 11295 11474
* 11291 11443
* 17 11443
+ 11476 11477
* 11313 10831
* 117 10831
+ 11479 11480
= 11481 1
+ 11468 11477
+ 11470 11480
= 11484 11471
= 11480 1
+ 10688 1125
* 117 51
+ 11488 4315
= 11489 4365
spec 53 17 1520
refl 11487
law 11492
subst 11490 10688 17 11491 11493
* 117 221
+ 11488 243
= 11495 11496
spec 4479 51 4480
spec 11497 117 11498
subst 11486 11487 11295 11494 11499
refl 11483
law 11501
subst 11485 11477 11295 11500 11502
+ 1 11480
= 11481 11504
= 11479 1
* 11291 51
* 11291 117
+ 11507 11508
* 11313 51
* 11313 132
+ 11510 11511
= 11512 1
+ 11291 11508
+ 11313 11511
= 11515 11342
= 11511 1
* 1125 117
* 1 11518
* 4315 132
* 5 11520
= 11521 59
* 4315 1
* 117 795
= 11523 11524
spec 4462 117 4463
spec 11525 117 11526
refl 11519
law 11528
subst 11522 11518 11293 11527 11529
* 11313 1
* 5 11523
= 11531 11532
spec 85 1125 4393
spec 11533 117 11534
subst 11517 11519 11294 11530 11535
refl 11514
law 11537
subst 11516 11508 11294 11536 11538
+ 1 11511
= 11512 11540
spec 53 11291 1520
refl 11509
law 11543
subst 11541 11507 11291 11542 11544
subst 11513 11514 11468 11539 11545
* 11313 221
+ 11510 11531
= 11547 11548
* 11399 8
* 11399 5
* 11399 1
+ 11551 11552
= 11550 11553
all 11554
spec 74 11291 1520
spec 11555 51 11556
spec 11549 117 11557
subst 11506 11509 11468 11546 11558
refl 11478
law 11560
subst 11505 11476 11468 11559 11561
subst 11482 11483 11469 11503 11562
* 11445 1
+ 11531 243
= 11564 11565
* 11400 1
+ 11552 59
= 11567 11568
all 11569
spec 80 11291 1520
spec 11570 17 11571
spec 11566 11443 11572
subst 11467 11478 11469 11563 11573
subst 11467 11469 11308 11475 11574
refl 11464
law 11576
subst 11466 11458 11308 11575 11577
+ 1 11461
= 11462 11579
= 11460 1
* 64 51
* 64 117
+ 11582 11583
* 4523 51
* 4523 132
+ 11585 11586
= 11587 1
+ 64 11583
+ 4523 11586
= 11590 11328
* 4523 1
* 5 70
= 11592 11593
spec 85 5 4393
spec 11594 117 11595
refl 11589
law 11597
subst 11591 11583 11290 11596 11598
+ 1 11586
= 11587 11600
spec 53 64 1520
refl 11584
law 11603
subst 11601 11582 64 11602 11604
subst 11588 11589 11449 11599 11605
* 4523 221
+ 11585 11592
= 11607 11608
* 1125 8
* 1125 5
+ 11611 4525
= 11610 11612
all 11613
spec 74 64 1520
spec 11614 51 11615
spec 11609 117 11616
subst 11581 11584 11449 11606 11617
refl 11459
law 11619
subst 11580 11457 11449 11618 11620
subst 11463 11464 11450 11578 11621
* 11446 1
+ 11592 11564
= 11623 11624
* 11359 1
+ 4525 59
= 11626 11627
all 11628
spec 80 64 1520
spec 11629 11441 11630
spec 11625 11443 11631
subst 11448 11459 11450 11622 11632
subst 11448 11450 11310 11456 11633
* 11442 288
* 11446 566
= 11636 11623
= 566 1
+ 117 51
spec 4488 51 4489
= 1 10861
= 10861 1
s 5188
= 10865 198
refl 11643
law 11645
subst 11644 5188 117 5190 11646
addS 117 0
law 11648
subst 11642 11643 288 11647 11649
refl 11639
law 11651
subst 11641 11639 288 11650 11652
subst 11638 11639 11443 11640 11653
refl 11635
law 11655
subst 11637 288 11443 11654 11656
* 1 566
= 11303 11658
= 11302 1
+ 64 11291
+ 11661 17
+ 4523 11313
+ 11663 1
+ 4523 11342
= 11664 11665
spec 11434 11291 11435
spec 11666 17 11667
= 11302 6426
= 11301 1
* 1 11352
* 5 25
+ 4523 59
= 11672 11673
spec 73 5 10739
spec 11674 1125 11675
= 11301 59
= 947 1
= 947 42
refl 450
law 11680
subst 11679 353 1125 4671 11681
subst 11678 11359 11352 11364 11682
refl 453
law 11684
subst 11677 450 11352 11683 11685
subst 11670 11671 11661 11676 11686
refl 454
law 11688
subst 11669 453 11661 11687 11689
subst 11660 11662 11442 11668 11690
refl 455
law 11692
subst 11659 454 11442 11691 11693
subst 11440 11635 11444 11657 11694
subst 11440 11444 11310 11634 11695
refl 456
law 11697
subst 11439 455 11310 11696 11698
subst 11306 11311 11300 11438 11699
subst 11305 456 11300 11700 11698
+ 11294 11352
+ 11291 11702
+ 11290 11703
+ 64 11704
+ 17 11705
+ 17 4315
+ 11316 11707
+ 11313 11708
+ 11312 11709
+ 4523 11710
+ 117 11711
= 11712 1
+ 17 11704
+ 64 11714
+ 117 11710
+ 4523 11716
= 11717 11328
= 11716 1
+ 17 11703
+ 11290 11720
+ 117 11709
+ 11312 11722
= 11723 11335
= 11722 1
+ 17 11702
+ 11291 11726
+ 117 11708
+ 11313 11728
= 11729 11342
= 11728 1
+ 11294 11353
+ 117 11707
+ 11316 11733
= 11734 11349
refl 11732
law 11736
subst 11735 11353 11296 11358 11737
+ 117 11349
+ 11316 118
= 11739 11740
spec 7426 11294 7427
spec 11741 11352 11742
subst 11731 11732 11297 11738 11743
refl 11727
law 11745
subst 11730 11726 11297 11744 11746
+ 117 11342
+ 11313 118
= 11748 11749
spec 7426 11291 7427
spec 11750 11702 11751
subst 11725 11727 11298 11747 11752
refl 11721
law 11754
subst 11724 11720 11298 11753 11755
+ 117 11335
+ 11312 118
= 11757 11758
spec 7426 11290 7427
spec 11759 11703 11760
subst 11719 11721 11299 11756 11761
refl 11715
law 11763
subst 11718 11714 11299 11762 11764
+ 117 11328
+ 4523 118
= 11766 11767
spec 7426 64 7427
spec 11768 11704 11769
subst 11713 11715 11300 11765 11770
= 11288 118
= 11287 1
+ 1 4398
+ 51 11774
* 11775 11352
* 5 132
+ 5 11777
+ 51 11778
* 11779 11707
= 11780 1
+ 11290 11468
+ 64 11782
+ 11352 11783
+ 11312 11470
+ 4523 11785
+ 11707 11786
= 11787 1
+ 11294 1125
+ 11291 11789
+ 11290 11790
+ 64 11791
+ 5 11792
+ 11316 4315
+ 11313 11794
+ 11312 11795
+ 4523 11796
+ 17 11797
= 11798 1
+ 5 11791
+ 64 11800
+ 17 11796
+ 4523 11802
= 11803 11328
= 11802 1
+ 5 11790
+ 11290 11806
+ 17 11795
+ 11312 11808
= 11809 11335
= 11808 1
+ 5 11789
+ 11291 11812
+ 17 11794
+ 11313 11814
= 11815 11342
+ 17 11349
+ 11316 25
= 11817 11818
spec 10935 11294 10936
spec 11819 1125 11820
refl 11813
law 11822
subst 11816 11812 11702 11821 11823
+ 17 11342
+ 11313 25
= 11825 11826
spec 10935 11291 10936
spec 11827 11789 11828
subst 11811 11813 11703 11824 11829
refl 11807
law 11831
subst 11810 11806 11703 11830 11832
+ 17 11335
+ 11312 25
= 11834 11835
spec 10935 11290 10936
spec 11836 11790 11837
subst 11805 11807 11704 11833 11838
refl 11801
law 11840
subst 11804 11800 11704 11839 11841
+ 17 11328
+ 4523 25
= 11843 11844
spec 10935 64 10936
spec 11845 11791 11846
subst 11799 11801 11705 11842 11847
+ 1125 11783
+ 5 11849
+ 4315 11786
+ 17 11851
= 11852 25
= 11851 1
+ 1125 11782
+ 64 11855
+ 4315 11785
+ 4523 11857
= 11858 11328
= 11857 1
+ 1125 11468
+ 11290 11861
+ 4315 11470
+ 11312 11863
= 11864 11335
= 11863 1
+ 1125 11294
+ 11291 11867
+ 4315 11316
+ 11313 11869
= 11870 11342
spec 4366 11294 4367
refl 11868
law 11873
subst 11871 11867 11789 11872 11874
+ 4315 11342
+ 11313 4364
= 11876 11877
+ 4326 8
+ 4326 1
+ 5 11880
= 11879 11881
all 11882
spec 34 1125 1520
spec 11883 11291 11884
spec 11878 11294 11885
subst 11866 11868 11790 11875 11886
refl 11862
law 11888
subst 11865 11861 11790 11887 11889
+ 4315 11335
+ 11312 4364
= 11891 11892
spec 11883 11290 11884
spec 11893 11468 11894
subst 11860 11862 11791 11890 11895
refl 11856
law 11897
subst 11859 11855 11791 11896 11898
+ 4315 11328
+ 4523 4364
= 11900 11901
spec 11883 64 11884
spec 11902 11782 11903
subst 11854 11856 11792 11899 11904
refl 11850
law 11906
subst 11853 11849 11792 11905 11907
+ 11707 1
+ 17 4364
= 11909 11910
spec 10594 1125 10595
spec 11911 11783 11912
subst 11788 11850 11793 11908 11913
subst 11788 11793 11705 11848 11914
* 51 11352
* 11774 11352
+ 11916 11917
* 51 11707
* 11778 11707
+ 11919 11920
= 11921 1
+ 11352 11917
+ 11707 11920
= 11924 11909
= 11920 1
+ 11290 11294
+ 11661 11927
+ 11312 11316
+ 11663 11929
= 11930 1
+ 11291 11927
+ 64 11932
+ 11313 11929
+ 4523 11934
= 11935 11328
+ 11313 11335
+ 11312 11342
= 11937 11938
+ 11399 1
+ 5 11940
= 11402 11941
all 11942
spec 34 11291 1520
spec 11943 11290 11944
spec 11939 11294 11945
refl 11933
law 11947
subst 11936 11932 11782 11946 11948
spec 11666 11927 11667
subst 11931 11933 11783 11949 11950
* 4398 11352
+ 11671 11952
* 5 11707
* 11777 11707
+ 11954 11955
= 11956 1
+ 11661 11952
+ 11663 11955
= 11959 11664
= 11955 1
* 4398 5
* 4398 1125
+ 11962 11963
* 11777 17
* 11777 4315
+ 11965 11966
= 11967 1
+ 11290 11963
+ 11312 11966
= 11970 11335
= 11966 1
* 117 1125
* 1 11973
* 132 4315
* 5 11975
= 11976 59
= 11975 1
* 353 117
* 946 132
= 11980 4668
refl 11979
law 11982
subst 11981 353 1125 4671 11983
= 1 11980
* 946 1
* 132 243
= 11986 11987
all 11180
spec 86 117 1520
spec 11989 17 11990
spec 11988 117 11991
subst 11985 11979 11973 11992 11983
subst 11978 11979 11518 11984 11993
subst 11978 11518 11293 11527 11994
refl 11974
law 11996
subst 11977 11973 11293 11995 11997
* 11777 1
* 5 795
= 11999 12000
spec 85 117 4393
spec 12001 1125 12002
subst 11972 11974 11294 11998 12003
refl 11969
law 12005
subst 11971 11963 11294 12004 12006
+ 1 11966
= 11967 12008
= 11965 1
* 1 153
* 5 151
= 12012 59
spec 4669 5 4670
refl 12011
law 12015
subst 12013 153 4373 12014 12016
spec 12001 5 12002
subst 12010 12011 11290 12017 12018
refl 11964
law 12020
subst 12009 11962 11290 12019 12021
subst 11968 11969 11927 12007 12022
* 11777 25
+ 11965 11999
= 12024 12025
* 4274 8
* 4274 5
* 4274 1
+ 12028 12029
= 12027 12030
all 12031
spec 74 4398 1520
spec 12032 5 12033
spec 12026 1125 12034
subst 11961 11964 11927 12023 12035
refl 11958
law 12037
subst 11960 11952 11927 12036 12038
+ 1 11955
= 11956 12040
refl 11953
law 12042
subst 12041 11671 11661 11676 12043
subst 11957 11958 11928 12039 12044
* 11778 1
+ 59 11999
= 12046 12047
spec 79 4398 10765
spec 12048 11352 12049
subst 11926 11953 11928 12045 12050
subst 11926 11928 11783 11951 12051
refl 11923
law 12053
subst 11925 11917 11783 12052 12054
+ 1 11920
= 11921 12056
= 11919 1
* 51 1125
+ 11140 12059
* 51 4315
+ 10220 12061
= 12062 1
+ 5 12059
+ 17 12061
= 12065 25
spec 56 1125 1520
refl 12064
law 12068
subst 12066 12059 1125 12067 12069
+ 1 12061
= 12062 12071
spec 56 5 1520
refl 12060
law 12074
subst 12072 11140 5 12073 12075
subst 12063 12064 11352 12070 12076
* 51 25
+ 10220 55
= 12078 12079
* 51 8
+ 11140 55
= 12081 12082
all 12083
spec 74 51 1520
spec 12084 5 12085
spec 12080 1125 12086
subst 12058 12060 11352 12077 12087
refl 11918
law 12089
subst 12057 11916 11352 12088 12090
subst 11922 11923 11784 12055 12091
* 11779 1
+ 55 12046
= 12093 12094
spec 10853 11774 10854
spec 12095 11352 12096
subst 11781 11918 11784 12092 12097
subst 11781 11784 11705 11915 12098
* 11775 450
* 11779 947
= 12101 12093
refl 12100
law 12103
subst 12102 450 11352 11683 12104
* 1 947
= 11287 12106
= 671 1
+ 11774 51
+ 11778 51
= 12110 1
+ 51 4398
+ 1 12112
+ 5 221
+ 51 8
= 12114 12115
spec 34 1 1520
spec 33 51 12117
spec 12116 4398 12118
+ 4398 51
+ 1 12120
+ 11777 51
+ 5 12122
= 12123 8
+ 11777 1
+ 1 11777
= 12125 12126
spec 15 4398 1520
spec 12127 51 12128
refl 12121
law 12130
subst 12124 12120 12112 12129 12131
+ 11778 1
+ 5 12125
= 12133 12134
spec 22 4398 10635
spec 12135 51 12136
subst 12111 12121 12113 12132 12137
subst 12111 12113 11775 12119 12138
s 11774
= 1 12110
+ 11774 0
s 12142
+ 11778 0
s 12144
= 12145 198
add0 11774
law 12147
refl 12143
law 12149
subst 12146 12142 11774 12148 12150
addS 11774 0
law 12152
subst 12111 12143 12140 12151 12153
refl 12109
law 12155
subst 12141 12109 12140 12154 12156
= 671 198
= 573 1
* 11443 1
* 10831 5
= 12161 1
+ 55 243
+ 11140 793
= 12164 1
+ 1 243
+ 5 793
= 12167 8
refl 12166
law 12169
subst 12168 243 4398 7675 12170
+ 1 793
= 12164 12172
refl 12163
law 12174
subst 12173 55 1 11222 12175
subst 12165 12166 11774 12171 12176
* 10831 1
+ 55 795
= 12178 12179
spec 10853 117 10854
spec 12180 1 12181
subst 12162 12163 11774 12177 12182
= 573 64
refl 293
law 12185
subst 12184 288 11443 11654 12186
subst 12159 12160 11774 12183 12187
refl 449
law 12189
subst 12158 293 11774 12188 12190
subst 12108 12140 12109 12157 12191
subst 12108 12109 11775 12139 12192
refl 451
law 12194
subst 12107 449 11775 12193 12195
subst 11773 12100 11776 12105 12196
subst 11773 11776 11705 12099 12197
refl 452
law 12199
subst 11772 451 11705 12198 12200
subst 11289 11706 11300 11771 12201
subst 11289 11300 456 11701 12202
gen 12203
gen 12204
gen 12205
gen 12206
mp 461 11286 12207
intro 12208
imp 428 10065
all 12210
imp 12211 89
all 12212
imp 12213 89
imp 209 12214
all 12215
spec 12215 1 1520
spec 97 1 1520
mp 97 12217 12218
intro 12219
imp 292 10065
all 12221
imp 12222 89
all 12223
imp 12224 89
imp 384 12225
imp 12215 12226
all 12227
= 7 0
imp 12229 89
all 12230
imp 12231 89
imp 12232 439
all 12233
imp 12234 89
all 12235
imp 12236 89
imp 102 12237
ind 12215
s 5847
* 12240 1
* 308 0
s 12242
= 12241 12243
imp 12244 89
all 12245
imp 12246 89
imp 12232 12247
all 12248
spec 12235 0 1520
spec 186 1 1520
imp 102 191
imp 8752 12252
spec 6862 0 6863
spec 12253 1 12254
mp 12232 12255 1520
mp 102 12256 6064
mp 185 12251 12257
intro 12258
dne 12259
intro 12260
gen 12261
mp 12249 12250 12262
intro 12263
intro 12264
mp 12238 12239 12265
spec 9295 5 9296
mp 107 12267 9298
mp 384 12268 1520
mp 209 1520 12269
* 2690 17
s 12271
= 10075 12272
imp 12273 89
all 12274
imp 12275 89
imp 6219 12276
all 12277
imp 12278 89
all 12279
imp 12280 89
* 389 5
= 12282 10262
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
* 519 5
= 12289 10273
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 914 12296
imp 2736 12297
imp 8878 12298
imp 1060 12299
imp 5837 8921
imp 234 12301
all 12302
* 690 5
s 10305
= 12304 12305
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
all 12310
imp 12311 89
imp 384 12312
imp 9010 12313
imp 12303 12314
imp 1531 12315
all 12316
= 59 695
imp 12318 89
all 12319
imp 12320 89
imp 368 12321
imp 234 12322
all 12323
* 8192 5
* 1249 1
s 12326
= 12325 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 384 12334
imp 380 12335
imp 12324 12336
imp 1589 12337
all 12338
all 12339
spec 405 117 1520
spec 12340 17 12341
spec 12317 17 12342
spec 12300 5 12343
mp 364 12344 1520
mp 376 12345 1520
mp 7010 12346 7053
mp 865 12347 1520
* 1388 17
s 12349
= 10439 12350
imp 12351 89
all 12352
imp 12353 89
imp 6234 12354
all 12355
imp 12356 89
all 12357
imp 12358 89
= 7 1371
imp 12360 89
all 12361
imp 12362 89
* 9155 1
* 1812 17
s 12365
= 12364 12366
imp 12367 89
all 12368
imp 12369 89
imp 12363 12370
all 12371
imp 12372 89
all 12373
imp 12374 89
* 132 12350
+ 12376 17
* 1388 12377
s 12378
= 10439 12379
imp 12380 89
all 12381
imp 12382 89
imp 6234 12383
all 12384
* 17 10262
+ 12386 1
spec 12373 12387 1520
* 8192 1
= 12389 5
imp 12390 89
all 12391
imp 12392 89
s 10515
* 10124 12394
* 117 12394
+ 12396 5
* 2690 12397
s 12398
= 1 12379
* 1388 1
s 12401
* 132 12402
+ 12403 1
* 1388 12404
s 12405
* 10413 12402
= 12406 12407
* 1812 1
s 12409
* 5 12410
+ 12411 1
* 1812 12412
s 12413
* 1812 5
s 12415
* 12416 12410
= 12414 12417
all 12418
spec 416 2690 1520
spec 12419 117 12420
spec 12408 5 12421
refl 12399
law 12423
subst 12400 12399 12395 12422 12424
imp 1606 89
* 10413 12350
= 10439 12427
imp 12428 89
all 12429
imp 12430 89
* 1812 369
s 12432
= 12389 12433
imp 12434 89
all 12435
imp 12436 89
* 12433 5
= 12389 12438
imp 12439 89
all 12440
imp 12441 89
imp 12437 12442
= 10365 17
imp 12444 89
all 12445
imp 12446 89
= 10365 69
imp 12448 89
all 12449
imp 12450 89
imp 12447 12451
all 12452
* 198 517
s 12454
spec 254 12455 1520
spec 12453 10124 12456
spec 12443 12394 12457
= 12364 12433
imp 12459 89
all 12460
imp 12461 89
imp 1552 12462
spec 12463 1 1520
spec 214 132 10019
spec 257 1 1520
spec 256 132 12466
mp 6234 12467 1520
mp 2659 12465 12468
mp 12426 12469 1520
mp 955 12464 12470
mp 10443 12458 12471
mp 12431 1520 12472
intro 12473
* 1812 117
s 12475
* 12433 12476
= 12364 12477
imp 12478 89
all 12479
imp 12480 89
subst 1265 1 132 1520 2992
* 1371 695
s 12483
* 12484 1
= 12485 5
imp 12486 89
all 12487
imp 12488 89
* 12394 10124
= 1 12427
* 10413 1
* 1 10413
= 12492 12493
spec 66 10124 1520
spec 12494 12394 12495
refl 12395
law 12497
subst 12491 12395 12490 12496 12498
* 568 524
s 12500
* 12501 1
= 12502 12350
imp 12503 89
all 12504
imp 12505 89
= 12485 12476
imp 12507 89
all 12508
imp 12509 89
* 12476 5
= 12485 12511
imp 12512 89
all 12513
imp 12514 89
imp 12510 12515
* 1795 1254
s 12517
* 12518 1
= 12519 17
imp 12520 89
all 12521
imp 12522 89
= 12519 69
imp 12524 89
all 12525
imp 12526 89
imp 12523 12527
all 12528
* 566 517
s 12530
spec 254 12531 1520
spec 12529 12394 12532
spec 12516 10124 12533
* 12531 17
= 12535 12394
spec 12504 17 1520
mp 12536 12537 1520
intro 12538
mp 12506 12534 12539
subst 12489 12490 12395 12499 12540
subst 12481 132 1 12482 12541
mp 12431 1520 12542
intro 12543
mp 12426 12474 12544
intro 12545
dne 12546
subst 12393 12395 12399 12425 12547
intro 12548
gen 12549
mp 12385 12388 12550
intro 12551
mp 12375 1520 12552
intro 12553
gen 12554
mp 12285 1520 12555
intro 12556
dne 12557
mp 12359 1520 12558
intro 12559
gen 12560
mp 12288 12348 12561
intro 12562
dne 12563
mp 12281 1520 12564
intro 12565
gen 12566
mp 12213 12270 12567
intro 12568
dne 12569
intro 12570
intro 12571
gen 12572
mp 12228 12266 12573
mp 12216 12220 12574
intro 12575
intro 12576
gen 12577
gen 12578
mp 448 12209 12579
intro 12580
* 17 1308
+ 12582 5
* 117 12583
s 12584
= 12585 1
* 17 17
* 5 12587
* 1 12588
+ 4371 4523
+ 12589 12590
+ 51 12591
s 353
* 12593 1308
= 1 12594
= 12594 1
+ 51 4523
+ 51 4371
* 12597 12598
+ 51 1125
+ 51 4373
* 12600 12601
= 12602 1
+ 12589 4523
+ 12598 12604
* 5 11293
+ 12606 1125
+ 12601 12607
= 12608 1
+ 4371 12604
+ 51 12610
+ 4373 12607
+ 51 12612
= 12613 221
+ 12606 1
+ 4373 12615
+ 4373 1
+ 12606 12617
= 12616 12618
+ 1123 8
+ 1123 1
+ 5 12621
= 12620 12622
all 12623
spec 34 4371 1520
spec 12624 12589 12625
spec 12619 4523 12626
refl 12611
law 12628
subst 12614 12610 12591 12627 12629
+ 12601 1
+ 51 12617
= 12631 12632
+ 10849 1
= 12634 12115
all 12635
spec 23 51 1520
spec 12636 4371 12637
spec 12633 12604 12638
subst 12609 12611 12592 12630 12639
* 51 12598
* 4523 12598
+ 12641 12642
* 51 12601
* 1125 12601
+ 12644 12645
= 12646 1
+ 12598 12642
+ 12601 12645
= 12649 12631
= 12645 1
+ 4523 12589
+ 1125 1
+ 1 1125
= 12653 12654
spec 15 4523 1520
spec 12655 12589 12656
* 4523 4371
+ 11585 12658
* 1125 51
* 1125 4373
+ 12660 12661
= 12662 1
+ 4523 12658
+ 1125 12661
= 12665 12653
= 12661 1
* 1 12587
* 5 12668
* 5 11292
* 17 12670
= 12671 1
* 64 12587
spec 11594 12587 11595
* 59 12587
* 69 11292
* 1 11292
= 12676 12677
= 70 4371
spec 66 5 1520
spec 12679 1 12680
refl 12675
law 12682
subst 12678 59 64 12681 12683
= 1 12676
spec 4528 1 4529
spec 84 12587 12686
subst 12685 12675 12669 12687 12683
subst 12672 12675 12673 12684 12688
subst 12672 12673 12589 12674 12689
* 17 4371
* 5 12691
* 117 4373
* 17 12693
= 12694 70
= 12693 1
* 4371 17
spec 4446 17 4447
* 70 17
* 153 117
= 12700 4398
refl 12699
law 12702
subst 12701 70 4371 4422 12703
= 1 12700
spec 4458 17 4464
subst 12705 12699 12691 12706 12703
subst 12696 12699 12697 12704 12707
subst 12696 12697 12668 12698 12708
refl 12692
law 12710
subst 12695 12691 12668 12709 12711
spec 4527 4371 4530
subst 12667 12692 12669 12712 12713
subst 12667 12669 12589 12690 12714
refl 12664
law 12716
subst 12666 12658 12589 12715 12717
+ 1 12661
= 12662 12719
spec 53 4523 1520
refl 12659
law 12722
subst 12720 11585 4523 12721 12723
subst 12663 12664 12652 12718 12724
* 1125 221
+ 12660 4525
= 12726 12727
* 4315 8
* 4315 5
+ 12730 11523
= 12729 12731
all 12732
spec 74 4523 1520
spec 12733 51 12734
spec 12728 4371 12735
subst 12651 12659 12652 12725 12736
subst 12651 12652 12604 12657 12737
refl 12648
law 12739
subst 12650 12642 12604 12738 12740
+ 1 12645
= 12646 12742
= 12644 1
* 51 51
* 51 4371
+ 12745 12746
* 51 4373
+ 12745 12748
= 12749 1
+ 51 12746
+ 51 12748
= 12752 221
spec 56 4371 1520
refl 12751
law 12755
subst 12753 12746 4371 12754 12756
+ 1 12748
= 12749 12758
spec 56 51 1520
refl 12747
law 12761
subst 12759 12745 51 12760 12762
subst 12750 12751 12598 12757 12763
* 51 221
+ 12745 55
= 12765 12766
spec 12084 51 12085
spec 12767 4371 12768
subst 12744 12747 12598 12764 12769
refl 12643
law 12771
subst 12743 12641 12598 12770 12772
subst 12647 12648 12605 12741 12773
* 12600 1
+ 55 4525
= 12775 12776
spec 10853 4523 10854
spec 12777 12598 12778
subst 12603 12643 12605 12774 12779
subst 12603 12605 12592 12640 12780
* 12597 407
* 12600 1308
= 12783 12775
= 1308 1
+ 4371 51
+ 1 4373
= 12617 12787
spec 15 4371 1520
spec 12788 51 12789
s 4371
+ 4373 51
= 1 12792
= 12792 1
+ 4371 0
s 12795
+ 4373 0
s 12797
= 12798 198
add0 4371
law 12800
refl 12796
law 12802
subst 12799 12795 4371 12801 12803
addS 4371 0
law 12805
subst 12794 12796 12791 12804 12806
refl 12786
law 12808
subst 12793 12786 12791 12807 12809
= 1308 198
refl 407
law 12812
subst 12811 70 4371 4422 12813
subst 12785 12791 12786 12810 12814
subst 12785 12786 12598 12790 12815
refl 12782
law 12817
subst 12784 407 12598 12816 12818
* 1 1308
= 12594 12820
= 12593 1
+ 4523 51
spec 12655 51 12656
s 4523
+ 1125 51
= 1 12826
= 12826 1
+ 4523 0
s 12829
+ 1125 0
s 12831
= 12832 198
add0 4523
law 12834
refl 12830
law 12836
subst 12833 12829 4523 12835 12837
addS 4523 0
law 12839
subst 12828 12830 12825 12838 12840
refl 12823
law 12842
subst 12827 12823 12825 12841 12843
= 12593 198
refl 412
law 12846
subst 12845 69 4523 4535 12847
subst 12822 12825 12823 12844 12848
subst 12822 12823 12597 12824 12849
refl 413
law 12851
subst 12821 412 12597 12850 12852
subst 12596 12782 12599 12819 12853
subst 12596 12599 12592 12781 12854
subst 12595 413 12592 12855 12852
+ 12591 51
+ 4373 1125
+ 12606 12858
+ 12859 51
= 12860 1
+ 51 12590
+ 12589 12862
+ 12606 221
+ 51 12615
= 12864 12865
* 17 11315
+ 12867 8
+ 12867 1
+ 5 12869
= 12868 12870
all 12871
spec 34 12589 1520
spec 12872 51 12873
spec 12866 12590 12874
+ 12590 51
+ 12589 12876
+ 12858 51
+ 12606 12878
= 12879 12615
= 12878 1
+ 4371 12597
+ 4373 221
= 12883 12632
spec 12624 51 12625
spec 12884 4523 12885
+ 4371 12823
+ 4373 12826
= 12888 12617
refl 12887
law 12890
subst 12889 12823 12597 12824 12891
+ 12858 1
+ 4373 12653
= 12893 12894
+ 1123 5
+ 12896 1
= 12897 12620
all 12898
spec 23 4371 1520
spec 12899 4523 12900
spec 12895 51 12901
subst 12881 12887 12882 12892 12902
subst 12881 12882 12862 12886 12903
refl 12877
law 12905
subst 12880 12876 12862 12904 12906
+ 12859 1
+ 12606 12893
= 12908 12909
+ 12867 5
+ 12911 1
= 12912 12868
all 12913
spec 23 12589 1520
spec 12914 12590 12915
spec 12910 51 12916
subst 12861 12877 12863 12907 12917
subst 12861 12863 12592 12875 12918
s 12591
= 1 12860
+ 12591 0
s 12922
+ 12859 0
s 12924
= 12925 198
add0 12591
law 12927
refl 12923
law 12929
subst 12926 12922 12591 12928 12930
addS 12591 0
law 12932
subst 12861 12923 12920 12931 12933
refl 12857
law 12935
subst 12921 12857 12920 12934 12936
= 12585 198
= 12584 1
* 1 4523
+ 12940 5
+ 1 12941
* 17 12942
* 5 1125
+ 12944 17
+ 5 12945
* 117 12946
= 12947 1
* 17 12941
+ 70 12949
* 117 12945
+ 153 12951
= 12952 1
+ 4371 12949
+ 4373 12951
= 12955 12617
= 12951 1
* 17 12940
+ 12958 69
* 117 12944
+ 12960 353
= 12961 1
+ 12589 69
+ 12606 353
= 12964 12615
refl 12963
law 12966
subst 12965 69 4523 4535 12967
+ 1 353
= 12961 12969
= 12960 1
* 17 4523
* 1 12972
* 5 11973
= 12974 59
= 11973 1
* 4523 17
spec 4527 17 4530
* 69 17
= 11979 4398
refl 12979
law 12981
subst 12980 69 4523 4535 12982
= 1 11979
spec 4542 17 4543
subst 12984 12979 12972 12985 12982
subst 12976 12979 12977 12983 12986
subst 12976 12977 12588 12978 12987
refl 12973
law 12989
subst 12975 12972 12588 12988 12990
* 4371 4523
spec 4446 4523 4447
* 70 4523
* 153 1125
= 12995 11291
refl 12994
law 12997
subst 12996 70 4371 4422 12998
= 1 12995
spec 4458 4523 4464
subst 13000 12994 12958 13001 12998
subst 12971 12994 12992 12999 13002
subst 12971 12992 12973 12993 13003
subst 12971 12973 12589 12991 13004
refl 12959
law 13006
subst 12970 12958 12589 13005 13007
subst 12962 12963 12604 12968 13008
+ 12944 1
* 117 13010
+ 12960 243
= 13011 13012
spec 4479 12940 4480
spec 13013 5 13014
subst 12957 12959 12604 13009 13015
refl 12954
law 13017
subst 12956 12949 12604 13016 13018
+ 1 12951
= 12952 13020
refl 12950
law 13022
subst 13021 70 4371 4422 13023
subst 12953 12954 12610 13019 13024
spec 4479 1 4480
spec 10701 12941 13026
subst 12948 12950 12610 13025 13027
subst 12948 12610 12591 12627 13028
= 12584 243
= 12583 1
+ 12941 1
+ 12945 5
= 13033 1
+ 12940 13
+ 12944 8
+ 5 13010
= 13036 13037
* 17 4315
+ 13039 8
+ 13039 1
+ 5 13041
= 13040 13042
all 13043
spec 34 12940 1520
spec 13044 1 13045
spec 13038 5 13046
+ 12940 8
+ 12944 18
= 13049 13010
refl 13048
law 13051
subst 13050 8 13 7732 13052
+ 12945 1
+ 12944 25
= 13054 13055
+ 13039 5
+ 13057 1
= 13058 13040
all 13059
spec 23 12940 1520
spec 13060 5 13061
spec 13056 1 13062
subst 13034 13048 13035 13053 13063
subst 13034 13035 12942 13047 13064
= 12583 13
= 12582 1
* 5 12598
* 17 12601
= 13069 1
+ 5 12940
spec 5432 12940 5433
* 5 4371
+ 10685 13073
* 17 4373
+ 10688 13075
= 13076 1
+ 5 13073
+ 17 13075
= 13079 25
= 13075 1
* 64 17
spec 11594 17 11595
* 59 17
* 69 117
= 13085 4398
refl 13084
law 13087
subst 13086 59 64 12681 13088
= 1 13085
spec 84 17 12686
subst 13090 13084 13073 13091 13088
subst 13081 13084 13082 13089 13092
subst 13081 13082 12940 13083 13093
refl 13078
law 13095
subst 13080 13073 12940 13094 13096
+ 1 13075
= 13076 13098
refl 13074
law 13100
subst 13099 10685 5 10711 13101
subst 13077 13078 13071 13097 13102
spec 10718 4371 10719
subst 13070 13074 13071 13103 13104
subst 13070 13071 12941 13072 13105
= 12582 70
refl 408
law 13108
subst 13107 407 12598 12816 13109
subst 13067 13068 12941 13106 13110
refl 409
law 13112
subst 13066 408 12941 13111 13113
subst 13031 13032 12942 13065 13114
refl 410
law 13116
subst 13030 409 12942 13115 13117
subst 12939 12943 12591 13029 13118
refl 411
law 13120
subst 12938 410 12591 13119 13121
subst 12586 12920 12857 12937 13122
subst 12586 12857 12592 12919 13123
subst 12586 12592 413 12856 13124
gen 13125
gen 13126
gen 13127
mp 417 12581 13128
intro 13129
* 8569 5
* 12531 1
s 13132
= 13131 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
= 58 369
imp 13141 89
all 13142
spec 8877 198 1520
spec 225 1 1520
mp 225 13144 13145
= 118 132
imp 13147 89
all 13148
imp 13149 89
spec 6854 117 6864
+ 198 5
= 13152 17
spec 426 5 1520
+ 6 17
= 13155 1
+ 51 13
+ 173 5
= 1 13158
= 13158 1
+ 51 17
+ 13161 5
= 13162 1
+ 51 18
= 13164 221
refl 12115
law 13166
subst 13165 8 13 7732 13167
+ 13161 1
+ 51 25
= 13169 13170
spec 12636 5 12637
spec 13171 1 13172
subst 13163 12115 13157 13168 13173
= 13158 13
= 173 1
+ 5 51
spec 5432 51 5433
+ 17 51
= 1 13179
= 13179 1
s 7253
s 5177
= 13183 198
refl 13182
law 13185
subst 13184 7253 5 7256 13186
addS 5 0
law 13188
subst 13181 13182 6 13187 13189
refl 13177
law 13191
subst 13180 13177 6 13190 13192
subst 13176 13177 10849 13178 13193
refl 7
law 13195
subst 13175 6 10849 13194 13196
subst 13160 12634 13157 13174 13197
subst 13159 7 13157 13198 13196
+ 221 5
spec 12636 1 12637
spec 12635 5 13201
= 13155 42
= 6 1
+ 1 51
spec 15 1 1520
spec 14 51 13206
= 1 13177
= 13177 1
+ 1 0
s 13210
= 13182 198
add0 1
law 13213
refl 13211
law 13215
subst 13212 13210 1 13214 13216
addS 1 0
law 13218
subst 13209 13211 198 13217 13219
refl 13205
law 13221
subst 13208 13205 198 13220 13222
subst 13204 13205 221 13207 13223
refl 13152
law 13225
subst 13203 198 221 13224 13226
subst 13156 13200 13157 13202 13227
subst 13156 13157 7 13199 13228
subst 13156 7 17 1520 13229
mp 13153 13154 13230
intro 13231
mp 428 13151 13232
mp 13150 13233 1520
mp 914 13146 13234
* 1198 5
s 12502
= 13236 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
* 8569 1
* 8568 8568
* 8568 13246
s 13247
= 13245 13248
imp 13249 89
all 13250
= 221 8568
imp 13252 89
all 13253
imp 13254 89
spec 351 385 1520
= 221 573
imp 13257 89
all 13258
imp 13259 89
imp 234 13260
imp 5776 13261
spec 241 173 1520
spec 13262 369 13263
mp 5772 13264 10241
mp 1531 13265 1520
mp 13255 13256 13266
* 2675 5
s 12485
= 13268 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
* 566 17
* 566 1197
* 13277 13278
+ 13279 5
* 1198 13280
= 13281 13237
imp 13282 89
all 13283
imp 13284 89
* 288 8568
* 5873 13286
+ 13287 1
spec 13274 13288 1520
* 8569 13288
* 12531 13287
s 13291
= 13290 13292
spec 13283 13287 1520
= 13281 1
* 8569 13287
+ 13296 13245
* 1198 13279
+ 13298 13236
= 13299 1
+ 13296 13248
* 1197 1197
* 1197 13302
s 13303
+ 13298 13304
= 13305 1
* 518 13287
s 13307
+ 13296 13308
* 8925 13279
s 13310
+ 13298 13311
= 13312 1
+ 8569 518
* 13314 13287
s 13315
+ 1198 8925
* 13317 13279
s 13318
* 1 13279
s 13320
= 13319 13321
= 1 12501
= 12501 1
+ 288 173
* 13325 517
s 13326
+ 566 288
* 13328 524
s 13329
= 13330 1
+ 8568 518
s 13332
= 1 13317
+ 1198 1
+ 1197 1
s 13336
= 13335 13337
spec 11 8568 1520
spec 13338 518 13339
refl 13314
law 13341
subst 13334 13314 13333 13340 13342
= 13330 198
* 13328 1
+ 576 293
= 13345 13346
+ 568 5
* 13348 1
+ 9500 59
= 13349 13350
all 13351
spec 80 288 1520
spec 13352 173 13353
spec 13347 517 13354
refl 13327
law 13356
subst 13344 13326 13332 13355 13357
subst 13331 13333 13314 13343 13358
s 6354
= 12501 13360
+ 288 17
s 13362
= 1 13328
addS 288 17
law 13365
refl 13325
law 13367
subst 13364 13325 13363 13366 13368
= 568 198
+ 566 117
= 1 13371
refl 13362
law 13373
subst 13372 13362 132 1520 13374
refl 566
law 13376
subst 13370 132 13362 13375 13377
subst 10860 13363 13325 13369 13378
refl 12531
law 13380
subst 13361 566 13325 13379 13381
subst 13324 13327 13314 13359 13382
subst 13323 12531 13314 13383 13381
refl 13316
law 13385
subst 13322 13314 12531 13384 13386
+ 13296 13307
s 13388
+ 13298 13310
s 13390
= 13391 198
= 1 13318
* 13317 1
* 1198 1
* 8925 1
+ 13395 13396
= 13394 13397
+ 2675 5
* 13399 1
* 2675 1
+ 13401 59
= 13400 13402
all 13403
spec 80 8569 1520
spec 13404 518 13405
spec 13398 13287 13406
refl 13315
law 13408
subst 13393 13315 13388 13407 13409
refl 13389
law 13411
subst 13392 13388 13315 13410 13412
addS 13296 13307
law 13414
subst 13313 13389 13316 13413 13415
subst 13313 13316 13292 13387 13416
+ 13298 198
= 13305 13418
= 1 13310
= 13310 1
* 173 5873
* 517 13286
* 13422 13423
* 524 13278
* 1 13425
= 13426 13303
* 288 13277
= 1 13428
= 13428 1
* 288 5859
* 288 17
* 566 13432
= 13433 576
refl 13431
law 13435
subst 13434 5859 517 1520 13436
+ 12944 4373
+ 4523 13438
+ 5 13439
= 1 13433
= 13433 1
+ 5 4523
* 11443 13443
* 10831 11295
= 13445 1
+ 13443 13438
+ 11295 1
+ 17 12653
= 13448 13449
spec 10594 4523 10595
spec 13450 13438 13451
* 51 13443
* 117 13443
+ 13453 13454
* 51 11295
* 132 11295
+ 13456 13457
= 13458 1
+ 13443 13454
+ 11295 13457
= 13461 13448
= 13457 1
+ 4373 12944
+ 1 1123
= 12621 13465
spec 15 4373 1520
spec 13466 12944 13467
* 117 4523
+ 153 13469
* 132 1125
+ 151 13471
= 13472 1
+ 4373 13469
+ 1123 13471
= 13475 12621
= 13471 1
* 5 353
* 17 946
= 13479 70
refl 13478
law 13481
subst 13480 353 1125 4671 13482
* 4373 17
* 1123 1
* 17 795
= 13485 13486
spec 4528 117 4529
spec 13487 17 13488
* 153 17
* 151 117
= 13491 4398
refl 13490
law 13493
subst 13492 153 4373 12014 13494
= 1 13491
* 151 1
* 132 70
= 13497 13498
spec 11989 5 11990
spec 13499 17 13500
subst 13496 13490 13469 13501 13494
subst 13477 13490 13484 13495 13502
subst 13477 13484 13478 13489 13503
subst 13477 13478 12944 13483 13504
refl 13474
law 13506
subst 13476 13469 12944 13505 13507
+ 1 13471
= 13472 13509
refl 13470
law 13511
subst 13510 153 4373 12014 13512
subst 13473 13474 13464 13508 13513
* 132 25
+ 151 795
= 13515 13516
* 369 8
+ 767 770
= 13518 13519
all 13520
spec 74 117 1520
spec 13521 5 13522
spec 13517 4523 13523
subst 13463 13470 13464 13514 13524
subst 13463 13464 13438 13468 13525
refl 13460
law 13527
subst 13462 13454 13438 13526 13528
+ 1 13457
= 13458 13530
= 13456 1
* 51 4523
+ 11140 13533
+ 10220 12059
= 13535 1
+ 5 13533
+ 17 12059
= 13538 25
spec 56 4523 1520
refl 13537
law 13541
subst 13539 13533 4523 13540 13542
+ 1 12059
= 13535 13544
refl 13534
law 13546
subst 13545 11140 5 12073 13547
subst 13536 13537 13443 13543 13548
spec 12080 4523 12086
subst 13532 13534 13443 13549 13550
refl 13455
law 13552
subst 13531 13453 13443 13551 13553
subst 13459 13460 13447 13529 13554
spec 12180 13443 12181
subst 13446 13455 13447 13555 13556
subst 13446 13447 13440 13452 13557
* 11443 5859
* 10831 13432
= 13560 12178
= 13432 1
* 13161 5
* 11443 17
= 13564 1
+ 11140 69
+ 10220 353
= 13567 1
+ 5 69
+ 17 353
= 13570 25
refl 13569
law 13572
subst 13571 69 4523 4535 13573
= 13567 12969
refl 13566
law 13576
subst 13575 11140 5 12073 13577
subst 13568 13569 13443 13574 13578
= 12160 12163
spec 10853 17 10854
spec 13580 5 13581
subst 13565 13566 13443 13579 13582
= 13432 4371
= 288 1
spec 6427 51 6428
= 1 11639
= 11639 1
= 11643 198
refl 13183
law 13590
subst 13589 5177 17 5179 13591
addS 17 0
law 13593
subst 13588 13183 173 13592 13594
refl 13179
law 13596
subst 13587 13179 173 13595 13597
subst 13585 13179 13161 13586 13598
refl 5859
law 13600
subst 13584 173 13161 13599 13601
subst 13562 13563 13443 13583 13602
refl 13559
law 13604
subst 13561 5859 13443 13603 13605
* 1 13432
= 13433 13607
subst 13608 288 11443 11654 13436
subst 13442 13559 13444 13606 13609
subst 13442 13444 13440 13558 13610
subst 13441 13431 13440 13611 13436
+ 5 4373
* 13161 13613
+ 17 1123
* 11443 13615
= 13616 1
+ 4523 12944
+ 13613 13618
+ 1125 13039
+ 13615 13620
= 13621 1
+ 4373 13618
+ 5 13623
+ 1123 13620
+ 17 13625
= 13626 25
= 13625 1
+ 4523 13464
+ 1123 13039
+ 1125 13630
= 13631 12653
refl 13629
law 13633
subst 13632 13464 13438 13468 13634
+ 1123 12653
+ 1125 12621
= 13636 13637
+ 4313 8
+ 5 4575
= 13639 13640
all 13641
spec 34 4373 1520
spec 13642 4523 13643
spec 13638 12944 13644
subst 13628 13629 13439 13635 13645
refl 13624
law 13647
subst 13627 13623 13439 13646 13648
+ 13615 1
+ 17 12621
= 13650 13651
spec 10594 4373 10595
spec 13652 13618 13653
subst 13622 13624 13440 13649 13654
* 51 13613
* 17 13613
+ 13656 13657
* 51 13615
* 117 13615
+ 13659 13660
= 13661 1
+ 13613 13657
+ 13615 13660
= 13664 13650
= 13660 1
+ 69 13075
* 117 1123
+ 353 13668
= 13669 1
+ 4523 13075
+ 1125 13668
= 13672 12653
= 13668 1
* 4523 117
spec 4527 117 4530
* 353 132
= 13677 4668
refl 13085
law 13679
subst 13678 69 4523 4535 13680
= 1 13677
spec 4542 117 4543
subst 13682 13085 13075 13683 13680
subst 13674 13085 13675 13681 13684
subst 13674 13675 12944 13676 13685
refl 13671
law 13687
subst 13673 13075 12944 13686 13688
+ 1 13668
= 13669 13690
refl 13667
law 13692
subst 13691 69 4523 4535 13693
subst 13670 13671 13618 13689 13694
* 117 25
+ 353 243
= 13696 13697
spec 4479 5 4480
spec 13698 4373 13699
subst 13666 13667 13618 13695 13700
refl 13663
law 13702
subst 13665 13657 13618 13701 13703
+ 1 13660
= 13661 13705
= 13659 1
+ 11140 12748
* 51 1123
+ 10220 13709
= 13710 1
+ 5 12748
+ 17 13709
= 13713 25
spec 56 4373 1520
refl 13712
law 13716
subst 13714 12748 4373 13715 13717
+ 1 13709
= 13710 13719
refl 13708
law 13721
subst 13720 11140 5 12073 13722
subst 13711 13712 13613 13718 13723
spec 12080 4373 12086
subst 13707 13708 13613 13724 13725
refl 13658
law 13727
subst 13706 13656 13613 13726 13728
subst 13662 13663 13619 13704 13729
spec 13580 13613 13581
subst 13617 13658 13619 13730 13731
subst 13617 13619 13440 13655 13732
* 13161 5873
* 11443 13277
= 13735 12160
= 13277 1
* 11443 5
* 10831 17
= 13739 1
+ 11140 153
+ 10220 151
= 13742 1
+ 5 153
+ 17 151
= 13745 25
refl 13744
law 13747
subst 13746 153 4373 12014 13748
+ 1 151
= 13742 13750
refl 13741
law 13752
subst 13751 11140 5 12073 13753
subst 13743 13744 13613 13749 13754
spec 12180 5 12181
subst 13740 13741 13613 13755 13756
= 13277 4371
refl 5873
law 13759
subst 13758 288 11443 11654 13760
subst 13737 13738 13613 13757 13761
refl 13734
law 13763
subst 13736 5873 13613 13762 13764
* 1 13277
= 13428 13766
refl 13422
law 13768
subst 13767 173 13161 13599 13769
subst 13430 13734 13614 13765 13770
subst 13430 13614 13440 13733 13771
subst 13430 13440 13431 13612 13772
subst 13430 13431 8568 13437 13773
subst 13429 13422 8568 13774 13769
* 1197 1
= 13776 13303
= 1 13425
= 13425 1
* 517 288
* 13780 8568
* 524 566
* 13782 1197
* 1 1197
= 13783 13784
= 1567 6354
spec 66 517 1520
spec 13786 288 13787
refl 13781
law 13789
subst 13785 13780 8568 13788 13790
= 1 13783
* 13782 1
* 524 576
= 13793 13794
* 1624 1
* 695 59
= 13796 13797
all 13798
spec 86 517 1520
spec 13799 288 13800
spec 13795 8568 13801
subst 13792 13781 13423 13802 13790
subst 13779 13781 13246 13791 13803
refl 13423
law 13805
subst 13778 13423 13246 13804 13806
refl 13247
law 13808
subst 13777 13246 13423 13807 13809
subst 13427 8568 13422 13775 13810
* 13277 1
* 8925 13812
* 13428 1567
= 13813 13814
* 10322 59
* 573 1275
= 13816 13817
all 13818
* 9496 59
* 8176 70
= 13820 13821
all 13822
all 13823
spec 359 173 1520
spec 13824 517 13825
spec 13819 5873 13826
spec 13815 13286 13827
subst 13421 13424 13247 13811 13828
refl 13307
law 13830
subst 13420 13307 13247 13829 13831
refl 13301
law 13833
subst 13419 13247 13307 13832 13834
subst 13306 13309 13292 13417 13835
+ 13298 1
= 13299 13837
refl 13297
law 13839
subst 13838 13245 13248 1520 13840
subst 13300 13301 13292 13836 13841
+ 13279 1
* 1198 13843
+ 13298 13395
= 13844 13845
* 2675 8
+ 13268 13401
= 13847 13848
all 13849
spec 74 8569 1520
spec 13850 13287 13851
spec 13846 1 13852
subst 13295 13297 13292 13842 13853
mp 13293 13294 13854
intro 13855
mp 13285 13289 13856
intro 13857
mp 13276 1520 13858
intro 13859
gen 13860
mp 13251 13267 13861
intro 13862
dne 13863
mp 13244 1520 13864
intro 13865
gen 13866
mp 13143 13235 13867
intro 13868
dne 13869
mp 13140 1520 13870
intro 13871
gen 13872
mp 383 1520 13873
intro 13874
dne 13875
intro 13876
intro 13877
intro 13878
intro 13879
gen 13880
gen 13881
gen 13882
gen 13883
mp 406 13130 13884
intro 13885
* 946 69
= 13887 1
* 117 83
* 117 69
* 132 13890
= 13891 1
* 117 11593
* 151 153
= 1 13894
spec 13499 70 13500
refl 355
law 13897
subst 13895 355 13893 13896 13898
= 13891 795
= 13890 1
* 17 153
= 1 13902
= 13902 1
= 13902 70
refl 11593
law 13906
subst 13905 70 4371 4422 13907
subst 13904 13073 12940 13094 13908
subst 13903 11593 12940 13909 13907
* 17 64
= 13469 1
* 1 69
= 13478 59
refl 13913
law 13915
subst 13914 69 4523 4535 13916
* 4371 5
spec 4446 5 4447
* 70 5
= 13490 4371
refl 13920
law 13922
subst 13921 70 4371 4422 13923
= 1 13490
spec 4458 5 4464
subst 13925 13920 13911 13926 13923
subst 13912 13920 13918 13924 13927
subst 13912 13918 13913 13919 13928
subst 13912 13913 12940 13917 13929
= 13890 243
refl 83
law 13932
subst 13931 59 64 12681 13933
subst 13901 13911 12940 13930 13934
subst 13901 12940 11593 13910 13935
refl 13889
law 13937
subst 13900 83 11593 13936 13938
subst 13892 13893 355 13899 13939
spec 11988 59 11991
subst 13888 13889 355 13940 13941
gen 13942
gen 13943
gen 13944
gen 13945
mp 360 13886 13946
intro 13947
* 17 12587
s 13949
= 5862 13950
imp 13951 89
all 13952
imp 13953 89
s 59
* 6 13955
= 13956 346
spec 13952 13955 1520
s 64
* 198 13959
* 1 1
* 1 13961
s 13962
= 13960 13963
s 6
* 6 5
s 13966
* 13965 13967
= 13968 1
+ 13961 13962
+ 13961 13970
+ 13961 13971
+ 1 13972
+ 1 13973
+ 1 13974
+ 51 13975
+ 51 13976
* 198 198
* 198 13978
s 13979
* 6 6
* 6 13981
s 13982
= 1 13983
= 13983 1
+ 13976 51
+ 344 345
+ 344 13987
+ 344 13988
+ 5 13989
+ 5 13990
+ 5 13991
+ 51 13992
+ 13993 51
= 13994 1
+ 13975 51
+ 51 13996
+ 13992 51
+ 51 13998
= 13999 221
= 13998 1
+ 51 13974
+ 1 14002
spec 12116 13974 12118
+ 13974 51
+ 1 14005
+ 13991 51
+ 5 14007
= 14008 8
= 14007 1
+ 51 13973
+ 1 14011
spec 12116 13973 12118
+ 13973 51
+ 1 14014
+ 13990 51
+ 5 14016
= 14017 8
= 14016 1
+ 51 13972
+ 1 14020
spec 12116 13972 12118
+ 13972 51
+ 1 14023
+ 13989 51
+ 5 14025
= 14026 8
= 14025 1
+ 51 13971
+ 13961 14029
+ 344 221
+ 344 1
+ 51 14032
= 14031 14033
+ 12587 8
+ 12587 1
+ 5 14036
= 14035 14037
all 14038
spec 34 13961 1520
spec 14039 51 14040
spec 14034 13971 14041
+ 13971 51
+ 13961 14043
+ 13988 51
+ 344 14045
= 14046 14032
= 14045 1
+ 51 13970
+ 13961 14049
spec 14034 13970 14041
+ 13970 51
+ 13961 14052
+ 13987 51
+ 344 14054
= 14055 14032
= 14054 1
+ 51 13962
+ 13961 14058
spec 14034 13962 14041
+ 13962 51
+ 13961 14061
+ 345 51
+ 344 14063
= 14064 14032
+ 345 1
+ 1 345
= 14066 14067
spec 15 13962 1520
spec 14068 51 14069
refl 14062
law 14071
subst 14065 14061 14058 14070 14072
+ 13987 1
+ 344 14066
= 14074 14075
+ 12587 5
+ 14077 1
= 14078 14035
all 14079
spec 23 13961 1520
spec 14080 13962 14081
spec 14076 51 14082
subst 14057 14062 14059 14073 14083
subst 14057 14059 14049 14060 14084
refl 14053
law 14086
subst 14056 14052 14049 14085 14087
+ 13988 1
+ 344 14074
= 14089 14090
spec 14080 13970 14081
spec 14091 51 14092
subst 14048 14053 14050 14088 14093
subst 14048 14050 14029 14051 14094
refl 14044
law 14096
subst 14047 14043 14029 14095 14097
+ 13989 1
+ 344 14089
= 14099 14100
spec 14080 13971 14081
spec 14101 51 14102
subst 14028 14044 14030 14098 14103
subst 14028 14030 14020 14042 14104
refl 14024
law 14106
subst 14027 14023 14020 14105 14107
+ 13990 1
+ 5 14099
= 14109 14110
spec 22 13972 10635
spec 14111 51 14112
subst 14019 14024 14021 14108 14113
subst 14019 14021 14011 14022 14114
refl 14015
law 14116
subst 14018 14014 14011 14115 14117
+ 13991 1
+ 5 14109
= 14119 14120
spec 22 13973 10635
spec 14121 51 14122
subst 14010 14015 14012 14118 14123
subst 14010 14012 14002 14013 14124
refl 14006
law 14126
subst 14009 14005 14002 14125 14127
+ 13992 1
+ 5 14119
= 14129 14130
spec 22 13974 10635
spec 14131 51 14132
subst 14001 14006 14003 14128 14133
subst 14001 14003 13976 14004 14134
refl 13997
law 14136
subst 14000 13996 13976 14135 14137
+ 13993 1
+ 51 14129
= 14139 14140
spec 12636 13975 12637
spec 14141 51 14142
subst 13995 13997 13977 14138 14143
s 13976
= 1 13994
+ 13976 0
s 14147
+ 13993 0
s 14149
= 14150 198
add0 13976
law 14152
refl 14148
law 14154
subst 14151 14147 13976 14153 14155
addS 13976 0
law 14157
subst 13995 14148 14145 14156 14158
refl 13986
law 14160
subst 14146 13986 14145 14159 14161
= 13983 198
= 13982 1
+ 1 13961
+ 1 14165
+ 51 14166
* 221 14167
+ 5 344
+ 5 14169
+ 51 14170
* 10849 14171
= 14172 1
+ 1 13971
+ 14167 14174
+ 5 13988
+ 14171 14176
= 14177 1
+ 14166 14174
+ 51 14179
+ 14170 14176
+ 51 14181
= 14182 221
= 14181 1
+ 14165 14174
+ 1 14185
+ 14169 14176
+ 5 14187
= 14188 8
= 14187 1
+ 13961 14174
+ 1 14191
+ 344 14176
+ 5 14193
= 14194 8
+ 344 8
+ 5 14032
= 14196 14197
spec 14039 1 14040
spec 14198 13971 14199
refl 14192
law 14201
subst 14195 14191 13973 14200 14202
+ 14169 1
= 14204 14197
spec 22 13961 10635
spec 14205 14174 14206
subst 14190 14192 13974 14203 14207
refl 14186
law 14209
subst 14189 14185 13974 14208 14210
+ 14170 1
+ 5 14204
= 14212 14213
spec 22 14165 10635
spec 14214 14174 14215
subst 14184 14186 13975 14211 14216
refl 14180
law 14218
subst 14183 14179 13975 14217 14219
+ 14171 1
+ 51 14212
= 14221 14222
spec 12636 14166 12637
spec 14223 14174 14224
subst 14178 14180 13976 14220 14225
* 51 14167
* 1 14167
+ 14227 14228
* 51 14171
* 5 14171
+ 14230 14231
= 14232 1
+ 14167 14228
+ 14171 14231
= 14235 14221
= 14231 1
* 1 14166
+ 52 14238
* 5 14170
+ 10685 14240
= 14241 1
+ 1 14238
+ 5 14240
= 14244 8
= 14240 1
* 1 14165
+ 13961 14247
* 5 14169
+ 344 14249
= 14250 14032
* 5 8
+ 344 59
= 14252 14253
spec 73 1 10739
spec 14254 13961 14255
refl 14248
law 14257
subst 14251 14247 13970 14256 14258
spec 14254 14165 14255
subst 14246 14248 13971 14259 14260
refl 14243
law 14262
subst 14245 14238 13971 14261 14263
+ 1 14240
= 14241 14265
refl 14239
law 14267
subst 14266 52 1 10747 14268
subst 14242 14243 14174 14264 14269
spec 10754 14166 10755
subst 14237 14239 14174 14270 14271
refl 14234
law 14273
subst 14236 14228 14174 14272 14274
+ 1 14231
= 14232 14276
= 14230 1
* 51 14166
+ 12745 14279
* 51 14170
+ 12745 14281
= 14282 1
+ 51 14279
+ 51 14281
= 14285 221
= 14281 1
* 51 14165
+ 55 14288
* 51 14169
+ 11140 14290
= 14291 1
+ 1 14288
+ 5 14290
= 14294 8
= 14290 1
* 51 13961
+ 55 14297
* 51 344
+ 11140 14299
= 14300 1
+ 1 14297
+ 5 14299
= 14303 8
spec 56 13961 1520
refl 14302
law 14306
subst 14304 14297 13961 14305 14307
+ 1 14299
= 14300 14309
refl 14298
law 14311
subst 14310 55 1 11222 14312
subst 14301 14302 14165 14308 14313
spec 12084 1 12085
spec 12083 13961 14315
subst 14296 14298 14165 14314 14316
refl 14293
law 14318
subst 14295 14288 14165 14317 14319
+ 1 14290
= 14291 14321
refl 14289
law 14323
subst 14322 55 1 11222 14324
subst 14292 14293 14166 14320 14325
spec 12083 14165 14315
subst 14287 14289 14166 14326 14327
refl 14284
law 14329
subst 14286 14279 14166 14328 14330
+ 1 14281
= 14282 14332
refl 14280
law 14334
subst 14333 12745 51 12760 14335
subst 14283 14284 14167 14331 14336
spec 12767 14166 12768
subst 14278 14280 14167 14337 14338
refl 14229
law 14340
subst 14277 14227 14167 14339 14341
subst 14233 14234 14175 14275 14342
spec 10853 1 10854
spec 10852 14167 14344
subst 14173 14229 14175 14343 14345
subst 14173 14175 13976 14226 14346
* 221 13978
* 10849 13981
= 14349 10850
= 13981 1
* 221 221
* 10849 10849
= 14353 1
+ 221 14165
spec 12635 14165 13201
* 1 221
+ 12765 14357
* 51 10849
* 5 10849
+ 14359 14360
= 14361 1
+ 221 14357
+ 10849 14360
= 14364 12634
= 14360 1
+ 52 13961
+ 10685 344
+ 1 344
= 14368 14369
refl 14367
law 14371
subst 14370 52 1 10747 14372
spec 10754 1 10755
subst 14366 14367 14165 14373 14374
refl 14363
law 14376
subst 14365 14357 14165 14375 14377
+ 1 14360
= 14361 14379
= 14359 1
+ 12745 11140
= 14382 1
+ 51 55
+ 51 11140
= 14385 221
refl 14384
law 14387
subst 14386 55 1 11222 14388
+ 1 11140
= 14382 14390
refl 12766
law 14392
subst 14391 12745 51 12760 14393
subst 14383 14384 221 14389 14394
spec 12767 1 12768
subst 14381 12766 221 14395 14396
refl 14358
law 14398
subst 14380 12765 221 14397 14399
subst 14362 14363 14355 14378 14400
spec 10852 221 14344
subst 14354 14358 14355 14401 14402
subst 14354 14355 14167 14356 14403
* 221 198
* 10849 6
= 14406 10850
refl 14405
law 14408
subst 14407 198 221 13224 14409
* 1 6
= 13981 14411
refl 13978
law 14413
subst 14412 198 221 13224 14414
subst 14351 14405 14352 14410 14415
subst 14351 14352 14167 14404 14416
refl 14348
law 14418
subst 14350 13978 14167 14417 14419
* 1 13981
= 13982 14421
refl 13979
law 14423
subst 14422 198 221 13224 14424
subst 14164 14348 14168 14420 14425
subst 14164 14168 13976 14347 14426
refl 13980
law 14428
subst 14163 13979 13976 14427 14429
subst 13985 14145 13986 14162 14430
subst 13985 13986 13977 14144 14431
subst 13984 13980 13977 14432 14429
+ 51 221
+ 51 14165
* 14434 14435
+ 51 10849
+ 51 14169
* 14437 14438
= 14439 1
+ 1 14174
+ 51 14441
+ 14435 14442
+ 5 14176
+ 51 14444
+ 14438 14445
= 14446 1
+ 14165 14442
+ 51 14448
+ 14169 14445
+ 51 14450
= 14451 221
= 14450 1
+ 13961 14442
+ 1 14454
+ 344 14445
+ 5 14456
= 14457 8
= 14456 1
+ 13961 14441
+ 51 14460
+ 344 14444
+ 51 14462
= 14463 221
= 14462 1
spec 14198 14174 14199
subst 14465 14192 13974 14203 14466
refl 14461
law 14468
subst 14464 14460 13974 14467 14469
spec 14034 14441 14041
subst 14459 14461 14002 14470 14471
refl 14455
law 14473
subst 14458 14454 14002 14472 14474
spec 14205 14442 14206
subst 14453 14455 14003 14475 14476
subst 14453 14003 13976 14004 14477
refl 14449
law 14479
subst 14452 14448 13976 14478 14480
+ 14438 1
+ 51 14204
= 14482 14483
spec 12636 14165 12637
spec 14484 14442 14485
subst 14447 14449 13977 14481 14486
* 51 14435
* 221 14435
+ 14488 14489
* 51 14438
* 10849 14438
+ 14491 14492
= 14493 1
+ 14435 14489
+ 14438 14492
= 14496 14482
= 14492 1
+ 1 13970
+ 14435 14499
+ 5 13987
+ 14438 14501
= 14502 1
+ 14165 14499
+ 51 14504
+ 14169 14501
+ 51 14506
= 14507 221
= 14506 1
+ 13961 14499
+ 1 14510
+ 344 14501
+ 5 14512
= 14513 8
spec 14198 13970 14199
refl 14511
law 14516
subst 14514 14510 14174 14515 14517
spec 14205 14499 14206
subst 14509 14511 14441 14518 14519
refl 14505
law 14521
subst 14508 14504 14441 14520 14522
spec 14484 14499 14485
subst 14503 14505 14442 14523 14524
* 1 14435
+ 14488 14526
* 5 14438
+ 14491 14528
= 14529 1
+ 14435 14526
+ 14438 14528
= 14532 14482
= 14528 1
+ 52 14247
+ 10685 14249
= 14536 1
+ 1 14247
+ 5 14249
= 14539 8
refl 14538
law 14541
subst 14540 14247 13970 14256 14542
+ 1 14249
= 14536 14544
refl 14535
law 14546
subst 14545 52 1 10747 14547
subst 14537 14538 14499 14543 14548
spec 10754 14165 10755
subst 14534 14535 14499 14549 14550
refl 14531
law 14552
subst 14533 14526 14499 14551 14553
+ 1 14528
= 14529 14555
= 14491 1
+ 12745 14288
+ 12745 14290
= 14559 1
+ 51 14288
+ 51 14290
= 14562 221
refl 14561
law 14564
subst 14563 14288 14165 14317 14565
= 14559 14321
refl 14558
law 14568
subst 14567 12745 51 12760 14569
subst 14560 14561 14435 14566 14570
spec 12767 14165 12768
subst 14557 14558 14435 14571 14572
refl 14527
law 14574
subst 14556 14488 14435 14573 14575
subst 14530 14531 14500 14554 14576
spec 10852 14435 14344
subst 14498 14527 14500 14577 14578
subst 14498 14500 14442 14525 14579
refl 14495
law 14581
subst 14497 14489 14442 14580 14582
+ 1 14492
= 14493 14584
refl 14490
law 14586
subst 14585 14488 14435 14573 14587
subst 14494 14495 14443 14583 14588
* 14437 1
+ 55 10850
= 14590 14591
spec 10853 221 10854
spec 14592 14435 14593
subst 14440 14490 14443 14589 14594
subst 14440 14443 13977 14487 14595
* 198 1
s 14597
* 14434 14598
* 14437 13967
= 14600 14590
= 13967 1
+ 14165 51
+ 14169 51
= 14604 1
+ 51 13961
+ 1 14606
spec 12116 13961 12118
+ 13961 51
+ 1 14609
+ 344 51
+ 5 14611
= 14612 8
= 14032 14369
spec 15 13961 1520
spec 14614 51 14615
refl 14610
law 14617
subst 14613 14609 14606 14616 14618
spec 14205 51 14206
subst 14605 14610 14607 14619 14620
subst 14605 14607 14435 14608 14621
s 14165
= 1 14604
+ 14165 0
s 14625
+ 14169 0
s 14627
= 14628 198
add0 14165
law 14630
refl 14626
law 14632
subst 14629 14625 14165 14631 14633
addS 14165 0
law 14635
subst 14605 14626 14623 14634 14636
refl 14603
law 14638
subst 14624 14603 14623 14637 14639
= 13967 198
= 13966 1
* 221 1
* 10849 5
= 14644 1
+ 55 13961
+ 11140 344
= 14647 14369
refl 14646
law 14649
subst 14648 55 1 11222 14650
spec 10852 1 14344
subst 14645 14646 14165 14651 14652
= 13966 64
refl 14597
law 14655
subst 14654 198 221 13224 14656
subst 14642 14643 14165 14653 14657
refl 14598
law 14659
subst 14641 14597 14165 14658 14660
subst 14602 14623 14603 14640 14661
subst 14602 14603 14435 14622 14662
refl 14599
law 14664
subst 14601 14598 14435 14663 14665
* 1 13967
= 13968 14667
s 198
= 13965 1
+ 221 51
+ 10849 51
= 14672 1
+ 51 13205
+ 51 13177
= 14675 221
refl 14674
law 14677
subst 14676 13205 221 13207 14678
spec 12635 51 13201
subst 14673 14674 14434 14679 14680
s 221
= 1 14672
+ 221 0
s 14684
+ 10849 0
s 14686
= 14687 198
add0 221
law 14689
refl 14685
law 14691
subst 14688 14684 221 14690 14692
addS 221 0
law 14694
subst 14673 14685 14682 14693 14695
refl 14671
law 14697
subst 14683 14671 14682 14696 14698
= 13965 198
refl 14669
law 14701
subst 14700 198 221 13224 14702
subst 14670 14682 14671 14699 14703
subst 14670 14671 14434 14681 14704
* 14669 14598
refl 14706
law 14707
subst 14668 14669 14434 14705 14708
subst 13969 14599 14436 14666 14709
subst 13969 14436 13977 14596 14710
subst 13969 13977 13980 14433 14711
subst 13964 198 5 6199 14712
mp 13957 13958 14713
intro 14714
mp 13954 1520 14715
intro 14716
gen 14717
mp 201 6192 14718
intro 14719
dne 14720
intro 14721
gen 14722
mp 352 13948 14723
intro 14724
spec 203 1 1520
mp 197 14726 6134
intro 14727
gen 14728
mp 343 14725 14729
intro 14730
imp 321 89
all 14732
= 9316 17
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
imp 621 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
* 198 5
spec 305 14744 1520
spec 14743 17 14745
imp 629 89
all 14747
imp 14748 89
spec 14747 1 1520
imp 9323 629
* 386 1
+ 14752 5
= 14753 517
imp 14754 89
all 14755
imp 14756 89
imp 14757 89
imp 8368 14758
imp 14759 89
imp 14760 8767
all 14761
= 314 524
imp 14763 89
all 14764
imp 14765 89
imp 14766 89
imp 312 14767
imp 14768 89
= 524 323
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 312 14774
imp 14775 89
imp 14769 14776
all 14777
all 14778
spec 334 117 1520
spec 14779 17 14780
spec 14762 5 14781
spec 14751 1 14782
mp 321 14783 1520
mp 330 14750 14784
intro 14785
mp 14749 1520 14786
intro 14787
gen 14788
mp 14733 14746 14789
intro 14790
dne 14791
gen 14792
gen 14793
gen 14794
mp 341 14731 14795
intro 14796
mp 320 1520 9446
intro 14798
dne 14799
mp 312 1520 14800
mp 318 1520 1520
intro 14802
intro 14803
mp 320 1520 14804
intro 14805
dne 14806
spec 469 1 1520
= 1 9459
subst 14809 314 132 1520 9467
subst 5838 314 323 9468 14810
mp 324 14808 14811
intro 14812
mp 471 1520 14813
intro 14814
gen 14815
mp 317 14807 14816
intro 14817
dne 14818
mp 327 14801 14819
intro 14820
intro 14821
gen 14822
gen 14823
gen 14824
gen 14825
mp 335 14797 14826
intro 14827
= 294 173
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 292 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 304 14838
all 14839
= 6204 0
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
imp 6203 14845
imp 14846 89
imp 14847 89
all 14848
imp 14849 89
ind 304
+ 58 0
= 14852 0
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 225 14857
imp 14858 89
spec 14848 0 1520
mp 225 1520 13145
* 198 0
+ 14862 0
= 14863 0
spec 14854 0 1520
* 6 0
+ 14866 0
= 14867 1
mul0 198
law 14869
add0 14862
law 14871
subst 14868 14862 0 14870 14872
mp 14864 14865 14873
intro 14874
mp 14856 14861 14875
intro 14876
mp 14859 14860 14877
intro 14878
mp 14850 14851 14879
+ 576 5
= 14881 288
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 6219 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
mp 298 1520 1520
intro 14892
intro 14893
mp 300 1520 14894
intro 14895
dne 14896
+ 9500 5
= 14898 566
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 6234 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
= 6 288
imp 14909 89
s 173
+ 14911 1
= 14912 566
imp 14913 89
all 14914
imp 14915 89
+ 576 173
= 14917 288
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14916 14922
imp 14923 89
spec 14906 6 1520
imp 13176 89
+ 2745 1
= 14927 5
imp 14928 89
all 14929
imp 14930 89
imp 14926 14931
imp 5998 14932
spec 215 6 1520
spec 14933 288 14934
mp 8735 14935 1520
mp 14910 14936 1520
mp 14916 1520 14937
+ 293 6
= 14939 173
spec 14919 1 1520
+ 573 173
= 14942 1
s 294
s 9489
= 14945 198
refl 14944
law 14947
subst 14946 294 17 1520 14948
addS 293 5
law 14950
subst 14943 14944 173 14949 14951
mp 14940 14941 14952
intro 14953
mp 14921 14938 14954
intro 14955
mp 14924 14925 14956
intro 14957
mp 14908 1520 14958
intro 14959
+ 576 0
= 14961 288
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
imp 5776 14966
imp 14967 89
spec 14906 0 1520
spec 225 117 1520
mp 5776 1520 14970
* 288 198
+ 14972 0
= 14973 173
spec 14963 198 1520
+ 9913 0
= 14976 1
+ 293 288
= 9757 1
+ 64 1
+ 64 173
= 14980 14981
= 1 566
= 1 173
refl 6
law 14985
subst 14984 6 288 1520 14986
refl 288
law 14988
subst 14983 288 6 14987 14989
+ 58 6
refl 14991
law 14992
subst 14982 6 288 14990 14993
subst 14979 14939 173 14952 14994
mulS 288 1
law 14996
add0 14972
law 14998
subst 14977 14972 14978 14997 14999
subst 14977 14978 173 14995 15000
mp 14974 14975 15001
intro 15002
mp 14965 14971 15003
intro 15004
mp 14968 14969 15005
intro 15006
mp 14908 1520 15007
intro 15008
mp 14910 14960 15009
intro 15010
dne 15011
mp 14908 1520 15012
intro 15013
gen 15014
mp 297 14897 15015
intro 15016
dne 15017
intro 15018
mp 300 1520 9647
intro 15020
dne 15021
mp 292 15019 15022
mp 14891 1520 15023
intro 15024
gen 15025
mp 303 1520 15026
intro 15027
dne 15028
intro 15029
gen 15030
mp 14840 14880 15031
gen 15032
mp 306 14828 15033
intro 15034
= 8 288
imp 15036 89
all 15037
imp 15038 89
imp 15039 273
imp 234 15040
all 15041
imp 15042 277
imp 15043 89
imp 15044 89
imp 234 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 285 15050
all 15051
imp 733 273
imp 234 15053
all 15054
imp 15055 205
imp 15056 89
imp 15057 89
imp 234 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
ind 285
= 59 173
imp 15065 89
all 15066
imp 15067 89
imp 733 15068
imp 234 15069
all 15070
imp 107 89
imp 15071 15072
imp 15073 89
imp 15074 89
imp 225 15075
imp 15076 89
spec 15061 198 1520
= 221 0
imp 15079 89
all 15080
imp 15081 89
spec 186 0 1520
spec 5785 1 5786
spec 5784 0 15084
mp 234 15085 1520
mp 733 15086 1520
mp 15082 15083 15087
intro 15088
dne 15089
intro 15090
intro 15091
gen 15092
mp 15071 1520 15093
mp 107 15094 9298
intro 15095
mp 15074 14861 15096
intro 15097
mp 15077 15078 15098
intro 15099
mp 15063 15064 15100
= 8 566
imp 15102 89
all 15103
imp 15104 89
imp 15105 273
imp 234 15106
all 15107
imp 640 89
imp 15108 15109
imp 15110 89
imp 15111 89
imp 234 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
* 5 173
= 221 15118
imp 15119 89
all 15120
imp 15121 89
* 17 288
= 59 15123
imp 15124 89
all 15125
imp 15126 89
imp 15039 15127
imp 234 15128
all 15129
= 118 15118
imp 15131 89
all 15132
imp 15133 89
imp 15134 89
imp 15130 15135
imp 15136 89
imp 15137 89
imp 15122 15138
imp 15139 89
spec 15115 14411 1520
spec 241 1 1520
spec 240 6 15142
mp 234 15143 1520
spec 225 5 1520
mp 6154 15144 15145
mp 15122 1520 15146
imp 14984 89
= 70 117
imp 15149 89
all 15150
imp 15151 89
= 70 153
imp 15153 89
all 15154
imp 15155 89
imp 15152 15156
spec 254 1 1520
spec 253 5 15158
spec 15157 173 15159
imp 368 421
imp 234 15161
spec 15162 1 1520
mp 234 15163 1520
spec 256 17 12466
spec 214 173 10019
mp 15039 15166 1520
mp 15148 15167 1520
mp 292 15165 15168
mp 269 15164 15169
mp 273 15160 15170
mp 15127 1520 15171
intro 15172
= 64 15118
spec 15125 5 1520
= 4371 15123
subst 1265 1 173 1520 2992
* 1 288
= 293 15178
spec 66 173 1520
spec 15179 5 15180
subst 15176 173 1 15177 15181
mp 15174 15175 15182
intro 15183
mp 15127 1520 15184
intro 15185
mp 15148 15173 15186
intro 15187
dne 15188
intro 15189
intro 15190
gen 15191
mp 15130 1520 15192
= 8 15118
imp 15194 89
all 15195
imp 15196 89
spec 8106 1 8107
spec 6953 14411 15198
mp 126 15199 1520
spec 264 1 1520
spec 263 6 15201
mp 6154 15202 15145
mp 15197 15200 15203
mp 15134 15193 15204
intro 15205
mp 15137 15147 15206
intro 15207
mp 15140 15141 15208
intro 15209
intro 15210
mp 126 1520 1520
intro 15212
intro 15213
mp 278 1520 15214
intro 15215
dne 15216
mp 126 15211 15217
intro 15218
mp 276 1520 1520
intro 15220
intro 15221
mp 278 1520 15222
intro 15223
dne 15224
mp 276 15219 15225
intro 15226
mp 279 1520 1520
intro 15228
intro 15229
mp 281 1520 15230
intro 15231
dne 15232
mp 279 15227 15233
intro 15234
mp 281 1520 8696
intro 15236
dne 15237
mp 234 15235 15238
intro 15239
mp 282 15240 1520
mp 15117 1520 15241
intro 15242
gen 15243
mp 284 1520 15244
intro 15245
dne 15246
intro 15247
gen 15248
mp 15052 15101 15249
gen 15250
mp 287 15035 15251
intro 15252
+ 10688 1
= 15254 69
imp 15255 89
all 15256
imp 15257 89
= 25 10688
imp 15259 89
all 15260
imp 15261 89
= 118 11488
imp 15263 89
all 15264
imp 15265 89
+ 11488 1
= 15267 5
imp 15268 89
all 15269
imp 15270 89
imp 15271 126
imp 15266 15272
spec 6954 10685 6955
spec 15273 59 15274
= 5 10685
spec 10022 10685 10023
= 1 10688
refl 10685
law 15279
subst 15278 10685 5 10711 15280
mp 15276 15277 15281
mp 15262 15275 15282
= 15267 153
imp 15284 89
all 15285
imp 15286 89
imp 234 15287
imp 7010 15288
= 152 793
imp 15290 89
all 15291
imp 15292 89
imp 113 15293
imp 2736 15294
all 15295
= 5361 153
imp 15297 89
all 15298
imp 15299 89
imp 113 15300
imp 5828 15301
all 15302
all 15303
spec 162 5 1520
spec 15304 5 15305
spec 15296 51 15306
spec 15289 1 15307
mp 8727 15308 8729
mp 234 15309 1520
mp 15258 15283 15310
intro 15311
gen 15312
gen 15313
mp 265 15253 15314
intro 15315
+ 13179 1
= 15317 13177
imp 15318 89
all 15319
imp 15320 89
= 7439 18
imp 15322 89
all 15323
imp 15324 89
imp 15325 6951
all 15326
spec 171 5 1520
spec 15327 1 15328
spec 169 51 15329
= 174 13177
imp 15331 89
all 15332
imp 15333 89
= 15317 173
imp 15335 89
all 15336
imp 15337 89
+ 11639 1
= 15339 288
imp 15340 89
all 15341
imp 15342 89
= 15339 5
imp 15344 89
all 15345
imp 15346 89
imp 5998 15347
imp 15343 15348
+ 10861 1
= 15350 17
imp 15351 89
all 15352
imp 15353 89
= 15350 5
imp 15355 89
all 15356
imp 15357 89
imp 113 15358
imp 15354 15359
all 15360
spec 130 13177 1520
spec 15361 6 15362
spec 15349 13205 15363
= 13177 6
imp 13181 15347
spec 115 13177 1520
spec 15366 6 15367
subst 14984 6 10849 13194 14986
subst 13181 10849 6 15369 13178
mp 15365 15368 15370
mp 15338 15364 15371
= 7 13177
imp 15373 89
all 15374
imp 15375 89
imp 191 5998
imp 5846 15377
spec 6802 198 6803
spec 15378 13205 15379
mp 178 15380 1520
= 198 13205
imp 13204 191
spec 115 198 1520
spec 15383 13205 15384
subst 13208 13205 221 13207 13222
subst 13204 221 13205 15386 13224
mp 15382 15385 15387
mp 15376 15381 15388
mp 15334 15372 15389
mp 15321 15330 15390
intro 15391
gen 15392
gen 15393
mp 258 15316 15394
intro 15395
= 795 353
imp 15397 89
all 15398
imp 15399 89
* 117 64
= 15401 69
spec 15398 64 1520
* 132 4523
= 15404 1
* 243 5
* 793 17
= 15407 4371
refl 15406
law 15409
subst 15408 243 17 1520 15410
= 1 15407
spec 11989 1 11990
spec 4461 5 15413
subst 15412 15406 15401 15414 15410
subst 15405 15406 69 15411 15415
mp 15402 15403 15416
intro 15417
mp 15400 1520 15418
intro 15419
gen 15420
mp 246 1520 15421
intro 15422
dne 15423
intro 15424
gen 15425
gen 15426
gen 15427
mp 255 15396 15428
intro 15429
+ 12745 1
= 15431 69
imp 15432 89
all 15433
imp 15434 89
= 221 12745
imp 15436 89
all 15437
imp 15438 89
= 15431 5
imp 15440 89
all 15441
imp 15442 89
imp 15443 234
imp 15439 15444
spec 5785 12745 5786
spec 15445 59 15446
= 51 12745
= 51 1
imp 15449 234
spec 115 51 1520
spec 15450 12745 15451
= 1 12745
refl 12745
law 15454
subst 15453 12745 51 12760 15455
mp 15448 15452 15456
mp 15439 15447 15457
= 15431 153
imp 15459 89
all 15460
imp 15461 89
imp 234 15462
imp 498 15463
= 10221 793
imp 15465 89
all 15466
imp 15467 89
imp 113 15468
imp 364 15469
all 15470
spec 10236 5 10237
spec 15471 51 15472
spec 15464 1 15473
mp 230 15474 1520
mp 234 15475 1520
mp 15435 15458 15476
intro 15477
intro 15478
gen 15479
gen 15480
mp 242 15430 15481
intro 15482
gen 6160
mp 226 15483 15484
intro 15485
spec 6802 1 6803
spec 6861 5 15487
spec 9138 1 9139
mp 113 15489 1520
mp 192 15490 1520
mp 191 15488 15491
mp 209 15492 1520
mp 6886 6887 15493
intro 15494
dne 15495
intro 15496
intro 15497
gen 15498
gen 15499
mp 220 15486 15500
intro 15501
mp 197 14726 1520
= 567 117
imp 15504 89
all 15505
imp 15506 89
spec 15505 1 1520
+ 566 5
= 15509 1
= 1 138
refl 140
law 15512
subst 15511 140 17 1520 15513
subst 974 17 140 15514 6171
= 15509 133
+ 51 6426
+ 117 198
+ 132 6
= 1 15519
= 15519 1
+ 117 221
+ 132 10849
= 15523 1
+ 51 118
+ 51 7015
= 15526 221
spec 4488 1 4489
refl 15525
law 15529
subst 15527 118 6426 15528 15530
+ 132 221
+ 51 133
= 15532 15533
spec 11086 51 11087
spec 15534 1 15535
subst 15524 15525 15517 15531 15536
= 15519 133
refl 15518
law 15539
subst 15538 198 221 13224 15540
subst 15521 15522 15517 15537 15541
subst 15520 15518 15517 15542 15540
+ 11443 1
+ 10831 5
= 15545 1
+ 10831 1
= 15547 15533
spec 12636 117 12637
spec 15548 1 15549
subst 15546 15525 15517 15531 15550
= 15509 13
refl 670
law 15553
subst 15552 288 11443 11654 15554
subst 15510 15544 15517 15551 15555
subst 15510 15517 15518 15543 15556
subst 15516 198 5 6199 15557
subst 15510 140 17 15515 15558
mp 6856 15508 15559
intro 15560
mp 15507 1520 15561
intro 15562
gen 15563
mp 201 15503 15564
intro 15565
dne 15566
mp 6859 1520 15567
intro 15568
= 117 118
subst 15570 0 1 6132 7147
subst 5579 25 5 1520 15571
mp 37 1520 15572
intro 15573
dne 15574
mp 6859 1520 15575
intro 15576
mp 197 15569 15577
intro 15578
dne 15579
mp 6859 1520 15580
intro 15581
gen 15582
mp 112 1520 15583
intro 15584
dne 15585
intro 15586
intro 15587
gen 15588
gen 15589
mp 216 15502 15590
intro 15591
imp 191 89
= 8 173
imp 15594 89
all 15595
imp 15596 89
imp 15593 15597
all 15598
imp 211 15599
all 15600
imp 102 89
imp 15602 733
all 15603
ind 211
mp 102 1520 6064
intro 15606
dne 15607
intro 15608
gen 15609
mp 15604 15605 15610
= 25 288
imp 15612 89
all 15613
imp 15614 89
spec 180 1 1520
spec 179 17 15616
imp 15109 368
spec 15618 1 1520
imp 640 5808
spec 180 17 1520
spec 15620 1 15621
mp 126 15622 1520
subst 5780 198 5 6199 15623
mp 6859 1520 15624
intro 15625
mp 277 15619 15626
mp 269 15617 15627
subst 15105 198 5 6199 15628
mp 15615 1520 15629
intro 15630
gen 15631
mp 201 15503 15632
intro 15633
dne 15634
mp 15597 1520 15635
intro 15636
spec 102 6 1520
subst 15039 0 1 6132 15638
mp 15597 1520 15639
intro 15640
mp 197 15637 15641
intro 15642
dne 15643
intro 15644
gen 15645
intro 15646
gen 15647
mp 15601 15611 15648
mp 212 15592 15649
intro 15650
= 198 0
imp 15652 89
= 6 198
imp 15654 89
all 15655
imp 15656 89
imp 15653 15657
imp 203 15658
all 15659
imp 6111 89
= 0 198
imp 15662 89
all 15663
imp 15664 89
imp 15661 15665
ind 203
mp 6111 1520 5019
intro 15668
dne 15669
intro 15670
mp 15666 15667 15671
= 198 198
spec 15655 1 1520
refl 198
law 15675
mp 15673 15674 15676
intro 15677
intro 15678
intro 15679
gen 15680
mp 15660 15672 15681
mp 204 15651 15682
intro 15683
mp 191 15488 1520
spec 115 1 1520
spec 114 5 15686
mp 1265 15687 5158
mp 209 15685 15688
mp 6886 6887 15689
intro 15690
intro 15691
gen 15692
gen 15693
mp 195 15684 15694
intro 15695
nz 1
law 15697
+ 5 198
= 15699 7253
+ 1 6
= 15701 13210
= 6 0
imp 15702 15703
+ 1 173
= 15705 13
= 173 5
imp 15706 15707
all 15708
spec 46 198 1520
spec 15709 0 15710
spec 15704 5 15711
+ 17 6
= 15713 1
subst 13160 5 7253 7259 1520
+ 17 10849
= 15716 1
+ 17 221
= 15718 13170
spec 10935 51 10936
spec 15719 1 15720
subst 15717 12115 13157 13168 15721
= 15713 25
refl 15699
law 15724
subst 15723 198 221 13224 15725
subst 15714 12114 13157 15722 15726
subst 15714 13157 7 13199 15727
subst 15714 7 7253 15715 15728
mp 15700 15712 15729
mp 15652 15698 15730
mp 89 1520 15731
intro 15732
gen 15733
mp 184 1520 15734
intro 15735
dne 15736
intro 15737
gen 15738
mp 187 15696 15739
intro 15740
spec 5844 1 1520
+ 288 5
= 15743 198
subst 1001 5 25 7122 2910
= 15743 1
+ 51 42
s 25
s 140
= 1 15749
= 15749 1
+ 42 51
+ 852 51
= 15753 1
+ 1 13161
spec 12116 17 12118
+ 1 13179
+ 5 11639
= 15758 8
refl 15757
law 15760
subst 15759 13179 13161 13586 15761
= 6888 10933
spec 22 17 10635
spec 15763 51 15764
subst 15754 15757 15755 15762 15765
subst 15754 15755 15747 15756 15766
s 42
= 1 15753
+ 42 0
s 15770
+ 852 0
s 15772
= 15773 198
add0 42
law 15775
refl 15771
law 15777
subst 15774 15770 42 15776 15778
addS 42 0
law 15780
subst 15754 15771 15768 15779 15781
refl 15752
law 15783
subst 15769 15752 15768 15782 15784
= 15749 198
refl 15748
law 15787
subst 15786 25 42 6429 15788
subst 15751 15768 15752 15785 15789
subst 15751 15752 15747 15767 15790
subst 15750 15748 15747 15791 15788
+ 11443 5
= 15793 1
+ 51 140
= 15795 221
refl 13170
law 15797
subst 15796 25 42 6429 15798
= 15544 15525
spec 12636 17 12637
spec 15800 1 15801
subst 15794 13170 15747 15799 15802
= 15743 13
refl 174
law 15805
subst 15804 173 13161 13599 15806
subst 15746 13169 15747 15803 15807
subst 15746 15747 15748 15792 15808
subst 15744 25 5 15745 15809
mp 175 15742 15810
intro 15811
mp 5846 1520 15812
intro 15813
gen 15814
mp 112 1520 15815
intro 15816
dne 15817
intro 15818
gen 15819
gen 15820
mp 181 15741 15821
intro 15822
spec 135 1 1520
+ 118 5
= 15825 18
= 7439 118
= 7015 117
imp 15827 15828
= 7027 8
= 7026 5
imp 15830 15831
all 15832
spec 40 118 1520
spec 15833 17 15834
spec 15829 5 15835
+ 7015 17
= 15837 1
+ 1 852
+ 138 5
= 1 15840
= 15840 1
+ 766 5
= 15843 1
+ 5 6426
spec 32 117 10951
+ 17 7015
= 15847 25
refl 10933
law 15849
subst 15848 118 6426 15528 15850
+ 17 133
= 6897 15852
spec 10594 117 10595
spec 15853 1 15854
subst 15844 10933 15845 15851 15855
subst 15844 15845 15839 15846 15856
= 15840 13
refl 164
law 15859
subst 15858 140 852 6716 15860
subst 15842 6888 15839 15857 15861
subst 15841 164 15839 15862 15860
+ 6426 5
+ 6767 17
= 15865 1
+ 1 140
+ 5 138
= 15868 8
refl 15867
law 15870
subst 15869 140 852 6716 15871
+ 6767 1
= 15873 7424
spec 22 117 10635
spec 15874 5 15875
subst 15866 15867 15839 15872 15876
= 15837 42
refl 15825
law 15879
subst 15878 118 6426 15528 15880
subst 15838 15864 15839 15877 15881
subst 15838 15839 164 15863 15882
subst 15838 164 18 1520 15883
mp 15826 15836 15884
mp 119 15824 15885
intro 15886
mp 137 1520 15887
intro 15888
gen 15889
mp 167 1520 15890
intro 15891
dne 15892
intro 15893
gen 15894
gen 15895
gen 15896
mp 172 15823 15897
intro 15898
+ 1148 1
= 15900 151
imp 15901 89
all 15902
imp 15903 89
+ 3519 1
= 15905 1148
imp 15906 89
all 15907
imp 15908 89
+ 4373 795
+ 1148 15910
= 15911 151
spec 15907 15910 1520
+ 1123 64
+ 3519 15914
= 15915 4398
= 1 7039
refl 480
law 15918
subst 15917 480 132 1520 15919
subst 4879 132 480 15920 5966
* 7039 5
+ 1123 15922
+ 3519 15923
* 7039 1
= 15924 15925
= 1 7015
refl 118
law 15928
subst 15927 118 17 1520 15929
subst 974 17 118 15930 6171
= 15924 1
+ 4373 4313
+ 4387 15933
+ 64 15934
* 480 118
* 7039 7015
= 1 15937
= 15937 1
* 6774 6426
+ 17 517
* 15941 6767
= 15942 1
+ 64 4373
+ 4387 4313
+ 15944 15945
+ 4523 1123
+ 4389 4324
+ 15947 15948
= 15949 1
+ 4373 15945
+ 64 15951
+ 1123 15948
+ 4523 15953
= 15954 11328
+ 1123 4472
+ 4389 12621
= 15956 15957
spec 13642 4387 13643
spec 15958 4313 15959
refl 15952
law 15961
subst 15955 15951 15934 15960 15962
+ 15947 1
+ 4523 12621
= 15964 15965
spec 11434 4373 11435
spec 15966 15945 15967
subst 15950 15952 15935 15963 15968
* 5 6426
* 369 6426
+ 15970 15971
* 17 6767
* 517 6767
+ 15973 15974
= 15975 1
+ 15944 15971
+ 15947 15974
= 15978 15964
= 15974 1
+ 770 1148
+ 1086 3519
= 15982 1
+ 4387 1148
+ 4389 3519
= 15985 4472
spec 4381 117 4382
refl 15984
law 15988
subst 15986 1148 4313 15987 15989
+ 1 3519
= 15982 15991
refl 15981
law 15993
subst 15992 770 4387 4400 15994
subst 15983 15984 15945 15990 15995
* 517 8
+ 1086 1088
= 15997 15998
spec 8030 1 8031
spec 15999 117 16000
subst 15980 15981 15945 15996 16001
refl 15977
law 16003
subst 15979 15971 15945 16002 16004
+ 1 15974
= 15975 16006
= 15973 1
+ 59 4373
+ 69 1123
= 16010 13465
refl 16009
law 16012
subst 16011 59 64 12681 16013
spec 10702 1 10703
spec 72 117 16015
subst 16008 16009 15944 16014 16016
refl 15972
law 16018
subst 16007 15970 15944 16017 16019
subst 15976 15977 15946 16005 16020
* 15941 1
+ 70 1088
= 16022 16023
* 140 1
+ 243 59
= 16025 16026
all 16027
spec 80 5 1520
spec 16028 369 16029
spec 16024 6426 16030
subst 15943 15972 15946 16021 16031
subst 15943 15946 15935 15969 16032
* 6774 118
* 15941 7015
= 16035 16022
refl 16034
law 16037
subst 16036 118 6426 15528 16038
* 1 7015
= 15937 16040
spec 6499 5 6500
refl 15936
law 16043
subst 16041 480 6774 16042 16044
subst 15939 16034 15940 16039 16045
subst 15939 15940 15935 16033 16046
subst 15938 15936 15935 16047 16044
+ 4387 4373
+ 64 16049
+ 4313 16050
+ 4389 1123
+ 4523 16052
+ 4324 16053
= 16054 1
+ 4313 16049
+ 64 16056
+ 4324 16052
+ 4523 16058
= 16059 11328
= 16058 1
+ 4313 4373
+ 4387 16062
+ 4324 1123
+ 4389 16064
= 16065 4472
+ 4324 1
+ 1 4324
= 16067 16068
spec 15 4313 1520
spec 16069 4373 16070
refl 16063
law 16072
subst 16066 16062 15933 16071 16073
+ 4324 4472
+ 4389 16067
= 16075 16076
* 369 524
+ 16078 8
+ 16078 1
+ 5 16080
= 16079 16081
all 16082
spec 34 4313 1520
spec 16083 4387 16084
spec 16077 4373 16085
subst 16061 16063 15934 16074 16086
refl 16057
law 16088
subst 16060 16056 15934 16087 16089
+ 4324 11328
+ 4523 16067
= 16091 16092
spec 16083 64 16084
spec 16093 16049 16094
subst 16055 16057 15935 16090 16095
* 480 1
+ 4373 16097
+ 4313 16098
+ 4324 15923
= 16100 16067
= 15923 1
+ 64 4387
+ 4373 16103
+ 4523 4389
+ 1123 16105
= 16106 1
+ 4373 4387
+ 64 16108
+ 1123 4389
+ 4523 16110
= 16111 11328
spec 13466 4387 13467
refl 16109
law 16114
subst 16112 16108 16049 16113 16115
+ 1123 11328
= 16117 15965
spec 13642 64 13643
spec 16118 4387 16119
subst 16107 16109 16050 16116 16120
= 15923 12621
= 15922 1
* 6774 1
* 15941 5
= 16125 1
+ 59 770
+ 69 1086
= 16128 1
+ 64 770
+ 4523 1086
= 16131 11328
refl 16130
law 16133
subst 16132 770 4387 4400 16134
= 16128 7999
refl 16127
law 16137
subst 16136 59 64 12681 16138
subst 16129 16130 16103 16135 16139
spec 16024 1 16030
subst 16126 16127 16103 16140 16141
= 15922 64
refl 16097
law 16144
subst 16143 480 6774 16042 16145
subst 16123 16124 16103 16142 16146
refl 16098
law 16148
subst 16122 16097 16103 16147 16149
subst 16102 16104 16050 16121 16150
refl 16099
law 16152
subst 16101 16098 16050 16151 16153
+ 1 15923
= 15924 16155
+ 1148 16098
refl 16157
law 16158
subst 16156 1148 4313 15987 16159
subst 15932 16099 16051 16154 16160
subst 15932 16051 15935 16096 16161
subst 15932 15935 15936 16048 16162
subst 15926 118 17 15931 16163
subst 15916 480 132 15921 16164
mp 15912 15913 16165
intro 16166
mp 15909 1520 16167
intro 16168
gen 16169
mp 121 1520 16170
intro 16171
dne 16172
mp 15904 1520 16173
intro 16174
gen 16175
mp 136 1520 16176
intro 16177
dne 16178
intro 16179
intro 16180
gen 16181
gen 16182
gen 16183
gen 16184
mp 163 15899 16185
intro 16186
+ 369 117
+ 16188 1
= 16189 138
imp 16190 89
all 16191
imp 16192 89
+ 517 132
+ 16194 1
= 16195 16188
imp 16196 89
all 16197
imp 16198 89
+ 16188 8
= 16200 138
spec 16197 8 1520
+ 16194 18
= 16203 6426
= 16203 7040
= 16203 1
+ 5 7378
+ 1 16207
+ 480 118
+ 7039 7015
= 1 16210
= 16210 1
+ 6774 6426
+ 15941 6767
= 16214 1
+ 1 7378
+ 5 16216
spec 32 7378 10951
+ 369 6426
+ 5 16219
+ 517 6767
+ 17 16221
= 16222 25
= 16221 1
+ 1 16188
+ 5 16194
= 16226 8
spec 6499 117 6500
refl 16225
law 16229
subst 16227 16188 7378 16228 16230
+ 524 8
+ 5 3884
= 16232 16233
all 16234
spec 34 369 1520
spec 16235 1 16236
spec 6383 117 16237
subst 16224 16225 16216 16231 16238
refl 16220
law 16240
subst 16223 16219 16216 16239 16241
+ 15941 1
+ 17 5829
= 16243 16244
spec 10594 369 10595
spec 16245 6426 16246
subst 16215 16220 16217 16242 16247
subst 16215 16217 16208 16218 16248
+ 6774 118
+ 15941 7015
= 16251 16243
refl 16250
law 16253
subst 16252 118 6426 15528 16254
+ 1 7015
= 16210 16256
refl 16209
law 16258
subst 16257 480 6774 16042 16259
subst 16212 16250 16213 16255 16260
subst 16212 16213 16208 16249 16261
subst 16211 16209 16208 16262 16259
+ 7378 13
+ 7388 6855
= 16265 1
+ 1 6774
+ 117 16267
+ 5 15941
+ 132 16269
= 16270 1
+ 117 6774
+ 1 16272
+ 132 15941
+ 5 16274
= 16275 8
+ 132 25
= 16277 15852
spec 11086 5 11087
spec 16278 369 16279
refl 16273
law 16281
subst 16276 16272 16207 16280 16282
spec 7425 6774 11094
subst 16271 16273 16208 16283 16284
+ 369 13
+ 117 16286
+ 517 6855
+ 132 16288
= 16289 133
= 16288 1
+ 1 480
+ 5 7039
= 16293 8
refl 16292
law 16295
subst 16294 480 6774 16042 16296
spec 6383 5 16237
subst 16291 16292 16267 16297 16298
refl 16287
law 16300
subst 16290 16286 16267 16299 16301
+ 7388 1
+ 132 5829
= 16303 16304
= 7777 11083
all 16306
spec 23 117 1520
spec 16307 369 16308
spec 16305 13 16309
subst 16266 16287 16268 16302 16310
subst 16266 16268 16208 16285 16311
+ 7378 8
+ 7388 18
= 16314 16303
refl 16313
law 16316
subst 16315 8 13 7732 16317
+ 1 18
= 16203 16319
refl 16200
law 16321
subst 16320 16188 7378 16228 16322
subst 16206 16313 16264 16318 16323
subst 16206 16264 16208 16312 16324
subst 16206 16208 16209 16263 16325
subst 16205 118 17 15931 16326
subst 16204 480 132 15921 16327
mp 16201 16202 16328
intro 16329
mp 16199 1520 16330
intro 16331
gen 16332
mp 121 1520 16333
intro 16334
dne 16335
mp 16193 1520 16336
intro 16337
gen 16338
mp 136 1520 16339
intro 16340
dne 16341
intro 16342
intro 16343
gen 16344
gen 16345
gen 16346
gen 16347
mp 150 16187 16348
intro 16349
= 7423 17
spec 5826 8 1520
+ 369 18
= 16353 1
= 16353 13
= 1 7026
subst 16356 7015 117 1520 8316
refl 117
law 16358
subst 1606 117 7015 16357 16359
+ 1 6767
+ 7026 5
= 1 16362
= 16362 1
+ 6909 5
= 16365 1
+ 5 4487
spec 32 132 10951
+ 17 480
= 16369 25
spec 4562 1 4563
refl 7424
law 16372
subst 16370 133 4487 16371 16373
+ 17 4560
= 6910 16375
spec 10594 132 10595
spec 16376 1 16377
subst 16366 7424 16367 16374 16378
subst 16366 16367 16361 16368 16379
= 16362 13
spec 4562 5 4563
refl 7439
law 16383
subst 16381 7015 6767 16382 16384
subst 16364 15873 16361 16380 16385
subst 16363 7439 16361 16386 16384
+ 132 13
+ 369 6855
= 16389 1
+ 5 7026
= 16391 8
refl 16256
law 16393
subst 16392 7015 6767 16382 16394
spec 6384 1 6385
spec 11085 5 16396
subst 16390 16256 16361 16395 16397
= 16353 4560
refl 7423
law 16400
subst 16399 8 13 7732 16401
subst 16354 16388 16361 16398 16402
subst 16354 16361 7439 16387 16403
subst 16355 7015 117 16360 16404
subst 16354 118 17 15931 16405
mp 16351 16352 16406
intro 16407
mp 5828 1520 16408
intro 16409
gen 16410
mp 121 1520 16411
intro 16412
dne 16413
mp 6951 1520 16414
intro 16415
gen 16416
mp 121 1520 16417
intro 16418
dne 16419
intro 16420
intro 16421
gen 16422
gen 16423
gen 16424
mp 131 16350 16425
intro 16426
= 7253 1
spec 111 0 1520
= 5177 1
subst 16430 5 1 1520 7256
mp 16428 16429 16431
intro 16432
intro 16433
gen 16434
gen 16435
mp 116 16427 16436
intro 16437
= 13205 198
spec 105 51 1520
= 1 6
subst 16441 198 221 13224 15676
subst 13209 221 198 16442 13207
mp 16439 16440 16443
intro 16444
gen 16445
mp 108 16438 16446
intro 16447
spec 100 1 1520
mp 3 16449 5523
intro 16450
gen 16451
mp 103 16448 16452
intro 16453
= 13210 1
spec 95 0 1520
mp 16455 16456 13214
intro 16457
gen 16458
mp 98 16454 16459
intro 16460
* 1 0
= 16462 0
spec 90 0 1520
mul0 1
law 16465
mp 16463 16464 16466
intro 16467
gen 16468
mp 93 16461 16469
intro 16470
* 69 198
* 5 198
* 17 16473
= 16472 16474
imp 84 16475
all 16476
* 59 0
* 5 16462
= 16478 16479
ind 84
* 69 0
= 16482 1
= 5239 70
= 1 5247
refl 16462
law 16486
subst 16485 16462 0 16466 16487
refl 5247
law 16489
subst 16484 0 16462 16488 16490
= 1 5239
mul0 5
law 16493
subst 16492 5247 0 16494 16490
subst 5010 5247 16479 16491 16495
mul0 59
law 16497
subst 16483 0 16479 16496 16498
mp 16480 16481 16499
* 353 6
= 16501 1
+ 82 69
* 353 5
+ 16504 353
= 16505 1
+ 83 69
+ 13890 353
= 16508 1
+ 59 5
* 17 16510
+ 69 17
* 117 16512
= 16513 243
* 17 6
= 1 16515
mulS 5 1
law 16517
refl 16473
law 16519
subst 16516 16473 16510 16518 16520
refl 16511
law 16522
subst 16514 16510 16473 16521 16523
= 1 16513
* 117 894
+ 13890 243
= 16526 16527
spec 4479 59 4480
spec 16528 5 16529
subst 16525 16511 16507 16530 16523
subst 16509 16511 16474 16524 16531
= 16505 12969
refl 16503
law 16534
subst 16533 82 83 1520 16535
subst 16506 16507 16474 16532 16536
mulS 69 1
law 16538
subst 16502 16503 16474 16537 16539
intro 16540
gen 16541
mp 16477 16500 16542
gen 16543
gen 16544
mp 87 16471 16545
intro 16546
* 825 5
= 16548 1
* 1 18
* 5 825
= 16551 1
+ 4371 64
+ 4373 4523
= 16554 1
+ 70 64
+ 153 4523
= 16557 5262
spec 66 1 1520
spec 65 5 16559
refl 16556
law 16561
subst 16558 64 59 16560 16562
+ 1 4523
= 16554 16564
spec 65 17 16559
refl 16553
law 16567
subst 16565 4371 70 16566 16568
subst 16555 16556 77 16563 16569
* 5 118
+ 4373 59
= 16571 16572
spec 73 17 10739
spec 16573 5 16574
subst 16552 16553 77 16570 16575
* 825 1
* 1 825
= 16577 16578
spec 66 18 1520
spec 16579 1 16580
subst 16549 16550 77 16576 16581
gen 16582
gen 16583
gen 16584
mp 81 16547 16585
intro 16586
* 17 15699
* 17 198
+ 69 16589
= 16588 16590
imp 72 16591
all 16592
* 5 13210
+ 59 5247
= 16594 16595
ind 72
* 17 7253
= 16598 1
= 69 1
+ 59 0
+ 69 0
= 16602 894
refl 16601
law 16604
subst 16603 0 5247 16495 16605
= 1 16602
add0 59
law 16608
subst 16607 16601 59 16609 16605
subst 16600 16601 16595 16606 16610
= 16598 70
refl 16594
law 16613
subst 16612 13210 1 13214 16614
subst 16599 59 16595 16611 16615
mp 16596 16597 16616
* 117 15713
= 16618 1
* 17 9
s 18
* 117 16621
= 16622 1
+ 68 17
* 117 18
+ 16625 117
= 16626 1
+ 71 17
+ 353 153
+ 16629 117
= 16630 1
+ 70 17
+ 69 16632
+ 153 117
+ 353 16634
= 16635 915
* 117 6
= 1 16637
mulS 17 1
law 16639
refl 16589
law 16641
subst 16638 16589 16632 16640 16642
refl 16633
law 16644
subst 16636 16632 16589 16643 16645
+ 16629 1
+ 353 5262
= 16647 16648
+ 5583 1
+ 946 8
= 16650 16651
all 16652
spec 23 69 1520
spec 16653 70 16654
spec 16649 17 16655
subst 16631 16633 16590 16646 16656
= 16626 6426
refl 16624
law 16659
subst 16658 68 71 1520 16660
subst 16627 16628 16590 16657 16661
mulS 17 8
law 16663
subst 16623 16624 16590 16662 16664
= 16618 243
addS 5 1
law 16667
refl 16588
law 16669
subst 16666 15699 9 16668 16670
subst 16619 16620 16590 16665 16671
intro 16672
gen 16673
mp 16593 16617 16674
gen 16675
gen 16676
mp 75 16587 16677
intro 16678
= 16473 14744
imp 65 16680
all 16681
= 16462 48
ind 65
= 5247 1
= 1 1037
refl 48
law 16687
subst 16686 48 0 5181 16688
subst 16685 0 48 16689 16466
mp 16683 16684 16690
= 16515 1
= 16512 1
+ 64 5
* 6 17
= 1 16695
spec 62 1 1520
spec 61 5 16697
refl 14744
law 16699
subst 16696 14744 16694 16698 16700
= 16512 42
refl 16510
law 16703
subst 16702 59 64 1520 16704
subst 16693 16694 14744 16701 16705
subst 16692 16510 14744 16706 16518
intro 16707
gen 16708
mp 16682 16691 16709
gen 16710
mp 67 16679 16711
intro 16712
* 6 198
+ 16473 198
= 16714 16715
imp 61 16716
all 16717
+ 16462 0
= 14862 16719
ind 61
= 14866 1
+ 5247 0
= 1 16723
add0 16462
law 16725
refl 16719
law 16727
subst 16724 16719 16462 16726 16728
subst 5010 16462 16719 16729 16488
subst 16722 0 16719 16730 14870
mp 16720 16721 16731
* 173 6
= 16733 1
+ 5859 173
= 16735 1
+ 60 6
+ 69 5
+ 16738 173
= 16739 1
+ 60 5
s 16741
+ 16738 17
s 16743
= 16744 1
+ 16510 1
s 16746
+ 16512 5
s 16748
= 16749 1
+ 16510 198
+ 16512 6
= 16752 15701
refl 16751
law 16754
subst 16753 16510 16473 16521 16755
= 1 16752
addS 16510 1
law 16758
subst 16757 16751 16747 16759 16755
subst 16750 16751 16715 16756 16760
= 16744 198
+ 16738 1
+ 894 5
= 16763 16764
+ 450 1
+ 915 5
= 16766 16767
all 16768
spec 29 59 1520
spec 16769 1 16770
spec 16765 5 16771
refl 16742
law 16773
subst 16762 16741 16746 16772 16774
subst 16745 16747 16715 16761 16775
addS 60 5
law 16777
subst 16740 16742 16715 16776 16778
= 16735 15705
subst 16780 58 60 1520 14993
subst 16736 16737 16715 16779 16781
mulS 6 1
law 16783
subst 16734 14991 16715 16782 16784
intro 16785
gen 16786
mp 16718 16732 16787
gen 16788
mp 63 16713 16789
intro 16790
* 51 198
= 16792 198
imp 56 16793
all 16794
* 51 0
= 16796 0
ind 56
mul0 51
law 16799
mp 16797 16798 16800
* 51 6
= 16802 1
+ 55 51
+ 11140 51
= 16805 1
+ 55 0
s 16807
+ 11140 0
s 16809
= 16810 1
s 55
s 11140
= 16813 198
refl 16812
law 16815
subst 16814 55 1 1520 16816
= 16810 198
add0 55
law 16819
refl 16808
law 16821
subst 16818 16807 55 16820 16822
subst 16811 16812 198 16817 16823
addS 55 0
law 16825
subst 16806 16808 198 16824 16826
mulS 51 1
law 16828
subst 16803 16804 198 16827 16829
intro 16830
gen 16831
mp 16795 16801 16832
mp 57 16791 16833
intro 16834
= 10685 1
+ 16462 1
+ 5247 5
= 16838 1
= 16838 13
refl 16837
law 16841
subst 16840 16462 0 16466 16842
subst 16839 2 1 5523 16843
mulS 1 0
law 16845
subst 16836 16837 1 16844 16846
gen 16847
mp 54 16835 16848
intro 16849
* 0 198
= 16851 0
imp 49 16852
all 16853
* 0 0
= 16855 0
ind 49
mul0 0
law 16858
mp 16856 16857 16859
* 0 6
= 16861 1
+ 48 0
+ 1037 0
= 16864 1
add0 48
law 16866
subst 16865 48 0 1520 16867
mulS 0 1
law 16869
subst 16862 16863 0 16868 16870
intro 16871
gen 16872
mp 16854 16860 16873
mp 50 16850 16874
intro 16875
= 118 25
imp 16877 5066
= 133 8
imp 16879 5598
all 16880
spec 40 17 1520
spec 16881 5 16882
spec 16878 1 16883
= 852 1
spec 14 5 13206
subst 16885 13 8 16886 1520
subst 7129 42 8 16887 6429
mp 36 16884 16888
intro 16889
gen 16890
gen 16891
gen 16892
mp 47 16876 16893
intro 16894
+ 17 198
= 16896 15699
imp 16897 37
imp 38 16898
all 16899
= 7253 13210
imp 16901 109
ind 38
subst 16430 13210 1 13214 1520
subst 962 7253 1 16904 7259
intro 16905
mp 16902 16903 16906
= 15748 9
inj 25 8
law 16909
+ 117 6
= 16911 1
subst 16912 15699 9 16668 1520
= 1 16911
addS 17 1
law 16915
refl 16896
law 16917
subst 16914 16896 15748 16916 16918
subst 15751 16896 9 16913 16919
mp 16908 16910 16920
mp 36 1520 16921
intro 16922
intro 16923
gen 16924
mp 16900 16907 16925
gen 16926
gen 16927
mp 41 16895 16928
intro 16929
+ 117 18
= 16931 1
+ 825 5
= 16933 1
+ 6855 1
= 842 11355
spec 10594 17 10595
spec 16936 1 16937
= 16933 13
refl 19
law 16940
subst 16939 18 6855 6869 16941
subst 16934 16935 31 16938 16942
= 1 16933
+ 825 1
= 16945 11354
spec 7441 5 7442
spec 16946 1 16947
subst 16944 19 20 16948 16941
subst 16932 19 31 16943 16949
gen 16950
gen 16951
gen 16952
mp 35 16930 16953
intro 16954
+ 17 13
+ 140 17
= 1 16957
spec 7441 1 7442
spec 10593 5 16959
refl 26
law 16961
subst 16958 26 16956 16960 16962
= 16931 118
refl 20
law 16965
subst 16964 8 13 7732 16966
subst 16932 16956 26 16963 16967
subst 16934 20 26 16968 16948
gen 16969
gen 16970
gen 16971
mp 30 16955 16972
intro 16973
+ 18 198
+ 17 15699
= 16975 16976
imp 21 16977
all 16978
+ 8 0
+ 5 13210
= 16980 16981
ind 21
+ 18 0
= 16984 1
= 18 25
= 1 7253
refl 13210
law 16988
subst 16987 13210 1 13214 16989
subst 16986 1 13210 16990 7261
add0 8
law 16992
subst 16985 8 16981 16991 16993
mp 16982 16983 16994
+ 825 6
= 16996 1
s 19
s 16933
= 16999 1
s 20
s 16931
= 17002 1
+ 17 9
+ 117 16621
= 17005 118
= 1 15713
subst 17007 15699 9 16668 15725
refl 17004
law 17009
subst 17006 9 15699 17008 17010
= 1 17005
addS 17 8
law 17013
subst 17012 17004 17001 17014 17010
subst 17003 17004 16976 17011 17015
= 16999 198
refl 16998
law 17018
subst 17017 19 20 1520 17019
subst 17000 17001 16976 17016 17020
addS 18 1
law 17022
subst 16997 16998 16976 17021 17023
intro 17024
gen 17025
mp 16979 16995 17026
gen 17027
gen 17028
mp 24 16974 17029
intro 17030
= 15699 13152
imp 14 17032
all 17033
= 13210 2
ind 14
= 1 7767
refl 2
law 17038
subst 17037 2 1 5523 17039
subst 16428 1 2 17040 13214
mp 17035 17036 17041
= 16621 1
s 13
= 1 13155
spec 11 1 1520
spec 10 5 17046
subst 17045 13152 17044 17047 13226
= 16621 198
refl 9
law 17050
subst 17049 8 13 1520 17051
subst 17043 17044 13152 17048 17052
subst 15714 9 13152 17053 16668
intro 17054
gen 17055
mp 17034 17042 17056
gen 17057
mp 16 17031 17058
intro 17059
+ 6 198
s 15699
= 17061 17062
imp 10 17063
all 17064
+ 198 0
= 17066 13211
ind 10
+ 6 0
= 17069 1
subst 15654 1 13210 16990 15676
add0 198
law 17072
subst 17070 198 13211 17071 17073
mp 17067 17068 17074
+ 173 6
= 17076 1
s 7
s 13158
= 17079 1
s 9
s 16621
= 17082 198
refl 17081
law 17084
subst 17083 9 15699 17008 17085
= 17079 198
refl 17078
law 17088
subst 17087 7 9 1520 17089
subst 17080 17081 17062 17086 17090
addS 6 1
law 17092
subst 17077 17078 17062 17091 17093
intro 17094
gen 17095
mp 17065 17075 17096
gen 17097
mp 12 17060 17098
intro 17099
+ 0 198
= 17101 198
imp 3 17102
all 17103
+ 0 0
= 17105 0
ind 3
add0 0
law 17108
mp 17106 17107 17109
+ 0 6
= 17111 1
s 2
s 7767
= 17114 198
refl 17113
law 17116
subst 17115 2 1 1520 17117
addS 0 1
law 17119
subst 17112 17113 198 17118 17120
intro 17121
gen 17122
mp 17104 17110 17123
mp 4 17100 17124"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((n5 = 0) → (n14 = n13)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n5) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n5) → False)) → False) → (((∀ n15 : Nat, ((((n5 * n15) + n14) = n13) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ (n11 * n13)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + (n11 * n13))) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n15 : Nat, ((n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((n5 = 0) → (n8 = n6)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((∀ n10 : Nat, ((((n5 * n10) + n8) = n6) → False)) → False) → False)) → False)) → False)) → False) → (((((n5 = 0) → (n9 = n7)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → (((∀ n10 : Nat, ((((n5 * n10) + n9) = n7) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n9)))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n10) * n3))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, ((((n5 = 0) → (n14 = n13)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n5)) → ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n5)) ∧ (∃ n15 : Nat, (((n5 * n15) + n14) = n13))))) ∧ (((∃ n15 : Nat, (((Nat.succ (n11 * n13)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + (n11 * n13))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n15 : Nat, (n2 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + (n12 * n14))))))))))))))) → ((((n5 = 0) → (n8 = n6)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) ∧ (∃ n10 : Nat, (((n5 * n10) + n8) = n6))))) → ((((n5 = 0) → (n9 = n7)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) ∧ (∃ n10 : Nat, (((n5 * n10) + n9) = n7))))) → (n8 = n9))))))))))))))))))) :=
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
