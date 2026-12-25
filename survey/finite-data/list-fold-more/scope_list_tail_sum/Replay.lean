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
+ 14 2
= 238 6
imp 237 239
= 238 0
imp 241 10
all 242
imp 243 10
= 2 82
imp 244 245
imp 246 10
imp 240 247
imp 248 10
imp 232 249
imp 145 250
imp 130 251
imp 115 252
imp 98 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
all 261
imp 262 10
imp 81 263
imp 264 10"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 11 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 5 8
imp 97 92
all 98
imp 99 92
all 100
= 11 9
imp 102 92
all 103
imp 104 92
all 105
= 8 0
= 28 8
imp 108 92
all 109
imp 110 92
imp 107 111
all 112
all 113
v n3
+ 115 0
= 116 20
imp 117 92
all 118
imp 119 92
= 116 8
imp 121 92
all 122
imp 123 92
imp 111 124
imp 120 125
all 126
all 127
all 128
v n4
+ 130 0
= 131 115
imp 132 92
all 133
imp 134 92
+ 130 20
+ 136 0
+ 115 8
= 137 138
imp 139 92
all 140
imp 141 92
imp 111 142
imp 135 143
all 144
all 145
all 146
all 147
* 130 20
+ 149 0
* 115 8
= 150 151
imp 152 92
all 153
imp 154 92
imp 111 155
imp 135 156
all 157
all 158
all 159
all 160
+ 138 0
= 162 21
imp 163 92
all 164
imp 165 92
imp 166 120
all 167
all 168
all 169
s 20
+ 171 0
= 172 9
imp 173 92
all 174
imp 175 92
imp 111 176
all 177
all 178
= 10 8
imp 180 92
all 181
imp 182 92
imp 183 92
all 184
= 172 8
imp 186 92
all 187
imp 188 92
imp 107 92
imp 189 190
all 191
all 192
= 0 1
imp 194 92
s 0
= 8 196
imp 197 92
all 198
imp 199 92
imp 195 200
all 201
imp 111 92
= 11 20
imp 204 92
all 205
imp 206 92
imp 203 207
all 208
all 209
imp 190 189
imp 111 211
all 212
all 213
imp 207 107
imp 111 215
all 216
all 217
+ 54 0
= 219 9
imp 220 92
all 221
imp 222 92
all 223
= 219 20
imp 225 92
all 226
imp 227 92
= 219 8
imp 229 92
all 230
imp 231 92
= 219 72
imp 233 92
all 234
imp 235 92
imp 232 236
imp 228 237
all 238
all 239
* 115 0
= 241 20
imp 242 92
all 243
imp 244 92
= 241 72
imp 246 92
all 247
imp 248 92
imp 245 249
all 250
all 251
all 252
imp 176 111
all 254
all 255
= 28 72
imp 257 92
all 258
imp 259 92
imp 232 260
all 261
all 262
= 11 115
imp 264 92
all 265
imp 266 92
= 62 20
imp 268 92
all 269
imp 270 92
imp 267 271
imp 232 272
all 273
imp 124 92
imp 274 275
imp 276 92
imp 277 92
imp 232 278
imp 279 92
imp 280 92
all 281
imp 282 92
all 283
all 284
s 115
= 10 286
imp 287 92
all 288
imp 289 92
* 286 0
+ 291 8
= 292 20
imp 293 92
all 294
imp 295 92
imp 296 92
imp 290 297
imp 298 92
imp 299 92
all 300
imp 301 92
all 302
all 303
* 171 115
s 305
= 10 306
imp 307 92
all 308
imp 309 92
* 306 0
+ 311 8
= 312 130
imp 313 92
all 314
imp 315 92
imp 316 92
imp 310 317
imp 318 92
* 0 306
+ 320 8
= 130 321
imp 322 92
all 323
imp 324 92
imp 325 92
imp 310 326
imp 327 92
imp 319 328
all 329
all 330
all 331
all 332
imp 328 92
all 334
imp 335 92
all 336
all 337
all 338
imp 232 200
all 340
* 8 8
* 8 342
s 343
= 61 344
imp 345 92
all 346
imp 347 92
imp 232 348
all 349
* 115 20
* 351 62
* 151 73
= 352 353
all 354
all 355
all 356
all 357
= 219 130
imp 359 92
all 360
imp 361 92
= 11 130
imp 363 92
all 364
imp 365 92
v n5
= 62 367
imp 368 92
all 369
imp 370 92
imp 366 371
imp 232 372
all 373
= 28 115
imp 375 92
all 376
imp 377 92
= 10 20
imp 379 92
all 380
imp 381 92
* 171 367
s 383
* 384 8
* 286 367
s 386
* 387 0
s 388
= 385 389
imp 390 92
all 391
imp 392 92
imp 393 92
all 394
imp 395 92
imp 382 396
imp 378 397
imp 374 398
imp 362 399
all 400
all 401
all 402
all 403
s 73
* 8 405
+ 406 0
* 20 407
s 408
s 72
* 410 405
= 409 411
all 412
all 413
all 414
= 62 115
imp 416 92
all 417
imp 418 92
imp 207 419
imp 232 420
all 421
= 10 115
imp 423 92
all 424
imp 425 92
* 9 130
s 427
* 428 0
* 286 130
s 430
* 431 20
s 432
= 429 433
imp 434 92
all 435
imp 436 92
imp 426 437
all 438
imp 439 92
all 440
imp 441 92
imp 422 442
imp 228 443
all 444
all 445
s 291
+ 351 8
* 447 448
+ 20 449
* 0 448
+ 451 20
* 452 286
+ 453 8
= 450 454
all 455
all 456
all 457
all 458
= 172 431
imp 460 92
all 461
imp 462 92
* 0 431
+ 464 20
= 367 465
imp 466 92
all 467
imp 468 92
imp 469 92
imp 463 470
imp 471 92
* 431 0
= 473 8
imp 474 92
all 475
imp 476 92
+ 367 8
= 478 465
imp 479 92
all 480
imp 481 92
imp 482 92
imp 463 483
imp 484 92
imp 477 485
imp 472 486
all 487
all 488
all 489
all 490
all 491
= 219 115
imp 493 92
all 494
imp 495 92
= 62 130
imp 497 92
all 498
imp 499 92
imp 267 500
imp 232 501
all 502
= 8 465
imp 504 92
all 505
imp 506 92
imp 507 92
imp 463 508
imp 509 92
= 172 367
imp 511 92
all 512
imp 513 92
v n6
* 171 515
s 516
= 10 517
imp 518 92
all 519
imp 520 92
v n7
* 0 517
+ 523 8
= 522 524
imp 525 92
all 526
imp 527 92
imp 528 92
imp 521 529
imp 530 92
= 115 524
imp 532 92
all 533
imp 534 92
imp 535 92
imp 521 536
imp 537 92
imp 531 538
imp 514 539
all 540
all 541
imp 542 92
imp 510 543
imp 544 92
imp 545 92
all 546
imp 547 92
imp 267 548
imp 503 549
imp 496 550
all 551
all 552
all 553
all 554
imp 328 366
all 556
all 557
all 558
all 559
imp 203 382
all 561
all 562
s 130
+ 564 0
s 367
= 565 566
imp 567 92
all 568
imp 569 92
* 564 8
+ 571 115
= 572 367
* 564 0
+ 574 20
= 575 367
imp 576 207
imp 573 577
imp 570 578
all 579
all 580
all 581
all 582
all 583
all 584
= 172 286
imp 586 92
all 587
imp 588 92
+ 291 20
= 590 130
imp 591 92
all 592
imp 593 92
imp 594 92
imp 589 595
imp 596 92
= 292 130
imp 598 92
all 599
imp 600 92
imp 601 92
imp 290 602
imp 603 92
imp 604 107
imp 597 605
all 606
all 607
all 608
all 609
imp 328 319
all 611
all 612
all 613
all 614
= 10 431
imp 616 92
all 617
imp 618 92
+ 464 8
= 367 620
imp 621 92
all 622
imp 623 92
imp 624 92
imp 619 625
imp 626 92
imp 627 107
imp 472 628
all 629
all 630
all 631
all 632
all 633
= 131 8
imp 635 92
all 636
imp 637 92
* 171 130
s 639
= 10 640
imp 641 92
all 642
imp 643 92
* 0 640
+ 645 8
= 115 646
imp 647 92
all 648
imp 649 92
imp 650 92
imp 644 651
imp 652 92
imp 531 653
imp 514 654
all 655
all 656
imp 657 92
all 658
imp 659 92
imp 638 660
imp 274 661
imp 232 662
all 663
all 664
all 665
all 666
+ 286 0
s 571
= 668 669
imp 670 92
all 671
imp 672 92
* 0 669
+ 674 115
= 20 675
imp 676 92
all 677
imp 678 92
imp 679 92
imp 673 680
imp 681 92
= 172 515
imp 683 92
all 684
imp 685 92
* 171 522
s 687
= 10 688
imp 689 92
all 690
imp 691 92
v n8
* 0 688
+ 694 8
= 693 695
imp 696 92
all 697
imp 698 92
imp 699 92
imp 692 700
imp 701 92
imp 702 328
imp 686 703
all 704
all 705
imp 706 92
imp 682 707
imp 708 92
imp 709 92
all 710
imp 711 92
imp 712 92
all 713
imp 714 92
all 715
all 716
all 717
all 718
* 54 522
s 720
= 668 721
imp 722 92
all 723
imp 724 92
* 0 721
+ 726 115
= 693 727
imp 728 92
all 729
imp 730 92
imp 731 92
imp 725 732
imp 733 92
* 54 367
s 735
= 219 736
imp 737 92
all 738
imp 739 92
* 0 736
+ 741 1
= 515 742
imp 743 92
all 744
imp 745 92
imp 746 92
imp 740 747
imp 748 92
* 564 522
s 750
= 172 751
imp 752 92
all 753
imp 754 92
* 0 751
+ 756 20
= 693 757
imp 758 92
all 759
imp 760 92
imp 761 92
imp 755 762
imp 763 92
* 564 367
s 765
= 10 766
imp 767 92
all 768
imp 769 92
* 0 766
+ 771 8
= 515 772
imp 773 92
all 774
imp 775 92
imp 776 92
imp 770 777
imp 778 92
= 668 522
imp 780 92
all 781
imp 782 92
v n10
* 286 784
s 785
= 172 786
imp 787 92
all 788
imp 789 92
v n11
* 0 786
+ 792 20
= 791 793
imp 794 92
all 795
imp 796 92
imp 797 92
imp 790 798
imp 799 92
* 286 693
s 801
= 10 802
imp 803 92
all 804
imp 805 92
v n9
* 0 802
+ 808 8
= 807 809
imp 810 92
all 811
imp 812 92
imp 813 92
imp 806 814
imp 815 92
s 138
+ 817 0
s 564
* 819 791
s 820
= 818 821
imp 822 92
all 823
imp 824 92
v n12
* 0 821
+ 827 138
= 826 828
imp 829 92
all 830
imp 831 92
imp 832 92
imp 825 833
imp 834 92
s 21
+ 836 0
* 819 807
s 838
= 837 839
imp 840 92
all 841
imp 842 92
* 0 839
+ 844 21
= 784 845
imp 846 92
all 847
imp 848 92
imp 849 92
imp 843 850
imp 851 92
imp 852 92
imp 835 853
imp 854 92
imp 855 92
all 856
imp 857 92
imp 816 858
imp 800 859
imp 783 860
all 861
all 862
all 863
= 8 28
imp 864 865
imp 779 866
imp 764 867
imp 749 868
imp 734 869
all 870
all 871
all 872
all 873
all 874
all 875
all 876
all 877
imp 120 108
imp 378 194
imp 880 92
imp 879 881
imp 882 92
imp 864 883
imp 779 884
imp 764 885
imp 749 886
imp 734 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
hyp
mp 719 897 897
mp 896 898 897
intro 899
intro 900
= 0 20
* 54 693
s 903
= 565 904
imp 905 92
all 906
imp 907 92
* 0 904
+ 909 130
= 807 910
imp 911 92
all 912
imp 913 92
imp 914 92
imp 908 915
imp 916 92
* 54 515
s 918
= 219 919
imp 920 92
all 921
imp 922 92
* 0 919
+ 924 1
= 522 925
imp 926 92
all 927
imp 928 92
imp 929 92
imp 923 930
imp 931 92
* 566 693
s 933
= 668 934
imp 935 92
all 936
imp 937 92
* 0 934
+ 939 115
= 807 940
imp 941 92
all 942
imp 943 92
imp 944 92
imp 938 945
imp 946 92
* 566 515
s 948
= 10 949
imp 950 92
all 951
imp 952 92
* 0 949
+ 954 8
= 522 955
imp 956 92
all 957
imp 958 92
imp 959 92
imp 953 960
imp 961 92
= 668 693
imp 963 92
all 964
imp 965 92
* 286 791
s 967
= 172 968
imp 969 92
all 970
imp 971 92
* 0 968
+ 973 20
= 826 974
imp 975 92
all 976
imp 977 92
imp 978 92
imp 972 979
imp 980 92
* 286 807
s 982
= 10 983
imp 984 92
all 985
imp 986 92
* 0 983
+ 988 8
= 784 989
imp 990 92
all 991
imp 992 92
imp 993 92
imp 987 994
imp 995 92
* 819 826
s 997
= 818 998
imp 999 92
all 1000
imp 1001 92
v n13
* 0 998
+ 1004 138
= 1003 1005
imp 1006 92
all 1007
imp 1008 92
imp 1009 92
imp 1002 1010
imp 1011 92
* 819 784
s 1013
= 837 1014
imp 1015 92
all 1016
imp 1017 92
* 0 1014
+ 1019 21
= 791 1020
imp 1021 92
all 1022
imp 1023 92
imp 1024 92
imp 1018 1025
imp 1026 92
imp 1027 92
imp 1012 1028
imp 1029 92
imp 1030 92
all 1031
imp 1032 92
imp 996 1033
imp 981 1034
imp 966 1035
all 1036
all 1037
all 1038
= 20 116
imp 1039 1040
imp 962 1041
imp 947 1042
imp 932 1043
imp 917 1044
+ 566 0
* 54 807
s 1047
= 1046 1048
imp 1049 92
all 1050
imp 1051 92
* 0 1048
+ 1053 367
= 784 1054
imp 1055 92
all 1056
imp 1057 92
imp 1058 92
imp 1052 1059
imp 1060 92
= 219 721
imp 1062 92
all 1063
imp 1064 92
+ 726 1
= 693 1066
imp 1067 92
all 1068
imp 1069 92
imp 1070 92
imp 1065 1071
imp 1072 92
s 515
* 1074 807
s 1075
= 172 1076
imp 1077 92
all 1078
imp 1079 92
* 0 1076
+ 1081 20
= 784 1082
imp 1083 92
all 1084
imp 1085 92
imp 1086 92
imp 1080 1087
imp 1088 92
* 1074 522
s 1090
= 10 1091
imp 1092 92
all 1093
imp 1094 92
* 0 1091
+ 1096 8
= 693 1097
imp 1098 92
all 1099
imp 1100 92
imp 1101 92
imp 1095 1102
imp 1103 92
= 668 807
imp 1105 92
all 1106
imp 1107 92
* 286 826
s 1109
= 172 1110
imp 1111 92
all 1112
imp 1113 92
* 0 1110
+ 1115 20
= 1003 1116
imp 1117 92
all 1118
imp 1119 92
imp 1120 92
imp 1114 1121
imp 1122 92
= 10 786
imp 1124 92
all 1125
imp 1126 92
+ 792 8
= 791 1128
imp 1129 92
all 1130
imp 1131 92
imp 1132 92
imp 1127 1133
imp 1134 92
* 819 1003
s 1136
= 818 1137
imp 1138 92
all 1139
imp 1140 92
v n14
* 0 1137
+ 1143 138
= 1142 1144
imp 1145 92
all 1146
imp 1147 92
imp 1148 92
imp 1141 1149
imp 1150 92
= 837 821
imp 1152 92
all 1153
imp 1154 92
+ 827 21
= 826 1156
imp 1157 92
all 1158
imp 1159 92
imp 1160 92
imp 1155 1161
imp 1162 92
imp 1163 92
imp 1151 1164
imp 1165 92
imp 1166 92
all 1167
imp 1168 92
imp 1135 1169
imp 1123 1170
imp 1108 1171
all 1172
all 1173
all 1174
= 8 131
imp 1175 1176
imp 1104 1177
imp 1089 1178
imp 1073 1179
imp 1061 1180
all 1181
* 54 784
s 1183
= 668 1184
imp 1185 92
all 1186
imp 1187 92
* 0 1184
+ 1189 115
= 791 1190
imp 1191 92
all 1192
imp 1193 92
imp 1194 92
imp 1188 1195
imp 1196 92
= 219 904
imp 1198 92
all 1199
imp 1200 92
+ 909 1
= 807 1202
imp 1203 92
all 1204
imp 1205 92
imp 1206 92
imp 1201 1207
imp 1208 92
s 522
* 1210 784
s 1211
= 172 1212
imp 1213 92
all 1214
imp 1215 92
* 0 1212
+ 1217 20
= 791 1218
imp 1219 92
all 1220
imp 1221 92
imp 1222 92
imp 1216 1223
imp 1224 92
* 1210 693
s 1226
= 10 1227
imp 1228 92
all 1229
imp 1230 92
* 0 1227
+ 1232 8
= 807 1233
imp 1234 92
all 1235
imp 1236 92
imp 1237 92
imp 1231 1238
imp 1239 92
= 668 784
imp 1241 92
all 1242
imp 1243 92
* 286 1003
s 1245
= 172 1246
imp 1247 92
all 1248
imp 1249 92
* 0 1246
+ 1251 20
= 1142 1252
imp 1253 92
all 1254
imp 1255 92
imp 1256 92
imp 1250 1257
imp 1258 92
= 10 968
imp 1260 92
all 1261
imp 1262 92
+ 973 8
= 826 1264
imp 1265 92
all 1266
imp 1267 92
imp 1268 92
imp 1263 1269
imp 1270 92
* 819 1142
s 1272
= 818 1273
imp 1274 92
all 1275
imp 1276 92
v n15
* 0 1273
+ 1279 138
= 1278 1280
imp 1281 92
all 1282
imp 1283 92
imp 1284 92
imp 1277 1285
imp 1286 92
= 837 998
imp 1288 92
all 1289
imp 1290 92
+ 1004 21
= 1003 1292
imp 1293 92
all 1294
imp 1295 92
imp 1296 92
imp 1291 1297
imp 1298 92
imp 1299 92
imp 1287 1300
imp 1301 92
imp 1302 92
all 1303
imp 1304 92
imp 1271 1305
imp 1259 1306
imp 1244 1307
all 1308
all 1309
all 1310
imp 1311 865
imp 1240 1312
imp 1225 1313
imp 1209 1314
imp 1197 1315
all 1316
all 1317
* 54 791
s 1319
= 668 1320
imp 1321 92
all 1322
imp 1323 92
* 0 1320
+ 1325 115
= 826 1326
imp 1327 92
all 1328
imp 1329 92
imp 1330 92
imp 1324 1331
imp 1332 92
= 219 1048
imp 1334 92
all 1335
imp 1336 92
+ 1053 1
= 784 1338
imp 1339 92
all 1340
imp 1341 92
imp 1342 92
imp 1337 1343
imp 1344 92
* 564 791
s 1346
= 172 1347
imp 1348 92
all 1349
imp 1350 92
* 0 1347
+ 1352 20
= 826 1353
imp 1354 92
all 1355
imp 1356 92
imp 1357 92
imp 1351 1358
imp 1359 92
* 564 807
s 1361
= 10 1362
imp 1363 92
all 1364
imp 1365 92
* 0 1362
+ 1367 8
= 784 1368
imp 1369 92
all 1370
imp 1371 92
imp 1372 92
imp 1366 1373
imp 1374 92
* 286 1142
s 1376
= 172 1377
imp 1378 92
all 1379
imp 1380 92
* 0 1377
+ 1382 20
= 1278 1383
imp 1384 92
all 1385
imp 1386 92
imp 1387 92
imp 1381 1388
imp 1389 92
= 10 1110
imp 1391 92
all 1392
imp 1393 92
+ 1115 8
= 1003 1395
imp 1396 92
all 1397
imp 1398 92
imp 1399 92
imp 1394 1400
imp 1401 92
* 819 1278
s 1403
= 818 1404
imp 1405 92
all 1406
imp 1407 92
v n16
* 0 1404
+ 1410 138
= 1409 1411
imp 1412 92
all 1413
imp 1414 92
imp 1415 92
imp 1408 1416
imp 1417 92
= 837 1137
imp 1419 92
all 1420
imp 1421 92
+ 1143 21
= 1142 1423
imp 1424 92
all 1425
imp 1426 92
imp 1427 92
imp 1422 1428
imp 1429 92
imp 1430 92
imp 1418 1431
imp 1432 92
imp 1433 92
all 1434
imp 1435 92
imp 1402 1436
imp 1390 1437
imp 783 1438
all 1439
all 1440
all 1441
imp 1442 865
imp 1375 1443
imp 1360 1444
imp 1345 1445
imp 1333 1446
all 1447
all 1448
all 1449
* 54 826
s 1451
= 668 1452
imp 1453 92
all 1454
imp 1455 92
* 0 1452
+ 1457 115
= 1003 1458
imp 1459 92
all 1460
imp 1461 92
imp 1462 92
imp 1456 1463
imp 1464 92
= 791 742
imp 1466 92
all 1467
imp 1468 92
imp 1469 92
imp 740 1470
imp 1471 92
* 564 826
s 1473
= 172 1474
imp 1475 92
all 1476
imp 1477 92
* 0 1474
+ 1479 20
= 1003 1480
imp 1481 92
all 1482
imp 1483 92
imp 1484 92
imp 1478 1485
imp 1486 92
= 791 772
imp 1488 92
all 1489
imp 1490 92
imp 1491 92
imp 770 1492
imp 1493 92
* 286 1278
s 1495
= 172 1496
imp 1497 92
all 1498
imp 1499 92
* 0 1496
+ 1501 20
= 1409 1502
imp 1503 92
all 1504
imp 1505 92
imp 1506 92
imp 1500 1507
imp 1508 92
= 1142 809
imp 1510 92
all 1511
imp 1512 92
imp 1513 92
imp 806 1514
imp 1515 92
* 819 1409
s 1517
= 818 1518
imp 1519 92
all 1520
imp 1521 92
v n17
* 0 1518
+ 1524 138
= 1523 1525
imp 1526 92
all 1527
imp 1528 92
imp 1529 92
imp 1522 1530
imp 1531 92
= 1278 845
imp 1533 92
all 1534
imp 1535 92
imp 1536 92
imp 843 1537
imp 1538 92
imp 1539 92
imp 1532 1540
imp 1541 92
imp 1542 92
all 1543
imp 1544 92
imp 1516 1545
imp 1509 1546
imp 783 1547
all 1548
all 1549
all 1550
imp 1551 865
imp 1494 1552
imp 1487 1553
imp 1472 1554
imp 1465 1555
all 1556
all 1557
all 1558
all 1559
* 54 1003
s 1561
= 668 1562
imp 1563 92
all 1564
imp 1565 92
* 0 1562
+ 1567 115
= 1142 1568
imp 1569 92
all 1570
imp 1571 92
imp 1572 92
imp 1566 1573
imp 1574 92
* 564 1003
s 1576
= 172 1577
imp 1578 92
all 1579
imp 1580 92
* 0 1577
+ 1582 20
= 1142 1583
imp 1584 92
all 1585
imp 1586 92
imp 1587 92
imp 1581 1588
imp 1589 92
* 286 1409
s 1591
= 172 1592
imp 1593 92
all 1594
imp 1595 92
* 0 1592
+ 1597 20
= 1523 1598
imp 1599 92
all 1600
imp 1601 92
imp 1602 92
imp 1596 1603
imp 1604 92
* 819 1523
s 1606
= 818 1607
imp 1608 92
all 1609
imp 1610 92
v n18
* 0 1607
+ 1613 138
= 1612 1614
imp 1615 92
all 1616
imp 1617 92
imp 1618 92
imp 1611 1619
imp 1620 92
imp 1621 853
imp 1622 92
imp 1623 92
all 1624
imp 1625 92
imp 816 1626
imp 1605 1627
imp 783 1628
all 1629
all 1630
all 1631
imp 1632 865
imp 779 1633
imp 1590 1634
imp 749 1635
imp 1575 1636
all 1637
all 1638
all 1639
all 1640
all 1641
= 1278 727
imp 1643 92
all 1644
imp 1645 92
imp 1646 92
imp 725 1647
imp 1648 92
= 1278 757
imp 1650 92
all 1651
imp 1652 92
imp 1653 92
imp 755 1654
imp 1655 92
= 1612 793
imp 1657 92
all 1658
imp 1659 92
imp 1660 92
imp 790 1661
imp 1662 92
v n19
= 1664 828
imp 1665 92
all 1666
imp 1667 92
imp 1668 92
imp 825 1669
imp 1670 92
imp 1671 853
imp 1672 92
imp 1673 92
all 1674
imp 1675 92
imp 816 1676
imp 1663 1677
imp 783 1678
all 1679
all 1680
all 1681
imp 1682 865
imp 779 1683
imp 1656 1684
imp 749 1685
imp 1649 1686
all 1687
all 1688
all 1689
all 1690
all 1691
all 1692
spec 877 522 897
spec 1693 515 1694
spec 1642 367 1695
spec 1560 130 1696
spec 1450 115 1697
spec 1318 20 1698
spec 1182 8 1699
spec 1045 0 1700
mp 734 1701 897
mp 749 1702 897
mp 764 1703 897
mp 779 1704 897
mp 864 1705 897
refl 8
law 1707
subst 902 8 28 1706 1708
intro 1709
mp 879 897 1710
+ 20 1
= 28 1712
= 16 2
= 8 1
imp 1714 1715
spec 49 0 897
spec 48 1 1717
spec 1716 20 1718
= 138 0
= 20 0
+ 115 1
= 0 1722
spec 3 20 897
refl 1712
law 1725
subst 1723 1712 20 1724 1726
imp 267 1721
imp 124 1728
spec 217 8 897
spec 1729 20 1730
mp 378 1731 897
spec 118 0 897
mp 108 1733 1709
intro 1734
mp 120 1732 1735
subst 1721 20 1712 1727 1736
subst 1720 8 1712 1737 1709
mp 1713 1719 1738
intro 1739
mp 880 1711 1740
intro 1741
intro 1742
intro 1743
intro 1744
intro 1745
intro 1746
gen 1747
gen 1748
gen 1749
gen 1750
gen 1751
gen 1752
gen 1753
gen 1754
mp 896 901 1755
intro 1756
= 11 367
imp 1758 92
all 1759
imp 1760 92
+ 367 0
= 8 1762
imp 816 1763
imp 800 1764
all 1765
all 1766
imp 1761 1767
all 1768
imp 962 1040
imp 947 1770
imp 1104 1176
imp 1089 1772
all 1773
= 131 130
imp 1775 92
all 1776
imp 1777 92
spec 1768 115 897
spec 95 115 897
mp 1778 1779 1780
spec 1774 8 1781
spec 1771 0 1782
mp 764 1783 897
mp 779 1784 897
intro 1785
= 10 367
imp 1787 92
all 1788
imp 1789 92
s 286
* 1791 784
s 1792
= 172 1793
imp 1794 92
all 1795
imp 1796 92
* 0 1793
+ 1798 20
= 791 1799
imp 1800 92
all 1801
imp 1802 92
imp 1803 92
imp 1797 1804
imp 1805 92
* 1791 693
s 1807
= 10 1808
imp 1809 92
all 1810
imp 1811 92
* 0 1808
+ 1813 8
= 807 1814
imp 1815 92
all 1816
imp 1817 92
imp 1818 92
imp 1812 1819
imp 1820 92
imp 1821 1763
imp 1806 1822
all 1823
all 1824
imp 1790 1825
imp 1768 1826
all 1827
= 5 130
imp 1829 92
all 1830
imp 1831 92
= 172 1048
imp 1833 92
all 1834
imp 1835 92
+ 1053 20
= 784 1837
imp 1838 92
all 1839
imp 1840 92
imp 1841 92
imp 1836 1842
imp 1843 92
= 10 721
imp 1845 92
all 1846
imp 1847 92
+ 726 8
= 693 1849
imp 1850 92
all 1851
imp 1852 92
imp 1853 92
imp 1848 1854
imp 1855 92
imp 1856 1176
imp 1844 1857
all 1858
all 1859
imp 1832 1860
ind 1768
= 367 0
+ 130 1
+ 367 1
= 1865 1762
= 0 8
= 172 904
imp 1868 92
all 1869
imp 1870 92
+ 909 20
= 807 1872
imp 1873 92
all 1874
imp 1875 92
imp 1876 92
imp 1871 1877
imp 1878 92
= 10 904
imp 1880 92
all 1881
imp 1882 92
+ 909 8
= 807 1884
imp 1885 92
all 1886
imp 1887 92
imp 1888 92
imp 1883 1889
imp 1890 92
imp 1891 107
imp 1879 1892
= 10 1048
imp 1894 92
all 1895
imp 1896 92
+ 1053 8
= 784 1898
imp 1899 92
all 1900
imp 1901 92
imp 1902 92
imp 1897 1903
imp 1904 92
imp 1905 107
imp 1844 1906
all 1907
imp 1135 107
imp 800 1909
all 1910
all 1911
= 826 465
imp 1913 92
all 1914
imp 1915 92
imp 1916 92
imp 463 1917
imp 1918 92
= 826 620
imp 1920 92
all 1921
imp 1922 92
imp 1923 92
imp 619 1924
imp 1925 92
imp 1926 107
imp 1919 1927
all 1928
all 1929
all 1930
spec 633 522 897
spec 1931 515 1932
spec 1912 1 1933
spec 1908 0 1934
spec 1893 1 1935
mp 1856 1936 897
mp 1073 1937 897
refl 0
law 1939
subst 1867 0 1 1938 1940
refl 1864
law 1942
subst 1866 1 0 1941 1943
= 0 1865
add0 130
law 1946
subst 1945 1864 130 1947 1943
subst 1863 1864 131 1944 1948
= 10 1184
imp 1950 92
all 1951
imp 1952 92
+ 1189 8
= 791 1954
imp 1955 92
all 1956
imp 1957 92
imp 1958 92
imp 1953 1959
imp 1960 92
imp 1961 1721
imp 1197 1962
= 172 1320
imp 1964 92
all 1965
imp 1966 92
+ 1325 20
= 826 1968
imp 1969 92
all 1970
imp 1971 92
imp 1972 92
imp 1967 1973
imp 1974 92
= 10 1320
imp 1976 92
all 1977
imp 1978 92
+ 1325 8
= 826 1980
imp 1981 92
all 1982
imp 1983 92
imp 1984 92
imp 1979 1985
imp 1986 92
imp 1987 107
imp 1975 1988
all 1989
imp 1402 107
imp 1123 1991
all 1992
all 1993
= 1142 465
imp 1995 92
all 1996
imp 1997 92
imp 1998 92
imp 463 1999
imp 2000 92
= 1142 620
imp 2002 92
all 2003
imp 2004 92
imp 2005 92
imp 619 2006
imp 2007 92
imp 2008 107
imp 2001 2009
all 2010
all 2011
all 2012
spec 633 807 897
spec 2013 693 2014
spec 1994 1 2015
spec 1990 8 2016
spec 1963 130 2017
mp 1844 2018 897
mp 1061 2019 897
subst 1721 130 131 1949 2020
intro 2021
intro 2022
gen 2023
gen 2024
intro 2025
mp 1861 1862 2026
= 10 1347
imp 2028 92
all 2029
imp 2030 92
+ 1352 8
= 826 2032
imp 2033 92
all 2034
imp 2035 92
imp 2036 92
imp 2031 2037
imp 2038 92
imp 2039 92
all 2040
* 171 826
s 2042
= 10 2043
imp 2044 92
all 2045
imp 2046 92
* 0 2043
+ 2048 8
= 1003 2049
imp 2050 92
all 2051
imp 2052 92
imp 2053 92
imp 2047 2054
imp 2055 92
imp 2056 92
all 2057
imp 2058 92
= 1142 321
imp 2060 92
all 2061
imp 2062 92
imp 2063 92
imp 310 2064
imp 2065 92
imp 2066 92
all 2067
imp 2068 92
all 2069
spec 338 784 897
spec 2070 807 2071
spec 2059 20 2072
+ 515 8
= 20 2074
* 566 784
s 2076
= 10 2077
imp 2078 92
all 2079
imp 2080 92
* 0 2077
+ 2082 8
= 791 2083
imp 2084 92
all 2085
imp 2086 92
imp 2087 92
imp 2081 2088
imp 2089 92
imp 2090 92
all 2091
* 171 791
s 2093
= 10 2094
imp 2095 92
all 2096
imp 2097 92
* 0 2094
+ 2099 8
= 826 2100
imp 2101 92
all 2102
imp 2103 92
imp 2104 92
imp 2098 2105
imp 2106 92
imp 2107 92
all 2108
imp 2109 92
= 1003 321
imp 2111 92
all 2112
imp 2113 92
imp 2114 92
imp 310 2115
imp 2116 92
imp 2117 92
all 2118
imp 2119 92
all 2120
spec 338 807 897
spec 2121 693 2122
spec 2110 115 2123
+ 522 20
= 115 2125
s 1074
* 2127 1003
s 2128
= 818 2129
imp 2130 92
all 2131
imp 2132 92
* 0 2129
+ 2134 138
= 1142 2135
imp 2136 92
all 2137
imp 2138 92
imp 2139 92
imp 2133 2140
imp 2141 92
* 2127 791
s 2143
= 837 2144
imp 2145 92
all 2146
imp 2147 92
* 0 2144
+ 2149 21
= 826 2150
imp 2151 92
all 2152
imp 2153 92
imp 2154 92
imp 2148 2155
imp 2156 92
imp 2157 92
imp 2142 2158
imp 2159 92
imp 2160 92
all 2161
* 566 826
s 2163
= 172 2164
imp 2165 92
all 2166
imp 2167 92
* 0 2164
+ 2169 20
= 1003 2170
imp 2171 92
all 2172
imp 2173 92
imp 2174 92
imp 2168 2175
imp 2176 92
= 1046 807
imp 2178 92
all 2179
imp 2180 92
+ 1074 0
= 2182 784
imp 2183 92
all 2184
imp 2185 92
* 1074 1003
s 2187
= 668 2188
imp 2189 92
all 2190
imp 2191 92
* 0 2188
+ 2193 115
= 1142 2194
imp 2195 92
all 2196
imp 2197 92
imp 2198 92
imp 2192 2199
imp 2200 92
* 1074 791
s 2202
= 10 2203
imp 2204 92
all 2205
imp 2206 92
* 0 2203
+ 2208 8
= 826 2209
imp 2210 92
all 2211
imp 2212 92
imp 2213 92
imp 2207 2214
imp 2215 92
+ 130 8
s 2217
+ 2218 0
s 1210
* 2220 1142
s 2221
= 2219 2222
imp 2223 92
all 2224
imp 2225 92
* 0 2222
+ 2227 2217
= 1278 2228
imp 2229 92
all 2230
imp 2231 92
imp 2232 92
imp 2226 2233
imp 2234 92
* 2220 826
s 2236
= 837 2237
imp 2238 92
all 2239
imp 2240 92
* 0 2237
+ 2242 21
= 1003 2243
imp 2244 92
all 2245
imp 2246 92
imp 2247 92
imp 2241 2248
imp 2249 92
imp 2250 92
imp 2235 2251
imp 2252 92
imp 2253 92
all 2254
imp 2255 92
imp 2216 2256
imp 2201 2257
imp 2186 2258
+ 1210 0
= 2260 791
imp 2261 92
all 2262
imp 2263 92
* 1210 1142
s 2265
= 172 2266
imp 2267 92
all 2268
imp 2269 92
* 0 2266
+ 2271 20
= 1278 2272
imp 2273 92
all 2274
imp 2275 92
imp 2276 92
imp 2270 2277
imp 2278 92
* 1210 826
s 2280
= 10 2281
imp 2282 92
all 2283
imp 2284 92
* 0 2281
+ 2286 8
= 1003 2287
imp 2288 92
all 2289
imp 2290 92
imp 2291 92
imp 2285 2292
imp 2293 92
s 693
s 2295
* 2296 1278
s 2297
= 818 2298
imp 2299 92
all 2300
imp 2301 92
* 0 2298
+ 2303 138
= 1409 2304
imp 2305 92
all 2306
imp 2307 92
imp 2308 92
imp 2302 2309
imp 2310 92
* 2296 1003
s 2312
= 837 2313
imp 2314 92
all 2315
imp 2316 92
* 0 2313
+ 2318 21
= 1142 2319
imp 2320 92
all 2321
imp 2322 92
imp 2323 92
imp 2317 2324
imp 2325 92
imp 2326 92
imp 2311 2327
imp 2328 92
imp 2329 92
all 2330
imp 2331 92
imp 2294 2332
imp 2279 2333
imp 2264 2334
all 2335
= 668 826
imp 2337 92
all 2338
imp 2339 92
= 10 1246
imp 2341 92
all 2342
imp 2343 92
+ 1251 8
= 1142 2345
imp 2346 92
all 2347
imp 2348 92
imp 2349 92
imp 2344 2350
imp 2351 92
= 837 1273
imp 2353 92
all 2354
imp 2355 92
+ 1279 21
= 1278 2357
imp 2358 92
all 2359
imp 2360 92
imp 2361 92
imp 2356 2362
imp 2363 92
imp 2364 92
imp 1532 2365
imp 2366 92
imp 2367 92
all 2368
imp 2369 92
imp 2352 2370
imp 1509 2371
imp 2340 2372
all 2373
all 2374
spec 2375 130 897
spec 2336 8 2376
spec 2259 0 2377
mp 2181 2378 897
mp 2177 2379 897
mp 2090 2380 897
+ 693 115
= 130 2382
+ 693 8
+ 2384 0
+ 807 20
+ 2386 8
= 2387 0
+ 693 11
+ 807 0
+ 807 130
= 2390 2391
= 0 21
= 565 2144
imp 2394 92
all 2395
imp 2396 92
+ 2149 130
= 826 2398
imp 2399 92
all 2400
imp 2401 92
imp 2402 92
imp 2397 2403
imp 2404 92
+ 115 20
s 2406
+ 2407 0
= 2408 2237
imp 2409 92
all 2410
imp 2411 92
+ 2242 2406
= 1003 2413
imp 2414 92
all 2415
imp 2416 92
imp 2417 92
imp 2412 2418
imp 2419 92
= 10 2237
imp 2421 92
all 2422
imp 2423 92
+ 2242 8
= 1003 2425
imp 2426 92
all 2427
imp 2428 92
imp 2429 92
imp 2424 2430
imp 2431 92
= 21 0
imp 2432 2433
imp 2420 2434
= 172 2313
imp 2436 92
all 2437
imp 2438 92
+ 2318 20
= 1142 2440
imp 2441 92
all 2442
imp 2443 92
imp 2444 92
imp 2439 2445
imp 2446 92
= 10 2313
imp 2448 92
all 2449
imp 2450 92
+ 2318 8
= 1142 2452
imp 2453 92
all 2454
imp 2455 92
imp 2456 92
imp 2451 2457
imp 2458 92
imp 2459 107
imp 2447 2460
all 2461
= 10 1377
imp 2463 92
all 2464
imp 2465 92
+ 1382 8
= 1278 2467
imp 2468 92
all 2469
imp 2470 92
imp 2471 92
imp 2466 2472
imp 2473 92
imp 2474 107
imp 1390 2475
all 2476
all 2477
= 1409 465
imp 2479 92
all 2480
imp 2481 92
imp 2482 92
imp 463 2483
imp 2484 92
= 1409 620
imp 2486 92
all 2487
imp 2488 92
imp 2489 92
imp 619 2490
imp 2491 92
imp 2492 107
imp 2485 2493
all 2494
all 2495
all 2496
spec 633 791 897
spec 2497 784 2498
spec 2478 566 2499
spec 2462 11 2500
spec 2435 115 2501
mp 2157 2502 897
mp 2405 2503 897
refl 11
law 2505
subst 2393 11 115 2504 2506
refl 2382
law 2508
subst 2392 115 11 2507 2509
+ 8 693
+ 0 2511
+ 807 21
= 0 2513
= 2513 0
+ 693 16
+ 8 20
+ 807 2517
= 2518 0
+ 0 2384
+ 8 2386
= 2521 11
+ 0 807
= 2390 2523
spec 18 693 897
spec 2524 8 2525
refl 2520
law 2527
subst 2522 2384 2511 2526 2528
+ 807 11
+ 8 2390
= 2530 2531
+ 784 11
+ 784 0
+ 8 2534
= 2533 2535
all 2536
spec 37 693 897
spec 2537 0 2538
spec 2532 8 2539
subst 2519 2520 2512 2529 2540
= 2513 2390
= 28 45
spec 18 8 897
spec 2543 0 2544
refl 2389
law 2546
subst 2542 11 16 2545 2547
subst 2515 2516 2512 2541 2548
subst 2514 2389 2512 2549 2547
+ 2511 0
+ 20 807
+ 2552 8
= 2553 0
+ 0 693
+ 8 2555
+ 115 11
+ 8 116
= 2557 2558
all 2559
spec 37 8 897
spec 2560 0 2561
spec 35 693 2562
+ 693 0
+ 8 2564
+ 807 8
+ 20 2566
= 2567 28
spec 2524 0 2525
refl 2565
law 2570
subst 2568 2564 2555 2569 2571
+ 2552 0
+ 20 2390
= 2573 2574
= 162 2557
all 2576
spec 26 8 897
spec 2577 693 2578
spec 2575 0 2579
subst 2554 2565 2556 2572 2580
subst 2554 2556 2512 2563 2581
= 2387 16
refl 2385
law 2584
subst 2583 2384 2511 2526 2585
subst 2388 2551 2512 2582 2586
subst 2388 2512 2389 2550 2587
subst 2388 2389 2382 2510 2588
= 16 2387
= 0 115
= 172 2203
imp 2592 92
all 2593
imp 2594 92
+ 2208 20
= 826 2596
imp 2597 92
all 2598
imp 2599 92
imp 2600 92
imp 2595 2601
imp 2602 92
= 565 2266
imp 2604 92
all 2605
imp 2606 92
+ 2271 130
= 1278 2608
imp 2609 92
all 2610
imp 2611 92
imp 2612 92
imp 2607 2613
imp 2614 92
= 115 2390
imp 2294 2616
imp 2615 2617
* 2295 1278
s 2619
= 172 2620
imp 2621 92
all 2622
imp 2623 92
* 0 2620
+ 2625 20
= 1409 2626
imp 2627 92
all 2628
imp 2629 92
imp 2630 92
imp 2624 2631
imp 2632 92
* 2295 1003
s 2634
= 10 2635
imp 2636 92
all 2637
imp 2638 92
* 0 2635
+ 2640 8
= 1142 2641
imp 2642 92
all 2643
imp 2644 92
imp 2645 92
imp 2639 2646
imp 2647 92
= 8 2534
imp 2648 2649
imp 2633 2650
all 2651
+ 515 0
= 2653 784
imp 2654 92
all 2655
imp 2656 92
= 2653 1074
imp 2658 92
all 2659
imp 2660 92
+ 522 0
= 2662 1210
imp 2663 92
all 2664
imp 2665 92
= 2260 8
imp 2667 92
all 2668
imp 2669 92
= 2662 8
imp 2671 92
all 2672
imp 2673 92
imp 2670 2674
imp 2666 2675
= 2564 20
imp 2677 92
all 2678
imp 2679 92
= 2564 8
imp 2681 92
all 2682
imp 2683 92
imp 111 2684
imp 2680 2685
all 2686
spec 128 367 897
spec 2687 566 2688
spec 2676 807 2689
spec 105 367 897
mp 2661 2690 2691
mp 2186 2692 897
mp 2657 897 2693
spec 2652 20 2694
spec 2618 8 2695
mp 2201 2696 897
mp 2603 2697 897
refl 20
law 2699
subst 2591 20 2384 2698 2700
subst 2590 2384 20 2701 2585
subst 1720 2385 2382 2589 2702
= 1046 2129
imp 2704 92
all 2705
imp 2706 92
+ 2134 367
= 1142 2708
imp 2709 92
all 2710
imp 2711 92
imp 2712 92
imp 2707 2713
imp 2714 92
= 2182 2222
imp 2716 92
all 2717
imp 2718 92
+ 2227 515
= 1278 2720
imp 2721 92
all 2722
imp 2723 92
imp 2724 92
imp 2719 2725
imp 2726 92
= 10 2222
imp 2728 92
all 2729
imp 2730 92
+ 2227 8
= 1278 2732
imp 2733 92
all 2734
imp 2735 92
imp 2736 92
imp 2731 2737
imp 2738 92
imp 2739 1863
imp 2727 2740
= 172 2298
imp 2742 92
all 2743
imp 2744 92
+ 2303 20
= 1409 2746
imp 2747 92
all 2748
imp 2749 92
imp 2750 92
imp 2745 2751
imp 2752 92
= 10 2298
imp 2754 92
all 2755
imp 2756 92
+ 2303 8
= 1409 2758
imp 2759 92
all 2760
imp 2761 92
imp 2762 92
imp 2757 2763
imp 2764 92
imp 2765 107
imp 2753 2766
all 2767
= 10 1592
imp 2769 92
all 2770
imp 2771 92
+ 1597 8
= 1523 2773
imp 2774 92
all 2775
imp 2776 92
imp 2777 92
imp 2772 2778
imp 2779 92
imp 2780 107
imp 1605 2781
all 2782
all 2783
= 1612 465
imp 2785 92
all 2786
imp 2787 92
imp 2788 92
imp 463 2789
imp 2790 92
= 1612 620
imp 2792 92
all 2793
imp 2794 92
imp 2795 92
imp 619 2796
imp 2797 92
imp 2798 107
imp 2791 2799
all 2800
all 2801
all 2802
spec 633 1003 897
spec 2803 826 2804
spec 2784 566 2805
spec 2768 130 2806
spec 2741 28 2807
mp 2715 2808 897
mp 2142 2809 897
subst 1863 28 2382 2703 2810
intro 2811
mp 2157 897 897
intro 2813
intro 2814
mp 2159 897 2815
intro 2816
dne 2817
mp 2157 2812 2818
intro 2819
mp 2142 897 897
intro 2821
intro 2822
mp 2159 897 2823
intro 2824
dne 2825
mp 2142 2820 2826
intro 2827
mp 2160 2828 897
mp 2383 897 2829
intro 2830
gen 2831
mp 2162 2381 2832
intro 2833
dne 2834
mp 2126 897 2835
intro 2836
gen 2837
mp 2092 2124 2838
intro 2839
dne 2840
mp 2075 897 2841
intro 2842
gen 2843
mp 2041 2073 2844
intro 2845
dne 2846
intro 2847
intro 2848
gen 2849
gen 2850
intro 2851
intro 2852
gen 2853
mp 1828 2027 2854
mp 1769 1786 2855
intro 2856
intro 2857
intro 2858
intro 2859
intro 2860
gen 2861
gen 2862
gen 2863
gen 2864
gen 2865
gen 2866
gen 2867
gen 2868
mp 878 1757 2869
intro 2870
imp 366 271
imp 232 2872
all 2873
+ 367 20
+ 2875 0
= 2876 8
imp 2877 92
all 2878
imp 2879 92
imp 2880 92
imp 2874 2881
imp 2882 92
imp 2883 92
imp 232 2884
imp 2885 92
imp 2886 92
all 2887
+ 515 115
+ 2889 0
= 2890 8
imp 2891 92
all 2892
imp 2893 92
imp 2894 92
imp 274 2895
imp 2896 92
imp 2897 92
imp 232 2898
imp 2899 92
imp 2900 92
all 2901
imp 2902 92
spec 284 116 897
spec 2903 8 2904
* 566 8
s 2906
= 565 2907
imp 2908 92
all 2909
imp 2910 92
* 0 2907
+ 2912 130
= 20 2913
imp 2914 92
all 2915
imp 2916 92
imp 2917 92
imp 2911 2918
imp 2919 92
= 172 522
imp 2921 92
all 2922
imp 2923 92
* 171 693
s 2925
= 10 2926
imp 2927 92
all 2928
imp 2929 92
* 0 2926
+ 2931 8
= 807 2932
imp 2933 92
all 2934
imp 2935 92
imp 2936 92
imp 2930 2937
imp 2938 92
imp 2939 328
imp 2924 2940
all 2941
all 2942
imp 2943 92
imp 2920 2944
imp 2945 92
imp 2946 92
all 2947
imp 2948 92
imp 2949 92
all 2950
imp 2951 92
imp 702 653
imp 686 2953
all 2954
all 2955
imp 2956 92
all 2957
= 1762 8
imp 2959 92
all 2960
imp 2961 92
imp 1761 271
imp 232 2963
all 2964
= 2653 8
imp 2966 92
all 2967
imp 2968 92
imp 2939 653
imp 2924 2970
all 2971
all 2972
imp 2973 92
all 2974
imp 2975 92
imp 2969 2976
imp 2965 2977
imp 232 2978
* 171 807
s 2980
= 10 2981
imp 2982 92
all 2983
imp 2984 92
* 0 2981
+ 2986 8
= 784 2987
imp 2988 92
all 2989
imp 2990 92
imp 2991 92
imp 2985 2992
imp 2993 92
imp 2994 653
imp 514 2995
all 2996
all 2997
imp 2998 92
all 2999
imp 3000 92
imp 2674 3001
imp 274 3002
imp 232 3003
all 3004
= 791 524
imp 3006 92
all 3007
imp 3008 92
imp 3009 92
imp 521 3010
imp 3011 92
imp 3012 653
imp 514 3013
all 3014
all 3015
imp 3016 92
all 3017
imp 3018 92
imp 2684 3019
imp 274 3020
imp 232 3021
all 3022
all 3023
spec 666 130 897
spec 3024 115 3025
spec 3005 20 3026
spec 2979 0 3027
mp 232 3028 897
mp 2874 3029 897
= 1762 2875
imp 3031 92
all 3032
imp 3033 92
= 2653 2889
imp 3035 92
all 3036
imp 3037 92
imp 2894 2969
imp 3038 3039
= 2662 20
imp 3041 92
all 3042
imp 3043 92
imp 111 2674
imp 3044 3045
all 3046
spec 128 130 897
spec 3047 2217 3048
spec 3040 0 3049
= 2217 2217
spec 3032 8 897
refl 2217
law 3053
mp 3051 3052 3054
intro 3055
mp 3034 3050 3056
mp 2880 3057 897
mp 2962 3030 3058
* 1074 8
s 3060
= 1046 3061
imp 3062 92
all 3063
imp 3064 92
* 0 3061
+ 3066 367
= 20 3067
imp 3068 92
all 3069
imp 3070 92
imp 3071 92
imp 3065 3072
imp 3073 92
= 172 693
imp 3075 92
all 3076
imp 3077 92
imp 2994 328
imp 3078 3079
all 3080
all 3081
imp 3082 92
imp 3074 3083
imp 3084 92
imp 3085 92
all 3086
imp 3087 92
imp 3088 92
all 3089
imp 3090 92
* 566 115
s 3092
= 565 3093
imp 3094 92
all 3095
imp 3096 92
* 0 3093
+ 3098 130
= 8 3099
imp 3100 92
all 3101
imp 3102 92
imp 3103 92
imp 3097 3104
imp 3105 92
= 10 384
imp 3107 92
all 3108
imp 3109 92
* 0 384
+ 3111 8
= 130 3112
imp 3113 92
all 3114
imp 3115 92
imp 3116 92
imp 3110 3117
imp 3118 92
= 115 3112
imp 3120 92
all 3121
imp 3122 92
imp 3123 92
imp 3110 3124
imp 3125 92
imp 3119 3126
imp 2924 3127
all 3128
all 3129
imp 3130 92
imp 3106 3131
imp 3132 92
imp 3133 92
all 3134
imp 1761 419
imp 232 3136
all 3137
= 11 515
imp 3139 92
all 3140
imp 3141 92
imp 3142 500
imp 232 3143
all 3144
* 1074 130
s 3146
= 172 3147
imp 3148 92
all 3149
imp 3150 92
* 0 3147
+ 3152 20
= 8 3153
imp 3154 92
all 3155
imp 3156 92
imp 3157 92
imp 3151 3158
imp 3159 92
= 367 524
imp 3161 92
all 3162
imp 3163 92
imp 3164 92
imp 521 3165
imp 3166 92
imp 3167 538
imp 3078 3168
all 3169
all 3170
imp 3171 92
imp 3160 3172
imp 3173 92
imp 3174 92
all 3175
imp 3176 92
imp 267 3177
imp 3145 3178
imp 496 3179
imp 267 371
imp 232 3181
all 3182
= 172 387
imp 3184 92
all 3185
imp 3186 92
* 0 387
+ 3188 20
= 8 3189
imp 3190 92
all 3191
imp 3192 92
imp 3193 92
imp 3187 3194
imp 3195 92
= 515 695
imp 3197 92
all 3198
imp 3199 92
imp 3200 92
imp 692 3201
imp 3202 92
= 115 695
imp 3204 92
all 3205
imp 3206 92
imp 3207 92
imp 692 3208
imp 3209 92
imp 3203 3210
imp 514 3211
all 3212
all 3213
imp 3214 92
imp 3196 3215
imp 3216 92
imp 3217 92
all 3218
imp 3219 92
imp 366 3220
imp 3183 3221
imp 362 3222
all 3223
spec 554 0 897
spec 553 8 3225
spec 3224 115 3226
spec 3180 20 3227
mp 228 3228 897
mp 3138 3229 897
= 2890 20
imp 3231 92
all 3232
imp 3233 92
= 116 2889
imp 3235 92
all 3236
imp 3237 92
+ 522 130
= 131 3239
imp 3240 92
all 3241
imp 3242 92
+ 3239 0
= 3244 8
imp 3245 92
all 3246
imp 3247 92
imp 3248 638
imp 3243 3249
= 1762 20
imp 3251 92
all 3252
imp 3253 92
imp 111 2962
imp 3254 3255
all 3256
spec 128 20 897
spec 3257 2875 3258
spec 3250 8 3259
+ 20 367
= 3261 2875
spec 3236 367 897
+ 0 115
= 116 3264
spec 18 20 897
spec 3265 367 3266
mp 3262 3263 3267
intro 3268
mp 3238 3260 3269
mp 3234 3270 897
mp 120 3230 3271
* 1210 8
s 3273
= 2182 3274
imp 3275 92
all 3276
imp 3277 92
* 0 3274
+ 3279 515
= 20 3280
imp 3281 92
all 3282
imp 3283 92
imp 3284 92
imp 3278 3285
imp 3286 92
= 172 807
imp 3288 92
all 3289
imp 3290 92
* 171 784
s 3292
= 10 3293
imp 3294 92
all 3295
imp 3296 92
* 0 3293
+ 3298 8
= 791 3299
imp 3300 92
all 3301
imp 3302 92
imp 3303 92
imp 3297 3304
imp 3305 92
imp 3306 328
imp 3291 3307
all 3308
all 3309
imp 3310 92
imp 3287 3311
imp 3312 92
imp 3313 92
all 3314
imp 3315 92
imp 3316 92
all 3317
imp 3318 92
spec 3317 0 897
imp 2939 3126
imp 2924 3321
all 3322
all 3323
imp 3324 92
imp 3106 3325
imp 3326 92
spec 3086 20 897
mp 3106 897 897
* 286 515
s 3330
= 10 3331
imp 3332 92
all 3333
imp 3334 92
* 0 3331
+ 3336 8
= 367 3337
imp 3338 92
all 3339
imp 3340 92
imp 3341 92
imp 3335 3342
imp 3343 92
= 130 3337
imp 3345 92
all 3346
imp 3347 92
imp 3348 92
imp 3335 3349
imp 3350 92
imp 3344 3351
imp 966 3352
= 367 695
imp 3354 92
all 3355
imp 3356 92
imp 3357 92
imp 692 3358
imp 3359 92
imp 3203 3360
imp 3291 3361
all 3362
spec 3363 8 897
spec 3353 0 3364
mp 2924 3365 897
imp 996 3344
imp 966 3367
imp 3306 3203
imp 3291 3369
all 3370
spec 3371 8 897
spec 3368 0 3372
mp 2924 3373 897
mp 2939 3374 897
mp 3119 3366 3375
intro 3376
intro 3377
gen 3378
gen 3379
mp 3324 3329 3380
intro 3381
mp 3327 3328 3382
intro 3383
mp 3088 3320 3384
intro 3385
intro 3386
mp 3130 897 897
intro 3388
intro 3389
mp 3132 897 3390
intro 3391
dne 3392
mp 3130 3387 3393
intro 3394
intro 3329
intro 3396
mp 3132 897 3397
intro 3398
dne 3399
mp 3106 3395 3400
intro 3401
mp 3133 3402 897
mp 3319 897 3403
intro 3404
gen 3405
mp 3135 3272 3406
intro 3407
dne 3408
mp 3091 897 3409
intro 3410
gen 3411
mp 2958 3059 3412
intro 3413
dne 3414
intro 3415
mp 2880 897 897
intro 3417
intro 3418
mp 2882 897 3419
intro 3420
dne 3421
mp 2880 3416 3422
intro 3423
mp 2874 897 897
intro 3425
intro 3426
mp 2882 897 3427
intro 3428
dne 3429
mp 2874 3424 3430
intro 3431
mp 2883 897 897
intro 3433
intro 3434
mp 2885 897 3435
intro 3436
dne 3437
mp 2883 3432 3438
intro 3439
mp 232 897 897
intro 3441
intro 3442
mp 2885 897 3443
intro 3444
dne 3445
mp 232 3440 3446
intro 3447
mp 2886 3448 897
mp 2952 897 3449
intro 3450
gen 3451
mp 2888 2905 3452
intro 3453
dne 3454
gen 3455
gen 3456
gen 3457
gen 3458
mp 719 2871 3459
intro 3460
= 172 130
imp 3462 92
all 3463
imp 3464 92
imp 702 3126
imp 3465 3466
all 3467
all 3468
imp 3469 92
all 3470
imp 3471 92
imp 267 3472
all 3473
= 28 20
imp 3475 92
all 3476
imp 3477 92
spec 3473 8 897
spec 95 8 897
mp 3478 3479 3480
intro 3481
= 172 564
imp 3483 92
all 3484
imp 3485 92
imp 3486 3466
all 3487
all 3488
imp 3489 92
all 3490
imp 3491 92
imp 426 3492
imp 3473 3493
all 3494
= 5 20
imp 3496 92
all 3497
imp 3498 92
= 172 1
imp 3500 92
all 3501
imp 3502 92
imp 3503 654
all 3504
all 3505
imp 3506 92
all 3507
imp 3508 92
imp 3499 3509
ind 3473
= 515 3112
imp 3512 92
all 3513
imp 3514 92
imp 3515 92
imp 3110 3516
imp 3517 92
= 1 321
imp 3519 92
all 3520
imp 3521 92
imp 3522 92
imp 310 3523
imp 3524 92
imp 3518 3525
imp 3503 3526
all 3527
all 3528
spec 3507 1 897
= 172 20
imp 3531 92
all 3532
imp 3533 92
spec 184 8 897
= 668 1
imp 3536 92
all 3537
imp 3538 92
= 668 8
imp 3540 92
all 3541
imp 3542 92
imp 100 3543
imp 3539 3544
= 565 20
imp 3546 92
all 3547
imp 3548 92
= 565 8
imp 3550 92
all 3551
imp 3552 92
imp 111 3553
imp 3549 3554
all 3555
spec 128 9 897
spec 3556 1 3557
spec 3545 8 3558
mp 3503 3559 897
spec 100 8 897
mp 3499 3560 3561
mp 3534 3535 3562
intro 3563
dne 3564
intro 3565
intro 3566
gen 3567
gen 3568
mp 3529 3530 3569
intro 3570
intro 3571
mp 3510 3511 3572
mp 267 897 897
= 172 566
imp 3575 92
all 3576
imp 3577 92
imp 2939 538
imp 3578 3579
all 3580
all 3581
imp 3582 92
all 3583
imp 3584 92
= 522 3337
imp 3586 92
all 3587
imp 3588 92
imp 3589 92
imp 3335 3590
imp 3591 92
imp 3592 92
all 3593
imp 702 92
all 3595
imp 3596 92
= 807 321
imp 3598 92
all 3599
imp 3600 92
imp 3601 92
imp 310 3602
imp 3603 92
imp 3604 92
all 3605
imp 3606 92
all 3607
spec 338 367 897
spec 3608 130 3609
spec 3597 8 3610
= 172 1074
imp 3612 92
all 3613
imp 3614 92
imp 2994 3210
imp 3615 3616
all 3617
all 3618
imp 3619 92
all 3620
imp 3621 92
= 172 766
imp 3623 92
all 3624
imp 3625 92
+ 771 20
= 8 3627
imp 3628 92
all 3629
imp 3630 92
imp 3631 92
imp 3626 3632
imp 3633 92
imp 3360 3210
imp 686 3635
all 3636
all 3637
imp 3638 92
imp 3634 3639
imp 3640 92
imp 3641 92
all 3642
= 219 367
imp 3644 92
all 3645
imp 3646 92
= 62 515
imp 3648 92
all 3649
imp 3650 92
imp 1761 3651
imp 232 3652
all 3653
= 172 949
imp 3655 92
all 3656
imp 3657 92
+ 954 20
= 8 3659
imp 3660 92
all 3661
imp 3662 92
imp 3663 92
imp 3658 3664
imp 3665 92
= 515 2932
imp 3667 92
all 3668
imp 3669 92
imp 3670 92
imp 2930 3671
imp 3672 92
= 115 2932
imp 3674 92
all 3675
imp 3676 92
imp 3677 92
imp 2930 3678
imp 3679 92
imp 3673 3680
imp 2924 3681
all 3682
all 3683
imp 3684 92
imp 3666 3685
imp 3686 92
imp 3687 92
all 3688
imp 3689 92
imp 1761 3690
imp 3654 3691
imp 3647 3692
= 219 515
imp 3694 92
all 3695
imp 3696 92
= 62 522
imp 3698 92
all 3699
imp 3700 92
imp 267 3701
imp 232 3702
all 3703
* 286 522
s 3705
= 172 3706
imp 3707 92
all 3708
imp 3709 92
* 0 3706
+ 3711 20
= 8 3712
imp 3713 92
all 3714
imp 3715 92
imp 3716 92
imp 3710 3717
imp 3718 92
= 522 2987
imp 3720 92
all 3721
imp 3722 92
imp 3723 92
imp 2985 3724
imp 3725 92
= 115 2987
imp 3727 92
all 3728
imp 3729 92
imp 3730 92
imp 2985 3731
imp 3732 92
imp 3726 3733
imp 514 3734
all 3735
all 3736
imp 3737 92
imp 3719 3738
imp 3739 92
imp 3740 92
all 3741
imp 3742 92
imp 3142 3743
imp 3704 3744
imp 3697 3745
all 3746
= 693 524
imp 3748 92
all 3749
imp 3750 92
imp 3751 92
imp 521 3752
imp 3753 92
imp 3754 538
imp 514 3755
all 3756
all 3757
imp 3758 92
imp 510 3759
imp 3760 92
imp 3761 92
all 3762
imp 3763 92
imp 267 3764
imp 503 3765
imp 496 3766
all 3767
all 3768
spec 554 8 897
spec 3769 115 3770
spec 3747 20 3771
spec 3693 0 3772
mp 362 3773 897
= 11 522
imp 3775 92
all 3776
imp 3777 92
imp 3778 3651
imp 232 3779
spec 3780 0 897
mp 232 3781 897
= 131 515
imp 3783 92
all 3784
imp 3785 92
= 28 367
imp 3787 92
all 3788
imp 3789 92
imp 2962 111
imp 3790 3791
spec 128 0 897
spec 127 115 3793
spec 3792 367 3794
mp 366 3795 897
mp 3786 3796 897
mp 3142 3782 3797
intro 3798
intro 3799
gen 3800
mp 374 3774 3801
= 2662 130
imp 3803 92
all 3804
imp 3805 92
= 28 693
imp 3807 92
all 3808
imp 3809 92
imp 2684 111
imp 3810 3811
spec 127 515 3793
spec 3812 115 3813
= 10 751
imp 3815 92
all 3816
imp 3817 92
+ 756 8
= 693 3819
imp 3820 92
all 3821
imp 3822 92
imp 3823 92
imp 3818 3824
imp 3825 92
= 11 693
imp 3827 92
all 3828
imp 3829 92
imp 3826 3830
= 11 807
imp 3832 92
all 3833
imp 3834 92
imp 2939 3835
all 3836
= 784 321
imp 3838 92
all 3839
imp 3840 92
imp 3841 92
imp 310 3842
imp 3843 92
= 11 784
imp 3845 92
all 3846
imp 3847 92
imp 3844 3848
all 3849
all 3850
spec 559 515 897
spec 3851 367 3852
spec 3837 20 3853
spec 3831 0 3854
mp 3592 3855 897
mp 3778 3814 3856
mp 3806 3857 897
mp 366 3802 3858
= 172 1210
imp 3860 92
all 3861
imp 3862 92
imp 3306 3680
imp 3863 3864
all 3865
all 3866
imp 3867 92
all 3868
imp 3869 92
spec 3868 0 897
= 8 367
imp 3872 92
= 515 809
imp 3874 92
all 3875
imp 3876 92
imp 3877 92
imp 806 3878
imp 3879 92
= 130 809
imp 3881 92
all 3882
imp 3883 92
imp 3884 92
imp 806 3885
imp 3886 92
imp 3880 3887
imp 783 3888
= 367 2987
imp 3890 92
all 3891
imp 3892 92
imp 3893 92
imp 2985 3894
imp 3895 92
imp 3726 3896
imp 3078 3897
all 3898
spec 3899 8 897
spec 3889 0 3900
mp 686 3901 897
imp 1135 3880
imp 783 3903
imp 2107 3726
imp 3078 3905
all 3906
spec 3907 8 897
spec 3904 0 3908
mp 686 3909 897
mp 2994 3910 897
mp 3360 3902 3911
intro 3912
= 28 515
imp 3914 92
all 3915
imp 3916 92
imp 1721 92
imp 3918 3543
imp 124 3919
spec 213 8 897
spec 3920 367 3921
= 668 9
imp 3923 92
all 3924
imp 3925 92
imp 3926 124
spec 255 8 897
spec 3927 367 3928
mp 3615 3929 897
mp 3917 3922 3930
mp 3873 3931 897
mp 686 3913 3932
mp 3210 897 3933
intro 3934
* 9 693
s 3936
= 172 3937
imp 3938 92
all 3939
imp 3940 92
* 0 3937
+ 3942 20
= 130 3943
imp 3944 92
all 3945
imp 3946 92
imp 3947 92
imp 3941 3948
imp 3949 92
subst 902 8 367 897 1708
= 10 1076
imp 3952 92
all 3953
imp 3954 92
+ 1081 8
= 784 3956
imp 3957 92
all 3958
imp 3959 92
imp 3960 92
imp 3955 3961
imp 3962 92
= 130 1233
imp 3964 92
all 3965
imp 3966 92
imp 3967 92
imp 1231 3968
imp 3969 92
= 565 1076
imp 3971 92
all 3972
imp 3973 92
+ 1081 130
= 784 3975
imp 3976 92
all 3977
imp 3978 92
imp 3979 92
imp 3974 3980
imp 3981 92
= 1046 1212
imp 3983 92
all 3984
imp 3985 92
+ 1217 367
= 791 3987
imp 3988 92
all 3989
imp 3990 92
imp 3991 92
imp 3986 3992
imp 3993 92
= 10 1212
imp 3995 92
all 3996
imp 3997 92
+ 1217 8
= 791 3999
imp 4000 92
all 4001
imp 4002 92
imp 4003 92
imp 3998 4004
imp 4005 92
= 130 0
imp 4006 4007
imp 3994 4008
* 2295 791
s 4010
= 172 4011
imp 4012 92
all 4013
imp 4014 92
* 0 4011
+ 4016 20
= 826 4017
imp 4018 92
all 4019
imp 4020 92
imp 4021 92
imp 4015 4022
imp 4023 92
= 10 4011
imp 4025 92
all 4026
imp 4027 92
+ 4016 8
= 826 4029
imp 4030 92
all 4031
imp 4032 92
imp 4033 92
imp 4028 4034
imp 4035 92
imp 4036 107
imp 4024 4037
all 4038
spec 1994 367 2015
spec 4039 115 4040
spec 4009 0 4041
mp 3982 4042 897
mp 3963 4043 897
subst 3970 115 0 4044 897
intro 4045
* 9 784
s 4047
= 172 4048
imp 4049 92
all 4050
imp 4051 92
* 0 4048
+ 4053 20
= 791 4054
imp 4055 92
all 4056
imp 4057 92
imp 4058 92
imp 4052 4059
imp 4060 92
= 0 515
refl 367
law 4063
subst 4062 367 8 3951 4064
subst 4061 8 367 4065 897
mp 3963 4046 4066
subst 3950 367 8 3951 4067
mp 3210 897 4068
intro 4069
mp 3873 3935 4070
intro 4071
dne 4072
intro 4073
intro 4074
gen 4075
gen 4076
mp 3619 3871 4077
intro 4078
intro 4079
mp 3638 897 897
intro 4081
intro 4082
mp 3640 897 4083
intro 4084
dne 4085
mp 3638 4080 4086
intro 4087
mp 3634 897 897
intro 4089
intro 4090
mp 3640 897 4091
intro 4092
dne 4093
mp 3634 4088 4094
intro 4095
mp 3641 4096 897
mp 3870 897 4097
intro 4098
gen 4099
mp 3643 3859 4100
intro 4101
dne 4102
mp 3622 897 4103
intro 4104
gen 4105
mp 3594 3611 4106
intro 4107
dne 4108
mp 3585 897 4109
intro 4110
gen 4111
mp 3471 3574 4112
intro 4113
dne 4114
intro 4115
= 28 171
imp 4117 92
all 4118
imp 4119 92
imp 189 111
imp 4120 4121
spec 127 196 3793
spec 4122 20 4123
spec 105 0 897
mp 105 4124 4125
mp 426 4126 897
mp 267 4116 4127
intro 4128
intro 4129
gen 4130
mp 3495 3573 4131
mp 3474 3482 4132
intro 4133
intro 4134
intro 4135
gen 4136
gen 4137
gen 4138
gen 4139
mp 667 3461 4140
intro 4141
+ 473 8
= 4143 367
imp 4144 92
all 4145
imp 4146 92
imp 4147 92
imp 619 4148
imp 4149 92
+ 473 20
= 4151 367
imp 4152 92
all 4153
imp 4154 92
imp 4155 92
imp 463 4156
imp 4157 92
= 668 766
imp 4159 92
all 4160
imp 4161 92
* 766 0
+ 4163 115
= 4164 515
imp 4165 92
all 4166
imp 4167 92
imp 4168 92
imp 4162 4169
imp 4170 92
+ 4163 8
= 4172 515
imp 4173 92
all 4174
imp 4175 92
imp 4176 92
imp 770 4177
imp 4178 92
imp 4179 1721
imp 4171 4180
* 949 0
+ 4182 20
= 4183 522
imp 4184 92
all 4185
imp 4186 92
imp 4187 92
imp 3658 4188
imp 4189 92
+ 4182 8
= 4191 522
imp 4192 92
all 4193
imp 4194 92
imp 4195 92
imp 953 4196
imp 4197 92
imp 4198 107
imp 4190 4199
all 4200
= 590 693
imp 4202 92
all 4203
imp 4204 92
imp 4205 92
imp 589 4206
imp 4207 92
= 292 693
imp 4209 92
all 4210
imp 4211 92
imp 4212 92
imp 290 4213
imp 4214 92
imp 4215 107
imp 4208 4216
all 4217
all 4218
spec 609 130 897
spec 4219 305 4220
spec 4201 8 4221
spec 4181 0 4222
imp 779 4179
* 517 0
+ 4225 8
= 4226 522
imp 4227 92
all 4228
imp 4229 92
imp 4230 92
imp 521 4231
imp 4232 92
imp 531 4233
all 4234
= 693 321
imp 4236 92
all 4237
imp 4238 92
imp 4239 92
imp 310 4240
imp 4241 92
= 312 693
imp 4243 92
all 4244
imp 4245 92
imp 4246 92
imp 310 4247
imp 4248 92
imp 4242 4249
all 4250
all 4251
spec 614 130 897
spec 4252 115 4253
spec 4235 20 4254
spec 4224 8 4255
mp 472 4256 897
mp 4158 4223 4257
spec 4224 0 4255
mp 627 4259 897
mp 4150 4258 4260
intro 4261
intro 4262
gen 4263
gen 4264
gen 4265
gen 4266
gen 4267
mp 634 4142 4268
intro 4269
mp 310 897 897
intro 4271
intro 4272
mp 327 897 4273
intro 4274
dne 4275
mp 310 897 4276
mp 325 897 897
intro 4278
intro 4279
mp 327 897 4280
intro 4281
dne 4282
spec 4153 0 897
* 431 8
+ 4285 20
= 4286 0
= 0 367
refl 130
law 4289
subst 4288 130 321 897 4290
= 4286 45
= 473 464
spec 69 306 897
spec 4293 0 4294
refl 312
law 4296
subst 4292 311 320 4295 4297
subst 4287 321 130 4291 4298
mp 313 4284 4299
intro 4300
mp 4155 897 4301
intro 4302
gen 4303
mp 324 4283 4304
intro 4305
dne 4306
mp 316 4277 4307
intro 4308
intro 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 615 4270 4314
intro 4315
imp 576 92
all 4317
= 115 20
+ 571 20
= 572 4320
+ 0 130
= 4322 3264
= 130 115
imp 4323 4324
+ 0 367
= 4326 16
= 367 8
imp 4327 4328
all 4329
spec 49 115 897
spec 4330 20 4331
spec 4325 571 4332
* 566 20
+ 4334 130
= 4335 0
= 515 0
* 566 0
+ 4338 115
+ 4334 115
= 4339 4340
spec 1729 0 1730
= 668 566
imp 4343 92
all 4344
imp 4345 92
= 565 1074
imp 4347 92
all 4348
imp 4349 92
+ 2906 115
= 4351 515
+ 4338 130
= 4353 515
imp 4354 207
imp 4352 4355
imp 4350 4356
= 1046 1210
imp 4358 92
all 4359
imp 4360 92
+ 3060 130
= 4362 522
* 1074 0
+ 4364 367
= 4365 522
imp 4366 207
imp 4363 4367
imp 4361 4368
all 4369
= 2182 2295
imp 4371 92
all 4372
imp 4373 92
+ 3273 367
= 4375 693
* 1210 0
+ 4377 20
= 4378 693
imp 4379 207
imp 4376 4380
imp 4374 4381
all 4382
all 4383
s 807
= 565 4385
imp 4386 92
all 4387
imp 4388 92
* 2295 8
+ 4390 115
= 4391 807
* 2295 0
+ 4393 20
= 4394 807
imp 4395 207
imp 4392 4396
imp 4389 4397
all 4398
all 4399
all 4400
= 572 784
= 575 784
imp 4403 207
imp 4402 4404
imp 570 4405
all 4406
all 4407
all 4408
all 4409
spec 584 367 897
spec 4410 130 4411
spec 4401 20 4412
spec 4384 115 4413
spec 4370 0 4414
spec 4357 8 4415
mp 4346 4416 897
mp 576 4417 897
mp 573 4418 897
mp 111 4342 4419
= 1046 1074
imp 4421 92
all 4422
imp 4423 92
= 4335 515
= 4339 515
imp 4426 267
imp 4425 4427
imp 4424 4428
= 2182 1210
imp 4430 92
all 4431
imp 4432 92
+ 3060 367
= 4434 522
+ 4364 130
= 4436 522
imp 4437 207
imp 4435 4438
imp 4433 4439
all 4440
= 2260 2295
imp 4442 92
all 4443
imp 4444 92
+ 3273 515
= 4446 693
imp 4447 4380
imp 4445 4448
all 4449
all 4450
spec 4401 115 4412
spec 4451 20 4452
spec 4441 8 4453
spec 4429 0 4454
mp 570 4455 897
mp 573 4456 897
mp 576 4457 897
mp 207 4420 4458
subst 902 8 0 4459 1708
subst 1867 0 8 4460 1940
refl 4320
law 4462
subst 4341 8 0 4461 4463
= 0 4351
refl 575
law 4466
subst 4465 575 367 897 4467
subst 4337 575 4320 4464 4468
subst 4336 367 4320 4469 897
mp 4321 4333 4470
mp 4319 897 4471
intro 4472
gen 4473
mp 4318 897 4474
intro 4475
dne 4476
mp 40 897 4477
intro 4478
gen 4479
mp 593 897 4480
intro 4481
dne 4482
intro 4483
mp 601 897 897
intro 4485
intro 4486
mp 603 897 4487
intro 4488
dne 4489
mp 601 4484 4490
intro 4491
mp 290 897 897
intro 4493
intro 4494
mp 603 897 4495
intro 4496
dne 4497
mp 290 4492 4498
intro 4499
mp 604 4500 897
intro 4501
mp 594 897 897
intro 4503
intro 4504
mp 596 897 4505
intro 4506
dne 4507
mp 594 4502 4508
intro 4509
mp 589 897 897
intro 4511
intro 4512
mp 596 897 4513
intro 4514
dne 4515
mp 589 4510 4516
intro 4517
mp 597 4518 897
intro 4519
intro 4520
gen 4521
gen 4522
gen 4523
gen 4524
mp 610 4316 4525
intro 4526
s 4335
+ 4528 0
= 4529 4335
imp 4530 92
all 4531
imp 4532 92
spec 184 572 897
+ 4351 0
= 4535 4335
imp 4536 92
all 4537
imp 4538 92
= 4529 4351
imp 4540 92
all 4541
imp 4542 92
* 1074 115
+ 4544 367
s 4545
+ 4546 0
* 1074 20
+ 4548 130
= 4547 4549
imp 4550 92
all 4551
imp 4552 92
+ 4549 0
= 4554 8
imp 4555 92
all 4556
imp 4557 92
= 4547 8
imp 4559 92
all 4560
imp 4561 92
imp 4558 4562
imp 4553 4563
* 1210 130
+ 4565 515
s 4566
+ 4567 0
= 4568 20
imp 4569 92
all 4570
imp 4571 92
= 4568 8
imp 4573 92
all 4574
imp 4575 92
imp 111 4576
imp 4572 4577
all 4578
s 572
spec 128 4580 897
spec 4579 575 4581
spec 4564 572 4582
+ 4334 566
+ 4584 0
= 4585 4351
imp 4586 92
all 4587
imp 4588 92
= 4529 4584
imp 4590 92
all 4591
imp 4592 92
+ 4544 1074
= 4547 4594
imp 4595 92
all 4596
imp 4597 92
+ 4594 0
= 4599 8
imp 4600 92
all 4601
imp 4602 92
imp 4603 4562
imp 4598 4604
+ 571 564
spec 4579 4606 4581
spec 4605 575 4607
+ 4334 564
+ 4609 0
= 4610 4584
imp 4611 92
all 4612
imp 4613 92
= 4529 4609
imp 4615 92
all 4616
imp 4617 92
+ 4544 566
= 4547 4619
imp 4620 92
all 4621
imp 4622 92
+ 4619 0
= 4624 8
imp 4625 92
all 4626
imp 4627 92
imp 4628 4562
imp 4623 4629
+ 571 286
spec 4579 4631 4581
spec 4630 4606 4632
= 4580 4631
= 4528 0
imp 4635 4562
spec 113 4580 897
spec 4636 4631 4637
= 0 4609
addS 571 115
law 4640
refl 4631
law 4642
subst 4639 4631 4580 4641 4643
mp 4634 4638 4644
mp 4618 4633 4645
+ 4334 0
= 4647 4334
imp 4648 92
all 4649
imp 4650 92
+ 4544 0
= 4652 4544
imp 4653 92
all 4654
imp 4655 92
= 1046 8
imp 4657 92
all 4658
imp 4659 92
+ 4544 8
= 4624 4661
imp 4662 92
all 4663
imp 4664 92
imp 4660 4665
imp 4656 4666
+ 4565 0
= 4668 4565
imp 4669 92
all 4670
imp 4671 92
+ 4565 20
+ 4673 0
+ 4565 8
= 4674 4675
imp 4676 92
all 4677
imp 4678 92
imp 111 4679
imp 4672 4680
all 4681
* 2295 367
+ 4683 0
= 4684 115
imp 4685 92
all 4686
imp 4687 92
+ 4683 20
+ 4689 0
= 4690 138
imp 4691 92
all 4692
imp 4693 92
imp 111 4694
imp 4688 4695
all 4696
all 4697
spec 147 571 897
spec 4698 571 4699
spec 4682 286 4700
spec 4667 564 4701
spec 95 571 897
mp 4651 4702 4703
mp 570 4704 897
mp 4614 4646 4705
mp 4593 4608 4706
+ 2906 0
= 4708 4351
imp 4709 92
all 4710
imp 4711 92
= 4585 2906
imp 4713 92
all 4714
imp 4715 92
= 4599 4548
imp 4717 92
all 4718
imp 4719 92
+ 4548 0
= 4721 8
imp 4722 92
all 4723
imp 4724 92
imp 4725 4603
imp 4720 4726
+ 4565 1210
+ 4728 0
= 4729 20
imp 4730 92
all 4731
imp 4732 92
= 4729 8
imp 4734 92
all 4735
imp 4736 92
imp 111 4737
imp 4733 4738
all 4739
spec 128 4606 897
spec 4740 574 4741
spec 4727 575 4742
* 566 171
+ 4744 0
= 4745 2906
imp 4746 92
all 4747
imp 4748 92
= 4585 4744
imp 4750 92
all 4751
imp 4752 92
* 1074 286
= 4599 4754
imp 4755 92
all 4756
imp 4757 92
+ 4754 0
= 4759 8
imp 4760 92
all 4761
imp 4762 92
imp 4763 4603
imp 4758 4764
* 564 9
spec 4740 4766 4741
spec 4765 574 4767
= 4606 4766
= 4584 0
imp 4770 4603
spec 113 4606 897
spec 4771 4766 4772
= 0 4744
mulS 564 8
law 4775
refl 4766
law 4777
subst 4774 4766 4606 4776 4778
mp 4769 4773 4779
mp 4753 4768 4780
= 1046 566
imp 4782 92
all 4783
imp 4784 92
= 2182 1074
imp 4786 92
all 4787
imp 4788 92
= 4759 3060
imp 4790 92
all 4791
imp 4792 92
imp 3543 4793
imp 4789 4794
= 2260 1210
imp 4796 92
all 4797
imp 4798 92
* 1210 20
+ 4800 0
= 4801 3273
imp 4802 92
all 4803
imp 4804 92
imp 111 4805
imp 4799 4806
all 4807
+ 2295 0
= 4809 115
imp 4810 92
all 4811
imp 4812 92
* 2295 20
+ 4814 0
= 4815 151
imp 4816 92
all 4817
imp 4818 92
imp 111 4819
imp 4813 4820
all 4821
all 4822
spec 160 564 897
spec 4823 564 4824
spec 4808 9 4825
spec 4795 0 4826
spec 95 564 897
mp 4785 4827 4828
mp 189 4829 897
mp 4749 4781 4830
mp 4716 4743 4831
= 575 575
spec 4710 20 897
mp 4833 4834 4467
intro 4835
mp 4712 4832 4836
mp 4589 4707 4837
mp 4543 4583 4838
= 575 572
= 4351 0
imp 4841 4558
spec 113 575 897
spec 4842 572 4843
= 0 4335
refl 572
law 4846
subst 4845 572 367 897 4847
subst 4841 367 572 4848 897
mp 4840 4844 4849
mp 4539 4839 4850
mp 4533 4534 4851
intro 4852
imp 207 92
spec 562 0 897
spec 561 8 4855
mp 4854 4856 897
mp 189 4853 4857
intro 4858
dne 4859
intro 4860
intro 4861
intro 4862
gen 4863
gen 4864
gen 4865
gen 4866
gen 4867
gen 4868
mp 585 4527 4869
intro 4870
imp 1867 92
spec 213 0 897
spec 212 8 4873
imp 275 267
spec 209 8 897
spec 4875 0 4876
mp 203 4877 897
mp 207 4874 4878
imp 1721 124
spec 113 8 897
spec 4880 0 4881
subst 1867 0 8 897 1940
mp 107 4882 4883
mp 111 897 4884
intro 4885
mp 4872 4879 4886
intro 4887
gen 4888
gen 4889
mp 563 4871 4890
intro 4891
+ 8 320
= 4893 130
spec 3788 320 897
* 8 431
+ 20 4896
= 4897 0
spec 2543 320 2544
subst 4898 321 130 4291 4899
mp 4894 4895 4900
intro 4901
mp 3790 897 4902
intro 4903
gen 4904
mp 324 4283 4905
intro 4906
dne 4907
intro 4908
gen 4909
gen 4910
gen 4911
gen 4912
mp 560 4892 4913
intro 4914
= 10 130
imp 4916 92
all 4917
imp 4918 92
* 9 367
s 4920
* 4921 0
* 766 20
s 4923
= 4922 4924
imp 4925 92
all 4926
imp 4927 92
imp 4919 4928
all 4929
imp 4930 92
all 4931
imp 207 371
imp 232 4933
all 4934
* 9 515
s 4936
* 4937 0
* 3331 20
s 4939
= 4938 4940
imp 4941 92
all 4942
imp 4943 92
imp 426 4944
all 4945
imp 4946 92
all 4947
imp 4948 92
imp 4935 4949
imp 362 4950
spec 445 20 897
spec 4951 8 4952
mp 496 4953 897
mp 503 4954 897
+ 771 115
= 8 4956
imp 4957 92
all 4958
imp 4959 92
imp 4960 92
imp 4162 4961
imp 4962 92
imp 702 3210
imp 686 4964
all 4965
all 4966
imp 4967 92
imp 4963 4968
imp 4969 92
imp 4970 92
all 4971
imp 4972 92
s 4285
* 430 367
+ 4975 20
* 4974 4976
+ 367 4977
= 4978 465
imp 4979 92
all 4980
imp 4981 92
imp 4982 92
imp 463 4983
imp 4984 92
* 949 115
s 4986
* 948 522
+ 4988 130
* 4987 4989
+ 522 4990
= 4991 524
imp 4992 92
all 4993
imp 4994 92
imp 4995 92
imp 521 4996
imp 4997 92
imp 531 4998
imp 514 4999
all 5000
all 5001
imp 5002 92
imp 4985 5003
imp 5004 92
s 311
* 305 130
+ 5007 8
* 5006 5008
+ 130 5009
spec 4971 5010 897
= 28 430
imp 5012 92
all 5013
imp 5014 92
imp 124 3926
spec 178 8 897
spec 5016 305 5017
= 131 430
imp 5019 92
all 5020
imp 5021 92
= 28 130
imp 5023 92
all 5024
imp 5025 92
= 116 367
imp 5027 92
all 5028
imp 5029 92
imp 2962 124
imp 5030 5031
= 131 20
imp 5033 92
all 5034
imp 5035 92
imp 111 638
imp 5036 5037
all 5038
spec 128 8 897
spec 5039 115 5040
spec 5032 305 5041
mp 5026 5042 897
* 54 130
+ 5044 0
= 5045 430
imp 5046 92
all 5047
imp 5048 92
= 131 5044
imp 5050 92
all 5051
imp 5052 92
= 1762 735
imp 5054 92
all 5055
imp 5056 92
+ 735 0
= 5058 8
imp 5059 92
all 5060
imp 5061 92
imp 5062 2962
imp 5057 5063
= 2653 20
imp 5065 92
all 5066
imp 5067 92
imp 111 2969
imp 5068 5069
all 5070
* 54 115
spec 128 115 897
spec 5071 5072 5073
spec 5064 305 5074
= 115 5072
imp 4007 2962
spec 113 115 897
spec 5077 5072 5078
= 0 5044
spec 59 115 897
refl 5072
law 5082
subst 5080 5072 115 5081 5083
mp 5076 5079 5084
mp 5053 5075 5085
= 219 286
imp 5087 92
all 5088
imp 5089 92
= 219 564
imp 5091 92
all 5092
imp 5093 92
= 5058 571
imp 5095 92
all 5096
imp 5097 92
imp 2962 5098
imp 5094 5099
= 219 566
imp 5101 92
all 5102
imp 5103 92
* 54 20
+ 5105 0
= 5106 2906
imp 5107 92
all 5108
imp 5109 92
imp 111 5110
imp 5104 5111
all 5112
= 5106 151
imp 5114 92
all 5115
imp 5116 92
imp 111 5117
imp 496 5118
all 5119
all 5120
spec 160 54 897
spec 5121 171 5122
spec 5113 115 5123
spec 5100 115 5124
spec 223 20 897
mp 5090 5125 5126
mp 1778 5127 1780
mp 5049 5086 5128
mp 5022 5043 5129
mp 5015 5018 5130
mp 463 897 5131
* 0 5008
+ 5133 130
* 5134 306
+ 5135 8
= 5010 5136
spec 4980 5134 897
s 473
* 5139 4976
+ 367 5140
* 0 4976
+ 5142 367
* 5143 431
+ 5144 20
= 5141 5145
s 4163
* 765 515
+ 5148 8
* 5147 5149
+ 515 5150
* 0 5149
+ 5152 515
* 5153 766
+ 5154 8
= 5151 5155
all 5156
s 4182
* 948 20
+ 5159 8
* 5158 5160
+ 20 5161
* 0 5160
+ 5163 20
* 5164 949
+ 5165 8
= 5162 5166
all 5167
all 5168
spec 458 305 897
spec 5169 130 5170
spec 5157 8 5171
spec 5146 0 5172
mp 5137 5138 5173
intro 5174
mp 4982 5132 5175
intro 5176
mp 4985 897 5177
= 4225 4990
imp 5179 92
all 5180
imp 5181 92
= 693 3712
imp 5183 92
all 5184
imp 5185 92
imp 5186 92
imp 3710 5187
imp 5188 92
* 3706 0
= 5190 8
imp 5191 92
all 5192
imp 5193 92
= 2384 3712
imp 5195 92
all 5196
imp 5197 92
imp 5198 92
imp 3710 5199
imp 5200 92
imp 5194 5201
imp 5189 5202
+ 5148 115
* 4924 5204
* 564 693
s 5206
= 172 5207
imp 5208 92
all 5209
imp 5210 92
* 0 5207
+ 5212 20
= 807 5213
imp 5214 92
all 5215
imp 5216 92
imp 5217 92
imp 5211 5218
imp 5219 92
* 5207 0
= 5221 8
imp 5222 92
all 5223
imp 5224 92
= 2566 5213
imp 5226 92
all 5227
imp 5228 92
imp 5229 92
imp 5211 5230
imp 5231 92
imp 5225 5232
imp 5220 5233
all 5234
= 172 983
imp 5236 92
all 5237
imp 5238 92
+ 988 20
= 784 5240
imp 5241 92
all 5242
imp 5243 92
imp 5244 92
imp 5239 5245
imp 5246 92
* 983 0
= 5248 8
imp 5249 92
all 5250
imp 5251 92
+ 784 8
= 5253 5240
imp 5254 92
all 5255
imp 5256 92
imp 5257 92
imp 5239 5258
imp 5259 92
imp 5252 5260
imp 5247 5261
all 5262
all 5263
= 791 465
imp 5265 92
all 5266
imp 5267 92
imp 5268 92
imp 463 5269
imp 5270 92
+ 791 8
= 5272 465
imp 5273 92
all 5274
imp 5275 92
imp 5276 92
imp 463 5277
imp 5278 92
imp 477 5279
imp 5271 5280
all 5281
all 5282
all 5283
spec 491 515 897
spec 5284 367 5285
spec 5264 8 5286
spec 5235 0 5287
spec 5203 5205 5288
mp 531 5289 897
= 4225 4987
imp 5291 92
all 5292
imp 5293 92
* 1091 130
s 5295
= 5190 5296
imp 5297 92
all 5298
imp 5299 92
* 5296 8
= 5190 5301
imp 5302 92
all 5303
imp 5304 92
imp 5300 5305
= 5221 20
imp 5307 92
all 5308
imp 5309 92
= 5221 72
imp 5311 92
all 5312
imp 5313 92
imp 5310 5314
all 5315
spec 252 4921 897
spec 5316 4924 5317
spec 5306 5204 5318
= 10 515
imp 5320 92
all 5321
imp 5322 92
* 9 522
s 5324
* 5325 0
= 5326 5296
imp 5327 92
all 5328
imp 5329 92
imp 5323 5330
spec 5331 8 897
mp 514 5332 897
mp 5294 5319 5333
mp 5182 5290 5334
intro 5335
intro 5336
gen 5337
gen 5338
mp 5002 5178 5339
intro 5340
mp 5005 5011 5341
intro 5342
mp 4973 897 5343
intro 5344
gen 5345
mp 4932 4955 5346
intro 5347
dne 5348
intro 5349
intro 5350
intro 5351
gen 5352
gen 5353
gen 5354
gen 5355
mp 555 4915 5356
intro 5357
mp 463 897 897
intro 5359
intro 5360
mp 471 897 5361
intro 5362
dne 5363
mp 463 897 5364
mp 469 897 897
intro 5366
intro 5367
mp 471 897 5368
intro 5369
dne 5370
+ 515 20
= 5372 4956
imp 5373 92
all 5374
imp 5375 92
= 4163 20
imp 5377 92
all 5378
+ 522 115
+ 954 130
= 5380 5381
imp 5382 92
all 5383
imp 5384 92
* 11 766
+ 5386 115
= 5372 5387
spec 5383 11 897
* 21 949
+ 5390 130
= 3264 5391
* 8 766
+ 5393 115
= 0 522
refl 515
law 5396
subst 5395 515 5394 897 5397
* 20 949
+ 5399 130
+ 5400 0
= 5401 5391
* 949 8
= 0 5403
refl 4163
law 5405
subst 5404 4163 20 897 5406
subst 2591 20 4163 5407 2700
+ 5400 5403
= 5409 0
* 130 367
* 0 5411
* 0 367
* 8 5411
* 8 367
+ 5415 115
+ 5414 5416
+ 8 5417
+ 5413 5418
+ 5412 5419
+ 0 5420
= 0 5391
= 5391 0
+ 5414 5415
+ 8 5424
+ 5413 5425
+ 5412 5426
+ 0 5427
+ 5428 115
* 367 515
* 8 5430
* 8 515
* 20 5430
* 20 515
+ 5433 5434
+ 20 5435
+ 5432 5436
+ 5431 5437
+ 8 5438
+ 5439 130
= 5440 0
+ 5427 115
+ 0 5442
+ 5438 130
+ 8 5444
= 5445 11
= 5444 0
+ 5426 115
+ 5412 5448
+ 5437 130
+ 5431 5450
+ 5431 0
= 5451 5452
= 5450 0
+ 5425 115
+ 5413 5455
+ 5436 130
+ 5432 5457
+ 5432 0
= 5458 5459
= 5457 0
+ 5424 115
+ 8 5462
+ 5435 130
+ 20 5464
= 5465 28
+ 5435 0
+ 5434 0
+ 5433 5468
= 5467 5469
* 515 522
* 115 5471
+ 5472 8
+ 5473 0
+ 5472 11
= 5474 5475
all 5476
spec 26 5414 897
spec 5477 5415 5478
spec 5470 115 5479
refl 5463
law 5481
subst 5466 5462 5417 5480 5482
+ 5436 0
+ 20 5467
= 5484 5485
spec 2577 5424 2578
spec 5486 115 5487
subst 5461 5463 5418 5483 5488
refl 5456
law 5490
subst 5460 5455 5418 5489 5491
+ 5437 0
+ 5432 5484
= 5493 5494
* 20 522
+ 5496 8
+ 5497 0
+ 5496 11
= 5498 5499
all 5500
spec 26 5413 897
spec 5501 5425 5502
spec 5495 115 5503
subst 5454 5456 5419 5492 5504
refl 5449
law 5506
subst 5453 5448 5419 5505 5507
+ 5438 0
+ 5431 5493
= 5509 5510
* 20 5471
+ 5512 8
+ 5513 0
+ 5512 11
= 5514 5515
all 5516
spec 26 5412 897
spec 5517 5426 5518
spec 5511 115 5519
subst 5447 5449 5420 5508 5520
refl 5443
law 5522
subst 5446 5442 5420 5521 5523
+ 5439 0
+ 8 5509
= 5525 5526
spec 26 0 897
spec 25 5427 5528
spec 5527 115 5529
subst 5441 5443 5421 5524 5530
= 5391 4322
= 5390 0
+ 5411 367
+ 54 5534
* 16 5535
+ 5430 515
+ 54 5537
* 2517 5538
= 5539 0
+ 5412 5413
+ 0 5541
+ 5542 5425
+ 5431 5432
+ 8 5544
+ 5545 5436
= 5546 0
+ 5541 5425
+ 0 5548
+ 5544 5436
+ 8 5550
= 5551 11
+ 5544 0
+ 5431 5459
= 5553 5554
spec 5517 5413 5518
spec 5555 5425 5556
refl 5549
law 5558
subst 5552 5548 5427 5557 5559
+ 5545 0
+ 8 5553
= 5561 5562
spec 25 5541 5528
spec 5563 5425 5564
subst 5547 5549 5428 5560 5565
* 0 5535
* 8 5535
+ 5567 5568
* 8 5538
* 20 5538
+ 5570 5571
= 5572 0
+ 5542 5568
+ 5545 5571
= 5575 5561
= 5571 0
* 8 54
* 8 5534
+ 5578 5579
* 20 54
* 20 5537
+ 5581 5582
= 5583 0
+ 8 5579
+ 20 5582
= 5586 28
+ 5430 0
* 20 5588
+ 5433 73
= 5589 5590
* 115 11
+ 151 241
= 5592 5593
all 5594
spec 77 8 897
spec 5595 5411 5596
spec 5591 367 5597
refl 5585
law 5599
subst 5587 5579 5424 5598 5600
+ 0 5582
= 5583 5602
spec 56 8 897
refl 5580
law 5605
subst 5603 5578 8 5604 5606
subst 5584 5585 5425 5601 5607
* 20 219
+ 5581 73
= 5609 5610
spec 5595 54 5596
spec 5611 5534 5612
subst 5577 5580 5425 5608 5613
refl 5574
law 5615
subst 5576 5568 5425 5614 5616
+ 0 5571
= 5572 5618
= 5570 0
* 0 5534
+ 55 5621
* 8 5537
+ 5578 5623
= 5624 0
+ 0 5621
+ 8 5623
= 5627 11
* 8 5588
+ 5431 62
= 5629 5630
spec 77 0 897
spec 76 5411 5632
spec 5631 367 5633
refl 5626
law 5635
subst 5628 5621 5541 5634 5636
+ 0 5623
= 5624 5638
spec 56 0 897
refl 5622
law 5641
subst 5639 55 0 5640 5642
subst 5625 5626 5542 5637 5643
* 8 219
+ 5578 62
= 5645 5646
spec 76 54 5632
spec 5647 5534 5648
subst 5620 5622 5542 5644 5649
refl 5569
law 5651
subst 5619 5567 5542 5650 5652
subst 5573 5574 5543 5617 5653
* 2517 0
+ 62 73
= 5655 5656
spec 83 0 897
spec 82 8 5658
spec 5657 5535 5659
subst 5540 5569 5543 5654 5660
subst 5540 5543 5428 5566 5661
* 16 766
* 2517 949
= 5664 5655
= 949 0
+ 5534 54
+ 5537 54
= 5668 0
+ 54 367
+ 5411 5670
+ 5430 219
+ 54 5588
= 5672 5673
+ 5471 11
+ 5471 0
+ 8 5676
= 5675 5677
all 5678
spec 37 5411 897
spec 5679 54 5680
spec 5674 367 5681
+ 367 54
+ 5411 5683
+ 515 54
+ 5430 5685
= 5686 5588
+ 0 515
= 2653 5688
spec 18 367 897
spec 5689 54 5690
refl 5684
law 5692
subst 5687 5683 5670 5691 5693
+ 5537 0
+ 5430 2653
= 5695 5696
+ 5471 8
+ 5698 0
= 5699 5675
all 5700
spec 26 5411 897
spec 5701 367 5702
spec 5697 54 5703
subst 5669 5684 5671 5694 5704
subst 5669 5671 5535 5682 5705
s 5534
= 0 5668
+ 5534 1
s 5709
+ 5537 1
s 5711
= 5712 196
add0 5534
law 5714
refl 5710
law 5716
subst 5713 5709 5534 5715 5717
addS 5534 1
law 5719
subst 5669 5710 5707 5718 5720
refl 5667
law 5722
subst 5708 5667 5707 5721 5723
= 949 196
= 948 0
+ 54 130
* 5727 367
* 5670 515
= 5729 0
+ 367 5411
spec 5689 5411 5690
+ 735 5411
+ 918 5430
+ 0 5430
= 5734 5735
spec 59 367 897
refl 5733
law 5738
subst 5736 735 367 5737 5739
* 5670 0
* 367 0
+ 58 5742
= 5741 5743
+ 54 8
* 5745 0
+ 58 62
= 5746 5747
all 5748
spec 83 54 897
spec 5749 130 5750
spec 5744 367 5751
subst 5730 5733 5731 5740 5752
subst 5730 5731 5534 5732 5753
* 0 515
= 948 5755
= 566 0
+ 130 54
= 1762 4326
spec 18 130 897
spec 5759 54 5760
= 0 5683
= 5683 0
s 1864
s 1865
= 5765 196
refl 5764
law 5767
subst 5766 1864 130 1947 5768
addS 130 1
law 5770
subst 5763 5764 564 5769 5771
refl 5758
law 5773
subst 5762 5758 564 5772 5774
subst 5757 5758 5727 5761 5775
refl 765
law 5777
subst 5756 564 5727 5776 5778
subst 5726 5728 5534 5754 5779
refl 766
law 5781
subst 5725 765 5534 5780 5782
subst 5666 5707 5667 5724 5783
subst 5666 5667 5535 5706 5784
refl 5663
law 5786
subst 5665 766 5535 5785 5787
= 5390 954
refl 5386
law 5790
subst 5789 11 16 2545 5791
subst 5533 5663 5536 5788 5792
subst 5533 5536 5428 5662 5793
refl 5387
law 5795
subst 5532 5386 5428 5794 5796
subst 5423 5429 5421 5531 5797
subst 5422 5387 5421 5798 5796
+ 5418 5542
+ 5434 130
+ 5433 5801
+ 20 5802
+ 5803 5545
= 5804 0
+ 5413 5417
+ 5412 5806
+ 0 5807
+ 8 5808
+ 5432 5802
+ 5431 5810
+ 8 5811
+ 20 5812
= 5813 0
+ 8 5807
+ 0 5815
+ 20 5811
+ 8 5817
= 5818 11
= 5817 0
+ 8 5806
+ 5412 5821
+ 20 5810
+ 5431 5823
= 5824 5452
+ 20 5459
+ 5432 28
= 5826 5827
spec 2560 5413 2561
spec 5828 5417 5829
refl 5822
law 5831
subst 5825 5821 5419 5830 5832
+ 20 5452
+ 5431 28
= 5834 5835
spec 2560 5412 2561
spec 5836 5806 5837
subst 5820 5822 5420 5833 5838
refl 5816
law 5840
subst 5819 5815 5420 5839 5841
spec 35 5807 2562
subst 5814 5816 5421 5842 5843
+ 5417 5542
+ 8 5845
+ 5802 5545
+ 20 5847
= 5848 28
= 5847 0
+ 5413 5416
+ 5412 5851
+ 0 5852
+ 5414 5853
+ 5432 5801
+ 5431 5855
+ 8 5856
+ 5433 5857
= 5858 0
+ 5414 5852
+ 0 5860
+ 5433 5856
+ 8 5862
= 5863 11
= 5862 0
+ 5414 5851
+ 5412 5866
+ 5433 5855
+ 5431 5868
= 5869 5452
+ 5433 5459
+ 5433 0
+ 5432 5872
= 5871 5873
+ 5472 0
+ 8 5875
= 5475 5876
all 5877
spec 37 5414 897
spec 5878 5413 5879
spec 5874 5416 5880
refl 5867
law 5882
subst 5870 5866 5806 5881 5883
+ 5433 5452
+ 5431 5872
= 5885 5886
spec 5878 5412 5879
spec 5887 5851 5888
subst 5865 5867 5807 5884 5889
refl 5861
law 5891
subst 5864 5860 5807 5890 5892
+ 5433 11
+ 8 5872
= 5894 5895
spec 5878 0 5879
spec 5896 5852 5897
subst 5859 5861 5808 5893 5898
+ 5416 5542
+ 5414 5900
+ 5801 5545
+ 5433 5902
= 5903 5872
= 5902 0
+ 5413 115
+ 5412 5906
+ 0 5907
+ 5415 5908
+ 5432 130
+ 5431 5910
+ 8 5911
+ 5434 5912
= 5913 0
+ 5415 5907
+ 0 5915
+ 5434 5911
+ 8 5917
= 5918 11
= 5917 0
+ 5415 5906
+ 5412 5921
+ 5434 5910
+ 5431 5923
= 5924 5452
+ 5434 5459
+ 5432 5468
= 5926 5927
* 115 522
+ 5929 11
+ 5929 0
+ 8 5931
= 5930 5932
all 5933
spec 37 5415 897
spec 5934 5413 5935
spec 5928 115 5936
refl 5922
law 5938
subst 5925 5921 5851 5937 5939
+ 5434 5452
+ 5431 5468
= 5941 5942
spec 5934 5412 5935
spec 5943 5906 5944
subst 5920 5922 5852 5940 5945
refl 5916
law 5947
subst 5919 5915 5852 5946 5948
+ 5434 11
+ 8 5468
= 5950 5951
spec 5934 0 5935
spec 5952 5907 5953
subst 5914 5916 5853 5949 5954
+ 115 5542
+ 5415 5956
+ 130 5545
+ 5434 5958
= 5959 5468
= 5958 0
+ 115 5541
+ 0 5962
+ 130 5544
+ 8 5964
= 5965 11
= 5964 0
+ 115 5413
+ 5412 5968
+ 130 5432
+ 5431 5970
= 5971 5452
= 131 4322
spec 18 115 897
spec 5973 5413 5974
refl 5969
law 5976
subst 5972 5968 5906 5975 5977
+ 130 5452
+ 5431 131
= 5979 5980
+ 367 11
+ 8 1762
= 5982 5983
all 5984
spec 37 115 897
spec 5985 5412 5986
spec 5981 5413 5987
subst 5967 5969 5907 5978 5988
refl 5963
law 5990
subst 5966 5962 5907 5989 5991
+ 130 11
+ 8 131
= 5993 5994
spec 5985 0 5986
spec 5995 5541 5996
subst 5961 5963 5908 5992 5997
refl 5957
law 5999
subst 5960 5956 5908 5998 6000
+ 5801 0
+ 5434 131
= 6002 6003
+ 5929 8
+ 6005 0
= 6006 5930
all 6007
spec 26 5415 897
spec 6008 115 6009
spec 6004 5542 6010
subst 5905 5957 5909 6001 6011
subst 5905 5909 5853 5955 6012
refl 5901
law 6014
subst 5904 5900 5853 6013 6015
+ 5802 0
+ 5433 6002
= 6017 6018
spec 5477 5416 5478
spec 6019 5542 6020
subst 5850 5901 5854 6016 6021
subst 5850 5854 5808 5899 6022
refl 5846
law 6024
subst 5849 5845 5808 6023 6025
+ 5803 0
+ 20 6017
= 6027 6028
spec 2577 5417 2578
spec 6029 5542 6030
subst 5805 5846 5809 6026 6031
subst 5805 5809 5421 5844 6032
+ 5418 4163
+ 5803 5403
= 6035 6027
= 5403 0
* 5535 0
* 5538 8
= 6039 0
* 5534 0
+ 58 6041
* 54 8
* 5537 8
+ 6043 6044
= 6045 0
+ 0 6041
+ 8 6044
= 6048 11
= 6044 0
* 5411 0
+ 6051 5742
* 5430 8
* 515 8
+ 6053 6054
= 6055 0
+ 5412 5742
+ 5431 6054
= 6058 5452
* 515 0
= 6060 5755
spec 69 367 897
spec 6061 0 6062
refl 6057
law 6064
subst 6059 5742 5413 6063 6065
+ 0 6054
= 6055 6067
= 6053 0
* 130 5413
* 367 5432
= 6071 0
* 0 130
* 6073 367
* 5415 0
* 8 5742
= 6075 6076
spec 89 0 897
spec 88 130 6078
spec 6077 367 6079
* 130 0
* 6081 367
* 367 8
* 6083 515
= 6084 5755
= 5742 5413
spec 69 130 897
spec 6086 0 6087
refl 6082
law 6089
subst 6085 6081 6073 6088 6090
= 0 6084
* 6083 0
* 367 62
= 6093 6094
* 6054 0
* 515 62
= 6096 6097
all 6098
spec 89 130 897
spec 6099 0 6100
spec 6095 367 6101
subst 6092 6082 6070 6102 6090
subst 6072 6082 6074 6091 6103
subst 6072 6074 5412 6080 6104
* 130 5742
* 367 6054
= 6107 5742
refl 6106
law 6109
subst 6108 5742 5413 6063 6110
* 5430 0
* 367 6060
= 6112 6113
spec 6099 367 6100
spec 6114 0 6115
subst 6069 6106 6070 6111 6116
subst 6069 6070 5412 6105 6117
refl 6052
law 6119
subst 6068 6051 5412 6118 6120
subst 6056 6057 5541 6066 6121
* 5537 0
+ 6112 6060
= 6123 6124
* 5698 0
* 5471 0
+ 6127 62
= 6126 6128
all 6129
spec 83 5411 897
spec 6130 367 6131
spec 6125 0 6132
subst 6050 6052 5541 6122 6133
refl 6047
law 6135
subst 6049 6041 5541 6134 6136
+ 0 6044
= 6045 6138
spec 59 0 897
refl 6042
law 6141
subst 6139 58 0 6140 6142
subst 6046 6047 5542 6137 6143
* 5538 0
+ 58 6123
= 6145 6146
spec 5749 5534 5750
spec 6147 0 6148
subst 6040 6042 5542 6144 6149
= 5403 67
subst 6151 766 5535 5785 5406
subst 6037 6038 5542 6150 6152
refl 6034
law 6154
subst 6036 4163 5542 6153 6155
+ 0 5403
= 5409 6157
= 5400 0
= 5400 4322
= 5399 0
= 5399 73
refl 5393
law 6163
subst 6162 766 5535 5785 6164
subst 6161 5568 5425 5614 6165
refl 5394
law 6167
subst 6160 5393 5425 6166 6168
subst 6159 5455 5418 5489 6169
+ 5394 4163
refl 6171
law 6172
subst 6158 5394 5418 6170 6173
subst 5410 6034 5800 6156 6174
subst 5410 5800 5421 6033 6175
subst 5410 5421 5387 5799 6176
subst 5402 4163 20 5408 6177
subst 5392 5394 515 5398 6178
mp 5388 5389 6179
intro 6180
mp 5385 897 6181
intro 6182
gen 6183
mp 5379 897 6184
intro 6185
dne 6186
mp 5376 897 6187
intro 6188
gen 6189
mp 468 5371 6190
intro 6191
dne 6192
mp 482 5365 6193
intro 6194
intro 6195
intro 6196
gen 6197
gen 6198
gen 6199
gen 6200
gen 6201
mp 492 5358 6202
intro 6203
* 130 115
+ 6205 20
* 669 6206
+ 115 6207
= 6208 0
* 8 115
* 0 6210
* 20 115
* 0 6212
* 115 115
* 20 6214
* 0 6215
+ 20 6212
+ 8 6217
+ 6216 6218
+ 6213 6219
+ 6211 6220
+ 67 6221
* 8 6206
+ 6223 115
* 6224 564
+ 6225 20
= 0 6226
= 6226 0
+ 6216 6217
+ 6213 6229
+ 6211 6230
+ 67 6231
+ 6232 8
* 8 20
* 20 130
* 8 6235
* 115 130
* 8 6237
* 130 130
* 115 6239
* 8 6240
+ 115 6237
+ 6241 6242
+ 6238 6243
+ 6236 6244
+ 6234 6245
+ 6246 20
= 6247 0
+ 6231 8
+ 67 6249
+ 6245 20
+ 6234 6251
+ 6234 0
= 6252 6253
= 6251 0
+ 6230 8
+ 6211 6256
+ 6244 20
+ 6236 6258
+ 6236 0
= 6259 6260
= 6258 0
+ 6229 8
+ 6213 6263
+ 6243 20
+ 6238 6265
+ 6238 0
= 6266 6267
= 6265 0
+ 6217 8
+ 6216 6270
+ 6242 20
+ 6241 6272
+ 6241 0
= 6273 6274
= 6272 0
+ 8 6212
+ 20 6277
+ 115 28
+ 20 116
= 6279 6280
all 5995
spec 37 20 897
spec 6282 8 6283
spec 6281 6212 6284
+ 6212 8
+ 20 6286
+ 6237 20
+ 115 6288
= 6289 116
+ 6237 0
+ 0 6237
= 6291 6292
spec 18 6212 897
spec 6293 8 6294
refl 6287
law 6296
subst 6290 6286 6277 6295 6297
+ 6242 0
+ 115 6291
= 6299 6300
+ 2217 0
= 6302 5993
all 6303
spec 26 20 897
spec 6304 6212 6305
spec 6301 8 6306
subst 6276 6287 6278 6298 6307
subst 6276 6278 6218 6285 6308
refl 6271
law 6310
subst 6275 6270 6218 6309 6311
+ 6243 0
+ 6241 6299
= 6313 6314
* 367 367
* 130 6316
* 20 6317
+ 6318 8
+ 6319 0
+ 6318 11
= 6320 6321
all 6322
spec 26 6216 897
spec 6323 6217 6324
spec 6315 8 6325
subst 6269 6271 6219 6312 6326
refl 6264
law 6328
subst 6268 6263 6219 6327 6329
+ 6244 0
+ 6238 6313
= 6331 6332
* 20 5411
+ 6334 8
+ 6335 0
+ 6334 11
= 6336 6337
all 6338
spec 26 6213 897
spec 6339 6229 6340
spec 6333 8 6341
subst 6262 6264 6220 6330 6342
refl 6257
law 6344
subst 6261 6256 6220 6343 6345
+ 6245 0
+ 6236 6331
= 6347 6348
* 115 367
* 20 6350
+ 6351 8
+ 6352 0
+ 6351 11
= 6353 6354
all 6355
spec 26 6211 897
spec 6356 6230 6357
spec 6349 8 6358
subst 6255 6257 6221 6346 6359
refl 6250
law 6361
subst 6254 6249 6221 6360 6362
+ 6246 0
+ 6234 6347
= 6364 6365
+ 6286 0
+ 6212 11
= 6367 6368
all 6369
spec 26 67 897
spec 6370 6231 6371
spec 6366 8 6372
subst 6248 6250 6222 6363 6373
= 6226 45
= 6225 0
+ 6213 20
+ 67 6377
+ 54 115
* 6378 6379
+ 6238 115
+ 6234 6381
* 6382 5727
= 6383 0
+ 67 6211
+ 6385 6230
+ 6234 6236
+ 6387 0
+ 6234 6260
= 6388 6389
spec 6370 6211 6371
spec 6390 6230 6391
* 67 6379
* 6377 6379
+ 6393 6394
* 6234 5727
* 6381 5727
+ 6396 6397
= 6398 0
+ 6385 6394
+ 6387 6397
= 6401 6388
= 6397 0
+ 6213 6216
+ 6404 6217
+ 6238 6241
+ 6406 0
+ 6238 6274
= 6407 6408
spec 6339 6216 6340
spec 6409 6217 6410
* 6213 6379
* 20 6379
+ 6412 6413
* 6238 5727
* 115 5727
+ 6415 6416
= 6417 0
+ 6404 6413
+ 6406 6416
= 6420 6407
= 6416 0
+ 5581 6212
* 115 54
+ 6424 6237
= 6425 6292
spec 56 20 897
refl 6423
law 6428
subst 6426 5581 20 6427 6429
* 115 219
+ 6424 241
= 6431 6432
* 130 11
* 130 8
+ 6435 6081
= 6434 6436
all 6437
spec 77 20 897
spec 6438 54 6439
spec 6433 115 6440
subst 6422 6423 6217 6430 6441
refl 6419
law 6443
subst 6421 6413 6217 6442 6444
+ 0 6416
= 6417 6446
= 6415 0
* 6213 54
* 6213 115
+ 6449 6450
* 6238 54
* 6238 130
+ 6452 6453
= 6454 0
+ 6213 6450
+ 6238 6453
= 6457 6267
= 6453 0
* 6212 115
* 0 6460
* 6237 130
* 8 6462
= 6463 62
* 6237 0
* 115 6081
= 6465 6466
* 6435 0
* 130 62
= 6468 6469
all 6470
spec 89 20 897
spec 6471 115 6472
spec 6467 115 6473
refl 6461
law 6475
subst 6464 6460 6215 6474 6476
* 6238 0
* 8 6465
= 6478 6479
spec 88 6212 6078
spec 6480 115 6481
subst 6459 6461 6216 6477 6482
refl 6456
law 6484
subst 6458 6450 6216 6483 6485
+ 0 6453
= 6454 6487
spec 56 6213 897
refl 6451
law 6490
subst 6488 6449 6213 6489 6491
subst 6455 6456 6404 6486 6492
* 6238 219
+ 6452 6478
= 6494 6495
* 6334 11
* 6334 8
* 6334 0
+ 6498 6499
= 6497 6500
all 6501
spec 77 6213 897
spec 6502 54 6503
spec 6496 115 6504
subst 6448 6451 6404 6493 6505
refl 6414
law 6507
subst 6447 6412 6404 6506 6508
subst 6418 6419 6405 6445 6509
* 6381 0
+ 6478 241
= 6511 6512
* 6335 0
+ 6499 62
= 6514 6515
all 6516
spec 83 6213 897
spec 6517 20 6518
spec 6513 6379 6519
subst 6403 6414 6405 6510 6520
subst 6403 6405 6230 6411 6521
refl 6400
law 6523
subst 6402 6394 6230 6522 6524
+ 0 6397
= 6398 6526
= 6396 0
* 67 54
* 67 115
+ 6529 6530
* 6234 54
* 6234 130
+ 6532 6533
= 6534 0
+ 67 6530
+ 6234 6533
= 6537 6253
* 6234 0
* 8 73
= 6539 6540
spec 88 8 6078
spec 6541 115 6542
refl 6536
law 6544
subst 6538 6530 6211 6543 6545
+ 0 6533
= 6534 6547
spec 56 67 897
refl 6531
law 6550
subst 6548 6529 67 6549 6551
subst 6535 6536 6385 6546 6552
* 6234 219
+ 6532 6539
= 6554 6555
* 6212 11
* 6212 8
* 6212 0
+ 6558 6559
= 6557 6560
all 6561
spec 77 67 897
spec 6562 54 6563
spec 6556 115 6564
subst 6528 6531 6385 6553 6565
refl 6395
law 6567
subst 6527 6393 6385 6566 6568
subst 6399 6400 6386 6525 6569
* 6382 0
+ 6539 6511
= 6571 6572
* 6286 0
+ 6559 62
= 6574 6575
all 6576
spec 83 67 897
spec 6577 6377 6578
spec 6573 6379 6579
subst 6384 6395 6386 6570 6580
subst 6384 6386 6232 6392 6581
* 6378 286
* 6382 564
= 6584 6571
= 564 0
+ 115 54
spec 5973 54 5974
= 0 5758
= 5758 0
s 1722
= 5764 196
add0 115
law 6593
refl 6591
law 6595
subst 6592 1722 115 6594 6596
addS 115 1
law 6598
subst 6590 6591 286 6597 6599
refl 6587
law 6601
subst 6589 6587 286 6600 6602
subst 6586 6587 6379 6588 6603
refl 6583
law 6605
subst 6585 286 6379 6604 6606
* 0 564
= 6225 6608
= 6224 0
+ 67 6213
+ 6611 20
+ 6234 6238
+ 6613 0
+ 6234 6267
= 6614 6615
spec 6370 6213 6371
spec 6616 20 6617
= 6224 3264
= 6223 0
* 0 6277
* 8 28
+ 6234 62
= 6622 6623
spec 76 8 5632
spec 6624 6212 6625
= 6223 62
= 6206 0
= 6206 45
= 6081 6073
spec 69 115 897
spec 6630 20 6631
refl 448
law 6633
subst 6629 351 6212 6632 6634
subst 6628 6286 6277 6295 6635
refl 451
law 6637
subst 6627 448 6277 6636 6638
subst 6620 6621 6611 6626 6639
refl 452
law 6641
subst 6619 451 6611 6640 6642
subst 6610 6612 6378 6618 6643
refl 453
law 6645
subst 6609 452 6378 6644 6646
subst 6376 6583 6380 6607 6647
subst 6376 6380 6232 6582 6648
refl 454
law 6650
subst 6375 453 6232 6649 6651
subst 6228 6233 6222 6374 6652
subst 6227 454 6222 6653 6651
+ 6216 6277
+ 6213 6655
+ 6211 6656
+ 67 6657
+ 20 6658
+ 20 6237
+ 6241 6660
+ 6238 6661
+ 6236 6662
+ 6234 6663
+ 115 6664
= 6665 0
+ 20 6657
+ 67 6667
+ 115 6663
+ 6234 6669
= 6670 6253
= 6669 0
+ 20 6656
+ 6211 6673
+ 115 6662
+ 6236 6675
= 6676 6260
= 6675 0
+ 20 6655
+ 6213 6679
+ 115 6661
+ 6238 6681
= 6682 6267
= 6681 0
+ 6216 6278
+ 115 6660
+ 6241 6686
= 6687 6274
refl 6685
law 6689
subst 6688 6278 6218 6285 6690
+ 115 6274
+ 6241 116
= 6692 6693
spec 6282 6216 6283
spec 6694 6277 6695
subst 6684 6685 6219 6691 6696
refl 6680
law 6698
subst 6683 6679 6219 6697 6699
+ 115 6267
+ 6238 116
= 6701 6702
spec 6282 6213 6283
spec 6703 6655 6704
subst 6678 6680 6220 6700 6705
refl 6674
law 6707
subst 6677 6673 6220 6706 6708
+ 115 6260
+ 6236 116
= 6710 6711
spec 6282 6211 6283
spec 6712 6656 6713
subst 6672 6674 6221 6709 6714
refl 6668
law 6716
subst 6671 6667 6221 6715 6717
+ 115 6253
+ 6234 116
= 6719 6720
spec 6282 67 6283
spec 6721 6657 6722
subst 6666 6668 6222 6718 6723
= 6208 116
= 6207 0
* 0 115
+ 0 6727
+ 54 6728
* 6729 6277
* 8 130
+ 8 6731
+ 54 6732
* 6733 6660
= 6734 0
+ 6211 6404
+ 67 6736
+ 6277 6737
+ 6236 6406
+ 6234 6739
+ 6660 6740
= 6741 0
+ 6216 6212
+ 6213 6743
+ 6211 6744
+ 67 6745
+ 8 6746
+ 6241 6237
+ 6238 6748
+ 6236 6749
+ 6234 6750
+ 20 6751
= 6752 0
+ 8 6745
+ 67 6754
+ 20 6750
+ 6234 6756
= 6757 6253
= 6756 0
+ 8 6744
+ 6211 6760
+ 20 6749
+ 6236 6762
= 6763 6260
= 6762 0
+ 8 6743
+ 6213 6766
+ 20 6748
+ 6238 6768
= 6769 6267
+ 20 6274
+ 6241 28
= 6771 6772
spec 2560 6216 2561
spec 6773 6212 6774
refl 6767
law 6776
subst 6770 6766 6655 6775 6777
+ 20 6267
+ 6238 28
= 6779 6780
spec 2560 6213 2561
spec 6781 6743 6782
subst 6765 6767 6656 6778 6783
refl 6761
law 6785
subst 6764 6760 6656 6784 6786
+ 20 6260
+ 6236 28
= 6788 6789
spec 2560 6211 2561
spec 6790 6744 6791
subst 6759 6761 6657 6787 6792
refl 6755
law 6794
subst 6758 6754 6657 6793 6795
+ 20 6253
+ 6234 28
= 6797 6798
spec 2560 67 2561
spec 6799 6745 6800
subst 6753 6755 6658 6796 6801
+ 6212 6737
+ 8 6803
+ 6237 6740
+ 20 6805
= 6806 28
= 6805 0
+ 6212 6736
+ 67 6809
+ 6237 6739
+ 6234 6811
= 6812 6253
= 6811 0
+ 6212 6404
+ 6211 6815
+ 6237 6406
+ 6236 6817
= 6818 6260
= 6817 0
+ 6212 6216
+ 6213 6821
+ 6237 6241
+ 6238 6823
= 6824 6267
spec 6293 6216 6294
refl 6822
law 6827
subst 6825 6821 6743 6826 6828
+ 6237 6267
+ 6238 6291
= 6830 6831
+ 5411 11
+ 5411 0
+ 8 6834
= 6833 6835
all 6836
spec 37 6212 897
spec 6837 6213 6838
spec 6832 6216 6839
subst 6820 6822 6744 6829 6840
refl 6816
law 6842
subst 6819 6815 6744 6841 6843
+ 6237 6260
+ 6236 6291
= 6845 6846
spec 6837 6211 6838
spec 6847 6404 6848
subst 6814 6816 6745 6844 6849
refl 6810
law 6851
subst 6813 6809 6745 6850 6852
+ 6237 6253
+ 6234 6291
= 6854 6855
spec 6837 67 6838
spec 6856 6736 6857
subst 6808 6810 6746 6853 6858
refl 6804
law 6860
subst 6807 6803 6746 6859 6861
+ 6660 0
+ 20 6291
= 6863 6864
spec 2577 6212 2578
spec 6865 6737 6866
subst 6742 6804 6747 6862 6867
subst 6742 6747 6658 6802 6868
* 54 6277
* 6728 6277
+ 6870 6871
* 54 6660
* 6732 6660
+ 6873 6874
= 6875 0
+ 6277 6871
+ 6660 6874
= 6878 6863
= 6874 0
+ 6211 6216
+ 6611 6881
+ 6236 6241
+ 6613 6883
= 6884 0
+ 6213 6881
+ 67 6886
+ 6238 6883
+ 6234 6888
= 6889 6253
+ 6238 6260
+ 6236 6267
= 6891 6892
+ 6334 0
+ 8 6894
= 6337 6895
all 6896
spec 37 6213 897
spec 6897 6211 6898
spec 6893 6216 6899
refl 6887
law 6901
subst 6890 6886 6736 6900 6902
spec 6616 6881 6617
subst 6885 6887 6737 6903 6904
* 6727 6277
+ 6621 6906
* 8 6660
* 6731 6660
+ 6908 6909
= 6910 0
+ 6611 6906
+ 6613 6909
= 6913 6614
= 6909 0
* 6727 8
* 6727 6212
+ 6916 6917
* 6731 20
* 6731 6237
+ 6919 6920
= 6921 0
+ 6211 6917
+ 6236 6920
= 6924 6260
= 6920 0
* 115 6212
* 0 6927
* 130 6237
* 8 6929
= 6930 62
= 6929 0
* 351 115
* 6205 130
= 6934 6073
refl 6933
law 6936
subst 6935 351 6212 6632 6937
= 0 6934
* 6205 0
* 130 241
= 6940 6941
all 6095
spec 89 115 897
spec 6943 20 6944
spec 6942 115 6945
subst 6939 6933 6927 6946 6937
subst 6932 6933 6460 6938 6947
subst 6932 6460 6215 6474 6948
refl 6928
law 6950
subst 6931 6927 6215 6949 6951
* 6731 0
* 8 6081
= 6953 6954
spec 88 115 6078
spec 6955 6212 6956
subst 6926 6928 6216 6952 6957
refl 6923
law 6959
subst 6925 6917 6216 6958 6960
+ 0 6920
= 6921 6962
= 6919 0
* 0 151
* 8 149
= 6966 62
spec 6630 8 6631
refl 6965
law 6969
subst 6967 151 6210 6968 6970
spec 6955 8 6956
subst 6964 6965 6211 6971 6972
refl 6918
law 6974
subst 6963 6916 6211 6973 6975
subst 6922 6923 6881 6961 6976
* 6731 28
+ 6919 6953
= 6978 6979
* 20 367
* 6981 11
* 6981 8
* 6981 0
+ 6983 6984
= 6982 6985
all 6986
spec 77 6727 897
spec 6987 8 6988
spec 6980 6212 6989
subst 6915 6918 6881 6977 6990
refl 6912
law 6992
subst 6914 6906 6881 6991 6993
+ 0 6909
= 6910 6995
refl 6907
law 6997
subst 6996 6621 6611 6626 6998
subst 6911 6912 6882 6994 6999
* 6732 0
+ 62 6953
= 7001 7002
spec 82 6727 5658
spec 7003 6277 7004
subst 6880 6907 6882 7000 7005
subst 6880 6882 6737 6905 7006
refl 6877
law 7008
subst 6879 6871 6737 7007 7009
+ 0 6874
= 6875 7011
= 6873 0
* 54 6212
+ 6043 7014
* 54 6237
+ 5105 7016
= 7017 0
+ 8 7014
+ 20 7016
= 7020 28
spec 59 6212 897
refl 7019
law 7023
subst 7021 7014 6212 7022 7024
+ 0 7016
= 7017 7026
spec 59 8 897
refl 7015
law 7029
subst 7027 6043 8 7028 7030
subst 7018 7019 6277 7025 7031
* 54 28
+ 5105 58
= 7033 7034
* 54 11
+ 6043 58
= 7036 7037
all 7038
spec 77 54 897
spec 7039 8 7040
spec 7035 6212 7041
subst 7013 7015 6277 7032 7042
refl 6872
law 7044
subst 7012 6870 6277 7043 7045
subst 6876 6877 6738 7010 7046
* 6733 0
+ 58 7001
= 7048 7049
spec 5749 6728 5750
spec 7050 6277 7051
subst 6735 6872 6738 7047 7052
subst 6735 6738 6658 6869 7053
* 6729 448
* 6733 6206
= 7056 7048
refl 7055
law 7058
subst 7057 448 6277 6636 7059
* 0 6206
= 6207 7061
= 669 0
+ 6728 54
+ 6732 54
= 7065 0
+ 54 6727
+ 0 7067
+ 8 219
+ 54 11
= 7069 7070
spec 37 0 897
spec 36 54 7072
spec 7071 6727 7073
+ 6727 54
+ 0 7075
+ 6731 54
+ 8 7077
= 7078 11
+ 6731 0
+ 0 6731
= 7080 7081
spec 18 6727 897
spec 7082 54 7083
refl 7076
law 7085
subst 7079 7075 7067 7084 7086
+ 6732 0
+ 8 7080
= 7088 7089
spec 25 6727 5528
spec 7090 54 7091
subst 7066 7076 7068 7087 7092
subst 7066 7068 6729 7074 7093
s 6728
= 0 7065
+ 6728 1
s 7097
+ 6732 1
s 7099
= 7100 196
add0 6728
law 7102
refl 7098
law 7104
subst 7101 7097 6728 7103 7105
addS 6728 1
law 7107
subst 7066 7098 7095 7106 7108
refl 7064
law 7110
subst 7096 7064 7095 7109 7111
= 669 196
= 571 0
* 6379 0
* 5727 8
= 7116 0
+ 58 241
+ 6043 6435
= 7119 0
+ 0 241
+ 8 6435
= 7122 11
spec 6630 0 6631
refl 7121
law 7125
subst 7123 241 6727 7124 7126
+ 0 6435
= 7119 7128
refl 7118
law 7130
subst 7129 58 0 6140 7131
subst 7120 7121 6728 7127 7132
* 5727 0
+ 58 6081
= 7134 7135
spec 5749 115 5750
spec 7136 0 7137
subst 7117 7118 6728 7133 7138
= 571 67
refl 291
law 7141
subst 7140 286 6379 6604 7142
subst 7114 7115 6728 7139 7143
refl 447
law 7145
subst 7113 291 6728 7144 7146
subst 7063 7095 7064 7112 7147
subst 7063 7064 6729 7094 7148
refl 449
law 7150
subst 7062 447 6729 7149 7151
subst 6726 7055 6730 7060 7152
subst 6726 6730 6658 7054 7153
refl 450
law 7155
subst 6725 449 6658 7154 7156
subst 6209 6659 6222 6724 7157
subst 6209 6222 454 6654 7158
gen 7159
gen 7160
gen 7161
gen 7162
mp 459 6204 7163
intro 7164
imp 426 4928
all 7166
imp 7167 92
all 7168
imp 7169 92
imp 207 7170
all 7171
spec 7171 0 897
spec 95 0 897
mp 95 7173 7174
intro 7175
imp 290 4928
all 7177
imp 7178 92
all 7179
imp 7180 92
imp 382 7181
imp 7171 7182
all 7183
= 10 1
imp 7185 92
all 7186
imp 7187 92
imp 7188 437
all 7189
imp 7190 92
all 7191
imp 7192 92
imp 100 7193
ind 7171
* 9 115
s 7196
* 7197 0
* 306 1
s 7199
= 7198 7200
imp 7201 92
all 7202
imp 7203 92
imp 7188 7204
all 7205
spec 7191 1 897
spec 184 0 897
imp 100 189
imp 3503 7209
= 668 20
imp 7211 92
all 7212
imp 7213 92
imp 111 3543
imp 7214 7215
all 7216
spec 128 196 897
spec 7217 1 7218
spec 7210 0 7219
mp 7188 7220 897
spec 100 0 897
mp 100 7221 7222
mp 183 7208 7223
intro 7224
dne 7225
intro 7226
gen 7227
mp 7206 7207 7228
intro 7229
intro 7230
mp 7194 7195 7231
spec 4122 8 4123
mp 105 7233 4125
mp 382 7234 897
mp 207 897 7235
= 10 564
imp 7237 92
all 7238
imp 7239 92
* 949 20
s 7241
= 4938 7242
imp 7243 92
all 7244
imp 7245 92
imp 7240 7246
all 7247
imp 7248 92
all 7249
imp 7250 92
* 387 8
= 7252 5147
imp 7253 92
all 7254
imp 7255 92
imp 7256 92
all 7257
= 172 115
imp 7259 92
all 7260
imp 7261 92
= 116 115
imp 7263 92
all 7264
imp 7265 92
* 517 8
= 7267 5158
imp 7268 92
all 7269
imp 7270 92
imp 7271 92
all 7272
imp 7273 92
imp 4919 7274
imp 1778 7275
imp 3654 7276
imp 3647 7277
imp 3142 3701
imp 232 7279
all 7280
* 688 8
s 5190
= 7282 7283
imp 7284 92
all 7285
imp 7286 92
imp 7287 92
all 7288
imp 7289 92
imp 382 7290
imp 3790 7291
imp 7281 7292
imp 3697 7293
all 7294
= 219 522
imp 7296 92
all 7297
imp 7298 92
= 62 693
imp 7300 92
all 7301
imp 7302 92
imp 366 7303
imp 232 7304
all 7305
* 2926 8
* 802 0
s 7308
= 7307 7309
imp 7310 92
all 7311
imp 7312 92
imp 7313 92
all 7314
imp 7315 92
imp 382 7316
imp 378 7317
imp 7306 7318
imp 7299 7319
all 7320
all 7321
spec 403 115 897
spec 7322 20 7323
spec 7295 20 7324
spec 7278 8 7325
mp 362 7326 897
mp 374 7327 897
spec 95 20 897
mp 7266 7328 7329
mp 7262 7330 897
= 10 566
imp 7332 92
all 7333
imp 7334 92
* 1091 20
s 7336
= 5326 7337
imp 7338 92
all 7339
imp 7340 92
imp 7335 7341
all 7342
imp 7343 92
all 7344
imp 7345 92
= 10 1074
imp 7347 92
all 7348
imp 7349 92
* 3937 0
* 1227 20
s 7352
= 7351 7353
imp 7354 92
all 7355
imp 7356 92
imp 7350 7357
all 7358
imp 7359 92
all 7360
imp 7361 92
* 130 7337
+ 7363 20
* 1091 7364
s 7365
= 5326 7366
imp 7367 92
all 7368
imp 7369 92
imp 7335 7370
all 7371
* 20 5147
+ 7373 0
spec 7360 7374 897
* 2926 0
= 7376 8
imp 7377 92
all 7378
imp 7379 92
s 5403
* 4987 7381
* 115 7381
+ 7383 8
* 949 7384
s 7385
= 0 7366
* 1091 0
s 7388
* 130 7389
+ 7390 0
* 1091 7391
s 7392
* 5296 7389
= 7393 7394
* 1227 0
s 7396
* 8 7397
+ 7398 0
* 1227 7399
s 7400
* 1227 8
s 7402
* 7403 7397
= 7401 7404
all 7405
spec 414 949 897
spec 7406 115 7407
spec 7395 8 7408
refl 7386
law 7410
subst 7387 7386 7382 7409 7411
= 0 130
imp 7413 92
* 5296 7337
= 5326 7415
imp 7416 92
all 7417
imp 7418 92
* 1227 367
s 7420
= 7376 7421
imp 7422 92
all 7423
imp 7424 92
* 7421 8
= 7376 7426
imp 7427 92
all 7428
imp 7429 92
imp 7425 7430
= 5248 20
imp 7432 92
all 7433
imp 7434 92
= 5248 72
imp 7436 92
all 7437
imp 7438 92
imp 7435 7439
all 7440
* 196 515
s 7442
spec 252 7443 897
spec 7441 4987 7444
spec 7431 7381 7445
= 7351 7421
imp 7447 92
all 7448
imp 7449 92
imp 5323 7450
spec 7451 0 897
spec 212 130 4873
spec 255 0 897
spec 254 130 7454
mp 7335 7455 897
mp 1761 7453 7456
mp 7414 7457 897
mp 1790 7452 7458
mp 5330 7446 7459
mp 7419 897 7460
intro 7461
* 1227 115
s 7463
* 7421 7464
= 7351 7465
imp 7466 92
all 7467
imp 7468 92
subst 1867 0 130 897 1940
* 1074 693
s 7471
* 7472 0
= 7473 8
imp 7474 92
all 7475
imp 7476 92
* 7381 4987
= 0 7415
* 5296 0
* 0 5296
= 7480 7481
spec 69 4987 897
spec 7482 7381 7483
refl 7382
law 7485
subst 7479 7382 7478 7484 7486
* 566 522
s 7488
* 7489 0
= 7490 7337
imp 7491 92
all 7492
imp 7493 92
= 7473 7464
imp 7495 92
all 7496
imp 7497 92
* 7464 8
= 7473 7499
imp 7500 92
all 7501
imp 7502 92
imp 7498 7503
* 1210 807
s 7505
* 7506 0
= 7507 20
imp 7508 92
all 7509
imp 7510 92
= 7507 72
imp 7512 92
all 7513
imp 7514 92
imp 7511 7515
all 7516
* 564 515
s 7518
spec 252 7519 897
spec 7517 7381 7520
spec 7504 4987 7521
* 7519 20
= 7523 7381
spec 7492 20 897
mp 7524 7525 897
intro 7526
mp 7494 7522 7527
subst 7477 7478 7382 7487 7528
subst 7469 130 0 7470 7529
mp 7419 897 7530
intro 7531
mp 7414 7462 7532
intro 7533
dne 7534
subst 7380 7382 7386 7412 7535
intro 7536
gen 7537
mp 7372 7375 7538
intro 7539
mp 7362 897 7540
intro 7541
gen 7542
mp 7255 897 7543
intro 7544
dne 7545
mp 7346 897 7546
intro 7547
gen 7548
mp 7258 7331 7549
intro 7550
dne 7551
mp 7251 897 7552
intro 7553
gen 7554
mp 7169 7236 7555
intro 7556
dne 7557
intro 7558
intro 7559
gen 7560
mp 7184 7232 7561
mp 7172 7176 7562
intro 7563
intro 7564
gen 7565
gen 7566
mp 446 7165 7567
intro 7568
s 151
* 20 7570
+ 7571 8
* 115 7572
s 7573
= 7574 0
* 20 20
* 8 7576
* 0 7577
* 0 20
+ 7579 6234
+ 7578 7580
+ 54 7581
s 351
* 7583 7570
= 0 7584
= 7584 0
+ 54 6234
+ 54 7579
* 7587 7588
+ 54 6212
+ 54 6210
* 7590 7591
= 7592 0
+ 7578 6234
+ 7588 7594
* 8 6215
+ 7596 6212
+ 7591 7597
= 7598 0
+ 7579 7594
+ 54 7600
+ 6210 7597
+ 54 7602
= 7603 219
+ 7596 0
+ 6210 7605
+ 6210 0
+ 7596 7607
= 7606 7608
+ 6235 11
+ 6235 0
+ 8 7611
= 7610 7612
all 7613
spec 37 7579 897
spec 7614 7578 7615
spec 7609 6234 7616
refl 7601
law 7618
subst 7604 7600 7581 7617 7619
+ 7591 0
+ 54 7607
= 7621 7622
+ 5745 0
= 7624 7070
all 7625
spec 26 54 897
spec 7626 7579 7627
spec 7623 7594 7628
subst 7599 7601 7582 7620 7629
* 54 7588
* 6234 7588
+ 7631 7632
* 54 7591
* 6212 7591
+ 7634 7635
= 7636 0
+ 7588 7632
+ 7591 7635
= 7639 7621
= 7635 0
+ 6234 7578
+ 6212 0
+ 0 6212
= 7643 7644
spec 18 6234 897
spec 7645 7578 7646
* 6234 7579
+ 6532 7648
* 6212 54
* 6212 6210
+ 7650 7651
= 7652 0
+ 6234 7648
+ 6212 7651
= 7655 7643
= 7651 0
* 0 7576
* 8 7658
* 8 6214
* 20 7660
= 7661 0
* 67 7576
spec 6541 7576 6542
* 62 7576
* 72 6214
* 0 6214
= 7666 7667
= 73 7579
spec 69 8 897
spec 7669 0 7670
refl 7665
law 7672
subst 7668 62 67 7671 7673
= 0 7666
* 151 0
* 115 62
= 7676 7677
all 7678
spec 89 8 897
spec 7679 0 7680
spec 87 7576 7681
subst 7675 7665 7659 7682 7673
subst 7662 7665 7663 7674 7683
subst 7662 7663 7578 7664 7684
* 20 7579
* 8 7686
* 115 6210
* 20 7688
= 7689 73
= 7688 0
* 7579 20
* 6210 0
* 8 241
= 7693 7694
spec 88 20 6078
spec 7695 20 7696
* 73 20
* 151 115
= 7699 6727
= 241 6727
spec 69 20 897
spec 7701 0 7702
refl 7698
law 7704
subst 7700 73 7579 7703 7705
= 0 7699
spec 6471 0 6472
spec 7678 20 7708
subst 7707 7698 7686 7709 7705
subst 7691 7698 7692 7706 7710
subst 7691 7692 7658 7697 7711
refl 7687
law 7713
subst 7690 7686 7658 7712 7714
* 20 241
= 6559 7716
spec 7679 20 7680
spec 7717 7579 7718
subst 7657 7687 7659 7715 7719
subst 7657 7659 7578 7685 7720
refl 7654
law 7722
subst 7656 7648 7578 7721 7723
+ 0 7651
= 7652 7725
spec 56 6234 897
refl 7649
law 7728
subst 7726 6532 6234 7727 7729
subst 7653 7654 7642 7724 7730
* 6212 219
+ 7650 6559
= 7732 7733
* 6237 11
* 6237 8
+ 7736 6465
= 7735 7737
all 7738
spec 77 6234 897
spec 7739 54 7740
spec 7734 7579 7741
subst 7641 7649 7642 7731 7742
subst 7641 7642 7594 7647 7743
refl 7638
law 7745
subst 7640 7632 7594 7744 7746
+ 0 7635
= 7636 7748
= 7634 0
* 54 54
* 54 7579
+ 7751 7752
* 54 6210
+ 7751 7754
= 7755 0
+ 54 7752
+ 54 7754
= 7758 219
spec 59 7579 897
refl 7757
law 7761
subst 7759 7752 7579 7760 7762
+ 0 7754
= 7755 7764
spec 59 54 897
refl 7753
law 7767
subst 7765 7751 54 7766 7768
subst 7756 7757 7588 7763 7769
* 54 219
+ 7751 58
= 7771 7772
spec 7039 54 7040
spec 7773 7579 7774
subst 7750 7753 7588 7770 7775
refl 7633
law 7777
subst 7749 7631 7588 7776 7778
subst 7637 7638 7595 7747 7779
* 7590 0
+ 58 6559
= 7781 7782
spec 5749 6234 5750
spec 7783 7588 7784
subst 7593 7633 7595 7780 7785
subst 7593 7595 7582 7630 7786
* 7587 405
* 7590 7570
= 7789 7781
= 7570 0
+ 7579 54
+ 0 6210
= 7607 7793
spec 18 7579 897
spec 7794 54 7795
s 7579
+ 6210 54
= 0 7798
= 7798 0
+ 7579 1
s 7801
+ 6210 1
s 7803
= 7804 196
add0 7579
law 7806
refl 7802
law 7808
subst 7805 7801 7579 7807 7809
addS 7579 1
law 7811
subst 7800 7802 7797 7810 7812
refl 7792
law 7814
subst 7799 7792 7797 7813 7815
= 7570 196
refl 405
law 7818
subst 7817 73 7579 7703 7819
subst 7791 7797 7792 7816 7820
subst 7791 7792 7588 7796 7821
refl 7788
law 7823
subst 7790 405 7588 7822 7824
* 0 7570
= 7584 7826
= 7583 0
+ 6234 54
spec 7645 54 7646
s 6234
+ 6212 54
= 0 7832
= 7832 0
+ 6234 1
s 7835
+ 6212 1
s 7837
= 7838 196
add0 6234
law 7840
refl 7836
law 7842
subst 7839 7835 6234 7841 7843
addS 6234 1
law 7845
subst 7834 7836 7831 7844 7846
refl 7829
law 7848
subst 7833 7829 7831 7847 7849
= 7583 196
spec 7701 8 7702
refl 410
law 7853
subst 7851 72 6234 7852 7854
subst 7828 7831 7829 7850 7855
subst 7828 7829 7587 7830 7856
refl 411
law 7858
subst 7827 410 7587 7857 7859
subst 7586 7788 7589 7825 7860
subst 7586 7589 7582 7787 7861
subst 7585 411 7582 7862 7859
+ 7581 54
+ 6210 6212
+ 7596 7865
+ 7866 54
= 7867 0
+ 54 7580
+ 7578 7869
+ 7596 219
+ 54 7605
= 7871 7872
* 20 6240
+ 7874 11
+ 7874 0
+ 8 7876
= 7875 7877
all 7878
spec 37 7578 897
spec 7879 54 7880
spec 7873 7580 7881
+ 7580 54
+ 7578 7883
+ 7865 54
+ 7596 7885
= 7886 7605
= 7885 0
+ 7579 7587
+ 6210 219
= 7890 7622
spec 7614 54 7615
spec 7891 6234 7892
+ 7579 7829
+ 6210 7832
= 7895 7607
refl 7894
law 7897
subst 7896 7829 7587 7830 7898
+ 7865 0
+ 6210 7643
= 7900 7901
+ 6235 8
+ 7903 0
= 7904 7610
all 7905
spec 26 7579 897
spec 7906 6234 7907
spec 7902 54 7908
subst 7888 7894 7889 7899 7909
subst 7888 7889 7869 7893 7910
refl 7884
law 7912
subst 7887 7883 7869 7911 7913
+ 7866 0
+ 7596 7900
= 7915 7916
+ 7874 8
+ 7918 0
= 7919 7875
all 7920
spec 26 7578 897
spec 7921 7580 7922
spec 7917 54 7923
subst 7868 7884 7870 7914 7924
subst 7868 7870 7582 7882 7925
s 7581
= 0 7867
+ 7581 1
s 7929
+ 7866 1
s 7931
= 7932 196
add0 7581
law 7934
refl 7930
law 7936
subst 7933 7929 7581 7935 7937
addS 7581 1
law 7939
subst 7868 7930 7927 7938 7940
refl 7864
law 7942
subst 7928 7864 7927 7941 7943
= 7574 196
= 7573 0
* 0 6234
+ 7947 8
+ 0 7948
* 20 7949
* 8 6212
+ 7951 20
+ 8 7952
* 115 7953
= 7954 0
* 20 7948
+ 73 7956
* 115 7952
+ 151 7958
= 7959 0
+ 7579 7956
+ 6210 7958
= 7962 7607
= 7958 0
* 20 7947
+ 7965 72
* 115 7951
+ 7967 351
= 7968 0
+ 7578 72
+ 7596 351
= 7971 7605
refl 7970
law 7973
subst 7972 72 6234 7852 7974
+ 0 351
= 7968 7976
= 7967 0
* 20 6234
* 0 7979
* 8 6927
= 7981 62
= 6927 0
* 6234 20
spec 7717 20 7718
* 72 20
= 6933 6727
refl 7986
law 7988
subst 7987 72 6234 7852 7989
= 0 6933
* 351 0
* 115 73
= 7992 7993
spec 6471 8 6472
spec 7994 20 7995
subst 7991 7986 7979 7996 7989
subst 7983 7986 7984 7990 7997
subst 7983 7984 7577 7985 7998
refl 7980
law 8000
subst 7982 7979 7577 7999 8001
* 7579 6234
spec 7695 6234 7696
* 73 6234
* 151 6212
= 8006 6213
refl 8005
law 8008
subst 8007 73 7579 7703 8009
= 0 8006
spec 7678 6234 7708
subst 8011 8005 7965 8012 8009
subst 7978 8005 8003 8010 8013
subst 7978 8003 7980 8004 8014
subst 7978 7980 7578 8002 8015
refl 7966
law 8017
subst 7977 7965 7578 8016 8018
subst 7969 7970 7594 7975 8019
+ 7951 0
* 115 8021
+ 7967 241
= 8022 8023
spec 6438 7947 6439
spec 8024 8 8025
subst 7964 7966 7594 8020 8026
refl 7961
law 8028
subst 7963 7956 7594 8027 8029
+ 0 7958
= 7959 8031
refl 7957
law 8033
subst 8032 73 7579 7703 8034
subst 7960 7961 7600 8030 8035
spec 6438 0 6439
spec 5594 7948 8037
subst 7955 7957 7600 8036 8038
subst 7955 7600 7581 7617 8039
= 7573 241
= 7572 0
+ 7948 0
+ 7952 8
= 8044 0
+ 7947 16
+ 7951 11
+ 8 8021
= 8047 8048
* 20 6237
+ 8050 11
+ 8050 0
+ 8 8052
= 8051 8053
all 8054
spec 37 7947 897
spec 8055 0 8056
spec 8049 8 8057
+ 7947 11
+ 7951 21
= 8060 8021
refl 8059
law 8062
subst 8061 11 16 2545 8063
+ 7952 0
+ 7951 28
= 8065 8066
+ 8050 8
+ 8068 0
= 8069 8051
all 8070
spec 26 7947 897
spec 8071 8 8072
spec 8067 0 8073
subst 8045 8059 8046 8064 8074
subst 8045 8046 7949 8058 8075
= 7572 16
= 7571 0
* 8 7588
* 20 7591
= 8080 0
+ 8 7947
spec 2543 7947 2544
* 8 7579
+ 5578 8084
* 20 6210
+ 5581 8086
= 8087 0
+ 8 8084
+ 20 8086
= 8090 28
= 8086 0
* 67 20
spec 6541 20 6542
* 62 20
* 72 115
= 8096 6727
refl 8095
law 8098
subst 8097 62 67 7671 8099
= 0 8096
spec 87 20 7681
subst 8101 8095 8084 8102 8099
subst 8092 8095 8093 8100 8103
subst 8092 8093 7947 8094 8104
refl 8089
law 8106
subst 8091 8084 7947 8105 8107
+ 0 8086
= 8087 8109
refl 8085
law 8111
subst 8110 5578 8 5604 8112
subst 8088 8089 8082 8108 8113
spec 5611 7579 5612
subst 8081 8085 8082 8114 8115
subst 8081 8082 7948 8083 8116
= 7571 73
refl 406
law 8119
subst 8118 405 7588 7822 8120
subst 8078 8079 7948 8117 8121
refl 407
law 8123
subst 8077 406 7948 8122 8124
subst 8042 8043 7949 8076 8125
refl 408
law 8127
subst 8041 407 7949 8126 8128
subst 7946 7950 7581 8040 8129
refl 409
law 8131
subst 7945 408 7581 8130 8132
subst 7575 7927 7864 7944 8133
subst 7575 7864 7582 7926 8134
subst 7575 7582 411 7863 8135
gen 8136
gen 8137
gen 8138
mp 415 7569 8139
intro 8140
* 3331 8
* 7519 0
s 8143
= 8142 8144
imp 8145 92
all 8146
imp 8147 92
imp 8148 92
all 8149
imp 8150 92
= 61 367
imp 8152 92
all 8153
spec 3653 196 897
spec 223 0 897
mp 223 8155 8156
= 116 130
imp 8158 92
all 8159
imp 8160 92
imp 638 189
imp 3465 8162
spec 7217 20 7218
spec 8163 115 8164
+ 196 8
= 8166 20
spec 424 8 897
+ 9 20
= 8169 0
+ 54 16
+ 171 8
= 0 8172
= 8172 0
+ 54 20
+ 8175 8
= 8176 0
+ 54 21
= 8178 219
refl 7070
law 8180
subst 8179 11 16 2545 8181
+ 8175 0
+ 54 28
= 8183 8184
spec 7626 8 7627
spec 8185 0 8186
subst 8177 7070 8171 8182 8187
= 8172 16
= 171 0
+ 8 54
spec 2543 54 2544
+ 20 54
= 0 8193
= 8193 0
+ 8 1
s 8196
s 1712
= 8198 196
add0 8
law 8200
refl 8197
law 8202
subst 8199 8196 8 8201 8203
addS 8 1
law 8205
subst 8195 8197 9 8204 8206
refl 8191
law 8208
subst 8194 8191 9 8207 8209
subst 8190 8191 5745 8192 8210
refl 10
law 8212
subst 8189 9 5745 8211 8213
subst 8174 7624 8171 8188 8214
subst 8173 10 8171 8215 8213
+ 219 8
spec 7626 0 7627
spec 7625 8 8218
= 8169 45
= 9 0
+ 0 54
spec 18 0 897
spec 17 54 8223
= 0 8191
= 8191 0
s 2
= 8197 196
add0 0
law 8229
refl 8227
law 8231
subst 8228 2 0 8230 8232
addS 0 1
law 8234
subst 8226 8227 196 8233 8235
refl 8222
law 8237
subst 8225 8222 196 8236 8238
subst 8221 8222 219 8224 8239
refl 8166
law 8241
subst 8220 196 219 8240 8242
subst 8170 8217 8171 8219 8243
subst 8170 8171 10 8216 8244
subst 8170 10 20 897 8245
mp 8167 8168 8246
intro 8247
mp 426 8165 8248
mp 8161 8249 897
mp 4919 8157 8250
* 751 8
s 7490
= 8252 8253
imp 8254 92
all 8255
imp 8256 92
imp 8257 92
all 8258
imp 8259 92
* 3331 0
* 3330 3330
* 3330 8262
s 8263
= 8261 8264
imp 8265 92
all 8266
= 219 3330
imp 8268 92
all 8269
imp 8270 92
spec 349 383 897
= 219 571
imp 8273 92
all 8274
imp 8275 92
imp 232 8276
imp 5094 8277
spec 239 171 897
spec 8278 367 8279
mp 5090 8280 5126
mp 3697 8281 897
mp 8271 8272 8282
* 934 8
s 7473
= 8284 8285
imp 8286 92
all 8287
imp 8288 92
imp 8289 92
all 8290
imp 8291 92
* 564 20
* 564 750
* 8293 8294
+ 8295 8
* 751 8296
= 8297 8253
imp 8298 92
all 8299
imp 8300 92
* 286 8
* 286 3330
* 8302 8303
+ 8304 0
spec 8290 8305 897
* 3331 8305
* 7519 8304
s 8308
= 8307 8309
spec 8299 8304 897
= 8297 0
* 3331 8304
+ 8313 8261
* 751 8295
+ 8315 8252
= 8316 0
+ 8313 8264
* 750 750
* 750 8319
s 8320
+ 8315 8321
= 8322 0
* 516 8304
s 8324
+ 8313 8325
* 3705 8295
s 8327
+ 8315 8328
= 8329 0
+ 3331 516
* 8331 8304
s 8332
+ 751 3705
* 8334 8295
s 8335
* 0 8295
s 8337
= 8336 8338
= 0 7489
= 7489 0
+ 286 171
* 8342 515
s 8343
+ 564 286
* 8345 522
s 8346
= 8347 0
+ 3330 516
s 8349
= 0 8334
+ 751 0
+ 750 0
s 8353
= 8352 8354
spec 14 3330 897
spec 8355 516 8356
refl 8331
law 8358
subst 8351 8331 8350 8357 8359
= 8347 196
* 8345 0
+ 574 291
= 8362 8363
+ 566 8
* 8365 0
+ 4338 62
= 8366 8367
all 8368
spec 83 286 897
spec 8369 171 8370
spec 8364 515 8371
refl 8344
law 8373
subst 8361 8343 8349 8372 8374
subst 8348 8350 8331 8360 8375
* 0 522
s 8377
= 7489 8378
+ 286 20
s 8380
= 0 8345
addS 286 20
law 8383
refl 8342
law 8385
subst 8382 8342 8381 8384 8386
= 566 196
+ 564 115
= 0 8389
refl 8380
law 8391
subst 8390 8380 130 897 8392
refl 564
law 8394
subst 8388 130 8380 8393 8395
subst 5757 8381 8342 8387 8396
refl 7519
law 8398
subst 8379 564 8342 8397 8399
subst 8341 8344 8331 8376 8400
subst 8340 7519 8331 8401 8399
refl 8333
law 8403
subst 8339 8331 7519 8402 8404
+ 8313 8324
s 8406
+ 8315 8327
s 8408
= 8409 196
= 0 8335
* 8334 0
* 751 0
* 3705 0
+ 8413 8414
= 8412 8415
+ 934 8
* 8417 0
* 934 0
+ 8419 62
= 8418 8420
all 8421
spec 83 3331 897
spec 8422 516 8423
spec 8416 8304 8424
refl 8332
law 8426
subst 8411 8332 8406 8425 8427
refl 8407
law 8429
subst 8410 8406 8332 8428 8430
addS 8313 8324
law 8432
subst 8330 8407 8333 8431 8433
subst 8330 8333 8309 8405 8434
+ 8315 196
= 8322 8436
= 0 8327
= 8327 0
* 171 8302
* 515 8303
* 8440 8441
* 522 8294
* 0 8443
= 8444 8320
* 286 8293
= 0 8446
= 8446 0
* 171 8
* 286 8449
* 286 20
* 564 8451
= 8452 574
refl 8450
law 8454
subst 8453 8449 515 897 8455
+ 7951 6210
+ 6234 8457
+ 8 8458
= 0 8452
= 8452 0
+ 8 6234
* 6379 8462
* 5727 6217
= 8464 0
+ 8462 8457
+ 6217 0
+ 20 7643
= 8467 8468
spec 2577 6234 2578
spec 8469 8457 8470
* 54 8462
* 115 8462
+ 8472 8473
* 54 6217
* 130 6217
+ 8475 8476
= 8477 0
+ 8462 8473
+ 6217 8476
= 8480 8467
= 8476 0
+ 6210 7951
+ 0 6235
= 7611 8484
spec 18 6210 897
spec 8485 7951 8486
* 115 6234
+ 151 8488
* 130 6212
+ 149 8490
= 8491 0
+ 6210 8488
+ 6235 8490
= 8494 7611
= 8490 0
* 8 351
* 20 6205
= 8498 73
refl 8497
law 8500
subst 8499 351 6212 6632 8501
* 6210 20
* 6235 0
* 20 6081
= 8504 8505
spec 7679 115 7680
spec 8506 20 8507
* 151 20
* 149 115
= 8510 6727
refl 8509
law 8512
subst 8511 151 6210 6968 8513
= 0 8510
* 149 0
* 130 73
= 8516 8517
spec 6943 8 6944
spec 8518 20 8519
subst 8515 8509 8488 8520 8513
subst 8496 8509 8503 8514 8521
subst 8496 8503 8497 8508 8522
subst 8496 8497 7951 8502 8523
refl 8493
law 8525
subst 8495 8488 7951 8524 8526
+ 0 8490
= 8491 8528
refl 8489
law 8530
subst 8529 151 6210 6968 8531
subst 8492 8493 8483 8527 8532
* 130 28
+ 149 6081
= 8534 8535
* 367 11
+ 6083 5742
= 8537 8538
all 8539
spec 77 115 897
spec 8540 8 8541
spec 8536 6234 8542
subst 8482 8489 8483 8533 8543
subst 8482 8483 8457 8487 8544
refl 8479
law 8546
subst 8481 8473 8457 8545 8547
+ 0 8476
= 8477 8549
= 8475 0
* 54 6234
+ 6043 8552
+ 5105 7014
= 8554 0
+ 8 8552
+ 20 7014
= 8557 28
spec 59 6234 897
refl 8556
law 8560
subst 8558 8552 6234 8559 8561
+ 0 7014
= 8554 8563
refl 8553
law 8565
subst 8564 6043 8 7028 8566
subst 8555 8556 8462 8562 8567
spec 7035 6234 7041
subst 8551 8553 8462 8568 8569
refl 8474
law 8571
subst 8550 8472 8462 8570 8572
subst 8478 8479 8466 8548 8573
spec 7136 8462 7137
subst 8465 8474 8466 8574 8575
subst 8465 8466 8459 8471 8576
* 6379 8449
* 5727 8451
= 8579 7134
= 8451 0
* 8175 8
* 6379 20
= 8583 0
+ 6043 72
+ 5105 351
= 8586 0
+ 8 72
+ 20 351
= 8589 28
refl 8588
law 8591
subst 8590 72 6234 7852 8592
= 8586 7976
refl 8585
law 8595
subst 8594 6043 8 7028 8596
subst 8587 8588 8462 8593 8597
= 7115 7118
spec 5749 20 5750
spec 8599 8 8600
subst 8584 8585 8462 8598 8601
= 8451 7579
= 286 0
spec 3265 54 3266
= 0 6587
= 6587 0
= 6591 196
add0 20
law 8609
refl 8198
law 8611
subst 8608 1712 20 8610 8612
addS 20 1
law 8614
subst 8607 8198 171 8613 8615
refl 8193
law 8617
subst 8606 8193 171 8616 8618
subst 8604 8193 8175 8605 8619
refl 8449
law 8621
subst 8603 171 8175 8620 8622
subst 8581 8582 8462 8602 8623
refl 8578
law 8625
subst 8580 8449 8462 8624 8626
* 0 8451
= 8452 8628
subst 8629 286 6379 6604 8455
subst 8461 8578 8463 8627 8630
subst 8461 8463 8459 8577 8631
subst 8460 8450 8459 8632 8455
+ 8 6210
* 8175 8634
+ 20 6235
* 6379 8636
= 8637 0
+ 6234 7951
+ 8634 8639
+ 6212 8050
+ 8636 8641
= 8642 0
+ 6210 8639
+ 8 8644
+ 6235 8641
+ 20 8646
= 8647 28
= 8646 0
+ 6234 8483
+ 6235 8050
+ 6212 8651
= 8652 7643
refl 8650
law 8654
subst 8653 8483 8457 8487 8655
+ 6235 7643
+ 6212 7611
= 8657 8658
+ 6350 11
+ 6350 0
+ 8 8661
= 8660 8662
all 8663
spec 37 6210 897
spec 8664 6234 8665
spec 8659 7951 8666
subst 8649 8650 8458 8656 8667
refl 8645
law 8669
subst 8648 8644 8458 8668 8670
+ 8636 0
+ 20 7611
= 8672 8673
spec 2577 6210 2578
spec 8674 8639 8675
subst 8643 8645 8459 8671 8676
* 54 8634
* 20 8634
+ 8678 8679
* 54 8636
* 115 8636
+ 8681 8682
= 8683 0
+ 8634 8679
+ 8636 8682
= 8686 8672
= 8682 0
+ 72 8086
* 115 6235
+ 351 8690
= 8691 0
+ 6234 8086
+ 6212 8690
= 8694 7643
= 8690 0
* 6234 115
spec 7717 115 7718
* 351 130
= 8699 6073
refl 8096
law 8701
subst 8700 72 6234 7852 8702
= 0 8699
spec 7994 115 7995
subst 8704 8096 8086 8705 8702
subst 8696 8096 8697 8703 8706
subst 8696 8697 7951 8698 8707
refl 8693
law 8709
subst 8695 8086 7951 8708 8710
+ 0 8690
= 8691 8712
refl 8689
law 8714
subst 8713 72 6234 7852 8715
subst 8692 8693 8639 8711 8716
* 115 28
+ 351 241
= 8718 8719
spec 6438 8 6439
spec 8720 6210 8721
subst 8688 8689 8639 8717 8722
refl 8685
law 8724
subst 8687 8679 8639 8723 8725
+ 0 8682
= 8683 8727
= 8681 0
+ 6043 7754
* 54 6235
+ 5105 8731
= 8732 0
+ 8 7754
+ 20 8731
= 8735 28
spec 59 6210 897
refl 8734
law 8738
subst 8736 7754 6210 8737 8739
+ 0 8731
= 8732 8741
refl 8730
law 8743
subst 8742 6043 8 7028 8744
subst 8733 8734 8634 8740 8745
spec 7035 6210 7041
subst 8729 8730 8634 8746 8747
refl 8680
law 8749
subst 8728 8678 8634 8748 8750
subst 8684 8685 8640 8726 8751
spec 8599 8634 8600
subst 8638 8680 8640 8752 8753
subst 8638 8640 8459 8677 8754
* 8175 8302
* 6379 8293
= 8757 7115
= 8293 0
* 6379 8
* 5727 20
= 8761 0
+ 6043 151
+ 5105 149
= 8764 0
+ 8 151
+ 20 149
= 8767 28
refl 8766
law 8769
subst 8768 151 6210 6968 8770
+ 0 149
= 8764 8772
refl 8763
law 8774
subst 8773 6043 8 7028 8775
subst 8765 8766 8634 8771 8776
spec 7136 8 7137
subst 8762 8763 8634 8777 8778
= 8293 7579
refl 8302
law 8781
subst 8780 286 6379 6604 8782
subst 8759 8760 8634 8779 8783
refl 8756
law 8785
subst 8758 8302 8634 8784 8786
* 0 8293
= 8446 8788
refl 8440
law 8790
subst 8789 171 8175 8620 8791
subst 8448 8756 8635 8787 8792
subst 8448 8635 8459 8755 8793
subst 8448 8459 8450 8633 8794
subst 8448 8450 3330 8456 8795
subst 8447 8440 3330 8796 8791
* 750 0
= 8798 8320
= 0 8443
= 8443 0
* 515 286
* 8802 3330
* 522 564
* 8804 750
* 0 750
= 8805 8806
* 522 0
= 8808 8377
spec 69 515 897
spec 8809 286 8810
refl 8803
law 8812
subst 8807 8802 3330 8811 8813
= 0 8805
* 8804 0
* 522 574
= 8816 8817
* 693 8
* 8819 0
* 693 62
= 8820 8821
all 8822
spec 89 515 897
spec 8823 286 8824
spec 8818 3330 8825
subst 8815 8803 8441 8826 8813
subst 8801 8803 8262 8814 8827
refl 8441
law 8829
subst 8800 8441 8262 8828 8830
refl 8263
law 8832
subst 8799 8262 8441 8831 8833
subst 8445 3330 8440 8797 8834
* 8293 0
* 3705 8836
* 8446 8808
= 8837 8838
* 5206 62
* 693 0
* 571 8841
= 8840 8842
all 8843
* 4334 62
* 2906 73
= 8845 8846
all 8847
all 8848
spec 357 171 897
spec 8849 515 8850
spec 8844 8302 8851
spec 8839 8303 8852
subst 8439 8442 8263 8835 8853
refl 8324
law 8855
subst 8438 8324 8263 8854 8856
refl 8318
law 8858
subst 8437 8263 8324 8857 8859
subst 8323 8326 8309 8435 8860
+ 8315 0
= 8316 8862
refl 8314
law 8864
subst 8863 8261 8264 897 8865
subst 8317 8318 8309 8861 8866
+ 8295 0
* 751 8868
+ 8315 8413
= 8869 8870
* 934 11
+ 8284 8419
= 8872 8873
all 8874
spec 77 3331 897
spec 8875 8304 8876
spec 8871 0 8877
subst 8312 8314 8309 8867 8878
mp 8310 8311 8879
intro 8880
mp 8301 8306 8881
intro 8882
mp 8292 897 8883
intro 8884
gen 8885
mp 8267 8283 8886
intro 8887
dne 8888
mp 8260 897 8889
intro 8890
gen 8891
mp 8154 8251 8892
intro 8893
dne 8894
mp 8151 897 8895
intro 8896
gen 8897
mp 381 897 8898
intro 8899
dne 8900
intro 8901
intro 8902
intro 8903
intro 8904
gen 8905
gen 8906
gen 8907
gen 8908
mp 404 8141 8909
intro 8910
* 6205 72
= 8912 0
* 115 86
* 115 72
* 130 8915
= 8916 0
* 115 6540
* 149 151
= 0 8919
spec 8518 73 8519
refl 353
law 8922
subst 8920 353 8918 8921 8923
= 8916 6081
= 8915 0
* 20 151
= 0 8927
= 8927 0
= 8927 73
refl 6540
law 8931
subst 8930 73 7579 7703 8932
subst 8929 8084 7947 8105 8933
subst 8928 6540 7947 8934 8932
* 20 67
= 8488 0
* 0 72
= 8497 62
refl 8938
law 8940
subst 8939 72 6234 7852 8941
* 7579 8
spec 7695 8 7696
* 73 8
= 8509 7579
refl 8945
law 8947
subst 8946 73 7579 7703 8948
= 0 8509
spec 7678 8 7708
subst 8950 8945 8936 8951 8948
subst 8937 8945 8943 8949 8952
subst 8937 8943 8938 8944 8953
subst 8937 8938 7947 8942 8954
= 8915 241
refl 86
law 8957
subst 8956 62 67 7671 8958
subst 8926 8936 7947 8955 8959
subst 8926 7947 6540 8935 8960
refl 8914
law 8962
subst 8925 86 6540 8961 8963
subst 8917 8918 353 8924 8964
spec 6942 62 6945
subst 8913 8914 353 8965 8966
gen 8967
gen 8968
gen 8969
gen 8970
mp 358 8911 8971
intro 8972
spec 340 0 897
mp 232 8974 897
* 171 0
* 20 7576
s 8977
= 8976 8978
imp 8979 92
all 8980
imp 8981 92
s 62
* 9 8983
= 8984 344
spec 8980 8983 897
s 67
* 196 8987
* 0 0
* 0 8989
s 8990
= 8988 8991
subst 902 8 196 897 1708
s 9
* 9 8
s 8995
* 8994 8996
= 8997 0
+ 8989 8990
+ 8989 8999
+ 8989 9000
+ 0 9001
+ 0 9002
+ 0 9003
+ 54 9004
+ 54 9005
* 196 196
* 196 9007
s 9008
* 9 9
* 9 9010
s 9011
= 0 9012
= 9012 0
+ 9005 54
+ 342 343
+ 342 9016
+ 342 9017
+ 8 9018
+ 8 9019
+ 8 9020
+ 54 9021
+ 9022 54
= 9023 0
+ 9004 54
+ 54 9025
+ 9021 54
+ 54 9027
= 9028 219
= 9027 0
+ 54 9003
+ 0 9031
spec 7071 9003 7073
+ 9003 54
+ 0 9034
+ 9020 54
+ 8 9036
= 9037 11
= 9036 0
+ 54 9002
+ 0 9040
spec 7071 9002 7073
+ 9002 54
+ 0 9043
+ 9019 54
+ 8 9045
= 9046 11
= 9045 0
+ 54 9001
+ 0 9049
spec 7071 9001 7073
+ 9001 54
+ 0 9052
+ 9018 54
+ 8 9054
= 9055 11
= 9054 0
+ 54 9000
+ 8989 9058
+ 342 219
+ 342 0
+ 54 9061
= 9060 9062
+ 7576 11
+ 7576 0
+ 8 9065
= 9064 9066
all 9067
spec 37 8989 897
spec 9068 54 9069
spec 9063 9000 9070
+ 9000 54
+ 8989 9072
+ 9017 54
+ 342 9074
= 9075 9061
= 9074 0
+ 54 8999
+ 8989 9078
spec 9063 8999 9070
+ 8999 54
+ 8989 9081
+ 9016 54
+ 342 9083
= 9084 9061
= 9083 0
+ 54 8990
+ 8989 9087
spec 9063 8990 9070
+ 8990 54
+ 8989 9090
+ 343 54
+ 342 9092
= 9093 9061
+ 343 0
+ 0 343
= 9095 9096
spec 18 8990 897
spec 9097 54 9098
refl 9091
law 9100
subst 9094 9090 9087 9099 9101
+ 9016 0
+ 342 9095
= 9103 9104
+ 7576 8
+ 9106 0
= 9107 9064
all 9108
spec 26 8989 897
spec 9109 8990 9110
spec 9105 54 9111
subst 9086 9091 9088 9102 9112
subst 9086 9088 9078 9089 9113
refl 9082
law 9115
subst 9085 9081 9078 9114 9116
+ 9017 0
+ 342 9103
= 9118 9119
spec 9109 8999 9110
spec 9120 54 9121
subst 9077 9082 9079 9117 9122
subst 9077 9079 9058 9080 9123
refl 9073
law 9125
subst 9076 9072 9058 9124 9126
+ 9018 0
+ 342 9118
= 9128 9129
spec 9109 9000 9110
spec 9130 54 9131
subst 9057 9073 9059 9127 9132
subst 9057 9059 9049 9071 9133
refl 9053
law 9135
subst 9056 9052 9049 9134 9136
+ 9019 0
+ 8 9128
= 9138 9139
spec 25 9001 5528
spec 9140 54 9141
subst 9048 9053 9050 9137 9142
subst 9048 9050 9040 9051 9143
refl 9044
law 9145
subst 9047 9043 9040 9144 9146
+ 9020 0
+ 8 9138
= 9148 9149
spec 25 9002 5528
spec 9150 54 9151
subst 9039 9044 9041 9147 9152
subst 9039 9041 9031 9042 9153
refl 9035
law 9155
subst 9038 9034 9031 9154 9156
+ 9021 0
+ 8 9148
= 9158 9159
spec 25 9003 5528
spec 9160 54 9161
subst 9030 9035 9032 9157 9162
subst 9030 9032 9005 9033 9163
refl 9026
law 9165
subst 9029 9025 9005 9164 9166
+ 9022 0
+ 54 9158
= 9168 9169
spec 7626 9004 7627
spec 9170 54 9171
subst 9024 9026 9006 9167 9172
s 9005
= 0 9023
+ 9005 1
s 9176
+ 9022 1
s 9178
= 9179 196
add0 9005
law 9181
refl 9177
law 9183
subst 9180 9176 9005 9182 9184
addS 9005 1
law 9186
subst 9024 9177 9174 9185 9187
refl 9015
law 9189
subst 9175 9015 9174 9188 9190
= 9012 196
= 9011 0
+ 0 8989
+ 0 9194
+ 54 9195
* 219 9196
+ 8 342
+ 8 9198
+ 54 9199
* 5745 9200
= 9201 0
+ 0 9000
+ 9196 9203
+ 8 9017
+ 9200 9205
= 9206 0
+ 9195 9203
+ 54 9208
+ 9199 9205
+ 54 9210
= 9211 219
= 9210 0
+ 9194 9203
+ 0 9214
+ 9198 9205
+ 8 9216
= 9217 11
= 9216 0
+ 8989 9203
+ 0 9220
+ 342 9205
+ 8 9222
= 9223 11
+ 342 11
+ 8 9061
= 9225 9226
spec 9068 0 9069
spec 9227 9000 9228
refl 9221
law 9230
subst 9224 9220 9002 9229 9231
+ 9198 0
= 9233 9226
spec 25 8989 5528
spec 9234 9203 9235
subst 9219 9221 9003 9232 9236
refl 9215
law 9238
subst 9218 9214 9003 9237 9239
+ 9199 0
+ 8 9233
= 9241 9242
spec 25 9194 5528
spec 9243 9203 9244
subst 9213 9215 9004 9240 9245
refl 9209
law 9247
subst 9212 9208 9004 9246 9248
+ 9200 0
+ 54 9241
= 9250 9251
spec 7626 9195 7627
spec 9252 9203 9253
subst 9207 9209 9005 9249 9254
* 54 9196
* 0 9196
+ 9256 9257
* 54 9200
* 8 9200
+ 9259 9260
= 9261 0
+ 9196 9257
+ 9200 9260
= 9264 9250
= 9260 0
* 0 9195
+ 55 9267
* 8 9199
+ 5578 9269
= 9270 0
+ 0 9267
+ 8 9269
= 9273 11
= 9269 0
* 0 9194
+ 8989 9276
* 8 9198
+ 342 9278
= 9279 9061
* 8 11
+ 342 62
= 9281 9282
spec 76 0 5632
spec 9283 8989 9284
refl 9277
law 9286
subst 9280 9276 8999 9285 9287
spec 9283 9194 9284
subst 9275 9277 9000 9288 9289
refl 9272
law 9291
subst 9274 9267 9000 9290 9292
+ 0 9269
= 9270 9294
refl 9268
law 9296
subst 9295 55 0 5640 9297
subst 9271 9272 9203 9293 9298
spec 5647 9195 5648
subst 9266 9268 9203 9299 9300
refl 9263
law 9302
subst 9265 9257 9203 9301 9303
+ 0 9260
= 9261 9305
= 9259 0
* 54 9195
+ 7751 9308
* 54 9199
+ 7751 9310
= 9311 0
+ 54 9308
+ 54 9310
= 9314 219
= 9310 0
* 54 9194
+ 58 9317
* 54 9198
+ 6043 9319
= 9320 0
+ 0 9317
+ 8 9319
= 9323 11
= 9319 0
* 54 8989
+ 58 9326
* 54 342
+ 6043 9328
= 9329 0
+ 0 9326
+ 8 9328
= 9332 11
spec 59 8989 897
refl 9331
law 9335
subst 9333 9326 8989 9334 9336
+ 0 9328
= 9329 9338
refl 9327
law 9340
subst 9339 58 0 6140 9341
subst 9330 9331 9194 9337 9342
spec 7039 0 7040
spec 7038 8989 9344
subst 9325 9327 9194 9343 9345
refl 9322
law 9347
subst 9324 9317 9194 9346 9348
+ 0 9319
= 9320 9350
refl 9318
law 9352
subst 9351 58 0 6140 9353
subst 9321 9322 9195 9349 9354
spec 7038 9194 9344
subst 9316 9318 9195 9355 9356
refl 9313
law 9358
subst 9315 9308 9195 9357 9359
+ 0 9310
= 9311 9361
refl 9309
law 9363
subst 9362 7751 54 7766 9364
subst 9312 9313 9196 9360 9365
spec 7773 9195 7774
subst 9307 9309 9196 9366 9367
refl 9258
law 9369
subst 9306 9256 9196 9368 9370
subst 9262 9263 9204 9304 9371
spec 5749 0 5750
spec 5748 9196 9373
subst 9202 9258 9204 9372 9374
subst 9202 9204 9005 9255 9375
* 219 9007
* 5745 9010
= 9378 5746
= 9010 0
* 219 219
* 5745 5745
= 9382 0
+ 219 9194
spec 7625 9194 8218
* 0 219
+ 7771 9386
* 54 5745
* 8 5745
+ 9388 9389
= 9390 0
+ 219 9386
+ 5745 9389
= 9393 7624
= 9389 0
+ 55 8989
+ 5578 342
+ 0 342
= 9397 9398
refl 9396
law 9400
subst 9399 55 0 5640 9401
spec 5647 0 5648
subst 9395 9396 9194 9402 9403
refl 9392
law 9405
subst 9394 9386 9194 9404 9406
+ 0 9389
= 9390 9408
= 9388 0
+ 7751 6043
= 9411 0
+ 54 58
+ 54 6043
= 9414 219
refl 9413
law 9416
subst 9415 58 0 6140 9417
+ 0 6043
= 9411 9419
refl 7772
law 9421
subst 9420 7751 54 7766 9422
subst 9412 9413 219 9418 9423
spec 7773 0 7774
subst 9410 7772 219 9424 9425
refl 9387
law 9427
subst 9409 7771 219 9426 9428
subst 9391 9392 9384 9407 9429
spec 5748 219 9373
subst 9383 9387 9384 9430 9431
subst 9383 9384 9196 9385 9432
* 219 196
* 5745 9
= 9435 5746
refl 9434
law 9437
subst 9436 196 219 8240 9438
* 0 9
= 9010 9440
refl 9007
law 9442
subst 9441 196 219 8240 9443
subst 9380 9434 9381 9439 9444
subst 9380 9381 9196 9433 9445
refl 9377
law 9447
subst 9379 9007 9196 9446 9448
* 0 9010
= 9011 9450
refl 9008
law 9452
subst 9451 196 219 8240 9453
subst 9193 9377 9197 9449 9454
subst 9193 9197 9005 9376 9455
refl 9009
law 9457
subst 9192 9008 9005 9456 9458
subst 9014 9174 9015 9191 9459
subst 9014 9015 9006 9173 9460
subst 9013 9009 9006 9461 9458
+ 54 219
+ 54 9194
* 9463 9464
+ 54 5745
+ 54 9198
* 9466 9467
= 9468 0
+ 0 9203
+ 54 9470
+ 9464 9471
+ 8 9205
+ 54 9473
+ 9467 9474
= 9475 0
+ 9194 9471
+ 54 9477
+ 9198 9474
+ 54 9479
= 9480 219
= 9479 0
+ 8989 9471
+ 0 9483
+ 342 9474
+ 8 9485
= 9486 11
= 9485 0
+ 8989 9470
+ 54 9489
+ 342 9473
+ 54 9491
= 9492 219
= 9491 0
spec 9227 9203 9228
subst 9494 9221 9003 9232 9495
refl 9490
law 9497
subst 9493 9489 9003 9496 9498
spec 9063 9470 9070
subst 9488 9490 9031 9499 9500
refl 9484
law 9502
subst 9487 9483 9031 9501 9503
spec 9234 9471 9235
subst 9482 9484 9032 9504 9505
subst 9482 9032 9005 9033 9506
refl 9478
law 9508
subst 9481 9477 9005 9507 9509
+ 9467 0
+ 54 9233
= 9511 9512
spec 7626 9194 7627
spec 9513 9471 9514
subst 9476 9478 9006 9510 9515
* 54 9464
* 219 9464
+ 9517 9518
* 54 9467
* 5745 9467
+ 9520 9521
= 9522 0
+ 9464 9518
+ 9467 9521
= 9525 9511
= 9521 0
+ 0 8999
+ 9464 9528
+ 8 9016
+ 9467 9530
= 9531 0
+ 9194 9528
+ 54 9533
+ 9198 9530
+ 54 9535
= 9536 219
= 9535 0
+ 8989 9528
+ 0 9539
+ 342 9530
+ 8 9541
= 9542 11
spec 9227 8999 9228
refl 9540
law 9545
subst 9543 9539 9203 9544 9546
spec 9234 9528 9235
subst 9538 9540 9470 9547 9548
refl 9534
law 9550
subst 9537 9533 9470 9549 9551
spec 9513 9528 9514
subst 9532 9534 9471 9552 9553
* 0 9464
+ 9517 9555
* 8 9467
+ 9520 9557
= 9558 0
+ 9464 9555
+ 9467 9557
= 9561 9511
= 9557 0
+ 55 9276
+ 5578 9278
= 9565 0
+ 0 9276
+ 8 9278
= 9568 11
refl 9567
law 9570
subst 9569 9276 8999 9285 9571
+ 0 9278
= 9565 9573
refl 9564
law 9575
subst 9574 55 0 5640 9576
subst 9566 9567 9528 9572 9577
spec 5647 9194 5648
subst 9563 9564 9528 9578 9579
refl 9560
law 9581
subst 9562 9555 9528 9580 9582
+ 0 9557
= 9558 9584
= 9520 0
+ 7751 9317
+ 7751 9319
= 9588 0
+ 54 9317
+ 54 9319
= 9591 219
refl 9590
law 9593
subst 9592 9317 9194 9346 9594
= 9588 9350
refl 9587
law 9597
subst 9596 7751 54 7766 9598
subst 9589 9590 9464 9595 9599
spec 7773 9194 7774
subst 9586 9587 9464 9600 9601
refl 9556
law 9603
subst 9585 9517 9464 9602 9604
subst 9559 9560 9529 9583 9605
spec 5748 9464 9373
subst 9527 9556 9529 9606 9607
subst 9527 9529 9471 9554 9608
refl 9524
law 9610
subst 9526 9518 9471 9609 9611
+ 0 9521
= 9522 9613
refl 9519
law 9615
subst 9614 9517 9464 9602 9616
subst 9523 9524 9472 9612 9617
* 9466 0
+ 58 5746
= 9619 9620
spec 5749 219 5750
spec 9621 9464 9622
subst 9469 9519 9472 9618 9623
subst 9469 9472 9006 9516 9624
* 196 0
s 9626
* 9463 9627
* 9466 8996
= 9629 9619
= 8996 0
+ 9194 54
+ 9198 54
= 9633 0
+ 54 8989
+ 0 9635
spec 7071 8989 7073
+ 8989 54
+ 0 9638
+ 342 54
+ 8 9640
= 9641 11
= 9061 9398
spec 18 8989 897
spec 9643 54 9644
refl 9639
law 9646
subst 9642 9638 9635 9645 9647
spec 9234 54 9235
subst 9634 9639 9636 9648 9649
subst 9634 9636 9464 9637 9650
s 9194
= 0 9633
+ 9194 1
s 9654
+ 9198 1
s 9656
= 9657 196
add0 9194
law 9659
refl 9655
law 9661
subst 9658 9654 9194 9660 9662
addS 9194 1
law 9664
subst 9634 9655 9652 9663 9665
refl 9632
law 9667
subst 9653 9632 9652 9666 9668
= 8996 196
= 8995 0
* 219 0
* 5745 8
= 9673 0
+ 58 8989
+ 6043 342
= 9676 9398
refl 9675
law 9678
subst 9677 58 0 6140 9679
spec 5748 0 9373
subst 9674 9675 9194 9680 9681
= 8995 67
refl 9626
law 9684
subst 9683 196 219 8240 9685
subst 9671 9672 9194 9682 9686
refl 9627
law 9688
subst 9670 9626 9194 9687 9689
subst 9631 9652 9632 9669 9690
subst 9631 9632 9464 9651 9691
refl 9628
law 9693
subst 9630 9627 9464 9692 9694
* 0 8996
= 8997 9696
s 196
= 8994 0
+ 219 54
+ 5745 54
= 9701 0
+ 54 8222
+ 54 8191
= 9704 219
refl 9703
law 9706
subst 9705 8222 219 8224 9707
spec 7625 54 8218
subst 9702 9703 9463 9708 9709
s 219
= 0 9701
+ 219 1
s 9713
+ 5745 1
s 9715
= 9716 196
add0 219
law 9718
refl 9714
law 9720
subst 9717 9713 219 9719 9721
addS 219 1
law 9723
subst 9702 9714 9711 9722 9724
refl 9700
law 9726
subst 9712 9700 9711 9725 9727
= 8994 196
refl 9698
law 9730
subst 9729 196 219 8240 9731
subst 9699 9711 9700 9728 9732
subst 9699 9700 9463 9710 9733
* 9698 9627
refl 9735
law 9736
subst 9697 9698 9463 9734 9737
subst 8998 9628 9465 9695 9738
subst 8998 9465 9006 9625 9739
subst 8998 9006 9009 9462 9740
subst 8992 196 8 8993 9741
mp 8985 8986 9742
intro 9743
mp 8982 897 9744
intro 9745
gen 9746
mp 199 8975 9747
intro 9748
dne 9749
intro 9750
gen 9751
mp 350 8973 9752
intro 9753
spec 201 0 897
= 1 0
imp 9756 92
imp 232 9757
spec 192 1 897
spec 9758 0 9759
mp 232 9760 897
subst 1867 0 1 897 1940
mp 9756 9761 9762
intro 9763
mp 195 9755 9764
intro 9765
gen 9766
mp 341 9754 9767
intro 9768
imp 319 92
all 9770
= 4143 20
imp 9772 92
all 9773
imp 9774 92
imp 9775 92
imp 619 9776
imp 9777 92
imp 9778 92
all 9779
imp 9780 92
* 196 8
spec 303 9782 897
spec 9781 20 9783
imp 627 92
all 9785
imp 9786 92
spec 9785 0 897
imp 4150 627
* 384 0
+ 9790 8
= 9791 515
imp 9792 92
all 9793
imp 9794 92
imp 9795 92
imp 3110 9796
imp 9797 92
imp 9798 3518
all 9799
= 312 522
imp 9801 92
all 9802
imp 9803 92
imp 9804 92
imp 310 9805
imp 9806 92
= 522 321
imp 9808 92
all 9809
imp 9810 92
imp 9811 92
imp 310 9812
imp 9813 92
imp 9807 9814
all 9815
all 9816
spec 332 115 897
spec 9817 20 9818
spec 9800 8 9819
spec 9789 0 9820
mp 319 9821 897
mp 328 9788 9822
intro 9823
mp 9787 897 9824
intro 9825
gen 9826
mp 9771 9784 9827
intro 9828
dne 9829
gen 9830
gen 9831
gen 9832
mp 339 9769 9833
intro 9834
mp 318 897 4273
intro 9836
dne 9837
mp 310 897 9838
mp 316 897 897
intro 9840
intro 9841
mp 318 897 9842
intro 9843
dne 9844
spec 467 0 897
= 0 4286
subst 9847 312 130 897 4297
subst 1863 312 321 4298 9848
mp 322 9846 9849
intro 9850
mp 469 897 9851
intro 9852
gen 9853
mp 315 9845 9854
intro 9855
dne 9856
mp 325 9839 9857
intro 9858
intro 9859
gen 9860
gen 9861
gen 9862
gen 9863
mp 333 9835 9864
intro 9865
= 292 171
imp 9867 92
all 9868
imp 9869 92
imp 9870 92
imp 290 9871
imp 9872 92
imp 9873 92
all 9874
imp 9875 92
imp 302 9876
all 9877
= 10 171
imp 9879 92
all 9880
imp 9881 92
+ 8976 8
= 9883 1
imp 9884 92
all 9885
imp 9886 92
imp 9887 92
imp 9882 9888
imp 9889 92
imp 9890 92
all 9891
imp 9892 92
ind 302
+ 61 1
= 9895 1
imp 9896 92
all 9897
imp 9898 92
imp 9899 92
imp 223 9900
imp 9901 92
spec 9891 1 897
mp 223 897 8156
* 196 1
+ 9905 1
= 9906 1
spec 9897 1 897
* 9 1
+ 9909 1
= 9910 0
mul0 196
law 9912
add0 9905
law 9914
subst 9911 9905 1 9913 9915
mp 9907 9908 9916
intro 9917
mp 9899 9904 9918
intro 9919
mp 9902 9903 9920
intro 9921
mp 9893 9894 9922
+ 574 8
= 9924 286
imp 9925 92
all 9926
imp 9927 92
imp 9928 92
imp 7240 9929
imp 9930 92
imp 9931 92
all 9932
imp 9933 92
mp 296 897 897
intro 9935
intro 9936
mp 298 897 9937
intro 9938
dne 9939
+ 4338 8
= 9941 564
imp 9942 92
all 9943
imp 9944 92
imp 9945 92
imp 7335 9946
imp 9947 92
imp 9948 92
all 9949
imp 9950 92
= 9 286
imp 9952 92
s 171
+ 9954 0
= 9955 564
imp 9956 92
all 9957
imp 9958 92
+ 574 171
= 9960 286
imp 9961 92
all 9962
imp 9963 92
imp 9964 92
imp 9959 9965
imp 9966 92
spec 9949 9 897
imp 8190 92
+ 1791 0
= 9970 8
imp 9971 92
all 9972
imp 9973 92
imp 9969 9974
imp 3543 9975
spec 213 9 897
spec 9976 286 9977
mp 3486 9978 897
mp 9953 9979 897
mp 9959 897 9980
+ 291 9
= 9982 171
spec 9962 0 897
+ 571 171
= 9985 0
s 292
s 4320
= 9988 196
refl 9987
law 9990
subst 9989 292 20 897 9991
addS 291 8
law 9993
subst 9986 9987 171 9992 9994
mp 9983 9984 9995
intro 9996
mp 9964 9981 9997
intro 9998
mp 9967 9968 9999
intro 10000
mp 9951 897 10001
intro 10002
+ 574 1
= 10004 286
imp 10005 92
all 10006
imp 10007 92
imp 10008 92
imp 5094 10009
imp 10010 92
spec 9949 1 897
spec 223 115 897
mp 5094 897 10013
* 286 196
+ 10015 1
= 10016 171
spec 10006 196 897
+ 4766 1
= 10019 0
+ 291 286
= 4606 0
+ 67 0
+ 67 171
= 10023 10024
= 0 564
= 0 171
refl 9
law 10028
subst 10027 9 286 897 10029
refl 286
law 10031
subst 10026 286 9 10030 10032
+ 61 9
refl 10034
law 10035
subst 10025 9 286 10033 10036
subst 10022 9982 171 9995 10037
mulS 286 0
law 10039
add0 10015
law 10041
subst 10020 10015 10021 10040 10042
subst 10020 10021 171 10038 10043
mp 10017 10018 10044
intro 10045
mp 10008 10014 10046
intro 10047
mp 10011 10012 10048
intro 10049
mp 9951 897 10050
intro 10051
mp 9953 10003 10052
intro 10053
dne 10054
mp 9951 897 10055
intro 10056
gen 10057
mp 295 9940 10058
intro 10059
dne 10060
intro 10061
mp 298 897 4495
intro 10063
dne 10064
mp 290 10062 10065
mp 9934 897 10066
intro 10067
gen 10068
mp 301 897 10069
intro 10070
dne 10071
intro 10072
gen 10073
mp 9878 9923 10074
gen 10075
mp 304 9866 10076
intro 10077
= 11 286
imp 10079 92
all 10080
imp 10081 92
imp 10082 271
imp 232 10083
all 10084
imp 10085 275
imp 10086 92
imp 10087 92
imp 232 10088
imp 10089 92
imp 10090 92
all 10091
imp 10092 92
imp 283 10093
all 10094
= 11 1
imp 10096 92
all 10097
imp 10098 92
imp 10099 271
imp 232 10100
all 10101
imp 10102 203
imp 10103 92
imp 10104 92
imp 232 10105
imp 10106 92
imp 10107 92
all 10108
imp 10109 92
ind 283
= 62 171
imp 10112 92
all 10113
imp 10114 92
imp 10099 10115
imp 232 10116
all 10117
imp 105 92
imp 10118 10119
imp 10120 92
imp 10121 92
imp 223 10122
imp 10123 92
spec 10108 196 897
= 219 1
imp 10126 92
all 10127
imp 10128 92
spec 184 1 897
imp 111 232
imp 228 10131
all 10132
spec 128 54 897
spec 10133 0 10134
spec 10132 1 10135
mp 232 10136 897
mp 10099 10137 897
mp 10129 10130 10138
intro 10139
dne 10140
intro 10141
intro 10142
gen 10143
mp 10118 897 10144
mp 105 10145 4125
intro 10146
mp 10121 9904 10147
intro 10148
mp 10124 10125 10149
intro 10150
mp 10110 10111 10151
= 11 564
imp 10153 92
all 10154
imp 10155 92
imp 10156 271
imp 232 10157
all 10158
imp 638 92
imp 10159 10160
imp 10161 92
imp 10162 92
imp 232 10163
imp 10164 92
imp 10165 92
all 10166
imp 10167 92
* 8 171
= 219 10169
imp 10170 92
all 10171
imp 10172 92
* 20 286
= 62 10174
imp 10175 92
all 10176
imp 10177 92
imp 10082 10178
imp 232 10179
all 10180
= 116 10169
imp 10182 92
all 10183
imp 10184 92
imp 10185 92
imp 10181 10186
imp 10187 92
imp 10188 92
imp 10173 10189
imp 10190 92
spec 10166 9440 897
= 219 171
imp 10193 92
all 10194
imp 10195 92
spec 239 0 897
spec 238 9 10197
mp 232 10198 897
spec 223 8 897
mp 10196 10199 10200
mp 10173 897 10201
imp 10027 92
= 73 115
imp 10204 92
all 10205
imp 10206 92
= 73 151
imp 10208 92
all 10209
imp 10210 92
imp 10207 10211
spec 252 0 897
spec 251 8 10213
spec 10212 171 10214
imp 366 419
imp 232 10216
spec 10217 0 897
mp 232 10218 897
spec 254 20 7454
spec 212 171 4873
mp 10082 10221 897
mp 10203 10222 897
mp 290 10220 10223
mp 267 10219 10224
mp 271 10215 10225
mp 10178 897 10226
intro 10227
= 67 10169
spec 10176 8 897
= 7579 10174
subst 1867 0 171 897 1940
* 0 286
= 291 10233
spec 69 171 897
spec 10234 8 10235
subst 10231 171 0 10232 10236
mp 10229 10230 10237
intro 10238
mp 10178 897 10239
intro 10240
mp 10203 10228 10241
intro 10242
dne 10243
intro 10244
intro 10245
gen 10246
mp 10181 897 10247
= 11 10169
imp 10249 92
all 10250
imp 10251 92
spec 3257 0 3258
spec 5038 9440 10253
mp 124 10254 897
spec 262 0 897
spec 261 9 10256
mp 10196 10257 10200
mp 10252 10255 10258
mp 10185 10248 10259
intro 10260
mp 10188 10202 10261
intro 10262
mp 10191 10192 10263
intro 10264
intro 10265
mp 124 897 897
intro 10267
intro 10268
mp 276 897 10269
intro 10270
dne 10271
mp 124 10266 10272
intro 10273
mp 274 897 897
intro 10275
intro 10276
mp 276 897 10277
intro 10278
dne 10279
mp 274 10274 10280
intro 10281
mp 277 897 897
intro 10283
intro 10284
mp 279 897 10285
intro 10286
dne 10287
mp 277 10282 10288
intro 10289
mp 279 897 3443
intro 10291
dne 10292
mp 232 10290 10293
intro 10294
mp 280 10295 897
mp 10168 897 10296
intro 10297
gen 10298
mp 282 897 10299
intro 10300
dne 10301
intro 10302
gen 10303
mp 10095 10152 10304
gen 10305
mp 285 10078 10306
intro 10307
+ 5581 0
= 10309 72
imp 10310 92
all 10311
imp 10312 92
= 28 5581
imp 10314 92
all 10315
imp 10316 92
= 116 6424
imp 10318 92
all 10319
imp 10320 92
+ 6424 0
= 10322 8
imp 10323 92
all 10324
imp 10325 92
imp 10326 124
imp 10321 10327
spec 5039 5578 5040
spec 10328 62 10329
= 8 5578
spec 4880 5578 4881
= 0 5581
refl 5578
law 10334
subst 10333 5578 8 5604 10335
mp 10331 10332 10336
mp 10317 10330 10337
= 10322 151
imp 10339 92
all 10340
imp 10341 92
imp 232 10342
imp 7266 10343
= 150 6435
imp 10345 92
all 10346
imp 10347 92
imp 111 10348
imp 1778 10349
all 10350
= 1762 115
imp 10352 92
all 10353
imp 10354 92
* 367 20
+ 10356 0
= 10357 151
imp 10358 92
all 10359
imp 10360 92
imp 111 10361
imp 10355 10362
all 10363
all 10364
spec 160 8 897
spec 10365 8 10366
spec 10351 54 10367
spec 10344 0 10368
mp 3478 10369 3480
mp 232 10370 897
mp 10313 10338 10371
intro 10372
gen 10373
gen 10374
mp 263 10308 10375
intro 10376
+ 8193 0
= 10378 8191
imp 10379 92
all 10380
imp 10381 92
= 6302 21
imp 10383 92
all 10384
imp 10385 92
imp 10386 5036
all 10387
spec 169 8 897
spec 10388 0 10389
spec 167 54 10390
= 172 8191
imp 10392 92
all 10393
imp 10394 92
= 10378 171
imp 10396 92
all 10397
imp 10398 92
+ 6587 0
= 10400 286
imp 10401 92
all 10402
imp 10403 92
= 10400 8
imp 10405 92
all 10406
imp 10407 92
imp 3543 10408
imp 10404 10409
+ 5758 0
= 10411 20
imp 10412 92
all 10413
imp 10414 92
= 10411 8
imp 10416 92
all 10417
imp 10418 92
imp 111 10419
imp 10415 10420
all 10421
spec 128 8191 897
spec 10422 9 10423
spec 10410 8222 10424
= 8191 9
imp 8195 10408
spec 113 8191 897
spec 10427 9 10428
subst 10027 9 5745 8211 10029
subst 8195 5745 9 10430 8192
mp 10426 10429 10431
mp 10399 10425 10432
= 10 8191
imp 10434 92
all 10435
imp 10436 92
= 668 171
imp 10438 92
all 10439
imp 10440 92
imp 189 3543
imp 10441 10442
spec 3556 196 3557
spec 10443 8222 10444
mp 176 10445 897
= 196 8222
imp 8221 189
spec 113 196 897
spec 10448 8222 10449
subst 8225 8222 219 8224 8238
subst 8221 219 8222 10451 8240
mp 10447 10450 10452
mp 10437 10446 10453
mp 10395 10433 10454
mp 10382 10391 10455
intro 10456
gen 10457
gen 10458
mp 256 10377 10459
intro 10460
= 6081 351
imp 10462 92
all 10463
imp 10464 92
* 115 67
= 10466 72
spec 10463 67 897
* 130 6234
= 10469 0
* 241 8
* 6435 20
= 10472 7579
refl 10471
law 10474
subst 10473 241 20 897 10475
= 0 10472
spec 6943 0 6944
spec 6470 8 10478
subst 10477 10471 10466 10479 10475
subst 10470 10471 72 10476 10480
mp 10467 10468 10481
intro 10482
mp 10465 897 10483
intro 10484
gen 10485
mp 244 897 10486
intro 10487
dne 10488
intro 10489
gen 10490
gen 10491
gen 10492
mp 253 10461 10493
intro 10494
+ 7751 0
= 10496 72
imp 10497 92
all 10498
imp 10499 92
= 219 7751
imp 10501 92
all 10502
imp 10503 92
= 10496 8
imp 10505 92
all 10506
imp 10507 92
imp 10508 232
imp 10504 10509
spec 10133 7751 10134
spec 10510 62 10511
= 54 7751
= 54 0
imp 10514 232
spec 113 54 897
spec 10515 7751 10516
= 0 7751
refl 7751
law 10519
subst 10518 7751 54 7766 10520
mp 10513 10517 10521
mp 10504 10512 10522
= 10496 151
imp 10524 92
all 10525
imp 10526 92
imp 232 10527
imp 496 10528
= 5106 6435
imp 10530 92
all 10531
imp 10532 92
imp 111 10533
imp 362 10534
all 10535
spec 5121 8 5122
spec 10536 54 10537
spec 10529 0 10538
mp 228 10539 897
mp 232 10540 897
mp 10500 10523 10541
intro 10542
intro 10543
gen 10544
gen 10545
mp 240 10495 10546
intro 10547
imp 100 223
spec 178 1 897
spec 10549 0 10550
mp 100 10551 7222
gen 10552
mp 224 10548 10553
intro 10554
spec 3556 0 3557
spec 7216 8 10556
spec 3920 0 3921
mp 111 10558 897
mp 190 10559 897
mp 189 10557 10560
mp 207 10561 897
mp 3534 3535 10562
intro 10563
dne 10564
intro 10565
intro 10566
gen 10567
gen 10568
mp 218 10555 10569
intro 10570
mp 195 9755 897
= 565 115
imp 10573 92
all 10574
imp 10575 92
spec 10574 0 897
+ 564 8
= 10578 0
= 0 136
refl 138
law 10581
subst 10580 138 20 897 10582
subst 2591 20 138 10583 2700
= 10578 131
+ 54 3264
+ 115 196
+ 130 9
= 0 10588
= 10588 0
+ 115 219
+ 130 5745
= 10592 0
+ 54 116
+ 54 2217
= 10595 219
spec 5973 0 5974
refl 10594
law 10598
subst 10596 116 3264 10597 10599
+ 130 219
+ 54 131
= 10601 10602
spec 5985 54 5986
spec 10603 0 10604
subst 10593 10594 10586 10600 10605
= 10588 131
refl 10587
law 10608
subst 10607 196 219 8240 10609
subst 10590 10591 10586 10606 10610
subst 10589 10587 10586 10611 10609
+ 6379 0
+ 5727 8
= 10614 0
+ 5727 0
= 10616 10602
spec 7626 115 7627
spec 10617 0 10618
subst 10615 10594 10586 10600 10619
= 10578 16
refl 668
law 10622
subst 10621 286 6379 6604 10623
subst 10579 10613 10586 10620 10624
subst 10579 10586 10587 10612 10625
subst 10585 196 8 8993 10626
subst 10579 138 20 10584 10627
mp 7211 10577 10628
intro 10629
mp 10576 897 10630
intro 10631
gen 10632
mp 199 10572 10633
intro 10634
dne 10635
mp 7214 897 10636
intro 10637
= 115 0
= 115 116
subst 1723 1712 20 8610 1726
subst 10640 1 0 9762 10641
subst 10639 28 8 897 10642
mp 40 897 10643
intro 10644
dne 10645
mp 7214 897 10646
intro 10647
mp 195 10638 10648
intro 10649
dne 10650
mp 7214 897 10651
intro 10652
gen 10653
mp 110 897 10654
intro 10655
dne 10656
intro 10657
intro 10658
gen 10659
gen 10660
mp 214 10571 10661
intro 10662
imp 189 92
= 11 171
imp 10665 92
all 10666
imp 10667 92
imp 10664 10668
all 10669
imp 209 10670
all 10671
imp 100 92
imp 10673 10099
all 10674
ind 209
mp 100 897 7222
intro 10677
dne 10678
intro 10679
gen 10680
mp 10675 10676 10681
= 28 286
imp 10683 92
all 10684
imp 10685 92
spec 178 0 897
spec 177 20 10687
imp 10160 366
spec 10689 0 897
= 565 9
imp 10691 92
all 10692
imp 10693 92
imp 638 10694
spec 178 20 897
spec 10695 0 10696
mp 124 10697 897
subst 3553 196 8 8993 10698
mp 7214 897 10699
intro 10700
mp 275 10690 10701
mp 267 10688 10702
subst 10156 196 8 8993 10703
mp 10686 897 10704
intro 10705
gen 10706
mp 199 10572 10707
intro 10708
dne 10709
mp 10668 897 10710
intro 10711
spec 100 9 897
subst 10082 1 0 9762 10713
mp 10668 897 10714
intro 10715
mp 195 10712 10716
intro 10717
dne 10718
intro 10719
gen 10720
intro 10721
gen 10722
mp 10672 10682 10723
mp 210 10663 10724
intro 10725
= 196 1
imp 10727 92
= 9 196
imp 10729 92
all 10730
imp 10731 92
imp 10728 10732
imp 201 10733
all 10734
= 1 1
imp 10736 92
= 1 196
imp 10738 92
all 10739
imp 10740 92
imp 10737 10741
ind 201
refl 1
law 10744
mp 10736 897 10745
intro 10746
dne 10747
intro 10748
mp 10742 10743 10749
= 196 196
spec 10730 0 897
refl 196
law 10753
mp 10751 10752 10754
intro 10755
intro 10756
intro 10757
gen 10758
mp 10735 10750 10759
mp 202 10726 10760
intro 10761
mp 189 10557 897
spec 113 0 897
spec 112 8 10764
subst 902 8 0 897 1708
mp 1867 10765 10766
mp 207 10763 10767
mp 3534 3535 10768
intro 10769
intro 10770
gen 10771
gen 10772
mp 193 10762 10773
intro 10774
nz 0
law 10776
+ 8 196
= 10778 8196
+ 0 9
= 10780 2
= 9 1
imp 10781 10782
+ 0 171
= 10784 16
= 171 8
imp 10785 10786
all 10787
spec 49 196 897
spec 10788 1 10789
spec 10783 8 10790
+ 20 9
= 10792 0
= 0 1712
refl 8196
law 10795
subst 10794 8196 8 8201 10796
subst 8174 8 8196 10797 897
+ 20 5745
= 10799 0
+ 20 219
= 10801 8184
spec 2560 54 2561
spec 10802 0 10803
subst 10800 7070 8171 8182 10804
= 10792 28
refl 10778
law 10807
subst 10806 196 219 8240 10808
subst 10793 7069 8171 10805 10809
subst 10793 8171 10 8216 10810
subst 10793 10 8196 10798 10811
mp 10779 10791 10812
mp 10727 10777 10813
mp 92 897 10814
intro 10815
gen 10816
mp 182 897 10817
intro 10818
dne 10819
intro 10820
gen 10821
mp 185 10775 10822
intro 10823
spec 10439 0 897
+ 286 8
= 10826 196
= 0 138
refl 28
law 10829
subst 10828 28 8 897 10830
subst 902 8 28 10831 1708
= 10826 0
+ 54 45
s 28
= 0 817
= 817 0
+ 45 54
+ 8 115
+ 10839 54
= 10840 0
+ 0 8175
spec 7071 20 7073
+ 0 8193
+ 8 6587
= 10845 11
refl 10844
law 10847
subst 10846 8193 8175 8605 10848
+ 10839 0
= 10850 2558
spec 25 20 5528
spec 10851 54 10852
subst 10841 10844 10842 10849 10853
subst 10841 10842 10834 10843 10854
s 45
= 0 10840
+ 45 1
s 10858
+ 10839 1
s 10860
= 10861 196
add0 45
law 10863
refl 10859
law 10865
subst 10862 10858 45 10864 10866
addS 45 1
law 10868
subst 10841 10859 10856 10867 10869
refl 10838
law 10871
subst 10857 10838 10856 10870 10872
= 817 196
spec 3265 0 3266
refl 10835
law 10876
subst 10874 28 45 10875 10877
subst 10837 10856 10838 10873 10878
subst 10837 10838 10834 10855 10879
subst 10836 10835 10834 10880 10877
+ 6379 8
= 10882 0
+ 54 138
= 10884 219
refl 8184
law 10886
subst 10885 28 45 10875 10887
= 10613 10594
spec 7626 20 7627
spec 10889 0 10890
subst 10883 8184 10834 10888 10891
= 10826 16
refl 172
law 10894
subst 10893 171 8175 8620 10895
subst 10833 8183 10834 10892 10896
subst 10833 10834 10835 10881 10897
subst 10827 28 8 10832 10898
mp 173 10825 10899
intro 10900
mp 10441 897 10901
intro 10902
gen 10903
mp 110 897 10904
intro 10905
dne 10906
intro 10907
gen 10908
gen 10909
mp 179 10824 10910
intro 10911
spec 133 0 897
+ 116 8
= 10914 21
= 6302 116
= 2217 115
imp 10916 10917
= 2876 11
= 2875 8
imp 10919 10920
all 10921
spec 43 116 897
spec 10922 20 10923
spec 10918 8 10924
+ 2217 20
= 10926 0
+ 0 10839
+ 136 8
= 0 10929
= 10929 0
+ 20 130
+ 10932 8
= 10933 0
+ 8 3264
spec 35 115 2562
+ 20 2217
= 10937 28
refl 2558
law 10939
subst 10938 116 3264 10597 10940
+ 10932 0
+ 20 131
= 10942 10943
spec 2577 115 2578
spec 10944 0 10945
subst 10934 2558 10935 10941 10946
subst 10934 10935 10928 10936 10947
= 10929 16
spec 5973 8 5974
refl 162
law 10951
subst 10949 138 10839 10950 10952
subst 10931 10850 10928 10948 10953
subst 10930 162 10928 10954 10952
+ 3264 8
+ 8 130
+ 10957 20
= 10958 0
+ 0 138
+ 8 136
= 10961 11
refl 10960
law 10963
subst 10962 138 10839 10950 10964
+ 10957 0
= 10966 5994
spec 25 115 5528
spec 10967 8 10968
subst 10959 10960 10928 10965 10969
= 10926 45
refl 10914
law 10972
subst 10971 116 3264 10597 10973
subst 10927 10956 10928 10970 10974
subst 10927 10928 162 10955 10975
subst 10927 162 21 897 10976
mp 10915 10925 10977
mp 117 10913 10978
intro 10979
mp 135 897 10980
intro 10981
gen 10982
mp 165 897 10983
intro 10984
dne 10985
intro 10986
gen 10987
gen 10988
gen 10989
mp 170 10912 10990
intro 10991
* 367 115
+ 10993 0
= 10994 149
imp 10995 92
all 10996
imp 10997 92
* 515 130
+ 10999 0
= 11000 10993
imp 11001 92
all 11002
imp 11003 92
+ 6210 6081
+ 10993 11005
= 11006 149
spec 11002 11005 897
+ 6235 67
+ 10999 11009
= 11010 6727
= 0 5372
refl 478
law 11013
subst 11012 478 130 897 11014
subst 4288 130 478 11015 4290
* 5372 8
+ 6235 11017
+ 10999 11018
* 5372 0
= 11019 11020
= 0 2217
refl 116
law 11023
subst 11022 116 20 897 11024
subst 2591 20 116 11025 2700
= 11019 0
+ 6210 6350
+ 5413 11028
+ 67 11029
* 478 116
* 5372 2217
= 0 11032
= 11032 0
+ 8 367
* 11035 3264
+ 20 515
* 11037 10957
= 11038 0
+ 67 6210
+ 5413 6350
+ 11040 11041
+ 6234 6235
* 130 515
+ 5432 11044
+ 11043 11045
= 11046 0
+ 6210 11041
+ 67 11048
+ 6235 11045
+ 6234 11050
= 11051 6253
+ 6235 5459
+ 5432 7611
= 11053 11054
spec 8664 5413 8665
spec 11055 6350 11056
refl 11049
law 11058
subst 11052 11048 11029 11057 11059
+ 11043 0
+ 6234 7611
= 11061 11062
spec 6370 6210 6371
spec 11063 11041 11064
subst 11047 11049 11030 11060 11065
* 8 3264
* 367 3264
+ 11067 11068
* 20 10957
* 515 10957
+ 11070 11071
= 11072 0
+ 11040 11068
+ 11043 11071
= 11075 11061
= 11071 0
+ 5742 10993
+ 6054 10999
= 11079 0
+ 5413 10993
+ 5432 10999
= 11082 5459
spec 6061 115 6062
refl 11081
law 11085
subst 11083 10993 6350 11084 11086
+ 0 10999
= 11079 11088
refl 11078
law 11090
subst 11089 5742 5413 6063 11091
subst 11080 11081 11041 11087 11092
* 515 11
+ 6054 6060
= 11094 11095
* 522 11
* 522 8
+ 11098 8808
= 11097 11099
all 11100
spec 77 367 897
spec 11101 0 11102
spec 11096 115 11103
subst 11077 11078 11041 11093 11104
refl 11074
law 11106
subst 11076 11068 11041 11105 11107
+ 0 11071
= 11072 11109
= 11070 0
+ 62 6210
+ 72 6235
= 11113 8484
refl 11112
law 11115
subst 11114 62 67 7671 11116
spec 5595 0 5596
spec 75 115 11118
subst 11111 11112 11040 11117 11119
refl 11069
law 11121
subst 11110 11067 11040 11120 11122
subst 11073 11074 11042 11108 11123
* 11037 0
+ 73 6060
= 11125 11126
* 138 0
+ 241 62
= 11128 11129
all 11130
spec 83 8 897
spec 11131 367 11132
spec 11127 3264 11133
subst 11039 11069 11042 11124 11134
subst 11039 11042 11030 11066 11135
* 11035 116
* 11037 2217
= 11138 11125
refl 11137
law 11140
subst 11139 116 3264 10597 11141
* 0 2217
= 11032 11143
spec 5689 8 5690
refl 11031
law 11146
subst 11144 478 11035 11145 11147
subst 11034 11137 11036 11142 11148
subst 11034 11036 11030 11136 11149
subst 11033 11031 11030 11150 11147
+ 5413 6210
+ 67 11152
+ 6350 11153
+ 5432 6235
+ 6234 11155
+ 11044 11156
= 11157 0
+ 6350 11152
+ 67 11159
+ 11044 11155
+ 6234 11161
= 11162 6253
= 11161 0
+ 6350 6210
+ 5413 11165
+ 11044 6235
+ 5432 11167
= 11168 5459
+ 11044 0
+ 0 11044
= 11170 11171
spec 18 6350 897
spec 11172 6210 11173
refl 11166
law 11175
subst 11169 11165 11028 11174 11176
+ 11044 5459
+ 5432 11170
= 11178 11179
* 367 522
+ 11181 11
+ 11181 0
+ 8 11183
= 11182 11184
all 11185
spec 37 6350 897
spec 11186 5413 11187
spec 11180 6210 11188
subst 11164 11166 11029 11177 11189
refl 11160
law 11191
subst 11163 11159 11029 11190 11192
+ 11044 6253
+ 6234 11170
= 11194 11195
spec 11186 67 11187
spec 11196 11152 11197
subst 11158 11160 11030 11193 11198
* 478 0
+ 6210 11200
+ 6350 11201
+ 11044 11018
= 11203 11170
= 11018 0
+ 67 5413
+ 6210 11206
+ 6234 5432
+ 6235 11208
= 11209 0
+ 6210 5413
+ 67 11211
+ 6235 5432
+ 6234 11213
= 11214 6253
spec 8485 5413 8486
refl 11212
law 11217
subst 11215 11211 11152 11216 11218
+ 6235 6253
= 11220 11062
spec 8664 67 8665
spec 11221 5413 11222
subst 11210 11212 11153 11219 11223
= 11018 7611
= 11017 0
* 11035 0
* 11037 8
= 11228 0
+ 62 5742
+ 72 6054
= 11231 0
+ 67 5742
+ 6234 6054
= 11234 6253
refl 11233
law 11236
subst 11235 5742 5413 6063 11237
= 11231 6067
refl 11230
law 11240
subst 11239 62 67 7671 11241
subst 11232 11233 11206 11238 11242
spec 11127 0 11133
subst 11229 11230 11206 11243 11244
= 11017 67
refl 11200
law 11247
subst 11246 478 11035 11145 11248
subst 11226 11227 11206 11245 11249
refl 11201
law 11251
subst 11225 11200 11206 11250 11252
subst 11205 11207 11153 11224 11253
refl 11202
law 11255
subst 11204 11201 11153 11254 11256
+ 0 11018
= 11019 11258
+ 10993 11201
refl 11260
law 11261
subst 11259 10993 6350 11084 11262
subst 11027 11202 11154 11257 11263
subst 11027 11154 11030 11199 11264
subst 11027 11030 11031 11151 11265
subst 11021 116 20 11026 11266
subst 11011 478 130 11016 11267
mp 11007 11008 11268
intro 11269
mp 11004 897 11270
intro 11271
gen 11272
mp 119 897 11273
intro 11274
dne 11275
mp 10998 897 11276
intro 11277
gen 11278
mp 134 897 11279
intro 11280
dne 11281
intro 11282
intro 11283
gen 11284
gen 11285
gen 11286
gen 11287
mp 161 10992 11288
intro 11289
+ 367 115
+ 11291 0
= 11292 136
imp 11293 92
all 11294
imp 11295 92
+ 515 130
+ 11297 0
= 11298 11291
imp 11299 92
all 11300
imp 11301 92
+ 11291 11
= 11303 136
spec 11300 11 897
+ 11297 21
= 11306 3264
+ 5372 0
= 11306 11308
= 11306 0
+ 115 367
+ 8 11311
+ 0 11312
+ 478 116
+ 5372 2217
= 0 11315
= 11315 0
+ 11035 3264
+ 11037 10957
= 11319 0
+ 0 11311
+ 8 11321
spec 35 11311 2562
+ 367 3264
+ 8 11324
+ 515 10957
+ 20 11326
= 11327 28
= 11326 0
+ 0 11291
+ 8 11297
= 11331 11
spec 5689 115 5690
refl 11330
law 11334
subst 11332 11291 11311 11333 11335
+ 515 11
+ 8 2653
= 11337 11338
+ 522 11
+ 8 2662
= 11340 11341
all 11342
spec 37 367 897
spec 11343 0 11344
spec 11339 115 11345
subst 11329 11330 11321 11336 11346
refl 11325
law 11348
subst 11328 11324 11321 11347 11349
+ 11037 0
+ 20 2653
= 11351 11352
spec 2577 367 2578
spec 11353 3264 11354
subst 11320 11325 11322 11350 11355
subst 11320 11322 11313 11323 11356
+ 11035 116
+ 11037 2217
= 11359 11351
refl 11358
law 11361
subst 11360 116 3264 10597 11362
+ 0 2217
= 11315 11364
refl 11314
law 11366
subst 11365 478 11035 11145 11367
subst 11317 11358 11318 11363 11368
subst 11317 11318 11313 11357 11369
subst 11316 11314 11313 11370 11367
+ 11311 16
+ 130 515
+ 11373 2517
= 11374 0
+ 0 11035
+ 115 11376
+ 8 11037
+ 130 11378
= 11379 0
+ 115 11035
+ 0 11381
+ 130 11037
+ 8 11383
= 11384 11
+ 130 28
= 11386 10943
spec 5985 8 5986
spec 11387 367 11388
refl 11382
law 11390
subst 11385 11381 11312 11389 11391
spec 5995 11035 5996
subst 11380 11382 11313 11392 11393
+ 367 16
+ 115 11395
+ 515 2517
+ 130 11397
= 11398 131
= 11397 0
+ 0 478
+ 8 5372
= 11402 11
refl 11401
law 11404
subst 11403 478 11035 11145 11405
spec 11339 8 11345
subst 11400 11401 11376 11406 11407
refl 11396
law 11409
subst 11399 11395 11376 11408 11410
+ 11373 0
+ 130 2653
= 11412 11413
+ 478 0
= 11415 5982
all 11416
spec 26 115 897
spec 11417 367 11418
spec 11414 16 11419
subst 11375 11396 11377 11411 11420
subst 11375 11377 11313 11394 11421
+ 11311 11
+ 11373 21
= 11424 11412
refl 11423
law 11426
subst 11425 11 16 2545 11427
+ 0 21
= 11306 11429
refl 11303
law 11431
subst 11430 11291 11311 11333 11432
subst 11310 11423 11372 11428 11433
subst 11310 11372 11313 11422 11434
subst 11310 11313 11314 11371 11435
subst 11309 116 20 11026 11436
subst 11307 478 130 11016 11437
mp 11304 11305 11438
intro 11439
mp 11302 897 11440
intro 11441
gen 11442
mp 119 897 11443
intro 11444
dne 11445
mp 11296 897 11446
intro 11447
gen 11448
mp 134 897 11449
intro 11450
dne 11451
intro 11452
intro 11453
gen 11454
gen 11455
gen 11456
gen 11457
mp 148 11290 11458
intro 11459
= 5993 20
spec 10353 11 897
+ 367 21
= 11463 0
= 11463 16
= 0 2875
subst 11466 2217 115 897 3054
refl 115
law 11468
subst 7413 115 2217 11467 11469
+ 0 10957
+ 2875 8
= 0 11472
= 11472 0
+ 3261 8
= 11475 0
+ 8 4322
spec 35 130 2562
+ 20 478
= 11479 28
spec 5759 0 5760
refl 5994
law 11482
subst 11480 131 4322 11481 11483
+ 3261 0
+ 20 1762
= 11485 11486
spec 2577 130 2578
spec 11487 0 11488
subst 11476 5994 11477 11484 11489
subst 11476 11477 11471 11478 11490
= 11472 16
spec 5759 8 5760
refl 6302
law 11494
subst 11492 2217 10957 11493 11495
subst 11474 10966 11471 11491 11496
subst 11473 6302 11471 11497 11495
+ 130 16
+ 367 2517
= 11500 0
+ 8 2875
= 11502 11
refl 11364
law 11504
subst 11503 2217 10957 11493 11505
all 11339
spec 37 130 897
spec 11507 0 11508
spec 5984 8 11509
subst 11501 11364 11471 11506 11510
= 11463 1762
refl 5993
law 11513
subst 11512 11 16 2545 11514
subst 11464 11499 11471 11511 11515
subst 11464 11471 6302 11498 11516
subst 11465 2217 115 11470 11517
subst 11464 116 20 11026 11518
mp 11461 11462 11519
intro 11520
mp 10355 897 11521
intro 11522
gen 11523
mp 119 897 11524
intro 11525
dne 11526
mp 5036 897 11527
intro 11528
gen 11529
mp 119 897 11530
intro 11531
dne 11532
intro 11533
intro 11534
gen 11535
gen 11536
gen 11537
mp 129 11460 11538
intro 11539
= 8196 0
spec 109 1 897
= 1712 0
subst 11543 8 0 897 8201
mp 11541 11542 11544
intro 11545
intro 11546
gen 11547
gen 11548
mp 114 11540 11549
intro 11550
= 8222 196
spec 103 54 897
= 0 9
subst 11554 196 219 8240 10754
subst 8226 219 196 11555 8224
mp 11552 11553 11556
intro 11557
gen 11558
mp 106 11551 11559
intro 11560
spec 98 0 897
spec 6 0 897
mp 6 11562 11563
intro 11564
gen 11565
mp 101 11561 11566
intro 11567
spec 93 1 897
mp 3 11569 8230
intro 11570
gen 11571
mp 96 11568 11572
intro 11573
* 72 196
* 8 196
* 20 11576
= 11575 11577
imp 87 11578
all 11579
* 62 1
* 0 1
* 8 11582
= 11581 11583
ind 87
* 72 1
= 11586 0
* 8 1
* 20 1
= 11589 73
= 0 11588
mul0 0
law 11592
refl 11582
law 11594
subst 11591 11582 1 11593 11595
refl 11588
law 11597
subst 11590 1 11582 11596 11598
= 0 11589
mul0 8
law 11601
subst 11600 11588 1 11602 11598
subst 9756 11588 11583 11599 11603
mul0 62
law 11605
subst 11587 1 11583 11604 11606
mp 11584 11585 11607
* 351 9
= 11609 0
+ 85 72
* 351 8
+ 11612 351
= 11613 0
+ 86 72
+ 8915 351
= 11616 0
+ 62 8
* 20 11618
+ 72 20
* 115 11620
= 11621 241
* 20 9
= 0 11623
mulS 8 0
law 11625
refl 11576
law 11627
subst 11624 11576 11618 11626 11628
refl 11619
law 11630
subst 11622 11618 11576 11629 11631
= 0 11621
+ 72 0
* 115 11634
+ 8915 241
= 11635 11636
spec 6438 62 6439
spec 11637 8 11638
subst 11633 11619 11615 11639 11631
subst 11617 11619 11577 11632 11640
= 11613 7976
refl 11611
law 11643
subst 11642 85 86 897 11644
subst 11614 11615 11577 11641 11645
mulS 72 0
law 11647
subst 11610 11611 11577 11646 11648
intro 11649
gen 11650
mp 11580 11608 11651
gen 11652
gen 11653
mp 90 11574 11654
intro 11655
* 2406 8
= 11657 0
* 0 21
* 8 2406
= 11660 0
+ 7579 67
+ 6210 6234
= 11663 0
+ 73 67
+ 151 6234
+ 151 0
= 11666 11667
spec 69 0 897
spec 68 8 11669
refl 11665
law 11671
subst 11668 67 62 11670 11672
+ 0 6234
= 11663 11674
spec 68 20 11669
refl 11662
law 11677
subst 11675 7579 73 11676 11678
subst 11664 11665 80 11673 11679
* 8 116
+ 6210 62
= 11681 11682
spec 76 20 5632
spec 11683 8 11684
subst 11661 11662 80 11680 11685
* 2406 0
* 0 2406
= 11687 11688
spec 69 21 897
spec 11689 0 11690
subst 11658 11659 80 11686 11691
gen 11692
gen 11693
gen 11694
mp 84 11656 11695
intro 11696
* 20 10778
* 20 196
+ 72 11699
= 11698 11700
imp 75 11701
all 11702
* 8 2
+ 62 11588
= 11704 11705
ind 75
* 20 8196
= 11708 0
= 72 0
+ 62 1
+ 72 1
= 11712 11634
refl 11711
law 11714
subst 11713 1 11588 11603 11715
= 0 11712
add0 62
law 11718
subst 11717 11711 62 11719 11715
subst 11710 11711 11705 11716 11720
= 11708 73
refl 11704
law 11723
subst 11722 2 0 8230 11724
subst 11709 62 11705 11721 11725
mp 11706 11707 11726
* 115 10792
= 11728 0
* 20 12
* 115 836
= 11731 0
+ 71 20
* 115 21
+ 11734 115
= 11735 0
+ 74 20
+ 351 151
+ 11738 115
= 11739 0
+ 73 20
+ 72 11741
+ 151 115
+ 351 11743
+ 351 0
= 11744 11745
* 115 9
= 0 11747
mulS 20 0
law 11749
refl 11699
law 11751
subst 11748 11699 11741 11750 11752
refl 11742
law 11754
subst 11746 11741 11699 11753 11755
+ 11738 0
+ 351 11667
= 11757 11758
+ 6205 8
+ 11760 0
+ 6205 11
= 11761 11762
all 11763
spec 26 72 897
spec 11764 73 11765
spec 11759 20 11766
subst 11740 11742 11700 11756 11767
= 11735 3264
refl 11733
law 11770
subst 11769 71 74 897 11771
subst 11736 11737 11700 11768 11772
mulS 20 11
law 11774
subst 11732 11733 11700 11773 11775
= 11728 241
addS 8 0
law 11778
refl 11698
law 11780
subst 11777 10778 12 11779 11781
subst 11729 11730 11700 11776 11782
intro 11783
gen 11784
mp 11703 11727 11785
gen 11786
gen 11787
mp 78 11697 11788
intro 11789
= 11576 9782
imp 68 11791
all 11792
= 11582 51
ind 68
= 11588 0
* 1 8
= 0 11797
spec 52 0 897
refl 51
law 11800
subst 11798 51 1 11799 11801
subst 11796 1 51 11802 11593
mp 11794 11795 11803
= 11623 0
= 11620 0
+ 67 8
* 9 20
= 0 11808
spec 65 0 897
spec 64 8 11810
refl 9782
law 11812
subst 11809 9782 11807 11811 11813
= 11620 45
refl 11618
law 11816
subst 11815 62 67 897 11817
subst 11806 11807 9782 11814 11818
subst 11805 11618 9782 11819 11626
intro 11820
gen 11821
mp 11793 11804 11822
gen 11823
mp 70 11790 11824
intro 11825
* 9 196
+ 11576 196
= 11827 11828
imp 64 11829
all 11830
+ 11582 1
= 9905 11832
ind 64
= 9909 0
+ 11588 1
= 0 11836
add0 11582
law 11838
refl 11832
law 11840
subst 11837 11832 11582 11839 11841
subst 9756 11582 11832 11842 11596
subst 11835 1 11832 11843 9913
mp 11833 11834 11844
* 171 9
= 11846 0
+ 8449 171
= 11848 0
+ 63 9
+ 72 8
+ 11851 171
= 11852 0
+ 63 8
s 11854
+ 11851 20
s 11856
= 11857 0
+ 11618 0
s 11859
+ 11620 8
s 11861
= 11862 0
+ 11618 196
+ 11620 9
= 11865 10780
refl 11864
law 11867
subst 11866 11618 11576 11629 11868
= 0 11865
addS 11618 0
law 11871
subst 11870 11864 11860 11872 11868
subst 11863 11864 11828 11869 11873
= 11857 196
+ 11851 0
+ 11634 8
= 11876 11877
+ 448 0
+ 11745 8
= 11879 11880
all 11881
spec 32 62 897
spec 11882 0 11883
spec 11878 8 11884
refl 11855
law 11886
subst 11875 11854 11859 11885 11887
subst 11858 11860 11828 11874 11888
addS 63 8
law 11890
subst 11853 11855 11828 11889 11891
= 11848 10784
subst 11893 61 63 897 10036
subst 11849 11850 11828 11892 11894
mulS 9 0
law 11896
subst 11847 10034 11828 11895 11897
intro 11898
gen 11899
mp 11831 11845 11900
gen 11901
mp 66 11826 11902
intro 11903
* 54 196
= 11905 196
imp 59 11906
all 11907
* 54 1
= 11909 1
ind 59
mul0 54
law 11912
mp 11910 11911 11913
* 54 9
= 11915 0
+ 58 54
+ 6043 54
= 11918 0
+ 58 1
s 11920
+ 6043 1
s 11922
= 11923 0
s 58
s 6043
= 11926 196
refl 11925
law 11928
subst 11927 58 0 897 11929
= 11923 196
add0 58
law 11932
refl 11921
law 11934
subst 11931 11920 58 11933 11935
subst 11924 11925 196 11930 11936
addS 58 1
law 11938
subst 11919 11921 196 11937 11939
mulS 54 0
law 11941
subst 11916 11917 196 11940 11942
intro 11943
gen 11944
mp 11908 11914 11945
mp 60 11904 11946
intro 11947
= 5578 0
+ 11582 0
+ 11588 8
= 11951 0
= 11951 16
refl 11950
law 11954
subst 11953 11582 1 11593 11955
subst 11952 5 0 11563 11956
mulS 0 1
law 11958
subst 11949 11950 0 11957 11959
gen 11960
mp 57 11948 11961
intro 11962
* 1 196
= 11964 1
imp 52 11965
all 11966
* 1 1
= 11968 1
ind 52
mul0 1
law 11971
mp 11969 11970 11972
* 1 9
= 11974 0
+ 51 1
+ 11797 1
= 11977 0
add0 51
law 11979
subst 11978 51 1 897 11980
mulS 1 0
law 11982
subst 11975 11976 1 11981 11983
intro 11984
gen 11985
mp 11967 11973 11986
mp 53 11963 11987
intro 11988
= 116 28
imp 11990 4319
= 131 11
= 130 8
imp 11992 11993
all 11994
spec 43 20 897
spec 11995 8 11996
spec 11991 0 11997
= 10839 0
spec 17 8 8223
subst 11999 16 11 12000 897
subst 1720 45 11 12001 10875
mp 39 11998 12002
intro 12003
gen 12004
gen 12005
gen 12006
mp 50 11989 12007
intro 12008
+ 20 196
= 12010 10778
imp 12011 40
imp 41 12012
all 12013
= 8196 2
imp 12015 107
ind 41
subst 11543 2 0 8230 897
subst 1721 8196 0 12018 10797
intro 12019
mp 12016 12017 12020
= 10835 12
inj 28 11
law 12023
+ 115 9
= 12025 0
subst 12026 10778 12 11779 897
= 0 12025
addS 20 0
law 12029
refl 12010
law 12031
subst 12028 12010 10835 12030 12032
subst 10837 12010 12 12027 12033
mp 12022 12024 12034
mp 39 897 12035
intro 12036
intro 12037
gen 12038
mp 12014 12021 12039
gen 12040
gen 12041
mp 44 12009 12042
intro 12043
+ 115 21
= 12045 0
+ 2406 8
= 12047 0
+ 2517 0
+ 20 115
+ 12050 0
= 12051 6280
spec 2577 20 2578
spec 12052 0 12053
= 12047 16
spec 3265 8 3266
refl 22
law 12057
subst 12055 21 2517 12056 12058
subst 12048 12049 34 12054 12059
= 0 12047
+ 2406 0
= 12062 6279
spec 6304 8 6305
spec 12063 0 12064
subst 12061 22 23 12065 12058
subst 12046 22 34 12060 12066
gen 12067
gen 12068
gen 12069
mp 38 12044 12070
intro 12071
+ 20 16
+ 138 20
= 0 12074
spec 6304 0 6305
spec 2576 8 12076
refl 29
law 12078
subst 12075 29 12073 12077 12079
= 12045 116
refl 23
law 12082
subst 12081 11 16 2545 12083
subst 12046 12073 29 12080 12084
subst 12048 23 29 12085 12065
gen 12086
gen 12087
gen 12088
mp 33 12072 12089
intro 12090
+ 21 196
+ 20 10778
= 12092 12093
imp 24 12094
all 12095
+ 11 1
+ 8 2
= 12097 12098
ind 24
+ 21 1
= 12101 0
= 21 28
= 0 8196
refl 2
law 12105
subst 12104 2 0 8230 12106
subst 12103 0 2 12107 2506
add0 11
law 12109
subst 12102 11 12098 12108 12110
mp 12099 12100 12111
+ 2406 9
= 12113 0
s 22
s 12047
= 12116 0
s 23
s 12045
= 12119 0
+ 20 12
+ 115 836
= 12122 116
= 0 10792
subst 12124 10778 12 11779 10808
refl 12121
law 12126
subst 12123 12 10778 12125 12127
= 0 12122
addS 20 11
law 12130
subst 12129 12121 12118 12131 12127
subst 12120 12121 12093 12128 12132
= 12116 196
refl 12115
law 12135
subst 12134 22 23 897 12136
subst 12117 12118 12093 12133 12137
addS 21 0
law 12139
subst 12114 12115 12093 12138 12140
intro 12141
gen 12142
mp 12096 12112 12143
gen 12144
gen 12145
mp 27 12091 12146
intro 12147
= 10778 8166
imp 17 12149
all 12150
= 2 5
ind 17
+ 1 8
= 0 12154
refl 5
law 12156
subst 12155 5 0 11563 12157
subst 11541 0 5 12158 8230
mp 12152 12153 12159
= 836 0
s 16
= 0 8169
spec 14 0 897
spec 13 8 12164
subst 12163 8166 12162 12165 8242
= 836 196
refl 12
law 12168
subst 12167 11 16 897 12169
subst 12161 12162 8166 12166 12170
subst 10793 12 8166 12171 11779
intro 12172
gen 12173
mp 12151 12160 12174
gen 12175
mp 19 12148 12176
intro 12177
+ 9 196
s 10778
= 12179 12180
imp 13 12181
all 12182
+ 196 1
= 12184 8227
ind 13
+ 9 1
= 12187 0
subst 10729 0 2 12107 10754
add0 196
law 12190
subst 12188 196 8227 12189 12191
mp 12185 12186 12192
+ 171 9
= 12194 0
s 10
s 8172
= 12197 0
s 12
s 836
= 12200 196
refl 12199
law 12202
subst 12201 12 10778 12125 12203
= 12197 196
refl 12196
law 12206
subst 12205 10 12 897 12207
subst 12198 12199 12180 12204 12208
addS 9 0
law 12210
subst 12195 12196 12180 12209 12211
intro 12212
gen 12213
mp 12183 12193 12214
gen 12215
mp 15 12178 12216
intro 12217
+ 1 196
= 12219 196
imp 6 12220
all 12221
+ 1 1
= 12223 1
ind 6
add0 1
law 12226
mp 12224 12225 12227
+ 1 9
= 12229 0
s 5
s 12154
= 12232 196
refl 12231
law 12234
subst 12233 5 0 897 12235
addS 1 0
law 12237
subst 12230 12231 196 12236 12238
intro 12239
gen 12240
mp 12222 12228 12241
mp 7 12218 12242
intro 12243
gen 8230
mp 4 12244 12245"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, (((n5 + n8) = n6) → False)) → False) → ((n5 + n7) = n6)) → ((((∀ n8 : Nat, (((n6 + n8) = n5) → False)) → False) → (n7 = 0)) → False)) → False)))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (n9 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n9 + n11))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n10 + n11))))))))))))) → (((∃ n8 : Nat, ((n5 + n8) = n6)) → ((n5 + n7) = n6)) ∧ ((∃ n8 : Nat, ((n6 + n8) = n5)) → (n7 = 0))))))))))))))))) :=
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
