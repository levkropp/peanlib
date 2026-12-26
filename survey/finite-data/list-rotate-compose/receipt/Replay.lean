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
imp 378 10
imp 325 379
imp 380 10
imp 381 10
imp 305 382
imp 383 10
imp 384 10
imp 297 385
imp 386 10
imp 387 10
imp 222 388
imp 389 10
imp 390 10
imp 171 391
imp 392 10
imp 393 10
imp 123 394
imp 395 10
imp 396 10
imp 44 397
imp 398 10"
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
imp 1046 80
imp 1010 1047
imp 1048 80
imp 1049 80
imp 961 1050
imp 1051 80
imp 1052 80
imp 956 1053
imp 1054 80
imp 1055 80
imp 867 1056
imp 1057 80
imp 1058 80
imp 810 1059
imp 1060 80
imp 1061 80
imp 791 1062
imp 1063 80
hyp
mp 369 1065 1065
mp 791 1065 1065
mp 810 1065 1065
mp 867 1065 1065
mp 956 1065 1065
mp 961 1065 1065
mp 1010 1065 1065
mp 1046 1072 1065
intro 1073
mp 1049 1071 1074
intro 1075
mp 1052 1070 1076
intro 1077
mp 1055 1069 1078
intro 1079
mp 1058 1068 1080
intro 1081
mp 1061 1067 1082
intro 1083
mp 1064 1066 1084
intro 1085
intro 1086
= 429 228
imp 1088 80
all 1089
imp 1090 80
= 1 228
imp 833 1092
= 844 700
imp 1094 80
all 1095
imp 1096 80
imp 1097 80
imp 843 1098
imp 1099 80
imp 839 1100
imp 1101 80
imp 1093 1102
imp 1103 80
imp 1104 80
all 1105
= 1 700
imp 342 1107
= 349 886
imp 1109 80
all 1110
imp 1111 80
imp 1112 80
imp 222 1113
imp 1114 80
imp 348 1115
imp 1116 80
imp 1108 1117
imp 1118 80
imp 1119 80
all 1120
imp 1121 80
spec 965 123 1065
spec 1122 123 1123
* 886 5
+ 897 1125
+ 886 895
= 1126 1127
imp 1128 80
all 1129
imp 1130 80
imp 1131 80
all 1132
imp 1133 80
imp 1134 100
imp 100 1134
imp 1136 80
imp 1135 1137
= 5 129
imp 833 1139
= 165 700
imp 1141 80
all 1142
imp 1143 80
+ 703 17
= 1145 883
imp 1146 80
all 1147
imp 1148 80
imp 1149 80
imp 1144 1150
imp 1151 80
imp 839 1152
imp 1153 80
imp 1140 1154
imp 1155 80
imp 882 1107
= 934 886
imp 1158 80
all 1159
imp 1160 80
imp 1161 80
imp 933 1162
imp 1163 80
imp 890 1164
imp 1165 80
imp 1157 1166
imp 1167 80
+ 886 228
v n8
* 1170 5
+ 1169 1171
* 1170 1
+ 1170 1173
= 1172 1174
imp 1175 80
all 1176
imp 1177 80
imp 1178 80
all 1179
imp 1180 80
imp 1181 272
imp 272 1181
imp 1183 80
imp 1182 1184
imp 1185 80
imp 1168 1186
imp 908 1187
= 886 0
= 5 897
imp 1189 1190
= 212 1170
imp 1192 80
all 1193
imp 1194 80
= 165 1170
imp 1196 80
all 1197
imp 1198 80
+ 1173 17
= 1200 1169
imp 1201 80
all 1202
imp 1203 80
imp 1204 80
imp 1199 1205
imp 1206 80
imp 1195 1207
imp 1208 80
imp 1191 1209
imp 1210 80
= 1 886
imp 1189 1212
= 7 1170
imp 1214 80
all 1215
imp 1216 80
+ 1173 5
= 1218 1170
imp 1219 80
all 1220
imp 1221 80
imp 1222 80
imp 1217 1223
imp 1224 80
imp 1195 1225
imp 1226 80
imp 1213 1227
imp 1228 80
+ 1170 700
v n9
* 1231 5
+ 1230 1232
* 1231 1
+ 1231 1234
= 1233 1235
imp 1236 80
all 1237
imp 1238 80
imp 1239 80
all 1240
imp 1241 80
imp 1242 100
imp 100 1242
imp 1244 80
imp 1243 1245
imp 1246 80
imp 1229 1247
imp 1211 1248
all 1249
= 1170 0
= 5 1169
imp 1251 1252
= 212 1231
imp 1254 80
all 1255
imp 1256 80
= 165 1231
imp 1258 80
all 1259
imp 1260 80
+ 1234 17
= 1262 1230
imp 1263 80
all 1264
imp 1265 80
imp 1266 80
imp 1261 1267
imp 1268 80
imp 1257 1269
imp 1270 80
imp 1253 1271
imp 1272 80
imp 1251 343
= 7 1231
imp 1275 80
all 1276
imp 1277 80
+ 1234 5
= 1279 108
imp 1280 80
all 1281
imp 1282 80
imp 1283 80
imp 1278 1284
imp 1285 80
imp 1257 1286
imp 1287 80
imp 1274 1288
imp 1289 80
+ 1231 886
v n10
* 1292 5
+ 1291 1293
* 1292 1
+ 123 1295
= 1294 1296
imp 1297 80
all 1298
imp 1299 80
imp 1300 80
all 1301
imp 1302 80
imp 1303 100
imp 100 1303
imp 1305 80
imp 1304 1306
imp 1307 80
imp 1290 1308
imp 1273 1309
all 1310
all 1311
= 1231 0
imp 1313 285
= 212 1292
imp 1315 80
all 1316
imp 1317 80
= 165 1292
imp 1319 80
all 1320
imp 1321 80
+ 1295 17
= 1323 123
imp 1324 80
all 1325
imp 1326 80
imp 1327 80
imp 1322 1328
imp 1329 80
imp 1318 1330
imp 1331 80
imp 1314 1332
imp 1333 80
imp 1313 343
= 7 1292
imp 1336 80
all 1337
imp 1338 80
+ 1295 5
= 1340 108
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
imp 1339 1345
imp 1346 80
imp 1318 1347
imp 1348 80
imp 1335 1349
imp 1350 80
v n11
* 1352 5
+ 228 1353
* 1352 1
+ 123 1355
= 1354 1356
imp 1357 80
all 1358
imp 1359 80
imp 1360 80
all 1361
imp 1362 80
imp 1363 100
imp 100 1363
imp 1365 80
imp 1364 1366
imp 1367 80
imp 1351 1368
imp 1334 1369
all 1370
all 1371
all 1372
spec 722 228 1065
spec 1373 129 1374
spec 1312 228 1375
spec 1250 5 1376
spec 1188 1 1377
mp 1156 1378 1065
mp 1104 1379 1065
mp 1135 1065 1065
intro 1381
intro 1382
mp 1138 1380 1383
intro 1384
dne 1385
+ 17 1173
= 1172 1387
imp 1388 80
all 1389
imp 1390 80
imp 1391 80
all 1392
imp 1393 80
+ 17 1171
+ 755 1173
= 1395 1396
imp 1397 80
all 1398
imp 1399 80
imp 1400 80
all 1401
imp 1402 80
refl 129
law 1404
+ 700 1125
+ 228 895
= 1406 1407
imp 1408 80
all 1409
imp 1410 80
imp 1411 80
all 1412
imp 1413 80
+ 886 1171
+ 700 1173
= 1415 1416
imp 1417 80
all 1418
imp 1419 80
imp 1420 80
all 1421
imp 1422 80
+ 886 17
+ 1424 1171
+ 700 17
+ 1426 1173
= 1425 1427
imp 1428 80
all 1429
imp 1430 80
imp 1431 80
all 1432
imp 1433 80
imp 1423 1434
+ 1170 1232
+ 108 1234
= 1436 1437
imp 1438 80
all 1439
imp 1440 80
imp 1441 80
all 1442
imp 1443 80
+ 1170 17
+ 1445 1232
+ 483 1234
= 1446 1447
imp 1448 80
all 1449
imp 1450 80
imp 1451 80
all 1452
imp 1453 80
imp 1444 1454
all 1455
+ 123 1293
+ 108 1295
= 1457 1458
imp 1459 80
all 1460
imp 1461 80
imp 1462 80
all 1463
imp 1464 80
+ 129 1293
+ 483 1295
= 1466 1467
imp 1468 80
all 1469
imp 1470 80
imp 1471 80
all 1472
imp 1473 80
imp 1465 1474
all 1475
all 1476
spec 880 228 1065
spec 1477 123 1478
spec 1456 108 1479
spec 1435 17 1480
+ 228 1125
+ 700 895
= 1482 1483
imp 1484 80
all 1485
imp 1486 80
imp 1487 80
all 1488
imp 1489 80
+ 700 1171
= 1491 1387
imp 1492 80
all 1493
imp 1494 80
imp 1495 80
all 1496
imp 1497 80
= 1395 1416
imp 1499 80
all 1500
imp 1501 80
imp 1502 80
all 1503
imp 1504 80
imp 1498 1505
+ 108 1232
+ 17 1234
= 1507 1508
imp 1509 80
all 1510
imp 1511 80
imp 1512 80
all 1513
imp 1514 80
+ 17 1232
= 1516 1437
imp 1517 80
all 1518
imp 1519 80
imp 1520 80
all 1521
imp 1522 80
imp 1515 1523
all 1524
spec 473 228 1065
spec 1525 108 1526
spec 1506 123 1527
= 108 123
imp 833 1529
= 227 700
imp 1531 80
all 1532
imp 1533 80
+ 703 123
= 1535 228
imp 1536 80
all 1537
imp 1538 80
imp 1539 80
imp 1534 1540
imp 1541 80
imp 839 1542
imp 1543 80
imp 1530 1544
imp 1545 80
imp 882 1092
= 934 700
imp 1548 80
all 1549
imp 1550 80
imp 1551 80
imp 933 1552
imp 1553 80
imp 890 1554
imp 1555 80
imp 1547 1556
imp 1557 80
+ 886 1173
= 1395 1559
imp 1560 80
all 1561
imp 1562 80
imp 1563 80
all 1564
imp 1565 80
imp 1558 1566
+ 1170 295
= 413 1568
imp 1569 80
all 1570
imp 1571 80
imp 1572 80
all 1573
imp 1574 80
imp 1119 1575
all 1576
spec 636 123 1065
spec 1577 228 1578
spec 1567 108 1579
mp 1546 1580 1065
mp 1490 1528 1581
mp 1414 1481 1582
subst 1403 129 129 1405 1583
subst 1394 483 228 1065 1584
mp 1134 1386 1585
subst 272 1 0 1065 1586
intro 1587
= 703 700
imp 1589 80
all 1590
imp 1591 80
imp 187 1592
imp 1592 187
imp 1594 80
imp 1593 1595
= 895 886
imp 1597 80
all 1598
imp 1599 80
imp 187 1600
imp 1600 187
imp 1602 80
imp 1601 1603
imp 1604 80
imp 1168 1605
imp 342 1212
= 349 1170
imp 1608 80
all 1609
imp 1610 80
imp 1611 80
imp 222 1612
imp 1613 80
imp 348 1614
imp 1615 80
imp 1607 1616
imp 1617 80
= 67 1170
imp 1619 80
all 1620
imp 1621 80
imp 187 1622
imp 1622 187
imp 1624 80
imp 1623 1625
imp 1626 80
imp 1618 1627
all 1628
spec 992 228 1065
spec 1629 228 1630
spec 1606 1 1631
mp 1104 1632 1065
mp 1594 1065 1065
intro 1634
intro 1635
mp 1596 1633 1636
intro 1637
dne 1638
mp 1592 1639 1065
mp 187 1588 1640
mp 342 1065 1641
intro 1642
gen 1643
mp 1106 1124 1644
intro 1645
dne 1646
intro 1647
* 123 51
= 1649 123
spec 1089 51 1065
spec 53 123 1065
mp 1650 1651 1652
intro 1653
mp 1091 1648 1654
intro 1655
intro 1656
intro 1657
gen 1658
gen 1659
gen 1660
gen 1661
gen 1662
mp 1046 1087 1663
intro 1664
= 295 585
imp 1666 80
all 1667
imp 1668 80
imp 187 1669
imp 1669 187
imp 1671 80
imp 1670 1672
= 1 585
imp 724 1674
= 770 255
imp 1676 80
all 1677
imp 1678 80
imp 1679 80
imp 584 1680
imp 1681 80
imp 730 1682
imp 1683 80
imp 1675 1684
imp 1685 80
= 453 255
imp 1687 80
all 1688
imp 1689 80
imp 187 1690
imp 1690 187
imp 1692 80
imp 1691 1693
imp 1694 80
imp 1686 1695
= 1 255
imp 342 1697
* 228 123
= 349 1699
imp 1700 80
all 1701
imp 1702 80
imp 1703 80
imp 222 1704
imp 1705 80
imp 348 1706
imp 1707 80
imp 1698 1708
imp 1709 80
= 67 1699
imp 1711 80
all 1712
imp 1713 80
imp 187 1714
imp 1714 187
imp 1716 80
imp 1715 1717
imp 1718 80
imp 1710 1719
all 1720
spec 992 66 1065
spec 1721 17 1722
spec 1696 1 1723
mp 1006 1724 1065
mp 1671 1065 1065
intro 1726
intro 1727
mp 1673 1725 1728
intro 1729
dne 1730
= 66 66
spec 1667 5 1065
refl 66
law 1734
mp 1732 1733 1735
intro 1736
mp 1669 1731 1737
intro 1738
gen 1739
gen 1740
gen 1741
mp 1010 1665 1742
intro 1743
+ 123 144
= 1745 414
imp 1746 80
all 1747
imp 1748 80
imp 1749 80
all 1750
imp 1751 80
+ 0 453
= 462 1753
imp 1754 80
all 1755
imp 1756 80
imp 1757 80
all 1758
imp 1759 80
imp 1760 402
spec 423 5 1065
spec 1761 17 1762
+ 228 265
= 1764 454
imp 1765 80
all 1766
imp 1767 80
imp 1768 80
all 1769
imp 1770 80
+ 17 426
= 1772 439
imp 1773 80
all 1774
imp 1775 80
imp 1776 80
all 1777
imp 1778 80
imp 534 1779
all 1780
spec 473 5 1065
spec 1781 1 1782
spec 471 17 1783
+ 228 453
= 462 1785
imp 1786 80
all 1787
imp 1788 80
imp 1789 80
all 1790
imp 1791 80
imp 325 1792
= 1 123
imp 342 1794
= 349 228
imp 1796 80
all 1797
imp 1798 80
imp 1799 80
imp 222 1800
imp 1801 80
imp 348 1802
imp 1803 80
imp 1795 1804
imp 1805 80
+ 700 295
= 413 1807
imp 1808 80
all 1809
imp 1810 80
imp 1811 80
all 1812
imp 1813 80
imp 1806 1814
all 1815
spec 636 17 1065
spec 1816 5 1817
spec 1793 1 1818
mp 360 1819 1065
mp 633 1784 1820
subst 1771 1 0 1065 1821
mp 1752 1763 1822
intro 1823
mp 985 1065 1824
imp 284 187
= 314 0
imp 1827 80
all 1828
imp 1829 80
imp 1830 80
imp 313 1831
imp 1832 80
imp 290 1833
imp 1834 80
imp 1826 1835
imp 1836 80
imp 1837 80
all 1838
imp 977 80
all 1840
imp 1841 80
spec 965 0 1065
spec 1842 5 1843
imp 724 187
= 770 0
imp 1846 80
all 1847
imp 1848 80
imp 1849 80
imp 584 1850
imp 1851 80
imp 730 1852
imp 1853 80
imp 1845 1854
imp 1855 80
imp 1856 187
spec 979 17 1065
spec 1857 1 1858
mp 1837 1859 1065
= 1764 1753
imp 1861 80
all 1862
imp 1863 80
imp 1864 80
all 1865
imp 1866 80
imp 1867 100
imp 100 1867
imp 1869 80
imp 1868 1870
+ 700 426
+ 0 429
= 1872 1873
imp 1874 80
all 1875
imp 1876 80
imp 1877 80
all 1878
imp 1879 80
imp 1880 272
imp 272 1880
imp 1882 80
imp 1881 1883
imp 1884 80
imp 1856 1885
imp 746 1886
= 5 228
imp 665 1888
= 675 700
imp 1890 80
all 1891
imp 1892 80
imp 1893 80
imp 674 1894
imp 1895 80
imp 670 1896
imp 1897 80
imp 1889 1898
imp 1899 80
imp 665 187
= 688 0
imp 1902 80
all 1903
imp 1904 80
imp 1905 80
imp 264 1906
imp 1907 80
imp 670 1908
imp 1909 80
imp 1901 1910
imp 1911 80
+ 886 701
+ 0 703
= 1913 1914
imp 1915 80
all 1916
imp 1917 80
imp 1918 80
all 1919
imp 1920 80
imp 1921 100
imp 100 1921
imp 1923 80
imp 1922 1924
imp 1925 80
imp 1912 1926
imp 1900 1927
all 1928
= 5 700
imp 833 1930
= 1145 886
imp 1932 80
all 1933
imp 1934 80
imp 1935 80
imp 1144 1936
imp 1937 80
imp 839 1938
imp 1939 80
imp 1931 1940
imp 1941 80
imp 833 343
= 844 108
imp 1944 80
all 1945
imp 1946 80
imp 1947 80
imp 843 1948
imp 1949 80
imp 839 1950
imp 1951 80
imp 1943 1952
imp 1953 80
+ 1170 1125
+ 123 895
= 1955 1956
imp 1957 80
all 1958
imp 1959 80
imp 1960 80
all 1961
imp 1962 80
imp 1963 100
imp 100 1963
imp 1965 80
imp 1964 1966
imp 1967 80
imp 1954 1968
imp 1942 1969
all 1970
all 1971
imp 882 285
= 915 123
imp 1974 80
all 1975
imp 1976 80
imp 1977 80
imp 914 1978
imp 1979 80
imp 890 1980
imp 1981 80
imp 1973 1982
imp 1983 80
imp 882 343
= 934 108
imp 1986 80
all 1987
imp 1988 80
imp 1989 80
imp 933 1990
imp 1991 80
imp 890 1992
imp 1993 80
imp 1985 1994
imp 1995 80
+ 228 1171
+ 123 1173
= 1997 1998
imp 1999 80
all 2000
imp 2001 80
imp 2002 80
all 2003
imp 2004 80
imp 2005 100
imp 100 2005
imp 2007 80
imp 2006 2008
imp 2009 80
imp 1996 2010
imp 1984 2011
all 2012
all 2013
all 2014
spec 722 17 1065
spec 2015 108 2016
spec 1972 0 2017
spec 1929 5 2018
spec 1887 1 2019
mp 307 2020 1065
mp 1837 2021 1065
mp 1868 1065 1065
intro 2023
intro 2024
mp 1871 2022 2025
intro 2026
dne 2027
= 295 123
imp 2029 80
all 2030
imp 2031 80
= 453 5
imp 2033 80
all 2034
imp 2035 80
= 1772 1873
imp 2037 80
all 2038
imp 2039 80
imp 2040 80
all 2041
imp 2042 80
imp 2036 2043
spec 481 17 1065
spec 2044 108 2045
mp 2032 2046 1065
mp 1867 2028 2047
subst 272 1 0 1860 2048
mp 342 1065 2049
intro 2050
gen 2051
mp 1839 1844 2052
intro 2053
dne 2054
intro 2055
mp 986 1825 2056
intro 2057
intro 2058
gen 2059
gen 2060
gen 2061
mp 993 1744 2062
intro 2063
= 0 0
imp 342 2065
+ 67 0
= 2067 0
imp 2068 80
all 2069
imp 2070 80
imp 2071 80
imp 348 2072
imp 2073 80
imp 348 2074
imp 2075 80
imp 2066 2076
imp 2077 80
= 296 0
imp 2079 80
all 2080
imp 2081 80
imp 2082 80
imp 294 2083
imp 2084 80
imp 290 2085
imp 2086 80
imp 580 2087
imp 2088 80
imp 1837 100
imp 2089 2090
imp 724 342
= 754 0
imp 2093 80
all 2094
imp 2095 80
imp 2096 80
imp 753 2097
imp 2098 80
imp 730 2099
imp 2100 80
imp 2092 2101
imp 2102 80
imp 1856 100
imp 2103 2104
all 2105
all 2091
all 2107
spec 330 0 1065
spec 2108 5 2109
spec 2106 1 2110
spec 2091 0 2111
mp 977 2112 1065
refl 0
law 2114
intro 2115
mp 2066 1065 2116
mp 348 1065 1065
* 5 0
+ 2119 0
= 2120 0
spec 2069 0 1065
* 17 0
+ 2123 0
= 2124 1
+ 0 0
add0 0
law 2127
+ 1 0
= 2124 2129
mul0 5
law 2131
refl 2120
law 2133
subst 2130 2119 0 2132 2134
subst 2125 2126 0 2128 2135
mp 2121 2122 2136
intro 2137
mp 2071 2118 2138
intro 2139
intro 2140
mp 2075 2117 2141
intro 2142
mp 2078 2113 2143
intro 2144
gen 2145
gen 2146
mp 980 2064 2147
intro 2148
= 332 123
imp 2150 80
imp 313 2151
imp 2152 80
imp 2153 80
all 2154
imp 2155 80
imp 2156 80
all 2157
imp 2158 80
imp 216 2159
spec 578 5 1065
spec 2160 1 2161
= 0 1
imp 2163 80
imp 2164 216
imp 93 2165
spec 206 0 1065
spec 2166 1 2167
spec 93 1 1065
mp 93 2168 2169
subst 187 0 1 1065 2115
mp 187 1065 2171
intro 2172
mp 2164 2170 2173
mp 216 2162 2174
imp 325 80
all 2176
imp 2177 80
imp 724 1794
= 770 228
imp 2180 80
all 2181
imp 2182 80
imp 2183 80
imp 584 2184
imp 2185 80
imp 730 2186
imp 2187 80
imp 2179 2188
imp 2189 80
imp 2190 80
all 2191
imp 2192 80
spec 2191 1 1065
imp 590 2190
imp 665 1092
= 688 700
imp 2197 80
all 2198
imp 2199 80
imp 2200 80
imp 264 2201
imp 2202 80
imp 670 2203
imp 2204 80
imp 2196 2205
imp 2206 80
imp 270 2207
all 2208
= 332 700
imp 2210 80
imp 313 2211
imp 2212 80
imp 284 1107
= 314 886
imp 2215 80
all 2216
imp 2217 80
imp 2218 80
imp 313 2219
imp 2220 80
imp 290 2221
imp 2222 80
imp 2214 2223
imp 2224 80
imp 2213 2225
all 2226
all 2227
spec 340 108 1065
spec 2228 17 2229
spec 2209 5 2230
spec 2195 1 2231
mp 336 2232 1065
mp 325 2194 2233
intro 2234
mp 2193 1065 2235
intro 2236
gen 2237
mp 572 1065 2238
intro 2239
dne 2240
mp 2178 1065 2241
intro 2242
gen 2243
mp 575 2175 2244
intro 2245
dne 2246
mp 964 1065 2247
intro 2248
= 5 5
imp 187 2250
+ 56 17
= 2252 17
imp 2253 80
all 2254
imp 2255 80
imp 2256 80
imp 182 2257
imp 2258 80
imp 216 2259
imp 2260 80
imp 2251 2261
imp 2262 80
spec 962 5 1065
refl 5
law 2265
intro 2266
mp 2251 1065 2267
imp 216 2164
spec 185 0 1065
spec 2269 1 2270
mp 216 2271 1065
refl 1
law 2273
subst 792 1 0 1065 2274
mp 2163 2272 2275
intro 2276
dne 2277
intro 2278
mp 2260 2268 2279
intro 2280
mp 2263 2264 2281
intro 2282
mp 964 1065 2283
intro 2284
mp 188 2249 2285
intro 2286
dne 2287
gen 2288
gen 2289
mp 966 2149 2290
intro 2291
+ 5 17
= 2293 1
= 1 18
= 25 42
spec 15 5 1065
spec 2296 1 2297
refl 8
law 2299
subst 2295 8 13 2298 2300
subst 2294 8 17 1065 2301
intro 2302
gen 2303
gen 2304
gen 2305
mp 961 2292 2306
intro 2307
+ 123 700
+ 2309 1171
+ 886 755
+ 2311 1173
= 2310 2312
imp 2313 80
all 2314
imp 2315 80
imp 2316 80
all 2317
imp 2318 80
imp 2319 100
imp 100 2319
imp 2321 80
imp 2320 2322
= 17 845
imp 1189 2324
= 250 1170
imp 2326 80
all 2327
imp 2328 80
+ 1173 108
= 2330 2309
imp 2331 80
all 2332
imp 2333 80
imp 2334 80
imp 2329 2335
imp 2336 80
imp 1195 2337
imp 2338 80
imp 2325 2339
imp 2340 80
= 1 935
imp 1189 2342
= 1218 2311
imp 2344 80
all 2345
imp 2346 80
imp 2347 80
imp 1217 2348
imp 2349 80
imp 1195 2350
imp 2351 80
imp 2343 2352
imp 2353 80
+ 228 886
+ 2355 1232
+ 886 700
+ 1170 2357
+ 2358 1234
= 2356 2359
imp 2360 80
all 2361
imp 2362 80
imp 2363 80
all 2364
imp 2365 80
imp 2366 272
imp 272 2366
imp 2368 80
imp 2367 2369
imp 2370 80
imp 2354 2371
imp 2341 2372
= 5 2309
imp 1251 2374
= 1262 2355
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
imp 1261 2380
imp 2381 80
imp 1257 2382
imp 2383 80
imp 2375 2384
imp 2385 80
= 1 2311
imp 1251 2387
= 1279 2358
imp 2389 80
all 2390
imp 2391 80
imp 2392 80
imp 1278 2393
imp 2394 80
imp 1257 2395
imp 2396 80
imp 2388 2397
imp 2398 80
+ 700 1170
+ 2400 1293
+ 1170 886
+ 1231 2402
+ 2403 1295
= 2401 2404
imp 2405 80
all 2406
imp 2407 80
imp 2408 80
all 2409
imp 2410 80
imp 2411 100
imp 100 2411
imp 2413 80
imp 2412 2414
imp 2415 80
imp 2399 2416
imp 2386 2417
all 2418
= 5 2355
imp 1313 2420
= 1323 2400
imp 2422 80
all 2423
imp 2424 80
imp 2425 80
imp 1322 2426
imp 2427 80
imp 1318 2428
imp 2429 80
imp 2421 2430
imp 2431 80
+ 886 1231
+ 2433 1353
= 2434 1356
imp 2435 80
all 2436
imp 2437 80
imp 2438 80
all 2439
imp 2440 80
imp 2441 100
imp 100 2441
imp 2443 80
imp 2442 2444
imp 2445 80
imp 1351 2446
imp 2432 2447
all 2448
all 2449
= 1292 0
imp 2451 285
= 212 1352
imp 2453 80
all 2454
imp 2455 80
= 165 1352
imp 2457 80
all 2458
imp 2459 80
+ 1355 17
= 2461 123
imp 2462 80
all 2463
imp 2464 80
imp 2465 80
imp 2460 2466
imp 2467 80
imp 2456 2468
imp 2469 80
imp 2452 2470
imp 2471 80
imp 2451 343
= 7 1352
imp 2474 80
all 2475
imp 2476 80
+ 1355 5
= 2478 108
imp 2479 80
all 2480
imp 2481 80
imp 2482 80
imp 2477 2483
imp 2484 80
imp 2456 2485
imp 2486 80
imp 2473 2487
imp 2488 80
v n12
* 2490 5
+ 228 2491
* 2490 1
+ 123 2493
= 2492 2494
imp 2495 80
all 2496
imp 2497 80
imp 2498 80
all 2499
imp 2500 80
imp 2501 100
imp 100 2501
imp 2503 80
imp 2502 2504
imp 2505 80
imp 2489 2506
imp 2472 2507
all 2508
all 2509
all 2510
spec 722 700 1065
spec 2511 425 2512
spec 2450 927 2513
spec 2419 5 2514
spec 2373 1 2515
mp 926 2516 1065
mp 946 2517 1065
mp 2320 1065 1065
intro 2519
intro 2520
mp 2323 2518 2521
intro 2522
dne 2523
= 2356 1508
imp 2525 80
all 2526
imp 2527 80
imp 2528 80
all 2529
imp 2530 80
+ 883 123
+ 897 228
= 2533 1
+ 123 228
+ 108 2535
= 935 1
+ 108 123
+ 228 2538
+ 700 2535
= 2540 1
+ 108 747
+ 123 755
= 2543 124
+ 700 1
+ 1 700
= 2545 2546
spec 15 228 1065
spec 2547 123 2548
refl 2542
law 2550
subst 2544 747 2535 2549 2551
+ 700 124
+ 123 2545
= 2553 2554
+ 886 8
+ 886 1
+ 5 2557
= 2556 2558
all 2559
spec 34 228 1065
spec 2560 108 2561
spec 2555 123 2562
subst 2541 2542 2536 2552 2563
= 935 2545
+ 228 1
+ 1 228
= 2566 2567
spec 15 123 1065
spec 2568 108 2569
refl 927
law 2571
subst 2565 830 2538 2570 2572
subst 2537 2539 2536 2564 2573
subst 2342 927 2536 2574 2572
+ 845 123
+ 2309 228
= 2577 1
+ 2309 1
= 2579 2554
+ 228 5
+ 2581 1
+ 228 8
= 2582 2583
all 2584
spec 23 108 1065
spec 2585 228 2586
spec 2580 123 2587
subst 2578 2542 2536 2552 2588
= 2533 2567
spec 2547 108 2548
refl 2532
law 2592
subst 2590 883 845 2591 2593
subst 2534 2576 2536 2589 2594
subst 2534 2536 927 2575 2595
+ 1230 886
+ 2597 1234
= 1516 2598
imp 2599 80
all 2600
imp 2601 80
imp 2602 80
all 2603
imp 2604 80
refl 425
law 2606
+ 123 1171
+ 1169 1173
= 2608 2609
imp 2610 80
all 2611
imp 2612 80
imp 2613 80
all 2614
imp 2615 80
+ 228 1232
+ 1230 1234
= 2617 2618
imp 2619 80
all 2620
imp 2621 80
imp 2622 80
all 2623
imp 2624 80
+ 767 1232
+ 1230 17
+ 2627 1234
= 2626 2628
imp 2629 80
all 2630
imp 2631 80
imp 2632 80
all 2633
imp 2634 80
imp 2625 2635
+ 700 1293
= 2637 1458
imp 2638 80
all 2639
imp 2640 80
imp 2641 80
all 2642
imp 2643 80
+ 1426 1293
= 2645 1467
imp 2646 80
all 2647
imp 2648 80
imp 2649 80
all 2650
imp 2651 80
imp 2644 2652
all 2653
+ 123 1353
+ 108 1355
= 2655 2656
imp 2657 80
all 2658
imp 2659 80
imp 2660 80
all 2661
imp 2662 80
+ 129 1353
+ 483 1355
= 2664 2665
imp 2666 80
all 2667
imp 2668 80
imp 2669 80
all 2670
imp 2671 80
imp 2663 2672
all 2673
all 2674
spec 880 700 1065
spec 2675 17 2676
spec 2654 883 2677
spec 2636 123 2678
= 1 897
imp 1189 2680
= 1218 1169
imp 2682 80
all 2683
imp 2684 80
imp 2685 80
imp 1217 2686
imp 2687 80
imp 1195 2688
imp 2689 80
imp 2681 2690
imp 2691 80
= 1516 2618
imp 2693 80
all 2694
imp 2695 80
imp 2696 80
all 2697
imp 2698 80
imp 2692 2699
= 1 1169
imp 342 2701
= 349 1230
imp 2703 80
all 2704
imp 2705 80
imp 2706 80
imp 222 2707
imp 2708 80
imp 348 2709
imp 2710 80
imp 2702 2711
imp 2712 80
+ 1291 295
= 413 2714
imp 2715 80
all 2716
imp 2717 80
imp 2718 80
all 2719
imp 2720 80
imp 2713 2721
all 2722
spec 636 883 1065
spec 2723 700 2724
spec 2700 17 2725
mp 908 2726 1065
mp 2616 2679 2727
subst 2605 425 425 2607 2728
subst 2531 2532 927 2596 2729
mp 2319 2524 2730
intro 2731
intro 2732
intro 2733
gen 2734
gen 2735
gen 2736
gen 2737
gen 2738
gen 2739
gen 2740
mp 956 2308 2741
intro 2742
+ 883 701
+ 830 703
= 2744 2745
imp 2746 80
all 2747
imp 2748 80
imp 2749 80
all 2750
imp 2751 80
+ 747 895
= 1126 2753
imp 2754 80
all 2755
imp 2756 80
imp 2757 80
all 2758
imp 2759 80
* 700 17
+ 883 2761
= 2762 2745
imp 2763 80
all 2764
imp 2765 80
spec 2758 5 1065
spec 2764 1 1065
= 2762 1
+ 438 17
+ 228 2761
+ 2771 108
= 2772 1
+ 439 17
+ 123 701
+ 2775 108
= 2776 1
* 1 228
+ 2778 428
+ 830 701
= 1 2780
= 2780 1
+ 428 2778
* 5 700
+ 2538 2784
= 2785 1
+ 2778 108
+ 17 2787
+ 2784 1
+ 108 2789
+ 2784 109
= 2790 2791
+ 123 8
+ 5 124
= 2793 2794
all 2795
spec 34 17 1065
spec 2796 2778 2797
spec 2792 108 2798
+ 108 2778
+ 17 2800
+ 123 2784
+ 108 2802
= 2803 109
+ 1 123
= 124 2805
spec 15 108 1065
spec 2806 2778 2807
refl 2801
law 2809
subst 2804 2800 2787 2808 2810
+ 2538 1
+ 108 124
= 2812 2813
+ 123 5
+ 2815 1
= 2816 2793
all 2817
spec 23 17 1065
spec 2818 108 2819
spec 2814 2778 2820
subst 2786 2801 2788 2811 2821
subst 2786 2788 2779 2799 2822
+ 2538 701
= 2824 2812
* 1 700
= 703 2826
spec 63 228 1065
spec 2827 1 2828
refl 430
law 2830
subst 2825 429 2778 2829 2831
+ 1 701
= 2780 2833
spec 2806 17 2807
refl 869
law 2836
subst 2834 483 428 2835 2837
subst 2782 430 2783 2832 2838
subst 2782 2783 2779 2823 2839
subst 2781 869 2779 2840 2837
+ 2787 17
+ 2784 123
+ 2843 108
= 2844 1
+ 2778 483
+ 2784 830
= 2847 2789
refl 2846
law 2849
subst 2848 483 428 2835 2850
+ 2843 1
+ 2784 124
= 2852 2853
* 17 886
+ 2855 5
+ 2856 1
+ 2855 8
= 2857 2858
all 2859
spec 23 2778 1065
spec 2860 108 2861
spec 2854 17 2862
subst 2845 2846 2779 2851 2863
+ 1 108
= 2776 2865
= 2775 1
= 2775 124
refl 439
law 2869
subst 2868 429 2778 2829 2870
subst 2867 2800 2787 2808 2871
refl 2774
law 2873
subst 2866 439 2787 2872 2874
subst 2777 2842 2779 2864 2875
subst 2777 2779 869 2841 2876
= 2772 2865
refl 2770
law 2879
subst 2878 438 439 1065 2880
subst 2773 2774 869 2877 2881
* 5 228
+ 2883 425
= 1 2772
+ 2883 123
+ 2886 17
* 17 700
+ 2888 228
+ 2889 108
= 2890 1
+ 2883 129
+ 2888 883
+ 2888 1
= 2893 2894
spec 2568 17 2569
refl 2892
law 2897
subst 2895 129 425 2896 2898
+ 2889 1
+ 2888 2566
= 2900 2901
* 108 886
+ 2903 5
+ 2904 1
+ 2903 8
= 2905 2906
all 2907
spec 23 2883 1065
spec 2908 123 2909
spec 2902 17 2910
subst 2891 2892 2884 2899 2911
= 2771 1
+ 123 2883
spec 2568 2883 2569
= 2771 2566
spec 2827 5 2828
refl 438
law 2918
subst 2916 426 2883 2917 2919
subst 2913 2914 2886 2915 2920
subst 2878 438 2886 2921 2880
subst 2773 2887 2884 2912 2922
subst 2885 2770 2884 2923 2880
+ 425 2883
+ 845 2888
= 2926 1
+ 17 2886
+ 108 2894
+ 2888 109
= 2929 2930
spec 2796 2883 2797
spec 2931 123 2932
+ 17 2914
+ 228 2888
+ 108 2935
= 2936 109
refl 2934
law 2938
subst 2937 2914 2886 2915 2939
+ 845 1
+ 108 2566
= 2941 2942
spec 2818 123 2819
spec 2943 2883 2944
subst 2927 2934 2928 2940 2945
subst 2927 2928 2884 2933 2946
+ 845 2761
= 2948 2941
refl 427
law 2950
subst 2949 426 2883 2917 2951
+ 1 2761
= 2762 2953
refl 868
law 2955
subst 2954 129 425 2896 2956
subst 2769 427 2925 2952 2957
subst 2769 2925 2884 2947 2958
subst 2769 2884 2770 2924 2959
subst 2769 2770 869 2882 2960
mp 870 2768 2961
intro 2962
mp 2766 2767 2963
intro 2964
mp 2760 1065 2965
intro 2966
gen 2967
mp 442 1065 2968
intro 2969
dne 2970
mp 2752 1065 2971
intro 2972
gen 2973
mp 445 1065 2974
intro 2975
dne 2976
intro 2977
gen 2978
gen 2979
gen 2980
gen 2981
mp 881 2743 2982
intro 2983
imp 833 909
= 1145 845
imp 2986 80
all 2987
imp 2988 80
imp 2989 80
imp 1144 2990
imp 2991 80
imp 839 2992
imp 2993 80
imp 2985 2994
imp 2995 80
= 5 845
imp 882 2997
= 915 2309
imp 2999 80
all 3000
imp 3001 80
imp 3002 80
imp 914 3003
imp 3004 80
imp 890 3005
imp 3006 80
imp 2998 3007
imp 3008 80
= 1 845
imp 882 3010
= 934 2309
imp 3012 80
all 3013
imp 3014 80
imp 3015 80
imp 933 3016
imp 3017 80
imp 890 3018
imp 3019 80
imp 3011 3020
imp 3021 80
imp 3022 100
imp 3009 3023
imp 1189 2374
= 1200 2355
imp 3026 80
all 3027
imp 3028 80
imp 3029 80
imp 1199 3030
imp 3031 80
imp 1195 3032
imp 3033 80
imp 3025 3034
imp 3035 80
= 1 2309
imp 1189 3037
= 1218 2355
imp 3039 80
all 3040
imp 3041 80
imp 3042 80
imp 1217 3043
imp 3044 80
imp 1195 3045
imp 3046 80
imp 3038 3047
imp 3048 80
imp 3049 100
imp 3036 3050
all 3051
imp 284 2420
= 296 2400
imp 3054 80
all 3055
imp 3056 80
imp 3057 80
imp 294 3058
imp 3059 80
imp 290 3060
imp 3061 80
imp 3053 3062
imp 3063 80
= 1 2355
imp 284 3065
= 314 2400
imp 3067 80
all 3068
imp 3069 80
imp 3070 80
imp 313 3071
imp 3072 80
imp 290 3073
imp 3074 80
imp 3066 3075
imp 3076 80
imp 3077 100
imp 3064 3078
all 3079
all 3080
spec 330 425 1065
spec 3081 228 3082
spec 3052 1 3083
spec 3024 5 3084
mp 856 3085 1065
* 228 51
+ 3087 5
= 3088 425
imp 3089 80
imp 1144 3090
imp 3091 80
* 700 51
+ 3093 1
= 3094 845
imp 3095 80
imp 933 3096
imp 3097 80
imp 3098 3022
+ 1125 1
= 3100 2309
imp 3101 80
imp 1217 3102
imp 3103 80
imp 3104 3049
all 3105
= 332 2355
imp 3107 80
imp 313 3108
imp 3109 80
imp 3110 3077
all 3111
all 3112
spec 340 425 1065
spec 3113 228 3114
spec 3106 51 3115
spec 3099 5 3116
= 2566 700
imp 3118 80
all 3119
imp 3120 80
= 2545 5
imp 3122 80
all 3123
imp 3124 80
= 250 5
imp 3126 80
all 3127
imp 3128 80
imp 3125 3129
imp 824 3130
= 227 17
imp 3132 80
all 3133
imp 3134 80
= 227 5
imp 3136 80
all 3137
imp 3138 80
imp 104 3139
imp 3135 3140
all 3141
spec 121 6 1065
spec 3142 123 3143
spec 3131 228 3144
s 425
+ 3146 1
= 3147 747
imp 3148 80
all 3149
imp 3150 80
+ 700 5
= 812 3152
imp 3153 80
all 3154
imp 3155 80
imp 3156 824
s 2815
+ 3158 1
= 3159 18
imp 3160 80
all 3161
imp 3162 80
imp 3163 3135
all 3164
spec 819 5 1065
spec 3165 123 3166
spec 3157 108 3167
s 845
+ 3169 1
= 3170 5
imp 3171 80
all 3172
imp 3173 80
= 1 747
refl 830
law 3176
subst 3175 830 228 1065 3177
= 108 1
spec 2806 5 2807
= 1 129
refl 131
law 3182
subst 3181 131 17 1065 3183
subst 3179 131 510 3180 3184
subst 933 17 510 3185 1065
subst 3174 228 830 3178 3186
mp 3151 3168 3187
mp 674 3145 3188
= 2566 229
imp 3190 80
all 3191
imp 3192 80
s 700
= 2545 3194
imp 3195 80
all 3196
imp 3197 80
+ 3194 1
= 3199 5
imp 3200 80
all 3201
imp 3202 80
imp 3203 3125
imp 3198 3204
= 2557 17
imp 3206 80
all 3207
imp 3208 80
= 2557 5
imp 3210 80
all 3211
imp 3212 80
imp 104 3213
imp 3209 3214
all 3215
spec 121 123 1065
spec 3216 226 3217
spec 3205 228 3218
spec 98 123 1065
mp 3193 3219 3220
mp 829 3221 1065
mp 3121 3189 3222
mp 1144 1065 3223
+ 3093 17
= 3225 1
= 1426 1
+ 830 5
+ 747 17
= 3229 1
+ 5 830
+ 17 747
= 3232 1
+ 131 123
+ 129 228
= 3235 2567
refl 3234
law 3237
subst 3236 131 17 1065 3238
+ 5 2538
= 1 3235
= 3235 1
+ 510 123
+ 425 1
+ 17 124
= 3244 3245
+ 108 8
= 155 3247
all 3248
spec 23 5 1065
spec 3249 108 3250
spec 3246 123 3251
subst 3236 131 510 3180 3238
subst 3242 3243 3240 3252 3253
subst 3241 3234 3240 3254 3238
= 3232 25
refl 3231
law 3257
subst 3256 830 2538 2570 3258
subst 3233 3240 3234 3255 3259
subst 3233 3234 425 3239 3260
= 1 3232
subst 3262 3231 3240 3259 3258
+ 2538 5
+ 2535 17
= 3265 1
+ 5 123
+ 108 3267
+ 123 25
= 3269 3245
+ 5 2566
= 2583 3271
all 3272
spec 34 108 1065
spec 3273 5 3274
spec 3270 123 3275
+ 108 2815
+ 123 767
= 3278 124
spec 2568 5 2569
refl 3277
law 3281
subst 3279 2815 3267 3280 3282
+ 2535 1
+ 123 2566
= 3284 3285
spec 2585 123 2586
spec 3286 5 3287
subst 3266 3277 3268 3283 3288
subst 3266 3268 3240 3276 3289
= 3229 42
refl 3228
law 3292
subst 3291 830 2538 2570 3293
subst 3230 3264 3240 3290 3294
subst 3230 3240 3231 3263 3295
subst 3230 3231 425 3261 3296
= 1426 42
refl 2581
law 3299
subst 3298 228 830 3178 3300
subst 3227 3228 425 3297 3301
+ 5 228
= 1 1426
spec 2547 5 2548
subst 3304 2581 3303 3305 3300
= 3225 42
spec 53 228 1065
refl 3088
law 3309
subst 3307 3087 228 3308 3310
subst 3226 2581 3303 3305 3311
subst 3226 3303 2581 3306 3312
subst 3226 2581 425 3302 3313
mp 3089 3224 3314
intro 3315
mp 3092 3117 3316
mp 2996 3086 3317
intro 3318
intro 3319
intro 3320
intro 3321
intro 3322
gen 3323
gen 3324
gen 3325
gen 3326
gen 3327
gen 3328
mp 867 2984 3329
intro 3330
+ 249 5
+ 3332 1
= 3333 18
imp 3334 80
all 3335
imp 3336 80
+ 226 5
+ 3338 1
= 3339 131
imp 3340 80
all 3341
imp 3342 80
= 227 108
imp 3344 80
all 3345
imp 3346 80
imp 3343 3347
+ 229 5
+ 3349 1
= 3350 18
imp 3351 80
all 3352
imp 3353 80
= 825 17
imp 3355 80
all 3356
imp 3357 80
imp 3354 3358
all 3359
spec 162 164 1065
spec 3360 5 3361
spec 3348 1 3362
= 3333 811
imp 3364 80
all 3365
imp 3366 80
+ 226 17
+ 3368 1
s 129
= 3369 3370
imp 3371 80
all 3372
imp 3373 80
+ 3370 1
= 3375 5
imp 3376 80
all 3377
imp 3378 80
= 3369 5
imp 3380 80
all 3381
imp 3382 80
imp 3379 3383
imp 3374 3384
+ 229 108
+ 3386 1
= 3387 17
imp 3388 80
all 3389
imp 3390 80
= 3387 5
imp 3392 80
all 3393
imp 3394 80
imp 104 3395
imp 3391 3396
all 3397
s 25
spec 121 165 1065
spec 3398 3399 3400
spec 3385 8 3401
= 165 3399
= 3332 1
imp 3404 3383
spec 106 165 1065
spec 3405 3399 3406
s 109
= 250 3408
spec 11 17 1065
spec 3409 1 3410
mp 3403 3407 3411
mp 3367 3402 3412
mp 816 3413 1065
mp 3337 3363 3414
intro 3415
gen 3416
gen 3417
gen 3418
mp 820 3331 3419
intro 3420
= 452 1785
imp 3422 80
all 3423
imp 3424 80
imp 3425 80
all 3426
imp 3427 80
imp 3428 792
imp 792 3428
imp 3430 80
imp 3429 3431
= 5 17
imp 724 3433
= 754 108
imp 3435 80
all 3436
imp 3437 80
imp 3438 80
imp 753 3439
imp 3440 80
imp 730 3441
imp 3442 80
imp 3434 3443
imp 3444 80
+ 700 429
= 438 3446
imp 3447 80
all 3448
imp 3449 80
imp 3450 80
all 3451
imp 3452 80
imp 3453 100
imp 100 3453
imp 3455 80
imp 3454 3456
imp 3457 80
imp 2190 3458
imp 3445 3459
+ 886 703
= 702 3461
imp 3462 80
all 3463
imp 3464 80
imp 3465 80
all 3466
imp 3467 80
imp 3468 100
imp 100 3468
imp 3470 80
imp 3469 3471
imp 3472 80
imp 2207 3473
imp 686 3474
all 3475
= 5 123
imp 833 3477
= 1145 228
imp 3479 80
all 3480
imp 3481 80
imp 3482 80
imp 1144 3483
imp 3484 80
imp 839 3485
imp 3486 80
imp 3478 3487
imp 3488 80
= 1406 1956
imp 3490 80
all 3491
imp 3492 80
imp 3493 80
all 3494
imp 3495 80
imp 3496 100
imp 100 3496
imp 3498 80
imp 3497 3499
imp 3500 80
imp 1954 3501
imp 3489 3502
all 3503
all 3504
spec 2015 5 2016
spec 3505 108 3506
spec 3476 1 3507
spec 3460 5 3508
mp 804 3509 1065
mp 307 3510 1065
mp 3429 1065 1065
intro 3512
intro 3513
mp 3432 3511 3514
intro 3515
dne 3516
= 1772 3446
imp 3518 80
all 3519
imp 3520 80
imp 3521 80
all 3522
imp 3523 80
imp 2190 3524
imp 342 1092
= 349 700
imp 3527 80
all 3528
imp 3529 80
imp 3530 80
imp 222 3531
imp 3532 80
imp 348 3533
imp 3534 80
imp 3526 3535
imp 3536 80
+ 886 295
= 413 3538
imp 3539 80
all 3540
imp 3541 80
imp 3542 80
all 3543
imp 3544 80
imp 3537 3545
all 3546
spec 636 108 1065
spec 3547 17 3548
spec 3525 5 3549
mp 307 3550 1065
mp 3428 3517 3551
intro 3552
intro 3553
gen 3554
gen 3555
gen 3556
gen 3557
mp 810 3421 3558
intro 3559
+ 886 123
+ 3561 426
+ 2357 429
= 3562 3563
imp 3564 80
all 3565
imp 3566 80
imp 3567 80
all 3568
imp 3569 80
imp 3570 792
imp 792 3570
imp 3572 80
imp 3571 3573
= 5 771
imp 665 3575
= 675 3561
imp 3577 80
all 3578
imp 3579 80
imp 3580 80
imp 674 3581
imp 3582 80
imp 670 3583
imp 3584 80
imp 3576 3585
imp 3586 80
= 1 755
imp 665 3588
= 688 2357
imp 3590 80
all 3591
imp 3592 80
imp 3593 80
imp 264 3594
imp 3595 80
imp 670 3596
imp 3597 80
imp 3589 3598
imp 3599 80
+ 1170 228
+ 3601 701
+ 2402 703
= 3602 3603
imp 3604 80
all 3605
imp 3606 80
imp 3607 80
all 3608
imp 3609 80
imp 3610 100
imp 100 3610
imp 3612 80
imp 3611 3613
imp 3614 80
imp 3600 3615
imp 3587 3616
= 5 3561
imp 833 3618
= 1145 3601
imp 3620 80
all 3621
imp 3622 80
imp 3623 80
imp 1144 3624
imp 3625 80
imp 839 3626
imp 3627 80
imp 3619 3628
imp 3629 80
= 1 2357
imp 833 3631
= 844 2402
imp 3633 80
all 3634
imp 3635 80
imp 3636 80
imp 843 3637
imp 3638 80
imp 839 3639
imp 3640 80
imp 3632 3641
imp 3642 80
+ 1231 700
+ 3644 1125
+ 1231 1170
+ 3646 895
= 3645 3647
imp 3648 80
all 3649
imp 3650 80
imp 3651 80
all 3652
imp 3653 80
imp 3654 100
imp 100 3654
imp 3656 80
imp 3655 3657
imp 3658 80
imp 3643 3659
imp 3630 3660
all 3661
= 5 3601
imp 882 3663
= 915 3644
imp 3665 80
all 3666
imp 3667 80
imp 3668 80
imp 914 3669
imp 3670 80
imp 890 3671
imp 3672 80
imp 3664 3673
imp 3674 80
+ 1292 886
+ 3676 1171
= 3677 1998
imp 3678 80
all 3679
imp 3680 80
imp 3681 80
all 3682
imp 3683 80
imp 3684 100
imp 100 3684
imp 3686 80
imp 3685 3687
imp 3688 80
imp 1996 3689
imp 3675 3690
all 3691
all 3692
imp 1189 285
= 1200 123
imp 3695 80
all 3696
imp 3697 80
imp 3698 80
imp 1199 3699
imp 3700 80
imp 1195 3701
imp 3702 80
imp 3694 3703
imp 3704 80
imp 1189 343
= 1218 108
imp 3707 80
all 3708
imp 3709 80
imp 3710 80
imp 1217 3711
imp 3712 80
imp 1195 3713
imp 3714 80
imp 3706 3715
imp 3716 80
+ 123 1234
= 2617 3718
imp 3719 80
all 3720
imp 3721 80
imp 3722 80
all 3723
imp 3724 80
imp 3725 100
imp 100 3725
imp 3727 80
imp 3726 3728
imp 3729 80
imp 3717 3730
imp 3705 3731
all 3732
all 3733
all 3734
spec 722 108 1065
spec 3735 767 3736
spec 3693 747 3737
spec 3662 1 3738
spec 3617 5 3739
mp 782 3740 1065
mp 766 3741 1065
mp 3571 1065 1065
intro 3743
intro 3744
mp 3574 3742 3745
intro 3746
dne 3747
+ 17 228
+ 3749 701
+ 17 886
+ 3751 703
= 3750 3752
imp 3753 80
all 3754
imp 3755 80
imp 3756 80
all 3757
imp 3758 80
imp 3468 3759
+ 108 895
= 1406 3761
imp 3762 80
all 3763
imp 3764 80
imp 3765 80
all 3766
imp 3767 80
+ 17 700
+ 3769 1125
+ 428 895
= 3770 3771
imp 3772 80
all 3773
imp 3774 80
imp 3775 80
all 3776
imp 3777 80
imp 3768 3778
all 3779
+ 108 1173
= 2608 3781
imp 3782 80
all 3783
imp 3784 80
imp 3785 80
all 3786
imp 3787 80
+ 425 1171
+ 428 1173
= 3789 3790
imp 3791 80
all 3792
imp 3793 80
imp 3794 80
all 3795
imp 3796 80
imp 3788 3797
all 3798
all 3799
spec 478 108 1065
spec 3800 17 3801
spec 3780 123 3802
spec 3760 228 3803
+ 17 701
= 3805 3461
imp 3806 80
all 3807
imp 3808 80
imp 3809 80
all 3810
imp 3811 80
imp 2207 3812
spec 1577 108 1578
spec 3813 17 3814
mp 746 3815 1065
mp 3453 3804 3816
mp 3570 3748 3817
subst 792 1 5 3818 2274
intro 3819
intro 3820
intro 3821
gen 3822
gen 3823
gen 3824
gen 3825
gen 3826
gen 3827
mp 791 3560 3828
intro 3829
imp 665 80
+ 108 701
+ 17 703
= 3832 3833
imp 3834 80
all 3835
imp 3836 80
imp 3837 80
all 3838
imp 3839 80
+ 123 1125
+ 17 895
= 3841 3842
imp 3843 80
all 3844
imp 3845 80
imp 3846 80
all 3847
imp 3848 80
imp 843 272
imp 824 3850
imp 3849 3851
+ 108 1171
= 3853 1387
imp 3854 80
all 3855
imp 3856 80
imp 3857 80
all 3858
imp 3859 80
imp 933 100
imp 914 3861
imp 3860 3862
all 3863
spec 524 123 1065
spec 3864 5 3865
spec 3852 1 3866
= 702 3833
imp 3868 80
all 3869
imp 3870 80
imp 3871 80
all 3872
imp 3873 80
+ 228 703
= 3832 3875
imp 3876 80
all 3877
imp 3878 80
imp 3879 80
all 3880
imp 3881 80
= 3841 1483
imp 3883 80
all 3884
imp 3885 80
imp 3886 80
all 3887
imp 3888 80
= 1406 3842
imp 3890 80
all 3891
imp 3892 80
imp 3893 80
all 3894
imp 3895 80
imp 3896 3849
imp 3889 3897
= 1997 3781
imp 3899 80
all 3900
imp 3901 80
imp 3902 80
all 3903
imp 3904 80
= 1997 1387
imp 3906 80
all 3907
imp 3908 80
imp 3909 80
all 3910
imp 3911 80
imp 3860 3912
imp 3905 3913
all 3914
+ 123 1232
= 3916 1437
imp 3917 80
all 3918
imp 3919 80
imp 3920 80
all 3921
imp 3922 80
= 3916 1508
imp 3924 80
all 3925
imp 3926 80
imp 3927 80
all 3928
imp 3929 80
imp 1515 3930
imp 3923 3931
all 3932
all 3933
spec 546 123 1065
spec 3934 5 3935
spec 3915 108 3936
spec 3898 1 3937
imp 833 1794
= 844 228
imp 3940 80
all 3941
imp 3942 80
imp 3943 80
imp 843 3944
imp 3945 80
imp 839 3946
imp 3947 80
imp 3939 3948
imp 3949 80
+ 17 1125
= 3951 1483
imp 3952 80
all 3953
imp 3954 80
imp 3955 80
all 3956
imp 3957 80
imp 3950 3958
spec 3547 123 3548
spec 3959 5 3960
mp 686 3961 1065
mp 3882 3938 3962
= 2775 3833
imp 3964 80
all 3965
imp 3966 80
imp 3967 80
all 3968
imp 3969 80
= 1482 3842
imp 3971 80
all 3972
imp 3973 80
imp 3974 80
all 3975
imp 3976 80
imp 3977 3896
imp 1414 3978
= 1415 3781
imp 3980 80
all 3981
imp 3982 80
imp 3983 80
all 3984
imp 3985 80
= 1415 1387
imp 3987 80
all 3988
imp 3989 80
imp 3990 80
all 3991
imp 3992 80
imp 3860 3993
imp 3986 3994
all 3995
spec 3934 108 3935
spec 3996 17 3997
spec 3979 1 3998
mp 711 3999 1065
= 3805 704
imp 4001 80
all 4002
imp 4003 80
imp 4004 80
all 4005
imp 4006 80
+ 108 1125
= 4008 3842
imp 4009 80
all 4010
imp 4011 80
imp 4012 80
all 4013
imp 4014 80
= 3951 3761
imp 4016 80
all 4017
imp 4018 80
imp 4019 80
all 4020
imp 4021 80
imp 4015 4022
= 1395 3781
imp 4024 80
all 4025
imp 4026 80
imp 4027 80
all 4028
imp 4029 80
imp 3860 4030
all 4031
spec 473 123 1065
spec 4032 1 4033
spec 4023 17 4034
imp 833 308
= 844 123
imp 4037 80
all 4038
imp 4039 80
imp 4040 80
imp 843 4041
imp 4042 80
imp 839 4043
imp 4044 80
imp 4036 4045
imp 4046 80
= 3951 1407
imp 4048 80
all 4049
imp 4050 80
imp 4051 80
all 4052
imp 4053 80
imp 4047 4054
spec 1816 123 1817
spec 4055 1 4056
mp 699 4057 1065
mp 4007 4035 4058
mp 3970 4000 4059
mp 3874 3963 4060
mp 3840 3867 4061
mp 683 1065 1065
intro 4063
intro 4064
mp 685 1065 4065
intro 4066
dne 4067
= 0 123
imp 4069 80
= 2 228
imp 4071 80
all 4072
imp 4073 80
spec 2166 123 2167
spec 93 123 1065
mp 4074 4075 4076
subst 187 0 123 1065 2115
mp 665 1065 4078
intro 4079
mp 4070 4077 4080
mp 670 4068 4081
mp 674 1065 1065
intro 4083
intro 4084
mp 681 4082 4085
intro 4086
dne 4087
mp 674 4062 4088
mp 696 1065 1065
intro 4090
intro 4091
mp 698 1065 4092
intro 4093
dne 4094
mp 670 4095 4081
mp 264 1065 1065
intro 4097
intro 4098
mp 694 4096 4099
intro 4100
dne 4101
mp 264 4089 4102
mp 100 1065 4103
intro 4104
= 123 1
mp 687 1065 1065
intro 4107
intro 4108
mp 698 1065 4109
intro 4110
dne 4111
mp 665 4112 1065
subst 792 1 17 4113 2274
+ 228 648
+ 123 48
= 4115 4116
imp 4117 80
all 4118
imp 4119 80
imp 4120 80
all 4121
imp 4122 80
= 108 17
imp 4123 4124
imp 4124 4123
imp 4126 80
imp 4125 4127
+ 700 648
= 4129 650
imp 4130 80
all 4131
imp 4132 80
imp 4133 80
all 4134
imp 4135 80
imp 4136 4106
imp 4106 4136
imp 4138 80
imp 4137 4139
imp 4140 80
spec 663 108 1065
spec 4141 17 4142
mp 4125 1065 1065
intro 4144
intro 4145
mp 4128 4143 4146
intro 4147
dne 4148
+ 700 66
+ 228 67
= 4150 4151
imp 4152 80
all 4153
imp 4154 80
imp 4155 80
all 4156
imp 4157 80
subst 4158 123 0 1065 1065
mp 4123 4149 4159
subst 4106 17 1 4114 4160
mp 666 1065 1065
intro 4162
intro 4163
mp 685 1065 4164
intro 4165
dne 4166
mp 665 4167 1065
subst 272 108 1 4161 4168
mp 100 1065 4169
intro 4170
mp 3831 4105 4171
intro 4172
dne 4173
intro 4174
mp 712 1065 4175
= 3832 704
imp 4177 80
all 4178
imp 4179 80
imp 4180 80
all 4181
imp 4182 80
+ 108 703
= 702 4184
imp 4185 80
all 4186
imp 4187 80
imp 4188 80
all 4189
imp 4190 80
imp 3849 3896
imp 3496 4192
spec 3996 5 3997
spec 4193 17 4194
= 3951 1956
imp 4196 80
all 4197
imp 4198 80
imp 4199 80
all 4200
imp 4201 80
imp 3849 4202
spec 4032 5 4033
spec 4203 108 4204
mp 3882 4205 3962
mp 4191 4195 4206
subst 343 5 1 1065 2266
subst 4054 1 5 4208 4058
mp 4183 4207 4209
intro 4210
mp 713 4176 4211
intro 4212
intro 4213
intro 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 723 3830 4220
intro 4221
* 0 17
+ 123 4223
= 4224 1
= 649 1
+ 17 0
add0 17
law 4228
= 649 109
spec 49 1 1065
refl 650
law 4232
subst 4230 48 0 4231 4233
subst 4226 4227 17 4229 4234
subst 4225 650 17 4235 1065
= 1 4224
+ 108 0
add0 108
law 4239
= 4224 124
spec 49 5 1065
refl 649
law 4243
subst 4241 648 0 4242 4244
subst 4225 4238 108 4240 4245
subst 4237 649 108 4246 4244
subst 4106 649 17 4236 4247
mp 4124 1065 4248
intro 4249
gen 4250
mp 653 1065 4251
intro 4252
dne 4253
mp 37 1065 4254
intro 4255
gen 4256
mp 656 1065 4257
intro 4258
dne 4259
intro 4260
mp 658 1065 4261
+ 123 648
= 4263 650
imp 4264 80
all 4265
imp 4266 80
imp 4267 80
all 4268
imp 4269 80
+ 17 648
= 4271 650
imp 4272 80
all 4273
imp 4274 80
imp 4275 80
all 4276
imp 4277 80
spec 646 0 1065
spec 4278 5 4279
subst 4270 5 1 1065 4280
intro 4281
mp 659 4262 4282
intro 4283
gen 4284
gen 4285
mp 664 4222 4286
intro 4287
+ 5 2123
+ 5 67
= 4289 4290
imp 4291 80
all 4292
imp 4293 80
spec 643 0 1065
+ 1 2119
= 4296 4296
spec 4292 0 1065
refl 4296
law 4299
mp 4297 4298 4300
intro 4301
mp 4294 4295 4302
intro 4303
gen 4304
gen 4305
mp 647 4288 4306
intro 4307
+ 144 1
= 4309 123
imp 4310 80
imp 584 4311
imp 4312 80
imp 4313 80
all 4314
imp 4315 80
imp 290 4316
imp 4317 80
imp 1826 4318
imp 4319 80
imp 4320 80
all 4321
= 332 228
imp 4323 80
imp 313 4324
imp 4325 80
imp 4326 80
all 4327
imp 4328 80
imp 348 4329
imp 4330 80
imp 603 4331
imp 4332 80
imp 4333 80
all 4334
imp 4335 80
spec 611 17 1065
spec 4336 5 4337
spec 3426 1 1065
+ 108 2123
= 4290 4340
spec 628 0 1065
= 413 1
+ 144 17
= 4344 1
* 108 0
+ 123 4346
= 1 4347
= 4347 1
= 4347 124
mul0 17
law 4351
refl 4340
law 4353
subst 4350 2123 0 4352 4354
subst 4349 4238 108 4240 4355
subst 4348 4340 108 4356 4354
= 143 228
imp 4358 80
imp 264 4359
imp 4360 80
imp 4361 80
all 4362
imp 4363 80
imp 730 4364
imp 4365 80
imp 2092 4366
imp 4367 80
imp 2190 4310
imp 4368 4369
imp 665 342
* 228 17
+ 4372 1
= 4373 700
imp 4374 80
imp 843 4375
imp 4376 80
imp 4377 80
all 4378
imp 4379 80
imp 670 4380
imp 4381 80
imp 4371 4382
imp 4383 80
imp 2207 267
imp 4384 4385
all 4386
= 586 886
imp 4388 80
imp 584 4389
imp 4390 80
imp 4391 80
all 4392
imp 4393 80
imp 290 4394
imp 4395 80
imp 580 4396
imp 4397 80
imp 2225 2210
imp 4398 4399
all 4400
all 4401
spec 624 108 1065
spec 4402 17 4403
spec 4387 1 4404
spec 4370 5 4405
mp 4320 4406 1065
mp 307 4407 1065
subst 4345 108 4340 4357 4408
* 1 17
+ 4410 5
= 1 4344
= 4344 42
* 1 108
= 295 4414
spec 63 17 1065
spec 4415 1 4416
refl 349
law 4418
subst 4413 67 4410 4417 4419
subst 4412 349 4411 4420 4419
+ 5 4410
spec 2296 4410 2297
= 413 25
refl 4290
law 4425
subst 4424 67 4410 4417 4426
subst 4343 4422 4411 4423 4427
subst 4343 4411 349 4421 4428
subst 4343 349 4340 4409 4429
mp 4341 4342 4430
intro 4431
mp 630 4339 4432
intro 4433
mp 3428 1065 4434
intro 4435
gen 4436
mp 4322 4338 4437
intro 4438
dne 4439
intro 4440
gen 4441
gen 4442
gen 4443
mp 637 4308 4444
intro 4445
imp 284 80
imp 724 284
+ 255 1
= 4449 228
imp 4450 80
imp 264 4451
imp 4452 80
imp 4453 80
all 4454
imp 4455 80
imp 730 4456
imp 4457 80
imp 4448 4458
imp 4459 80
imp 2190 590
imp 4460 4461
imp 730 4462
imp 2207 270
imp 4384 4464
imp 670 4465
all 4466
imp 2225 2213
imp 4398 4468
imp 290 4469
all 4470
all 4471
spec 618 108 1065
spec 4472 17 4473
spec 4467 5 4474
spec 4463 1 4475
= 0 17
imp 4477 80
= 2 108
imp 4479 80
all 4480
imp 4481 80
spec 2166 17 2167
spec 93 17 1065
mp 4482 4483 4484
subst 187 0 17 1065 2115
mp 284 1065 4486
intro 4487
mp 4478 4485 4488
mp 290 4476 4489
mp 597 4490 1065
mp 325 4491 1065
mp 333 1065 1065
intro 4493
intro 4494
mp 335 4492 4495
intro 4496
dne 4497
mp 333 1065 4498
intro 4499
+ 585 5
= 4501 1
mp 309 1065 1065
intro 4503
intro 4504
mp 324 1065 4505
intro 4506
dne 4507
mp 284 4508 1065
spec 3 1 1065
= 4501 13
= 585 1
= 585 4410
subst 4513 17 0 1065 1735
subst 4512 648 0 4242 4514
refl 332
law 4516
subst 4511 66 0 4515 4517
subst 4502 2 1 4510 4518
subst 4502 1 108 4509 4519
mp 333 1065 4520
intro 4521
mp 4447 4500 4522
intro 4523
dne 4524
intro 4525
intro 4526
gen 4527
gen 4528
gen 4529
gen 4530
mp 625 4446 4531
intro 4532
mp 594 1065 1065
intro 4534
intro 4535
mp 596 1065 4536
intro 4537
dne 4538
mp 290 4539 1065
= 4501 123
imp 4541 80
imp 753 4542
imp 4543 80
= 754 228
imp 4545 80
all 4546
imp 4547 80
imp 4548 80
imp 753 4549
imp 4550 80
imp 254 4546
imp 4552 80
+ 1699 1
= 4554 700
imp 4555 80
imp 843 4556
imp 4557 80
imp 3433 80
imp 3179 4559
+ 255 5
= 4561 228
imp 4562 80
imp 674 4563
imp 4564 80
+ 1699 17
= 4566 700
imp 4567 80
imp 824 4568
imp 4569 80
+ 426 1
= 4571 700
imp 4572 80
imp 843 4573
imp 4574 80
= 123 5
imp 4576 273
imp 4577 80
imp 4575 4578
imp 4570 4579
= 227 886
imp 4581 80
all 4582
imp 4583 80
* 700 228
+ 4585 108
= 4586 886
imp 4587 80
imp 4584 4588
imp 4589 80
+ 701 1
= 4591 886
imp 4592 80
imp 933 4593
imp 4594 80
= 228 5
imp 3179 80
imp 4596 4597
imp 4598 80
imp 4595 4599
imp 4590 4600
all 4601
* 886 700
+ 4603 17
= 4604 1170
imp 4605 80
imp 2329 4606
imp 4607 80
= 3100 1170
imp 4609 80
imp 1217 4610
imp 4611 80
= 700 5
imp 4613 273
imp 4614 80
imp 4612 4615
imp 4608 4616
all 4617
all 4618
= 250 1231
imp 4620 80
all 4621
imp 4622 80
* 1170 108
+ 4624 17
= 4625 1231
imp 4626 80
imp 4623 4627
imp 4628 80
+ 1171 1
= 4630 1231
imp 4631 80
imp 1278 4632
imp 4633 80
imp 4634 275
imp 4629 4635
all 4636
all 4637
all 4638
= 256 1292
imp 4640 80
imp 254 4641
imp 4642 80
= 266 1292
imp 4644 80
imp 264 4645
imp 4646 80
imp 4647 275
imp 4643 4648
all 4649
all 4650
all 4651
all 4652
spec 282 228 1065
spec 4653 123 4654
spec 4639 108 4655
spec 4619 5 4656
spec 4602 1 4657
spec 4580 17 4658
mp 4565 4659 1065
mp 4553 4660 1065
mp 3433 1065 1065
intro 4662
intro 4663
mp 4560 4661 4664
intro 4665
dne 4666
subst 4558 5 17 4667 1065
intro 4668
mp 254 1065 1065
mp 4545 4670 1065
intro 4671
mp 4553 4669 4672
mp 260 1065 4673
intro 4674
gen 4675
mp 4547 1065 4676
intro 4677
dne 4678
intro 4679
mp 4548 1065 1065
intro 4681
intro 4682
mp 4550 1065 4683
intro 4684
dne 4685
mp 4548 4680 4686
intro 4687
mp 753 1065 1065
intro 4689
intro 4690
mp 4550 1065 4691
intro 4692
dne 4693
mp 753 4688 4694
intro 4695
imp 724 3477
imp 730 4551
imp 4698 80
imp 4697 4699
mp 4698 1065 1065
intro 4701
intro 4702
mp 4700 1065 4703
intro 4704
dne 4705
mp 730 4706 1065
mp 4551 4696 4707
intro 4708
mp 587 1065 1065
intro 4710
intro 4711
mp 589 1065 4712
intro 4713
dne 4714
mp 587 4709 4715
intro 4716
mp 584 1065 1065
intro 4718
intro 4719
mp 589 1065 4720
intro 4721
dne 4722
mp 584 4717 4723
intro 4724
mp 590 4725 1065
mp 4544 1065 4726
intro 4727
gen 4728
mp 592 4540 4729
intro 4730
dne 4731
intro 4732
intro 4733
intro 4734
gen 4735
gen 4736
gen 4737
gen 4738
mp 619 4533 4739
intro 4740
imp 4322 80
imp 270 80
all 4743
imp 4744 80
imp 730 4745
imp 4746 80
imp 1845 4747
imp 4748 80
imp 4749 80
all 4750
imp 4751 80
spec 4750 5 1065
imp 590 4460
imp 270 4384
all 4755
imp 2213 4398
all 4757
all 4758
spec 601 108 1065
spec 4759 17 4760
spec 4756 5 4761
spec 4754 1 4762
mp 336 4763 1065
mp 597 4753 4764
intro 4765
mp 4752 1065 4766
intro 4767
gen 4768
mp 572 1065 4769
intro 4770
dne 4771
mp 4742 1065 4772
intro 4773
gen 4774
mp 575 2175 4775
intro 4776
dne 4777
mp 610 1065 4778
intro 4779
imp 187 2065
+ 2119 1
= 4782 17
imp 4783 80
imp 222 4784
imp 4785 80
imp 4786 80
all 4787
imp 4788 80
imp 216 4789
imp 4790 80
imp 4781 4791
imp 4792 80
spec 608 0 1065
mp 4781 1065 2116
mp 4790 4795 2279
intro 4796
mp 4793 4794 4797
intro 4798
mp 610 1065 4799
intro 4800
mp 188 4780 4801
intro 4802
dne 4803
gen 4804
gen 4805
mp 612 4741 4806
intro 4807
spec 2269 17 2270
= 212 164
imp 4810 80
all 4811
imp 4812 80
imp 182 216
imp 4813 4814
imp 104 216
imp 348 4816
all 4817
spec 121 51 1065
spec 4818 189 4819
spec 4815 17 4820
imp 93 551
spec 171 0 1065
spec 4822 1 4823
mp 93 4824 2169
mp 551 4821 4825
mp 313 1065 1065
intro 4827
intro 4828
mp 335 1065 4829
intro 4830
dne 4831
mp 313 4826 4832
mp 290 4809 4833
refl 17
law 4835
subst 308 17 0 1065 4836
mp 4477 4834 4837
intro 4838
dne 4839
intro 4840
mp 580 1065 4841
spec 591 1 1065
mp 336 4843 1065
intro 4844
intro 4845
mp 594 4842 4846
intro 4847
intro 4848
gen 4849
gen 4850
gen 4851
gen 4852
mp 602 4808 4853
intro 4854
spec 217 1 1065
mp 216 4856 1065
imp 4316 80
all 4858
imp 4859 80
imp 4329 80
all 4861
imp 4862 80
subst 343 5 189 1065 2266
= 7 164
imp 4865 80
all 4866
imp 4867 80
* 164 1
+ 4869 5
= 4870 123
imp 4871 80
all 4872
imp 4873 80
imp 4874 80
imp 4868 4875
imp 4876 80
imp 4877 80
all 4878
spec 569 1 1065
spec 568 17 4880
= 7 226
imp 4882 80
all 4883
imp 4884 80
* 249 5
+ 4886 1
= 4887 228
imp 4888 80
imp 4885 4889
imp 4890 80
imp 4891 80
all 4892
imp 4893 80
imp 4894 80
all 4895
imp 4896 80
= 7 229
imp 4898 80
all 4899
imp 4900 80
+ 234 1
= 4902 700
imp 4903 80
imp 4901 4904
imp 4905 80
imp 4906 80
all 4907
imp 4908 80
imp 4909 80
all 4910
imp 4911 80
spec 4910 1 1065
= 165 249
imp 4914 80
all 4915
imp 4916 80
imp 4917 4872
imp 4918 80
spec 4892 5 1065
mp 4917 1065 1065
mp 4871 4921 1065
intro 4922
mp 4919 4920 4923
intro 4924
mp 4894 4913 4925
intro 4926
mp 4912 1065 4927
intro 4928
gen 4929
mp 4873 1065 4930
intro 4931
dne 4932
intro 4933
mp 4874 1065 1065
intro 4935
intro 4936
mp 4876 1065 4937
intro 4938
dne 4939
mp 4874 4934 4940
intro 4941
mp 4868 1065 1065
intro 4943
intro 4944
mp 4876 1065 4945
intro 4946
dne 4947
mp 4868 4942 4948
intro 4949
mp 4877 4950 1065
mp 4897 1065 4951
intro 4952
gen 4953
mp 4879 4881 4954
intro 4955
dne 4956
subst 4863 189 5 4864 4957
mp 4860 1065 4958
intro 4959
gen 4960
mp 192 4857 4961
intro 4962
dne 4963
intro 4964
gen 4965
gen 4966
mp 579 4855 4967
intro 4968
= 558 164
imp 4970 80
all 4971
imp 4972 80
imp 4973 80
imp 556 4974
imp 4975 80
imp 4976 80
all 4977
imp 4978 80
imp 568 4979
all 4980
= 4870 0
imp 4982 80
all 4983
imp 4984 80
imp 4985 80
imp 4868 4986
imp 4987 80
imp 4988 80
all 4989
imp 4990 80
ind 568
+ 55 0
= 4993 0
imp 4994 80
all 4995
imp 4996 80
imp 4997 80
imp 551 4998
imp 4999 80
spec 4989 0 1065
spec 551 1 1065
mp 551 1065 5002
* 189 0
+ 5004 0
= 5005 0
spec 4995 0 1065
* 6 0
+ 5008 0
= 5009 1
mul0 189
law 5011
add0 5004
law 5013
subst 5010 5004 0 5012 5014
mp 5006 5007 5015
intro 5016
mp 4997 5003 5017
intro 5018
mp 5000 5001 5019
intro 5020
mp 4991 4992 5021
+ 237 5
= 5023 249
imp 5024 80
all 5025
imp 5026 80
imp 5027 80
imp 4885 5028
imp 5029 80
imp 5030 80
all 5031
imp 5032 80
mp 562 1065 1065
intro 5034
intro 5035
mp 564 1065 5036
intro 5037
dne 5038
* 229 1
+ 5040 5
= 5041 226
imp 5042 80
all 5043
imp 5044 80
imp 5045 80
imp 4901 5046
imp 5047 80
imp 5048 80
all 5049
imp 5050 80
= 6 249
imp 5052 80
s 164
+ 5054 1
= 5055 226
imp 5056 80
all 5057
imp 5058 80
+ 237 164
= 5060 249
imp 5061 80
all 5062
imp 5063 80
imp 5064 80
imp 5059 5065
imp 5066 80
spec 5049 6 1065
= 165 226
imp 5069 80
all 5070
imp 5071 80
= 164 1
imp 5073 80
s 249
+ 5075 1
= 5076 5
imp 5077 80
all 5078
imp 5079 80
imp 5074 5080
imp 3129 5081
spec 206 6 1065
spec 5082 249 5083
mp 5072 5084 1065
mp 5053 5085 1065
mp 5059 1065 5086
+ 557 6
= 5088 164
spec 5062 1 1065
+ 234 164
= 5091 1
s 558
+ 234 17
s 5094
= 5095 189
refl 5093
law 5097
subst 5096 558 17 1065 5098
addS 557 5
law 5100
subst 5092 5093 164 5099 5101
mp 5089 5090 5102
intro 5103
mp 5064 5087 5104
intro 5105
mp 5067 5068 5106
intro 5107
mp 5051 1065 5108
intro 5109
= 212 226
imp 5111 80
all 5112
imp 5113 80
+ 237 0
= 5115 249
imp 5116 80
all 5117
imp 5118 80
imp 5119 80
imp 5114 5120
imp 5121 80
spec 5049 0 1065
spec 551 108 1065
mp 5114 1065 5124
* 249 189
+ 5126 0
= 5127 164
spec 5117 189 1065
* 226 6
+ 5130 0
= 5131 1
+ 557 249
+ 234 226
= 5134 1
+ 61 1
+ 61 164
= 5136 5137
= 1 226
= 1 164
refl 6
law 5141
subst 5140 6 249 1065 5142
refl 249
law 5144
subst 5139 249 6 5143 5145
+ 55 6
refl 5147
law 5148
subst 5138 6 249 5146 5149
subst 5135 5088 164 5102 5150
mulS 249 1
law 5152
add0 5126
law 5154
subst 5132 5126 5133 5153 5155
subst 5132 5133 164 5151 5156
mp 5128 5129 5157
intro 5158
mp 5119 5125 5159
intro 5160
mp 5122 5123 5161
intro 5162
mp 5051 1065 5163
intro 5164
mp 5053 5110 5165
intro 5166
dne 5167
mp 5051 1065 5168
intro 5169
gen 5170
mp 561 5039 5171
intro 5172
dne 5173
intro 5174
mp 556 1065 1065
intro 5176
intro 5177
mp 564 1065 5178
intro 5179
dne 5180
mp 556 5175 5181
mp 5033 1065 5182
intro 5183
gen 5184
mp 567 1065 5185
intro 5186
dne 5187
intro 5188
gen 5189
mp 4981 5022 5190
gen 5191
mp 570 4969 5192
intro 5193
gen 4825
mp 552 5194 5195
intro 5196
= 1482 1956
imp 5198 80
all 5199
imp 5200 80
imp 5201 80
all 5202
+ 228 1173
= 1415 5204
imp 5205 80
all 5206
imp 5207 80
imp 5208 80
all 5209
imp 5210 80
+ 700 1234
= 1436 5212
imp 5213 80
all 5214
imp 5215 80
imp 5216 80
all 5217
imp 5218 80
* 1170 129
+ 886 5220
= 5221 5204
imp 5222 80
all 5223
imp 5224 80
spec 5217 131 1065
* 886 131
+ 700 5227
* 886 25
+ 123 5229
= 5228 5230
spec 5223 25 1065
= 5221 1
* 886 108
+ 700 5234
+ 5235 1125
* 1170 123
+ 886 5237
* 1170 17
+ 5238 5239
= 5240 1
* 886 17
+ 228 5242
+ 5243 1125
+ 700 4624
+ 5245 5239
= 5246 1
+ 1482 5242
+ 700 5239
+ 5249 4624
= 5250 1
+ 1956 5242
+ 1997 4624
= 5253 1
* 1 886
+ 2855 123
+ 5255 5256
* 1170 131
+ 228 5258
= 1 5259
= 5259 1
+ 5255 2855
+ 123 5262
* 5 1170
* 108 1170
+ 5264 5265
+ 228 5266
= 5267 1
+ 123 2855
+ 5255 5269
+ 228 5265
+ 5264 5271
+ 5264 1
= 5272 5273
spec 2568 2855 2569
refl 5270
law 5276
subst 5274 5269 5256 5275 5277
+ 228 5273
+ 5264 2566
= 5279 5280
+ 700 8
+ 5 2545
= 5282 5283
all 5284
spec 34 123 1065
spec 5285 5255 5286
spec 5281 2855 5287
subst 5268 5270 5257 5278 5288
= 5259 2566
= 5258 1
* 886 42
* 1170 510
= 5293 1
+ 895 5242
+ 1171 4624
= 5296 1
+ 5255 5242
+ 5264 4624
= 5299 5273
* 1 1170
= 1173 5301
spec 63 886 1065
spec 5302 17 5303
refl 5298
law 5305
subst 5300 5242 2855 5304 5306
+ 1 4624
= 5296 5308
spec 5302 1 5303
refl 5295
law 5311
subst 5309 895 5255 5310 5312
subst 5297 5298 5262 5307 5313
* 1170 8
+ 1171 1173
= 5315 5316
* 1231 8
+ 1232 1234
= 5318 5319
all 5320
spec 71 886 1065
spec 5321 1 5322
spec 5317 17 5323
subst 5294 5295 5262 5314 5324
= 5258 1173
= 109 2865
spec 15 17 1065
spec 5327 1 5328
refl 5229
law 5330
subst 5326 25 42 5329 5331
subst 5291 5292 5262 5325 5332
refl 5230
law 5334
subst 5290 5229 5262 5333 5335
subst 5261 5263 5257 5289 5336
subst 5260 5230 5257 5337 5335
+ 5255 123
+ 5339 2855
+ 5264 228
+ 5341 5265
= 5342 1
+ 5341 1
= 5344 5280
* 17 1231
+ 5346 5
+ 5347 1
+ 5346 8
= 5348 5349
all 5350
spec 23 5255 1065
spec 5351 123 5352
spec 5345 2855 5353
subst 5343 5270 5257 5278 5354
+ 5339 5242
+ 5341 4624
= 5357 5344
refl 5356
law 5359
subst 5358 5242 2855 5304 5360
= 5253 5308
= 1997 1
+ 123 5255
spec 2568 5255 2569
= 1997 2566
refl 1956
law 5367
subst 5366 895 5255 5310 5368
subst 5363 5364 5339 5365 5369
refl 5252
law 5371
subst 5362 1956 5339 5370 5372
subst 5254 5356 5340 5361 5373
subst 5254 5340 5257 5355 5374
subst 5254 5257 5230 5338 5375
= 5250 5308
refl 5248
law 5378
subst 5377 1482 1956 1065 5379
subst 5251 5252 5230 5376 5380
* 5 886
+ 2855 228
+ 5382 5383
= 1 5250
+ 5382 228
+ 5386 2855
* 17 1170
+ 5388 700
+ 5389 5265
= 5390 1
+ 228 2855
+ 5382 5392
+ 700 5265
+ 5388 5394
+ 5388 1
= 5395 5396
spec 2547 2855 2548
refl 5393
law 5399
subst 5397 5392 5383 5398 5400
+ 5389 1
+ 5388 2545
= 5402 5403
* 108 1231
+ 5405 5
+ 5406 1
+ 5405 8
= 5407 5408
all 5409
spec 23 5382 1065
spec 5410 228 5411
spec 5404 2855 5412
subst 5391 5393 5384 5401 5413
+ 5386 5242
+ 5389 4624
= 5416 5402
refl 5415
law 5418
subst 5417 5242 2855 5304 5419
= 5249 1
+ 228 5382
spec 2547 5382 2548
= 5249 2545
spec 5302 5 5303
refl 1482
law 5426
subst 5424 1125 5382 5425 5427
subst 5421 5422 5386 5423 5428
subst 5377 1482 5386 5429 5379
subst 5251 5415 5387 5420 5430
subst 5251 5387 5384 5414 5431
subst 5385 5248 5384 5432 5379
+ 5383 5382
+ 5265 700
+ 5435 5388
= 5436 1
+ 2855 5386
+ 5265 5396
+ 5265 1
+ 5388 5440
= 5439 5441
* 123 1231
+ 5443 8
+ 5443 1
+ 5 5445
= 5444 5446
all 5447
spec 34 2855 1065
spec 5448 5382 5449
spec 5442 228 5450
+ 2855 5422
+ 700 5388
+ 5265 5453
= 5454 5440
refl 5452
law 5456
subst 5455 5422 5386 5423 5457
+ 5435 1
+ 5265 2545
= 5459 5460
+ 5443 5
+ 5462 1
= 5463 5444
all 5464
spec 23 2855 1065
spec 5465 228 5466
spec 5461 5382 5467
subst 5437 5452 5438 5458 5468
subst 5437 5438 5384 5451 5469
+ 5383 1125
+ 5435 5239
= 5472 5459
refl 5471
law 5474
subst 5473 1125 5382 5425 5475
+ 1 5239
= 5246 5477
= 5245 1
= 5245 2545
refl 5243
law 5481
subst 5480 5242 2855 5304 5482
subst 5479 5392 5383 5398 5483
refl 5244
law 5485
subst 5478 5243 5383 5484 5486
subst 5247 5471 5434 5476 5487
subst 5247 5434 5384 5470 5488
subst 5247 5384 5248 5433 5489
subst 5247 5248 5230 5381 5490
= 5240 5477
refl 5236
law 5493
subst 5492 5235 5243 1065 5494
subst 5241 5244 5230 5491 5495
+ 2903 700
+ 5382 5497
= 1 5240
+ 5497 5382
* 123 1170
+ 5501 886
+ 5502 5388
= 5503 1
+ 5382 700
+ 2903 5505
+ 5501 5396
+ 5501 1
+ 5388 5508
= 5507 5509
* 228 1231
+ 5511 8
+ 5511 1
+ 5 5513
= 5512 5514
all 5515
spec 34 2903 1065
spec 5516 5382 5517
spec 5510 700 5518
+ 700 5382
+ 2903 5520
+ 886 5388
+ 5501 5522
= 5523 5508
+ 1 886
= 2557 5525
spec 15 700 1065
spec 5526 5382 5527
refl 5521
law 5529
subst 5524 5520 5505 5528 5530
+ 5502 1
+ 5501 2557
= 5532 5533
+ 5511 5
+ 5535 1
= 5536 5512
all 5537
spec 23 2903 1065
spec 5538 700 5539
spec 5534 5382 5540
subst 5504 5521 5506 5531 5541
subst 5504 5506 5498 5519 5542
+ 5497 1125
+ 5502 5239
= 5545 5532
refl 5544
law 5547
subst 5546 1125 5382 5425 5548
= 5238 1
+ 700 2903
spec 5526 2903 5527
= 5238 2557
spec 5302 108 5303
refl 5235
law 5555
subst 5553 5234 2903 5554 5556
subst 5550 5551 5497 5552 5557
subst 5492 5235 5497 5558 5494
subst 5241 5544 5500 5549 5559
subst 5241 5500 5498 5543 5560
subst 5499 5236 5498 5561 5494
+ 5382 2903
+ 700 5563
+ 5388 5501
+ 886 5565
= 5566 1
+ 5382 5551
+ 886 5501
+ 5388 5569
= 5570 5396
refl 5568
law 5572
subst 5571 5551 5497 5552 5573
+ 886 5396
+ 5388 2557
= 5575 5576
+ 1170 8
+ 1170 1
+ 5 5579
= 5578 5580
all 5581
spec 34 700 1065
spec 5582 5382 5583
spec 5577 2903 5584
subst 5567 5568 5498 5574 5585
= 5221 2557
= 5220 1
* 886 510
* 1170 425
= 5590 1
+ 1125 5234
+ 5239 5237
= 5593 1
+ 5382 5234
+ 5388 5237
= 5596 5396
refl 5595
law 5598
subst 5597 5234 2903 5554 5599
+ 1 5237
= 5593 5601
refl 5592
law 5603
subst 5602 1125 5382 5425 5604
subst 5594 5595 5563 5600 5605
* 1170 25
+ 5239 1173
= 5607 5608
spec 5321 5 5322
spec 5609 108 5610
subst 5591 5592 5563 5606 5611
= 5220 1173
refl 5227
law 5614
subst 5613 131 510 3180 5615
subst 5588 5589 5563 5612 5616
refl 5228
law 5618
subst 5587 5227 5563 5617 5619
subst 5233 5564 5498 5586 5620
subst 5233 5498 5236 5562 5621
subst 5233 5236 5230 5496 5622
mp 5231 5232 5623
intro 5624
mp 5225 5226 5625
intro 5626
mp 5219 1065 5627
intro 5628
gen 5629
mp 5200 1065 5630
intro 5631
dne 5632
mp 5211 1065 5633
intro 5634
gen 5635
mp 5203 1065 5636
intro 5637
dne 5638
mp 3496 1065 5639
intro 5640
gen 5641
mp 442 1065 5642
intro 5643
dne 5644
mp 4191 1065 5645
intro 5646
gen 5647
mp 445 1065 5648
intro 5649
dne 5650
intro 5651
intro 5652
gen 5653
gen 5654
gen 5655
gen 5656
mp 547 5197 5657
intro 5658
= 8 108
imp 5660 80
all 5661
imp 5662 80
imp 5663 272
imp 117 5664
spec 210 5 1065
spec 5665 1 5666
= 250 3267
imp 5668 80
all 5669
imp 5670 80
imp 5671 117
imp 541 5672
= 165 3303
imp 5674 80
all 5675
imp 5676 80
imp 5677 104
imp 3840 5678
all 5679
spec 518 17 1065
spec 5680 5 5681
spec 5673 1 5682
mp 461 5683 1065
= 109 510
imp 5685 80
all 5686
imp 5687 80
= 124 5
imp 5689 80
all 5690
imp 5691 80
imp 5692 3129
imp 734 5693
spec 3142 17 3143
spec 5694 42 5695
mp 294 5696 1065
spec 5686 1 1065
mp 2296 5698 5329
intro 5699
mp 5688 5697 5700
mp 514 5684 5701
mp 104 5667 5702
= 7 428
imp 5704 80
all 5705
imp 5706 80
= 165 3267
imp 5708 80
all 5709
imp 5710 80
imp 5711 104
imp 534 5712
spec 5680 1 5681
spec 5713 5 5714
+ 123 429
= 1772 5716
imp 5717 80
all 5718
imp 5719 80
imp 5720 80
all 5721
imp 5722 80
imp 541 5723
= 3805 4184
imp 5725 80
all 5726
imp 5727 80
imp 5728 80
all 5729
imp 5730 80
imp 3840 5731
all 5732
spec 473 17 1065
spec 5733 5 5734
spec 5724 1 5735
mp 461 5736 1065
mp 470 5715 5737
= 109 428
imp 5739 80
all 5740
imp 5741 80
imp 5692 182
imp 753 5743
imp 104 3129
imp 364 5745
all 5746
spec 121 189 1065
spec 5747 17 5748
spec 5744 2293 5749
mp 313 5750 1065
= 18 2293
spec 5740 5 1065
spec 5327 5 5328
mp 5752 5753 5754
intro 5755
mp 5742 5751 5756
mp 5707 5738 5757
mp 200 5703 5758
intro 5759
intro 5760
intro 5761
gen 5762
gen 5763
gen 5764
mp 525 5659 5765
intro 5766
= 165 17
imp 5768 80
all 5769
imp 5770 80
spec 177 5 1065
+ 510 1
= 5773 17
imp 5774 80
all 5775
imp 5776 80
= 250 425
imp 5778 80
all 5779
imp 5780 80
= 3244 5
imp 5782 80
all 5783
imp 5784 80
imp 5785 3129
imp 5781 5786
spec 3142 42 3143
spec 5787 5 5788
mp 514 5789 1065
imp 182 5785
imp 534 5791
+ 3749 1
= 5793 5
imp 5794 80
all 5795
imp 5796 80
imp 182 5797
imp 3840 5798
all 5799
spec 508 17 1065
spec 5800 1 5801
spec 5792 5 5802
mp 470 5803 5737
imp 117 80
imp 5805 313
spec 224 5 1065
spec 5806 1 5807
mp 196 5808 1065
mp 222 5804 5809
mp 5777 5790 5810
mp 5771 5772 5811
intro 5812
dne 5813
intro 5814
intro 5815
gen 5816
gen 5817
gen 5818
mp 519 5767 5819
intro 5820
= 25 164
imp 5822 80
all 5823
imp 5824 80
= 109 249
imp 5826 80
all 5827
imp 5828 80
imp 3129 117
imp 5829 5830
= 124 17
imp 5832 80
all 5833
imp 5834 80
imp 104 5692
imp 5835 5836
all 5837
spec 121 5 1065
spec 5838 6 5839
spec 5831 1 5840
spec 98 5 1065
mp 5825 5841 5842
mp 182 5843 1065
= 2812 17
imp 5845 80
all 5846
imp 5847 80
= 155 17
imp 5849 80
all 5850
imp 5851 80
= 2812 131
imp 5853 80
all 5854
imp 5855 80
= 3284 129
imp 5857 80
all 5858
imp 5859 80
= 130 5
imp 5861 80
all 5862
imp 5863 80
= 3284 5
imp 5865 80
all 5866
imp 5867 80
imp 5864 5868
imp 5860 5869
+ 228 700
+ 5871 1
= 5872 17
imp 5873 80
all 5874
imp 5875 80
= 5872 5
imp 5877 80
all 5878
imp 5879 80
imp 104 5880
imp 5876 5881
all 5882
spec 121 428 1065
spec 5883 25 5884
spec 5870 5 5885
= 109 108
imp 5887 80
all 5888
imp 5889 80
= 124 123
imp 5891 80
all 5892
imp 5893 80
= 2566 5
imp 5895 80
all 5896
imp 5897 80
= 3284 2815
imp 5899 80
all 5900
imp 5901 80
imp 5898 5902
imp 5894 5903
= 2566 228
imp 5905 80
all 5906
imp 5907 80
+ 767 1
= 5909 2581
imp 5910 80
all 5911
imp 5912 80
imp 104 5913
imp 5908 5914
all 5915
= 2545 108
imp 5917 80
all 5918
imp 5919 80
+ 1426 1
= 5921 131
imp 5922 80
all 5923
imp 5924 80
imp 104 5925
imp 5920 5926
all 5927
all 5928
spec 140 17 1065
spec 5929 17 5930
spec 5916 108 5931
spec 5904 1 5932
spec 88 17 1065
mp 5890 5933 5934
= 429 5
imp 5936 80
all 5937
imp 5938 80
imp 188 5898
imp 5939 5940
spec 383 108 1065
spec 5941 1 5942
+ 129 429
= 438 5944
imp 5945 80
all 5946
imp 5947 80
imp 5948 80
all 5949
imp 5950 80
imp 5951 2036
imp 2036 5951
imp 5953 80
imp 5952 5954
+ 767 703
= 702 5956
imp 5957 80
all 5958
imp 5959 80
imp 5960 80
all 5961
imp 5962 80
imp 5963 5939
imp 5939 5963
imp 5965 80
imp 5964 5966
imp 5967 80
+ 483 895
= 4008 5969
imp 5970 80
all 5971
imp 5972 80
imp 5973 80
all 5974
imp 5975 80
= 703 5
imp 5977 80
all 5978
imp 5979 80
imp 5976 5980
imp 5980 5976
imp 5982 80
imp 5981 5983
imp 5984 80
all 5985
spec 498 108 1065
spec 5986 17 5987
spec 5968 1 5988
mp 5952 1065 1065
intro 5990
intro 5991
mp 5955 5989 5992
intro 5993
dne 5994
refl 25
law 5996
subst 1026 25 5 1065 5997
subst 3874 5 25 5998 1065
mp 5951 5995 5999
mp 2036 5943 6000
mp 188 6001 1065
mp 5692 5935 6002
mp 5856 5886 6003
= 131 1
imp 6005 5864
spec 106 25 1065
spec 6006 5 6007
mp 101 6008 1065
mp 5852 6004 6009
intro 6010
imp 3139 4597
spec 185 17 1065
spec 6012 5 6013
mp 364 6014 1065
= 4238 1
= 4238 109
refl 4227
law 6018
subst 6017 0 1 2275 6019
subst 6016 25 5 1065 6020
= 1 4238
subst 6022 4227 17 4229 6019
subst 3179 4227 5 6021 6023
mp 37 6015 6024
intro 6025
mp 188 6011 6026
mp 5848 1065 6027
intro 6028
gen 6029
mp 103 5844 6030
intro 6031
dne 6032
intro 6033
intro 6034
gen 6035
gen 6036
gen 6037
mp 509 5821 6038
intro 6039
imp 2043 2036
spec 423 17 1065
spec 6041 1 6042
+ 483 265
+ 4238 453
= 6044 6045
imp 6046 80
all 6047
imp 6048 80
imp 6049 80
all 6050
imp 6051 80
+ 428 426
+ 4227 429
= 6053 6054
imp 6055 80
all 6056
imp 6057 80
imp 6058 80
all 6059
imp 6060 80
= 526 1873
imp 6062 80
all 6063
imp 6064 80
imp 6065 80
all 6066
imp 6067 80
imp 6061 6068
+ 425 701
+ 428 703
= 6070 6071
imp 6072 80
all 6073
imp 6074 80
imp 6075 80
all 6076
imp 6077 80
= 2775 4184
imp 6079 80
all 6080
imp 6081 80
imp 6082 80
all 6083
imp 6084 80
imp 6078 6085
all 6086
+ 425 1125
= 6088 3771
imp 6089 80
all 6090
imp 6091 80
imp 6092 80
all 6093
imp 6094 80
= 3841 3761
imp 6096 80
all 6097
imp 6098 80
imp 6099 80
all 6100
imp 6101 80
imp 6095 6102
all 6103
all 6104
spec 450 17 1065
spec 6105 1 6106
spec 6087 0 6107
spec 6069 5 6108
+ 830 426
= 6110 527
imp 6111 80
all 6112
imp 6113 80
imp 6114 80
all 6115
imp 6116 80
+ 5 0
= 1 4227
add0 5
law 6120
refl 6118
law 6122
subst 6119 6118 5 6121 6123
spec 5724 8 5735
mp 491 6125 1065
subst 5723 8 8 2300 6126
subst 6117 5 6118 6124 6127
mp 6052 6109 6128
mp 1760 6043 6129
intro 6130
mp 492 1065 6131
= 6044 463
imp 6133 80
all 6134
imp 6135 80
imp 6136 80
all 6137
imp 6138 80
+ 830 429
= 1772 6140
imp 6141 80
all 6142
imp 6143 80
imp 6144 80
all 6145
imp 6146 80
imp 6117 6147
spec 5733 8 5734
spec 6148 5 6149
+ 123 0
+ 6151 429
= 1772 6152
imp 6153 80
all 6154
imp 6155 80
imp 6156 80
all 6157
imp 6158 80
imp 6068 6061
imp 6085 6078
all 6161
imp 6102 6095
all 6163
all 6164
spec 478 17 1065
spec 6165 1 6166
spec 6162 0 6167
spec 6160 5 6168
spec 2044 1 2045
mp 402 6170 1065
mp 1760 6169 6171
subst 6159 8 8 2300 6172
subst 6117 6118 5 6121 6173
mp 6139 6150 6174
intro 6175
mp 493 6132 6176
intro 6177
gen 6178
gen 6179
gen 6180
mp 499 6040 6181
intro 6182
= 452 1753
imp 6184 80
all 6185
imp 6186 80
imp 6187 80
all 6188
imp 6189 80
+ 17 4346
= 6191 414
imp 6192 80
all 6193
imp 6194 80
spec 6188 0 1065
+ 0 67
= 4289 6197
spec 6193 1 1065
= 6191 1
= 144 1
+ 0 144
= 1 6202
= 6202 1
+ 0 4410
spec 3 4410 1065
= 6202 2
refl 6197
law 6208
subst 6207 67 4410 4417 6209
subst 6204 6205 4410 6206 6210
subst 6203 6197 4410 6211 6209
subst 6201 4410 6197 6212 4417
= 1 144
refl 67
law 6215
subst 6214 67 5 1065 6216
subst 272 67 6197 6213 6217
= 6191 25
refl 4289
law 6220
subst 6219 2123 0 4352 6221
subst 6200 6118 5 6121 6222
subst 6200 5 6197 6218 6223
mp 6198 6199 6224
intro 6225
mp 6195 6196 6226
intro 6227
mp 6190 1065 6228
intro 6229
gen 6230
mp 379 1065 6231
intro 6232
dne 6233
intro 6234
gen 6235
gen 6236
mp 482 6183 6237
intro 6238
+ 845 701
+ 2538 703
= 6240 6241
imp 6242 80
all 6243
imp 6244 80
imp 6245 80
all 6246
imp 6247 80
+ 2309 1125
+ 2535 895
= 6249 6250
imp 6251 80
all 6252
imp 6253 80
imp 6254 80
all 6255
imp 6256 80
= 2948 6241
imp 6258 80
all 6259
imp 6260 80
spec 6255 5 1065
spec 6259 1 1065
= 2948 1
+ 17 438
+ 108 2771
= 6266 1
+ 17 439
+ 108 2775
= 6269 1
= 1 2824
= 2824 1
subst 6272 2783 2779 2823 2832
subst 6271 430 2779 6273 2831
= 6269 109
refl 6268
law 6276
subst 6275 439 2787 2872 6277
subst 6270 2788 2779 2799 6278
subst 6270 2779 430 6274 6279
= 6266 109
refl 6265
law 6282
subst 6281 438 439 1065 6283
subst 6267 6268 430 6280 6284
= 1 6266
subst 6281 438 2886 2921 6283
subst 6267 2928 2884 2933 6287
subst 6286 6265 2884 6288 6283
subst 6264 2925 2884 2947 2952
subst 6264 2884 6265 6289 6290
subst 6264 6265 430 6285 6291
mp 431 6263 6292
intro 6293
mp 6261 6262 6294
intro 6295
mp 6257 1065 6296
intro 6297
gen 6298
mp 442 1065 6299
intro 6300
dne 6301
mp 6248 1065 6302
intro 6303
gen 6304
mp 445 1065 6305
intro 6306
dne 6307
intro 6308
gen 6309
gen 6310
gen 6311
gen 6312
mp 479 6239 6313
intro 6314
= 526 5716
imp 6316 80
all 6317
imp 6318 80
imp 6319 80
all 6320
imp 6321 80
= 2775 3875
imp 6323 80
all 6324
imp 6325 80
imp 6326 80
all 6327
imp 6328 80
spec 6327 1 1065
= 454 452
spec 6317 5 1065
+ 123 4372
= 1 6333
refl 452
law 6335
subst 6334 452 454 1065 6336
mp 6331 6332 6337
intro 6338
mp 6319 6330 6339
intro 6340
mp 6329 1065 6341
intro 6342
gen 6343
mp 457 1065 6344
intro 6345
dne 6346
mp 6322 1065 6347
intro 6348
gen 6349
mp 460 1065 6350
intro 6351
dne 6352
intro 6353
gen 6354
gen 6355
gen 6356
mp 474 6315 6357
intro 6358
= 2771 704
imp 6360 80
all 6361
imp 6362 80
spec 1412 5 1065
spec 6361 1 1065
= 6265 6268
+ 1 2771
+ 1 2775
= 6367 6368
= 2771 2775
imp 6369 6370
+ 1 5235
= 6372 13
= 5235 5
imp 6373 6374
all 6375
spec 46 438 1065
spec 6376 439 6377
spec 6371 17 6378
= 1 6269
subst 6380 6268 2779 6279 6277
subst 6272 2779 6268 6381 6273
subst 6264 430 6268 6382 1065
= 1 2948
subst 6384 427 2884 6290 2951
subst 6267 2884 427 6385 6288
subst 6267 427 6268 6383 6386
mp 6366 6379 6387
mp 440 6365 6388
intro 6389
mp 6363 6364 6390
intro 6391
mp 1414 1065 6392
intro 6393
gen 6394
mp 433 1065 6395
intro 6396
dne 6397
mp 711 1065 6398
intro 6399
gen 6400
mp 436 1065 6401
intro 6402
dne 6403
intro 6404
gen 6405
gen 6406
gen 6407
gen 6408
mp 451 6359 6409
intro 6410
= 453 108
imp 6412 80
all 6413
imp 6414 80
+ 108 142
= 453 6416
imp 6417 80
all 6418
imp 6419 80
= 453 142
imp 6421 80
all 6422
imp 6423 80
= 429 2815
imp 6425 80
all 6426
imp 6427 80
= 429 123
imp 6429 80
all 6430
imp 6431 80
imp 6428 6432
imp 5939 6433
= 703 18
imp 6435 80
all 6436
imp 6437 80
= 703 17
imp 6439 80
all 6440
imp 6441 80
imp 6438 6442
imp 5980 6443
all 6444
spec 411 108 1065
spec 6445 17 6446
spec 6434 144 6447
= 144 144
spec 6422 5 1065
refl 144
law 6451
mp 6449 6450 6452
intro 6453
mp 6424 6448 6454
= 295 413
spec 6418 1 1065
= 265 1
= 1 6416
refl 413
law 6460
subst 6459 413 414 1065 6461
+ 0 265
= 1 6463
= 6463 1
+ 0 4414
spec 3 4414 1065
= 6463 2
* 1 123
= 453 6469
spec 63 108 1065
spec 6470 1 6471
refl 414
law 6473
subst 6468 295 4414 6472 6474
subst 6465 6466 4414 6467 6475
subst 6464 414 4414 6476 6474
subst 6458 4414 414 6477 6472
subst 6458 414 413 6462 6478
mp 6456 6457 6479
intro 6480
mp 6420 6455 6481
mp 6415 1065 6482
intro 6483
gen 6484
mp 417 1065 6485
intro 6486
dne 6487
mp 394 1065 6488
intro 6489
gen 6490
mp 420 1065 6491
intro 6492
dne 6493
intro 6494
gen 6495
gen 6496
mp 424 6411 6497
intro 6498
= 295 2293
imp 6500 80
all 6501
imp 6502 80
= 453 17
imp 6504 80
all 6505
imp 6506 80
= 453 18
imp 6508 80
all 6509
imp 6510 80
imp 6511 2036
imp 6507 6512
= 429 17
imp 6514 80
all 6515
imp 6516 80
= 429 18
imp 6518 80
all 6519
imp 6520 80
imp 6521 5939
imp 6517 6522
all 6523
spec 406 17 1065
spec 6524 1 6525
spec 6513 5 6526
mp 402 6527 1065
subst 2036 8 13 2298 1065
mp 6503 6528 6529
intro 6530
intro 6531
gen 6532
gen 6533
gen 6534
mp 412 6499 6535
intro 6536
= 453 483
imp 6538 80
all 6539
= 429 108
imp 6541 80
all 6542
imp 6543 80
+ 830 1
= 6545 123
imp 6546 80
all 6547
imp 6548 80
spec 83 123 1065
subst 5980 0 17 4837 6550
intro 6551
= 109 0
imp 6553 80
all 6554
imp 6555 80
spec 389 17 1065
+ 0 123
= 2812 6558
imp 6559 80
all 6560
imp 6561 80
+ 0 5
= 2816 6563
imp 6564 80
all 6565
imp 6566 80
= 124 0
imp 6568 80
all 6569
imp 6570 80
imp 6567 6571
= 2582 18
imp 6573 80
all 6574
imp 6575 80
= 2566 17
imp 6577 80
all 6578
imp 6579 80
imp 6576 6580
all 6581
spec 162 17 1065
spec 6582 0 6583
spec 6572 108 6584
= 6545 6558
imp 6586 80
all 6587
imp 6588 80
= 2812 830
imp 6590 80
all 6591
imp 6592 80
= 3284 747
imp 6594 80
all 6595
imp 6596 80
+ 747 1
= 6598 5
imp 6599 80
all 6600
imp 6601 80
imp 6602 5868
imp 6597 6603
+ 0 108
spec 5883 483 5884
spec 6604 6605 6606
= 428 483
= 2538 1
imp 6609 5868
spec 106 428 1065
spec 6610 483 6611
= 1 830
refl 483
law 6614
subst 6613 483 428 2835 6615
mp 6608 6612 6616
mp 6593 6607 6617
= 124 6558
imp 6619 80
all 6620
imp 6621 80
= 6598 228
imp 6623 80
all 6624
imp 6625 80
imp 5898 6602
imp 6626 6627
+ 755 1
= 6629 17
imp 6630 80
all 6631
imp 6632 80
= 6629 5
imp 6634 80
all 6635
imp 6636 80
imp 104 6637
imp 6633 6638
all 6639
spec 121 483 1065
spec 6640 108 6641
spec 6628 6605 6642
mp 6549 6643 1065
= 108 6605
imp 4106 5898
spec 106 108 1065
spec 6646 6605 6647
= 1 6558
spec 3 108 1065
refl 6605
law 6651
subst 6649 6605 108 6650 6652
mp 6645 6648 6653
mp 6622 6644 6654
mp 6589 6618 6655
mp 6562 6585 6656
mp 6556 6557 6657
mp 284 6552 6658
intro 6659
= 4571 123
imp 6661 80
all 6662
imp 6663 80
= 6545 426
imp 6665 80
all 6666
imp 6667 80
= 6598 2761
imp 6669 80
all 6670
imp 6671 80
+ 2761 1
= 6673 5
imp 6674 80
all 6675
imp 6676 80
imp 6677 6602
imp 6672 6678
spec 6640 453 6641
spec 6679 108 6680
= 483 453
= 830 1
imp 6683 6602
spec 106 483 1065
spec 6684 453 6685
= 1 426
refl 453
law 6688
subst 6687 453 483 1065 6689
mp 6682 6686 6690
mp 6668 6681 6691
= 4373 123
imp 6693 80
all 6694
imp 6695 80
= 4571 4372
imp 6697 80
all 6698
imp 6699 80
* 700 108
= 6673 6701
imp 6702 80
all 6703
imp 6704 80
+ 6701 1
= 6706 5
imp 6707 80
all 6708
imp 6709 80
imp 6710 6677
imp 6705 6711
+ 5234 1
= 6713 17
imp 6714 80
all 6715
imp 6716 80
= 6713 5
imp 6718 80
all 6719
imp 6720 80
imp 104 6721
imp 6717 6722
all 6723
spec 121 453 1065
spec 6724 265 6725
spec 6712 108 6726
= 2545 700
imp 6728 80
all 6729
imp 6730 80
= 6673 701
imp 6732 80
all 6733
imp 6734 80
imp 104 6735
imp 6731 6736
= 2557 886
imp 6738 80
all 6739
imp 6740 80
+ 5242 1
= 6742 1125
imp 6743 80
all 6744
imp 6745 80
imp 104 6746
imp 6741 6747
all 6748
= 5579 108
imp 6750 80
all 6751
imp 6752 80
+ 5239 1
= 6754 144
imp 6755 80
all 6756
imp 6757 80
imp 104 6758
imp 6753 6759
all 6760
all 6761
spec 153 123 1065
spec 6762 123 6763
spec 6749 1 6764
spec 6737 5 6765
spec 88 123 1065
mp 5908 6766 6767
imp 5805 5663
spec 202 5 1065
spec 6769 1 6770
mp 196 6771 1065
mp 200 6768 6772
mp 6700 6727 6773
= 265 108
= 4372 1
imp 6776 6710
spec 106 265 1065
spec 6777 108 6778
mp 6775 6779 1065
mp 6696 6774 6780
mp 6664 6692 6781
mp 6549 6660 6782
mp 6544 1065 6783
intro 6784
= 703 123
imp 6786 80
all 6787
imp 6788 80
spec 6787 1 1065
= 5716 830
= 2833 2805
= 701 123
imp 6792 6793
+ 1 5242
= 6795 13
= 5242 5
imp 6796 6797
all 6798
spec 46 429 1065
spec 6799 108 6800
spec 6794 123 6801
= 702 1
+ 4372 429
+ 6701 701
= 6805 1
* 228 25
* 700 131
= 6808 1
= 6808 703
refl 6807
law 6811
subst 6810 25 5 1065 6812
subst 6809 426 830 1065 6813
= 1 6808
* 700 109
+ 6701 703
= 6816 6817
* 886 8
+ 1125 895
= 6819 6820
all 6821
spec 71 228 1065
spec 6822 17 6823
spec 6818 1 6824
subst 6815 6807 6804 6825 6812
subst 6806 6807 830 6814 6826
= 702 2833
= 1 6701
refl 4372
law 6830
subst 6829 4372 123 1065 6831
refl 5716
law 6833
subst 6828 123 4372 6832 6834
subst 6803 6804 830 6827 6835
mp 6791 6802 6836
mp 6541 6790 6837
intro 6838
mp 6789 1065 6839
intro 6840
gen 6841
mp 103 1065 6842
intro 6843
dne 6844
mp 6544 1065 6845
intro 6846
mp 196 6785 6847
intro 6848
dne 6849
mp 6544 1065 6850
intro 6851
gen 6852
mp 6540 1065 6853
intro 6854
dne 6855
mp 6507 1065 6856
intro 6857
gen 6858
mp 393 1065 6859
intro 6860
dne 6861
intro 6862
intro 6863
gen 6864
gen 6865
gen 6866
mp 407 6537 6867
intro 6868
spec 210 1 1065
spec 209 0 6870
mp 388 6871 1065
mp 93 6872 2169
intro 6873
gen 6874
mp 390 6869 6875
intro 6876
= 4309 17
imp 6878 80
all 6879
imp 6880 80
= 109 144
imp 6882 80
all 6883
imp 6884 80
= 124 142
imp 6886 80
all 6887
imp 6888 80
= 143 5
imp 6890 80
all 6891
imp 6892 80
imp 6893 5692
imp 6889 6894
imp 104 5898
imp 6580 6896
all 6897
spec 121 17 1065
spec 6898 67 6899
spec 6895 5 6900
= 124 265
imp 6902 80
all 6903
imp 6904 80
imp 216 6905
spec 375 17 1065
spec 6906 1 6907
mp 216 6908 2174
mp 6885 6901 6909
imp 6201 6893
spec 106 67 1065
spec 6911 5 6912
mp 377 6913 1065
mp 6881 6910 6914
intro 6915
= 144 295
subst 6917 1 0 1065 6216
subst 6201 2123 0 4352 6918
subst 272 67 0 6919 6217
mp 342 1065 6920
intro 6921
mp 188 6916 6922
mp 113 1065 6923
intro 6924
gen 6925
mp 379 1065 6926
intro 6927
dne 6928
intro 6929
intro 6930
gen 6931
gen 6932
mp 384 6877 6933
intro 6934
* 17 51
+ 6936 1
= 6937 66
imp 6938 80
all 6939
imp 6940 80
= 25 6936
imp 6942 80
all 6943
imp 6944 80
* 108 51
= 109 6946
imp 6947 80
all 6948
imp 6949 80
+ 6946 1
= 6951 5
imp 6952 80
all 6953
imp 6954 80
imp 6955 117
imp 6950 6956
* 5 51
spec 5838 6958 5839
spec 6957 56 6959
= 5 6958
imp 272 117
spec 106 5 1065
spec 6962 6958 6963
= 1 6936
spec 53 5 1065
refl 6958
law 6967
subst 6965 6958 5 6966 6968
mp 6961 6964 6969
mp 6945 6960 6970
= 25 17
imp 6972 80
all 6973
imp 6974 80
= 6951 144
imp 6976 80
all 6977
imp 6978 80
imp 216 6979
imp 5890 6980
= 143 265
imp 6982 80
all 6983
imp 6984 80
imp 104 6985
imp 5894 6986
all 6987
= 2566 108
imp 6989 80
all 6990
imp 6991 80
= 4373 144
imp 6993 80
all 6994
imp 6995 80
imp 104 6996
imp 6992 6997
all 6998
all 6999
spec 153 5 1065
spec 7000 5 7001
spec 6988 51 7002
spec 6981 1 7003
spec 88 5 1065
mp 6975 7004 7005
mp 216 7006 1065
mp 6941 6971 7007
intro 7008
gen 7009
gen 7010
mp 376 6935 7011
intro 7012
= 17 17
imp 342 7014
+ 67 108
= 7016 108
imp 7017 80
all 7018
imp 7019 80
imp 7020 80
imp 364 7021
imp 7022 80
imp 348 7023
imp 7024 80
imp 7015 7025
imp 7026 80
imp 4700 80
imp 2190 100
imp 7028 7029
all 7030
imp 284 1888
= 296 700
imp 7033 80
all 7034
imp 7035 80
imp 7036 80
imp 294 7037
imp 7038 80
imp 290 7039
imp 7040 80
imp 7032 7041
imp 7042 80
imp 284 1092
= 314 700
imp 7045 80
all 7046
imp 7047 80
imp 7048 80
imp 313 7049
imp 7050 80
imp 290 7051
imp 7052 80
imp 7044 7053
imp 7054 80
imp 7055 100
imp 7043 7056
all 7057
all 7058
spec 330 17 1065
spec 7059 5 7060
spec 7031 1 7061
spec 327 17 7062
mp 360 7063 1065
+ 2119 17
= 7065 17
imp 7066 80
imp 364 7067
imp 7068 80
+ 2123 1
= 7070 108
imp 7071 80
imp 313 7072
imp 7073 80
imp 7074 325
imp 4313 2190
all 7076
imp 4326 7055
all 7078
all 7079
spec 340 17 1065
spec 7080 5 7081
spec 7077 0 7082
spec 7075 17 7083
mp 364 1065 1065
+ 2123 108
= 7086 1
+ 0 17
spec 3 17 1065
= 7086 2865
refl 7065
law 7091
subst 7090 2119 0 2132 7092
subst 7087 7088 17 7089 7093
mp 7066 7085 7094
intro 7095
mp 7069 7084 7096
mp 7027 7064 7097
intro 7098
intro 7099
gen 7100
gen 7101
gen 7102
mp 369 7013 7103
intro 7104
mp 309 1065 4841
mp 313 1065 4832
spec 316 5 1065
mp 335 1065 4495
intro 7109
dne 7110
mp 333 7108 7111
intro 7112
mp 318 7107 7113
intro 7114
intro 7115
mp 322 7106 7116
intro 7117
intro 7118
gen 7119
gen 7120
gen 7121
gen 7122
mp 341 7105 7123
intro 7124
imp 734 298
imp 7126 80
imp 4124 80
imp 100 7128
= 227 228
imp 7130 80
all 7131
imp 7132 80
+ 265 108
= 7134 228
imp 7135 80
imp 7133 7136
imp 7137 80
+ 4372 123
= 7139 700
imp 7140 80
imp 829 7141
imp 7142 80
imp 4106 80
imp 37 7144
imp 7145 80
imp 4575 7146
imp 7143 7147
= 3199 886
imp 7149 80
all 7150
imp 7151 80
+ 6701 228
= 7153 886
imp 7154 80
imp 7152 7155
imp 7156 80
= 228 1
imp 7158 80
imp 271 7159
imp 7160 80
imp 4595 7161
imp 7157 7162
all 7163
* 886 123
+ 7165 17
= 7166 1170
imp 7167 80
imp 2329 7168
imp 7169 80
imp 4612 4578
imp 7170 7171
all 7172
all 7173
spec 4639 5 4655
spec 7174 108 7175
spec 7164 1 7176
spec 7148 17 7177
mp 7138 7178 1065
mp 4553 7179 1065
mp 4124 1065 1065
intro 7181
intro 7182
mp 7129 7180 7183
intro 7184
dne 7185
intro 7186
mp 4553 7187 4672
mp 4124 1065 7188
intro 7189
gen 7190
mp 4547 1065 7191
intro 7192
dne 7193
intro 7194
mp 4548 7195 4686
intro 7196
mp 753 7197 4694
intro 7198
= 0 108
imp 7200 80
= 2 123
imp 7202 80
all 7203
imp 7204 80
spec 2166 108 2167
spec 93 108 1065
mp 7205 7206 7207
subst 187 0 108 1065 2115
mp 724 1065 7209
intro 7210
mp 7201 7208 7211
mp 730 4706 7212
mp 4551 7199 7213
intro 7214
mp 734 1065 1065
mp 297 7216 1065
intro 7217
mp 7127 7215 7218
mp 37 1065 7219
intro 7220
gen 7221
mp 299 1065 7222
intro 7223
dne 7224
intro 7225
mp 300 1065 1065
intro 7227
intro 7228
mp 302 1065 7229
intro 7230
dne 7231
mp 300 7226 7232
intro 7233
mp 294 1065 1065
intro 7235
intro 7236
mp 302 1065 7237
intro 7238
dne 7239
mp 294 7234 7240
intro 7241
mp 304 1065 1065
intro 7243
intro 7244
mp 306 1065 7245
intro 7246
dne 7247
mp 290 7248 4489
mp 303 7242 7249
mp 100 1065 7250
intro 7251
subst 792 1 108 4509 2274
mp 286 1065 1065
intro 7254
intro 7255
mp 306 1065 7256
intro 7257
dne 7258
mp 284 7259 1065
subst 272 108 1 7253 7260
mp 100 1065 7261
intro 7262
mp 4447 7252 7263
intro 7264
dne 7265
intro 7266
intro 7267
gen 7268
gen 7269
gen 7270
gen 7271
mp 331 7125 7272
intro 7273
= 228 189
imp 7275 80
all 7276
spec 217 123 1065
= 212 249
imp 7279 80
all 7280
imp 7281 80
imp 3139 216
imp 5114 7283
spec 4818 164 4819
spec 7284 123 7285
spec 4822 17 4823
mp 4482 7287 4484
mp 7282 7286 7288
intro 4670
intro 7290
mp 259 1065 7291
intro 7292
dne 7293
mp 254 7289 7294
mp 670 7278 7295
= 123 17
imp 271 80
imp 7297 7298
imp 7299 80
= 227 6
imp 7301 80
all 7302
imp 7303 80
* 189 123
+ 7305 108
= 7306 700
imp 7307 80
imp 7304 7308
imp 7309 80
* 189 17
+ 7311 5
= 7312 700
imp 7313 80
imp 169 7314
imp 7315 80
= 109 228
imp 7317 80
all 7318
imp 7319 80
= 8 700
imp 7321 80
all 7322
imp 7323 80
imp 7324 7158
imp 3125 7325
spec 210 123 1065
spec 7326 17 7327
= 250 164
imp 7329 80
all 7330
imp 7331 80
* 6 108
+ 7333 17
= 7334 886
+ 55 123
= 7336 886
= 8 123
imp 7338 80
all 7339
imp 7340 80
imp 7337 7341
imp 7335 7342
imp 7332 7343
= 227 249
imp 7345 80
all 7346
imp 7347 80
* 164 5
+ 7349 108
= 7350 1170
+ 4869 228
= 7352 1170
imp 7353 200
imp 7351 7354
imp 7348 7355
all 7356
= 825 226
imp 7358 80
all 7359
imp 7360 80
+ 4886 123
= 7362 1231
+ 557 17
= 7364 1231
imp 7365 200
imp 7363 7366
imp 7361 7367
all 7368
all 7369
= 235 1292
= 238 1292
imp 7372 200
imp 7371 7373
imp 233 7374
all 7375
all 7376
all 7377
= 235 1352
= 238 1352
imp 7380 200
imp 7379 7381
imp 233 7382
all 7383
all 7384
all 7385
all 7386
spec 247 700 1065
spec 7387 1 7388
spec 7378 5 7389
spec 7370 108 7390
spec 7357 17 7391
spec 7344 123 7392
mp 169 7393 1065
mp 7313 7394 1065
mp 7307 7395 1065
mp 6992 7328 7396
= 825 164
imp 7398 80
all 7399
imp 7400 80
* 6 228
+ 7402 123
= 7403 886
+ 55 17
= 7405 886
imp 7406 7324
imp 7404 7407
imp 7401 7408
= 3199 249
imp 7410 80
all 7411
imp 7412 80
+ 7349 228
= 7414 1170
+ 4869 108
= 7416 1170
imp 7417 200
imp 7415 7418
imp 7413 7419
all 7420
s 886
+ 7422 1
= 7423 226
imp 7424 80
all 7425
imp 7426 80
+ 4886 700
= 7428 1231
imp 7429 7366
imp 7427 7430
all 7431
all 7432
spec 7378 108 7389
spec 7433 5 7434
spec 7421 123 7435
spec 7409 17 7436
mp 7304 7437 1065
mp 7307 7438 1065
mp 7313 7439 1065
mp 7320 7397 7440
mp 7297 1065 7441
+ 7305 5
= 7306 7443
= 2805 42
imp 7445 7297
= 2567 13
imp 7447 4596
all 7448
spec 46 108 1065
spec 7449 5 7450
spec 7446 7305 7451
= 7403 1
= 886 1
= 7334 7405
refl 123
law 7456
subst 1092 123 17 7441 7457
refl 7312
law 7459
subst 7455 17 123 7458 7460
= 1 7334
subst 7462 7312 700 1065 7460
subst 7454 7312 7443 7461 7463
subst 7453 700 7443 7464 1065
mp 7444 7452 7465
mp 271 7442 7466
intro 7467
intro 7468
mp 7313 1065 1065
intro 7470
intro 7471
mp 7315 1065 7472
intro 7473
dne 7474
mp 7313 7469 7475
intro 7476
mp 169 1065 1065
intro 7478
intro 7479
mp 7315 1065 7480
intro 7481
dne 7482
mp 169 7477 7483
intro 7484
+ 4414 17
= 7486 886
imp 7487 80
imp 3129 7488
imp 7489 80
subst 7490 228 189 1065 1065
mp 7316 7485 7491
intro 7492
mp 7307 1065 1065
intro 7494
intro 7495
mp 7309 1065 7496
intro 7497
dne 7498
mp 7307 7493 7499
intro 7500
mp 7304 1065 1065
intro 7502
intro 7503
mp 7309 1065 7504
intro 7505
dne 7506
mp 7304 7501 7507
intro 7508
= 825 5
imp 7510 80
all 7511
imp 7512 80
+ 2778 123
= 7514 886
imp 7515 80
imp 7513 7516
imp 7517 80
subst 7518 228 189 1065 1065
mp 7310 7509 7519
mp 7300 1065 7520
intro 7521
gen 7522
mp 7277 7296 7523
intro 7524
dne 7525
intro 7526
intro 7527
gen 7528
gen 7529
gen 7530
gen 7531
gen 7532
gen 7533
mp 283 7274 7534
intro 7535
* 229 17
+ 7537 123
s 7538
+ 7539 1
= 7540 7538
imp 7541 80
all 7542
imp 7543 80
spec 177 235 1065
* 229 5
+ 7546 108
+ 7547 1
= 7548 7538
imp 7549 80
all 7550
imp 7551 80
= 7540 7547
imp 7553 80
all 7554
imp 7555 80
* 3194 108
+ 7557 228
s 7558
+ 7559 1
* 3194 17
+ 7561 123
= 7560 7562
imp 7563 80
all 7564
imp 7565 80
+ 7562 1
= 7567 5
imp 7568 80
all 7569
imp 7570 80
= 7560 5
imp 7572 80
all 7573
imp 7574 80
imp 7571 7575
imp 7566 7576
* 7422 123
+ 7578 700
s 7579
+ 7580 1
= 7581 17
imp 7582 80
all 7583
imp 7584 80
= 7581 5
imp 7586 80
all 7587
imp 7588 80
imp 104 7589
imp 7585 7590
all 7591
s 235
spec 121 7593 1065
spec 7592 238 7594
spec 7577 235 7595
+ 7537 229
+ 7597 1
= 7598 7547
imp 7599 80
all 7600
imp 7601 80
= 7540 7597
imp 7603 80
all 7604
imp 7605 80
+ 7557 3194
= 7560 7607
imp 7608 80
all 7609
imp 7610 80
+ 7607 1
= 7612 5
imp 7613 80
all 7614
imp 7615 80
imp 7616 7575
imp 7611 7617
spec 7592 5134 7594
spec 7618 238 7619
+ 7537 226
+ 7621 1
= 7622 7597
imp 7623 80
all 7624
imp 7625 80
= 7540 7621
imp 7627 80
all 7628
imp 7629 80
+ 7557 229
= 7560 7631
imp 7632 80
all 7633
imp 7634 80
+ 7631 1
= 7636 5
imp 7637 80
all 7638
imp 7639 80
imp 7640 7575
imp 7635 7641
+ 234 249
spec 7592 7643 7594
spec 7642 5134 7644
= 7593 7643
= 7539 1
imp 7647 7575
spec 106 7593 1065
spec 7648 7643 7649
= 1 7621
addS 234 108
law 7652
refl 7643
law 7654
subst 7651 7643 7593 7653 7655
mp 7646 7650 7656
mp 7630 7645 7657
+ 7537 1
= 7659 7537
imp 7660 80
all 7661
imp 7662 80
+ 7557 1
= 7664 7557
imp 7665 80
all 7666
imp 7667 80
+ 7557 5
= 7636 7669
imp 7670 80
all 7671
imp 7672 80
imp 7513 7673
imp 7668 7674
+ 7578 1
= 7676 7578
imp 7677 80
all 7678
imp 7679 80
+ 7578 17
+ 7681 1
+ 7578 5
= 7682 7683
imp 7684 80
all 7685
imp 7686 80
imp 104 7687
imp 7680 7688
all 7689
s 1170
* 7691 228
+ 7692 1
= 7693 108
imp 7694 80
all 7695
imp 7696 80
+ 7692 17
+ 7698 1
= 7699 131
imp 7700 80
all 7701
imp 7702 80
imp 104 7703
imp 7697 7704
all 7705
all 7706
spec 140 234 1065
spec 7707 234 7708
spec 7690 249 7709
spec 7675 226 7710
spec 88 234 1065
mp 7663 7711 7712
mp 233 7713 1065
mp 7626 7658 7714
mp 7606 7620 7715
+ 7546 1
= 7717 7547
imp 7718 80
all 7719
imp 7720 80
= 7598 7546
imp 7722 80
all 7723
imp 7724 80
= 7612 7561
imp 7726 80
all 7727
imp 7728 80
+ 7561 1
= 7730 5
imp 7731 80
all 7732
imp 7733 80
imp 7734 7616
imp 7729 7735
+ 7578 7422
+ 7737 1
= 7738 17
imp 7739 80
all 7740
imp 7741 80
= 7738 5
imp 7743 80
all 7744
imp 7745 80
imp 104 7746
imp 7742 7747
all 7748
spec 121 5134 1065
spec 7749 237 7750
spec 7736 238 7751
* 229 164
+ 7753 1
= 7754 7546
imp 7755 80
all 7756
imp 7757 80
= 7598 7753
imp 7759 80
all 7760
imp 7761 80
* 3194 249
= 7612 7763
imp 7764 80
all 7765
imp 7766 80
+ 7763 1
= 7768 5
imp 7769 80
all 7770
imp 7771 80
imp 7772 7616
imp 7767 7773
spec 7749 5130 7750
spec 7774 237 7775
= 5134 5130
= 7597 1
imp 7778 7616
spec 106 5134 1065
spec 7779 5130 7780
= 1 7753
mulS 226 5
law 7783
refl 5130
law 7785
subst 7782 5130 5134 7784 7786
mp 7777 7781 7787
mp 7762 7776 7788
= 825 229
imp 7790 80
all 7791
imp 7792 80
= 3199 3194
imp 7794 80
all 7795
imp 7796 80
* 3194 5
= 7768 7798
imp 7799 80
all 7800
imp 7801 80
imp 3129 7802
imp 7797 7803
= 7423 7422
imp 7805 80
all 7806
imp 7807 80
* 7422 17
+ 7809 1
* 7422 5
= 7810 7811
imp 7812 80
all 7813
imp 7814 80
imp 104 7815
imp 7808 7816
all 7817
+ 7691 1
= 7819 108
imp 7820 80
all 7821
imp 7822 80
* 7691 17
+ 7824 1
= 7825 144
imp 7826 80
all 7827
imp 7828 80
imp 104 7829
imp 7823 7830
all 7831
all 7832
spec 153 226 1065
spec 7833 226 7834
spec 7818 6 7835
spec 7804 1 7836
spec 88 226 1065
mp 7793 7837 7838
mp 182 7839 1065
mp 7758 7789 7840
mp 7725 7752 7841
= 238 238
spec 7719 17 1065
refl 238
law 7845
mp 7843 7844 7846
intro 7847
mp 7721 7842 7848
mp 7602 7716 7849
mp 7556 7596 7850
= 238 235
= 7547 1
imp 7853 7571
spec 106 238 1065
spec 7854 235 7855
= 1 7538
refl 235
law 7858
subst 7857 235 228 1065 7859
subst 7853 228 235 7860 1065
mp 7852 7856 7861
mp 7552 7851 7862
mp 7544 7545 7863
intro 7864
imp 200 80
spec 224 1 1065
spec 223 5 7867
mp 7866 7868 1065
mp 182 7865 7869
intro 7870
dne 7871
intro 7872
intro 7873
intro 7874
gen 7875
gen 7876
gen 7877
gen 7878
gen 7879
gen 7880
mp 248 7536 7881
intro 7882
imp 792 80
spec 206 1 1065
spec 205 5 7885
mp 200 7886 6772
spec 6962 1 6963
subst 792 1 5 1065 2274
mp 100 7888 7889
mp 104 1065 7890
intro 7891
mp 7884 7887 7892
intro 7893
gen 7894
gen 7895
mp 225 7883 7896
intro 7897
spec 194 1 1065
mp 188 7899 2277
intro 7900
gen 7901
mp 218 7898 7902
intro 7903
spec 3142 1 3143
spec 5746 5 7905
imp 273 3129
imp 117 7907
spec 206 5 1065
spec 7908 1 7909
mp 104 7910 1065
mp 183 7911 1065
mp 182 7906 7912
mp 200 7913 1065
mp 5771 5772 7914
intro 7915
dne 7916
intro 7917
intro 7918
gen 7919
gen 7920
mp 211 7904 7921
intro 7922
mp 188 7899 1065
spec 3345 1 1065
= 3338 1
subst 308 17 131 3184 4836
= 3338 124
+ 51 2865
+ 108 189
+ 123 6
= 1 7931
= 7931 1
+ 108 212
+ 51 5
+ 123 7935
= 7936 1
+ 51 109
+ 51 2815
= 7939 212
spec 2806 1 2807
refl 7938
law 7942
subst 7940 109 2865 7941 7943
+ 123 212
+ 51 124
= 7945 7946
spec 3273 51 3274
spec 7947 1 7948
subst 7937 7938 7929 7944 7949
= 7931 124
= 6 1
+ 1 51
spec 15 1 1065
spec 14 51 7954
+ 5 51
= 1 7956
= 7956 1
s 2129
s 6118
= 7960 189
add0 1
law 7962
refl 7959
law 7964
subst 7961 2129 1 7963 7965
addS 1 0
law 7967
subst 7958 7959 189 7966 7968
refl 7953
law 7970
subst 7957 7953 189 7969 7971
subst 7952 7953 212 7955 7972
refl 7930
law 7974
subst 7951 189 212 7973 7975
subst 7933 7934 7929 7950 7976
subst 7932 7930 7929 7977 7975
+ 51 108
+ 7979 1
+ 51 123
+ 7981 5
= 7982 1
+ 7981 1
= 7984 7946
+ 7935 1
+ 51 8
= 7986 7987
all 7988
spec 23 51 1065
spec 7989 108 7990
spec 7985 1 7991
subst 7983 7938 7929 7944 7992
= 3338 13
= 226 1
+ 108 51
spec 2806 51 2807
+ 123 51
= 1 7998
= 7998 1
s 4238
s 6151
= 8002 189
refl 8001
law 8004
subst 8003 4238 108 4240 8005
addS 108 0
law 8007
subst 8000 8001 249 8006 8008
refl 7996
law 8010
subst 7999 7996 249 8009 8011
subst 7995 7996 7979 7997 8012
refl 250
law 8014
subst 7994 249 7979 8013 8015
subst 7926 7980 7929 7993 8016
subst 7926 7929 7930 7978 8017
subst 7928 189 5 4864 8018
subst 7926 131 17 7927 8019
mp 361 7925 8020
intro 8021
mp 3347 1065 8022
intro 8023
gen 8024
mp 192 7924 8025
intro 8026
dne 8027
mp 364 1065 8028
intro 8029
= 108 109
subst 8031 0 1 2275 6023
subst 3179 25 5 1065 8032
mp 37 1065 8033
intro 8034
dne 8035
mp 364 1065 8036
intro 8037
mp 188 8030 8038
intro 8039
dne 8040
mp 364 1065 8041
intro 8042
gen 8043
mp 103 1065 8044
intro 8045
dne 8046
intro 8047
intro 8048
gen 8049
gen 8050
mp 207 7923 8051
intro 8052
imp 182 80
= 8 164
imp 8055 80
all 8056
imp 8057 80
imp 8054 8058
all 8059
imp 202 8060
all 8061
imp 93 80
imp 8063 388
all 8064
ind 202
mp 93 1065 2169
intro 8067
dne 8068
intro 8069
gen 8070
mp 8065 8066 8071
= 25 249
imp 8073 80
all 8074
imp 8075 80
= 8 226
imp 8077 80
all 8078
imp 8079 80
spec 171 1 1065
spec 170 17 8081
imp 5692 80
imp 8083 7341
spec 8084 1 1065
imp 5692 7304
spec 171 17 1065
spec 8086 1 8087
mp 117 8088 1065
subst 3139 189 5 4864 8089
mp 364 1065 8090
intro 8091
mp 5805 8085 8092
mp 5663 8082 8093
subst 8080 189 5 4864 8094
mp 8076 1065 8095
intro 8096
gen 8097
mp 192 7924 8098
intro 8099
dne 8100
mp 8058 1065 8101
intro 8102
= 8 249
imp 8104 80
all 8105
imp 8106 80
spec 93 6 1065
subst 8107 0 1 2275 8108
mp 8058 1065 8109
intro 8110
mp 188 8103 8111
intro 8112
dne 8113
intro 8114
gen 8115
intro 8116
gen 8117
mp 8062 8072 8118
mp 203 8053 8119
intro 8120
= 189 0
imp 8122 80
= 6 189
imp 8124 80
all 8125
imp 8126 80
imp 8123 8127
imp 194 8128
all 8129
imp 2065 80
= 0 189
imp 8132 80
all 8133
imp 8134 80
imp 8131 8135
ind 194
mp 2065 1065 2115
intro 8138
dne 8139
intro 8140
mp 8136 8137 8141
= 189 189
spec 8125 1 1065
refl 189
law 8145
mp 8143 8144 8146
intro 8147
intro 8148
intro 8149
gen 8150
mp 8130 8142 8151
mp 195 8121 8152
intro 8153
mp 182 7906 1065
spec 106 1 1065
spec 105 5 8156
mp 792 8157 4208
mp 200 8155 8158
mp 5771 5772 8159
intro 8160
intro 8161
gen 8162
gen 8163
mp 186 8154 8164
intro 8165
nz 1
law 8167
+ 5 189
= 8169 6118
+ 1 6
= 8171 2129
= 6 0
imp 8172 8173
+ 1 164
= 8175 13
= 164 5
imp 8176 8177
all 8178
spec 46 189 1065
spec 8179 0 8180
spec 8174 5 8181
+ 17 6
= 8183 1
+ 164 5
= 8185 1
subst 8186 5 6118 6124 1065
+ 51 13
= 1 8185
+ 51 17
+ 8190 5
= 8191 1
+ 51 18
= 8193 212
refl 7987
law 8195
subst 8194 8 13 2298 8196
+ 8190 1
+ 51 25
= 8198 8199
spec 7989 5 7990
spec 8200 1 8201
subst 8192 7987 8188 8197 8202
= 8185 13
spec 2296 51 2297
+ 17 51
= 1 8206
= 8206 1
s 4227
= 8209 189
refl 7960
law 8211
subst 8210 6118 5 6121 8212
addS 5 0
law 8214
subst 8208 7960 6 8213 8215
refl 7956
law 8217
subst 8207 7956 6 8216 8218
subst 5073 7956 7935 8205 8219
refl 7
law 8221
subst 8204 6 7935 8220 8222
subst 8186 7986 8188 8203 8223
subst 8189 7 8188 8224 8222
+ 5 212
+ 17 7935
= 8227 1
+ 17 212
= 8229 8199
+ 5 109
= 3247 8231
all 8232
spec 34 5 1065
spec 8233 51 8234
spec 8230 1 8235
subst 8228 7987 8188 8197 8236
= 8183 25
refl 8169
law 8239
subst 8238 189 212 7973 8240
subst 8184 8226 8188 8237 8241
subst 8184 8188 7 8225 8242
subst 8184 7 6118 8187 8243
mp 8170 8182 8244
mp 8122 8168 8245
mp 80 1065 8246
intro 8247
gen 8248
mp 175 1065 8249
intro 8250
dne 8251
intro 8252
gen 8253
mp 178 8166 8254
intro 8255
spec 7330 1 1065
= 3332 189
subst 343 5 25 5998 2266
+ 51 42
= 1 811
= 811 1
+ 42 51
+ 510 51
= 8264 1
+ 1 8190
= 8226 7987
spec 34 1 1065
spec 33 51 8268
spec 8267 17 8269
+ 1 8206
+ 5 7996
= 8272 8
spec 5327 51 5328
refl 8271
law 8275
subst 8273 8206 8190 8274 8276
= 5773 8231
spec 23 1 1065
spec 22 17 8279
spec 8278 51 8280
subst 8265 8271 8266 8277 8281
subst 8265 8266 8260 8270 8282
s 42
= 1 8264
+ 42 0
s 8286
+ 510 0
s 8288
= 8289 189
add0 42
law 8291
refl 8287
law 8293
subst 8290 8286 42 8292 8294
addS 42 0
law 8296
subst 8265 8287 8284 8295 8297
refl 8263
law 8299
subst 8285 8263 8284 8298 8300
= 811 189
refl 3399
law 8303
subst 8302 25 42 5329 8304
subst 8262 8284 8263 8301 8305
subst 8262 8263 8260 8283 8306
subst 8261 3399 8260 8307 8304
+ 7979 5
= 8309 1
+ 51 131
= 8311 212
refl 8199
law 8313
subst 8312 25 42 5329 8314
= 7980 7938
spec 7989 17 7990
spec 8316 1 8317
subst 8310 8199 8260 8315 8318
= 3332 13
= 249 1
= 1 7996
= 7996 1
= 8001 189
refl 8209
law 8325
subst 8324 4227 17 4229 8326
addS 17 0
law 8328
subst 8323 8209 164 8327 8329
refl 8206
law 8331
subst 8322 8206 164 8330 8332
subst 8321 8206 8190 8274 8333
refl 165
law 8335
subst 8320 164 8190 8334 8336
subst 3404 8198 8260 8319 8337
subst 3404 8260 3399 8308 8338
subst 8258 25 5 8259 8339
mp 166 8257 8340
intro 8341
mp 7332 1065 8342
intro 8343
gen 8344
mp 103 1065 8345
intro 8346
dne 8347
intro 8348
gen 8349
gen 8350
mp 172 8256 8351
intro 8352
spec 126 1 1065
+ 109 5
= 8355 18
= 2816 109
= 2815 108
imp 8357 8358
= 5909 8
= 767 5
imp 8360 8361
all 8362
spec 40 109 1065
spec 8363 17 8364
spec 8359 5 8365
+ 2815 17
= 8367 1
+ 1 510
+ 129 5
= 1 8370
= 8370 1
+ 425 5
= 8373 1
+ 5 2865
spec 8233 1 8234
spec 32 108 8376
+ 17 2815
= 8378 25
refl 8231
law 8380
subst 8379 109 2865 7941 8381
spec 3246 1 3251
subst 8374 8231 8375 8382 8383
subst 8374 8375 8369 8377 8384
= 8370 13
refl 155
law 8387
subst 8386 131 510 3180 8388
subst 8372 5773 8369 8385 8389
subst 8371 155 8369 8390 8388
+ 2865 5
+ 3267 17
= 8393 1
+ 1 131
+ 5 129
= 8396 8
refl 8395
law 8398
subst 8397 131 510 3180 8399
+ 3267 1
= 8401 2794
spec 22 108 8279
spec 8402 5 8403
subst 8394 8395 8369 8400 8404
= 8367 42
refl 8355
law 8407
subst 8406 109 2865 7941 8408
subst 8368 8392 8369 8405 8409
subst 8368 8369 155 8391 8410
subst 8368 155 18 1065 8411
mp 8356 8366 8412
mp 110 8354 8413
intro 8414
mp 128 1065 8415
intro 8416
gen 8417
mp 158 1065 8418
intro 8419
dne 8420
intro 8421
gen 8422
gen 8423
gen 8424
mp 163 8353 8425
intro 8426
* 228 108
+ 8428 1
= 8429 142
imp 8430 80
all 8431
imp 8432 80
* 700 123
+ 8434 1
= 8435 8428
imp 8436 80
all 8437
imp 8438 80
* 5 108
+ 8440 453
+ 8428 8441
= 8442 142
spec 8437 8441 1065
* 17 123
+ 8445 61
+ 8434 8446
= 8447 4414
subst 3304 2581 123 1065 3300
subst 1092 123 2581 8449 7457
* 1426 5
+ 8445 8451
+ 8434 8452
* 1426 1
= 8453 8454
= 1 2815
refl 109
law 8457
subst 8456 109 17 1065 8458
subst 308 17 109 8459 4836
= 8453 1
* 108 228
+ 8440 8462
+ 2778 8463
+ 61 8464
* 2581 109
* 1426 2815
= 1 8467
= 8467 1
* 3303 2865
* 3769 3267
= 8471 1
+ 61 8440
+ 2778 8462
+ 8473 8474
* 5 17
+ 8476 8445
* 123 700
+ 2784 8478
+ 8477 8479
= 8480 1
+ 8440 8474
+ 61 8482
+ 8445 8479
+ 8476 8484
+ 8476 1
= 8485 8486
+ 8445 2789
+ 8445 1
+ 2784 8489
= 8488 8490
+ 8462 8
+ 8462 1
+ 5 8493
= 8492 8494
all 8495
spec 34 8440 1065
spec 8496 2778 8497
spec 8491 8462 8498
refl 8483
law 8500
subst 8487 8482 8464 8499 8501
+ 8477 1
+ 8476 8489
= 8503 8504
* 17 108
+ 8506 5
+ 8507 1
+ 8506 8
= 8508 8509
all 8510
spec 23 61 1065
spec 8511 8440 8512
spec 8505 8474 8513
subst 8481 8483 8465 8502 8514
* 5 2865
* 228 2865
+ 8516 8517
* 17 3267
* 700 3267
+ 8519 8520
= 8521 1
+ 8473 8517
+ 8477 8520
= 8524 8503
= 8520 1
+ 429 8428
+ 701 8434
= 8528 1
+ 2778 8428
+ 2784 8434
= 8531 2789
spec 2827 108 2828
refl 8530
law 8534
subst 8532 8428 8462 8533 8535
+ 1 8434
= 8528 8537
refl 8527
law 8539
subst 8538 429 2778 2829 8540
subst 8529 8530 8474 8536 8541
* 700 8
+ 701 703
= 8543 8544
spec 6822 1 6823
spec 8545 108 8546
subst 8526 8527 8474 8542 8547
refl 8523
law 8549
subst 8525 8517 8474 8548 8550
+ 1 8520
= 8521 8552
= 8519 1
+ 56 8440
+ 66 8445
+ 1 8445
= 8556 8557
= 67 4410
spec 63 5 1065
spec 8559 1 8560
refl 8555
law 8562
subst 8558 56 61 8561 8563
* 108 8
+ 144 295
= 8565 8566
all 8567
spec 71 5 1065
spec 8568 1 8569
spec 69 108 8570
subst 8554 8555 8473 8564 8571
refl 8518
law 8573
subst 8553 8516 8473 8572 8574
subst 8522 8523 8475 8551 8575
* 3769 1
+ 67 703
= 8577 8578
* 131 1
+ 295 56
= 8580 8581
all 8582
spec 77 5 1065
spec 8583 228 8584
spec 8579 2865 8585
subst 8472 8518 8475 8576 8586
subst 8472 8475 8465 8515 8587
* 3303 109
* 3769 2815
= 8590 8577
refl 8589
law 8592
subst 8591 109 2865 7941 8593
* 1 2815
= 8467 8595
refl 8466
law 8597
subst 8596 2581 3303 3305 8598
subst 8469 8589 8470 8594 8599
subst 8469 8470 8465 8588 8600
subst 8468 8466 8465 8601 8598
+ 2778 8440
+ 61 8603
+ 8462 8604
+ 2784 8445
+ 8476 8606
+ 8478 8607
= 8608 1
+ 8462 8603
+ 61 8610
+ 8478 8606
+ 8476 8612
= 8613 8486
= 8612 1
+ 8462 8440
+ 2778 8616
+ 8478 8445
+ 2784 8618
= 8619 2789
+ 8478 1
+ 1 8478
= 8621 8622
spec 15 8462 1065
spec 8623 8440 8624
refl 8617
law 8626
subst 8620 8616 8463 8625 8627
+ 8478 2789
+ 2784 8621
= 8629 8630
* 228 886
+ 8632 8
+ 8632 1
+ 5 8634
= 8633 8635
all 8636
spec 34 8462 1065
spec 8637 2778 8638
spec 8631 8440 8639
subst 8615 8617 8464 8628 8640
refl 8611
law 8642
subst 8614 8610 8464 8641 8643
+ 8478 8486
+ 8476 8621
= 8645 8646
spec 8637 61 8638
spec 8647 8603 8648
subst 8609 8611 8465 8644 8649
* 2581 1
+ 8440 8651
+ 8462 8652
+ 8478 8452
= 8654 8621
= 8452 1
+ 61 2778
+ 8440 8657
+ 8476 2784
+ 8445 8659
= 8660 1
+ 8440 2778
+ 61 8662
+ 8445 2784
+ 8476 8664
= 8665 8486
= 8489 8557
spec 15 8440 1065
spec 8667 2778 8668
refl 8663
law 8670
subst 8666 8662 8603 8669 8671
+ 8445 8486
= 8673 8504
spec 8496 61 8497
spec 8674 2778 8675
subst 8661 8663 8604 8672 8676
= 8452 8489
= 8451 1
* 3303 1
* 3769 5
= 8681 1
+ 56 429
+ 66 701
= 8684 1
+ 61 429
+ 8476 701
= 8687 8486
refl 8686
law 8689
subst 8688 429 2778 2829 8690
= 8684 2833
refl 8683
law 8693
subst 8692 56 61 8561 8694
subst 8685 8686 8657 8691 8695
spec 8579 1 8585
subst 8682 8683 8657 8696 8697
= 8451 61
refl 8651
law 8700
subst 8699 2581 3303 3305 8701
subst 8679 8680 8657 8698 8702
refl 8652
law 8704
subst 8678 8651 8657 8703 8705
subst 8656 8658 8604 8677 8706
refl 8653
law 8708
subst 8655 8652 8604 8707 8709
+ 1 8452
= 8453 8711
+ 8428 8652
refl 8713
law 8714
subst 8712 8428 8462 8533 8715
subst 8461 8653 8605 8710 8716
subst 8461 8605 8465 8650 8717
subst 8461 8465 8466 8602 8718
subst 8455 109 17 8460 8719
subst 8448 2581 123 8450 8720
mp 8443 8444 8721
intro 8722
mp 8439 1065 8723
intro 8724
gen 8725
mp 112 1065 8726
intro 8727
dne 8728
mp 8433 1065 8729
intro 8730
gen 8731
mp 127 1065 8732
intro 8733
dne 8734
intro 8735
intro 8736
gen 8737
gen 8738
gen 8739
gen 8740
mp 154 8427 8741
intro 8742
+ 883 1
= 8744 129
imp 8745 80
all 8746
imp 8747 80
+ 897 1
= 8749 883
imp 8750 80
all 8751
imp 8752 80
+ 883 8
= 8754 129
spec 8751 8 1065
+ 897 18
= 8757 2865
= 8757 5921
= 8757 1
+ 5 845
+ 1 8761
+ 2581 109
+ 1426 2815
= 1 8764
= 8764 1
+ 3303 2865
+ 3769 3267
= 8768 1
+ 1 845
+ 5 8770
spec 32 845 8376
+ 228 2865
+ 5 8773
+ 700 3267
+ 17 8775
= 8776 25
= 8775 1
+ 1 883
+ 5 897
= 8780 8
refl 8779
law 8782
subst 8781 883 845 2591 8783
spec 2560 1 2561
spec 5284 108 8785
subst 8778 8779 8770 8784 8786
refl 8774
law 8788
subst 8777 8773 8770 8787 8789
+ 3769 1
+ 17 2545
= 8791 8792
spec 3249 228 3250
spec 8793 2865 8794
subst 8769 8774 8771 8790 8795
subst 8769 8771 8762 8772 8796
+ 3303 109
+ 3769 2815
= 8799 8791
refl 8798
law 8801
subst 8800 109 2865 7941 8802
+ 1 2815
= 8764 8804
refl 8763
law 8806
subst 8805 2581 3303 3305 8807
subst 8766 8798 8767 8803 8808
subst 8766 8767 8762 8797 8809
subst 8765 8763 8762 8810 8807
+ 845 13
+ 2309 2293
= 8813 1
+ 1 3303
+ 108 8815
+ 5 3769
+ 123 8817
= 8818 1
+ 108 3303
+ 1 8820
+ 123 3769
+ 5 8822
= 8823 8
spec 3270 228 3275
refl 8821
law 8826
subst 8824 8820 8761 8825 8827
spec 3273 1 3274
spec 2795 3303 8829
subst 8819 8821 8762 8828 8830
+ 228 13
+ 108 8832
+ 700 2293
+ 123 8834
= 8835 124
= 8834 1
+ 1 2581
+ 5 1426
= 8839 8
refl 8838
law 8841
subst 8840 2581 3303 3305 8842
spec 5284 5 8785
subst 8837 8838 8815 8843 8844
refl 8833
law 8846
subst 8836 8832 8815 8845 8847
spec 2580 13 2587
subst 8814 8833 8816 8848 8849
subst 8814 8816 8762 8831 8850
+ 845 8
+ 2309 18
= 8853 2579
refl 8852
law 8855
subst 8854 8 13 2298 8856
+ 1 18
= 8757 8858
refl 8754
law 8860
subst 8859 883 845 2591 8861
subst 8760 8852 8812 8857 8862
subst 8760 8812 8762 8851 8863
subst 8760 8762 8763 8811 8864
subst 8759 109 17 8460 8865
subst 8758 2581 123 8450 8866
mp 8755 8756 8867
intro 8868
mp 8753 1065 8869
intro 8870
gen 8871
mp 112 1065 8872
intro 8873
dne 8874
mp 8748 1065 8875
intro 8876
gen 8877
mp 127 1065 8878
intro 8879
dne 8880
intro 8881
intro 8882
gen 8883
gen 8884
gen 8885
gen 8886
mp 141 8743 8887
intro 8888
= 2793 17
spec 6990 8 1065
+ 228 18
= 8892 1
= 8892 13
refl 2815
law 8895
subst 768 2815 108 1065 8896
refl 108
law 8898
subst 1794 108 2815 8897 8899
+ 1 3267
+ 767 5
= 1 8902
= 8902 1
+ 3749 5
= 8905 1
+ 5 2805
spec 32 123 8376
+ 17 2581
= 8909 25
spec 2568 1 2569
refl 2794
law 8912
subst 8910 124 2805 8911 8913
+ 17 2566
= 5793 8915
spec 3249 123 3250
spec 8916 1 8917
subst 8906 2794 8907 8914 8918
subst 8906 8907 8901 8908 8919
= 8902 13
refl 2816
law 8922
subst 8921 2815 3267 3280 8923
subst 8904 8401 8901 8920 8924
subst 8903 2816 8901 8925 8923
+ 123 13
+ 228 2293
= 8928 1
+ 5 767
= 8930 8
refl 8804
law 8932
subst 8931 2815 3267 3280 8933
spec 5285 1 5286
spec 3272 5 8935
subst 8929 8804 8901 8934 8936
= 8892 2566
refl 2793
law 8939
subst 8938 8 13 2298 8940
subst 8893 8927 8901 8937 8941
subst 8893 8901 2816 8926 8942
subst 8894 2815 108 8900 8943
subst 8893 109 17 8460 8944
mp 8890 8891 8945
intro 8946
mp 6992 1065 8947
intro 8948
gen 8949
mp 112 1065 8950
intro 8951
dne 8952
mp 5835 1065 8953
intro 8954
gen 8955
mp 112 1065 8956
intro 8957
dne 8958
intro 8959
intro 8960
gen 8961
gen 8962
gen 8963
mp 122 8889 8964
intro 8965
= 6118 1
spec 102 0 1065
= 4227 1
subst 8969 5 1 1065 6121
mp 8967 8968 8970
intro 8971
intro 8972
gen 8973
gen 8974
mp 107 8966 8975
intro 8976
= 7953 189
spec 96 51 1065
= 1 6
subst 8980 189 212 7973 8146
subst 7958 212 189 8981 7955
mp 8978 8979 8982
intro 8983
gen 8984
mp 99 8977 8985
intro 8986
spec 91 1 1065
mp 3 8988 4510
intro 8989
gen 8990
mp 94 8987 8991
intro 8992
= 2129 1
spec 86 0 1065
mp 8994 8995 7963
intro 8996
gen 8997
mp 89 8993 8998
intro 8999
* 1 0
= 9001 0
spec 81 0 1065
mul0 1
law 9004
mp 9002 9003 9005
intro 9006
gen 9007
mp 84 9000 9008
intro 9009
* 483 5
= 9011 1
* 1 18
* 5 483
= 9014 1
+ 4410 61
+ 8440 8476
= 9017 1
+ 67 61
+ 144 8476
= 9020 4309
spec 63 1 1065
spec 62 5 9022
refl 9019
law 9024
subst 9021 61 56 9023 9025
+ 1 8476
= 9017 9027
spec 62 17 9022
refl 9016
law 9030
subst 9028 4410 67 9029 9031
subst 9018 9019 74 9026 9032
* 5 109
+ 8440 56
= 9034 9035
spec 71 1 1065
spec 70 17 9037
spec 9036 5 9038
subst 9015 9016 74 9033 9039
* 483 1
* 1 483
= 9041 9042
spec 63 18 1065
spec 9043 1 9044
subst 9012 9013 74 9040 9045
gen 9046
gen 9047
gen 9048
mp 78 9010 9049
intro 9050
* 17 8169
* 17 189
+ 66 9053
= 9052 9054
imp 69 9055
all 9056
* 5 2129
+ 56 2119
= 9058 9059
ind 69
* 17 6118
= 9062 1
= 66 1
+ 56 0
+ 66 0
= 9066 332
= 1 2123
refl 2119
law 9069
subst 9068 2119 0 2132 9070
refl 9065
law 9072
subst 9067 0 2119 9071 9073
= 1 9066
add0 56
law 9076
subst 9075 9065 56 9077 9073
subst 9064 9065 9059 9074 9078
= 9062 67
refl 9058
law 9081
subst 9080 2129 1 7963 9082
subst 9063 56 9059 9079 9083
mp 9060 9061 9084
* 108 8183
= 9086 1
* 17 9
s 18
* 108 9089
= 9090 1
+ 65 17
* 108 18
+ 9093 108
= 9094 1
+ 68 17
+ 585 144
+ 9097 108
= 9098 1
+ 67 17
+ 66 9100
+ 144 108
+ 585 9102
= 9103 586
* 108 6
= 1 9105
mulS 17 1
law 9107
refl 9053
law 9109
subst 9106 9053 9100 9108 9110
refl 9101
law 9112
subst 9104 9100 9053 9111 9113
+ 9097 1
+ 585 4309
= 9115 9116
+ 4561 1
+ 255 8
= 9118 9119
all 9120
spec 23 66 1065
spec 9121 67 9122
spec 9117 17 9123
subst 9099 9101 9054 9114 9124
= 9094 2865
refl 9092
law 9127
subst 9126 65 68 1065 9128
subst 9095 9096 9054 9125 9129
mulS 17 8
law 9131
subst 9091 9092 9054 9130 9132
= 9086 295
addS 5 1
law 9135
refl 9052
law 9137
subst 9134 8169 9 9136 9138
subst 9087 9088 9054 9133 9139
intro 9140
gen 9141
mp 9057 9085 9142
gen 9143
gen 9144
mp 72 9051 9145
intro 9146
* 5 189
* 189 5
= 9148 9149
imp 62 9150
all 9151
= 9001 48
ind 62
= 2119 1
= 1 648
refl 48
law 9157
subst 9156 48 0 4231 9158
subst 9155 0 48 9159 9005
mp 9153 9154 9160
* 17 6
= 9162 1
+ 56 5
+ 66 17
= 9165 1
+ 61 5
* 6 17
= 1 9168
spec 59 1 1065
spec 58 5 9170
refl 9149
law 9172
subst 9169 9149 9167 9171 9173
= 9165 42
refl 9164
law 9176
subst 9175 56 61 1065 9177
subst 9166 9167 9149 9174 9178
mulS 5 1
law 9180
subst 9163 9164 9149 9179 9181
intro 9182
gen 9183
mp 9152 9161 9184
gen 9185
mp 64 9147 9186
intro 9187
* 6 189
+ 9148 189
= 9189 9190
imp 58 9191
all 9192
+ 9001 0
= 5004 9194
ind 58
= 5008 1
= 1 2120
add0 9001
law 9199
refl 9194
law 9201
subst 9198 9194 9001 9200 9202
= 1 2119
refl 9001
law 9205
subst 9204 9001 0 9005 9206
subst 2163 9001 9194 9203 9207
subst 9197 0 9194 9208 5012
mp 9195 9196 9209
* 164 6
= 9211 1
+ 7349 164
= 9213 1
+ 57 6
+ 66 5
+ 9216 164
= 9217 1
+ 57 5
s 9219
+ 9216 17
s 9221
= 9222 1
+ 9164 1
s 9224
+ 9165 5
s 9226
= 9227 1
+ 9164 189
+ 9165 6
= 9230 8171
= 1 9162
refl 9148
law 9233
subst 9232 9148 9164 9181 9234
refl 9229
law 9236
subst 9231 9164 9148 9235 9237
= 1 9230
addS 9164 1
law 9240
subst 9239 9229 9225 9241 9237
subst 9228 9229 9190 9238 9242
= 9222 189
+ 9216 1
+ 332 5
= 9245 9246
+ 4501 1
+ 586 5
= 9248 9249
all 9250
spec 29 56 1065
spec 9251 1 9252
spec 9247 5 9253
refl 9220
law 9255
subst 9244 9219 9224 9254 9256
subst 9223 9225 9190 9243 9257
addS 57 5
law 9259
subst 9218 9220 9190 9258 9260
= 9213 8175
subst 9262 55 57 1065 5149
subst 9214 9215 9190 9261 9263
mulS 6 1
law 9265
subst 9212 5147 9190 9264 9266
intro 9267
gen 9268
mp 9193 9210 9269
gen 9270
mp 60 9188 9271
intro 9272
= 6958 1
+ 9001 1
+ 2119 5
= 9276 1
= 9276 13
refl 9275
law 9279
subst 9278 9001 0 9005 9280
subst 9277 2 1 4510 9281
mulS 1 0
law 9283
subst 9274 9275 1 9282 9284
gen 9285
mp 54 9273 9286
intro 9287
* 0 189
= 9289 0
imp 49 9290
all 9291
* 0 0
= 9293 0
ind 49
mul0 0
law 9296
mp 9294 9295 9297
* 0 6
= 9299 1
+ 48 0
+ 648 0
= 9302 1
add0 48
law 9304
subst 9303 48 0 1065 9305
mulS 0 1
law 9307
subst 9300 9301 0 9306 9308
intro 9309
gen 9310
mp 9292 9298 9311
mp 50 9288 9312
intro 9313
= 109 25
imp 9315 4124
= 124 8
imp 9317 4576
all 9318
spec 40 17 1065
spec 9319 5 9320
spec 9316 1 9321
= 510 1
spec 14 5 7954
subst 9323 13 8 9324 1065
subst 6005 42 8 9325 5329
mp 36 9322 9326
intro 9327
gen 9328
gen 9329
gen 9330
mp 47 9314 9331
intro 9332
+ 17 189
= 9334 8169
imp 9335 37
imp 38 9336
all 9337
= 6118 2129
imp 9339 100
ind 38
subst 8969 2129 1 7963 1065
subst 272 6118 1 9342 6124
intro 9343
mp 9340 9341 9344
= 3399 9
inj 25 8
law 9347
+ 108 6
= 9349 1
subst 9350 8169 9 9136 1065
= 1 9349
addS 17 1
law 9353
refl 9334
law 9355
subst 9352 9334 3399 9354 9356
subst 8262 9334 9 9351 9357
mp 9346 9348 9358
mp 36 1065 9359
intro 9360
intro 9361
gen 9362
mp 9338 9345 9363
gen 9364
gen 9365
mp 41 9333 9366
intro 9367
+ 108 18
= 9369 1
+ 483 5
= 9371 1
+ 2293 1
+ 17 109
= 500 9374
spec 3249 17 3250
spec 9375 1 9376
= 9371 13
refl 19
law 9379
subst 9378 18 2293 5754 9380
subst 9372 9373 31 9377 9381
= 1 9371
+ 483 1
+ 108 25
= 9384 9385
spec 2818 5 2819
spec 9386 1 9387
subst 9383 19 20 9388 9380
subst 9370 19 31 9382 9389
gen 9390
gen 9391
gen 9392
mp 35 9368 9393
intro 9394
+ 17 13
+ 131 17
= 1 9397
spec 2818 1 2819
spec 3248 5 9399
refl 26
law 9401
subst 9398 26 9396 9400 9402
= 9369 109
refl 20
law 9405
subst 9404 8 13 2298 9406
subst 9370 9396 26 9403 9407
subst 9372 20 26 9408 9388
gen 9409
gen 9410
gen 9411
mp 30 9395 9412
intro 9413
+ 18 189
+ 17 8169
= 9415 9416
imp 21 9417
all 9418
+ 8 0
+ 5 2129
= 9420 9421
ind 21
+ 18 0
= 9424 1
= 18 25
= 1 6118
refl 2129
law 9428
subst 9427 2129 1 7963 9429
subst 9426 1 2129 9430 2300
add0 8
law 9432
subst 9425 8 9421 9431 9433
mp 9422 9423 9434
+ 483 6
= 9436 1
s 19
s 9371
= 9439 1
s 20
s 9369
= 9442 1
+ 17 9
+ 108 9089
= 9445 109
= 1 8183
subst 9447 8169 9 9136 8240
refl 9444
law 9449
subst 9446 9 8169 9448 9450
= 1 9445
addS 17 8
law 9453
subst 9452 9444 9441 9454 9450
subst 9443 9444 9416 9451 9455
= 9439 189
refl 9438
law 9458
subst 9457 19 20 1065 9459
subst 9440 9441 9416 9456 9460
addS 18 1
law 9462
subst 9437 9438 9416 9461 9463
intro 9464
gen 9465
mp 9419 9435 9466
gen 9467
gen 9468
mp 24 9414 9469
intro 9470
+ 189 5
= 8169 9472
imp 14 9473
all 9474
= 2129 2
ind 14
= 1 6563
refl 2
law 9479
subst 9478 2 1 4510 9480
subst 8967 1 2 9481 7963
mp 9476 9477 9482
= 9089 1
s 13
+ 6 17
= 1 9486
spec 11 1 1065
spec 10 5 9488
refl 9472
law 9490
subst 9487 9472 9485 9489 9491
= 9089 189
refl 9
law 9494
subst 9493 8 13 1065 9495
subst 9484 9485 9472 9492 9496
subst 8184 9 9472 9497 9136
intro 9498
gen 9499
mp 9475 9483 9500
gen 9501
mp 16 9471 9502
intro 9503
+ 6 189
s 8169
= 9505 9506
imp 10 9507
all 9508
+ 189 0
= 9510 7959
ind 10
+ 6 0
= 9513 1
subst 8124 1 2129 9430 8146
add0 189
law 9516
subst 9514 189 7959 9515 9517
mp 9511 9512 9518
+ 164 6
= 9520 1
s 7
s 8185
= 9523 1
s 9
s 9089
= 9526 189
refl 9525
law 9528
subst 9527 9 8169 9448 9529
= 9523 189
refl 9522
law 9532
subst 9531 7 9 1065 9533
subst 9524 9525 9506 9530 9534
addS 6 1
law 9536
subst 9521 9522 9506 9535 9537
intro 9538
gen 9539
mp 9509 9519 9540
gen 9541
mp 12 9504 9542
intro 9543
+ 0 189
= 9545 189
imp 3 9546
all 9547
= 2126 0
ind 3
mp 9549 9550 2128
+ 0 6
= 9552 1
s 2
s 6563
= 9555 189
refl 9554
law 9557
subst 9556 2 1 1065 9558
addS 0 1
law 9560
subst 9553 9554 189 9559 9561
intro 9562
gen 9563
mp 9548 9551 9564
mp 4 9544 9565"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 9 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = (n0 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = (n0 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n1 + (n2 + n3))) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = (n0 * n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = n0) → (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = 0))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = n1))))) → ((((n2 = 0) → (n4 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = (n0 + n1)))))) → ((((n2 = 0) → (n5 = (n0 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = (n0 + n3)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (n3 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = (n1 + n3)))))) → ((((n0 = 0) → (n5 = (n4 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n4 + n2)))))) → ((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n1 + (n2 + n3))))))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = (n0 * n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (n0 * n1)))))) → (n2 = 0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n2) = n1))))) → (((n2 + n3) = n0) → ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + n3)))))) → (n4 = 0)))))))))))))))) :=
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
