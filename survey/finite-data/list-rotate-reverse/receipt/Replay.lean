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
v n8
= 379 1
= 81 227
imp 380 381
v n9
= 8 383
imp 384 10
all 385
imp 386 10
s 227
+ 388 3
= 389 383
imp 390 10
all 391
imp 392 10
* 383 3
+ 394 227
= 395 379
imp 396 10
all 397
imp 398 10
imp 399 10
imp 393 400
imp 401 10
imp 387 402
imp 403 10
imp 382 404
imp 405 10
= 82 379
+ 359 7
= 408 379
+ 184 7
= 410 379
+ 46 59
= 22 412
imp 380 413
s 46
+ 415 3
= 416 383
imp 417 10
all 418
imp 419 10
+ 394 46
+ 59 81
= 421 422
imp 423 10
all 424
imp 425 10
imp 426 10
imp 420 427
imp 428 10
imp 387 429
imp 430 10
imp 414 431
imp 432 10
+ 4 227
= 3 434
imp 380 435
= 15 383
imp 437 10
all 438
imp 439 10
+ 394 0
+ 22 379
= 441 442
imp 443 10
all 444
imp 445 10
imp 446 10
imp 440 447
imp 448 10
imp 387 449
imp 450 10
imp 436 451
imp 452 10
imp 453 148
imp 433 454
imp 411 455
imp 409 456
imp 407 457
imp 406 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
imp 468 10
imp 378 469
imp 470 10
imp 471 10
imp 325 472
imp 473 10
imp 474 10
imp 305 475
imp 476 10
imp 477 10
imp 297 478
imp 479 10
imp 480 10
imp 222 481
imp 482 10
imp 483 10
imp 171 484
imp 485 10
imp 486 10
imp 123 487
imp 488 10
imp 489 10
imp 44 490
imp 491 10"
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
v n8
= 1047 0
= 700 886
imp 1048 1049
v n9
= 212 1051
imp 1052 80
all 1053
imp 1054 80
s 886
+ 1056 1
= 1057 1051
imp 1058 80
all 1059
imp 1060 80
* 1051 1
+ 1062 886
= 1063 1047
imp 1064 80
all 1065
imp 1066 80
imp 1067 80
imp 1061 1068
imp 1069 80
imp 1055 1070
imp 1071 80
imp 1050 1072
imp 1073 80
= 755 1047
+ 129 51
= 1076 1047
+ 131 51
= 1078 1047
+ 123 228
= 108 1080
imp 1048 1081
= 227 1051
imp 1083 80
all 1084
imp 1085 80
+ 1062 123
+ 228 700
= 1087 1088
imp 1089 80
all 1090
imp 1091 80
imp 1092 80
imp 1086 1093
imp 1094 80
imp 1055 1095
imp 1096 80
imp 1082 1097
imp 1098 80
+ 17 886
= 1 1100
imp 1048 1101
= 7 1051
imp 1103 80
all 1104
imp 1105 80
+ 1062 5
+ 108 1047
= 1107 1108
imp 1109 80
all 1110
imp 1111 80
imp 1112 80
imp 1106 1113
imp 1114 80
imp 1055 1115
imp 1116 80
imp 1102 1117
imp 1118 80
imp 1119 792
imp 1099 1120
imp 1079 1121
imp 1077 1122
imp 1075 1123
imp 1074 1124
all 1125
all 1126
all 1127
all 1128
all 1129
all 1130
all 1131
all 1132
all 1133
imp 1134 80
imp 1046 1135
imp 1136 80
imp 1137 80
imp 1010 1138
imp 1139 80
imp 1140 80
imp 961 1141
imp 1142 80
imp 1143 80
imp 956 1144
imp 1145 80
imp 1146 80
imp 867 1147
imp 1148 80
imp 1149 80
imp 810 1150
imp 1151 80
imp 1152 80
imp 791 1153
imp 1154 80
hyp
mp 369 1156 1156
mp 791 1156 1156
mp 810 1156 1156
mp 867 1156 1156
mp 956 1156 1156
mp 961 1156 1156
mp 1010 1156 1156
mp 1046 1156 1156
mp 1134 1164 1156
intro 1165
mp 1137 1163 1166
intro 1167
mp 1140 1162 1168
intro 1169
mp 1143 1161 1170
intro 1171
mp 1146 1160 1172
intro 1173
mp 1149 1159 1174
intro 1175
mp 1152 1158 1176
intro 1177
mp 1155 1157 1178
intro 1179
intro 1180
+ 123 1051
v n10
* 1183 5
+ 1182 1184
* 1183 1
+ 108 1186
= 1185 1187
imp 1188 80
all 1189
imp 1190 80
imp 1191 80
all 1192
imp 1193 80
imp 1194 792
imp 792 1194
imp 1196 80
imp 1195 1197
= 5 5
imp 1048 1199
= 165 1051
imp 1201 80
all 1202
imp 1203 80
+ 1062 17
= 1205 17
imp 1206 80
all 1207
imp 1208 80
imp 1209 80
imp 1204 1210
imp 1211 80
imp 1055 1212
imp 1213 80
imp 1200 1214
imp 1215 80
= 1051 0
= 5 1108
imp 1217 1218
= 212 1183
imp 1220 80
all 1221
imp 1222 80
= 165 1183
imp 1224 80
all 1225
imp 1226 80
+ 1186 17
= 1228 1182
imp 1229 80
all 1230
imp 1231 80
imp 1232 80
imp 1227 1233
imp 1234 80
imp 1223 1235
imp 1236 80
imp 1219 1237
imp 1238 80
imp 1217 343
= 7 1183
imp 1241 80
all 1242
imp 1243 80
+ 1186 5
= 1245 108
imp 1246 80
all 1247
imp 1248 80
imp 1249 80
imp 1244 1250
imp 1251 80
imp 1223 1252
imp 1253 80
imp 1240 1254
imp 1255 80
+ 228 1183
v n11
* 1258 5
+ 1257 1259
* 1258 1
+ 123 1261
= 1260 1262
imp 1263 80
all 1264
imp 1265 80
imp 1266 80
all 1267
imp 1268 80
imp 1269 100
imp 100 1269
imp 1271 80
imp 1270 1272
imp 1273 80
imp 1256 1274
imp 1239 1275
= 1183 0
= 5 1182
imp 1277 1278
= 212 1258
imp 1280 80
all 1281
imp 1282 80
= 165 1258
imp 1284 80
all 1285
imp 1286 80
+ 1261 17
= 1288 1257
imp 1289 80
all 1290
imp 1291 80
imp 1292 80
imp 1287 1293
imp 1294 80
imp 1283 1295
imp 1296 80
imp 1279 1297
imp 1298 80
imp 1277 308
= 7 1258
imp 1301 80
all 1302
imp 1303 80
+ 1261 5
= 1305 123
imp 1306 80
all 1307
imp 1308 80
imp 1309 80
imp 1304 1310
imp 1311 80
imp 1283 1312
imp 1313 80
imp 1300 1314
imp 1315 80
+ 700 1258
v n12
* 1318 5
+ 1317 1319
* 1318 1
+ 228 1321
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
imp 1299 1335
all 1336
= 1258 0
= 5 1257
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
+ 886 1318
v n13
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
v n14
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
spec 722 1047 1156
spec 1460 1100 1461
spec 1399 5 1462
spec 1337 1 1463
spec 1276 5 1464
mp 1119 1465 1156
* 1047 0
+ 1467 5
= 1468 5
imp 1469 80
imp 1204 1470
imp 1471 80
* 1051 0
+ 1473 1
= 1474 17
imp 1475 80
imp 1244 1476
imp 1477 80
imp 1478 1256
+ 1184 1
= 1480 108
imp 1481 80
imp 1304 1482
imp 1483 80
imp 1484 1316
all 1485
= 332 123
imp 1487 80
imp 313 1488
imp 1489 80
= 1 123
imp 284 1491
= 314 228
imp 1493 80
all 1494
imp 1495 80
imp 1496 80
imp 313 1497
imp 1498 80
imp 290 1499
imp 1500 80
imp 1492 1501
imp 1502 80
imp 1490 1503
all 1504
all 1505
spec 340 5 1156
spec 1506 1047 1507
spec 1486 0 1508
spec 1479 5 1509
+ 6 108
= 1511 1047
spec 1202 108 1156
+ 164 123
= 1514 1
+ 51 510
= 1 1076
= 1076 1
+ 510 51
+ 425 51
= 1520 1
+ 51 108
+ 5 1522
+ 17 212
+ 51 25
= 1524 1525
+ 108 8
+ 5 109
= 1527 1528
all 1529
spec 34 5 1156
spec 1530 51 1531
spec 1526 108 1532
+ 108 51
+ 5 1534
+ 123 51
+ 17 1536
= 1537 25
+ 1 123
= 124 1539
spec 15 108 1156
spec 1540 51 1541
refl 1535
law 1543
subst 1538 1534 1522 1542 1544
+ 425 1
+ 17 124
= 1546 1547
= 155 1527
all 1549
spec 23 5 1156
spec 1550 108 1551
spec 1548 51 1552
subst 1521 1535 1523 1545 1553
subst 1521 1523 1516 1533 1554
+ 1 51
= 1076 1556
spec 1540 5 1541
refl 1078
law 1559
subst 1557 131 510 1558 1560
subst 1518 1519 1516 1555 1561
subst 1517 1078 1516 1562 1560
+ 51 5
+ 1564 108
+ 51 17
+ 1566 1
= 1567 1525
+ 1564 1
+ 51 8
= 1569 1570
all 1571
spec 23 51 1156
spec 1572 5 1573
spec 1568 108 1574
= 1514 1539
= 164 1
+ 5 51
= 25 42
spec 15 5 1156
spec 1579 51 1580
+ 17 51
= 1 1582
= 1582 1
+ 5 0
s 1585
+ 17 0
s 1587
= 1588 189
add0 5
law 1590
refl 1586
law 1592
subst 1589 1585 5 1591 1593
addS 5 0
law 1595
subst 1584 1586 6 1594 1596
refl 1578
law 1598
subst 1583 1578 6 1597 1599
subst 1577 1578 1564 1581 1600
refl 1511
law 1602
subst 1576 6 1564 1601 1603
subst 1515 1565 1516 1575 1604
subst 1515 1516 1078 1563 1605
subst 1515 1078 1047 1156 1606
mp 1512 1513 1607
intro 1608
mp 1204 1156 1609
+ 1473 17
= 1611 1
+ 0 5
spec 3 5 1156
= 1611 42
mul0 1047
law 1616
refl 1468
law 1618
subst 1615 1467 0 1617 1619
subst 1612 1613 5 1614 1620
mp 1469 1610 1621
intro 1622
mp 1472 1510 1623
mp 1216 1466 1624
mp 1195 1156 1156
intro 1626
intro 1627
mp 1198 1625 1628
intro 1629
dne 1630
+ 123 1047
+ 1632 1184
= 1633 1187
imp 1634 80
all 1635
imp 1636 80
imp 1637 80
all 1638
imp 1639 80
+ 1632 1186
= 1185 1641
imp 1642 80
all 1643
imp 1644 80
imp 1645 80
all 1646
imp 1647 80
+ 228 1051
+ 1649 1261
= 1260 1650
imp 1651 80
all 1652
imp 1653 80
imp 1654 80
all 1655
imp 1656 80
+ 1649 1259
+ 17 1261
= 1658 1659
imp 1660 80
all 1661
imp 1662 80
imp 1663 80
all 1664
imp 1665 80
= 1260 1659
imp 1667 80
all 1668
imp 1669 80
imp 1670 80
all 1671
imp 1672 80
imp 1666 1673
imp 1657 1674
+ 108 1321
= 1320 1676
imp 1677 80
all 1678
imp 1679 80
imp 1680 80
all 1681
imp 1682 80
+ 108 1319
+ 17 1321
= 1684 1685
imp 1686 80
all 1687
imp 1688 80
imp 1689 80
all 1690
imp 1691 80
= 1320 1685
imp 1693 80
all 1694
imp 1695 80
imp 1696 80
all 1697
imp 1698 80
imp 1692 1699
imp 1683 1700
all 1701
+ 17 700
+ 123 1380
+ 108 1382
= 1704 1705
imp 1706 80
all 1707
imp 1708 80
imp 1709 80
all 1710
imp 1711 80
+ 108 1380
+ 17 1382
= 1713 1714
imp 1715 80
all 1716
imp 1717 80
imp 1718 80
all 1719
imp 1720 80
= 1704 1714
imp 1722 80
all 1723
imp 1724 80
imp 1725 80
all 1726
imp 1727 80
imp 1721 1728
imp 1712 1729
all 1730
all 1731
spec 546 1047 1156
spec 1732 1100 1733
spec 1702 1703 1734
spec 1675 5 1735
+ 1051 1184
+ 1047 1186
= 1737 1738
imp 1739 80
all 1740
imp 1741 80
imp 1742 80
all 1743
imp 1744 80
+ 1183 1259
+ 1051 1261
= 1746 1747
imp 1748 80
all 1749
imp 1750 80
imp 1751 80
all 1752
imp 1753 80
+ 17 1183
+ 1755 1259
+ 17 1051
+ 1757 1261
= 1756 1758
imp 1759 80
all 1760
imp 1761 80
imp 1762 80
all 1763
imp 1764 80
imp 1754 1765
+ 1258 1319
= 1767 1676
imp 1768 80
all 1769
imp 1770 80
imp 1771 80
all 1772
imp 1773 80
+ 17 1258
+ 1775 1319
+ 428 1321
= 1776 1777
imp 1778 80
all 1779
imp 1780 80
imp 1781 80
all 1782
imp 1783 80
imp 1774 1784
all 1785
+ 425 1380
+ 428 1382
= 1787 1788
imp 1789 80
all 1790
imp 1791 80
imp 1792 80
all 1793
imp 1794 80
imp 1712 1795
all 1796
all 1797
spec 478 1047 1156
spec 1798 886 1799
spec 1786 700 1800
spec 1766 17 1801
+ 1047 1184
+ 1051 1186
= 1803 1804
imp 1805 80
all 1806
imp 1807 80
imp 1808 80
all 1809
imp 1810 80
+ 1051 1259
= 1812 1659
imp 1813 80
all 1814
imp 1815 80
imp 1816 80
all 1817
imp 1818 80
+ 17 1259
= 1820 1747
imp 1821 80
all 1822
imp 1823 80
imp 1824 80
all 1825
imp 1826 80
imp 1819 1827
+ 17 1319
= 1829 1676
imp 1830 80
all 1831
imp 1832 80
imp 1833 80
all 1834
imp 1835 80
imp 1692 1836
all 1837
spec 473 1047 1156
spec 1838 700 1839
spec 1828 886 1840
= 1 1047
imp 1217 1842
= 1245 1051
imp 1844 80
all 1845
imp 1846 80
imp 1847 80
imp 1244 1848
imp 1849 80
imp 1223 1850
imp 1851 80
imp 1843 1852
imp 1853 80
+ 1183 1261
= 1820 1855
imp 1856 80
all 1857
imp 1858 80
imp 1859 80
all 1860
imp 1861 80
imp 1854 1862
= 1 1051
imp 342 1864
= 349 1183
imp 1866 80
all 1867
imp 1868 80
imp 1869 80
imp 222 1870
imp 1871 80
imp 348 1872
imp 1873 80
imp 1865 1874
imp 1875 80
+ 1258 295
= 413 1877
imp 1878 80
all 1879
imp 1880 80
imp 1881 80
all 1882
imp 1883 80
imp 1876 1884
all 1885
spec 636 886 1156
spec 1886 1047 1887
spec 1863 700 1888
mp 1074 1889 1156
mp 1811 1841 1890
mp 1745 1802 1891
mp 1648 1736 1892
+ 700 1632
+ 1894 1184
+ 771 1186
= 1895 1896
imp 1897 80
all 1898
imp 1899 80
imp 1900 80
all 1901
imp 1902 80
+ 17 1649
+ 1904 1259
+ 425 1261
= 1905 1906
imp 1907 80
all 1908
imp 1909 80
imp 1910 80
all 1911
imp 1912 80
= 1658 1262
imp 1914 80
all 1915
imp 1916 80
imp 1917 80
all 1918
imp 1919 80
imp 1913 1920
+ 700 1183
+ 17 1922
+ 1923 1319
= 1924 1777
imp 1925 80
all 1926
imp 1927 80
imp 1928 80
all 1929
imp 1930 80
+ 1922 1319
= 1932 1676
imp 1933 80
all 1934
imp 1935 80
imp 1936 80
all 1937
imp 1938 80
imp 1931 1939
all 1940
imp 1795 1712
all 1942
all 1943
spec 450 1047 1156
spec 1944 1703 1945
spec 1941 5 1946
spec 1921 123 1947
+ 886 1649
+ 1949 1259
= 1950 1659
imp 1951 80
all 1952
imp 1953 80
imp 1954 80
all 1955
imp 1956 80
+ 123 5
refl 1958
law 1959
+ 886 123
+ 1961 1261
= 1820 1962
imp 1963 80
all 1964
imp 1965 80
imp 1966 80
all 1967
imp 1968 80
+ 108 700
+ 1970 5
+ 123 1703
+ 123 886
+ 1973 17
= 1974 1
+ 131 700
+ 129 886
= 1977 1
+ 129 700
+ 883 886
= 1980 1
+ 123 700
+ 17 1982
+ 108 886
+ 228 1984
= 1 1985
+ 228 109
+ 228 1
+ 108 1988
= 1987 1989
+ 700 8
+ 700 1
+ 5 1992
= 1991 1993
all 1994
spec 34 123 1156
spec 1995 17 1996
spec 1990 700 1997
refl 1972
law 1999
subst 1986 1972 1983 1998 2000
+ 425 700
+ 845 1
= 2003 1989
+ 1958 1
+ 123 8
= 2005 2006
all 2007
spec 23 17 1156
spec 2008 123 2009
spec 2004 700 2010
+ 1 886
= 1980 2012
+ 1 228
= 1988 2014
spec 15 123 1156
spec 2015 17 2016
refl 1979
law 2018
subst 2013 129 425 2017 2019
subst 1981 2002 1983 2011 2020
subst 1981 1983 1972 2001 2021
= 1977 2012
= 1 883
+ 51 129
+ 51 131
= 2025 2026
+ 1 883
+ 1 129
= 2028 2029
= 883 129
imp 2030 2031
+ 1 897
= 2033 13
= 897 5
imp 2034 2035
all 2036
spec 46 129 1156
spec 2037 131 2038
spec 2032 51 2039
+ 51 883
= 2041 1
+ 883 51
= 2043 1
= 1051 1
= 1 2025
= 2025 212
refl 2026
law 2048
subst 2047 131 510 1558 2049
subst 2046 2026 1516 2050 2049
subst 1518 1516 2026 2051 1562
subst 1517 1078 1047 1156 1560
subst 2045 1078 2026 2052 2053
subst 2044 1047 2026 2054 1156
+ 51 425
= 1 2043
+ 845 51
= 2058 1
+ 51 123
+ 17 2060
+ 108 212
+ 51 109
= 2062 2063
+ 5 124
= 2006 2065
all 2066
spec 34 17 1156
spec 2067 51 2068
spec 2064 123 2069
+ 228 51
+ 108 2071
= 2072 109
spec 2015 51 2016
refl 1537
law 2075
subst 2073 1536 2060 2074 2076
spec 2004 51 2010
subst 2059 1537 2061 2077 2078
subst 2059 2061 2056 2070 2079
= 2043 1556
refl 1076
law 2082
subst 2081 129 425 2017 2083
subst 2044 1520 2056 2080 2084
subst 2057 1076 2056 2085 2083
= 2041 212
refl 2025
law 2088
subst 2087 129 425 2017 2089
subst 2042 2056 1076 2086 2090
subst 2042 1076 2026 2055 2091
mp 2027 2040 2092
refl 129
law 2094
subst 2024 129 131 2093 2095
refl 1976
law 2097
subst 2023 131 129 2096 2098
subst 1978 1979 1972 2022 2099
+ 5 1970
= 1 1977
+ 510 700
spec 1548 700 1552
subst 2023 131 510 1558 2098
subst 1978 2103 2101 2104 2105
subst 2102 1976 2101 2106 2098
+ 5 700
+ 108 2108
+ 123 25
= 2110 1547
+ 228 8
+ 5 1988
= 2112 2113
all 2114
spec 34 108 1156
spec 2115 5 2116
spec 2111 700 2117
+ 700 5
+ 108 2119
+ 886 17
+ 123 2121
= 2122 124
+ 886 1
= 2124 2012
spec 15 700 1156
spec 2125 5 2126
refl 2120
law 2128
subst 2123 2119 2108 2127 2129
+ 1973 1
+ 123 2124
= 2131 2132
+ 228 5
+ 2134 1
= 2135 2112
all 2136
spec 23 108 1156
spec 2137 700 2138
spec 2133 5 2139
subst 1975 2120 2109 2130 2140
subst 1975 2109 2101 2118 2141
subst 1975 2101 1976 2107 2142
subst 1975 1976 1972 2100 2143
+ 228 1047
+ 2145 1184
+ 700 1186
= 2146 2147
imp 2148 80
all 2149
imp 2150 80
imp 2151 80
all 2152
imp 2153 80
+ 700 1051
+ 2155 1259
+ 886 1261
= 2156 2157
imp 2158 80
all 2159
imp 2160 80
imp 2161 80
all 2162
imp 2163 80
+ 2155 17
+ 2165 1259
+ 2121 1261
= 2166 2167
imp 2168 80
all 2169
imp 2170 80
imp 2171 80
all 2172
imp 2173 80
imp 2164 2174
+ 886 1183
+ 2176 1319
= 2177 1676
imp 2178 80
all 2179
imp 2180 80
imp 2181 80
all 2182
imp 2183 80
+ 2176 17
+ 2185 1319
+ 483 1321
= 2186 2187
imp 2188 80
all 2189
imp 2190 80
imp 2191 80
all 2192
imp 2193 80
imp 2184 2194
all 2195
+ 129 1380
+ 483 1382
= 2197 2198
imp 2199 80
all 2200
imp 2201 80
imp 2202 80
all 2203
imp 2204 80
imp 1712 2205
all 2206
all 2207
spec 880 1047 1156
spec 2208 1970 2209
spec 2196 123 2210
spec 2175 5 2211
+ 1922 1184
= 2213 2147
imp 2214 80
all 2215
imp 2216 80
imp 2217 80
all 2218
imp 2219 80
+ 1922 1186
= 2146 2221
imp 2222 80
all 2223
imp 2224 80
imp 2225 80
all 2226
imp 2227 80
+ 886 1258
+ 2229 1261
= 2156 2230
imp 2231 80
all 2232
imp 2233 80
imp 2234 80
all 2235
imp 2236 80
+ 2229 1259
= 2238 1659
imp 2239 80
all 2240
imp 2241 80
imp 2242 80
all 2243
imp 2244 80
= 2156 1659
imp 2246 80
all 2247
imp 2248 80
imp 2249 80
all 2250
imp 2251 80
imp 2245 2252
imp 2237 2253
= 2177 1685
imp 2255 80
all 2256
imp 2257 80
imp 2258 80
all 2259
imp 2260 80
imp 1692 2261
imp 2184 2262
all 2263
spec 1732 1970 1733
spec 2264 1632 2265
spec 2254 123 2266
+ 1080 700
+ 1088 886
= 2269 1
+ 123 1088
+ 700 886
+ 228 2272
= 2273 1
+ 123 755
+ 886 700
+ 228 2276
= 2277 1988
refl 2275
law 2279
subst 2278 755 1047 1156 2280
= 1 2277
spec 2125 228 2126
subst 2278 755 1088 2283 2280
subst 2282 2275 2271 2284 2280
subst 2274 2275 1632 2281 2285
+ 1088 1
+ 228 1992
= 2287 2288
+ 2119 1
= 2290 1991
all 2291
spec 23 123 1156
spec 2292 228 2293
spec 2289 700 2294
subst 2270 2271 1632 2286 2295
+ 886 1047
+ 2297 1051
+ 2298 1261
= 1820 2299
imp 2300 80
all 2301
imp 2302 80
imp 2303 80
all 2304
imp 2305 80
refl 1970
law 2307
+ 228 1184
+ 2272 1186
= 2309 2310
imp 2311 80
all 2312
imp 2313 80
imp 2314 80
all 2315
imp 2316 80
+ 700 1259
+ 2297 1261
= 2318 2319
imp 2320 80
all 2321
imp 2322 80
imp 2323 80
all 2324
imp 2325 80
+ 700 17
+ 2327 1259
+ 2297 17
+ 2329 1261
= 2328 2330
imp 2331 80
all 2332
imp 2333 80
imp 2334 80
all 2335
imp 2336 80
imp 2326 2337
+ 886 1319
= 2339 1676
imp 2340 80
all 2341
imp 2342 80
imp 2343 80
all 2344
imp 2345 80
+ 2121 1319
= 2347 2187
imp 2348 80
all 2349
imp 2350 80
imp 2351 80
all 2352
imp 2353 80
imp 2346 2354
all 2355
spec 2208 108 2209
spec 2356 1080 2357
spec 2338 700 2358
= 1 1088
imp 1217 2360
= 1245 2272
imp 2362 80
all 2363
imp 2364 80
imp 2365 80
imp 1244 2366
imp 2367 80
imp 1223 2368
imp 2369 80
imp 2361 2370
imp 2371 80
= 1820 2319
imp 2373 80
all 2374
imp 2375 80
imp 2376 80
all 2377
imp 2378 80
imp 2372 2379
= 1 2272
imp 342 2381
= 349 2297
imp 2383 80
all 2384
imp 2385 80
imp 2386 80
imp 222 2387
imp 2388 80
imp 348 2389
imp 2390 80
imp 2382 2391
imp 2392 80
+ 1047 1051
+ 2394 295
= 413 2395
imp 2396 80
all 2397
imp 2398 80
imp 2399 80
all 2400
imp 2401 80
imp 2393 2402
all 2403
spec 636 1080 1156
spec 2404 1047 2405
spec 2380 108 2406
mp 1099 2407 1156
mp 2317 2359 2408
subst 2306 1970 1970 2308 2409
subst 2252 2268 1632 2296 2410
mp 2228 2267 2411
+ 1649 1473
+ 228 1062
= 2413 2414
imp 2415 80
all 2416
imp 2417 80
spec 2218 0 1156
+ 1632 1467
* 1047 51
+ 123 2421
= 2420 2422
spec 2416 51 1156
= 2413 1
* 1051 51
+ 228 2426
= 1 2427
= 2427 1988
spec 53 1047 1156
refl 2422
law 2431
subst 2429 2421 1047 2430 2432
subst 2428 2422 1632 2433 2432
+ 1632 0
add0 1632
law 2436
+ 1649 1
= 2413 2438
refl 2420
law 2440
subst 2439 1467 0 1617 2441
subst 2425 2435 1632 2437 2442
subst 2425 1632 2422 2434 2443
mp 2423 2424 2444
intro 2445
mp 2418 2419 2446
intro 2447
mp 2220 2412 2448
mp 2154 2212 2449
subst 1969 1971 1972 2144 2450
subst 1957 1958 1958 1960 2451
mp 1903 1948 2452
mp 1640 1893 2453
mp 1194 1631 2454
intro 2455
intro 2456
intro 2457
intro 2458
intro 2459
intro 2460
gen 2461
gen 2462
gen 2463
gen 2464
gen 2465
gen 2466
gen 2467
gen 2468
gen 2469
mp 1134 1181 2470
intro 2471
= 429 228
imp 2473 80
all 2474
imp 2475 80
= 1 228
imp 833 2477
= 844 700
imp 2479 80
all 2480
imp 2481 80
imp 2482 80
imp 843 2483
imp 2484 80
imp 839 2485
imp 2486 80
imp 2478 2487
imp 2488 80
imp 2489 80
all 2490
= 1 700
imp 342 2492
= 349 886
imp 2494 80
all 2495
imp 2496 80
imp 2497 80
imp 222 2498
imp 2499 80
imp 348 2500
imp 2501 80
imp 2493 2502
imp 2503 80
imp 2504 80
all 2505
imp 2506 80
spec 965 123 1156
spec 2507 123 2508
* 886 5
+ 897 2510
+ 886 895
= 2511 2512
imp 2513 80
all 2514
imp 2515 80
imp 2516 80
all 2517
imp 2518 80
imp 2519 100
imp 100 2519
imp 2521 80
imp 2520 2522
= 5 129
imp 833 2524
= 165 700
imp 2526 80
all 2527
imp 2528 80
+ 703 17
= 2530 883
imp 2531 80
all 2532
imp 2533 80
imp 2534 80
imp 2529 2535
imp 2536 80
imp 839 2537
imp 2538 80
imp 2525 2539
imp 2540 80
imp 882 2492
= 934 886
imp 2543 80
all 2544
imp 2545 80
imp 2546 80
imp 933 2547
imp 2548 80
imp 890 2549
imp 2550 80
imp 2542 2551
imp 2552 80
+ 886 228
* 1047 5
+ 2554 2555
* 1047 1
+ 1047 2557
= 2556 2558
imp 2559 80
all 2560
imp 2561 80
imp 2562 80
all 2563
imp 2564 80
imp 2565 272
imp 272 2565
imp 2567 80
imp 2566 2568
imp 2569 80
imp 2553 2570
imp 908 2571
= 886 0
= 5 897
imp 2573 2574
= 212 1047
imp 2576 80
all 2577
imp 2578 80
= 165 1047
imp 2580 80
all 2581
imp 2582 80
+ 2557 17
= 2584 2554
imp 2585 80
all 2586
imp 2587 80
imp 2588 80
imp 2583 2589
imp 2590 80
imp 2579 2591
imp 2592 80
imp 2575 2593
imp 2594 80
= 1 886
imp 2573 2596
= 7 1047
imp 2598 80
all 2599
imp 2600 80
+ 2557 5
= 2602 1047
imp 2603 80
all 2604
imp 2605 80
imp 2606 80
imp 2601 2607
imp 2608 80
imp 2579 2609
imp 2610 80
imp 2597 2611
imp 2612 80
+ 1047 700
* 1051 5
+ 2614 2615
+ 1051 1062
= 2616 2617
imp 2618 80
all 2619
imp 2620 80
imp 2621 80
all 2622
imp 2623 80
imp 2624 100
imp 100 2624
imp 2626 80
imp 2625 2627
imp 2628 80
imp 2613 2629
imp 2595 2630
all 2631
= 5 2554
imp 1048 2633
= 1205 2614
imp 2635 80
all 2636
imp 2637 80
imp 2638 80
imp 1204 2639
imp 2640 80
imp 1055 2641
imp 2642 80
imp 2634 2643
imp 2644 80
imp 1048 343
= 1107 108
imp 2647 80
all 2648
imp 2649 80
imp 2650 80
imp 1106 2651
imp 2652 80
imp 1055 2653
imp 2654 80
imp 2646 2655
imp 2656 80
+ 1051 886
+ 2658 1184
+ 123 1186
= 2659 2660
imp 2661 80
all 2662
imp 2663 80
imp 2664 80
all 2665
imp 2666 80
imp 2667 100
imp 100 2667
imp 2669 80
imp 2668 2670
imp 2671 80
imp 2657 2672
imp 2645 2673
all 2674
all 2675
imp 1217 285
= 1228 123
imp 2678 80
all 2679
imp 2680 80
imp 2681 80
imp 1227 2682
imp 2683 80
imp 1223 2684
imp 2685 80
imp 2677 2686
imp 2687 80
+ 228 1259
= 2689 1262
imp 2690 80
all 2691
imp 2692 80
imp 2693 80
all 2694
imp 2695 80
imp 2696 100
imp 100 2696
imp 2698 80
imp 2697 2699
imp 2700 80
imp 1256 2701
imp 2688 2702
all 2703
all 2704
all 2705
spec 722 228 1156
spec 2706 129 2707
spec 2676 228 2708
spec 2632 5 2709
spec 2572 1 2710
mp 2541 2711 1156
mp 2489 2712 1156
mp 2520 1156 1156
intro 2714
intro 2715
mp 2523 2713 2716
intro 2717
dne 2718
+ 17 2557
= 2556 2720
imp 2721 80
all 2722
imp 2723 80
imp 2724 80
all 2725
imp 2726 80
+ 17 2555
+ 755 2557
= 2728 2729
imp 2730 80
all 2731
imp 2732 80
imp 2733 80
all 2734
imp 2735 80
+ 700 2510
+ 228 895
= 2737 2738
imp 2739 80
all 2740
imp 2741 80
imp 2742 80
all 2743
imp 2744 80
+ 886 2555
+ 700 2557
= 2746 2747
imp 2748 80
all 2749
imp 2750 80
imp 2751 80
all 2752
imp 2753 80
+ 2121 2555
+ 2327 2557
= 2755 2756
imp 2757 80
all 2758
imp 2759 80
imp 2760 80
all 2761
imp 2762 80
imp 2754 2763
+ 1047 2615
+ 108 1062
= 2765 2766
imp 2767 80
all 2768
imp 2769 80
imp 2770 80
all 2771
imp 2772 80
+ 1047 17
+ 2774 2615
+ 483 1062
= 2775 2776
imp 2777 80
all 2778
imp 2779 80
imp 2780 80
all 2781
imp 2782 80
imp 2773 2783
all 2784
+ 123 1184
= 2786 1187
imp 2787 80
all 2788
imp 2789 80
imp 2790 80
all 2791
imp 2792 80
+ 129 1184
+ 483 1186
= 2794 2795
imp 2796 80
all 2797
imp 2798 80
imp 2799 80
all 2800
imp 2801 80
imp 2793 2802
all 2803
all 2804
spec 880 228 1156
spec 2805 123 2806
spec 2785 108 2807
spec 2764 17 2808
+ 228 2510
+ 700 895
= 2810 2811
imp 2812 80
all 2813
imp 2814 80
imp 2815 80
all 2816
imp 2817 80
+ 700 2555
= 2819 2720
imp 2820 80
all 2821
imp 2822 80
imp 2823 80
all 2824
imp 2825 80
= 2728 2747
imp 2827 80
all 2828
imp 2829 80
imp 2830 80
all 2831
imp 2832 80
imp 2826 2833
+ 108 2615
+ 17 1062
= 2835 2836
imp 2837 80
all 2838
imp 2839 80
imp 2840 80
all 2841
imp 2842 80
+ 17 2615
= 2844 2766
imp 2845 80
all 2846
imp 2847 80
imp 2848 80
all 2849
imp 2850 80
imp 2843 2851
all 2852
spec 473 228 1156
spec 2853 108 2854
spec 2834 123 2855
= 108 123
imp 833 2857
= 227 700
imp 2859 80
all 2860
imp 2861 80
+ 703 123
= 2863 228
imp 2864 80
all 2865
imp 2866 80
imp 2867 80
imp 2862 2868
imp 2869 80
imp 839 2870
imp 2871 80
imp 2858 2872
imp 2873 80
imp 882 2477
= 934 700
imp 2876 80
all 2877
imp 2878 80
imp 2879 80
imp 933 2880
imp 2881 80
imp 890 2882
imp 2883 80
imp 2875 2884
imp 2885 80
+ 886 2557
= 2728 2887
imp 2888 80
all 2889
imp 2890 80
imp 2891 80
all 2892
imp 2893 80
imp 2886 2894
+ 1047 295
= 413 2896
imp 2897 80
all 2898
imp 2899 80
imp 2900 80
all 2901
imp 2902 80
imp 2504 2903
all 2904
spec 636 123 1156
spec 2905 228 2906
spec 2895 108 2907
mp 2874 2908 1156
mp 2818 2856 2909
mp 2745 2809 2910
subst 2736 129 129 2095 2911
subst 2727 483 228 1156 2912
mp 2519 2719 2913
subst 272 1 0 1156 2914
intro 2915
= 703 700
imp 2917 80
all 2918
imp 2919 80
imp 187 2920
imp 2920 187
imp 2922 80
imp 2921 2923
= 895 886
imp 2925 80
all 2926
imp 2927 80
imp 187 2928
imp 2928 187
imp 2930 80
imp 2929 2931
imp 2932 80
imp 2553 2933
imp 342 2596
= 349 1047
imp 2936 80
all 2937
imp 2938 80
imp 2939 80
imp 222 2940
imp 2941 80
imp 348 2942
imp 2943 80
imp 2935 2944
imp 2945 80
= 67 1047
imp 2947 80
all 2948
imp 2949 80
imp 187 2950
imp 2950 187
imp 2952 80
imp 2951 2953
imp 2954 80
imp 2946 2955
all 2956
spec 992 228 1156
spec 2957 228 2958
spec 2934 1 2959
mp 2489 2960 1156
mp 2922 1156 1156
intro 2962
intro 2963
mp 2924 2961 2964
intro 2965
dne 2966
mp 2920 2967 1156
mp 187 2916 2968
mp 342 1156 2969
intro 2970
gen 2971
mp 2491 2509 2972
intro 2973
dne 2974
intro 2975
* 123 51
= 2977 123
spec 2474 51 1156
spec 53 123 1156
mp 2978 2979 2980
intro 2981
mp 2476 2976 2982
intro 2983
intro 2984
intro 2985
gen 2986
gen 2987
gen 2988
gen 2989
gen 2990
mp 1046 2472 2991
intro 2992
= 295 585
imp 2994 80
all 2995
imp 2996 80
imp 187 2997
imp 2997 187
imp 2999 80
imp 2998 3000
= 1 585
imp 724 3002
= 770 255
imp 3004 80
all 3005
imp 3006 80
imp 3007 80
imp 584 3008
imp 3009 80
imp 730 3010
imp 3011 80
imp 3003 3012
imp 3013 80
= 453 255
imp 3015 80
all 3016
imp 3017 80
imp 187 3018
imp 3018 187
imp 3020 80
imp 3019 3021
imp 3022 80
imp 3014 3023
= 1 255
imp 342 3025
* 228 123
= 349 3027
imp 3028 80
all 3029
imp 3030 80
imp 3031 80
imp 222 3032
imp 3033 80
imp 348 3034
imp 3035 80
imp 3026 3036
imp 3037 80
= 67 3027
imp 3039 80
all 3040
imp 3041 80
imp 187 3042
imp 3042 187
imp 3044 80
imp 3043 3045
imp 3046 80
imp 3038 3047
all 3048
spec 992 66 1156
spec 3049 17 3050
spec 3024 1 3051
mp 1006 3052 1156
mp 2999 1156 1156
intro 3054
intro 3055
mp 3001 3053 3056
intro 3057
dne 3058
= 66 66
spec 2995 5 1156
refl 66
law 3062
mp 3060 3061 3063
intro 3064
mp 2997 3059 3065
intro 3066
gen 3067
gen 3068
gen 3069
mp 1010 2993 3070
intro 3071
+ 123 144
= 3073 414
imp 3074 80
all 3075
imp 3076 80
imp 3077 80
all 3078
imp 3079 80
+ 0 453
= 462 3081
imp 3082 80
all 3083
imp 3084 80
imp 3085 80
all 3086
imp 3087 80
imp 3088 402
spec 423 5 1156
spec 3089 17 3090
+ 228 265
= 3092 454
imp 3093 80
all 3094
imp 3095 80
imp 3096 80
all 3097
imp 3098 80
+ 17 426
= 3100 439
imp 3101 80
all 3102
imp 3103 80
imp 3104 80
all 3105
imp 3106 80
imp 534 3107
all 3108
spec 473 5 1156
spec 3109 1 3110
spec 471 17 3111
+ 228 453
= 462 3113
imp 3114 80
all 3115
imp 3116 80
imp 3117 80
all 3118
imp 3119 80
imp 325 3120
imp 342 1491
= 349 228
imp 3123 80
all 3124
imp 3125 80
imp 3126 80
imp 222 3127
imp 3128 80
imp 348 3129
imp 3130 80
imp 3122 3131
imp 3132 80
+ 700 295
= 413 3134
imp 3135 80
all 3136
imp 3137 80
imp 3138 80
all 3139
imp 3140 80
imp 3133 3141
all 3142
spec 636 17 1156
spec 3143 5 3144
spec 3121 1 3145
mp 360 3146 1156
mp 633 3112 3147
subst 3099 1 0 1156 3148
mp 3080 3091 3149
intro 3150
mp 985 1156 3151
imp 284 187
= 314 0
imp 3154 80
all 3155
imp 3156 80
imp 3157 80
imp 313 3158
imp 3159 80
imp 290 3160
imp 3161 80
imp 3153 3162
imp 3163 80
imp 3164 80
all 3165
imp 977 80
all 3167
imp 3168 80
spec 965 0 1156
spec 3169 5 3170
imp 724 187
= 770 0
imp 3173 80
all 3174
imp 3175 80
imp 3176 80
imp 584 3177
imp 3178 80
imp 730 3179
imp 3180 80
imp 3172 3181
imp 3182 80
imp 3183 187
spec 979 17 1156
spec 3184 1 3185
mp 3164 3186 1156
= 3092 3081
imp 3188 80
all 3189
imp 3190 80
imp 3191 80
all 3192
imp 3193 80
imp 3194 100
imp 100 3194
imp 3196 80
imp 3195 3197
+ 700 426
+ 0 429
= 3199 3200
imp 3201 80
all 3202
imp 3203 80
imp 3204 80
all 3205
imp 3206 80
imp 3207 272
imp 272 3207
imp 3209 80
imp 3208 3210
imp 3211 80
imp 3183 3212
imp 746 3213
= 5 228
imp 665 3215
= 675 700
imp 3217 80
all 3218
imp 3219 80
imp 3220 80
imp 674 3221
imp 3222 80
imp 670 3223
imp 3224 80
imp 3216 3225
imp 3226 80
imp 665 187
= 688 0
imp 3229 80
all 3230
imp 3231 80
imp 3232 80
imp 264 3233
imp 3234 80
imp 670 3235
imp 3236 80
imp 3228 3237
imp 3238 80
+ 886 701
+ 0 703
= 3240 3241
imp 3242 80
all 3243
imp 3244 80
imp 3245 80
all 3246
imp 3247 80
imp 3248 100
imp 100 3248
imp 3250 80
imp 3249 3251
imp 3252 80
imp 3239 3253
imp 3227 3254
all 3255
= 5 700
imp 833 3257
= 2530 886
imp 3259 80
all 3260
imp 3261 80
imp 3262 80
imp 2529 3263
imp 3264 80
imp 839 3265
imp 3266 80
imp 3258 3267
imp 3268 80
imp 833 343
= 844 108
imp 3271 80
all 3272
imp 3273 80
imp 3274 80
imp 843 3275
imp 3276 80
imp 839 3277
imp 3278 80
imp 3270 3279
imp 3280 80
+ 1047 2510
+ 123 895
= 3282 3283
imp 3284 80
all 3285
imp 3286 80
imp 3287 80
all 3288
imp 3289 80
imp 3290 100
imp 100 3290
imp 3292 80
imp 3291 3293
imp 3294 80
imp 3281 3295
imp 3269 3296
all 3297
all 3298
imp 882 285
= 915 123
imp 3301 80
all 3302
imp 3303 80
imp 3304 80
imp 914 3305
imp 3306 80
imp 890 3307
imp 3308 80
imp 3300 3309
imp 3310 80
imp 882 343
= 934 108
imp 3313 80
all 3314
imp 3315 80
imp 3316 80
imp 933 3317
imp 3318 80
imp 890 3319
imp 3320 80
imp 3312 3321
imp 3322 80
+ 228 2555
+ 123 2557
= 3324 3325
imp 3326 80
all 3327
imp 3328 80
imp 3329 80
all 3330
imp 3331 80
imp 3332 100
imp 100 3332
imp 3334 80
imp 3333 3335
imp 3336 80
imp 3323 3337
imp 3311 3338
all 3339
all 3340
all 3341
spec 722 17 1156
spec 3342 108 3343
spec 3299 0 3344
spec 3256 5 3345
spec 3214 1 3346
mp 307 3347 1156
mp 3164 3348 1156
mp 3195 1156 1156
intro 3350
intro 3351
mp 3198 3349 3352
intro 3353
dne 3354
= 295 123
imp 3356 80
all 3357
imp 3358 80
= 453 5
imp 3360 80
all 3361
imp 3362 80
= 3100 3200
imp 3364 80
all 3365
imp 3366 80
imp 3367 80
all 3368
imp 3369 80
imp 3363 3370
spec 481 17 1156
spec 3371 108 3372
mp 3359 3373 1156
mp 3194 3355 3374
subst 272 1 0 3187 3375
mp 342 1156 3376
intro 3377
gen 3378
mp 3166 3171 3379
intro 3380
dne 3381
intro 3382
mp 986 3152 3383
intro 3384
intro 3385
gen 3386
gen 3387
gen 3388
mp 993 3072 3389
intro 3390
= 0 0
imp 342 3392
+ 67 0
= 3394 0
imp 3395 80
all 3396
imp 3397 80
imp 3398 80
imp 348 3399
imp 3400 80
imp 348 3401
imp 3402 80
imp 3393 3403
imp 3404 80
= 296 0
imp 3406 80
all 3407
imp 3408 80
imp 3409 80
imp 294 3410
imp 3411 80
imp 290 3412
imp 3413 80
imp 580 3414
imp 3415 80
imp 3164 100
imp 3416 3417
imp 724 342
= 754 0
imp 3420 80
all 3421
imp 3422 80
imp 3423 80
imp 753 3424
imp 3425 80
imp 730 3426
imp 3427 80
imp 3419 3428
imp 3429 80
imp 3183 100
imp 3430 3431
all 3432
all 3418
all 3434
spec 330 0 1156
spec 3435 5 3436
spec 3433 1 3437
spec 3418 0 3438
mp 977 3439 1156
refl 0
law 3441
intro 3442
mp 3393 1156 3443
mp 348 1156 1156
* 5 0
+ 3446 0
= 3447 0
spec 3396 0 1156
* 17 0
+ 3450 0
= 3451 1
+ 0 0
add0 0
law 3454
+ 1 0
= 3451 3456
mul0 5
law 3458
refl 3447
law 3460
subst 3457 3446 0 3459 3461
subst 3452 3453 0 3455 3462
mp 3448 3449 3463
intro 3464
mp 3398 3445 3465
intro 3466
intro 3467
mp 3402 3444 3468
intro 3469
mp 3405 3440 3470
intro 3471
gen 3472
gen 3473
mp 980 3391 3474
intro 3475
imp 1490 80
all 3477
imp 3478 80
imp 3479 80
all 3480
imp 3481 80
imp 216 3482
spec 578 5 1156
spec 3483 1 3484
= 0 1
imp 3486 80
imp 3487 216
imp 93 3488
spec 206 0 1156
spec 3489 1 3490
spec 93 1 1156
mp 93 3491 3492
subst 187 0 1 1156 3442
mp 187 1156 3494
intro 3495
mp 3487 3493 3496
mp 216 3485 3497
imp 325 80
all 3499
imp 3500 80
imp 724 1491
= 770 228
imp 3503 80
all 3504
imp 3505 80
imp 3506 80
imp 584 3507
imp 3508 80
imp 730 3509
imp 3510 80
imp 3502 3511
imp 3512 80
imp 3513 80
all 3514
imp 3515 80
spec 3514 1 1156
imp 590 3513
imp 665 2477
= 688 700
imp 3520 80
all 3521
imp 3522 80
imp 3523 80
imp 264 3524
imp 3525 80
imp 670 3526
imp 3527 80
imp 3519 3528
imp 3529 80
imp 270 3530
all 3531
= 332 700
imp 3533 80
imp 313 3534
imp 3535 80
imp 284 2492
= 314 886
imp 3538 80
all 3539
imp 3540 80
imp 3541 80
imp 313 3542
imp 3543 80
imp 290 3544
imp 3545 80
imp 3537 3546
imp 3547 80
imp 3536 3548
all 3549
all 3550
spec 340 108 1156
spec 3551 17 3552
spec 3532 5 3553
spec 3518 1 3554
mp 336 3555 1156
mp 325 3517 3556
intro 3557
mp 3516 1156 3558
intro 3559
gen 3560
mp 572 1156 3561
intro 3562
dne 3563
mp 3501 1156 3564
intro 3565
gen 3566
mp 575 3498 3567
intro 3568
dne 3569
mp 964 1156 3570
intro 3571
imp 187 1199
+ 56 17
= 3574 17
imp 3575 80
all 3576
imp 3577 80
imp 3578 80
imp 182 3579
imp 3580 80
imp 216 3581
imp 3582 80
imp 3573 3583
imp 3584 80
spec 962 5 1156
refl 5
law 3587
intro 3588
mp 3573 1156 3589
imp 216 3487
spec 185 0 1156
spec 3591 1 3592
mp 216 3593 1156
refl 1
law 3595
subst 792 1 0 1156 3596
mp 3486 3594 3597
intro 3598
dne 3599
intro 3600
mp 3582 3590 3601
intro 3602
mp 3585 3586 3603
intro 3604
mp 964 1156 3605
intro 3606
mp 188 3572 3607
intro 3608
dne 3609
gen 3610
gen 3611
mp 966 3476 3612
intro 3613
+ 5 17
= 3615 1
= 1 18
spec 1579 1 1580
refl 8
law 3619
subst 3617 8 13 3618 3620
subst 3616 8 17 1156 3621
intro 3622
gen 3623
gen 3624
gen 3625
mp 961 3614 3626
intro 3627
+ 1982 2555
+ 886 755
+ 3630 2557
= 3629 3631
imp 3632 80
all 3633
imp 3634 80
imp 3635 80
all 3636
imp 3637 80
imp 3638 100
imp 100 3638
imp 3640 80
imp 3639 3641
= 17 845
imp 2573 3643
= 250 1047
imp 3645 80
all 3646
imp 3647 80
+ 2557 108
= 3649 1982
imp 3650 80
all 3651
imp 3652 80
imp 3653 80
imp 3648 3654
imp 3655 80
imp 2579 3656
imp 3657 80
imp 3644 3658
imp 3659 80
= 1 935
imp 2573 3661
= 2602 3630
imp 3663 80
all 3664
imp 3665 80
imp 3666 80
imp 2601 3667
imp 3668 80
imp 2579 3669
imp 3670 80
imp 3662 3671
imp 3672 80
+ 228 886
+ 3674 2615
+ 1047 2276
+ 3676 1062
= 3675 3677
imp 3678 80
all 3679
imp 3680 80
imp 3681 80
all 3682
imp 3683 80
imp 3684 272
imp 272 3684
imp 3686 80
imp 3685 3687
imp 3688 80
imp 3673 3689
imp 3660 3690
= 5 1982
imp 1048 3692
= 1205 3674
imp 3694 80
all 3695
imp 3696 80
imp 3697 80
imp 1204 3698
imp 3699 80
imp 1055 3700
imp 3701 80
imp 3693 3702
imp 3703 80
= 1 3630
imp 1048 3705
= 1107 3676
imp 3707 80
all 3708
imp 3709 80
imp 3710 80
imp 1106 3711
imp 3712 80
imp 1055 3713
imp 3714 80
imp 3706 3715
imp 3716 80
+ 700 1047
+ 3718 1184
+ 1047 886
+ 1051 3720
+ 3721 1186
= 3719 3722
imp 3723 80
all 3724
imp 3725 80
imp 3726 80
all 3727
imp 3728 80
imp 3729 100
imp 100 3729
imp 3731 80
imp 3730 3732
imp 3733 80
imp 3717 3734
imp 3704 3735
all 3736
= 5 3674
imp 1217 3738
= 1228 3718
imp 3740 80
all 3741
imp 3742 80
imp 3743 80
imp 1227 3744
imp 3745 80
imp 1223 3746
imp 3747 80
imp 3739 3748
imp 3749 80
+ 886 1051
+ 3751 1259
= 3752 1262
imp 3753 80
all 3754
imp 3755 80
imp 3756 80
all 3757
imp 3758 80
imp 3759 100
imp 100 3759
imp 3761 80
imp 3760 3762
imp 3763 80
imp 1256 3764
imp 3750 3765
all 3766
all 3767
imp 1277 285
= 1288 123
imp 3770 80
all 3771
imp 3772 80
imp 3773 80
imp 1287 3774
imp 3775 80
imp 1283 3776
imp 3777 80
imp 3769 3778
imp 3779 80
imp 1277 343
= 1305 108
imp 3782 80
all 3783
imp 3784 80
imp 3785 80
imp 1304 3786
imp 3787 80
imp 1283 3788
imp 3789 80
imp 3781 3790
imp 3791 80
+ 228 1319
+ 123 1321
= 3793 3794
imp 3795 80
all 3796
imp 3797 80
imp 3798 80
all 3799
imp 3800 80
imp 3801 100
imp 100 3801
imp 3803 80
imp 3802 3804
imp 3805 80
imp 3792 3806
imp 3780 3807
all 3808
all 3809
all 3810
spec 722 700 1156
spec 3811 425 3812
spec 3768 927 3813
spec 3737 5 3814
spec 3691 1 3815
mp 926 3816 1156
mp 946 3817 1156
mp 3639 1156 1156
intro 3819
intro 3820
mp 3642 3818 3821
intro 3822
dne 3823
= 3675 2836
imp 3825 80
all 3826
imp 3827 80
imp 3828 80
all 3829
imp 3830 80
+ 883 123
+ 897 228
= 3833 1
+ 108 1080
= 935 1
+ 108 123
+ 228 3837
+ 700 1080
= 3839 1
+ 108 747
= 2275 124
+ 1 700
= 1992 3843
spec 15 228 1156
spec 3844 123 3845
refl 3841
law 3847
subst 3842 747 1080 3846 3848
+ 700 124
+ 123 1992
= 3850 3851
+ 886 8
+ 5 2124
= 3853 3854
all 3855
spec 34 228 1156
spec 3856 108 3857
spec 3852 123 3858
subst 3840 3841 3835 3849 3859
= 935 1992
spec 2015 108 2016
refl 927
law 3863
subst 3861 830 3837 3862 3864
subst 3836 3838 3835 3860 3865
subst 3661 927 3835 3866 3864
+ 845 123
+ 1982 228
= 3869 1
+ 1982 1
= 3871 3851
spec 2137 228 2138
spec 3872 123 3873
subst 3870 3841 3835 3849 3874
= 3833 2014
spec 3844 108 3845
refl 3832
law 3878
subst 3876 883 845 3877 3879
subst 3834 3868 3835 3875 3880
subst 3834 3835 927 3867 3881
+ 2614 886
+ 3883 1062
= 2844 3884
imp 3885 80
all 3886
imp 3887 80
imp 3888 80
all 3889
imp 3890 80
refl 425
law 3892
+ 123 2555
+ 2554 2557
= 3894 3895
imp 3896 80
all 3897
imp 3898 80
imp 3899 80
all 3900
imp 3901 80
+ 228 2615
+ 2614 1062
= 3903 3904
imp 3905 80
all 3906
imp 3907 80
imp 3908 80
all 3909
imp 3910 80
+ 767 2615
+ 2614 17
+ 3913 1062
= 3912 3914
imp 3915 80
all 3916
imp 3917 80
imp 3918 80
all 3919
imp 3920 80
imp 3911 3921
+ 700 1184
= 3923 1187
imp 3924 80
all 3925
imp 3926 80
imp 3927 80
all 3928
imp 3929 80
+ 2327 1184
= 3931 2795
imp 3932 80
all 3933
imp 3934 80
imp 3935 80
all 3936
imp 3937 80
imp 3930 3938
all 3939
+ 123 1259
+ 108 1261
= 3941 3942
imp 3943 80
all 3944
imp 3945 80
imp 3946 80
all 3947
imp 3948 80
+ 129 1259
+ 483 1261
= 3950 3951
imp 3952 80
all 3953
imp 3954 80
imp 3955 80
all 3956
imp 3957 80
imp 3949 3958
all 3959
all 3960
spec 880 700 1156
spec 3961 17 3962
spec 3940 883 3963
spec 3922 123 3964
= 1 897
imp 2573 3966
= 2602 2554
imp 3968 80
all 3969
imp 3970 80
imp 3971 80
imp 2601 3972
imp 3973 80
imp 2579 3974
imp 3975 80
imp 3967 3976
imp 3977 80
= 2844 3904
imp 3979 80
all 3980
imp 3981 80
imp 3982 80
all 3983
imp 3984 80
imp 3978 3985
= 1 2554
imp 342 3987
= 349 2614
imp 3989 80
all 3990
imp 3991 80
imp 3992 80
imp 222 3993
imp 3994 80
imp 348 3995
imp 3996 80
imp 3988 3997
imp 3998 80
+ 2658 295
= 413 4000
imp 4001 80
all 4002
imp 4003 80
imp 4004 80
all 4005
imp 4006 80
imp 3999 4007
all 4008
spec 636 883 1156
spec 4009 700 4010
spec 3986 17 4011
mp 908 4012 1156
mp 3902 3965 4013
subst 3891 425 425 3893 4014
subst 3831 3832 927 3882 4015
mp 3638 3824 4016
intro 4017
intro 4018
intro 4019
gen 4020
gen 4021
gen 4022
gen 4023
gen 4024
gen 4025
gen 4026
mp 956 3628 4027
intro 4028
+ 883 701
+ 830 703
= 4030 4031
imp 4032 80
all 4033
imp 4034 80
imp 4035 80
all 4036
imp 4037 80
+ 747 895
= 2511 4039
imp 4040 80
all 4041
imp 4042 80
imp 4043 80
all 4044
imp 4045 80
* 700 17
+ 883 4047
= 4048 4031
imp 4049 80
all 4050
imp 4051 80
spec 4044 5 1156
spec 4050 1 1156
= 4048 1
+ 438 17
+ 228 4047
+ 4057 108
= 4058 1
+ 439 17
+ 123 701
+ 4061 108
= 4062 1
* 1 228
+ 4064 428
+ 830 701
= 1 4066
= 4066 1
+ 428 4064
* 5 700
+ 3837 4070
= 4071 1
+ 4064 108
+ 17 4073
+ 4070 1
+ 108 4075
+ 4070 109
= 4076 4077
spec 2067 4064 2068
spec 4078 108 4079
+ 108 4064
+ 17 4081
+ 123 4070
+ 108 4083
= 4084 109
spec 1540 4064 1541
refl 4082
law 4087
subst 4085 4081 4073 4086 4088
+ 3837 1
+ 108 124
= 4090 4091
spec 2008 108 2009
spec 4092 4064 4093
subst 4072 4082 4074 4089 4094
subst 4072 4074 4065 4080 4095
+ 3837 701
= 4097 4090
* 1 700
= 703 4099
spec 63 228 1156
spec 4100 1 4101
refl 430
law 4103
subst 4098 429 4064 4102 4104
+ 1 701
= 4066 4106
spec 1540 17 1541
refl 869
law 4109
subst 4107 483 428 4108 4110
subst 4068 430 4069 4105 4111
subst 4068 4069 4065 4096 4112
subst 4067 869 4065 4113 4110
+ 4073 17
+ 4070 123
+ 4116 108
= 4117 1
+ 4064 483
+ 4070 830
= 4120 4075
refl 4119
law 4122
subst 4121 483 428 4108 4123
+ 4116 1
+ 4070 124
= 4125 4126
* 17 886
+ 4128 5
+ 4129 1
+ 4128 8
= 4130 4131
all 4132
spec 23 4064 1156
spec 4133 108 4134
spec 4127 17 4135
subst 4118 4119 4065 4124 4136
+ 1 108
= 4062 4138
= 4061 1
= 4061 124
refl 439
law 4142
subst 4141 429 4064 4102 4143
subst 4140 4081 4073 4086 4144
refl 4060
law 4146
subst 4139 439 4073 4145 4147
subst 4063 4115 4065 4137 4148
subst 4063 4065 869 4114 4149
= 4058 4138
refl 4056
law 4152
subst 4151 438 439 1156 4153
subst 4059 4060 869 4150 4154
* 5 228
+ 4156 425
= 1 4058
+ 4156 123
+ 4159 17
* 17 700
+ 4161 228
+ 4162 108
= 4163 1
+ 4156 129
+ 4161 883
+ 4161 1
= 4166 4167
refl 4165
law 4169
subst 4168 129 425 2017 4170
+ 4162 1
+ 4161 1988
= 4172 4173
* 108 886
+ 4175 5
+ 4176 1
+ 4175 8
= 4177 4178
all 4179
spec 23 4156 1156
spec 4180 123 4181
spec 4174 17 4182
subst 4164 4165 4157 4171 4183
= 4057 1
+ 123 4156
spec 2015 4156 2016
= 4057 1988
spec 4100 5 4101
refl 438
law 4190
subst 4188 426 4156 4189 4191
subst 4185 4186 4159 4187 4192
subst 4151 438 4159 4193 4153
subst 4059 4160 4157 4184 4194
subst 4158 4056 4157 4195 4153
+ 425 4156
+ 845 4161
= 4198 1
+ 17 4159
+ 108 4167
+ 4161 109
= 4201 4202
spec 2067 4156 2068
spec 4203 123 4204
+ 17 4186
+ 228 4161
+ 108 4207
= 4208 109
refl 4206
law 4210
subst 4209 4186 4159 4187 4211
spec 2004 4156 2010
subst 4199 4206 4200 4212 4213
subst 4199 4200 4157 4205 4214
+ 845 4047
= 4216 2003
refl 427
law 4218
subst 4217 426 4156 4189 4219
+ 1 4047
= 4048 4221
refl 868
law 4223
subst 4222 129 425 2017 4224
subst 4055 427 4197 4220 4225
subst 4055 4197 4157 4215 4226
subst 4055 4157 4056 4196 4227
subst 4055 4056 869 4155 4228
mp 870 4054 4229
intro 4230
mp 4052 4053 4231
intro 4232
mp 4046 1156 4233
intro 4234
gen 4235
mp 442 1156 4236
intro 4237
dne 4238
mp 4038 1156 4239
intro 4240
gen 4241
mp 445 1156 4242
intro 4243
dne 4244
intro 4245
gen 4246
gen 4247
gen 4248
gen 4249
mp 881 4029 4250
intro 4251
imp 833 909
= 2530 845
imp 4254 80
all 4255
imp 4256 80
imp 4257 80
imp 2529 4258
imp 4259 80
imp 839 4260
imp 4261 80
imp 4253 4262
imp 4263 80
= 5 845
imp 882 4265
= 915 1982
imp 4267 80
all 4268
imp 4269 80
imp 4270 80
imp 914 4271
imp 4272 80
imp 890 4273
imp 4274 80
imp 4266 4275
imp 4276 80
= 1 845
imp 882 4278
= 934 1982
imp 4280 80
all 4281
imp 4282 80
imp 4283 80
imp 933 4284
imp 4285 80
imp 890 4286
imp 4287 80
imp 4279 4288
imp 4289 80
imp 4290 100
imp 4277 4291
imp 2573 3692
= 2584 3674
imp 4294 80
all 4295
imp 4296 80
imp 4297 80
imp 2583 4298
imp 4299 80
imp 2579 4300
imp 4301 80
imp 4293 4302
imp 4303 80
= 1 1982
imp 2573 4305
= 2602 3674
imp 4307 80
all 4308
imp 4309 80
imp 4310 80
imp 2601 4311
imp 4312 80
imp 2579 4313
imp 4314 80
imp 4306 4315
imp 4316 80
imp 4317 100
imp 4304 4318
all 4319
imp 284 3738
= 296 3718
imp 4322 80
all 4323
imp 4324 80
imp 4325 80
imp 294 4326
imp 4327 80
imp 290 4328
imp 4329 80
imp 4321 4330
imp 4331 80
= 1 3674
imp 284 4333
= 314 3718
imp 4335 80
all 4336
imp 4337 80
imp 4338 80
imp 313 4339
imp 4340 80
imp 290 4341
imp 4342 80
imp 4334 4343
imp 4344 80
imp 4345 100
imp 4332 4346
all 4347
all 4348
spec 330 425 1156
spec 4349 228 4350
spec 4320 1 4351
spec 4292 5 4352
mp 856 4353 1156
* 228 51
+ 4355 5
= 4356 425
imp 4357 80
imp 2529 4358
imp 4359 80
* 700 51
+ 4361 1
= 4362 845
imp 4363 80
imp 933 4364
imp 4365 80
imp 4366 4290
+ 2510 1
= 4368 1982
imp 4369 80
imp 2601 4370
imp 4371 80
imp 4372 4317
all 4373
= 332 3674
imp 4375 80
imp 313 4376
imp 4377 80
imp 4378 4345
all 4379
all 4380
spec 340 425 1156
spec 4381 228 4382
spec 4374 51 4383
spec 4367 5 4384
= 1988 700
imp 4386 80
all 4387
imp 4388 80
= 1992 5
imp 4390 80
all 4391
imp 4392 80
= 250 5
imp 4394 80
all 4395
imp 4396 80
imp 4393 4397
imp 824 4398
= 227 17
imp 4400 80
all 4401
imp 4402 80
= 227 5
imp 4404 80
all 4405
imp 4406 80
imp 104 4407
imp 4403 4408
all 4409
spec 121 6 1156
spec 4410 123 4411
spec 4399 228 4412
s 425
+ 4414 1
= 4415 747
imp 4416 80
all 4417
imp 4418 80
= 812 2119
imp 4420 80
all 4421
imp 4422 80
imp 4423 824
s 1958
+ 4425 1
= 4426 18
imp 4427 80
all 4428
imp 4429 80
imp 4430 4403
all 4431
spec 819 5 1156
spec 4432 123 4433
spec 4424 108 4434
s 845
+ 4436 1
= 4437 5
imp 4438 80
all 4439
imp 4440 80
= 1 747
refl 830
law 4443
subst 4442 830 228 1156 4444
= 108 1
= 1 129
refl 131
law 4448
subst 4447 131 17 1156 4449
subst 4446 131 510 1558 4450
subst 933 17 510 4451 1156
subst 4441 228 830 4445 4452
mp 4419 4435 4453
mp 674 4413 4454
= 1988 229
imp 4456 80
all 4457
imp 4458 80
s 700
= 1992 4460
imp 4461 80
all 4462
imp 4463 80
+ 4460 1
= 4465 5
imp 4466 80
all 4467
imp 4468 80
imp 4469 4393
imp 4464 4470
= 2124 17
imp 4472 80
all 4473
imp 4474 80
= 2124 5
imp 4476 80
all 4477
imp 4478 80
imp 104 4479
imp 4475 4480
all 4481
spec 121 123 1156
spec 4482 226 4483
spec 4471 228 4484
spec 98 123 1156
mp 4459 4485 4486
mp 829 4487 1156
mp 4389 4455 4488
mp 2529 1156 4489
+ 4361 17
= 4491 1
= 2327 1
+ 830 5
+ 747 17
= 4495 1
+ 5 830
+ 17 747
= 4498 1
+ 131 123
+ 129 228
= 4501 2014
refl 4500
law 4503
subst 4502 131 17 1156 4504
+ 5 3837
= 1 4501
= 4501 1
+ 510 123
spec 1548 123 1552
subst 4502 131 510 1558 4504
subst 4508 4509 4506 4510 4511
subst 4507 4500 4506 4512 4504
= 4498 25
refl 4497
law 4515
subst 4514 830 3837 3862 4516
subst 4499 4506 4500 4513 4517
subst 4499 4500 425 4505 4518
= 1 4498
subst 4520 4497 4506 4517 4516
+ 3837 5
+ 1080 17
= 4523 1
+ 5 123
+ 108 4525
spec 2111 123 2117
+ 108 1958
+ 123 767
= 4529 124
spec 2015 5 2016
refl 4528
law 4532
subst 4530 1958 4525 4531 4533
+ 1080 1
+ 123 1988
= 4535 4536
spec 2137 123 2138
spec 4537 5 4538
subst 4524 4528 4526 4534 4539
subst 4524 4526 4506 4527 4540
= 4495 42
refl 4494
law 4543
subst 4542 830 3837 3862 4544
subst 4496 4522 4506 4541 4545
subst 4496 4506 4497 4521 4546
subst 4496 4497 425 4519 4547
= 2327 42
refl 2134
law 4550
subst 4549 228 830 4445 4551
subst 4493 4494 425 4548 4552
+ 5 228
= 1 2327
spec 3844 5 3845
subst 4555 2134 4554 4556 4551
= 4491 42
spec 53 228 1156
refl 4356
law 4560
subst 4558 4355 228 4559 4561
subst 4492 2134 4554 4556 4562
subst 4492 4554 2134 4557 4563
subst 4492 2134 425 4553 4564
mp 4357 4490 4565
intro 4566
mp 4360 4385 4567
mp 4264 4354 4568
intro 4569
intro 4570
intro 4571
intro 4572
intro 4573
gen 4574
gen 4575
gen 4576
gen 4577
gen 4578
gen 4579
mp 867 4252 4580
intro 4581
+ 249 5
+ 4583 1
= 4584 18
imp 4585 80
all 4586
imp 4587 80
+ 226 5
+ 4589 1
= 4590 131
imp 4591 80
all 4592
imp 4593 80
= 227 108
imp 4595 80
all 4596
imp 4597 80
imp 4594 4598
+ 229 5
+ 4600 1
= 4601 18
imp 4602 80
all 4603
imp 4604 80
= 825 17
imp 4606 80
all 4607
imp 4608 80
imp 4605 4609
all 4610
spec 162 164 1156
spec 4611 5 4612
spec 4599 1 4613
= 4584 811
imp 4615 80
all 4616
imp 4617 80
+ 226 17
+ 4619 1
s 129
= 4620 4621
imp 4622 80
all 4623
imp 4624 80
+ 4621 1
= 4626 5
imp 4627 80
all 4628
imp 4629 80
= 4620 5
imp 4631 80
all 4632
imp 4633 80
imp 4630 4634
imp 4625 4635
+ 229 108
+ 4637 1
= 4638 17
imp 4639 80
all 4640
imp 4641 80
= 4638 5
imp 4643 80
all 4644
imp 4645 80
imp 104 4646
imp 4642 4647
all 4648
s 25
spec 121 165 1156
spec 4649 4650 4651
spec 4636 8 4652
= 165 4650
= 4583 1
imp 4655 4634
spec 106 165 1156
spec 4656 4650 4657
s 109
= 250 4659
spec 11 17 1156
spec 4660 1 4661
mp 4654 4658 4662
mp 4618 4653 4663
mp 816 4664 1156
mp 4588 4614 4665
intro 4666
gen 4667
gen 4668
gen 4669
mp 820 4582 4670
intro 4671
= 452 3113
imp 4673 80
all 4674
imp 4675 80
imp 4676 80
all 4677
imp 4678 80
imp 4679 792
imp 792 4679
imp 4681 80
imp 4680 4682
= 5 17
imp 724 4684
= 754 108
imp 4686 80
all 4687
imp 4688 80
imp 4689 80
imp 753 4690
imp 4691 80
imp 730 4692
imp 4693 80
imp 4685 4694
imp 4695 80
+ 700 429
= 438 4697
imp 4698 80
all 4699
imp 4700 80
imp 4701 80
all 4702
imp 4703 80
imp 4704 100
imp 100 4704
imp 4706 80
imp 4705 4707
imp 4708 80
imp 3513 4709
imp 4696 4710
+ 886 703
= 702 4712
imp 4713 80
all 4714
imp 4715 80
imp 4716 80
all 4717
imp 4718 80
imp 4719 100
imp 100 4719
imp 4721 80
imp 4720 4722
imp 4723 80
imp 3530 4724
imp 686 4725
all 4726
= 5 123
imp 833 4728
= 2530 228
imp 4730 80
all 4731
imp 4732 80
imp 4733 80
imp 2529 4734
imp 4735 80
imp 839 4736
imp 4737 80
imp 4729 4738
imp 4739 80
= 2737 3283
imp 4741 80
all 4742
imp 4743 80
imp 4744 80
all 4745
imp 4746 80
imp 4747 100
imp 100 4747
imp 4749 80
imp 4748 4750
imp 4751 80
imp 3281 4752
imp 4740 4753
all 4754
all 4755
spec 3342 5 3343
spec 4756 108 4757
spec 4727 1 4758
spec 4711 5 4759
mp 804 4760 1156
mp 307 4761 1156
mp 4680 1156 1156
intro 4763
intro 4764
mp 4683 4762 4765
intro 4766
dne 4767
= 3100 4697
imp 4769 80
all 4770
imp 4771 80
imp 4772 80
all 4773
imp 4774 80
imp 3513 4775
imp 342 2477
= 349 700
imp 4778 80
all 4779
imp 4780 80
imp 4781 80
imp 222 4782
imp 4783 80
imp 348 4784
imp 4785 80
imp 4777 4786
imp 4787 80
+ 886 295
= 413 4789
imp 4790 80
all 4791
imp 4792 80
imp 4793 80
all 4794
imp 4795 80
imp 4788 4796
all 4797
spec 636 108 1156
spec 4798 17 4799
spec 4776 5 4800
mp 307 4801 1156
mp 4679 4768 4802
intro 4803
intro 4804
gen 4805
gen 4806
gen 4807
gen 4808
mp 810 4672 4809
intro 4810
+ 1961 426
+ 2276 429
= 4812 4813
imp 4814 80
all 4815
imp 4816 80
imp 4817 80
all 4818
imp 4819 80
imp 4820 792
imp 792 4820
imp 4822 80
imp 4821 4823
= 5 771
imp 665 4825
= 675 1961
imp 4827 80
all 4828
imp 4829 80
imp 4830 80
imp 674 4831
imp 4832 80
imp 670 4833
imp 4834 80
imp 4826 4835
imp 4836 80
= 1 755
imp 665 4838
= 688 2276
imp 4840 80
all 4841
imp 4842 80
imp 4843 80
imp 264 4844
imp 4845 80
imp 670 4846
imp 4847 80
imp 4839 4848
imp 4849 80
+ 1047 228
+ 4851 701
+ 3720 703
= 4852 4853
imp 4854 80
all 4855
imp 4856 80
imp 4857 80
all 4858
imp 4859 80
imp 4860 100
imp 100 4860
imp 4862 80
imp 4861 4863
imp 4864 80
imp 4850 4865
imp 4837 4866
= 5 1961
imp 833 4868
= 2530 4851
imp 4870 80
all 4871
imp 4872 80
imp 4873 80
imp 2529 4874
imp 4875 80
imp 839 4876
imp 4877 80
imp 4869 4878
imp 4879 80
= 1 2276
imp 833 4881
= 844 3720
imp 4883 80
all 4884
imp 4885 80
imp 4886 80
imp 843 4887
imp 4888 80
imp 839 4889
imp 4890 80
imp 4882 4891
imp 4892 80
+ 1051 700
+ 4894 2510
+ 1051 1047
+ 4896 895
= 4895 4897
imp 4898 80
all 4899
imp 4900 80
imp 4901 80
all 4902
imp 4903 80
imp 4904 100
imp 100 4904
imp 4906 80
imp 4905 4907
imp 4908 80
imp 4893 4909
imp 4880 4910
all 4911
= 5 4851
imp 882 4913
= 915 4894
imp 4915 80
all 4916
imp 4917 80
imp 4918 80
imp 914 4919
imp 4920 80
imp 890 4921
imp 4922 80
imp 4914 4923
imp 4924 80
+ 1183 886
+ 4926 2555
= 4927 3325
imp 4928 80
all 4929
imp 4930 80
imp 4931 80
all 4932
imp 4933 80
imp 4934 100
imp 100 4934
imp 4936 80
imp 4935 4937
imp 4938 80
imp 3323 4939
imp 4925 4940
all 4941
all 4942
imp 2573 285
= 2584 123
imp 4945 80
all 4946
imp 4947 80
imp 4948 80
imp 2583 4949
imp 4950 80
imp 2579 4951
imp 4952 80
imp 4944 4953
imp 4954 80
imp 2573 343
= 2602 108
imp 4957 80
all 4958
imp 4959 80
imp 4960 80
imp 2601 4961
imp 4962 80
imp 2579 4963
imp 4964 80
imp 4956 4965
imp 4966 80
+ 123 1062
= 3903 4968
imp 4969 80
all 4970
imp 4971 80
imp 4972 80
all 4973
imp 4974 80
imp 4975 100
imp 100 4975
imp 4977 80
imp 4976 4978
imp 4979 80
imp 4967 4980
imp 4955 4981
all 4982
all 4983
all 4984
spec 722 108 1156
spec 4985 767 4986
spec 4943 747 4987
spec 4912 1 4988
spec 4867 5 4989
mp 782 4990 1156
mp 766 4991 1156
mp 4821 1156 1156
intro 4993
intro 4994
mp 4824 4992 4995
intro 4996
dne 4997
+ 17 228
+ 4999 701
+ 1100 703
= 5000 5001
imp 5002 80
all 5003
imp 5004 80
imp 5005 80
all 5006
imp 5007 80
imp 4719 5008
+ 108 895
= 2737 5010
imp 5011 80
all 5012
imp 5013 80
imp 5014 80
all 5015
imp 5016 80
+ 1703 2510
+ 428 895
= 5018 5019
imp 5020 80
all 5021
imp 5022 80
imp 5023 80
all 5024
imp 5025 80
imp 5017 5026
all 5027
+ 108 2557
= 3894 5029
imp 5030 80
all 5031
imp 5032 80
imp 5033 80
all 5034
imp 5035 80
+ 425 2555
+ 428 2557
= 5037 5038
imp 5039 80
all 5040
imp 5041 80
imp 5042 80
all 5043
imp 5044 80
imp 5036 5045
all 5046
all 5047
spec 478 108 1156
spec 5048 17 5049
spec 5028 123 5050
spec 5009 228 5051
+ 17 701
= 5053 4712
imp 5054 80
all 5055
imp 5056 80
imp 5057 80
all 5058
imp 5059 80
imp 3530 5060
spec 2905 108 2906
spec 5061 17 5062
mp 746 5063 1156
mp 4704 5052 5064
mp 4820 4998 5065
subst 792 1 5 5066 3596
intro 5067
intro 5068
intro 5069
gen 5070
gen 5071
gen 5072
gen 5073
gen 5074
gen 5075
mp 791 4811 5076
intro 5077
imp 665 80
+ 108 701
+ 17 703
= 5080 5081
imp 5082 80
all 5083
imp 5084 80
imp 5085 80
all 5086
imp 5087 80
+ 123 2510
+ 17 895
= 5089 5090
imp 5091 80
all 5092
imp 5093 80
imp 5094 80
all 5095
imp 5096 80
imp 843 272
imp 824 5098
imp 5097 5099
+ 108 2555
= 5101 2720
imp 5102 80
all 5103
imp 5104 80
imp 5105 80
all 5106
imp 5107 80
imp 933 100
imp 914 5109
imp 5108 5110
all 5111
spec 524 123 1156
spec 5112 5 5113
spec 5100 1 5114
= 702 5081
imp 5116 80
all 5117
imp 5118 80
imp 5119 80
all 5120
imp 5121 80
+ 228 703
= 5080 5123
imp 5124 80
all 5125
imp 5126 80
imp 5127 80
all 5128
imp 5129 80
= 5089 2811
imp 5131 80
all 5132
imp 5133 80
imp 5134 80
all 5135
imp 5136 80
= 2737 5090
imp 5138 80
all 5139
imp 5140 80
imp 5141 80
all 5142
imp 5143 80
imp 5144 5097
imp 5137 5145
= 3324 5029
imp 5147 80
all 5148
imp 5149 80
imp 5150 80
all 5151
imp 5152 80
= 3324 2720
imp 5154 80
all 5155
imp 5156 80
imp 5157 80
all 5158
imp 5159 80
imp 5108 5160
imp 5153 5161
all 5162
+ 123 2615
= 5164 2766
imp 5165 80
all 5166
imp 5167 80
imp 5168 80
all 5169
imp 5170 80
= 5164 2836
imp 5172 80
all 5173
imp 5174 80
imp 5175 80
all 5176
imp 5177 80
imp 2843 5178
imp 5171 5179
all 5180
all 5181
spec 546 123 1156
spec 5182 5 5183
spec 5163 108 5184
spec 5146 1 5185
imp 833 1491
= 844 228
imp 5188 80
all 5189
imp 5190 80
imp 5191 80
imp 843 5192
imp 5193 80
imp 839 5194
imp 5195 80
imp 5187 5196
imp 5197 80
+ 17 2510
= 5199 2811
imp 5200 80
all 5201
imp 5202 80
imp 5203 80
all 5204
imp 5205 80
imp 5198 5206
spec 4798 123 4799
spec 5207 5 5208
mp 686 5209 1156
mp 5130 5186 5210
= 4061 5081
imp 5212 80
all 5213
imp 5214 80
imp 5215 80
all 5216
imp 5217 80
= 2810 5090
imp 5219 80
all 5220
imp 5221 80
imp 5222 80
all 5223
imp 5224 80
imp 5225 5144
imp 2745 5226
= 2746 5029
imp 5228 80
all 5229
imp 5230 80
imp 5231 80
all 5232
imp 5233 80
= 2746 2720
imp 5235 80
all 5236
imp 5237 80
imp 5238 80
all 5239
imp 5240 80
imp 5108 5241
imp 5234 5242
all 5243
spec 5182 108 5183
spec 5244 17 5245
spec 5227 1 5246
mp 711 5247 1156
= 5053 704
imp 5249 80
all 5250
imp 5251 80
imp 5252 80
all 5253
imp 5254 80
+ 108 2510
= 5256 5090
imp 5257 80
all 5258
imp 5259 80
imp 5260 80
all 5261
imp 5262 80
= 5199 5010
imp 5264 80
all 5265
imp 5266 80
imp 5267 80
all 5268
imp 5269 80
imp 5263 5270
= 2728 5029
imp 5272 80
all 5273
imp 5274 80
imp 5275 80
all 5276
imp 5277 80
imp 5108 5278
all 5279
spec 473 123 1156
spec 5280 1 5281
spec 5271 17 5282
imp 833 308
= 844 123
imp 5285 80
all 5286
imp 5287 80
imp 5288 80
imp 843 5289
imp 5290 80
imp 839 5291
imp 5292 80
imp 5284 5293
imp 5294 80
= 5199 2738
imp 5296 80
all 5297
imp 5298 80
imp 5299 80
all 5300
imp 5301 80
imp 5295 5302
spec 3143 123 3144
spec 5303 1 5304
mp 699 5305 1156
mp 5255 5283 5306
mp 5218 5248 5307
mp 5122 5211 5308
mp 5088 5115 5309
mp 683 1156 1156
intro 5311
intro 5312
mp 685 1156 5313
intro 5314
dne 5315
= 0 123
imp 5317 80
= 2 228
imp 5319 80
all 5320
imp 5321 80
spec 3489 123 3490
spec 93 123 1156
mp 5322 5323 5324
subst 187 0 123 1156 3442
mp 665 1156 5326
intro 5327
mp 5318 5325 5328
mp 670 5316 5329
mp 674 1156 1156
intro 5331
intro 5332
mp 681 5330 5333
intro 5334
dne 5335
mp 674 5310 5336
mp 696 1156 1156
intro 5338
intro 5339
mp 698 1156 5340
intro 5341
dne 5342
mp 670 5343 5329
mp 264 1156 1156
intro 5345
intro 5346
mp 694 5344 5347
intro 5348
dne 5349
mp 264 5337 5350
mp 100 1156 5351
intro 5352
= 123 1
mp 687 1156 1156
intro 5355
intro 5356
mp 698 1156 5357
intro 5358
dne 5359
mp 665 5360 1156
subst 792 1 17 5361 3596
+ 228 648
+ 123 48
= 5363 5364
imp 5365 80
all 5366
imp 5367 80
imp 5368 80
all 5369
imp 5370 80
= 108 17
imp 5371 5372
imp 5372 5371
imp 5374 80
imp 5373 5375
+ 700 648
= 5377 650
imp 5378 80
all 5379
imp 5380 80
imp 5381 80
all 5382
imp 5383 80
imp 5384 5354
imp 5354 5384
imp 5386 80
imp 5385 5387
imp 5388 80
spec 663 108 1156
spec 5389 17 5390
mp 5373 1156 1156
intro 5392
intro 5393
mp 5376 5391 5394
intro 5395
dne 5396
+ 700 66
+ 228 67
= 5398 5399
imp 5400 80
all 5401
imp 5402 80
imp 5403 80
all 5404
imp 5405 80
subst 5406 123 0 1156 1156
mp 5371 5397 5407
subst 5354 17 1 5362 5408
mp 666 1156 1156
intro 5410
intro 5411
mp 685 1156 5412
intro 5413
dne 5414
mp 665 5415 1156
subst 272 108 1 5409 5416
mp 100 1156 5417
intro 5418
mp 5079 5353 5419
intro 5420
dne 5421
intro 5422
mp 712 1156 5423
= 5080 704
imp 5425 80
all 5426
imp 5427 80
imp 5428 80
all 5429
imp 5430 80
+ 108 703
= 702 5432
imp 5433 80
all 5434
imp 5435 80
imp 5436 80
all 5437
imp 5438 80
imp 5097 5144
imp 4747 5440
spec 5244 5 5245
spec 5441 17 5442
= 5199 3283
imp 5444 80
all 5445
imp 5446 80
imp 5447 80
all 5448
imp 5449 80
imp 5097 5450
spec 5280 5 5281
spec 5451 108 5452
mp 5130 5453 5210
mp 5439 5443 5454
subst 343 5 1 1156 3588
subst 5302 1 5 5456 5306
mp 5431 5455 5457
intro 5458
mp 713 5424 5459
intro 5460
intro 5461
intro 5462
gen 5463
gen 5464
gen 5465
gen 5466
gen 5467
mp 723 5078 5468
intro 5469
* 0 17
+ 123 5471
= 5472 1
= 649 1
add0 17
law 5475
= 649 109
spec 49 1 1156
refl 650
law 5479
subst 5477 48 0 5478 5480
subst 5474 1587 17 5476 5481
subst 5473 650 17 5482 1156
= 1 5472
+ 108 0
add0 108
law 5486
= 5472 124
spec 49 5 1156
refl 649
law 5490
subst 5488 648 0 5489 5491
subst 5473 5485 108 5487 5492
subst 5484 649 108 5493 5491
subst 5354 649 17 5483 5494
mp 5372 1156 5495
intro 5496
gen 5497
mp 653 1156 5498
intro 5499
dne 5500
mp 37 1156 5501
intro 5502
gen 5503
mp 656 1156 5504
intro 5505
dne 5506
intro 5507
mp 658 1156 5508
+ 123 648
= 5510 650
imp 5511 80
all 5512
imp 5513 80
imp 5514 80
all 5515
imp 5516 80
+ 17 648
= 5518 650
imp 5519 80
all 5520
imp 5521 80
imp 5522 80
all 5523
imp 5524 80
spec 646 0 1156
spec 5525 5 5526
subst 5517 5 1 1156 5527
intro 5528
mp 659 5509 5529
intro 5530
gen 5531
gen 5532
mp 664 5470 5533
intro 5534
+ 5 3450
+ 5 67
= 5536 5537
imp 5538 80
all 5539
imp 5540 80
spec 643 0 1156
+ 1 3446
= 5543 5543
spec 5539 0 1156
refl 5543
law 5546
mp 5544 5545 5547
intro 5548
mp 5541 5542 5549
intro 5550
gen 5551
gen 5552
mp 647 5535 5553
intro 5554
+ 144 1
= 5556 123
imp 5557 80
imp 584 5558
imp 5559 80
imp 5560 80
all 5561
imp 5562 80
imp 290 5563
imp 5564 80
imp 3153 5565
imp 5566 80
imp 5567 80
all 5568
= 332 228
imp 5570 80
imp 313 5571
imp 5572 80
imp 5573 80
all 5574
imp 5575 80
imp 348 5576
imp 5577 80
imp 603 5578
imp 5579 80
imp 5580 80
all 5581
imp 5582 80
spec 611 17 1156
spec 5583 5 5584
spec 4677 1 1156
+ 108 3450
= 5537 5587
spec 628 0 1156
= 413 1
+ 144 17
= 5591 1
* 108 0
+ 123 5593
= 1 5594
= 5594 1
= 5594 124
mul0 17
law 5598
refl 5587
law 5600
subst 5597 3450 0 5599 5601
subst 5596 5485 108 5487 5602
subst 5595 5587 108 5603 5601
= 143 228
imp 5605 80
imp 264 5606
imp 5607 80
imp 5608 80
all 5609
imp 5610 80
imp 730 5611
imp 5612 80
imp 3419 5613
imp 5614 80
imp 3513 5557
imp 5615 5616
imp 665 342
* 228 17
+ 5619 1
= 5620 700
imp 5621 80
imp 843 5622
imp 5623 80
imp 5624 80
all 5625
imp 5626 80
imp 670 5627
imp 5628 80
imp 5618 5629
imp 5630 80
imp 3530 267
imp 5631 5632
all 5633
= 586 886
imp 5635 80
imp 584 5636
imp 5637 80
imp 5638 80
all 5639
imp 5640 80
imp 290 5641
imp 5642 80
imp 580 5643
imp 5644 80
imp 3548 3533
imp 5645 5646
all 5647
all 5648
spec 624 108 1156
spec 5649 17 5650
spec 5634 1 5651
spec 5617 5 5652
mp 5567 5653 1156
mp 307 5654 1156
subst 5592 108 5587 5604 5655
* 1 17
+ 5657 5
= 1 5591
= 5591 42
* 1 108
= 295 5661
spec 63 17 1156
spec 5662 1 5663
refl 349
law 5665
subst 5660 67 5657 5664 5666
subst 5659 349 5658 5667 5666
+ 5 5657
spec 1579 5657 1580
= 413 25
refl 5537
law 5672
subst 5671 67 5657 5664 5673
subst 5590 5669 5658 5670 5674
subst 5590 5658 349 5668 5675
subst 5590 349 5587 5656 5676
mp 5588 5589 5677
intro 5678
mp 630 5586 5679
intro 5680
mp 4679 1156 5681
intro 5682
gen 5683
mp 5569 5585 5684
intro 5685
dne 5686
intro 5687
gen 5688
gen 5689
gen 5690
mp 637 5555 5691
intro 5692
imp 284 80
imp 724 284
+ 255 1
= 5696 228
imp 5697 80
imp 264 5698
imp 5699 80
imp 5700 80
all 5701
imp 5702 80
imp 730 5703
imp 5704 80
imp 5695 5705
imp 5706 80
imp 3513 590
imp 5707 5708
imp 730 5709
imp 3530 270
imp 5631 5711
imp 670 5712
all 5713
imp 3548 3536
imp 5645 5715
imp 290 5716
all 5717
all 5718
spec 618 108 1156
spec 5719 17 5720
spec 5714 5 5721
spec 5710 1 5722
= 0 17
imp 5724 80
= 2 108
imp 5726 80
all 5727
imp 5728 80
spec 3489 17 3490
spec 93 17 1156
mp 5729 5730 5731
subst 187 0 17 1156 3442
mp 284 1156 5733
intro 5734
mp 5725 5732 5735
mp 290 5723 5736
mp 597 5737 1156
mp 325 5738 1156
mp 333 1156 1156
intro 5740
intro 5741
mp 335 5739 5742
intro 5743
dne 5744
mp 333 1156 5745
intro 5746
+ 585 5
= 5748 1
mp 309 1156 1156
intro 5750
intro 5751
mp 324 1156 5752
intro 5753
dne 5754
mp 284 5755 1156
spec 3 1 1156
= 5748 13
= 585 1
= 585 5657
subst 5760 17 0 1156 3063
subst 5759 648 0 5489 5761
refl 332
law 5763
subst 5758 66 0 5762 5764
subst 5749 2 1 5757 5765
subst 5749 1 108 5756 5766
mp 333 1156 5767
intro 5768
mp 5694 5747 5769
intro 5770
dne 5771
intro 5772
intro 5773
gen 5774
gen 5775
gen 5776
gen 5777
mp 625 5693 5778
intro 5779
mp 594 1156 1156
intro 5781
intro 5782
mp 596 1156 5783
intro 5784
dne 5785
mp 290 5786 1156
= 5748 123
imp 5788 80
imp 753 5789
imp 5790 80
= 754 228
imp 5792 80
all 5793
imp 5794 80
imp 5795 80
imp 753 5796
imp 5797 80
imp 254 5793
imp 5799 80
+ 3027 1
= 5801 700
imp 5802 80
imp 843 5803
imp 5804 80
imp 4684 80
imp 4446 5806
+ 255 5
= 5808 228
imp 5809 80
imp 674 5810
imp 5811 80
+ 3027 17
= 5813 700
imp 5814 80
imp 824 5815
imp 5816 80
+ 426 1
= 5818 700
imp 5819 80
imp 843 5820
imp 5821 80
= 123 5
imp 5823 273
imp 5824 80
imp 5822 5825
imp 5817 5826
= 227 886
imp 5828 80
all 5829
imp 5830 80
* 700 228
+ 5832 108
= 5833 886
imp 5834 80
imp 5831 5835
imp 5836 80
+ 701 1
= 5838 886
imp 5839 80
imp 933 5840
imp 5841 80
= 228 5
imp 4446 80
imp 5843 5844
imp 5845 80
imp 5842 5846
imp 5837 5847
all 5848
* 886 700
+ 5850 17
= 5851 1047
imp 5852 80
imp 3648 5853
imp 5854 80
= 4368 1047
imp 5856 80
imp 2601 5857
imp 5858 80
= 700 5
imp 5860 273
imp 5861 80
imp 5859 5862
imp 5855 5863
all 5864
all 5865
= 250 1051
imp 5867 80
all 5868
imp 5869 80
* 1047 108
+ 5871 17
= 5872 1051
imp 5873 80
imp 5870 5874
imp 5875 80
+ 2555 1
= 5877 1051
imp 5878 80
imp 1106 5879
imp 5880 80
imp 5881 275
imp 5876 5882
all 5883
all 5884
all 5885
= 256 1183
imp 5887 80
imp 254 5888
imp 5889 80
= 266 1183
imp 5891 80
imp 264 5892
imp 5893 80
imp 5894 275
imp 5890 5895
all 5896
all 5897
all 5898
all 5899
spec 282 228 1156
spec 5900 123 5901
spec 5886 108 5902
spec 5866 5 5903
spec 5849 1 5904
spec 5827 17 5905
mp 5812 5906 1156
mp 5800 5907 1156
mp 4684 1156 1156
intro 5909
intro 5910
mp 5807 5908 5911
intro 5912
dne 5913
subst 5805 5 17 5914 1156
intro 5915
mp 254 1156 1156
mp 5792 5917 1156
intro 5918
mp 5800 5916 5919
mp 260 1156 5920
intro 5921
gen 5922
mp 5794 1156 5923
intro 5924
dne 5925
intro 5926
mp 5795 1156 1156
intro 5928
intro 5929
mp 5797 1156 5930
intro 5931
dne 5932
mp 5795 5927 5933
intro 5934
mp 753 1156 1156
intro 5936
intro 5937
mp 5797 1156 5938
intro 5939
dne 5940
mp 753 5935 5941
intro 5942
imp 724 4728
imp 730 5798
imp 5945 80
imp 5944 5946
mp 5945 1156 1156
intro 5948
intro 5949
mp 5947 1156 5950
intro 5951
dne 5952
mp 730 5953 1156
mp 5798 5943 5954
intro 5955
mp 587 1156 1156
intro 5957
intro 5958
mp 589 1156 5959
intro 5960
dne 5961
mp 587 5956 5962
intro 5963
mp 584 1156 1156
intro 5965
intro 5966
mp 589 1156 5967
intro 5968
dne 5969
mp 584 5964 5970
intro 5971
mp 590 5972 1156
mp 5791 1156 5973
intro 5974
gen 5975
mp 592 5787 5976
intro 5977
dne 5978
intro 5979
intro 5980
intro 5981
gen 5982
gen 5983
gen 5984
gen 5985
mp 619 5780 5986
intro 5987
imp 5569 80
imp 270 80
all 5990
imp 5991 80
imp 730 5992
imp 5993 80
imp 3172 5994
imp 5995 80
imp 5996 80
all 5997
imp 5998 80
spec 5997 5 1156
imp 590 5707
imp 270 5631
all 6002
imp 3536 5645
all 6004
all 6005
spec 601 108 1156
spec 6006 17 6007
spec 6003 5 6008
spec 6001 1 6009
mp 336 6010 1156
mp 597 6000 6011
intro 6012
mp 5999 1156 6013
intro 6014
gen 6015
mp 572 1156 6016
intro 6017
dne 6018
mp 5989 1156 6019
intro 6020
gen 6021
mp 575 3498 6022
intro 6023
dne 6024
mp 610 1156 6025
intro 6026
imp 187 3392
+ 3446 1
= 6029 17
imp 6030 80
imp 222 6031
imp 6032 80
imp 6033 80
all 6034
imp 6035 80
imp 216 6036
imp 6037 80
imp 6028 6038
imp 6039 80
spec 608 0 1156
mp 6028 1156 3443
mp 6037 6042 3601
intro 6043
mp 6040 6041 6044
intro 6045
mp 610 1156 6046
intro 6047
mp 188 6027 6048
intro 6049
dne 6050
gen 6051
gen 6052
mp 612 5988 6053
intro 6054
spec 3591 17 3592
= 212 164
imp 6057 80
all 6058
imp 6059 80
imp 182 216
imp 6060 6061
imp 104 216
imp 348 6063
all 6064
spec 121 51 1156
spec 6065 189 6066
spec 6062 17 6067
imp 93 551
spec 171 0 1156
spec 6069 1 6070
mp 93 6071 3492
mp 551 6068 6072
mp 313 1156 1156
intro 6074
intro 6075
mp 335 1156 6076
intro 6077
dne 6078
mp 313 6073 6079
mp 290 6056 6080
refl 17
law 6082
subst 308 17 0 1156 6083
mp 5724 6081 6084
intro 6085
dne 6086
intro 6087
mp 580 1156 6088
spec 591 1 1156
mp 336 6090 1156
intro 6091
intro 6092
mp 594 6089 6093
intro 6094
intro 6095
gen 6096
gen 6097
gen 6098
gen 6099
mp 602 6055 6100
intro 6101
spec 217 1 1156
mp 216 6103 1156
imp 5563 80
all 6105
imp 6106 80
imp 5576 80
all 6108
imp 6109 80
subst 343 5 189 1156 3588
= 7 164
imp 6112 80
all 6113
imp 6114 80
* 164 1
+ 6116 5
= 6117 123
imp 6118 80
all 6119
imp 6120 80
imp 6121 80
imp 6115 6122
imp 6123 80
imp 6124 80
all 6125
spec 569 1 1156
spec 568 17 6127
= 7 226
imp 6129 80
all 6130
imp 6131 80
* 249 5
+ 6133 1
= 6134 228
imp 6135 80
imp 6132 6136
imp 6137 80
imp 6138 80
all 6139
imp 6140 80
imp 6141 80
all 6142
imp 6143 80
= 7 229
imp 6145 80
all 6146
imp 6147 80
+ 234 1
= 6149 700
imp 6150 80
imp 6148 6151
imp 6152 80
imp 6153 80
all 6154
imp 6155 80
imp 6156 80
all 6157
imp 6158 80
spec 6157 1 1156
= 165 249
imp 6161 80
all 6162
imp 6163 80
imp 6164 6119
imp 6165 80
spec 6139 5 1156
mp 6164 1156 1156
mp 6118 6168 1156
intro 6169
mp 6166 6167 6170
intro 6171
mp 6141 6160 6172
intro 6173
mp 6159 1156 6174
intro 6175
gen 6176
mp 6120 1156 6177
intro 6178
dne 6179
intro 6180
mp 6121 1156 1156
intro 6182
intro 6183
mp 6123 1156 6184
intro 6185
dne 6186
mp 6121 6181 6187
intro 6188
mp 6115 1156 1156
intro 6190
intro 6191
mp 6123 1156 6192
intro 6193
dne 6194
mp 6115 6189 6195
intro 6196
mp 6124 6197 1156
mp 6144 1156 6198
intro 6199
gen 6200
mp 6126 6128 6201
intro 6202
dne 6203
subst 6110 189 5 6111 6204
mp 6107 1156 6205
intro 6206
gen 6207
mp 192 6104 6208
intro 6209
dne 6210
intro 6211
gen 6212
gen 6213
mp 579 6102 6214
intro 6215
= 558 164
imp 6217 80
all 6218
imp 6219 80
imp 6220 80
imp 556 6221
imp 6222 80
imp 6223 80
all 6224
imp 6225 80
imp 568 6226
all 6227
= 6117 0
imp 6229 80
all 6230
imp 6231 80
imp 6232 80
imp 6115 6233
imp 6234 80
imp 6235 80
all 6236
imp 6237 80
ind 568
+ 55 0
= 6240 0
imp 6241 80
all 6242
imp 6243 80
imp 6244 80
imp 551 6245
imp 6246 80
spec 6236 0 1156
spec 551 1 1156
mp 551 1156 6249
* 189 0
+ 6251 0
= 6252 0
spec 6242 0 1156
* 6 0
+ 6255 0
= 6256 1
mul0 189
law 6258
add0 6251
law 6260
subst 6257 6251 0 6259 6261
mp 6253 6254 6262
intro 6263
mp 6244 6250 6264
intro 6265
mp 6247 6248 6266
intro 6267
mp 6238 6239 6268
+ 237 5
= 6270 249
imp 6271 80
all 6272
imp 6273 80
imp 6274 80
imp 6132 6275
imp 6276 80
imp 6277 80
all 6278
imp 6279 80
mp 562 1156 1156
intro 6281
intro 6282
mp 564 1156 6283
intro 6284
dne 6285
* 229 1
+ 6287 5
= 6288 226
imp 6289 80
all 6290
imp 6291 80
imp 6292 80
imp 6148 6293
imp 6294 80
imp 6295 80
all 6296
imp 6297 80
= 6 249
imp 6299 80
s 164
+ 6301 1
= 6302 226
imp 6303 80
all 6304
imp 6305 80
+ 237 164
= 6307 249
imp 6308 80
all 6309
imp 6310 80
imp 6311 80
imp 6306 6312
imp 6313 80
spec 6296 6 1156
= 165 226
imp 6316 80
all 6317
imp 6318 80
imp 1577 80
s 249
+ 6321 1
= 6322 5
imp 6323 80
all 6324
imp 6325 80
imp 6320 6326
imp 4397 6327
spec 206 6 1156
spec 6328 249 6329
mp 6319 6330 1156
mp 6300 6331 1156
mp 6306 1156 6332
+ 557 6
= 6334 164
spec 6309 1 1156
+ 234 164
= 6337 1
s 558
+ 234 17
s 6340
= 6341 189
refl 6339
law 6343
subst 6342 558 17 1156 6344
addS 557 5
law 6346
subst 6338 6339 164 6345 6347
mp 6335 6336 6348
intro 6349
mp 6311 6333 6350
intro 6351
mp 6314 6315 6352
intro 6353
mp 6298 1156 6354
intro 6355
= 212 226
imp 6357 80
all 6358
imp 6359 80
+ 237 0
= 6361 249
imp 6362 80
all 6363
imp 6364 80
imp 6365 80
imp 6360 6366
imp 6367 80
spec 6296 0 1156
spec 551 108 1156
mp 6360 1156 6370
* 249 189
+ 6372 0
= 6373 164
spec 6363 189 1156
* 226 6
+ 6376 0
= 6377 1
+ 557 249
+ 234 226
= 6380 1
+ 61 1
+ 61 164
= 6382 6383
= 1 226
= 1 164
refl 6
law 6387
subst 6386 6 249 1156 6388
refl 249
law 6390
subst 6385 249 6 6389 6391
+ 55 6
refl 6393
law 6394
subst 6384 6 249 6392 6395
subst 6381 6334 164 6348 6396
mulS 249 1
law 6398
add0 6372
law 6400
subst 6378 6372 6379 6399 6401
subst 6378 6379 164 6397 6402
mp 6374 6375 6403
intro 6404
mp 6365 6371 6405
intro 6406
mp 6368 6369 6407
intro 6408
mp 6298 1156 6409
intro 6410
mp 6300 6356 6411
intro 6412
dne 6413
mp 6298 1156 6414
intro 6415
gen 6416
mp 561 6286 6417
intro 6418
dne 6419
intro 6420
mp 556 1156 1156
intro 6422
intro 6423
mp 564 1156 6424
intro 6425
dne 6426
mp 556 6421 6427
mp 6280 1156 6428
intro 6429
gen 6430
mp 567 1156 6431
intro 6432
dne 6433
intro 6434
gen 6435
mp 6228 6269 6436
gen 6437
mp 570 6216 6438
intro 6439
gen 6072
mp 552 6440 6441
intro 6442
= 2810 3283
imp 6444 80
all 6445
imp 6446 80
imp 6447 80
all 6448
+ 228 2557
= 2746 6450
imp 6451 80
all 6452
imp 6453 80
imp 6454 80
all 6455
imp 6456 80
+ 700 1062
= 2765 6458
imp 6459 80
all 6460
imp 6461 80
imp 6462 80
all 6463
imp 6464 80
* 1047 129
+ 886 6466
= 6467 6450
imp 6468 80
all 6469
imp 6470 80
spec 6463 131 1156
* 886 131
+ 700 6473
* 886 25
+ 123 6475
= 6474 6476
spec 6469 25 1156
= 6467 1
* 886 108
+ 700 6480
+ 6481 2510
* 1047 123
+ 886 6483
* 1047 17
+ 6484 6485
= 6486 1
* 886 17
+ 228 6488
+ 6489 2510
+ 700 5871
+ 6491 6485
= 6492 1
+ 2810 6488
+ 700 6485
+ 6495 5871
= 6496 1
+ 3283 6488
+ 3324 5871
= 6499 1
* 1 886
+ 4128 123
+ 6501 6502
* 1047 131
+ 228 6504
= 1 6505
= 6505 1
+ 6501 4128
+ 123 6508
* 5 1047
* 108 1047
+ 6510 6511
+ 228 6512
= 6513 1
+ 123 4128
+ 6501 6515
+ 228 6511
+ 6510 6517
+ 6510 1
= 6518 6519
spec 2015 4128 2016
refl 6516
law 6522
subst 6520 6515 6502 6521 6523
+ 228 6519
+ 6510 1988
= 6525 6526
spec 1995 6501 1996
spec 6527 4128 6528
subst 6514 6516 6503 6524 6529
= 6505 1988
= 6504 1
* 886 42
* 1047 510
= 6534 1
+ 895 6488
+ 2555 5871
= 6537 1
+ 6501 6488
+ 6510 5871
= 6540 6519
* 1 1047
= 2557 6542
spec 63 886 1156
spec 6543 17 6544
refl 6539
law 6546
subst 6541 6488 4128 6545 6547
+ 1 5871
= 6537 6549
spec 6543 1 6544
refl 6536
law 6552
subst 6550 895 6501 6551 6553
subst 6538 6539 6508 6548 6554
* 1047 8
+ 2555 2557
= 6556 6557
* 1051 8
+ 2615 1062
= 6559 6560
all 6561
spec 71 886 1156
spec 6562 1 6563
spec 6558 17 6564
subst 6535 6536 6508 6555 6565
= 6504 2557
= 109 4138
spec 15 17 1156
spec 6568 1 6569
refl 6475
law 6571
subst 6567 25 42 6570 6572
subst 6532 6533 6508 6566 6573
refl 6476
law 6575
subst 6531 6475 6508 6574 6576
subst 6507 6509 6503 6530 6577
subst 6506 6476 6503 6578 6576
+ 6501 123
+ 6580 4128
+ 6510 228
+ 6582 6511
= 6583 1
+ 6582 1
= 6585 6526
* 17 1051
+ 6587 5
+ 6588 1
+ 6587 8
= 6589 6590
all 6591
spec 23 6501 1156
spec 6592 123 6593
spec 6586 4128 6594
subst 6584 6516 6503 6524 6595
+ 6580 6488
+ 6582 5871
= 6598 6585
refl 6597
law 6600
subst 6599 6488 4128 6545 6601
= 6499 6549
= 3324 1
+ 123 6501
spec 2015 6501 2016
= 3324 1988
refl 3283
law 6608
subst 6607 895 6501 6551 6609
subst 6604 6605 6580 6606 6610
refl 6498
law 6612
subst 6603 3283 6580 6611 6613
subst 6500 6597 6581 6602 6614
subst 6500 6581 6503 6596 6615
subst 6500 6503 6476 6579 6616
= 6496 6549
refl 6494
law 6619
subst 6618 2810 3283 1156 6620
subst 6497 6498 6476 6617 6621
* 5 886
+ 4128 228
+ 6623 6624
= 1 6496
+ 6623 228
+ 6627 4128
* 17 1047
+ 6629 700
+ 6630 6511
= 6631 1
+ 228 4128
+ 6623 6633
+ 700 6511
+ 6629 6635
+ 6629 1
= 6636 6637
spec 3844 4128 3845
refl 6634
law 6640
subst 6638 6633 6624 6639 6641
+ 6630 1
+ 6629 1992
= 6643 6644
* 108 1051
+ 6646 5
+ 6647 1
+ 6646 8
= 6648 6649
all 6650
spec 23 6623 1156
spec 6651 228 6652
spec 6645 4128 6653
subst 6632 6634 6625 6642 6654
+ 6627 6488
+ 6630 5871
= 6657 6643
refl 6656
law 6659
subst 6658 6488 4128 6545 6660
= 6495 1
+ 228 6623
spec 3844 6623 3845
= 6495 1992
spec 6543 5 6544
refl 2810
law 6667
subst 6665 2510 6623 6666 6668
subst 6662 6663 6627 6664 6669
subst 6618 2810 6627 6670 6620
subst 6497 6656 6628 6661 6671
subst 6497 6628 6625 6655 6672
subst 6626 6494 6625 6673 6620
+ 6624 6623
+ 6511 700
+ 6676 6629
= 6677 1
+ 4128 6627
+ 6511 6637
+ 6511 1
+ 6629 6681
= 6680 6682
* 123 1051
+ 6684 8
+ 6684 1
+ 5 6686
= 6685 6687
all 6688
spec 34 4128 1156
spec 6689 6623 6690
spec 6683 228 6691
+ 4128 6663
+ 700 6629
+ 6511 6694
= 6695 6681
refl 6693
law 6697
subst 6696 6663 6627 6664 6698
+ 6676 1
+ 6511 1992
= 6700 6701
+ 6684 5
+ 6703 1
= 6704 6685
all 6705
spec 23 4128 1156
spec 6706 228 6707
spec 6702 6623 6708
subst 6678 6693 6679 6699 6709
subst 6678 6679 6625 6692 6710
+ 6624 2510
+ 6676 6485
= 6713 6700
refl 6712
law 6715
subst 6714 2510 6623 6666 6716
+ 1 6485
= 6492 6718
= 6491 1
= 6491 1992
refl 6489
law 6722
subst 6721 6488 4128 6545 6723
subst 6720 6633 6624 6639 6724
refl 6490
law 6726
subst 6719 6489 6624 6725 6727
subst 6493 6712 6675 6717 6728
subst 6493 6675 6625 6711 6729
subst 6493 6625 6494 6674 6730
subst 6493 6494 6476 6622 6731
= 6486 6718
refl 6482
law 6734
subst 6733 6481 6489 1156 6735
subst 6487 6490 6476 6732 6736
+ 4175 700
+ 6623 6738
= 1 6486
+ 6738 6623
* 123 1047
+ 6742 886
+ 6743 6629
= 6744 1
+ 6623 700
+ 4175 6746
+ 6742 6637
+ 6742 1
+ 6629 6749
= 6748 6750
* 228 1051
+ 6752 8
+ 6752 1
+ 5 6754
= 6753 6755
all 6756
spec 34 4175 1156
spec 6757 6623 6758
spec 6751 700 6759
+ 700 6623
+ 4175 6761
+ 886 6629
+ 6742 6763
= 6764 6749
spec 2125 6623 2126
refl 6762
law 6767
subst 6765 6761 6746 6766 6768
+ 6743 1
+ 6742 2124
= 6770 6771
+ 6752 5
+ 6773 1
= 6774 6753
all 6775
spec 23 4175 1156
spec 6776 700 6777
spec 6772 6623 6778
subst 6745 6762 6747 6769 6779
subst 6745 6747 6739 6760 6780
+ 6738 2510
+ 6743 6485
= 6783 6770
refl 6782
law 6785
subst 6784 2510 6623 6666 6786
= 6484 1
+ 700 4175
spec 2125 4175 2126
= 6484 2124
spec 6543 108 6544
refl 6481
law 6793
subst 6791 6480 4175 6792 6794
subst 6788 6789 6738 6790 6795
subst 6733 6481 6738 6796 6735
subst 6487 6782 6741 6787 6797
subst 6487 6741 6739 6781 6798
subst 6740 6482 6739 6799 6735
+ 6623 4175
+ 700 6801
+ 6629 6742
+ 886 6803
= 6804 1
+ 6623 6789
+ 886 6742
+ 6629 6807
= 6808 6637
refl 6806
law 6810
subst 6809 6789 6738 6790 6811
+ 886 6637
+ 6629 2124
= 6813 6814
+ 1047 8
+ 1047 1
+ 5 6817
= 6816 6818
all 6819
spec 34 700 1156
spec 6820 6623 6821
spec 6815 4175 6822
subst 6805 6806 6739 6812 6823
= 6467 2124
= 6466 1
* 886 510
* 1047 425
= 6828 1
+ 2510 6480
+ 6485 6483
= 6831 1
+ 6623 6480
+ 6629 6483
= 6834 6637
refl 6833
law 6836
subst 6835 6480 4175 6792 6837
+ 1 6483
= 6831 6839
refl 6830
law 6841
subst 6840 2510 6623 6666 6842
subst 6832 6833 6801 6838 6843
* 1047 25
+ 6485 2557
= 6845 6846
spec 6562 5 6563
spec 6847 108 6848
subst 6829 6830 6801 6844 6849
= 6466 2557
refl 6473
law 6852
subst 6851 131 510 1558 6853
subst 6826 6827 6801 6850 6854
refl 6474
law 6856
subst 6825 6473 6801 6855 6857
subst 6479 6802 6739 6824 6858
subst 6479 6739 6482 6800 6859
subst 6479 6482 6476 6737 6860
mp 6477 6478 6861
intro 6862
mp 6471 6472 6863
intro 6864
mp 6465 1156 6865
intro 6866
gen 6867
mp 6446 1156 6868
intro 6869
dne 6870
mp 6457 1156 6871
intro 6872
gen 6873
mp 6449 1156 6874
intro 6875
dne 6876
mp 4747 1156 6877
intro 6878
gen 6879
mp 442 1156 6880
intro 6881
dne 6882
mp 5439 1156 6883
intro 6884
gen 6885
mp 445 1156 6886
intro 6887
dne 6888
intro 6889
intro 6890
gen 6891
gen 6892
gen 6893
gen 6894
mp 547 6443 6895
intro 6896
= 8 108
imp 6898 80
all 6899
imp 6900 80
imp 6901 272
imp 117 6902
spec 210 5 1156
spec 6903 1 6904
= 250 4525
imp 6906 80
all 6907
imp 6908 80
imp 6909 117
imp 541 6910
= 165 4554
imp 6912 80
all 6913
imp 6914 80
imp 6915 104
imp 5088 6916
all 6917
spec 518 17 1156
spec 6918 5 6919
spec 6911 1 6920
mp 461 6921 1156
= 109 510
imp 6923 80
all 6924
imp 6925 80
= 124 5
imp 6927 80
all 6928
imp 6929 80
imp 6930 4397
imp 734 6931
spec 4410 17 4411
spec 6932 42 6933
mp 294 6934 1156
spec 6924 1 1156
mp 1579 6936 6570
intro 6937
mp 6926 6935 6938
mp 514 6922 6939
mp 104 6905 6940
= 7 428
imp 6942 80
all 6943
imp 6944 80
= 165 4525
imp 6946 80
all 6947
imp 6948 80
imp 6949 104
imp 534 6950
spec 6918 1 6919
spec 6951 5 6952
+ 123 429
= 3100 6954
imp 6955 80
all 6956
imp 6957 80
imp 6958 80
all 6959
imp 6960 80
imp 541 6961
= 5053 5432
imp 6963 80
all 6964
imp 6965 80
imp 6966 80
all 6967
imp 6968 80
imp 5088 6969
all 6970
spec 473 17 1156
spec 6971 5 6972
spec 6962 1 6973
mp 461 6974 1156
mp 470 6953 6975
= 109 428
imp 6977 80
all 6978
imp 6979 80
imp 6930 182
imp 753 6981
imp 104 4397
imp 364 6983
all 6984
spec 121 189 1156
spec 6985 17 6986
spec 6982 3615 6987
mp 313 6988 1156
= 18 3615
spec 6978 5 1156
spec 6568 5 6569
mp 6990 6991 6992
intro 6993
mp 6980 6989 6994
mp 6945 6976 6995
mp 200 6941 6996
intro 6997
intro 6998
intro 6999
gen 7000
gen 7001
gen 7002
mp 525 6897 7003
intro 7004
= 165 17
imp 7006 80
all 7007
imp 7008 80
spec 177 5 1156
+ 510 1
= 7011 17
imp 7012 80
all 7013
imp 7014 80
= 250 425
imp 7016 80
all 7017
imp 7018 80
= 1546 5
imp 7020 80
all 7021
imp 7022 80
imp 7023 4397
imp 7019 7024
spec 4410 42 4411
spec 7025 5 7026
mp 514 7027 1156
imp 182 7023
imp 534 7029
+ 4999 1
= 7031 5
imp 7032 80
all 7033
imp 7034 80
imp 182 7035
imp 5088 7036
all 7037
spec 508 17 1156
spec 7038 1 7039
spec 7030 5 7040
mp 470 7041 6975
imp 117 80
imp 7043 313
spec 224 5 1156
spec 7044 1 7045
mp 196 7046 1156
mp 222 7042 7047
mp 7015 7028 7048
mp 7009 7010 7049
intro 7050
dne 7051
intro 7052
intro 7053
gen 7054
gen 7055
gen 7056
mp 519 7005 7057
intro 7058
= 25 164
imp 7060 80
all 7061
imp 7062 80
= 109 249
imp 7064 80
all 7065
imp 7066 80
imp 4397 117
imp 7067 7068
= 124 17
imp 7070 80
all 7071
imp 7072 80
imp 104 6930
imp 7073 7074
all 7075
spec 121 5 1156
spec 7076 6 7077
spec 7069 1 7078
spec 98 5 1156
mp 7063 7079 7080
mp 182 7081 1156
= 4090 17
imp 7083 80
all 7084
imp 7085 80
= 155 17
imp 7087 80
all 7088
imp 7089 80
= 4090 131
imp 7091 80
all 7092
imp 7093 80
= 4535 129
imp 7095 80
all 7096
imp 7097 80
= 130 5
imp 7099 80
all 7100
imp 7101 80
= 4535 5
imp 7103 80
all 7104
imp 7105 80
imp 7102 7106
imp 7098 7107
= 2287 17
imp 7109 80
all 7110
imp 7111 80
= 2287 5
imp 7113 80
all 7114
imp 7115 80
imp 104 7116
imp 7112 7117
all 7118
spec 121 428 1156
spec 7119 25 7120
spec 7108 5 7121
= 109 108
imp 7123 80
all 7124
imp 7125 80
= 124 123
imp 7127 80
all 7128
imp 7129 80
= 1988 5
imp 7131 80
all 7132
imp 7133 80
= 4535 1958
imp 7135 80
all 7136
imp 7137 80
imp 7134 7138
imp 7130 7139
= 1988 228
imp 7141 80
all 7142
imp 7143 80
+ 767 1
= 7145 2134
imp 7146 80
all 7147
imp 7148 80
imp 104 7149
imp 7144 7150
all 7151
= 1992 108
imp 7153 80
all 7154
imp 7155 80
+ 2327 1
= 7157 131
imp 7158 80
all 7159
imp 7160 80
imp 104 7161
imp 7156 7162
all 7163
all 7164
spec 140 17 1156
spec 7165 17 7166
spec 7152 108 7167
spec 7140 1 7168
spec 88 17 1156
mp 7126 7169 7170
= 429 5
imp 7172 80
all 7173
imp 7174 80
imp 188 7134
imp 7175 7176
spec 383 108 1156
spec 7177 1 7178
+ 129 429
= 438 7180
imp 7181 80
all 7182
imp 7183 80
imp 7184 80
all 7185
imp 7186 80
imp 7187 3363
imp 3363 7187
imp 7189 80
imp 7188 7190
+ 767 703
= 702 7192
imp 7193 80
all 7194
imp 7195 80
imp 7196 80
all 7197
imp 7198 80
imp 7199 7175
imp 7175 7199
imp 7201 80
imp 7200 7202
imp 7203 80
+ 483 895
= 5256 7205
imp 7206 80
all 7207
imp 7208 80
imp 7209 80
all 7210
imp 7211 80
= 703 5
imp 7213 80
all 7214
imp 7215 80
imp 7212 7216
imp 7216 7212
imp 7218 80
imp 7217 7219
imp 7220 80
all 7221
spec 498 108 1156
spec 7222 17 7223
spec 7204 1 7224
mp 7188 1156 1156
intro 7226
intro 7227
mp 7191 7225 7228
intro 7229
dne 7230
refl 25
law 7232
subst 1026 25 5 1156 7233
subst 5122 5 25 7234 1156
mp 7187 7231 7235
mp 3363 7179 7236
mp 188 7237 1156
mp 6930 7171 7238
mp 7094 7122 7239
= 131 1
imp 7241 7102
spec 106 25 1156
spec 7242 5 7243
mp 101 7244 1156
mp 7090 7240 7245
intro 7246
imp 4407 5844
spec 185 17 1156
spec 7248 5 7249
mp 364 7250 1156
= 5485 1
= 5485 109
refl 1587
law 7254
subst 7253 0 1 3597 7255
subst 7252 25 5 1156 7256
= 1 5485
subst 7258 1587 17 5476 7255
subst 4446 1587 5 7257 7259
mp 37 7251 7260
intro 7261
mp 188 7247 7262
mp 7086 1156 7263
intro 7264
gen 7265
mp 103 7082 7266
intro 7267
dne 7268
intro 7269
intro 7270
gen 7271
gen 7272
gen 7273
mp 509 7059 7274
intro 7275
imp 3370 3363
spec 423 17 1156
spec 7277 1 7278
+ 483 265
+ 5485 453
= 7280 7281
imp 7282 80
all 7283
imp 7284 80
imp 7285 80
all 7286
imp 7287 80
+ 428 426
+ 1587 429
= 7289 7290
imp 7291 80
all 7292
imp 7293 80
imp 7294 80
all 7295
imp 7296 80
= 526 3200
imp 7298 80
all 7299
imp 7300 80
imp 7301 80
all 7302
imp 7303 80
imp 7297 7304
+ 425 701
+ 428 703
= 7306 7307
imp 7308 80
all 7309
imp 7310 80
imp 7311 80
all 7312
imp 7313 80
= 4061 5432
imp 7315 80
all 7316
imp 7317 80
imp 7318 80
all 7319
imp 7320 80
imp 7314 7321
all 7322
+ 425 2510
= 7324 5019
imp 7325 80
all 7326
imp 7327 80
imp 7328 80
all 7329
imp 7330 80
= 5089 5010
imp 7332 80
all 7333
imp 7334 80
imp 7335 80
all 7336
imp 7337 80
imp 7331 7338
all 7339
all 7340
spec 450 17 1156
spec 7341 1 7342
spec 7323 0 7343
spec 7305 5 7344
+ 830 426
= 7346 527
imp 7347 80
all 7348
imp 7349 80
imp 7350 80
all 7351
imp 7352 80
= 1 1587
refl 1585
law 7355
subst 7354 1585 5 1591 7356
spec 6962 8 6973
mp 491 7358 1156
subst 6961 8 8 3620 7359
subst 7353 5 1585 7357 7360
mp 7288 7345 7361
mp 3088 7279 7362
intro 7363
mp 492 1156 7364
= 7280 463
imp 7366 80
all 7367
imp 7368 80
imp 7369 80
all 7370
imp 7371 80
+ 830 429
= 3100 7373
imp 7374 80
all 7375
imp 7376 80
imp 7377 80
all 7378
imp 7379 80
imp 7353 7380
spec 6971 8 6972
spec 7381 5 7382
+ 123 0
+ 7384 429
= 3100 7385
imp 7386 80
all 7387
imp 7388 80
imp 7389 80
all 7390
imp 7391 80
imp 7304 7297
imp 7321 7314
all 7394
imp 7338 7331
all 7396
all 7397
spec 478 17 1156
spec 7398 1 7399
spec 7395 0 7400
spec 7393 5 7401
spec 3371 1 3372
mp 402 7403 1156
mp 3088 7402 7404
subst 7392 8 8 3620 7405
subst 7353 1585 5 1591 7406
mp 7372 7383 7407
intro 7408
mp 493 7365 7409
intro 7410
gen 7411
gen 7412
gen 7413
mp 499 7276 7414
intro 7415
= 452 3081
imp 7417 80
all 7418
imp 7419 80
imp 7420 80
all 7421
imp 7422 80
+ 17 5593
= 7424 414
imp 7425 80
all 7426
imp 7427 80
spec 7421 0 1156
+ 0 67
= 5536 7430
spec 7426 1 1156
= 7424 1
= 144 1
+ 0 144
= 1 7435
= 7435 1
+ 0 5657
spec 3 5657 1156
= 7435 2
refl 7430
law 7441
subst 7440 67 5657 5664 7442
subst 7437 7438 5657 7439 7443
subst 7436 7430 5657 7444 7442
subst 7434 5657 7430 7445 5664
= 1 144
refl 67
law 7448
subst 7447 67 5 1156 7449
subst 272 67 7430 7446 7450
= 7424 25
refl 5536
law 7453
subst 7452 3450 0 5599 7454
subst 7433 1585 5 1591 7455
subst 7433 5 7430 7451 7456
mp 7431 7432 7457
intro 7458
mp 7428 7429 7459
intro 7460
mp 7423 1156 7461
intro 7462
gen 7463
mp 379 1156 7464
intro 7465
dne 7466
intro 7467
gen 7468
gen 7469
mp 482 7416 7470
intro 7471
+ 845 701
+ 3837 703
= 7473 7474
imp 7475 80
all 7476
imp 7477 80
imp 7478 80
all 7479
imp 7480 80
+ 1982 2510
+ 1080 895
= 7482 7483
imp 7484 80
all 7485
imp 7486 80
imp 7487 80
all 7488
imp 7489 80
= 4216 7474
imp 7491 80
all 7492
imp 7493 80
spec 7488 5 1156
spec 7492 1 1156
= 4216 1
+ 17 438
+ 108 4057
= 7499 1
+ 17 439
+ 108 4061
= 7502 1
= 1 4097
= 4097 1
subst 7505 4069 4065 4096 4105
subst 7504 430 4065 7506 4104
= 7502 109
refl 7501
law 7509
subst 7508 439 4073 4145 7510
subst 7503 4074 4065 4080 7511
subst 7503 4065 430 7507 7512
= 7499 109
refl 7498
law 7515
subst 7514 438 439 1156 7516
subst 7500 7501 430 7513 7517
= 1 7499
subst 7514 438 4159 4193 7516
subst 7500 4200 4157 4205 7520
subst 7519 7498 4157 7521 7516
subst 7497 4197 4157 4215 4220
subst 7497 4157 7498 7522 7523
subst 7497 7498 430 7518 7524
mp 431 7496 7525
intro 7526
mp 7494 7495 7527
intro 7528
mp 7490 1156 7529
intro 7530
gen 7531
mp 442 1156 7532
intro 7533
dne 7534
mp 7481 1156 7535
intro 7536
gen 7537
mp 445 1156 7538
intro 7539
dne 7540
intro 7541
gen 7542
gen 7543
gen 7544
gen 7545
mp 479 7472 7546
intro 7547
= 526 6954
imp 7549 80
all 7550
imp 7551 80
imp 7552 80
all 7553
imp 7554 80
= 4061 5123
imp 7556 80
all 7557
imp 7558 80
imp 7559 80
all 7560
imp 7561 80
spec 7560 1 1156
= 454 452
spec 7550 5 1156
+ 123 5619
= 1 7566
refl 452
law 7568
subst 7567 452 454 1156 7569
mp 7564 7565 7570
intro 7571
mp 7552 7563 7572
intro 7573
mp 7562 1156 7574
intro 7575
gen 7576
mp 457 1156 7577
intro 7578
dne 7579
mp 7555 1156 7580
intro 7581
gen 7582
mp 460 1156 7583
intro 7584
dne 7585
intro 7586
gen 7587
gen 7588
gen 7589
mp 474 7548 7590
intro 7591
= 4057 704
imp 7593 80
all 7594
imp 7595 80
spec 2743 5 1156
spec 7594 1 1156
= 7498 7501
+ 1 4057
+ 1 4061
= 7600 7601
= 4057 4061
imp 7602 7603
+ 1 6481
= 7605 13
= 6481 5
imp 7606 7607
all 7608
spec 46 438 1156
spec 7609 439 7610
spec 7604 17 7611
= 1 7502
subst 7613 7501 4065 7512 7510
subst 7505 4065 7501 7614 7506
subst 7497 430 7501 7615 1156
= 1 4216
subst 7617 427 4157 7523 4219
subst 7500 4157 427 7618 7521
subst 7500 427 7501 7616 7619
mp 7599 7612 7620
mp 440 7598 7621
intro 7622
mp 7596 7597 7623
intro 7624
mp 2745 1156 7625
intro 7626
gen 7627
mp 433 1156 7628
intro 7629
dne 7630
mp 711 1156 7631
intro 7632
gen 7633
mp 436 1156 7634
intro 7635
dne 7636
intro 7637
gen 7638
gen 7639
gen 7640
gen 7641
mp 451 7592 7642
intro 7643
= 453 108
imp 7645 80
all 7646
imp 7647 80
+ 108 142
= 453 7649
imp 7650 80
all 7651
imp 7652 80
= 453 142
imp 7654 80
all 7655
imp 7656 80
= 429 1958
imp 7658 80
all 7659
imp 7660 80
= 429 123
imp 7662 80
all 7663
imp 7664 80
imp 7661 7665
imp 7175 7666
= 703 18
imp 7668 80
all 7669
imp 7670 80
= 703 17
imp 7672 80
all 7673
imp 7674 80
imp 7671 7675
imp 7216 7676
all 7677
spec 411 108 1156
spec 7678 17 7679
spec 7667 144 7680
= 144 144
spec 7655 5 1156
refl 144
law 7684
mp 7682 7683 7685
intro 7686
mp 7657 7681 7687
= 295 413
spec 7651 1 1156
= 265 1
= 1 7649
refl 413
law 7693
subst 7692 413 414 1156 7694
+ 0 265
= 1 7696
= 7696 1
+ 0 5661
spec 3 5661 1156
= 7696 2
* 1 123
= 453 7702
spec 63 108 1156
spec 7703 1 7704
refl 414
law 7706
subst 7701 295 5661 7705 7707
subst 7698 7699 5661 7700 7708
subst 7697 414 5661 7709 7707
subst 7691 5661 414 7710 7705
subst 7691 414 413 7695 7711
mp 7689 7690 7712
intro 7713
mp 7653 7688 7714
mp 7648 1156 7715
intro 7716
gen 7717
mp 417 1156 7718
intro 7719
dne 7720
mp 394 1156 7721
intro 7722
gen 7723
mp 420 1156 7724
intro 7725
dne 7726
intro 7727
gen 7728
gen 7729
mp 424 7644 7730
intro 7731
= 295 3615
imp 7733 80
all 7734
imp 7735 80
= 453 17
imp 7737 80
all 7738
imp 7739 80
= 453 18
imp 7741 80
all 7742
imp 7743 80
imp 7744 3363
imp 7740 7745
= 429 17
imp 7747 80
all 7748
imp 7749 80
= 429 18
imp 7751 80
all 7752
imp 7753 80
imp 7754 7175
imp 7750 7755
all 7756
spec 406 17 1156
spec 7757 1 7758
spec 7746 5 7759
mp 402 7760 1156
subst 3363 8 13 3618 1156
mp 7736 7761 7762
intro 7763
intro 7764
gen 7765
gen 7766
gen 7767
mp 412 7732 7768
intro 7769
= 453 483
imp 7771 80
all 7772
= 429 108
imp 7774 80
all 7775
imp 7776 80
+ 830 1
= 7778 123
imp 7779 80
all 7780
imp 7781 80
spec 83 123 1156
subst 7216 0 17 6084 7783
intro 7784
= 109 0
imp 7786 80
all 7787
imp 7788 80
spec 389 17 1156
+ 0 123
= 4090 7791
imp 7792 80
all 7793
imp 7794 80
= 2005 1613
imp 7796 80
all 7797
imp 7798 80
= 124 0
imp 7800 80
all 7801
imp 7802 80
imp 7799 7803
= 2135 18
imp 7805 80
all 7806
imp 7807 80
= 1988 17
imp 7809 80
all 7810
imp 7811 80
imp 7808 7812
all 7813
spec 162 17 1156
spec 7814 0 7815
spec 7804 108 7816
= 7778 7791
imp 7818 80
all 7819
imp 7820 80
= 4090 830
imp 7822 80
all 7823
imp 7824 80
= 4535 747
imp 7826 80
all 7827
imp 7828 80
+ 747 1
= 7830 5
imp 7831 80
all 7832
imp 7833 80
imp 7834 7106
imp 7829 7835
+ 0 108
spec 7119 483 7120
spec 7836 7837 7838
= 428 483
= 3837 1
imp 7841 7106
spec 106 428 1156
spec 7842 483 7843
= 1 830
refl 483
law 7846
subst 7845 483 428 4108 7847
mp 7840 7844 7848
mp 7825 7839 7849
= 124 7791
imp 7851 80
all 7852
imp 7853 80
= 7830 228
imp 7855 80
all 7856
imp 7857 80
imp 7134 7834
imp 7858 7859
+ 755 1
= 7861 17
imp 7862 80
all 7863
imp 7864 80
= 7861 5
imp 7866 80
all 7867
imp 7868 80
imp 104 7869
imp 7865 7870
all 7871
spec 121 483 1156
spec 7872 108 7873
spec 7860 7837 7874
mp 7782 7875 1156
= 108 7837
imp 5354 7134
spec 106 108 1156
spec 7878 7837 7879
= 1 7791
spec 3 108 1156
refl 7837
law 7883
subst 7881 7837 108 7882 7884
mp 7877 7880 7885
mp 7854 7876 7886
mp 7821 7850 7887
mp 7795 7817 7888
mp 7789 7790 7889
mp 284 7785 7890
intro 7891
= 5818 123
imp 7893 80
all 7894
imp 7895 80
= 7778 426
imp 7897 80
all 7898
imp 7899 80
= 7830 4047
imp 7901 80
all 7902
imp 7903 80
+ 4047 1
= 7905 5
imp 7906 80
all 7907
imp 7908 80
imp 7909 7834
imp 7904 7910
spec 7872 453 7873
spec 7911 108 7912
= 483 453
= 830 1
imp 7915 7834
spec 106 483 1156
spec 7916 453 7917
= 1 426
refl 453
law 7920
subst 7919 453 483 1156 7921
mp 7914 7918 7922
mp 7900 7913 7923
= 5620 123
imp 7925 80
all 7926
imp 7927 80
= 5818 5619
imp 7929 80
all 7930
imp 7931 80
* 700 108
= 7905 7933
imp 7934 80
all 7935
imp 7936 80
+ 7933 1
= 7938 5
imp 7939 80
all 7940
imp 7941 80
imp 7942 7909
imp 7937 7943
+ 6480 1
= 7945 17
imp 7946 80
all 7947
imp 7948 80
= 7945 5
imp 7950 80
all 7951
imp 7952 80
imp 104 7953
imp 7949 7954
all 7955
spec 121 453 1156
spec 7956 265 7957
spec 7944 108 7958
= 1992 700
imp 7960 80
all 7961
imp 7962 80
= 7905 701
imp 7964 80
all 7965
imp 7966 80
imp 104 7967
imp 7963 7968
= 2124 886
imp 7970 80
all 7971
imp 7972 80
+ 6488 1
= 7974 2510
imp 7975 80
all 7976
imp 7977 80
imp 104 7978
imp 7973 7979
all 7980
= 6817 108
imp 7982 80
all 7983
imp 7984 80
+ 6485 1
= 7986 144
imp 7987 80
all 7988
imp 7989 80
imp 104 7990
imp 7985 7991
all 7992
all 7993
spec 153 123 1156
spec 7994 123 7995
spec 7981 1 7996
spec 7969 5 7997
spec 88 123 1156
mp 7144 7998 7999
imp 7043 6901
spec 202 5 1156
spec 8001 1 8002
mp 196 8003 1156
mp 200 8000 8004
mp 7932 7959 8005
= 265 108
= 5619 1
imp 8008 7942
spec 106 265 1156
spec 8009 108 8010
mp 8007 8011 1156
mp 7928 8006 8012
mp 7896 7924 8013
mp 7782 7892 8014
mp 7777 1156 8015
intro 8016
= 703 123
imp 8018 80
all 8019
imp 8020 80
spec 8019 1 1156
= 6954 830
= 4106 1539
= 701 123
imp 8024 8025
+ 1 6488
= 8027 13
= 6488 5
imp 8028 8029
all 8030
spec 46 429 1156
spec 8031 108 8032
spec 8026 123 8033
= 702 1
+ 5619 429
+ 7933 701
= 8037 1
* 228 25
* 700 131
= 8040 1
= 8040 703
refl 8039
law 8043
subst 8042 25 5 1156 8044
subst 8041 426 830 1156 8045
= 1 8040
* 700 109
+ 7933 703
= 8048 8049
* 886 8
+ 2510 895
= 8051 8052
all 8053
spec 71 228 1156
spec 8054 17 8055
spec 8050 1 8056
subst 8047 8039 8036 8057 8044
subst 8038 8039 830 8046 8058
= 702 4106
= 1 7933
refl 5619
law 8062
subst 8061 5619 123 1156 8063
refl 6954
law 8065
subst 8060 123 5619 8064 8066
subst 8035 8036 830 8059 8067
mp 8023 8034 8068
mp 7774 8022 8069
intro 8070
mp 8021 1156 8071
intro 8072
gen 8073
mp 103 1156 8074
intro 8075
dne 8076
mp 7777 1156 8077
intro 8078
mp 196 8017 8079
intro 8080
dne 8081
mp 7777 1156 8082
intro 8083
gen 8084
mp 7773 1156 8085
intro 8086
dne 8087
mp 7740 1156 8088
intro 8089
gen 8090
mp 393 1156 8091
intro 8092
dne 8093
intro 8094
intro 8095
gen 8096
gen 8097
gen 8098
mp 407 7770 8099
intro 8100
spec 210 1 1156
spec 209 0 8102
mp 388 8103 1156
mp 93 8104 3492
intro 8105
gen 8106
mp 390 8101 8107
intro 8108
= 5556 17
imp 8110 80
all 8111
imp 8112 80
= 109 144
imp 8114 80
all 8115
imp 8116 80
= 124 142
imp 8118 80
all 8119
imp 8120 80
= 143 5
imp 8122 80
all 8123
imp 8124 80
imp 8125 6930
imp 8121 8126
imp 104 7134
imp 7812 8128
all 8129
spec 121 17 1156
spec 8130 67 8131
spec 8127 5 8132
= 124 265
imp 8134 80
all 8135
imp 8136 80
imp 216 8137
spec 375 17 1156
spec 8138 1 8139
mp 216 8140 3497
mp 8117 8133 8141
imp 7434 8125
spec 106 67 1156
spec 8143 5 8144
mp 377 8145 1156
mp 8113 8142 8146
intro 8147
= 144 295
subst 8149 1 0 1156 7449
subst 7434 3450 0 5599 8150
subst 272 67 0 8151 7450
mp 342 1156 8152
intro 8153
mp 188 8148 8154
mp 113 1156 8155
intro 8156
gen 8157
mp 379 1156 8158
intro 8159
dne 8160
intro 8161
intro 8162
gen 8163
gen 8164
mp 384 8109 8165
intro 8166
* 17 51
+ 8168 1
= 8169 66
imp 8170 80
all 8171
imp 8172 80
= 25 8168
imp 8174 80
all 8175
imp 8176 80
* 108 51
= 109 8178
imp 8179 80
all 8180
imp 8181 80
+ 8178 1
= 8183 5
imp 8184 80
all 8185
imp 8186 80
imp 8187 117
imp 8182 8188
* 5 51
spec 7076 8190 7077
spec 8189 56 8191
= 5 8190
imp 272 117
spec 106 5 1156
spec 8194 8190 8195
= 1 8168
spec 53 5 1156
refl 8190
law 8199
subst 8197 8190 5 8198 8200
mp 8193 8196 8201
mp 8177 8192 8202
= 25 17
imp 8204 80
all 8205
imp 8206 80
= 8183 144
imp 8208 80
all 8209
imp 8210 80
imp 216 8211
imp 7126 8212
= 143 265
imp 8214 80
all 8215
imp 8216 80
imp 104 8217
imp 7130 8218
all 8219
= 1988 108
imp 8221 80
all 8222
imp 8223 80
= 5620 144
imp 8225 80
all 8226
imp 8227 80
imp 104 8228
imp 8224 8229
all 8230
all 8231
spec 153 5 1156
spec 8232 5 8233
spec 8220 51 8234
spec 8213 1 8235
spec 88 5 1156
mp 8207 8236 8237
mp 216 8238 1156
mp 8173 8203 8239
intro 8240
gen 8241
gen 8242
mp 376 8167 8243
intro 8244
= 17 17
imp 342 8246
+ 67 108
= 8248 108
imp 8249 80
all 8250
imp 8251 80
imp 8252 80
imp 364 8253
imp 8254 80
imp 348 8255
imp 8256 80
imp 8247 8257
imp 8258 80
imp 5947 80
imp 3513 100
imp 8260 8261
all 8262
imp 284 3215
= 296 700
imp 8265 80
all 8266
imp 8267 80
imp 8268 80
imp 294 8269
imp 8270 80
imp 290 8271
imp 8272 80
imp 8264 8273
imp 8274 80
imp 284 2477
= 314 700
imp 8277 80
all 8278
imp 8279 80
imp 8280 80
imp 313 8281
imp 8282 80
imp 290 8283
imp 8284 80
imp 8276 8285
imp 8286 80
imp 8287 100
imp 8275 8288
all 8289
all 8290
spec 330 17 1156
spec 8291 5 8292
spec 8263 1 8293
spec 327 17 8294
mp 360 8295 1156
+ 3446 17
= 8297 17
imp 8298 80
imp 364 8299
imp 8300 80
+ 3450 1
= 8302 108
imp 8303 80
imp 313 8304
imp 8305 80
imp 8306 325
imp 5560 3513
all 8308
imp 5573 8287
all 8310
all 8311
spec 340 17 1156
spec 8312 5 8313
spec 8309 0 8314
spec 8307 17 8315
mp 364 1156 1156
+ 3450 108
= 8318 1
+ 0 17
spec 3 17 1156
= 8318 4138
refl 8297
law 8323
subst 8322 3446 0 3459 8324
subst 8319 8320 17 8321 8325
mp 8298 8317 8326
intro 8327
mp 8301 8316 8328
mp 8259 8296 8329
intro 8330
intro 8331
gen 8332
gen 8333
gen 8334
mp 369 8245 8335
intro 8336
mp 309 1156 6088
mp 313 1156 6079
spec 316 5 1156
mp 335 1156 5742
intro 8341
dne 8342
mp 333 8340 8343
intro 8344
mp 318 8339 8345
intro 8346
intro 8347
mp 322 8338 8348
intro 8349
intro 8350
gen 8351
gen 8352
gen 8353
gen 8354
mp 341 8337 8355
intro 8356
imp 734 298
imp 8358 80
imp 5372 80
imp 100 8360
= 227 228
imp 8362 80
all 8363
imp 8364 80
+ 265 108
= 8366 228
imp 8367 80
imp 8365 8368
imp 8369 80
+ 5619 123
= 8371 700
imp 8372 80
imp 829 8373
imp 8374 80
imp 5354 80
imp 37 8376
imp 8377 80
imp 5822 8378
imp 8375 8379
= 4465 886
imp 8381 80
all 8382
imp 8383 80
+ 7933 228
= 8385 886
imp 8386 80
imp 8384 8387
imp 8388 80
= 228 1
imp 8390 80
imp 271 8391
imp 8392 80
imp 5842 8393
imp 8389 8394
all 8395
* 886 123
+ 8397 17
= 8398 1047
imp 8399 80
imp 3648 8400
imp 8401 80
imp 5859 5825
imp 8402 8403
all 8404
all 8405
spec 5886 5 5902
spec 8406 108 8407
spec 8396 1 8408
spec 8380 17 8409
mp 8370 8410 1156
mp 5800 8411 1156
mp 5372 1156 1156
intro 8413
intro 8414
mp 8361 8412 8415
intro 8416
dne 8417
intro 8418
mp 5800 8419 5919
mp 5372 1156 8420
intro 8421
gen 8422
mp 5794 1156 8423
intro 8424
dne 8425
intro 8426
mp 5795 8427 5933
intro 8428
mp 753 8429 5941
intro 8430
= 0 108
imp 8432 80
= 2 123
imp 8434 80
all 8435
imp 8436 80
spec 3489 108 3490
spec 93 108 1156
mp 8437 8438 8439
subst 187 0 108 1156 3442
mp 724 1156 8441
intro 8442
mp 8433 8440 8443
mp 730 5953 8444
mp 5798 8431 8445
intro 8446
mp 734 1156 1156
mp 297 8448 1156
intro 8449
mp 8359 8447 8450
mp 37 1156 8451
intro 8452
gen 8453
mp 299 1156 8454
intro 8455
dne 8456
intro 8457
mp 300 1156 1156
intro 8459
intro 8460
mp 302 1156 8461
intro 8462
dne 8463
mp 300 8458 8464
intro 8465
mp 294 1156 1156
intro 8467
intro 8468
mp 302 1156 8469
intro 8470
dne 8471
mp 294 8466 8472
intro 8473
mp 304 1156 1156
intro 8475
intro 8476
mp 306 1156 8477
intro 8478
dne 8479
mp 290 8480 5736
mp 303 8474 8481
mp 100 1156 8482
intro 8483
subst 792 1 108 5756 3596
mp 286 1156 1156
intro 8486
intro 8487
mp 306 1156 8488
intro 8489
dne 8490
mp 284 8491 1156
subst 272 108 1 8485 8492
mp 100 1156 8493
intro 8494
mp 5694 8484 8495
intro 8496
dne 8497
intro 8498
intro 8499
gen 8500
gen 8501
gen 8502
gen 8503
mp 331 8357 8504
intro 8505
= 228 189
imp 8507 80
all 8508
spec 217 123 1156
= 212 249
imp 8511 80
all 8512
imp 8513 80
imp 4407 216
imp 6360 8515
spec 6065 164 6066
spec 8516 123 8517
spec 6069 17 6070
mp 5729 8519 5731
mp 8514 8518 8520
intro 5917
intro 8522
mp 259 1156 8523
intro 8524
dne 8525
mp 254 8521 8526
mp 670 8510 8527
= 123 17
imp 271 80
imp 8529 8530
imp 8531 80
= 227 6
imp 8533 80
all 8534
imp 8535 80
* 189 123
+ 8537 108
= 8538 700
imp 8539 80
imp 8536 8540
imp 8541 80
* 189 17
+ 8543 5
= 8544 700
imp 8545 80
imp 169 8546
imp 8547 80
= 109 228
imp 8549 80
all 8550
imp 8551 80
= 8 700
imp 8553 80
all 8554
imp 8555 80
imp 8556 8390
imp 4393 8557
spec 210 123 1156
spec 8558 17 8559
= 250 164
imp 8561 80
all 8562
imp 8563 80
* 6 108
+ 8565 17
= 8566 886
+ 55 123
= 8568 886
= 8 123
imp 8570 80
all 8571
imp 8572 80
imp 8569 8573
imp 8567 8574
imp 8564 8575
= 227 249
imp 8577 80
all 8578
imp 8579 80
* 164 5
+ 8581 108
= 8582 1047
+ 6116 228
= 8584 1047
imp 8585 200
imp 8583 8586
imp 8580 8587
all 8588
= 825 226
imp 8590 80
all 8591
imp 8592 80
+ 6133 123
= 8594 1051
+ 557 17
= 8596 1051
imp 8597 200
imp 8595 8598
imp 8593 8599
all 8600
all 8601
= 235 1183
= 238 1183
imp 8604 200
imp 8603 8605
imp 233 8606
all 8607
all 8608
all 8609
= 235 1258
= 238 1258
imp 8612 200
imp 8611 8613
imp 233 8614
all 8615
all 8616
all 8617
all 8618
spec 247 700 1156
spec 8619 1 8620
spec 8610 5 8621
spec 8602 108 8622
spec 8589 17 8623
spec 8576 123 8624
mp 169 8625 1156
mp 8545 8626 1156
mp 8539 8627 1156
mp 8224 8560 8628
= 825 164
imp 8630 80
all 8631
imp 8632 80
* 6 228
+ 8634 123
= 8635 886
+ 55 17
= 8637 886
imp 8638 8556
imp 8636 8639
imp 8633 8640
= 4465 249
imp 8642 80
all 8643
imp 8644 80
+ 8581 228
= 8646 1047
+ 6116 108
= 8648 1047
imp 8649 200
imp 8647 8650
imp 8645 8651
all 8652
= 1057 226
imp 8654 80
all 8655
imp 8656 80
+ 6133 700
= 8658 1051
imp 8659 8598
imp 8657 8660
all 8661
all 8662
spec 8610 108 8621
spec 8663 5 8664
spec 8653 123 8665
spec 8641 17 8666
mp 8536 8667 1156
mp 8539 8668 1156
mp 8545 8669 1156
mp 8552 8629 8670
mp 8529 1156 8671
+ 8537 5
= 8538 8673
= 1539 42
imp 8675 8529
= 2014 13
imp 8677 5843
all 8678
spec 46 108 1156
spec 8679 5 8680
spec 8676 8537 8681
= 8635 1
= 886 1
= 8566 8637
refl 123
law 8686
subst 2477 123 17 8671 8687
refl 8544
law 8689
subst 8685 17 123 8688 8690
= 1 8566
subst 8692 8544 700 1156 8690
subst 8684 8544 8673 8691 8693
subst 8683 700 8673 8694 1156
mp 8674 8682 8695
mp 271 8672 8696
intro 8697
intro 8698
mp 8545 1156 1156
intro 8700
intro 8701
mp 8547 1156 8702
intro 8703
dne 8704
mp 8545 8699 8705
intro 8706
mp 169 1156 1156
intro 8708
intro 8709
mp 8547 1156 8710
intro 8711
dne 8712
mp 169 8707 8713
intro 8714
+ 5661 17
= 8716 886
imp 8717 80
imp 4397 8718
imp 8719 80
subst 8720 228 189 1156 1156
mp 8548 8715 8721
intro 8722
mp 8539 1156 1156
intro 8724
intro 8725
mp 8541 1156 8726
intro 8727
dne 8728
mp 8539 8723 8729
intro 8730
mp 8536 1156 1156
intro 8732
intro 8733
mp 8541 1156 8734
intro 8735
dne 8736
mp 8536 8731 8737
intro 8738
= 825 5
imp 8740 80
all 8741
imp 8742 80
+ 4064 123
= 8744 886
imp 8745 80
imp 8743 8746
imp 8747 80
subst 8748 228 189 1156 1156
mp 8542 8739 8749
mp 8532 1156 8750
intro 8751
gen 8752
mp 8509 8528 8753
intro 8754
dne 8755
intro 8756
intro 8757
gen 8758
gen 8759
gen 8760
gen 8761
gen 8762
gen 8763
mp 283 8506 8764
intro 8765
* 229 17
+ 8767 123
s 8768
+ 8769 1
= 8770 8768
imp 8771 80
all 8772
imp 8773 80
spec 177 235 1156
* 229 5
+ 8776 108
+ 8777 1
= 8778 8768
imp 8779 80
all 8780
imp 8781 80
= 8770 8777
imp 8783 80
all 8784
imp 8785 80
* 4460 108
+ 8787 228
s 8788
+ 8789 1
* 4460 17
+ 8791 123
= 8790 8792
imp 8793 80
all 8794
imp 8795 80
+ 8792 1
= 8797 5
imp 8798 80
all 8799
imp 8800 80
= 8790 5
imp 8802 80
all 8803
imp 8804 80
imp 8801 8805
imp 8796 8806
* 1056 123
+ 8808 700
s 8809
+ 8810 1
= 8811 17
imp 8812 80
all 8813
imp 8814 80
= 8811 5
imp 8816 80
all 8817
imp 8818 80
imp 104 8819
imp 8815 8820
all 8821
s 235
spec 121 8823 1156
spec 8822 238 8824
spec 8807 235 8825
+ 8767 229
+ 8827 1
= 8828 8777
imp 8829 80
all 8830
imp 8831 80
= 8770 8827
imp 8833 80
all 8834
imp 8835 80
+ 8787 4460
= 8790 8837
imp 8838 80
all 8839
imp 8840 80
+ 8837 1
= 8842 5
imp 8843 80
all 8844
imp 8845 80
imp 8846 8805
imp 8841 8847
spec 8822 6380 8824
spec 8848 238 8849
+ 8767 226
+ 8851 1
= 8852 8827
imp 8853 80
all 8854
imp 8855 80
= 8770 8851
imp 8857 80
all 8858
imp 8859 80
+ 8787 229
= 8790 8861
imp 8862 80
all 8863
imp 8864 80
+ 8861 1
= 8866 5
imp 8867 80
all 8868
imp 8869 80
imp 8870 8805
imp 8865 8871
+ 234 249
spec 8822 8873 8824
spec 8872 6380 8874
= 8823 8873
= 8769 1
imp 8877 8805
spec 106 8823 1156
spec 8878 8873 8879
= 1 8851
addS 234 108
law 8882
refl 8873
law 8884
subst 8881 8873 8823 8883 8885
mp 8876 8880 8886
mp 8860 8875 8887
+ 8767 1
= 8889 8767
imp 8890 80
all 8891
imp 8892 80
+ 8787 1
= 8894 8787
imp 8895 80
all 8896
imp 8897 80
+ 8787 5
= 8866 8899
imp 8900 80
all 8901
imp 8902 80
imp 8743 8903
imp 8898 8904
+ 8808 1
= 8906 8808
imp 8907 80
all 8908
imp 8909 80
+ 8808 17
+ 8911 1
+ 8808 5
= 8912 8913
imp 8914 80
all 8915
imp 8916 80
imp 104 8917
imp 8910 8918
all 8919
s 1047
* 8921 228
+ 8922 1
= 8923 108
imp 8924 80
all 8925
imp 8926 80
+ 8922 17
+ 8928 1
= 8929 131
imp 8930 80
all 8931
imp 8932 80
imp 104 8933
imp 8927 8934
all 8935
all 8936
spec 140 234 1156
spec 8937 234 8938
spec 8920 249 8939
spec 8905 226 8940
spec 88 234 1156
mp 8893 8941 8942
mp 233 8943 1156
mp 8856 8888 8944
mp 8836 8850 8945
+ 8776 1
= 8947 8777
imp 8948 80
all 8949
imp 8950 80
= 8828 8776
imp 8952 80
all 8953
imp 8954 80
= 8842 8791
imp 8956 80
all 8957
imp 8958 80
+ 8791 1
= 8960 5
imp 8961 80
all 8962
imp 8963 80
imp 8964 8846
imp 8959 8965
+ 8808 1056
+ 8967 1
= 8968 17
imp 8969 80
all 8970
imp 8971 80
= 8968 5
imp 8973 80
all 8974
imp 8975 80
imp 104 8976
imp 8972 8977
all 8978
spec 121 6380 1156
spec 8979 237 8980
spec 8966 238 8981
* 229 164
+ 8983 1
= 8984 8776
imp 8985 80
all 8986
imp 8987 80
= 8828 8983
imp 8989 80
all 8990
imp 8991 80
* 4460 249
= 8842 8993
imp 8994 80
all 8995
imp 8996 80
+ 8993 1
= 8998 5
imp 8999 80
all 9000
imp 9001 80
imp 9002 8846
imp 8997 9003
spec 8979 6376 8980
spec 9004 237 9005
= 6380 6376
= 8827 1
imp 9008 8846
spec 106 6380 1156
spec 9009 6376 9010
= 1 8983
mulS 226 5
law 9013
refl 6376
law 9015
subst 9012 6376 6380 9014 9016
mp 9007 9011 9017
mp 8992 9006 9018
= 825 229
imp 9020 80
all 9021
imp 9022 80
= 4465 4460
imp 9024 80
all 9025
imp 9026 80
* 4460 5
= 8998 9028
imp 9029 80
all 9030
imp 9031 80
imp 4397 9032
imp 9027 9033
= 1057 1056
imp 9035 80
all 9036
imp 9037 80
* 1056 17
+ 9039 1
* 1056 5
= 9040 9041
imp 9042 80
all 9043
imp 9044 80
imp 104 9045
imp 9038 9046
all 9047
+ 8921 1
= 9049 108
imp 9050 80
all 9051
imp 9052 80
* 8921 17
+ 9054 1
= 9055 144
imp 9056 80
all 9057
imp 9058 80
imp 104 9059
imp 9053 9060
all 9061
all 9062
spec 153 226 1156
spec 9063 226 9064
spec 9048 6 9065
spec 9034 1 9066
spec 88 226 1156
mp 9023 9067 9068
mp 182 9069 1156
mp 8988 9019 9070
mp 8955 8982 9071
= 238 238
spec 8949 17 1156
refl 238
law 9075
mp 9073 9074 9076
intro 9077
mp 8951 9072 9078
mp 8832 8946 9079
mp 8786 8826 9080
= 238 235
= 8777 1
imp 9083 8801
spec 106 238 1156
spec 9084 235 9085
= 1 8768
refl 235
law 9088
subst 9087 235 228 1156 9089
subst 9083 228 235 9090 1156
mp 9082 9086 9091
mp 8782 9081 9092
mp 8774 8775 9093
intro 9094
imp 200 80
spec 224 1 1156
spec 223 5 9097
mp 9096 9098 1156
mp 182 9095 9099
intro 9100
dne 9101
intro 9102
intro 9103
intro 9104
gen 9105
gen 9106
gen 9107
gen 9108
gen 9109
gen 9110
mp 248 8766 9111
intro 9112
imp 792 80
spec 206 1 1156
spec 205 5 9115
mp 200 9116 8004
spec 8194 1 8195
subst 792 1 5 1156 3596
mp 100 9118 9119
mp 104 1156 9120
intro 9121
mp 9114 9117 9122
intro 9123
gen 9124
gen 9125
mp 225 9113 9126
intro 9127
spec 194 1 1156
mp 188 9129 3599
intro 9130
gen 9131
mp 218 9128 9132
intro 9133
spec 4410 1 4411
spec 6984 5 9135
imp 273 4397
imp 117 9137
spec 206 5 1156
spec 9138 1 9139
mp 104 9140 1156
mp 183 9141 1156
mp 182 9136 9142
mp 200 9143 1156
mp 7009 7010 9144
intro 9145
dne 9146
intro 9147
intro 9148
gen 9149
gen 9150
mp 211 9134 9151
intro 9152
mp 188 9129 1156
spec 4596 1 1156
= 4589 1
subst 308 17 131 4450 6083
= 4589 124
+ 51 4138
+ 108 189
+ 123 6
= 1 9161
= 9161 1
+ 123 1564
= 9164 1
+ 51 1958
= 9166 212
spec 1540 1 1541
refl 2063
law 9169
subst 9167 109 4138 9168 9170
+ 123 212
+ 51 124
= 9172 9173
spec 2115 51 2116
spec 9174 1 9175
subst 9165 2063 9159 9171 9176
= 9161 124
= 6 1
spec 15 1 1156
spec 14 51 9180
= 1 1578
= 1578 1
s 3456
= 1586 189
add0 1
law 9186
refl 9184
law 9188
subst 9185 3456 1 9187 9189
addS 1 0
law 9191
subst 9183 9184 189 9190 9192
refl 1556
law 9194
subst 9182 1556 189 9193 9195
subst 9179 1556 212 9181 9196
refl 9160
law 9198
subst 9178 189 212 9197 9199
subst 9163 2062 9159 9177 9200
subst 9162 9160 9159 9201 9199
+ 1522 1
+ 2060 5
= 9204 1
+ 2060 1
= 9206 9173
spec 1572 108 1573
spec 9207 1 9208
subst 9205 2063 9159 9171 9209
= 4589 13
= 226 1
= 1 1536
= 1536 1
s 5485
s 7384
= 9216 189
refl 9215
law 9218
subst 9217 5485 108 5487 9219
addS 108 0
law 9221
subst 9214 9215 249 9220 9222
refl 1534
law 9224
subst 9213 1534 249 9223 9225
subst 9212 1534 1522 1542 9226
refl 250
law 9228
subst 9211 249 1522 9227 9229
subst 9156 9203 9159 9210 9230
subst 9156 9159 9160 9202 9231
subst 9158 189 5 6111 9232
subst 9156 131 17 9157 9233
mp 361 9155 9234
intro 9235
mp 4598 1156 9236
intro 9237
gen 9238
mp 192 9154 9239
intro 9240
dne 9241
mp 364 1156 9242
intro 9243
= 108 109
subst 9245 0 1 3597 7259
subst 4446 25 5 1156 9246
mp 37 1156 9247
intro 9248
dne 9249
mp 364 1156 9250
intro 9251
mp 188 9244 9252
intro 9253
dne 9254
mp 364 1156 9255
intro 9256
gen 9257
mp 103 1156 9258
intro 9259
dne 9260
intro 9261
intro 9262
gen 9263
gen 9264
mp 207 9153 9265
intro 9266
imp 182 80
= 8 164
imp 9269 80
all 9270
imp 9271 80
imp 9268 9272
all 9273
imp 202 9274
all 9275
imp 93 80
imp 9277 388
all 9278
ind 202
mp 93 1156 3492
intro 9281
dne 9282
intro 9283
gen 9284
mp 9279 9280 9285
= 25 249
imp 9287 80
all 9288
imp 9289 80
= 8 226
imp 9291 80
all 9292
imp 9293 80
spec 171 1 1156
spec 170 17 9295
imp 6930 80
imp 9297 8573
spec 9298 1 1156
imp 6930 8536
spec 171 17 1156
spec 9300 1 9301
mp 117 9302 1156
subst 4407 189 5 6111 9303
mp 364 1156 9304
intro 9305
mp 7043 9299 9306
mp 6901 9296 9307
subst 9294 189 5 6111 9308
mp 9290 1156 9309
intro 9310
gen 9311
mp 192 9154 9312
intro 9313
dne 9314
mp 9272 1156 9315
intro 9316
= 8 249
imp 9318 80
all 9319
imp 9320 80
spec 93 6 1156
subst 9321 0 1 3597 9322
mp 9272 1156 9323
intro 9324
mp 188 9317 9325
intro 9326
dne 9327
intro 9328
gen 9329
intro 9330
gen 9331
mp 9276 9286 9332
mp 203 9267 9333
intro 9334
= 189 0
imp 9336 80
= 6 189
imp 9338 80
all 9339
imp 9340 80
imp 9337 9341
imp 194 9342
all 9343
imp 3392 80
= 0 189
imp 9346 80
all 9347
imp 9348 80
imp 9345 9349
ind 194
mp 3392 1156 3442
intro 9352
dne 9353
intro 9354
mp 9350 9351 9355
= 189 189
spec 9339 1 1156
refl 189
law 9359
mp 9357 9358 9360
intro 9361
intro 9362
intro 9363
gen 9364
mp 9344 9356 9365
mp 195 9335 9366
intro 9367
mp 182 9136 1156
spec 106 1 1156
spec 105 5 9370
mp 792 9371 5456
mp 200 9369 9372
mp 7009 7010 9373
intro 9374
intro 9375
gen 9376
gen 9377
mp 186 9368 9378
intro 9379
nz 1
law 9381
+ 5 189
= 9383 1585
+ 1 6
= 9385 3456
= 6 0
imp 9386 9387
+ 1 164
= 9389 13
= 164 5
imp 9390 9391
all 9392
spec 46 189 1156
spec 9393 0 9394
spec 9388 5 9395
+ 17 6
= 9397 1
+ 164 5
= 9399 1
subst 9400 5 1585 7357 1156
+ 51 13
= 1 9399
+ 1566 5
= 9404 1
+ 51 18
= 9406 212
refl 1570
law 9408
subst 9407 8 13 3618 9409
spec 1568 1 1574
subst 9405 1570 9402 9410 9411
= 9399 13
refl 7
law 9414
subst 9413 6 1564 1601 9415
subst 9400 1569 9402 9412 9416
subst 9403 7 9402 9417 9415
+ 5 212
+ 17 1564
= 9420 1
spec 1526 1 1532
subst 9421 1570 9402 9410 9422
= 9397 25
refl 9383
law 9425
subst 9424 189 212 9197 9426
subst 9398 9419 9402 9423 9427
subst 9398 9402 7 9418 9428
subst 9398 7 1585 9401 9429
mp 9384 9396 9430
mp 9336 9382 9431
mp 80 1156 9432
intro 9433
gen 9434
mp 175 1156 9435
intro 9436
dne 9437
intro 9438
gen 9439
mp 178 9380 9440
intro 9441
spec 8562 1 1156
= 4583 189
subst 343 5 25 7234 3588
+ 51 42
= 1 811
= 811 1
+ 42 51
= 1519 1
+ 1 1566
= 9419 1570
spec 34 1 1156
spec 33 51 9453
spec 9452 17 9454
+ 1 1582
= 1535 8
spec 6568 51 6569
refl 9456
law 9459
subst 9457 1582 1566 9458 9460
= 7011 1528
spec 23 1 1156
spec 22 17 9463
spec 9462 51 9464
subst 9450 9456 9451 9461 9465
subst 9450 9451 9446 9455 9466
s 42
= 1 1519
+ 42 0
s 9470
+ 510 0
s 9472
= 9473 189
add0 42
law 9475
refl 9471
law 9477
subst 9474 9470 42 9476 9478
addS 42 0
law 9480
subst 9450 9471 9468 9479 9481
refl 9449
law 9483
subst 9469 9449 9468 9482 9484
= 811 189
refl 4650
law 9487
subst 9486 25 42 6570 9488
subst 9448 9468 9449 9485 9489
subst 9448 9449 9446 9467 9490
subst 9447 4650 9446 9491 9488
+ 1522 5
= 9493 1
= 2026 212
refl 1525
law 9496
subst 9495 25 42 6570 9497
= 9203 2063
spec 1572 17 1573
spec 9499 1 9500
subst 9494 1525 9446 9498 9501
= 4583 13
= 249 1
= 1 1534
= 1534 1
= 9215 189
refl 1588
law 9508
subst 9507 1587 17 5476 9509
addS 17 0
law 9511
subst 9506 1588 164 9510 9512
refl 1582
law 9514
subst 9505 1582 164 9513 9515
subst 9504 1582 1566 9458 9516
refl 165
law 9518
subst 9503 164 1566 9517 9519
subst 4655 1567 9446 9502 9520
subst 4655 9446 4650 9492 9521
subst 9444 25 5 9445 9522
mp 166 9443 9523
intro 9524
mp 8564 1156 9525
intro 9526
gen 9527
mp 103 1156 9528
intro 9529
dne 9530
intro 9531
gen 9532
gen 9533
mp 172 9442 9534
intro 9535
spec 126 1 1156
+ 109 5
= 9538 18
= 2005 109
= 1958 108
imp 9540 9541
= 7145 8
= 767 5
imp 9543 9544
all 9545
spec 40 109 1156
spec 9546 17 9547
spec 9542 5 9548
+ 1958 17
= 9550 1
+ 1 510
+ 129 5
= 1 9553
= 9553 1
+ 425 5
= 9556 1
+ 5 4138
spec 1530 1 1531
spec 32 108 9559
+ 17 1958
= 9561 25
refl 1528
law 9563
subst 9562 109 4138 9168 9564
spec 1548 1 1552
subst 9557 1528 9558 9565 9566
subst 9557 9558 9552 9560 9567
= 9553 13
refl 155
law 9570
subst 9569 131 510 1558 9571
subst 9555 7011 9552 9568 9572
subst 9554 155 9552 9573 9571
+ 4138 5
+ 4525 17
= 9576 1
+ 1 131
+ 5 129
= 9579 8
refl 9578
law 9581
subst 9580 131 510 1558 9582
+ 4525 1
= 9584 2065
spec 22 108 9463
spec 9585 5 9586
subst 9577 9578 9552 9583 9587
= 9550 42
refl 9538
law 9590
subst 9589 109 4138 9168 9591
subst 9551 9575 9552 9588 9592
subst 9551 9552 155 9574 9593
subst 9551 155 18 1156 9594
mp 9539 9549 9595
mp 110 9537 9596
intro 9597
mp 128 1156 9598
intro 9599
gen 9600
mp 158 1156 9601
intro 9602
dne 9603
intro 9604
gen 9605
gen 9606
gen 9607
mp 163 9536 9608
intro 9609
* 228 108
+ 9611 1
= 9612 142
imp 9613 80
all 9614
imp 9615 80
* 700 123
+ 9617 1
= 9618 9611
imp 9619 80
all 9620
imp 9621 80
* 5 108
+ 9623 453
+ 9611 9624
= 9625 142
spec 9620 9624 1156
* 17 123
+ 9628 61
+ 9617 9629
= 9630 5661
subst 4555 2134 123 1156 4551
subst 2477 123 2134 9632 8687
* 2327 5
+ 9628 9634
+ 9617 9635
* 2327 1
= 9636 9637
= 1 1958
refl 109
law 9640
subst 9639 109 17 1156 9641
subst 308 17 109 9642 6083
= 9636 1
* 108 228
+ 9623 9645
+ 4064 9646
+ 61 9647
* 2134 109
* 2327 1958
= 1 9650
= 9650 1
* 4554 4138
* 1703 4525
= 9654 1
+ 61 9623
+ 4064 9645
+ 9656 9657
* 5 17
+ 9659 9628
* 123 700
+ 4070 9661
+ 9660 9662
= 9663 1
+ 9623 9657
+ 61 9665
+ 9628 9662
+ 9659 9667
+ 9659 1
= 9668 9669
+ 9628 4075
+ 9628 1
+ 4070 9672
= 9671 9673
+ 9645 8
+ 9645 1
+ 5 9676
= 9675 9677
all 9678
spec 34 9623 1156
spec 9679 4064 9680
spec 9674 9645 9681
refl 9666
law 9683
subst 9670 9665 9647 9682 9684
+ 9660 1
+ 9659 9672
= 9686 9687
* 17 108
+ 9689 5
+ 9690 1
+ 9689 8
= 9691 9692
all 9693
spec 23 61 1156
spec 9694 9623 9695
spec 9688 9657 9696
subst 9664 9666 9648 9685 9697
* 5 4138
* 228 4138
+ 9699 9700
* 17 4525
* 700 4525
+ 9702 9703
= 9704 1
+ 9656 9700
+ 9660 9703
= 9707 9686
= 9703 1
+ 429 9611
+ 701 9617
= 9711 1
+ 4064 9611
+ 4070 9617
= 9714 4075
spec 4100 108 4101
refl 9713
law 9717
subst 9715 9611 9645 9716 9718
+ 1 9617
= 9711 9720
refl 9710
law 9722
subst 9721 429 4064 4102 9723
subst 9712 9713 9657 9719 9724
* 700 8
+ 701 703
= 9726 9727
spec 8054 1 8055
spec 9728 108 9729
subst 9709 9710 9657 9725 9730
refl 9706
law 9732
subst 9708 9700 9657 9731 9733
+ 1 9703
= 9704 9735
= 9702 1
+ 56 9623
+ 66 9628
+ 1 9628
= 9739 9740
= 67 5657
spec 63 5 1156
spec 9742 1 9743
refl 9738
law 9745
subst 9741 56 61 9744 9746
* 108 8
+ 144 295
= 9748 9749
all 9750
spec 71 5 1156
spec 9751 1 9752
spec 69 108 9753
subst 9737 9738 9656 9747 9754
refl 9701
law 9756
subst 9736 9699 9656 9755 9757
subst 9705 9706 9658 9734 9758
* 1703 1
+ 67 703
= 9760 9761
* 131 1
+ 295 56
= 9763 9764
all 9765
spec 77 5 1156
spec 9766 228 9767
spec 9762 4138 9768
subst 9655 9701 9658 9759 9769
subst 9655 9658 9648 9698 9770
* 4554 109
* 1703 1958
= 9773 9760
refl 9772
law 9775
subst 9774 109 4138 9168 9776
* 1 1958
= 9650 9778
refl 9649
law 9780
subst 9779 2134 4554 4556 9781
subst 9652 9772 9653 9777 9782
subst 9652 9653 9648 9771 9783
subst 9651 9649 9648 9784 9781
+ 4064 9623
+ 61 9786
+ 9645 9787
+ 4070 9628
+ 9659 9789
+ 9661 9790
= 9791 1
+ 9645 9786
+ 61 9793
+ 9661 9789
+ 9659 9795
= 9796 9669
= 9795 1
+ 9645 9623
+ 4064 9799
+ 9661 9628
+ 4070 9801
= 9802 4075
+ 9661 1
+ 1 9661
= 9804 9805
spec 15 9645 1156
spec 9806 9623 9807
refl 9800
law 9809
subst 9803 9799 9646 9808 9810
+ 9661 4075
+ 4070 9804
= 9812 9813
* 228 886
+ 9815 8
+ 9815 1
+ 5 9817
= 9816 9818
all 9819
spec 34 9645 1156
spec 9820 4064 9821
spec 9814 9623 9822
subst 9798 9800 9647 9811 9823
refl 9794
law 9825
subst 9797 9793 9647 9824 9826
+ 9661 9669
+ 9659 9804
= 9828 9829
spec 9820 61 9821
spec 9830 9786 9831
subst 9792 9794 9648 9827 9832
* 2134 1
+ 9623 9834
+ 9645 9835
+ 9661 9635
= 9837 9804
= 9635 1
+ 61 4064
+ 9623 9840
+ 9659 4070
+ 9628 9842
= 9843 1
+ 9623 4064
+ 61 9845
+ 9628 4070
+ 9659 9847
= 9848 9669
= 9672 9740
spec 15 9623 1156
spec 9850 4064 9851
refl 9846
law 9853
subst 9849 9845 9786 9852 9854
+ 9628 9669
= 9856 9687
spec 9679 61 9680
spec 9857 4064 9858
subst 9844 9846 9787 9855 9859
= 9635 9672
= 9634 1
* 4554 1
* 1703 5
= 9864 1
+ 56 429
+ 66 701
= 9867 1
+ 61 429
+ 9659 701
= 9870 9669
refl 9869
law 9872
subst 9871 429 4064 4102 9873
= 9867 4106
refl 9866
law 9876
subst 9875 56 61 9744 9877
subst 9868 9869 9840 9874 9878
spec 9762 1 9768
subst 9865 9866 9840 9879 9880
= 9634 61
refl 9834
law 9883
subst 9882 2134 4554 4556 9884
subst 9862 9863 9840 9881 9885
refl 9835
law 9887
subst 9861 9834 9840 9886 9888
subst 9839 9841 9787 9860 9889
refl 9836
law 9891
subst 9838 9835 9787 9890 9892
+ 1 9635
= 9636 9894
+ 9611 9835
refl 9896
law 9897
subst 9895 9611 9645 9716 9898
subst 9644 9836 9788 9893 9899
subst 9644 9788 9648 9833 9900
subst 9644 9648 9649 9785 9901
subst 9638 109 17 9643 9902
subst 9631 2134 123 9633 9903
mp 9626 9627 9904
intro 9905
mp 9622 1156 9906
intro 9907
gen 9908
mp 112 1156 9909
intro 9910
dne 9911
mp 9616 1156 9912
intro 9913
gen 9914
mp 127 1156 9915
intro 9916
dne 9917
intro 9918
intro 9919
gen 9920
gen 9921
gen 9922
gen 9923
mp 154 9610 9924
intro 9925
+ 883 1
= 9927 129
imp 9928 80
all 9929
imp 9930 80
+ 897 1
= 9932 883
imp 9933 80
all 9934
imp 9935 80
+ 883 8
= 9937 129
spec 9934 8 1156
+ 897 18
= 9940 4138
= 9940 7157
= 9940 1
+ 5 845
+ 1 9944
+ 2134 109
+ 2327 1958
= 1 9947
= 9947 1
+ 4554 4138
+ 1703 4525
= 9951 1
+ 1 845
+ 5 9953
spec 32 845 9559
+ 228 4138
+ 5 9956
+ 700 4525
+ 17 9958
= 9959 25
= 9958 1
+ 5 897
= 9962 8
refl 2028
law 9964
subst 9963 883 845 3877 9965
spec 3856 1 3857
spec 1994 108 9967
subst 9961 2028 9953 9966 9968
refl 9957
law 9970
subst 9960 9956 9953 9969 9971
+ 1703 1
+ 17 1992
= 9973 9974
spec 1550 228 1551
spec 9975 4138 9976
subst 9952 9957 9954 9972 9977
subst 9952 9954 9945 9955 9978
+ 4554 109
+ 1703 1958
= 9981 9973
refl 9980
law 9983
subst 9982 109 4138 9168 9984
+ 1 1958
= 9947 9986
refl 9946
law 9988
subst 9987 2134 4554 4556 9989
subst 9949 9980 9950 9985 9990
subst 9949 9950 9945 9979 9991
subst 9948 9946 9945 9992 9989
+ 845 13
+ 1982 3615
= 9995 1
+ 1 4554
+ 108 9997
+ 5 1703
+ 123 9999
= 10000 1
+ 108 4554
+ 1 10002
+ 5 1972
= 10004 8
spec 2111 228 2117
refl 10003
law 10007
subst 10005 10002 9944 10006 10008
spec 2115 1 2116
spec 2066 4554 10010
subst 10001 10003 9945 10009 10011
+ 228 13
+ 108 10013
+ 700 3615
+ 123 10015
= 10016 124
= 10015 1
+ 1 2134
+ 5 2327
= 10020 8
refl 10019
law 10022
subst 10021 2134 4554 4556 10023
spec 1994 5 9967
subst 10018 10019 9997 10024 10025
refl 10014
law 10027
subst 10017 10013 9997 10026 10028
spec 3872 13 3873
subst 9996 10014 9998 10029 10030
subst 9996 9998 9945 10012 10031
+ 845 8
+ 1982 18
= 10034 3871
refl 10033
law 10036
subst 10035 8 13 3618 10037
+ 1 18
= 9940 10039
refl 9937
law 10041
subst 10040 883 845 3877 10042
subst 9943 10033 9994 10038 10043
subst 9943 9994 9945 10032 10044
subst 9943 9945 9946 9993 10045
subst 9942 109 17 9643 10046
subst 9941 2134 123 9633 10047
mp 9938 9939 10048
intro 10049
mp 9936 1156 10050
intro 10051
gen 10052
mp 112 1156 10053
intro 10054
dne 10055
mp 9931 1156 10056
intro 10057
gen 10058
mp 127 1156 10059
intro 10060
dne 10061
intro 10062
intro 10063
gen 10064
gen 10065
gen 10066
gen 10067
mp 141 9926 10068
intro 10069
= 2006 17
spec 8222 8 1156
+ 228 18
= 10073 1
= 10073 13
subst 768 1958 108 1156 1960
refl 108
law 10077
subst 1491 108 1958 10076 10078
+ 1 4525
+ 767 5
= 1 10081
= 10081 1
+ 4999 5
= 10084 1
+ 5 1539
spec 32 123 9559
+ 17 2134
= 10088 25
spec 2015 1 2016
refl 2065
law 10091
subst 10089 124 1539 10090 10092
+ 17 1988
= 7031 10094
spec 1550 123 1551
spec 10095 1 10096
subst 10085 2065 10086 10093 10097
subst 10085 10086 10080 10087 10098
= 10081 13
refl 2005
law 10101
subst 10100 1958 4525 4531 10102
subst 10083 9584 10080 10099 10103
subst 10082 2005 10080 10104 10102
+ 123 13
+ 228 3615
= 10107 1
+ 5 767
= 10109 8
refl 9986
law 10111
subst 10110 1958 4525 4531 10112
spec 1995 1 1996
spec 2114 5 10114
subst 10108 9986 10080 10113 10115
= 10073 1988
refl 2006
law 10118
subst 10117 8 13 3618 10119
subst 10074 10106 10080 10116 10120
subst 10074 10080 2005 10105 10121
subst 10075 1958 108 10079 10122
subst 10074 109 17 9643 10123
mp 10071 10072 10124
intro 10125
mp 8224 1156 10126
intro 10127
gen 10128
mp 112 1156 10129
intro 10130
dne 10131
mp 7073 1156 10132
intro 10133
gen 10134
mp 112 1156 10135
intro 10136
dne 10137
intro 10138
intro 10139
gen 10140
gen 10141
gen 10142
mp 122 10070 10143
intro 10144
= 1585 1
spec 102 0 1156
= 1587 1
subst 10148 5 1 1156 1591
mp 10146 10147 10149
intro 10150
intro 10151
gen 10152
gen 10153
mp 107 10145 10154
intro 10155
= 1556 189
spec 96 51 1156
= 1 6
subst 10159 189 212 9197 9360
subst 9183 212 189 10160 9181
mp 10157 10158 10161
intro 10162
gen 10163
mp 99 10156 10164
intro 10165
spec 91 1 1156
mp 3 10167 5757
intro 10168
gen 10169
mp 94 10166 10170
intro 10171
= 3456 1
spec 86 0 1156
mp 10173 10174 9187
intro 10175
gen 10176
mp 89 10172 10177
intro 10178
* 1 0
= 10180 0
spec 81 0 1156
mul0 1
law 10183
mp 10181 10182 10184
intro 10185
gen 10186
mp 84 10179 10187
intro 10188
* 483 5
= 10190 1
* 1 18
* 5 483
= 10193 1
+ 5657 61
+ 9623 9659
= 10196 1
+ 67 61
+ 144 9659
= 10199 5556
spec 63 1 1156
spec 62 5 10201
refl 10198
law 10203
subst 10200 61 56 10202 10204
+ 1 9659
= 10196 10206
spec 62 17 10201
refl 10195
law 10209
subst 10207 5657 67 10208 10210
subst 10197 10198 74 10205 10211
* 5 109
+ 9623 56
= 10213 10214
spec 71 1 1156
spec 70 17 10216
spec 10215 5 10217
subst 10194 10195 74 10212 10218
* 483 1
* 1 483
= 10220 10221
spec 63 18 1156
spec 10222 1 10223
subst 10191 10192 74 10219 10224
gen 10225
gen 10226
gen 10227
mp 78 10189 10228
intro 10229
* 17 9383
* 17 189
+ 66 10232
= 10231 10233
imp 69 10234
all 10235
* 5 3456
+ 56 3446
= 10237 10238
ind 69
* 17 1585
= 10241 1
= 66 1
+ 56 0
+ 66 0
= 10245 332
= 1 3450
refl 3446
law 10248
subst 10247 3446 0 3459 10249
refl 10244
law 10251
subst 10246 0 3446 10250 10252
= 1 10245
add0 56
law 10255
subst 10254 10244 56 10256 10252
subst 10243 10244 10238 10253 10257
= 10241 67
refl 10237
law 10260
subst 10259 3456 1 9187 10261
subst 10242 56 10238 10258 10262
mp 10239 10240 10263
* 108 9397
= 10265 1
* 17 9
s 18
* 108 10268
= 10269 1
+ 65 17
* 108 18
+ 10272 108
= 10273 1
+ 68 17
+ 585 144
+ 10276 108
= 10277 1
+ 67 17
+ 66 10279
+ 144 108
+ 585 10281
= 10282 586
* 108 6
= 1 10284
mulS 17 1
law 10286
refl 10232
law 10288
subst 10285 10232 10279 10287 10289
refl 10280
law 10291
subst 10283 10279 10232 10290 10292
+ 10276 1
+ 585 5556
= 10294 10295
+ 5808 1
+ 255 8
= 10297 10298
all 10299
spec 23 66 1156
spec 10300 67 10301
spec 10296 17 10302
subst 10278 10280 10233 10293 10303
= 10273 4138
refl 10271
law 10306
subst 10305 65 68 1156 10307
subst 10274 10275 10233 10304 10308
mulS 17 8
law 10310
subst 10270 10271 10233 10309 10311
= 10265 295
addS 5 1
law 10314
refl 10231
law 10316
subst 10313 9383 9 10315 10317
subst 10266 10267 10233 10312 10318
intro 10319
gen 10320
mp 10236 10264 10321
gen 10322
gen 10323
mp 72 10230 10324
intro 10325
* 5 189
* 189 5
= 10327 10328
imp 62 10329
all 10330
= 10180 48
ind 62
= 3446 1
= 1 648
refl 48
law 10336
subst 10335 48 0 5478 10337
subst 10334 0 48 10338 10184
mp 10332 10333 10339
* 17 6
= 10341 1
+ 56 5
+ 66 17
= 10344 1
+ 61 5
* 6 17
= 1 10347
spec 59 1 1156
spec 58 5 10349
refl 10328
law 10351
subst 10348 10328 10346 10350 10352
= 10344 42
refl 10343
law 10355
subst 10354 56 61 1156 10356
subst 10345 10346 10328 10353 10357
mulS 5 1
law 10359
subst 10342 10343 10328 10358 10360
intro 10361
gen 10362
mp 10331 10340 10363
gen 10364
mp 64 10326 10365
intro 10366
* 6 189
+ 10327 189
= 10368 10369
imp 58 10370
all 10371
+ 10180 0
= 6251 10373
ind 58
= 6255 1
= 1 3447
add0 10180
law 10378
refl 10373
law 10380
subst 10377 10373 10180 10379 10381
= 1 3446
refl 10180
law 10384
subst 10383 10180 0 10184 10385
subst 3486 10180 10373 10382 10386
subst 10376 0 10373 10387 6259
mp 10374 10375 10388
* 164 6
= 10390 1
+ 8581 164
= 10392 1
+ 57 6
+ 66 5
+ 10395 164
= 10396 1
+ 57 5
s 10398
+ 10395 17
s 10400
= 10401 1
+ 10343 1
s 10403
+ 10344 5
s 10405
= 10406 1
+ 10343 189
+ 10344 6
= 10409 9385
= 1 10341
refl 10327
law 10412
subst 10411 10327 10343 10360 10413
refl 10408
law 10415
subst 10410 10343 10327 10414 10416
= 1 10409
addS 10343 1
law 10419
subst 10418 10408 10404 10420 10416
subst 10407 10408 10369 10417 10421
= 10401 189
+ 10395 1
+ 332 5
= 10424 10425
+ 5748 1
+ 586 5
= 10427 10428
all 10429
spec 29 56 1156
spec 10430 1 10431
spec 10426 5 10432
refl 10399
law 10434
subst 10423 10398 10403 10433 10435
subst 10402 10404 10369 10422 10436
addS 57 5
law 10438
subst 10397 10399 10369 10437 10439
= 10392 9389
subst 10441 55 57 1156 6395
subst 10393 10394 10369 10440 10442
mulS 6 1
law 10444
subst 10391 6393 10369 10443 10445
intro 10446
gen 10447
mp 10372 10389 10448
gen 10449
mp 60 10367 10450
intro 10451
= 8190 1
+ 10180 1
+ 3446 5
= 10455 1
= 10455 13
refl 10454
law 10458
subst 10457 10180 0 10184 10459
subst 10456 2 1 5757 10460
mulS 1 0
law 10462
subst 10453 10454 1 10461 10463
gen 10464
mp 54 10452 10465
intro 10466
* 0 189
= 10468 0
imp 49 10469
all 10470
* 0 0
= 10472 0
ind 49
mul0 0
law 10475
mp 10473 10474 10476
* 0 6
= 10478 1
+ 48 0
+ 648 0
= 10481 1
add0 48
law 10483
subst 10482 48 0 1156 10484
mulS 0 1
law 10486
subst 10479 10480 0 10485 10487
intro 10488
gen 10489
mp 10471 10477 10490
mp 50 10467 10491
intro 10492
= 109 25
imp 10494 5372
= 124 8
imp 10496 5823
all 10497
spec 40 17 1156
spec 10498 5 10499
spec 10495 1 10500
= 510 1
spec 14 5 9180
subst 10502 13 8 10503 1156
subst 7241 42 8 10504 6570
mp 36 10501 10505
intro 10506
gen 10507
gen 10508
gen 10509
mp 47 10493 10510
intro 10511
+ 17 189
= 10513 9383
imp 10514 37
imp 38 10515
all 10516
= 1585 3456
imp 10518 100
ind 38
subst 10148 3456 1 9187 1156
subst 272 1585 1 10521 7357
intro 10522
mp 10519 10520 10523
= 4650 9
inj 25 8
law 10526
+ 108 6
= 10528 1
subst 10529 9383 9 10315 1156
= 1 10528
addS 17 1
law 10532
refl 10513
law 10534
subst 10531 10513 4650 10533 10535
subst 9448 10513 9 10530 10536
mp 10525 10527 10537
mp 36 1156 10538
intro 10539
intro 10540
gen 10541
mp 10517 10524 10542
gen 10543
gen 10544
mp 41 10512 10545
intro 10546
+ 108 18
= 10548 1
+ 483 5
= 10550 1
+ 3615 1
+ 17 109
= 500 10553
spec 1550 17 1551
spec 10554 1 10555
= 10550 13
refl 19
law 10558
subst 10557 18 3615 6992 10559
subst 10551 10552 31 10556 10560
= 1 10550
+ 483 1
+ 108 25
= 10563 10564
spec 2008 5 2009
spec 10565 1 10566
subst 10562 19 20 10567 10559
subst 10549 19 31 10561 10568
gen 10569
gen 10570
gen 10571
mp 35 10547 10572
intro 10573
+ 17 13
+ 131 17
= 1 10576
spec 2008 1 2009
spec 1549 5 10578
refl 26
law 10580
subst 10577 26 10575 10579 10581
= 10548 109
refl 20
law 10584
subst 10583 8 13 3618 10585
subst 10549 10575 26 10582 10586
subst 10551 20 26 10587 10567
gen 10588
gen 10589
gen 10590
mp 30 10574 10591
intro 10592
+ 18 189
+ 17 9383
= 10594 10595
imp 21 10596
all 10597
+ 8 0
+ 5 3456
= 10599 10600
ind 21
+ 18 0
= 10603 1
= 18 25
= 1 1585
refl 3456
law 10607
subst 10606 3456 1 9187 10608
subst 10605 1 3456 10609 3620
add0 8
law 10611
subst 10604 8 10600 10610 10612
mp 10601 10602 10613
+ 483 6
= 10615 1
s 19
s 10550
= 10618 1
s 20
s 10548
= 10621 1
+ 17 9
+ 108 10268
= 10624 109
= 1 9397
subst 10626 9383 9 10315 9426
refl 10623
law 10628
subst 10625 9 9383 10627 10629
= 1 10624
addS 17 8
law 10632
subst 10631 10623 10620 10633 10629
subst 10622 10623 10595 10630 10634
= 10618 189
refl 10617
law 10637
subst 10636 19 20 1156 10638
subst 10619 10620 10595 10635 10639
addS 18 1
law 10641
subst 10616 10617 10595 10640 10642
intro 10643
gen 10644
mp 10598 10614 10645
gen 10646
gen 10647
mp 24 10593 10648
intro 10649
+ 189 5
= 9383 10651
imp 14 10652
all 10653
= 3456 2
ind 14
= 1 1613
refl 2
law 10658
subst 10657 2 1 5757 10659
subst 10146 1 2 10660 9187
mp 10655 10656 10661
= 10268 1
s 13
+ 6 17
= 1 10665
spec 11 1 1156
spec 10 5 10667
refl 10651
law 10669
subst 10666 10651 10664 10668 10670
= 10268 189
refl 9
law 10673
subst 10672 8 13 1156 10674
subst 10663 10664 10651 10671 10675
subst 9398 9 10651 10676 10315
intro 10677
gen 10678
mp 10654 10662 10679
gen 10680
mp 16 10650 10681
intro 10682
+ 6 189
s 9383
= 10684 10685
imp 10 10686
all 10687
+ 189 0
= 10689 9184
ind 10
+ 6 0
= 10692 1
subst 9338 1 3456 10609 9360
add0 189
law 10695
subst 10693 189 9184 10694 10696
mp 10690 10691 10697
+ 164 6
= 10699 1
s 7
s 9399
= 10702 1
s 9
s 10268
= 10705 189
refl 10704
law 10707
subst 10706 9 9383 10627 10708
= 10702 189
refl 10701
law 10711
subst 10710 7 9 1156 10712
subst 10703 10704 10685 10709 10713
addS 6 1
law 10715
subst 10700 10701 10685 10714 10716
intro 10717
gen 10718
mp 10688 10698 10719
gen 10720
mp 12 10683 10721
intro 10722
+ 0 189
= 10724 189
imp 3 10725
all 10726
= 3453 0
ind 3
mp 10728 10729 3455
+ 0 6
= 10731 1
s 2
s 1613
= 10734 189
refl 10733
law 10736
subst 10735 2 1 1156 10737
addS 0 1
law 10739
subst 10732 10733 189 10738 10740
intro 10741
gen 10742
mp 10727 10730 10743
mp 4 10723 10744"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 1 result6 bodyOk)))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n2 = 0) → (n3 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n4) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = (n0 + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((n2 * n6) + n5) = (n0 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → (((((n0 = 0) → (n5 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n5) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n4)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n1 + (n2 + n3))) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n2 = (n0 * n1))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = n0) → (((((n0 = 0) → (n4 = (n1 + n3))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n4) = (n1 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 = 0) → (n2 = n1)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = n0) → ((((n4 + n6) + (Nat.succ 0)) = n0) → ((((n5 + n7) + (Nat.succ 0)) = n0) → (((((n0 = 0) → (n5 = (n4 + n3))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n5) = (n4 + n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n8 = (n6 + n1))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n8) = (n6 + n1)) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n7)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n2 = 0) → (n3 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n3) = n1))))) → ((((n2 = 0) → (n4 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n4) = (n0 + n1)))))) → ((((n2 = 0) → (n5 = (n0 + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, (((n2 * n6) + n5) = (n0 + n3)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n2))))) → (n3 = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (((n1 + n2) = n0) → (((n2 + n4) = n3) → ((((n0 = 0) → (n5 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n5) = (n3 + n1)))))) → (n5 = n4)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = (n1 + n3)))))) → ((((n0 = 0) → (n5 = (n4 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n4 + n2)))))) → ((((n0 = 0) → (n6 = (n1 + (n2 + n3)))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n1 + (n2 + n3))))))) → (n5 = n6))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → ((n2 + n1) = n0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n2 = (n0 * n1))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (n0 * n1)))))) → (n2 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n2) = n1))))) → (((n2 + n3) = n0) → ((((n0 = 0) → (n4 = (n1 + n3))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n4) = (n1 + n3)))))) → (n4 = 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n2) = n1))))) → (((n2 + n3) = n0) → ((((n4 + n6) + (Nat.succ 0)) = n0) → ((((n5 + n7) + (Nat.succ 0)) = n0) → ((((n0 = 0) → (n5 = (n4 + n3))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n5) = (n4 + n3)))))) → ((((n0 = 0) → (n8 = (n6 + n1))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n8) = (n6 + n1)))))) → (n8 = n7)))))))))))))))))))))))) :=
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
