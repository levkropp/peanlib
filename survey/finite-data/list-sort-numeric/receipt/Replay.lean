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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
v n3
* 10 0
+ 9 11
+ 12 1
* 10 3
+ 9 14
= 13 15
imp 16 5
all 17
imp 18 5
imp 8 19
all 20
all 21
all 22
all 23
z
s 25
+ 26 1
= 27 10
imp 28 5
all 29
imp 30 5
s 0
+ 32 1
= 33 3
imp 34 5
all 35
imp 36 5
s 12
+ 38 1
= 39 15
imp 40 5
all 41
imp 42 5
imp 37 43
imp 31 44
all 45
all 46
all 47
all 48
imp 49 5
imp 24 50
imp 51 5"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 5 1
= 25 5
imp 74 68
all 75
imp 76 68
imp 73 77
all 78
all 79
v n3
+ 81 1
= 82 17
imp 83 68
all 84
imp 85 68
= 82 5
imp 87 68
all 88
imp 89 68
imp 77 90
imp 86 91
all 92
all 93
all 94
v n4
+ 96 1
= 97 81
imp 98 68
all 99
imp 100 68
+ 96 17
+ 102 1
+ 81 5
= 103 104
imp 105 68
all 106
imp 107 68
imp 77 108
imp 101 109
all 110
all 111
all 112
all 113
* 96 17
+ 115 1
* 81 5
= 116 117
imp 118 68
all 119
imp 120 68
imp 77 121
imp 101 122
all 123
all 124
all 125
all 126
* 81 17
+ 96 128
+ 129 1
+ 96 117
= 130 131
imp 132 68
all 133
imp 134 68
imp 77 135
all 136
all 137
all 138
all 139
s 96
+ 141 1
= 142 81
imp 143 68
all 144
imp 145 68
s 102
+ 147 1
= 148 104
imp 149 68
all 150
imp 151 68
imp 77 152
imp 146 153
all 154
all 155
all 156
all 157
+ 39 1
= 159 17
imp 160 68
all 161
imp 162 68
s 115
+ 164 1
= 165 117
imp 166 68
all 167
imp 168 68
imp 77 169
imp 163 170
imp 146 171
all 172
all 173
all 174
all 175
= 159 81
imp 177 68
all 178
imp 179 68
s 17
+ 181 1
= 182 5
imp 183 68
all 184
imp 185 68
s 129
+ 187 1
= 188 131
imp 189 68
all 190
imp 191 68
imp 186 192
imp 180 193
all 194
all 195
all 196
all 197
hyp
mp 140 199 199
mp 198 200 199
intro 201
intro 202
* 17 81
+ 204 96
s 205
+ 206 1
= 207 131
imp 208 68
all 209
imp 210 68
= 188 206
imp 212 68
all 213
imp 214 68
v n5
* 96 81
+ 216 217
s 218
+ 219 1
* 81 96
+ 221 216
s 222
= 220 223
imp 224 68
all 225
imp 226 68
+ 223 1
= 228 5
imp 229 68
all 230
imp 231 68
= 220 5
imp 233 68
all 234
imp 235 68
imp 232 236
imp 227 237
+ 81 55
v n6
* 216 96
+ 240 241
s 242
+ 243 1
= 244 17
imp 245 68
all 246
imp 247 68
= 244 5
imp 249 68
all 250
imp 251 68
imp 77 252
imp 248 253
all 254
* 5 17
+ 256 81
s 257
+ 81 54
s 259
spec 94 260 199
spec 255 258 261
spec 238 239 262
= 260 258
= 187 1
imp 265 236
spec 79 260 199
spec 266 258 267
+ 39 257
= 1 206
= 206 1
+ 257 39
+ 205 39
= 273 1
+ 39 81
+ 256 275
+ 204 159
+ 204 1
+ 39 278
= 277 279
+ 221 8
+ 221 1
+ 5 282
= 281 283
all 284
spec 34 256 199
spec 285 39 286
spec 280 81 287
+ 81 39
+ 256 289
+ 96 39
+ 204 291
= 292 278
+ 1 96
= 97 294
spec 15 81 199
spec 295 39 296
refl 290
law 298
subst 293 289 275 297 299
+ 205 1
+ 204 97
= 301 302
+ 221 5
+ 304 1
= 305 281
all 306
spec 23 256 199
spec 307 81 308
spec 303 39 309
subst 274 290 276 300 310
subst 274 276 269 288 311
= 1 273
+ 257 0
s 314
+ 205 0
s 316
s 1
= 317 318
add0 257
law 320
refl 315
law 322
subst 319 314 257 321 323
addS 257 0
law 325
subst 274 315 258 324 326
refl 272
law 328
subst 313 272 258 327 329
subst 271 272 269 312 330
refl 258
law 332
subst 270 258 269 331 333
= 187 318
= 129 1
+ 81 256
spec 295 256 296
= 129 97
* 81 1
* 1 81
= 340 341
spec 51 17 199
spec 342 5 343
refl 259
law 345
subst 339 54 256 344 346
subst 336 337 257 338 347
refl 260
law 349
subst 335 259 257 348 350
subst 265 258 272 330 351
subst 265 272 269 312 352
subst 265 269 258 334 353
mp 264 268 354
mp 215 263 355
* 5 81
+ 357 96
+ 358 1
= 359 131
imp 360 68
all 361
imp 362 68
= 207 358
imp 364 68
all 365
imp 366 68
* 17 96
+ 368 216
= 228 369
imp 370 68
all 371
imp 372 68
+ 369 1
= 374 5
imp 375 68
all 376
imp 377 68
imp 378 232
imp 373 379
* 96 216
+ 381 240
s 382
+ 383 1
= 384 17
imp 385 68
all 386
imp 387 68
= 384 5
imp 389 68
all 390
imp 391 68
imp 77 392
imp 388 393
all 394
* 1 17
+ 396 81
spec 94 258 199
spec 395 397 398
spec 380 239 399
= 97 96
imp 401 68
all 402
imp 403 68
s 204
+ 405 1
= 406 357
imp 407 68
all 408
imp 409 68
s 221
+ 411 1
= 412 368
imp 413 68
all 414
imp 415 68
+ 216 1
= 417 5
imp 418 68
all 419
imp 420 68
+ 368 5
= 228 422
imp 423 68
all 424
imp 425 68
imp 421 426
imp 416 427
s 381
+ 429 1
* 81 216
= 430 431
imp 432 68
all 433
imp 434 68
+ 381 17
s 436
+ 437 1
+ 431 5
= 438 439
imp 440 68
all 441
imp 442 68
imp 77 443
imp 435 444
all 445
* 216 240
s 447
+ 448 1
= 449 81
imp 450 68
all 451
imp 452 68
+ 447 17
s 454
+ 455 1
= 456 104
imp 457 68
all 458
imp 459 68
imp 77 460
imp 453 461
all 462
all 463
spec 157 256 199
spec 464 396 465
spec 446 81 466
spec 428 81 467
= 82 81
imp 469 68
all 470
imp 471 68
s 81
+ 473 1
= 474 17
imp 475 68
all 476
imp 477 68
= 159 96
imp 479 68
all 480
imp 481 68
= 97 5
imp 483 68
all 484
imp 485 68
= 412 54
imp 487 68
all 488
imp 489 68
imp 486 490
imp 482 491
imp 478 492
s 216
+ 494 1
= 495 81
imp 496 68
all 497
imp 498 68
* 216 17
s 500
+ 501 1
= 502 117
imp 503 68
all 504
imp 505 68
imp 77 506
imp 163 507
imp 499 508
all 509
all 510
spec 175 5 199
spec 511 1 512
spec 173 17 513
spec 493 17 514
mp 186 515 199
mp 180 516 199
spec 71 17 199
mp 472 517 518
mp 410 468 519
spec 71 81 199
mp 404 520 521
mp 367 400 522
= 397 239
= 358 1
imp 525 378
spec 79 397 199
spec 526 239 527
= 1 131
= 131 1
+ 81 396
spec 295 396 296
= 131 97
spec 342 1 343
refl 239
law 535
subst 533 55 396 534 536
subst 530 531 397 532 537
subst 529 239 397 538 536
mp 524 528 539
mp 363 523 540
mp 211 356 541
intro 542
intro 543
gen 544
gen 545
gen 546
gen 547
mp 198 203 548
intro 549
* 141 17
+ 551 1
= 552 117
imp 553 68
all 554
imp 555 68
= 165 551
imp 557 68
all 558
imp 559 68
* 216 81
s 561
+ 562 1
* 494 81
= 563 564
imp 565 68
all 566
imp 567 68
+ 564 1
= 569 5
imp 570 68
all 571
imp 572 68
= 563 5
imp 574 68
all 575
imp 576 68
imp 573 577
imp 568 578
* 240 96
s 580
+ 581 1
= 582 17
imp 583 68
all 584
imp 585 68
= 582 5
imp 587 68
all 588
imp 589 68
imp 77 590
imp 586 591
all 592
* 473 5
s 117
spec 94 595 199
spec 593 594 596
spec 579 55 597
+ 115 39
+ 599 1
= 600 551
imp 601 68
all 602
imp 603 68
= 165 599
imp 605 68
all 606
imp 607 68
+ 561 39
= 563 609
imp 610 68
all 611
imp 612 68
+ 609 1
= 614 5
imp 615 68
all 616
imp 617 68
imp 618 577
imp 613 619
+ 117 39
spec 593 621 596
spec 620 594 622
= 595 621
= 164 1
imp 625 577
spec 79 595 199
spec 626 621 627
+ 39 357
= 1 599
= 599 1
+ 357 39
+ 368 1
+ 1 368
= 633 634
spec 15 357 199
spec 635 39 636
+ 1 39
= 599 638
* 96 1
* 1 96
= 640 641
spec 51 81 199
spec 642 5 643
refl 621
law 645
subst 639 117 357 644 646
subst 631 632 629 637 647
subst 630 621 629 648 646
s 357
+ 368 39
= 1 651
= 651 1
+ 357 0
s 654
+ 368 0
s 656
= 657 318
add0 357
law 659
refl 655
law 661
subst 658 654 357 660 662
addS 357 0
law 664
subst 653 655 650 663 665
refl 632
law 667
subst 652 632 650 666 668
= 164 318
refl 595
law 671
subst 670 117 357 644 672
subst 625 650 632 669 673
subst 625 632 629 637 674
subst 625 629 621 649 675
mp 624 628 676
mp 608 623 677
+ 115 17
+ 679 1
= 680 551
imp 681 68
all 682
imp 683 68
= 600 679
imp 685 68
all 686
imp 687 68
+ 561 81
= 614 689
imp 690 68
all 691
imp 692 68
+ 689 1
= 694 5
imp 695 68
all 696
imp 697 68
imp 698 618
imp 693 699
+ 580 39
+ 701 1
= 702 17
imp 703 68
all 704
imp 705 68
= 702 5
imp 707 68
all 708
imp 709 68
imp 77 710
imp 706 711
all 712
+ 117 5
spec 94 621 199
spec 713 714 715
spec 700 594 716
= 116 115
imp 718 68
all 719
imp 720 68
+ 561 1
= 722 561
imp 723 68
all 724
imp 725 68
= 159 5
imp 727 68
all 728
imp 729 68
+ 561 5
= 614 731
imp 732 68
all 733
imp 734 68
imp 730 735
imp 726 736
+ 580 1
= 738 580
imp 739 68
all 740
imp 741 68
+ 580 17
+ 743 1
+ 580 5
= 744 745
imp 746 68
all 747
imp 748 68
imp 77 749
imp 742 750
all 751
v n7
* 753 216
+ 754 1
= 755 81
imp 756 68
all 757
imp 758 68
+ 754 17
+ 760 1
= 761 104
imp 762 68
all 763
imp 764 68
imp 77 765
imp 759 766
all 767
all 768
spec 113 117 199
spec 769 117 770
spec 752 39 771
spec 737 5 772
spec 71 117 199
mp 721 773 774
mp 163 775 199
mp 688 717 776
= 714 594
= 679 1
imp 779 698
spec 79 714 199
spec 780 594 781
+ 5 357
= 1 551
= 551 1
* 275 5
+ 39 96
* 787 17
= 788 1
* 39 5
+ 790 117
* 39 17
+ 792 115
= 793 1
+ 5 117
+ 17 115
= 796 25
refl 795
law 798
subst 797 117 357 644 799
+ 1 115
= 793 801
spec 41 5 199
refl 791
law 804
subst 802 790 5 803 805
subst 794 795 783 800 806
* 787 1
+ 40 640
= 808 809
+ 39 5
* 811 1
+ 40 44
= 812 813
all 814
spec 65 39 199
spec 815 81 816
spec 810 5 817
subst 789 791 783 807 818
= 551 396
= 141 1
= 1 291
= 291 1
+ 81 0
s 824
+ 96 0
s 826
= 827 318
add0 81
law 829
refl 825
law 831
subst 828 824 81 830 832
addS 81 0
law 834
subst 823 825 473 833 835
refl 289
law 837
subst 822 289 473 836 838
subst 821 289 275 297 839
refl 594
law 841
subst 820 473 275 840 842
subst 785 786 783 819 843
subst 784 594 783 844 842
+ 357 5
spec 635 5 636
+ 1 17
= 679 848
refl 714
law 850
subst 849 117 357 644 851
subst 779 846 783 847 852
subst 779 783 594 845 853
mp 778 782 854
mp 684 777 855
mp 604 678 856
mp 560 598 857
= 495 96
imp 859 68
all 860
imp 861 68
* 96 5
= 569 863
imp 864 68
all 865
imp 866 68
imp 90 867
imp 862 868
s 240
+ 870 1
= 871 216
imp 872 68
all 873
imp 874 68
* 870 17
+ 876 1
* 216 5
= 877 878
imp 879 68
all 880
imp 881 68
imp 77 882
imp 875 883
all 884
s 753
+ 886 1
= 887 81
imp 888 68
all 889
imp 890 68
* 886 17
+ 892 1
= 893 117
imp 894 68
all 895
imp 896 68
imp 77 897
imp 891 898
all 899
all 900
spec 126 473 199
spec 901 17 902
spec 885 5 903
spec 869 1 904
mp 146 905 199
mp 77 906 199
mp 556 858 907
intro 908
intro 909
intro 910
gen 911
gen 912
gen 913
gen 914
mp 176 550 915
intro 916
+ 141 17
+ 918 1
= 919 104
imp 920 68
all 921
imp 922 68
= 148 918
imp 924 68
all 925
imp 926 68
+ 216 81
s 928
+ 929 1
+ 494 81
= 930 931
imp 932 68
all 933
imp 934 68
+ 931 1
= 936 5
imp 937 68
all 938
imp 939 68
= 930 5
imp 941 68
all 942
imp 943 68
imp 940 944
imp 935 945
+ 240 96
s 947
+ 948 1
= 949 17
imp 950 68
all 951
imp 952 68
= 949 5
imp 954 68
all 955
imp 956 68
imp 77 957
imp 953 958
all 959
+ 473 5
s 104
spec 94 962 199
spec 960 961 963
spec 946 25 964
= 962 961
= 147 1
imp 967 944
spec 79 962 199
spec 968 961 969
= 1 918
s 97
= 142 972
spec 11 81 199
spec 973 5 974
refl 961
law 976
subst 971 961 962 975 977
mp 966 970 978
mp 927 965 979
+ 96 5
= 936 981
imp 982 68
all 983
imp 984 68
imp 90 985
imp 862 986
+ 870 17
+ 988 1
+ 216 5
= 989 990
imp 991 68
all 992
imp 993 68
imp 77 994
imp 875 995
all 996
+ 886 17
+ 998 1
= 999 104
imp 1000 68
all 1001
imp 1002 68
imp 77 1003
imp 891 1004
all 1005
all 1006
spec 113 473 199
spec 1007 17 1008
spec 997 5 1009
spec 987 1 1010
mp 146 1011 199
mp 77 1012 199
mp 923 980 1013
intro 1014
intro 1015
gen 1016
gen 1017
gen 1018
gen 1019
mp 158 917 1020
intro 1021
= 301 131
imp 1023 68
all 1024
imp 1025 68
= 130 205
imp 1027 68
all 1028
imp 1029 68
+ 218 1
= 1031 222
imp 1032 68
all 1033
imp 1034 68
+ 222 1
= 1036 5
imp 1037 68
all 1038
imp 1039 68
= 1031 5
imp 1041 68
all 1042
imp 1043 68
imp 1040 1044
imp 1035 1045
+ 242 1
= 1047 17
imp 1048 68
all 1049
imp 1050 68
= 1047 5
imp 1052 68
all 1053
imp 1054 68
imp 77 1055
imp 1051 1056
all 1057
spec 94 259 199
spec 1058 257 1059
spec 1046 239 1060
= 259 257
imp 336 1044
spec 79 259 199
spec 1063 257 1064
mp 1062 1065 348
mp 1030 1061 1066
= 301 358
imp 1068 68
all 1069
imp 1070 68
= 1036 369
imp 1072 68
all 1073
imp 1074 68
imp 378 1040
imp 1075 1076
+ 382 1
= 1078 17
imp 1079 68
all 1080
imp 1081 68
= 1078 5
imp 1083 68
all 1084
imp 1085 68
imp 77 1086
imp 1082 1087
all 1088
spec 94 257 199
spec 1089 397 1090
spec 1077 239 1091
= 278 357
imp 1093 68
all 1094
imp 1095 68
= 282 368
imp 1097 68
all 1098
imp 1099 68
= 1036 422
imp 1101 68
all 1102
imp 1103 68
imp 421 1104
imp 1100 1105
+ 381 1
= 1107 431
imp 1108 68
all 1109
imp 1110 68
+ 436 1
= 1112 439
imp 1113 68
all 1114
imp 1115 68
imp 77 1116
imp 1111 1117
all 1118
+ 447 1
= 1120 81
imp 1121 68
all 1122
imp 1123 68
+ 454 1
= 1125 104
imp 1126 68
all 1127
imp 1128 68
imp 77 1129
imp 1124 1130
all 1131
all 1132
spec 113 256 199
spec 1133 396 1134
spec 1119 81 1135
spec 1106 81 1136
= 282 54
imp 1138 68
all 1139
imp 1140 68
imp 486 1141
imp 86 1142
= 417 81
imp 1144 68
all 1145
imp 1146 68
+ 500 1
= 1148 117
imp 1149 68
all 1150
imp 1151 68
imp 77 1152
imp 1147 1153
all 1154
all 1155
spec 126 5 199
spec 1156 1 1157
spec 124 17 1158
spec 1143 17 1159
mp 77 1160 199
mp 472 1161 518
mp 1096 1137 1162
mp 404 1163 521
mp 1071 1092 1164
mp 363 1165 540
mp 1026 1067 1166
intro 1167
gen 1168
gen 1169
gen 1170
gen 1171
mp 140 1022 1172
intro 1173
= 722 115
imp 1175 68
all 1176
imp 1177 68
= 738 561
imp 1179 68
all 1180
imp 1181 68
+ 357 640
+ 561 1183
= 1184 115
spec 1180 1183 199
+ 368 49
+ 580 1187
= 1188 341
= 1 216
+ 240 17
= 1 1191
refl 990
law 1193
subst 1192 990 96 199 1194
refl 96
law 1196
subst 1190 96 990 1195 1197
* 1191 5
+ 368 1199
+ 580 1200
* 1191 1
= 1201 1202
= 1 81
= 1 981
refl 82
law 1206
subst 1205 82 17 199 1207
refl 17
law 1209
subst 1204 17 82 1208 1210
= 1201 1
* 1 216
+ 357 431
+ 1213 1214
+ 49 1215
* 990 82
* 1191 981
= 1 1218
= 1218 1
+ 5 216
+ 1 81
* 1221 1222
+ 17 240
+ 5 96
* 1224 1225
= 1226 1
+ 49 357
+ 1213 431
+ 1228 1229
+ 256 368
* 5 240
* 96 240
+ 1232 1233
+ 1231 1234
= 1235 1
+ 357 1229
+ 49 1237
+ 368 1234
+ 256 1239
+ 256 1
= 1240 1241
+ 1232 1
+ 368 1243
+ 1232 633
= 1244 1245
+ 431 8
+ 431 1
+ 5 1248
= 1247 1249
all 1250
spec 34 357 199
spec 1251 1213 1252
spec 1246 431 1253
refl 1238
law 1255
subst 1242 1237 1215 1254 1256
+ 1231 1
+ 256 633
= 1258 1259
+ 204 5
+ 1261 1
+ 204 8
= 1262 1263
all 1264
spec 23 49 199
spec 1265 357 1266
spec 1260 1229 1267
subst 1236 1238 1216 1257 1268
* 5 1222
* 216 1222
+ 1270 1271
* 17 1225
* 240 1225
+ 1273 1274
= 1275 1
+ 1228 1271
+ 1231 1274
= 1278 1258
= 1274 1
* 216 1
+ 1281 561
* 240 5
+ 1283 580
= 1284 1
+ 1213 561
+ 1232 580
= 1287 1243
* 240 1
* 1 240
= 1289 1290
spec 51 216 199
spec 1291 81 1292
refl 1286
law 1294
subst 1288 561 431 1293 1295
+ 1 580
= 1284 1297
spec 1291 1 1292
refl 1282
law 1300
subst 1298 1281 1213 1299 1301
subst 1285 1286 1229 1296 1302
* 240 8
+ 1283 1289
= 1304 1305
* 753 8
* 753 5
* 753 1
+ 1308 1309
= 1307 1310
all 1311
spec 59 216 199
spec 1312 1 1313
spec 1306 81 1314
subst 1280 1282 1229 1303 1315
refl 1277
law 1317
subst 1279 1271 1229 1316 1318
+ 1 1274
= 1275 1320
= 1273 1
+ 44 357
+ 54 368
= 1324 634
= 55 396
spec 51 5 199
spec 1326 1 1327
refl 1323
law 1329
subst 1325 44 49 1328 1330
* 81 8
+ 117 340
= 1332 1333
all 1334
spec 59 5 199
spec 1335 1 1336
spec 57 81 1337
subst 1322 1323 1228 1331 1338
refl 1272
law 1340
subst 1321 1270 1228 1339 1341
subst 1276 1277 1230 1319 1342
* 1224 1
+ 55 1289
= 1344 1345
* 104 1
+ 340 44
= 1347 1348
all 1349
spec 65 5 199
spec 1350 216 1351
spec 1346 1222 1352
subst 1227 1272 1230 1343 1353
subst 1227 1230 1216 1269 1354
* 1221 82
* 1224 981
= 1357 1344
spec 295 1 296
refl 1356
law 1360
subst 1358 82 1222 1359 1361
* 1 981
= 1218 1363
+ 240 1
+ 1 240
= 1365 1366
spec 15 216 199
spec 1367 5 1368
refl 1217
law 1370
subst 1364 990 1221 1369 1371
subst 1220 1356 1223 1362 1372
subst 1220 1223 1216 1355 1373
subst 1219 1217 1216 1374 1371
+ 1213 357
+ 49 1376
+ 431 1377
+ 1232 368
+ 256 1379
+ 1233 1380
= 1381 1
+ 431 1376
+ 49 1383
+ 1233 1379
+ 256 1385
= 1386 1241
= 1385 1
+ 431 357
+ 1213 1389
+ 1233 368
+ 1232 1391
= 1392 1243
+ 1233 1
+ 1 1233
= 1394 1395
spec 15 431 199
spec 1396 357 1397
refl 1390
law 1399
subst 1393 1389 1214 1398 1400
+ 1233 1243
+ 1232 1394
= 1402 1403
* 216 753
+ 1405 8
+ 1405 1
+ 5 1407
= 1406 1408
all 1409
spec 34 431 199
spec 1410 1213 1411
spec 1404 357 1412
subst 1388 1390 1215 1401 1413
refl 1384
law 1415
subst 1387 1383 1215 1414 1416
+ 1233 1241
+ 256 1394
= 1418 1419
spec 1410 49 1411
spec 1420 1376 1421
subst 1382 1384 1216 1417 1422
* 990 1
+ 357 1424
+ 431 1425
+ 1233 1200
= 1427 1394
= 1200 1
+ 49 1213
+ 357 1430
+ 256 1232
+ 368 1432
= 1433 1
+ 357 1213
+ 49 1435
+ 368 1232
+ 256 1437
= 1438 1241
spec 635 1213 636
refl 1436
law 1441
subst 1439 1435 1376 1440 1442
+ 368 1241
= 1444 1259
spec 1251 49 1252
spec 1445 1213 1446
subst 1434 1436 1377 1443 1447
= 1200 633
= 1199 1
* 1221 1
* 1224 5
= 1452 1
+ 44 1281
+ 54 1283
= 1455 1
+ 49 1281
+ 256 1283
= 1458 1241
refl 1457
law 1460
subst 1459 1281 1213 1299 1461
+ 1 1283
= 1455 1463
refl 1454
law 1465
subst 1464 44 49 1328 1466
subst 1456 1457 1430 1462 1467
spec 1346 1 1352
subst 1453 1454 1430 1468 1469
= 1199 49
refl 1424
law 1472
subst 1471 990 1221 1369 1473
subst 1450 1451 1430 1470 1474
refl 1425
law 1476
subst 1449 1424 1430 1475 1477
subst 1429 1431 1377 1448 1478
refl 1426
law 1480
subst 1428 1425 1377 1479 1481
+ 1 1200
= 1201 1483
+ 561 1425
refl 1485
law 1486
subst 1484 561 431 1293 1487
subst 1212 1426 1378 1482 1488
subst 1212 1378 1216 1423 1489
subst 1212 1216 1217 1375 1490
subst 1203 82 17 1211 1491
subst 1189 990 96 1198 1492
mp 1185 1186 1493
intro 1494
mp 1182 199 1495
intro 1496
gen 1497
mp 85 199 1498
intro 1499
dne 1500
mp 1178 199 1501
intro 1502
gen 1503
mp 100 199 1504
intro 1505
dne 1506
intro 1507
intro 1508
gen 1509
gen 1510
gen 1511
gen 1512
mp 127 1174 1513
intro 1514
+ 928 1
= 1516 102
imp 1517 68
all 1518
imp 1519 68
+ 947 1
= 1521 928
imp 1522 68
all 1523
imp 1524 68
+ 928 8
= 1526 102
spec 1523 8 199
+ 947 18
= 1529 1222
+ 1191 1
= 1529 1531
= 1529 1
+ 81 216
+ 5 1534
+ 1 1535
+ 990 82
+ 1191 981
= 1 1538
= 1538 1
+ 1221 1222
+ 1224 1225
= 1542 1
+ 1 1534
+ 5 1544
+ 81 8
+ 5 82
= 1546 1547
all 1548
spec 34 5 199
spec 1549 1 1550
spec 32 1534 1551
+ 216 1222
+ 5 1553
+ 240 1225
+ 17 1555
= 1556 25
= 1555 1
+ 1 928
+ 5 947
= 1560 8
spec 1367 81 1368
refl 1559
law 1563
subst 1561 928 1534 1562 1564
+ 240 8
+ 5 1365
= 1566 1567
+ 753 8
+ 753 1
+ 5 1570
= 1569 1571
all 1572
spec 34 216 199
spec 1573 1 1574
spec 1568 81 1575
subst 1558 1559 1544 1565 1576
refl 1554
law 1578
subst 1557 1553 1544 1577 1579
+ 1224 1
+ 17 1365
= 1581 1582
+ 104 1
= 1584 1546
all 1585
spec 23 5 199
spec 1586 216 1587
spec 1583 1222 1588
subst 1543 1554 1545 1580 1589
subst 1543 1545 1536 1552 1590
+ 1221 82
+ 1224 981
= 1593 1581
refl 1592
law 1595
subst 1594 82 1222 1359 1596
+ 1 981
= 1538 1598
refl 1537
law 1600
subst 1599 990 1221 1369 1601
subst 1540 1592 1541 1597 1602
subst 1540 1541 1536 1591 1603
subst 1539 1537 1536 1604 1601
+ 1534 13
+ 96 240
+ 5 17
+ 1607 1608
= 1609 1
+ 1 1221
+ 81 1611
+ 5 1224
+ 96 1613
= 1614 1
+ 81 1221
+ 1 1616
+ 96 1224
+ 5 1618
= 1619 8
+ 96 25
+ 17 97
= 1621 1622
+ 216 8
+ 5 417
= 1624 1625
all 1626
spec 34 81 199
spec 1627 5 1628
spec 1623 216 1629
refl 1617
law 1631
subst 1620 1616 1535 1630 1632
+ 96 8
+ 5 97
= 1634 1635
spec 1627 1 1628
spec 1636 1221 1637
subst 1615 1617 1536 1633 1638
+ 216 13
+ 81 1640
+ 240 1608
+ 96 1642
= 1643 97
= 1642 1
+ 1 990
+ 5 1191
= 1647 8
refl 1646
law 1649
subst 1648 990 1221 1369 1650
spec 1568 5 1575
subst 1645 1646 1611 1651 1652
refl 1641
law 1654
subst 1644 1640 1611 1653 1655
+ 1607 1
+ 96 1365
= 1657 1658
+ 990 1
= 1660 1624
all 1661
spec 23 81 199
spec 1662 216 1663
spec 1659 13 1664
subst 1610 1641 1612 1656 1665
subst 1610 1612 1536 1639 1666
+ 1534 8
+ 1607 18
= 1669 1657
= 25 848
spec 15 5 199
spec 1671 1 1672
refl 1668
law 1674
subst 1670 8 13 1673 1675
+ 1 18
= 1529 1677
refl 1526
law 1679
subst 1678 928 1534 1562 1680
subst 1533 1668 1606 1676 1681
subst 1533 1606 1536 1667 1682
subst 1533 1536 1537 1605 1683
subst 1532 82 17 1211 1684
subst 1530 990 96 1198 1685
mp 1527 1528 1686
intro 1687
mp 1525 199 1688
intro 1689
gen 1690
mp 85 199 1691
intro 1692
dne 1693
mp 1520 199 1694
intro 1695
gen 1696
mp 100 199 1697
intro 1698
dne 1699
intro 1700
intro 1701
gen 1702
gen 1703
gen 1704
gen 1705
mp 114 1515 1706
intro 1707
= 97 17
imp 1709 68
all 1710
imp 1711 68
= 1634 17
spec 1145 8 199
+ 216 18
= 1715 1
= 1715 13
= 1 96
+ 216 17
= 1 1719
refl 981
law 1721
subst 1720 981 81 199 1722
refl 81
law 1724
subst 1718 81 981 1723 1725
+ 1 1225
+ 981 1
+ 1719 5
= 1 1729
= 1729 1
+ 1225 1
+ 17 216
+ 1733 5
= 1734 1
+ 5 294
spec 32 96 1551
+ 17 990
= 1738 25
+ 1 216
= 417 1740
spec 15 96 199
spec 1741 1 1742
refl 1635
law 1744
subst 1739 97 294 1743 1745
+ 1733 1
+ 17 417
= 1747 1748
spec 1586 96 1587
spec 1749 1 1750
subst 1735 1635 1736 1746 1751
subst 1735 1736 1727 1737 1752
= 1729 13
spec 1741 5 1742
refl 1728
law 1756
subst 1754 981 1225 1755 1757
subst 1731 1732 1727 1753 1758
subst 1730 1728 1727 1759 1757
+ 96 13
+ 216 1608
= 1762 1
+ 5 1719
= 1764 8
refl 1598
law 1766
subst 1765 981 1225 1755 1767
all 1568
spec 34 96 199
spec 1769 1 1770
spec 1626 5 1771
subst 1763 1598 1727 1768 1772
= 1715 417
refl 1634
law 1775
subst 1774 8 13 1673 1776
subst 1716 1761 1727 1773 1777
subst 1716 1727 1728 1760 1778
subst 1717 981 81 1726 1779
subst 1716 82 17 1211 1780
mp 1713 1714 1781
intro 1782
mp 1147 199 1783
intro 1784
gen 1785
mp 85 199 1786
intro 1787
dne 1788
mp 1712 199 1789
intro 1790
gen 1791
mp 85 199 1792
intro 1793
dne 1794
intro 1795
intro 1796
gen 1797
gen 1798
gen 1799
mp 95 1708 1800
intro 1801
+ 5 0
= 1803 1
spec 75 0 199
+ 17 0
= 1806 1
add0 5
law 1808
subst 1807 5 1 199 1809
mp 1804 1805 1810
intro 1811
intro 1812
gen 1813
gen 1814
mp 80 1802 1815
intro 1816
+ 1 0
= 1818 1
spec 69 0 199
add0 1
law 1821
mp 1819 1820 1822
intro 1823
gen 1824
mp 72 1817 1825
intro 1826
+ 81 17
* 1828 5
= 1829 1
* 1 18
* 5 1828
= 1832 1
+ 396 49
+ 357 256
= 1835 1
+ 55 49
+ 117 256
+ 117 1
= 1838 1839
spec 51 1 199
spec 50 5 1841
refl 1837
law 1843
subst 1840 49 44 1842 1844
+ 1 256
= 1835 1846
spec 50 17 1841
refl 1834
law 1849
subst 1847 396 55 1848 1850
subst 1836 1837 62 1845 1851
* 5 82
+ 357 44
= 1853 1854
spec 59 1 199
spec 58 17 1856
spec 1855 5 1857
subst 1833 1834 62 1852 1858
* 1828 1
* 1 1828
= 1860 1861
spec 51 18 199
spec 1862 1 1863
subst 1830 1831 62 1859 1864
gen 1865
gen 1866
gen 1867
mp 66 1827 1868
intro 1869
+ 5 318
* 17 1871
* 17 318
+ 54 1873
= 1872 1874
imp 57 1875
all 1876
* 5 1818
* 5 0
+ 44 1879
= 1878 1880
ind 57
* 17 1803
= 1883 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1887 1888
* 17 0
= 1 1890
mul0 5
law 1892
refl 1879
law 1894
subst 1891 1879 0 1893 1895
refl 1886
law 1897
subst 1889 0 1879 1896 1898
= 1 1887
add0 44
law 1901
subst 1900 1886 44 1902 1898
subst 1885 1886 1880 1899 1903
= 1883 55
refl 1878
law 1906
subst 1905 1818 1 1822 1907
subst 1884 44 1880 1904 1908
mp 1881 1882 1909
+ 17 6
* 81 1911
= 1912 1
* 17 9
s 18
* 81 1915
= 1916 1
+ 53 17
* 81 18
+ 1919 81
= 1920 1
+ 56 17
+ 128 117
+ 1923 81
= 1924 1
+ 55 17
+ 54 1926
+ 117 81
+ 128 1928
+ 128 1
= 1929 1930
* 81 6
= 1 1932
mulS 17 1
law 1934
refl 1873
law 1936
subst 1933 1873 1926 1935 1937
refl 1927
law 1939
subst 1931 1926 1873 1938 1940
+ 1923 1
+ 128 1839
= 1942 1943
+ 217 5
+ 1945 1
+ 217 8
= 1946 1947
all 1948
spec 23 54 199
spec 1949 55 1950
spec 1944 17 1951
subst 1925 1927 1874 1941 1952
= 1920 1222
refl 1918
law 1955
subst 1954 53 56 199 1956
subst 1921 1922 1874 1953 1957
mulS 17 8
law 1959
subst 1917 1918 1874 1958 1960
= 1912 340
addS 5 1
law 1963
refl 1872
law 1965
subst 1962 1871 9 1964 1966
subst 1913 1914 1874 1961 1967
intro 1968
gen 1969
mp 1877 1910 1970
gen 1971
gen 1972
mp 60 1870 1973
intro 1974
* 5 318
* 318 5
= 1976 1977
imp 50 1978
all 1979
* 1 0
= 1981 36
ind 50
= 1879 1
* 0 5
= 1 1985
spec 37 1 199
refl 36
law 1988
subst 1986 36 0 1987 1989
mul0 1
law 1991
subst 1984 0 36 1990 1992
mp 1982 1983 1993
* 17 6
= 1995 1
+ 44 5
+ 54 17
= 1998 1
+ 49 5
* 6 17
= 1 2001
spec 47 1 199
spec 46 5 2003
refl 1977
law 2005
subst 2002 1977 2000 2004 2006
= 1998 848
refl 1997
law 2009
subst 2008 44 49 199 2010
subst 1999 2000 1977 2007 2011
mulS 5 1
law 2013
subst 1996 1997 1977 2012 2014
intro 2015
gen 2016
mp 1980 1994 2017
gen 2018
mp 52 1975 2019
intro 2020
* 6 318
+ 1976 318
= 2022 2023
imp 46 2024
all 2025
* 318 0
+ 1981 0
= 2027 2028
ind 46
* 6 0
= 2031 1
= 0 1
+ 1879 0
= 1 2034
add0 1981
law 2036
refl 2028
law 2038
subst 2035 2028 1981 2037 2039
= 1 1879
refl 1981
law 2042
subst 2041 1981 0 1992 2043
subst 2033 1981 2028 2040 2044
mul0 318
law 2046
subst 2032 0 2028 2045 2047
mp 2029 2030 2048
* 181 6
= 2050 1
+ 43 6
* 181 5
+ 2053 181
= 2054 1
+ 45 6
+ 54 5
+ 2057 181
= 2058 1
+ 45 5
s 2060
+ 2057 17
s 2062
= 2063 1
+ 1997 1
s 2065
+ 1998 5
s 2067
= 2068 1
+ 1997 318
+ 1998 6
+ 1 6
= 2071 2072
= 1 1995
refl 1976
law 2075
subst 2074 1976 1997 2014 2076
refl 2070
law 2078
subst 2073 1997 1976 2077 2079
= 1 2071
addS 1997 1
law 2082
subst 2081 2070 2066 2083 2079
subst 2069 2070 2023 2080 2084
= 2063 318
+ 2057 1
+ 1888 5
= 2087 2088
+ 128 5
+ 2090 1
+ 1930 5
= 2091 2092
all 2093
spec 29 44 199
spec 2094 1 2095
spec 2089 5 2096
refl 2061
law 2098
subst 2086 2060 2065 2097 2099
subst 2064 2066 2023 2085 2100
addS 45 5
law 2102
subst 2059 2061 2023 2101 2103
+ 1 181
= 2054 2105
refl 2052
law 2107
subst 2106 43 45 199 2108
subst 2055 2056 2023 2104 2109
mulS 6 1
law 2111
subst 2051 2052 2023 2110 2112
intro 2113
gen 2114
mp 2026 2049 2115
gen 2116
mp 48 2021 2117
intro 2118
* 39 318
= 2120 318
imp 41 2121
all 2122
* 39 0
= 2124 0
ind 41
mul0 39
law 2127
mp 2125 2126 2128
* 39 6
= 2130 1
+ 40 39
+ 790 39
= 2133 1
+ 40 0
s 2135
+ 790 0
s 2137
= 2138 1
s 40
s 790
= 2141 318
refl 2140
law 2143
subst 2142 40 1 199 2144
= 2138 318
add0 40
law 2147
refl 2136
law 2149
subst 2146 2135 40 2148 2150
subst 2139 2140 318 2145 2151
addS 40 0
law 2153
subst 2134 2136 318 2152 2154
mulS 39 1
law 2156
subst 2131 2132 318 2155 2157
intro 2158
gen 2159
mp 2123 2129 2160
mp 42 2119 2161
intro 2162
* 0 318
= 2164 0
imp 37 2165
all 2166
* 0 0
= 2168 0
ind 37
mul0 0
law 2171
mp 2169 2170 2172
* 0 6
= 2174 1
+ 36 0
+ 1985 0
= 2177 1
add0 36
law 2179
subst 2178 36 0 199 2180
mulS 0 1
law 2182
subst 2175 2176 0 2181 2183
intro 2184
gen 2185
mp 2167 2173 2186
mp 38 2163 2187
intro 2188
+ 81 18
= 2190 1
+ 1828 5
= 2192 1
+ 1608 1
+ 17 81
+ 2195 1
+ 17 82
= 2196 2197
spec 1586 17 1587
spec 2198 1 2199
= 2192 13
= 82 1222
spec 15 17 199
spec 2202 5 2203
refl 19
law 2205
subst 2201 18 1608 2204 2206
subst 2193 2194 31 2200 2207
= 1 2192
+ 1828 1
+ 81 25
= 2210 2211
= 1728 1634
all 2213
spec 23 17 199
spec 2214 5 2215
spec 2212 1 2216
subst 2209 19 20 2217 2206
subst 2191 19 31 2208 2218
gen 2219
gen 2220
gen 2221
mp 35 2189 2222
intro 2223
+ 17 13
+ 104 17
= 1 2226
spec 2214 1 2215
spec 1585 5 2228
refl 26
law 2230
subst 2227 26 2225 2229 2231
= 2190 82
refl 20
law 2234
subst 2233 8 13 1673 2235
subst 2191 2225 26 2232 2236
subst 2193 20 26 2237 2217
gen 2238
gen 2239
gen 2240
mp 30 2224 2241
intro 2242
+ 18 318
+ 17 1871
= 2244 2245
imp 21 2246
all 2247
+ 8 0
+ 5 1818
= 2249 2250
ind 21
+ 18 0
= 2253 1
= 18 25
= 1 1803
refl 1818
law 2257
subst 2256 1818 1 1822 2258
refl 8
law 2260
subst 2255 1 1818 2259 2261
add0 8
law 2263
subst 2254 8 2250 2262 2264
mp 2251 2252 2265
+ 1828 6
= 2267 1
s 19
s 2192
= 2270 1
s 20
s 2190
= 2273 1
+ 17 9
+ 81 1915
= 2276 82
= 1 1911
refl 1871
law 2279
subst 2278 1871 9 1964 2280
refl 2275
law 2282
subst 2277 9 1871 2281 2283
= 1 2276
addS 17 8
law 2286
subst 2285 2275 2272 2287 2283
subst 2274 2275 2245 2284 2288
= 2270 318
refl 2269
law 2291
subst 2290 19 20 199 2292
subst 2271 2272 2245 2289 2293
addS 18 1
law 2295
subst 2268 2269 2245 2294 2296
intro 2297
gen 2298
mp 2248 2266 2299
gen 2300
gen 2301
mp 24 2243 2302
intro 2303
+ 318 5
= 1871 2305
imp 14 2306
all 2307
= 1818 2
ind 14
+ 0 5
= 1 2311
spec 3 1 199
refl 2
law 2314
subst 2312 2 1 2313 2315
subst 1804 1 2 2316 1822
mp 2309 2310 2317
= 1911 1
= 1915 1
s 13
+ 6 17
= 1 2322
spec 11 1 199
spec 10 5 2324
refl 2305
law 2326
subst 2323 2305 2321 2325 2327
= 1915 318
refl 9
law 2330
subst 2329 8 13 199 2331
subst 2320 2321 2305 2328 2332
subst 2319 9 2305 2333 1964
intro 2334
gen 2335
mp 2308 2318 2336
gen 2337
mp 16 2304 2338
intro 2339
+ 6 318
s 1871
= 2341 2342
imp 10 2343
all 2344
+ 318 0
s 1818
= 2346 2347
ind 10
+ 6 0
= 2350 1
= 6 318
refl 318
law 2353
subst 2352 1 1818 2259 2354
add0 318
law 2356
subst 2351 318 2347 2355 2357
mp 2348 2349 2358
+ 181 6
= 2360 1
s 7
+ 181 5
s 2363
= 2364 1
s 9
s 1915
= 2367 318
refl 2366
law 2369
subst 2368 9 1871 2281 2370
= 2364 318
refl 2362
law 2373
subst 2372 7 9 199 2374
subst 2365 2366 2342 2371 2375
addS 6 1
law 2377
subst 2361 2362 2342 2376 2378
intro 2379
gen 2380
mp 2345 2359 2381
gen 2382
mp 12 2340 2383
intro 2384
+ 0 318
= 2386 318
imp 3 2387
all 2388
+ 0 0
= 2390 0
ind 3
add0 0
law 2393
mp 2391 2392 2394
+ 0 6
= 2396 1
s 2
s 2311
= 2399 318
refl 2398
law 2401
subst 2400 2 1 199 2402
addS 0 1
law 2404
subst 2397 2398 318 2403 2405
intro 2406
gen 2407
mp 2389 2395 2408
mp 4 2385 2409"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 19
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 19 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((n0 + (n1 * n2)) + n4) = (n0 + (n1 * n3))) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n0 + (n1 * n2))) + n4) = (n0 + (n1 * n3))) → False)) → False))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∃ n4 : Nat, (((n0 + (n1 * n2)) + n4) = (n0 + (n1 * n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n0 + (n1 * n2))) + n4) = (n0 + (n1 * n3))))))))))) :=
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
