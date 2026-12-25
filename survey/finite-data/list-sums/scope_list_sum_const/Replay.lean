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
+ 83 2
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
* 1 4
s 101
= 32 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 6
= 91 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 25 91
imp 116 10
all 117
imp 118 10
* 24 26
s 120
= 32 121
imp 122 10
all 123
imp 124 10
* 2 121
+ 126 6
= 33 127
imp 128 10
all 129
imp 130 10
imp 131 10
imp 125 132
imp 133 10
+ 6 4
s 135
+ 136 2
s 24
* 138 26
s 139
= 137 140
imp 141 10
all 142
imp 143 10
* 2 140
+ 145 135
= 33 146
imp 147 10
all 148
imp 149 10
imp 150 10
imp 144 151
imp 152 10
imp 134 153
imp 119 154
all 155
all 156
* 14 6
= 2 158
imp 157 159
imp 115 160
imp 100 161
all 162
all 163
all 164
all 165
all 166
imp 167 10
imp 81 168
imp 169 10"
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
* 51 127
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 364 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
+ 5 127
s 732
+ 733 1
s 168
* 735 512
s 736
= 734 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 732
= 519 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
imp 528 750
imp 511 751
all 752
all 753
= 1 69
imp 754 755
imp 624 756
imp 731 757
all 758
all 759
all 760
all 761
all 762
hyp
mp 716 764 764
mp 763 765 764
intro 766
intro 767
* 5 112
s 769
+ 770 1
* 6 364
s 772
= 771 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 769
= 512 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
imp 363 786
all 787
s 348
+ 789 1
= 790 428
imp 791 89
all 792
imp 793 89
+ 461 348
= 364 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 794 800
imp 801 89
* 561 364
s 803
= 169 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 17
= 512 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
= 7 804
imp 818 89
all 819
imp 820 89
+ 809 5
= 512 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 829 104
imp 817 830
* 563 512
s 832
= 169 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 17
= 519 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
= 7 833
imp 847 89
all 848
imp 849 89
+ 838 5
= 519 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 850 856
imp 857 89
imp 858 104
imp 846 859
all 860
* 283 519
s 862
= 169 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 17
= 690 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
= 7 863
imp 877 89
all 878
imp 879 89
+ 868 5
= 690 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 880 886
imp 887 89
imp 888 104
imp 876 889
all 890
all 891
v n9
= 893 462
imp 894 89
all 895
imp 896 89
imp 897 89
imp 460 898
imp 899 89
= 893 617
imp 901 89
all 902
imp 903 89
imp 904 89
imp 616 905
imp 906 89
imp 907 104
imp 900 908
all 909
all 910
all 911
spec 630 127 764
spec 912 112 913
spec 892 17 914
spec 861 1 915
spec 831 69 916
mp 624 917 764
= 113 112
imp 919 89
all 920
imp 921 89
spec 787 17 764
spec 92 17 764
mp 922 923 924
mp 802 918 925
intro 926
= 7 127
imp 928 89
all 929
imp 930 89
* 6 112
s 932
+ 933 1
s 6
* 935 364
s 936
= 934 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 932
= 512 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 931 950
imp 787 951
all 952
= 2 112
imp 954 89
all 955
imp 956 89
* 0 17
s 958
+ 959 1
= 960 718
imp 961 89
all 962
imp 963 89
+ 723 958
= 364 965
imp 966 89
all 967
imp 968 89
imp 969 89
imp 964 970
imp 971 89
imp 957 972
ind 787
* 51 364
s 975
= 7 976
imp 977 89
all 978
imp 979 89
* 1 976
+ 981 5
= 512 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 980 987
imp 988 89
* 0 5
= 1 958
spec 49 5 764
refl 990
law 993
subst 991 990 0 992 994
subst 989 0 990 995 764
intro 996
mp 973 974 997
= 7 737
imp 999 89
all 1000
imp 1001 89
+ 742 5
= 519 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1002 1008
imp 1009 89
* 1 17
+ 1011 17
* 193 17
= 1 932
= 932 1
* 216 17
+ 51 5
* 1017 112
= 1018 1
+ 17 1011
+ 1 112
= 113 1021
spec 15 17 764
spec 1022 1011 1023
* 51 17
+ 1025 1011
* 51 112
+ 1027 769
+ 1 769
= 1028 1029
spec 56 17 764
refl 1026
law 1032
subst 1030 1025 17 1031 1033
* 1017 1
+ 55 59
= 1035 1036
all 1037
spec 80 51 764
spec 1038 1 1039
spec 1037 17 1040
subst 1019 1026 1020 1034 1041
subst 1019 1020 1012 1024 1042
* 1 112
= 932 1044
= 6 1
+ 1 51
spec 15 1 764
spec 14 51 1048
+ 5 51
= 1 1050
= 1050 1
+ 1 0
s 1053
+ 5 0
s 1055
= 1056 193
add0 1
law 1058
refl 1054
law 1060
subst 1057 1053 1 1059 1061
addS 1 0
law 1063
subst 1052 1054 193 1062 1064
refl 1047
law 1066
subst 1051 1047 193 1065 1067
subst 1046 1047 216 1049 1068
refl 1013
law 1070
subst 1045 193 216 1069 1071
subst 1015 1016 1012 1043 1072
subst 1014 1013 1012 1073 1071
+ 5 364
s 1075
+ 1076 1
* 735 519
s 1078
= 1077 1079
imp 1080 89
all 1081
imp 1082 89
* 1 1079
+ 1084 1075
= 690 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1083 1090
imp 1091 89
imp 699 1092
imp 683 1093
all 1094
spec 1095 1 764
spec 752 1011 1096
mp 931 1097 764
= 25 168
imp 1099 89
all 1100
imp 1101 89
imp 186 108
imp 1102 1103
spec 125 1 764
spec 124 193 1105
spec 1104 112 1106
spec 102 1 764
mp 102 1107 1108
mp 931 1109 764
mp 363 764 1110
mp 786 1098 1111
subst 1010 1012 1013 1074 1112
intro 1113
intro 1114
gen 1115
mp 953 998 1116
mp 788 927 1117
intro 1118
intro 1119
intro 1120
gen 1121
gen 1122
gen 1123
gen 1124
gen 1125
mp 763 768 1126
intro 1127
imp 363 268
imp 229 1129
all 1130
+ 364 17
+ 1132 1
= 1133 5
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
imp 1140 89
imp 229 1141
imp 1142 89
imp 1143 89
all 1144
+ 512 112
+ 1146 1
= 1147 5
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 271 1152
imp 1153 89
imp 1154 89
imp 229 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
spec 281 113 764
spec 1160 5 1161
* 563 5
s 1163
= 562 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 127
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
= 169 519
imp 1178 89
all 1179
imp 1180 89
* 168 690
s 1182
= 7 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 5
= 893 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1196 325
imp 1181 1197
all 1198
all 1199
imp 1200 89
imp 1177 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 699 650
imp 683 1210
all 1211
all 1212
imp 1213 89
all 1214
+ 364 1
= 1216 5
imp 1217 89
all 1218
imp 1219 89
= 8 364
imp 1221 89
all 1222
imp 1223 89
imp 1224 268
imp 229 1225
all 1226
+ 512 1
= 1228 5
imp 1229 89
all 1230
imp 1231 89
imp 1196 650
imp 1181 1233
all 1234
all 1235
imp 1236 89
all 1237
imp 1238 89
imp 1232 1239
imp 1227 1240
imp 229 1241
+ 519 1
= 1243 5
imp 1244 89
all 1245
imp 1246 89
* 168 893
s 1248
= 7 1249
imp 1250 89
all 1251
imp 1252 89
v n10
* 1 1249
+ 1255 5
= 1254 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1253 1261
imp 1262 89
imp 1263 650
imp 511 1264
all 1265
all 1266
imp 1267 89
all 1268
imp 1269 89
imp 1247 1270
imp 271 1271
imp 229 1272
all 1273
+ 690 1
= 1275 5
imp 1276 89
all 1277
imp 1278 89
v n11
= 1280 521
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 518 1285
imp 1286 89
imp 1287 650
imp 511 1288
all 1289
all 1290
imp 1291 89
all 1292
imp 1293 89
imp 1279 1294
imp 271 1295
imp 229 1296
all 1297
all 1298
spec 663 127 764
spec 1299 112 1300
spec 1274 17 1301
spec 1242 1 1302
mp 229 1303 764
mp 1131 1304 764
= 1216 1132
imp 1306 89
all 1307
imp 1308 89
= 1228 1146
imp 1310 89
all 1311
imp 1312 89
imp 1151 1232
imp 1313 1314
= 1243 17
imp 1316 89
all 1317
imp 1318 89
imp 108 1247
imp 1319 1320
all 1321
+ 127 5
spec 125 127 764
spec 1322 1323 1324
spec 1315 1 1325
= 1323 1323
spec 1307 5 764
refl 1323
law 1329
mp 1327 1328 1330
intro 1331
mp 1309 1326 1332
mp 1137 1333 764
mp 1220 1305 1334
+ 563 1
s 512
* 1337 5
s 1338
= 1336 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 364
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
= 169 690
imp 1353 89
all 1354
imp 1355 89
imp 1263 325
imp 1356 1357
all 1358
all 1359
imp 1360 89
imp 1352 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
* 563 112
s 1370
= 562 1371
imp 1372 89
all 1373
imp 1374 89
* 1 1371
+ 1376 127
= 5 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1375 1382
imp 1383 89
= 7 381
imp 1385 89
all 1386
imp 1387 89
* 1 381
+ 1389 5
= 127 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
= 112 1390
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1388 1402
imp 1403 89
imp 1397 1404
imp 1181 1405
all 1406
all 1407
imp 1408 89
imp 1384 1409
imp 1410 89
imp 1411 89
all 1412
imp 1224 416
imp 229 1414
all 1415
= 8 512
imp 1417 89
all 1418
imp 1419 89
imp 1420 497
imp 229 1421
all 1422
* 1337 127
s 1424
= 169 1425
imp 1426 89
all 1427
imp 1428 89
* 1 1425
+ 1430 17
= 5 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
imp 1429 1436
imp 1437 89
= 364 521
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 518 1443
imp 1444 89
imp 1445 535
imp 1356 1446
all 1447
all 1448
imp 1449 89
imp 1438 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 264 1455
imp 1423 1456
imp 493 1457
imp 264 368
imp 229 1459
all 1460
= 169 384
imp 1462 89
all 1463
imp 1464 89
* 1 384
+ 1466 17
= 5 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
= 512 692
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 689 1479
imp 1480 89
= 112 692
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 689 1486
imp 1487 89
imp 1481 1488
imp 511 1489
all 1490
all 1491
imp 1492 89
imp 1474 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 363 1498
imp 1461 1499
imp 359 1500
all 1501
spec 551 1 764
spec 550 5 1503
spec 1502 112 1504
spec 1458 17 1505
mp 225 1506 764
mp 1416 1507 764
= 1147 17
imp 1509 89
all 1510
imp 1511 89
= 113 1146
imp 1513 89
all 1514
imp 1515 89
+ 519 127
= 128 1517
imp 1518 89
all 1519
imp 1520 89
+ 1517 1
= 1522 5
imp 1523 89
all 1524
imp 1525 89
imp 1526 635
imp 1521 1527
= 1216 17
imp 1529 89
all 1530
imp 1531 89
imp 108 1220
imp 1532 1533
all 1534
spec 125 17 764
spec 1535 1132 1536
spec 1528 5 1537
+ 17 364
= 1539 1132
spec 1514 364 764
spec 1022 364 1023
mp 1540 1541 1542
intro 1543
mp 1516 1538 1544
mp 1512 1545 764
mp 117 1508 1546
+ 1337 1
s 519
* 1549 5
s 1550
= 1548 1551
imp 1552 89
all 1553
imp 1554 89
* 1 1551
+ 1556 512
= 17 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
imp 1555 1562
imp 1563 89
= 169 893
imp 1565 89
all 1566
imp 1567 89
* 168 1254
s 1569
= 7 1570
imp 1571 89
all 1572
imp 1573 89
* 1 1570
+ 1575 5
= 1280 1576
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
imp 1574 1581
imp 1582 89
imp 1583 325
imp 1568 1584
all 1585
all 1586
imp 1587 89
imp 1564 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
spec 1594 1 764
imp 1196 1404
imp 1181 1598
all 1599
all 1600
imp 1601 89
imp 1384 1602
imp 1603 89
spec 1364 17 764
mp 1384 764 764
= 665 690
imp 1607 89
all 1608
imp 1609 89
* 283 512
s 1611
= 7 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 5
= 364 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
= 127 1618
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1616 1630
imp 1631 89
imp 1625 1632
imp 1610 1633
= 364 692
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 689 1639
imp 1640 89
imp 1481 1641
imp 1568 1642
all 1643
spec 1644 5 764
spec 1634 1 1645
mp 1181 1646 764
* 283 893
s 1648
= 7 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 5
= 1254 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 1625
imp 1610 1663
imp 1583 1481
imp 1568 1665
all 1666
spec 1667 5 764
spec 1664 1 1668
mp 1181 1669 764
mp 1196 1670 764
mp 1397 1647 1671
intro 1672
intro 1673
gen 1674
gen 1675
mp 1601 1606 1676
intro 1677
mp 1604 1605 1678
intro 1679
mp 1366 1597 1680
intro 1681
intro 1682
mp 1408 764 764
intro 1684
intro 1685
mp 1410 764 1686
intro 1687
dne 1688
mp 1408 1683 1689
intro 1690
intro 1606
intro 1692
mp 1410 764 1693
intro 1694
dne 1695
mp 1384 1691 1696
intro 1697
mp 1411 1698 764
mp 1596 764 1699
intro 1700
gen 1701
mp 1413 1547 1702
intro 1703
dne 1704
mp 1369 764 1705
intro 1706
gen 1707
mp 1215 1335 1708
intro 1709
dne 1710
intro 1711
mp 1137 764 764
intro 1713
intro 1714
mp 1139 764 1715
intro 1716
dne 1717
mp 1137 1712 1718
intro 1719
mp 1131 764 764
intro 1721
intro 1722
mp 1139 764 1723
intro 1724
dne 1725
mp 1131 1720 1726
intro 1727
mp 1140 764 764
intro 1729
intro 1730
mp 1142 764 1731
intro 1732
dne 1733
mp 1140 1728 1734
intro 1735
mp 229 764 764
intro 1737
intro 1738
mp 1142 764 1739
intro 1740
dne 1741
mp 229 1736 1742
intro 1743
mp 1143 1744 764
mp 1209 764 1745
intro 1746
gen 1747
mp 1145 1162 1748
intro 1749
dne 1750
gen 1751
gen 1752
gen 1753
gen 1754
mp 716 1128 1755
intro 1756
= 169 127
imp 1758 89
all 1759
imp 1760 89
imp 699 1404
imp 1761 1762
all 1763
all 1764
imp 1765 89
all 1766
imp 1767 89
imp 264 1768
all 1769
= 25 17
imp 1771 89
all 1772
imp 1773 89
spec 1769 5 764
spec 92 5 764
mp 1774 1775 1776
intro 1777
= 169 561
imp 1779 89
all 1780
imp 1781 89
imp 1782 1762
all 1783
all 1784
imp 1785 89
all 1786
imp 1787 89
imp 423 1788
imp 1769 1789
all 1790
= 2 17
imp 1792 89
all 1793
imp 1794 89
= 169 0
imp 1796 89
all 1797
imp 1798 89
imp 1799 651
all 1800
all 1801
imp 1802 89
all 1803
imp 1804 89
imp 1795 1805
ind 1769
= 512 1390
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1388 1812
imp 1813 89
= 0 318
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 307 1819
imp 1820 89
imp 1814 1821
imp 1799 1822
all 1823
all 1824
spec 1803 0 764
= 169 17
imp 1827 89
all 1828
imp 1829 89
spec 181 5 764
= 665 0
imp 1832 89
all 1833
imp 1834 89
= 665 5
imp 1836 89
all 1837
imp 1838 89
imp 97 1839
imp 1835 1840
= 562 17
imp 1842 89
all 1843
imp 1844 89
= 562 5
imp 1846 89
all 1847
imp 1848 89
imp 108 1849
imp 1845 1850
all 1851
spec 125 6 764
spec 1852 0 1853
spec 1841 5 1854
mp 1799 1855 764
spec 97 5 764
mp 1795 1856 1857
mp 1830 1831 1858
intro 1859
dne 1860
intro 1861
intro 1862
gen 1863
gen 1864
mp 1825 1826 1865
intro 1866
intro 1867
mp 1806 1807 1868
mp 264 764 764
= 169 563
imp 1871 89
all 1872
imp 1873 89
imp 1196 535
imp 1874 1875
all 1876
all 1877
imp 1878 89
all 1879
imp 1880 89
= 519 1618
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1616 1886
imp 1887 89
imp 1888 89
all 1889
imp 699 89
all 1891
imp 1892 89
= 893 318
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 307 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
all 1903
spec 335 364 764
spec 1904 127 1905
spec 1893 5 1906
= 169 1337
imp 1908 89
all 1909
imp 1910 89
imp 1263 1488
imp 1911 1912
all 1913
all 1914
imp 1915 89
all 1916
imp 1917 89
= 5 810
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 808 1923
imp 1924 89
imp 1641 1488
imp 683 1926
all 1927
all 1928
imp 1929 89
imp 1925 1930
imp 1931 89
imp 1932 89
all 1933
= 216 364
imp 1935 89
all 1936
imp 1937 89
= 59 512
imp 1939 89
all 1940
imp 1941 89
imp 1224 1942
imp 229 1943
all 1944
= 5 839
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 837 1950
imp 1951 89
= 512 1189
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1187 1957
imp 1958 89
= 112 1189
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1187 1964
imp 1965 89
imp 1959 1966
imp 1181 1967
all 1968
all 1969
imp 1970 89
imp 1952 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1224 1976
imp 1945 1977
imp 1938 1978
= 216 512
imp 1980 89
all 1981
imp 1982 89
= 59 519
imp 1984 89
all 1985
imp 1986 89
imp 264 1987
imp 229 1988
all 1989
= 5 869
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 867 1995
imp 1996 89
= 519 1256
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1253 2002
imp 2003 89
= 112 1256
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 1253 2009
imp 2010 89
imp 2004 2011
imp 511 2012
all 2013
all 2014
imp 2015 89
imp 1997 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 1420 2021
imp 1990 2022
imp 1983 2023
all 2024
= 690 521
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 518 2030
imp 2031 89
imp 2032 535
imp 511 2033
all 2034
all 2035
imp 2036 89
imp 507 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 264 2042
imp 500 2043
imp 493 2044
all 2045
all 2046
spec 551 5 764
spec 2047 112 2048
spec 2025 17 2049
spec 1979 1 2050
mp 359 2051 764
= 8 519
imp 2053 89
all 2054
imp 2055 89
imp 2056 1942
imp 229 2057
spec 2058 1 764
mp 229 2059 764
= 128 512
imp 2061 89
all 2062
imp 2063 89
= 25 364
imp 2065 89
all 2066
imp 2067 89
imp 1220 108
imp 2068 2069
spec 124 112 1105
spec 2070 364 2071
mp 363 2072 764
mp 2064 2073 764
mp 1420 2060 2074
intro 2075
intro 2076
gen 2077
mp 371 2052 2078
= 1243 127
imp 2080 89
all 2081
imp 2082 89
= 25 690
imp 2084 89
all 2085
imp 2086 89
imp 1279 108
imp 2087 2088
spec 124 512 1105
spec 2089 112 2090
* 561 519
s 2092
= 7 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 5
= 690 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
= 8 690
imp 2107 89
all 2108
imp 2109 89
imp 2106 2110
= 8 893
imp 2112 89
all 2113
imp 2114 89
imp 1196 2115
all 2116
= 1254 318
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 307 2122
imp 2123 89
= 8 1254
imp 2125 89
all 2126
imp 2127 89
imp 2124 2128
all 2129
all 2130
spec 556 512 764
spec 2131 364 2132
spec 2117 17 2133
spec 2111 1 2134
mp 1888 2135 764
mp 2056 2091 2136
mp 2083 2137 764
mp 363 2079 2138
= 169 1549
imp 2140 89
all 2141
imp 2142 89
imp 1583 1966
imp 2143 2144
all 2145
all 2146
imp 2147 89
all 2148
imp 2149 89
spec 2148 1 764
= 5 364
imp 2152 89
= 665 519
imp 2154 89
all 2155
imp 2156 89
* 283 690
s 2158
= 7 2159
imp 2160 89
all 2161
imp 2162 89
* 1 2159
+ 2164 5
= 512 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
= 127 2165
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2163 2177
imp 2178 89
imp 2172 2179
imp 2157 2180
= 364 1256
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 1253 2186
imp 2187 89
imp 2004 2188
imp 1356 2189
all 2190
spec 2191 5 764
spec 2181 1 2192
mp 683 2193 764
* 283 1254
s 2195
= 7 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 5
= 1280 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 2172
imp 2157 2210
* 168 1280
s 2212
= 7 2213
imp 2214 89
all 2215
imp 2216 89
v n12
* 1 2213
+ 2219 5
= 2218 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2217 2225
imp 2226 89
imp 2227 2004
imp 1356 2228
all 2229
spec 2230 5 764
spec 2211 1 2231
mp 683 2232 764
mp 1263 2233 764
mp 1641 2194 2234
intro 2235
= 25 512
imp 2237 89
all 2238
imp 2239 89
= 17 1
imp 2241 89
imp 2242 1839
imp 121 2243
spec 210 5 764
spec 2244 364 2245
= 665 6
imp 2247 89
all 2248
imp 2249 89
imp 2250 121
spec 252 5 764
spec 2251 364 2252
mp 1911 2253 764
mp 2240 2246 2254
mp 2153 2255 764
mp 683 2236 2256
mp 1488 764 2257
intro 2258
* 6 690
s 2260
= 169 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 17
= 127 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
= 1 17
refl 5
law 2276
subst 2275 5 364 764 2277
* 1337 893
s 2279
= 7 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 5
= 1254 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
* 1549 690
s 2294
= 7 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 5
= 127 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
= 562 2280
imp 2309 89
all 2310
imp 2311 89
+ 2285 127
= 1254 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
* 1549 1254
s 2321
= 1336 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 364
= 1280 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
= 7 2322
imp 2336 89
all 2337
imp 2338 89
+ 2327 5
= 1280 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2339 2345
imp 2346 89
= 127 1
imp 2347 2348
imp 2335 2349
s 690
* 2351 1280
s 2352
= 169 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 17
= 2218 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
= 7 2353
imp 2367 89
all 2368
imp 2369 89
+ 2358 5
= 2218 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 2378 104
imp 2366 2379
all 2380
* 283 2218
s 2382
= 169 2383
imp 2384 89
all 2385
imp 2386 89
v n13
* 1 2383
+ 2389 17
= 2388 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2387 2395
imp 2396 89
= 7 2383
imp 2398 89
all 2399
imp 2400 89
+ 2389 5
= 2388 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2401 2407
imp 2408 89
imp 2409 104
imp 2397 2410
all 2411
all 2412
v n14
= 2414 462
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 460 2419
imp 2420 89
= 2414 617
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 616 2426
imp 2427 89
imp 2428 104
imp 2421 2429
all 2430
all 2431
all 2432
spec 630 893 764
spec 2433 690 2434
spec 2413 364 2435
spec 2381 112 2436
spec 2350 1 2437
mp 2320 2438 764
mp 2293 2439 764
subst 2308 112 1 2440 764
intro 2441
* 6 1254
s 2443
= 169 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 17
= 1280 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
= 1 512
refl 364
law 2459
subst 2458 364 5 2278 2460
subst 2457 5 364 2461 764
mp 2293 2442 2462
subst 2274 364 5 2278 2463
mp 1488 764 2464
intro 2465
mp 2153 2259 2466
intro 2467
dne 2468
intro 2469
intro 2470
gen 2471
gen 2472
mp 1915 2151 2473
intro 2474
intro 2475
mp 1929 764 764
intro 2477
intro 2478
mp 1931 764 2479
intro 2480
dne 2481
mp 1929 2476 2482
intro 2483
mp 1925 764 764
intro 2485
intro 2486
mp 1931 764 2487
intro 2488
dne 2489
mp 1925 2484 2490
intro 2491
mp 1932 2492 764
mp 2150 764 2493
intro 2494
gen 2495
mp 1934 2139 2496
intro 2497
dne 2498
mp 1918 764 2499
intro 2500
gen 2501
mp 1890 1907 2502
intro 2503
dne 2504
mp 1881 764 2505
intro 2506
gen 2507
mp 1767 1870 2508
intro 2509
dne 2510
intro 2511
spec 1104 17 1106
mp 102 2513 1108
mp 423 2514 764
mp 264 2512 2515
intro 2516
intro 2517
gen 2518
mp 1791 1869 2519
mp 1770 1778 2520
intro 2521
intro 2522
intro 2523
gen 2524
gen 2525
gen 2526
gen 2527
mp 664 1757 2528
intro 2529
+ 470 5
= 2531 364
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 616 2536
imp 2537 89
+ 470 17
= 2539 364
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 460 2544
imp 2545 89
= 665 804
imp 2547 89
all 2548
imp 2549 89
* 804 1
+ 2551 112
= 2552 512
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
+ 2551 5
= 2560 512
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 821 2565
imp 2566 89
imp 2567 2241
imp 2559 2568
* 833 1
+ 2570 17
= 2571 519
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 837 2576
imp 2577 89
+ 2570 5
= 2579 519
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
imp 850 2584
imp 2585 89
imp 2586 104
imp 2578 2587
all 2588
= 587 690
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 586 2594
imp 2595 89
= 289 690
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 287 2601
imp 2602 89
imp 2603 104
imp 2596 2604
all 2605
all 2606
spec 606 127 764
spec 2607 302 2608
spec 2589 5 2609
spec 2569 1 2610
imp 829 2567
* 514 1
+ 2613 5
= 2614 519
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 518 2619
imp 2620 89
imp 528 2621
all 2622
= 690 318
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 307 2628
imp 2629 89
= 309 690
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 307 2635
imp 2636 89
imp 2630 2637
all 2638
all 2639
spec 611 127 764
spec 2640 112 2641
spec 2623 17 2642
spec 2612 5 2643
mp 469 2644 764
mp 2546 2611 2645
spec 2612 1 2643
mp 624 2647 764
mp 2538 2646 2648
intro 2649
intro 2650
gen 2651
gen 2652
gen 2653
gen 2654
gen 2655
mp 631 2530 2656
intro 2657
mp 307 764 764
intro 2659
intro 2660
mp 324 764 2661
intro 2662
dne 2663
mp 307 764 2664
mp 322 764 764
intro 2666
intro 2667
mp 324 764 2668
intro 2669
dne 2670
spec 2541 1 764
* 428 5
+ 2673 17
= 2674 1
= 1 364
refl 127
law 2677
subst 2676 127 318 764 2678
= 2674 42
= 470 461
spec 66 303 764
spec 2681 1 2682
refl 309
law 2684
subst 2680 308 317 2683 2685
subst 2675 318 127 2679 2686
mp 310 2672 2687
intro 2688
mp 2543 764 2689
intro 2690
gen 2691
mp 321 2671 2692
intro 2693
dne 2694
mp 313 2665 2695
intro 2696
intro 2697
gen 2698
gen 2699
gen 2700
gen 2701
mp 612 2658 2702
intro 2703
imp 573 89
all 2705
= 112 17
+ 568 17
= 569 2708
+ 1 127
= 2710 1021
= 127 112
imp 2711 2712
+ 1 364
= 2714 13
= 364 5
imp 2715 2716
all 2717
spec 46 112 764
spec 2718 17 2719
spec 2713 568 2720
* 563 17
+ 2722 127
= 2723 1
= 512 1
* 563 1
+ 2726 112
+ 2722 112
= 2727 2728
= 1 5
imp 264 2241
imp 121 2731
spec 214 5 764
spec 2732 1 2733
= 665 563
imp 2735 89
all 2736
imp 2737 89
= 562 1337
imp 2739 89
all 2740
imp 2741 89
+ 1163 112
= 2743 512
+ 2726 127
= 2745 512
imp 2746 204
imp 2744 2747
imp 2742 2748
= 1336 1549
imp 2750 89
all 2751
imp 2752 89
+ 1338 127
= 2754 519
* 1337 1
+ 2756 364
= 2757 519
imp 2758 204
imp 2755 2759
imp 2753 2760
all 2761
= 1548 2351
imp 2763 89
all 2764
imp 2765 89
+ 1550 364
= 2767 690
* 1549 1
+ 2769 17
= 2770 690
imp 2771 204
imp 2768 2772
imp 2766 2773
all 2774
all 2775
s 893
= 562 2777
imp 2778 89
all 2779
imp 2780 89
* 2351 5
+ 2782 112
= 2783 893
* 2351 1
+ 2785 17
= 2786 893
imp 2787 204
imp 2784 2788
imp 2781 2789
all 2790
all 2791
all 2792
= 569 1254
= 572 1254
imp 2795 204
imp 2794 2796
imp 567 2797
all 2798
all 2799
all 2800
all 2801
spec 581 364 764
spec 2802 127 2803
spec 2793 17 2804
spec 2776 112 2805
spec 2762 1 2806
spec 2749 5 2807
mp 2738 2808 764
mp 573 2809 764
mp 570 2810 764
mp 108 2734 2811
= 1336 1337
imp 2813 89
all 2814
imp 2815 89
= 2723 512
= 2727 512
imp 2818 264
imp 2817 2819
imp 2816 2820
= 1548 1549
imp 2822 89
all 2823
imp 2824 89
+ 1338 364
= 2826 519
+ 2756 127
= 2828 519
imp 2829 204
imp 2827 2830
imp 2825 2831
all 2832
+ 1549 1
= 2834 2351
imp 2835 89
all 2836
imp 2837 89
+ 1550 512
= 2839 690
imp 2840 2772
imp 2838 2841
all 2842
all 2843
spec 2793 112 2804
spec 2844 17 2845
spec 2833 5 2846
spec 2821 1 2847
mp 567 2848 764
mp 570 2849 764
mp 573 2850 764
mp 204 2812 2851
subst 2275 5 1 2852 2277
refl 1
law 2854
subst 2730 1 5 2853 2855
refl 2708
law 2857
subst 2729 5 1 2856 2858
= 1 2743
refl 572
law 2861
subst 2860 572 364 764 2862
subst 2725 572 2708 2859 2863
subst 2724 364 2708 2864 764
mp 2709 2721 2865
mp 2707 764 2866
intro 2867
gen 2868
mp 2706 764 2869
intro 2870
dne 2871
mp 37 764 2872
intro 2873
gen 2874
mp 590 764 2875
intro 2876
dne 2877
intro 2878
mp 598 764 764
intro 2880
intro 2881
mp 600 764 2882
intro 2883
dne 2884
mp 598 2879 2885
intro 2886
mp 287 764 764
intro 2888
intro 2889
mp 600 764 2890
intro 2891
dne 2892
mp 287 2887 2893
intro 2894
mp 601 2895 764
intro 2896
mp 591 764 764
intro 2898
intro 2899
mp 593 764 2900
intro 2901
dne 2902
mp 591 2897 2903
intro 2904
mp 586 764 764
intro 2906
intro 2907
mp 593 764 2908
intro 2909
dne 2910
mp 586 2905 2911
intro 2912
mp 594 2913 764
intro 2914
intro 2915
gen 2916
gen 2917
gen 2918
gen 2919
mp 607 2704 2920
intro 2921
s 2723
+ 2923 1
= 2924 2723
imp 2925 89
all 2926
imp 2927 89
spec 181 569 764
+ 2743 1
= 2930 2723
imp 2931 89
all 2932
imp 2933 89
= 2924 2743
imp 2935 89
all 2936
imp 2937 89
* 1337 112
+ 2939 364
s 2940
+ 2941 1
* 1337 17
+ 2943 127
= 2942 2944
imp 2945 89
all 2946
imp 2947 89
+ 2944 1
= 2949 5
imp 2950 89
all 2951
imp 2952 89
= 2942 5
imp 2954 89
all 2955
imp 2956 89
imp 2953 2957
imp 2948 2958
* 1549 127
+ 2960 512
s 2961
+ 2962 1
= 2963 17
imp 2964 89
all 2965
imp 2966 89
= 2963 5
imp 2968 89
all 2969
imp 2970 89
imp 108 2971
imp 2967 2972
all 2973
s 569
spec 125 2975 764
spec 2974 572 2976
spec 2959 569 2977
+ 2722 563
+ 2979 1
= 2980 2743
imp 2981 89
all 2982
imp 2983 89
= 2924 2979
imp 2985 89
all 2986
imp 2987 89
+ 2939 1337
= 2942 2989
imp 2990 89
all 2991
imp 2992 89
+ 2989 1
= 2994 5
imp 2995 89
all 2996
imp 2997 89
imp 2998 2957
imp 2993 2999
+ 568 561
spec 2974 3001 2976
spec 3000 572 3002
+ 2722 561
+ 3004 1
= 3005 2979
imp 3006 89
all 3007
imp 3008 89
= 2924 3004
imp 3010 89
all 3011
imp 3012 89
+ 2939 563
= 2942 3014
imp 3015 89
all 3016
imp 3017 89
+ 3014 1
= 3019 5
imp 3020 89
all 3021
imp 3022 89
imp 3023 2957
imp 3018 3024
+ 568 283
spec 2974 3026 2976
spec 3025 3001 3027
= 2975 3026
= 2923 1
imp 3030 2957
spec 110 2975 764
spec 3031 3026 3032
= 1 3004
addS 568 112
law 3035
refl 3026
law 3037
subst 3034 3026 2975 3036 3038
mp 3029 3033 3039
mp 3013 3028 3040
+ 2722 1
= 3042 2722
imp 3043 89
all 3044
imp 3045 89
+ 2939 1
= 3047 2939
imp 3048 89
all 3049
imp 3050 89
= 1336 5
imp 3052 89
all 3053
imp 3054 89
+ 2939 5
= 3019 3056
imp 3057 89
all 3058
imp 3059 89
imp 3055 3060
imp 3051 3061
+ 2960 1
= 3063 2960
imp 3064 89
all 3065
imp 3066 89
+ 2960 17
+ 3068 1
+ 2960 5
= 3069 3070
imp 3071 89
all 3072
imp 3073 89
imp 108 3074
imp 3067 3075
all 3076
* 2351 364
+ 3078 1
= 3079 112
imp 3080 89
all 3081
imp 3082 89
+ 3078 17
+ 3084 1
= 3085 135
imp 3086 89
all 3087
imp 3088 89
imp 108 3089
imp 3083 3090
all 3091
all 3092
spec 144 568 764
spec 3093 568 3094
spec 3077 283 3095
spec 3062 561 3096
spec 92 568 764
mp 3046 3097 3098
mp 567 3099 764
mp 3009 3041 3100
mp 2988 3003 3101
+ 1163 1
= 3103 2743
imp 3104 89
all 3105
imp 3106 89
= 2980 1163
imp 3108 89
all 3109
imp 3110 89
= 2994 2943
imp 3112 89
all 3113
imp 3114 89
+ 2943 1
= 3116 5
imp 3117 89
all 3118
imp 3119 89
imp 3120 2998
imp 3115 3121
+ 2960 1549
+ 3123 1
= 3124 17
imp 3125 89
all 3126
imp 3127 89
= 3124 5
imp 3129 89
all 3130
imp 3131 89
imp 108 3132
imp 3128 3133
all 3134
spec 125 3001 764
spec 3135 571 3136
spec 3122 572 3137
* 563 168
+ 3139 1
= 3140 1163
imp 3141 89
all 3142
imp 3143 89
= 2980 3139
imp 3145 89
all 3146
imp 3147 89
* 1337 283
= 2994 3149
imp 3150 89
all 3151
imp 3152 89
+ 3149 1
= 3154 5
imp 3155 89
all 3156
imp 3157 89
imp 3158 2998
imp 3153 3159
* 561 6
spec 3135 3161 3136
spec 3160 571 3162
= 3001 3161
= 2979 1
imp 3165 2998
spec 110 3001 764
spec 3166 3161 3167
= 1 3139
mulS 561 5
law 3170
refl 3161
law 3172
subst 3169 3161 3001 3171 3173
mp 3164 3168 3174
mp 3148 3163 3175
= 1336 563
imp 3177 89
all 3178
imp 3179 89
= 1548 1337
imp 3181 89
all 3182
imp 3183 89
= 3154 1338
imp 3185 89
all 3186
imp 3187 89
imp 1839 3188
imp 3184 3189
= 2834 1549
imp 3191 89
all 3192
imp 3193 89
* 1549 17
+ 3195 1
= 3196 1550
imp 3197 89
all 3198
imp 3199 89
imp 108 3200
imp 3194 3201
all 3202
+ 2351 1
= 3204 112
imp 3205 89
all 3206
imp 3207 89
* 2351 17
+ 3209 1
= 3210 148
imp 3211 89
all 3212
imp 3213 89
imp 108 3214
imp 3208 3215
all 3216
all 3217
spec 157 561 764
spec 3218 561 3219
spec 3203 6 3220
spec 3190 1 3221
spec 92 561 764
mp 3180 3222 3223
mp 186 3224 764
mp 3144 3176 3225
mp 3111 3138 3226
= 572 572
spec 3105 17 764
mp 3228 3229 2862
intro 3230
mp 3107 3227 3231
mp 2984 3102 3232
mp 2938 2978 3233
= 572 569
= 2743 1
imp 3236 2953
spec 110 572 764
spec 3237 569 3238
= 1 2723
refl 569
law 3241
subst 3240 569 364 764 3242
subst 3236 364 569 3243 764
mp 3235 3239 3244
mp 2934 3234 3245
mp 2928 2929 3246
intro 3247
imp 204 89
spec 559 1 764
spec 558 5 3250
mp 3249 3251 764
mp 186 3248 3252
intro 3253
dne 3254
intro 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
gen 3261
gen 3262
gen 3263
mp 582 2922 3264
intro 3265
imp 2730 89
spec 210 1 764
spec 209 5 3268
imp 272 264
spec 206 5 764
spec 3270 1 3271
mp 200 3272 764
mp 204 3269 3273
imp 2241 121
spec 110 5 764
spec 3275 1 3276
subst 2730 1 5 764 2855
mp 104 3277 3278
mp 108 764 3279
intro 3280
mp 3267 3274 3281
intro 3282
gen 3283
gen 3284
mp 560 3266 3285
intro 3286
+ 5 317
= 3288 127
spec 2066 317 764
* 5 428
+ 17 3291
= 3292 1
= 25 42
spec 15 5 764
spec 3294 317 3295
subst 3293 318 127 2679 3296
mp 3289 3290 3297
intro 3298
mp 2068 764 3299
intro 3300
gen 3301
mp 321 2671 3302
intro 3303
dne 3304
intro 3305
gen 3306
gen 3307
gen 3308
gen 3309
mp 557 3287 3310
intro 3311
* 773 1
* 804 17
s 3314
= 3313 3315
imp 3316 89
all 3317
imp 3318 89
imp 931 3319
all 3320
imp 3321 89
all 3322
imp 204 368
imp 229 3324
all 3325
* 6 512
s 3327
* 3328 1
* 1612 17
s 3330
= 3329 3331
imp 3332 89
all 3333
imp 3334 89
imp 423 3335
all 3336
imp 3337 89
all 3338
imp 3339 89
imp 3326 3340
imp 359 3341
spec 442 17 764
spec 3342 5 3343
mp 493 3344 764
mp 500 3345 764
+ 809 112
= 5 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 2550 3352
imp 3353 89
imp 699 1488
imp 683 3355
all 3356
all 3357
imp 3358 89
imp 3354 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
s 2673
* 427 364
+ 3366 17
* 3365 3367
+ 364 3368
= 3369 462
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 460 3374
imp 3375 89
* 833 112
s 3377
* 832 519
+ 3379 127
* 3378 3380
+ 519 3381
= 3382 521
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 518 3387
imp 3388 89
imp 528 3389
imp 511 3390
all 3391
all 3392
imp 3393 89
imp 3376 3394
imp 3395 89
s 308
* 302 127
+ 3398 5
* 3397 3399
+ 127 3400
spec 3362 3401 764
= 25 427
imp 3403 89
all 3404
imp 3405 89
imp 121 2250
spec 175 5 764
spec 3407 302 3408
= 128 427
imp 3410 89
all 3411
imp 3412 89
= 25 127
imp 3414 89
all 3415
imp 3416 89
= 113 364
imp 3418 89
all 3419
imp 3420 89
imp 1220 121
imp 3421 3422
= 128 17
imp 3424 89
all 3425
imp 3426 89
imp 108 635
imp 3427 3428
all 3429
spec 125 5 764
spec 3430 112 3431
spec 3423 302 3432
mp 3417 3433 764
+ 717 1
= 3435 427
imp 3436 89
all 3437
imp 3438 89
= 128 717
imp 3440 89
all 3441
imp 3442 89
= 1216 975
imp 3444 89
all 3445
imp 3446 89
+ 975 1
= 3448 5
imp 3449 89
all 3450
imp 3451 89
imp 3452 1220
imp 3447 3453
= 1228 17
imp 3455 89
all 3456
imp 3457 89
imp 108 1232
imp 3458 3459
all 3460
spec 125 112 764
spec 3461 1027 3462
spec 3454 302 3463
= 112 1027
imp 2348 1220
spec 110 112 764
spec 3466 1027 3467
= 1 717
spec 56 112 764
refl 1027
law 3471
subst 3469 1027 112 3470 3472
mp 3465 3468 3473
mp 3443 3464 3474
= 128 127
imp 3476 89
all 3477
imp 3478 89
= 216 283
imp 3480 89
all 3481
imp 3482 89
= 216 561
imp 3484 89
all 3485
imp 3486 89
= 3448 568
imp 3488 89
all 3489
imp 3490 89
imp 1220 3491
imp 3487 3492
= 216 563
imp 3494 89
all 3495
imp 3496 89
+ 1025 1
= 3498 1163
imp 3499 89
all 3500
imp 3501 89
imp 108 3502
imp 3497 3503
all 3504
= 3498 148
imp 3506 89
all 3507
imp 3508 89
imp 108 3509
imp 493 3510
all 3511
all 3512
spec 157 51 764
spec 3513 168 3514
spec 3505 112 3515
spec 3493 112 3516
spec 220 17 764
mp 3483 3517 3518
spec 92 112 764
mp 3479 3519 3520
mp 3439 3475 3521
mp 3413 3434 3522
mp 3406 3409 3523
mp 460 764 3524
* 1 3399
+ 3526 127
* 3527 303
+ 3528 5
= 3401 3529
spec 3371 3527 764
s 470
* 3532 3367
+ 364 3533
* 1 3367
+ 3535 364
* 3536 428
+ 3537 17
= 3534 3538
s 2551
* 803 512
+ 3541 5
* 3540 3542
+ 512 3543
* 1 3542
+ 3545 512
* 3546 804
+ 3547 5
= 3544 3548
all 3549
s 2570
* 832 17
+ 3552 5
* 3551 3553
+ 17 3554
* 1 3553
+ 3556 17
* 3557 833
+ 3558 5
= 3555 3559
all 3560
all 3561
spec 455 302 764
spec 3562 127 3563
spec 3550 5 3564
spec 3539 1 3565
mp 3530 3531 3566
intro 3567
mp 3373 3525 3568
intro 3569
mp 3376 764 3570
= 2613 3381
imp 3572 89
all 3573
imp 3574 89
* 863 1
= 3576 5
imp 3577 89
all 3578
imp 3579 89
+ 690 5
= 3581 869
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 867 3586
imp 3587 89
imp 3580 3588
imp 876 3589
+ 3541 112
* 3315 3591
* 561 690
s 3593
= 169 3594
imp 3595 89
all 3596
imp 3597 89
* 1 3594
+ 3599 17
= 893 3600
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 3598 3605
imp 3606 89
* 3594 1
= 3608 5
imp 3609 89
all 3610
imp 3611 89
+ 893 5
= 3613 3600
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3598 3618
imp 3619 89
imp 3612 3620
imp 3607 3621
all 3622
= 169 1649
imp 3624 89
all 3625
imp 3626 89
+ 1654 17
= 1254 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3627 3633
imp 3634 89
* 1649 1
= 3636 5
imp 3637 89
all 3638
imp 3639 89
+ 1254 5
= 3641 3628
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3627 3646
imp 3647 89
imp 3640 3648
imp 3635 3649
all 3650
all 3651
= 1280 462
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 460 3657
imp 3658 89
+ 1280 5
= 3660 462
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 460 3665
imp 3666 89
imp 474 3667
imp 3659 3668
all 3669
all 3670
all 3671
spec 488 512 764
spec 3672 364 3673
spec 3652 5 3674
spec 3623 1 3675
spec 3590 3592 3676
mp 528 3677 764
= 2613 3378
imp 3679 89
all 3680
imp 3681 89
* 1337 519
s 3683
* 3684 127
s 3685
= 3576 3686
imp 3687 89
all 3688
imp 3689 89
* 3686 5
= 3576 3691
imp 3692 89
all 3693
imp 3694 89
imp 3690 3695
= 3608 17
imp 3697 89
all 3698
imp 3699 89
= 3608 69
imp 3701 89
all 3702
imp 3703 89
imp 3700 3704
all 3705
spec 249 773 764
spec 3706 3315 3707
spec 3696 3591 3708
= 7 512
imp 3710 89
all 3711
imp 3712 89
* 6 519
s 3714
* 3715 1
= 3716 3686
imp 3717 89
all 3718
imp 3719 89
imp 3713 3720
spec 3721 5 764
mp 511 3722 764
mp 3682 3709 3723
mp 3575 3678 3724
intro 3725
intro 3726
gen 3727
gen 3728
mp 3393 3571 3729
intro 3730
mp 3396 3402 3731
intro 3732
mp 3364 764 3733
intro 3734
gen 3735
mp 3323 3346 3736
intro 3737
dne 3738
intro 3739
intro 3740
intro 3741
gen 3742
gen 3743
gen 3744
gen 3745
mp 552 3312 3746
intro 3747
mp 460 764 764
intro 3749
intro 3750
mp 468 764 3751
intro 3752
dne 3753
mp 460 764 3754
mp 466 764 764
intro 3756
intro 3757
mp 468 764 3758
intro 3759
dne 3760
+ 512 17
= 3762 3347
imp 3763 89
all 3764
imp 3765 89
= 2551 17
imp 3767 89
all 3768
+ 519 112
+ 838 127
= 3770 3771
imp 3772 89
all 3773
imp 3774 89
* 8 804
+ 3776 112
= 3762 3777
spec 3773 8 764
* 18 833
+ 3780 127
= 1021 3781
* 5 804
+ 3783 112
= 1 519
refl 512
law 3786
subst 3785 512 3784 764 3787
* 17 833
+ 3789 127
+ 3790 1
= 3791 3781
= 1 112
* 833 5
= 1 3794
refl 2551
law 3796
subst 3795 2551 17 764 3797
refl 17
law 3799
subst 3793 17 2551 3798 3800
+ 3790 3794
= 3802 1
* 127 364
* 1 3804
* 1 364
* 5 3804
* 5 364
+ 3808 112
+ 3807 3809
+ 5 3810
+ 3806 3811
+ 3805 3812
+ 1 3813
= 1 3781
= 3781 1
+ 3807 3808
+ 5 3817
+ 3806 3818
+ 3805 3819
+ 1 3820
+ 3821 112
* 364 512
* 5 3823
* 5 512
* 17 3823
* 17 512
+ 3826 3827
+ 17 3828
+ 3825 3829
+ 3824 3830
+ 5 3831
+ 3832 127
= 3833 1
+ 3820 112
+ 1 3835
+ 3831 127
+ 5 3837
= 3838 8
= 3837 1
+ 3819 112
+ 3805 3841
+ 3830 127
+ 3824 3843
+ 3824 1
= 3844 3845
= 3843 1
+ 3818 112
+ 3806 3848
+ 3829 127
+ 3825 3850
+ 3825 1
= 3851 3852
= 3850 1
+ 3817 112
+ 5 3855
+ 3828 127
+ 17 3857
= 3858 25
+ 3828 1
+ 3827 1
+ 3826 3861
= 3860 3862
* 512 519
* 112 3864
+ 3865 5
+ 3866 1
+ 3865 8
= 3867 3868
all 3869
spec 23 3807 764
spec 3870 3808 3871
spec 3863 112 3872
refl 3856
law 3874
subst 3859 3855 3810 3873 3875
+ 3829 1
+ 17 3860
= 3877 3878
+ 112 8
= 159 3880
all 3881
spec 23 5 764
spec 3882 3817 3883
spec 3879 112 3884
subst 3854 3856 3811 3876 3885
refl 3849
law 3887
subst 3853 3848 3811 3886 3888
+ 3830 1
+ 3825 3877
= 3890 3891
* 17 519
+ 3893 5
+ 3894 1
+ 3893 8
= 3895 3896
all 3897
spec 23 3806 764
spec 3898 3818 3899
spec 3892 112 3900
subst 3847 3849 3812 3889 3901
refl 3842
law 3903
subst 3846 3841 3812 3902 3904
+ 3831 1
+ 3824 3890
= 3906 3907
* 17 3864
+ 3909 5
+ 3910 1
+ 3909 8
= 3911 3912
all 3913
spec 23 3805 764
spec 3914 3819 3915
spec 3908 112 3916
subst 3840 3842 3813 3905 3917
refl 3836
law 3919
subst 3839 3835 3813 3918 3920
+ 3832 1
+ 5 3906
= 3922 3923
spec 23 1 764
spec 22 3820 3925
spec 3924 112 3926
subst 3834 3836 3814 3921 3927
= 3781 2710
= 3780 1
+ 3804 364
+ 51 3931
* 13 3932
+ 5 17
+ 3823 512
+ 51 3935
* 3934 3936
= 3937 1
+ 3805 3806
+ 1 3939
+ 3940 3818
+ 3824 3825
+ 5 3942
+ 3943 3829
= 3944 1
+ 3939 3818
+ 1 3946
+ 3942 3829
+ 5 3948
= 3949 8
+ 3942 1
+ 3824 3852
= 3951 3952
spec 3914 3806 3915
spec 3953 3818 3954
refl 3947
law 3956
subst 3950 3946 3820 3955 3957
+ 3943 1
+ 5 3951
= 3959 3960
spec 22 3939 3925
spec 3961 3818 3962
subst 3945 3947 3821 3958 3963
* 1 3932
* 5 3932
+ 3965 3966
* 5 3936
* 17 3936
+ 3968 3969
= 3970 1
+ 3940 3966
+ 3943 3969
= 3973 3959
= 3969 1
* 5 51
* 5 3931
+ 3976 3977
* 17 51
* 17 3935
+ 3979 3980
= 3981 1
+ 5 3977
+ 17 3980
= 3984 25
+ 3823 1
* 17 3986
+ 3826 70
= 3987 3988
* 112 8
+ 148 238
= 3990 3991
all 3992
spec 74 5 764
spec 3993 3804 3994
spec 3989 364 3995
refl 3983
law 3997
subst 3985 3977 3817 3996 3998
+ 1 3980
= 3981 4000
spec 53 5 764
refl 3978
law 4003
subst 4001 3976 5 4002 4004
subst 3982 3983 3818 3999 4005
* 17 216
+ 3979 70
= 4007 4008
spec 3993 51 3994
spec 4009 3931 4010
subst 3975 3978 3818 4006 4011
refl 3972
law 4013
subst 3974 3966 3818 4012 4014
+ 1 3969
= 3970 4016
= 3968 1
* 1 3931
+ 52 4019
* 5 3935
+ 3976 4021
= 4022 1
+ 1 4019
+ 5 4021
= 4025 8
* 5 3986
+ 3824 59
= 4027 4028
spec 74 1 764
spec 73 3804 4030
spec 4029 364 4031
refl 4024
law 4033
subst 4026 4019 3939 4032 4034
+ 1 4021
= 4022 4036
spec 53 1 764
refl 4020
law 4039
subst 4037 52 1 4038 4040
subst 4023 4024 3940 4035 4041
* 5 216
+ 3976 59
= 4043 4044
spec 73 51 4030
spec 4045 3931 4046
subst 4018 4020 3940 4042 4047
refl 3967
law 4049
subst 4017 3965 3940 4048 4050
subst 3971 3972 3941 4015 4051
* 3934 1
+ 59 70
= 4053 4054
spec 80 1 764
spec 79 5 4056
spec 4055 3932 4057
subst 3938 3967 3941 4052 4058
subst 3938 3941 3821 3964 4059
* 13 804
* 3934 833
= 4062 4053
= 833 1
+ 3931 51
+ 3935 51
= 4066 1
+ 51 364
+ 3804 4068
+ 3823 216
+ 51 3986
= 4070 4071
+ 3864 8
+ 3864 1
+ 5 4074
= 4073 4075
all 4076
spec 34 3804 764
spec 4077 51 4078
spec 4072 364 4079
+ 364 51
+ 3804 4081
+ 512 51
+ 3823 4083
= 4084 3986
+ 1 512
= 1228 4086
spec 15 364 764
spec 4087 51 4088
refl 4082
law 4090
subst 4085 4081 4068 4089 4091
+ 3935 1
+ 3823 1228
= 4093 4094
+ 3864 5
+ 4096 1
= 4097 4073
all 4098
spec 23 3804 764
spec 4099 364 4100
spec 4095 51 4101
subst 4067 4082 4069 4092 4102
subst 4067 4069 3932 4080 4103
s 3931
= 1 4066
+ 3931 0
s 4107
+ 3935 0
s 4109
= 4110 193
add0 3931
law 4112
refl 4108
law 4114
subst 4111 4107 3931 4113 4115
addS 3931 0
law 4117
subst 4067 4108 4105 4116 4118
refl 4065
law 4120
subst 4106 4065 4105 4119 4121
= 833 193
= 832 1
+ 51 127
* 4125 364
* 4068 512
= 4127 1
+ 364 3804
spec 4087 3804 4088
+ 975 3804
* 51 512
+ 4132 3823
+ 1 3823
= 4133 4134
spec 56 364 764
refl 4131
law 4137
subst 4135 975 364 4136 4138
* 4068 1
* 364 1
+ 55 4141
= 4140 4142
spec 1038 127 1039
spec 4143 364 4144
subst 4128 4131 4129 4139 4145
subst 4128 4129 3931 4130 4146
* 1 512
= 832 4148
= 563 1
+ 127 51
= 1216 2714
spec 15 127 764
spec 4152 51 4153
= 1 4081
= 4081 1
+ 127 0
s 4157
+ 364 0
s 4159
= 4160 193
add0 127
law 4162
refl 4158
law 4164
subst 4161 4157 127 4163 4165
addS 127 0
law 4167
subst 4156 4158 561 4166 4168
refl 4151
law 4170
subst 4155 4151 561 4169 4171
subst 4150 4151 4125 4154 4172
refl 803
law 4174
subst 4149 561 4125 4173 4175
subst 4124 4126 3931 4147 4176
refl 804
law 4178
subst 4123 803 3931 4177 4179
subst 4064 4105 4065 4122 4180
subst 4064 4065 3932 4104 4181
refl 4061
law 4183
subst 4063 804 3932 4182 4184
= 3780 838
spec 3294 1 3295
refl 3776
law 4188
subst 4186 8 13 4187 4189
subst 3930 4061 3933 4185 4190
subst 3930 3933 3821 4060 4191
refl 3777
law 4193
subst 3929 3776 3821 4192 4194
subst 3816 3822 3814 3928 4195
subst 3815 3777 3814 4196 4194
+ 3811 3940
+ 3827 127
+ 3826 4199
+ 17 4200
+ 4201 3943
= 4202 1
+ 3806 3810
+ 3805 4204
+ 1 4205
+ 5 4206
+ 3825 4200
+ 3824 4208
+ 5 4209
+ 17 4210
= 4211 1
+ 5 4205
+ 1 4213
+ 17 4209
+ 5 4215
= 4216 8
= 4215 1
+ 5 4204
+ 3805 4219
+ 17 4208
+ 3824 4221
= 4222 3845
+ 17 3852
+ 3825 25
= 4224 4225
+ 5 113
= 3880 4227
all 4228
spec 34 5 764
spec 4229 3806 4230
spec 4226 3810 4231
refl 4220
law 4233
subst 4223 4219 3812 4232 4234
+ 17 3845
+ 3824 25
= 4236 4237
spec 4229 3805 4230
spec 4238 4204 4239
subst 4218 4220 3813 4235 4240
refl 4214
law 4242
subst 4217 4213 3813 4241 4243
spec 4229 1 4230
spec 32 4205 4245
subst 4212 4214 3814 4244 4246
+ 3810 3940
+ 5 4248
+ 4200 3943
+ 17 4250
= 4251 25
= 4250 1
+ 3806 3809
+ 3805 4254
+ 1 4255
+ 3807 4256
+ 3825 4199
+ 3824 4258
+ 5 4259
+ 3826 4260
= 4261 1
+ 3807 4255
+ 1 4263
+ 3826 4259
+ 5 4265
= 4266 8
= 4265 1
+ 3807 4254
+ 3805 4269
+ 3826 4258
+ 3824 4271
= 4272 3845
+ 3826 3852
+ 3826 1
+ 3825 4275
= 4274 4276
+ 3865 1
+ 5 4278
= 3868 4279
all 4280
spec 34 3807 764
spec 4281 3806 4282
spec 4277 3809 4283
refl 4270
law 4285
subst 4273 4269 4204 4284 4286
+ 3826 3845
+ 3824 4275
= 4288 4289
spec 4281 3805 4282
spec 4290 4254 4291
subst 4268 4270 4205 4287 4292
refl 4264
law 4294
subst 4267 4263 4205 4293 4295
+ 3826 8
+ 5 4275
= 4297 4298
spec 4281 1 4282
spec 4299 4255 4300
subst 4262 4264 4206 4296 4301
+ 3809 3940
+ 3807 4303
+ 4199 3943
+ 3826 4305
= 4306 4275
= 4305 1
+ 3806 112
+ 3805 4309
+ 1 4310
+ 3808 4311
+ 3825 127
+ 3824 4313
+ 5 4314
+ 3827 4315
= 4316 1
+ 3808 4310
+ 1 4318
+ 3827 4314
+ 5 4320
= 4321 8
= 4320 1
+ 3808 4309
+ 3805 4324
+ 3827 4313
+ 3824 4326
= 4327 3845
+ 3827 3852
+ 3825 3861
= 4329 4330
* 112 519
+ 4332 8
+ 4332 1
+ 5 4334
= 4333 4335
all 4336
spec 34 3808 764
spec 4337 3806 4338
spec 4331 112 4339
refl 4325
law 4341
subst 4328 4324 4254 4340 4342
+ 3827 3845
+ 3824 3861
= 4344 4345
spec 4337 3805 4338
spec 4346 4309 4347
subst 4323 4325 4255 4343 4348
refl 4319
law 4350
subst 4322 4318 4255 4349 4351
+ 3827 8
+ 5 3861
= 4353 4354
spec 4337 1 4338
spec 4355 4310 4356
subst 4317 4319 4256 4352 4357
+ 112 3940
+ 3808 4359
+ 127 3943
+ 3827 4361
= 4362 3861
= 4361 1
+ 112 3939
+ 1 4365
+ 127 3942
+ 5 4367
= 4368 8
= 4367 1
+ 112 3806
+ 3805 4371
+ 127 3825
+ 3824 4373
= 4374 3845
= 128 2710
spec 15 112 764
spec 4376 3806 4377
refl 4372
law 4379
subst 4375 4371 4309 4378 4380
+ 127 3845
+ 3824 128
= 4382 4383
+ 364 8
+ 5 1216
= 4385 4386
all 4387
spec 34 112 764
spec 4388 3805 4389
spec 4384 3806 4390
subst 4370 4372 4310 4381 4391
refl 4366
law 4393
subst 4369 4365 4310 4392 4394
+ 127 8
+ 5 128
= 4396 4397
spec 4388 1 4389
spec 4398 3939 4399
subst 4364 4366 4311 4395 4400
refl 4360
law 4402
subst 4363 4359 4311 4401 4403
+ 4199 1
+ 3827 128
= 4405 4406
+ 4332 5
+ 4408 1
= 4409 4333
all 4410
spec 23 3808 764
spec 4411 112 4412
spec 4407 3940 4413
subst 4308 4360 4312 4404 4414
subst 4308 4312 4256 4358 4415
refl 4304
law 4417
subst 4307 4303 4256 4416 4418
+ 4200 1
+ 3826 4405
= 4420 4421
spec 3870 3809 3871
spec 4422 3940 4423
subst 4253 4304 4257 4419 4424
subst 4253 4257 4206 4302 4425
refl 4249
law 4427
subst 4252 4248 4206 4426 4428
+ 4201 1
+ 17 4420
= 4430 4431
spec 3882 3810 3883
spec 4432 3940 4433
subst 4203 4249 4207 4429 4434
subst 4203 4207 3814 4247 4435
+ 3811 2551
+ 4201 3794
= 4438 4430
= 3794 1
* 3932 1
* 3936 5
= 4442 1
* 3931 1
+ 55 4444
* 51 5
* 3935 5
+ 4446 4447
= 4448 1
+ 1 4444
+ 5 4447
= 4451 8
= 4447 1
* 3804 1
+ 4454 4141
* 3823 5
* 512 5
+ 4456 4457
= 4458 1
+ 3805 4141
+ 3824 4457
= 4461 3845
* 512 1
= 4463 4148
spec 66 364 764
spec 4464 1 4465
refl 4460
law 4467
subst 4462 4141 3806 4466 4468
+ 1 4457
= 4458 4470
= 4456 1
* 127 3806
* 364 3825
= 4474 1
* 1 127
* 4476 364
* 3808 1
* 5 4141
= 4478 4479
spec 86 1 764
spec 85 127 4481
spec 4480 364 4482
* 127 1
* 4484 364
* 364 5
* 4486 512
= 4487 4148
= 4141 3806
spec 66 127 764
spec 4489 1 4490
refl 4485
law 4492
subst 4488 4484 4476 4491 4493
= 1 4487
* 4486 1
* 364 59
= 4496 4497
* 4457 1
* 512 59
= 4499 4500
all 4501
spec 86 127 764
spec 4502 1 4503
spec 4498 364 4504
subst 4495 4485 4473 4505 4493
subst 4475 4485 4477 4494 4506
subst 4475 4477 3805 4483 4507
* 127 4141
* 364 4457
= 4510 4141
refl 4509
law 4512
subst 4511 4141 3806 4466 4513
* 3823 1
* 364 4463
= 4515 4516
spec 4502 364 4503
spec 4517 1 4518
subst 4472 4509 4473 4514 4519
subst 4472 4473 3805 4508 4520
refl 4455
law 4522
subst 4471 4454 3805 4521 4523
subst 4459 4460 3939 4469 4524
* 3935 1
+ 4515 4463
= 4526 4527
* 4096 1
* 3864 1
+ 4530 59
= 4529 4531
all 4532
spec 80 3804 764
spec 4533 364 4534
spec 4528 1 4535
subst 4453 4455 3939 4525 4536
refl 4450
law 4538
subst 4452 4444 3939 4537 4539
+ 1 4447
= 4448 4541
spec 56 1 764
refl 4445
law 4544
subst 4542 55 1 4543 4545
subst 4449 4450 3940 4540 4546
* 3936 1
+ 55 4526
= 4548 4549
spec 1038 3931 1039
spec 4550 1 4551
subst 4443 4445 3940 4547 4552
= 3794 64
subst 4554 804 3932 4182 3797
subst 4440 4441 3940 4553 4555
refl 4437
law 4557
subst 4439 2551 3940 4556 4558
+ 1 3794
= 3802 4560
= 3790 1
= 3790 2710
= 3789 1
= 3789 70
refl 3783
law 4566
subst 4565 804 3932 4182 4567
subst 4564 3966 3818 4012 4568
refl 3784
law 4570
subst 4563 3783 3818 4569 4571
subst 4562 3848 3811 3886 4572
+ 3784 2551
refl 4574
law 4575
subst 4561 3784 3811 4573 4576
subst 3803 4437 4198 4559 4577
subst 3803 4198 3814 4436 4578
subst 3803 3814 3777 4197 4579
subst 3792 2551 17 3801 4580
subst 3782 3784 512 3788 4581
mp 3778 3779 4582
intro 4583
mp 3775 764 4584
intro 4585
gen 4586
mp 3769 764 4587
intro 4588
dne 4589
mp 3766 764 4590
intro 4591
gen 4592
mp 465 3761 4593
intro 4594
dne 4595
mp 479 3755 4596
intro 4597
intro 4598
intro 4599
gen 4600
gen 4601
gen 4602
gen 4603
gen 4604
mp 489 3748 4605
intro 4606
* 127 112
+ 4608 17
* 666 4609
+ 112 4610
= 4611 1
* 1 769
* 17 112
* 1 4614
* 112 112
* 17 4616
* 1 4617
+ 17 4614
+ 5 4619
+ 4618 4620
+ 4615 4621
+ 4613 4622
+ 64 4623
* 5 4609
+ 4625 112
* 4626 561
+ 4627 17
= 1 4628
= 4628 1
+ 4618 4619
+ 4615 4631
+ 4613 4632
+ 64 4633
+ 4634 5
* 5 17
* 17 127
* 5 4637
* 112 127
* 5 4639
* 127 127
* 112 4641
* 5 4642
+ 112 4639
+ 4643 4644
+ 4640 4645
+ 4638 4646
+ 4636 4647
+ 4648 17
= 4649 1
+ 4633 5
+ 64 4651
+ 4647 17
+ 4636 4653
+ 4636 1
= 4654 4655
= 4653 1
+ 4632 5
+ 4613 4658
+ 4646 17
+ 4638 4660
+ 4638 1
= 4661 4662
= 4660 1
+ 4631 5
+ 4615 4665
+ 4645 17
+ 4640 4667
+ 4640 1
= 4668 4669
= 4667 1
+ 4619 5
+ 4618 4672
+ 4644 17
+ 4643 4674
+ 4643 1
= 4675 4676
= 4674 1
+ 5 4614
+ 17 4679
+ 112 25
+ 17 113
= 4681 4682
all 4398
spec 34 17 764
spec 4684 5 4685
spec 4683 4614 4686
+ 4614 5
+ 17 4688
+ 4639 17
+ 112 4690
= 4691 113
+ 4639 1
+ 1 4639
= 4693 4694
spec 15 4614 764
spec 4695 5 4696
refl 4689
law 4698
subst 4692 4688 4679 4697 4699
+ 4644 1
+ 112 4693
= 4701 4702
+ 1323 1
= 4704 4396
all 4705
spec 23 17 764
spec 4706 4614 4707
spec 4703 5 4708
subst 4678 4689 4680 4700 4709
subst 4678 4680 4620 4687 4710
refl 4673
law 4712
subst 4677 4672 4620 4711 4713
+ 4645 1
+ 4643 4701
= 4715 4716
* 364 364
* 127 4718
* 17 4719
+ 4720 5
+ 4721 1
+ 4720 8
= 4722 4723
all 4724
spec 23 4618 764
spec 4725 4619 4726
spec 4717 5 4727
subst 4671 4673 4621 4714 4728
refl 4666
law 4730
subst 4670 4665 4621 4729 4731
+ 4646 1
+ 4640 4715
= 4733 4734
* 17 3804
+ 4736 5
+ 4737 1
+ 4736 8
= 4738 4739
all 4740
spec 23 4615 764
spec 4741 4631 4742
spec 4735 5 4743
subst 4664 4666 4622 4732 4744
refl 4659
law 4746
subst 4663 4658 4622 4745 4747
+ 4647 1
+ 4638 4733
= 4749 4750
* 112 364
* 17 4752
+ 4753 5
+ 4754 1
+ 4753 8
= 4755 4756
all 4757
spec 23 4613 764
spec 4758 4632 4759
spec 4751 5 4760
subst 4657 4659 4623 4748 4761
refl 4652
law 4763
subst 4656 4651 4623 4762 4764
+ 4648 1
+ 4636 4749
= 4766 4767
+ 4688 1
+ 4614 8
= 4769 4770
all 4771
spec 23 64 764
spec 4772 4633 4773
spec 4768 5 4774
subst 4650 4652 4624 4765 4775
= 4628 42
= 4627 1
+ 4615 17
+ 64 4779
+ 51 112
* 4780 4781
+ 4640 112
+ 4636 4783
* 4784 4125
= 4785 1
+ 64 4613
+ 4787 4632
+ 4636 4638
+ 4789 1
+ 4636 4662
= 4790 4791
spec 4772 4613 4773
spec 4792 4632 4793
* 64 4781
* 4779 4781
+ 4795 4796
* 4636 4125
* 4783 4125
+ 4798 4799
= 4800 1
+ 4787 4796
+ 4789 4799
= 4803 4790
= 4799 1
+ 4615 4618
+ 4806 4619
+ 4640 4643
+ 4808 1
+ 4640 4676
= 4809 4810
spec 4741 4618 4742
spec 4811 4619 4812
* 4615 4781
* 17 4781
+ 4814 4815
* 4640 4125
* 112 4125
+ 4817 4818
= 4819 1
+ 4806 4815
+ 4808 4818
= 4822 4809
= 4818 1
+ 3979 4614
* 112 51
+ 4826 4639
= 4827 4694
spec 53 17 764
refl 4825
law 4830
subst 4828 3979 17 4829 4831
* 112 216
+ 4826 238
= 4833 4834
* 127 8
* 127 5
+ 4837 4484
= 4836 4838
all 4839
spec 74 17 764
spec 4840 51 4841
spec 4835 112 4842
subst 4824 4825 4619 4832 4843
refl 4821
law 4845
subst 4823 4815 4619 4844 4846
+ 1 4818
= 4819 4848
= 4817 1
* 4615 51
* 4615 112
+ 4851 4852
* 4640 51
* 4640 127
+ 4854 4855
= 4856 1
+ 4615 4852
+ 4640 4855
= 4859 4669
= 4855 1
* 4614 112
* 1 4862
* 4639 127
* 5 4864
= 4865 59
* 4639 1
* 112 4484
= 4867 4868
* 4837 1
* 127 59
= 4870 4871
all 4872
spec 86 17 764
spec 4873 112 4874
spec 4869 112 4875
refl 4863
law 4877
subst 4866 4862 4617 4876 4878
* 4640 1
* 5 4867
= 4880 4881
spec 85 4614 4481
spec 4882 112 4883
subst 4861 4863 4618 4879 4884
refl 4858
law 4886
subst 4860 4852 4618 4885 4887
+ 1 4855
= 4856 4889
spec 53 4615 764
refl 4853
law 4892
subst 4890 4851 4615 4891 4893
subst 4857 4858 4806 4888 4894
* 4640 216
+ 4854 4880
= 4896 4897
* 4736 8
* 4736 5
* 4736 1
+ 4900 4901
= 4899 4902
all 4903
spec 74 4615 764
spec 4904 51 4905
spec 4898 112 4906
subst 4850 4853 4806 4895 4907
refl 4816
law 4909
subst 4849 4814 4806 4908 4910
subst 4820 4821 4807 4847 4911
* 4783 1
+ 4880 238
= 4913 4914
* 4737 1
+ 4901 59
= 4916 4917
all 4918
spec 80 4615 764
spec 4919 17 4920
spec 4915 4781 4921
subst 4805 4816 4807 4912 4922
subst 4805 4807 4632 4813 4923
refl 4802
law 4925
subst 4804 4796 4632 4924 4926
+ 1 4799
= 4800 4928
= 4798 1
* 64 51
* 64 112
+ 4931 4932
* 4636 51
* 4636 127
+ 4934 4935
= 4936 1
+ 64 4932
+ 4636 4935
= 4939 4655
* 4636 1
* 5 70
= 4941 4942
spec 85 5 4481
spec 4943 112 4944
refl 4938
law 4946
subst 4940 4932 4613 4945 4947
+ 1 4935
= 4936 4949
spec 53 64 764
refl 4933
law 4952
subst 4950 4931 64 4951 4953
subst 4937 4938 4787 4948 4954
* 4636 216
+ 4934 4941
= 4956 4957
* 4614 8
* 4614 5
* 4614 1
+ 4960 4961
= 4959 4962
all 4963
spec 74 64 764
spec 4964 51 4965
spec 4958 112 4966
subst 4930 4933 4787 4955 4967
refl 4797
law 4969
subst 4929 4795 4787 4968 4970
subst 4801 4802 4788 4927 4971
* 4784 1
+ 4941 4913
= 4973 4974
* 4688 1
+ 4961 59
= 4976 4977
all 4978
spec 80 64 764
spec 4979 4779 4980
spec 4975 4781 4981
subst 4786 4797 4788 4972 4982
subst 4786 4788 4634 4794 4983
* 4780 283
* 4784 561
= 4986 4973
= 561 1
+ 112 51
spec 4376 51 4377
= 1 4151
= 4151 1
+ 112 0
s 4993
= 4158 193
add0 112
law 4996
refl 4994
law 4998
subst 4995 4993 112 4997 4999
addS 112 0
law 5001
subst 4992 4994 283 5000 5002
refl 4989
law 5004
subst 4991 4989 283 5003 5005
subst 4988 4989 4781 4990 5006
refl 4985
law 5008
subst 4987 283 4781 5007 5009
* 1 561
= 4627 5011
= 4626 1
+ 64 4615
+ 5014 17
+ 4636 4640
+ 5016 1
+ 4636 4669
= 5017 5018
spec 4772 4615 4773
spec 5019 17 5020
= 4626 1021
= 4625 1
* 1 4679
* 5 25
+ 4636 59
= 5025 5026
spec 73 5 4030
spec 5027 4614 5028
= 4625 59
= 4609 1
= 4609 42
= 4484 4476
spec 66 112 764
spec 5033 17 5034
refl 445
law 5036
subst 5032 348 4614 5035 5037
subst 5031 4688 4679 4697 5038
refl 448
law 5040
subst 5030 445 4679 5039 5041
subst 5023 5024 5014 5029 5042
refl 449
law 5044
subst 5022 448 5014 5043 5045
subst 5013 5015 4780 5021 5046
refl 450
law 5048
subst 5012 449 4780 5047 5049
subst 4778 4985 4782 5010 5050
subst 4778 4782 4634 4984 5051
refl 451
law 5053
subst 4777 450 4634 5052 5054
subst 4630 4635 4624 4776 5055
subst 4629 451 4624 5056 5054
+ 4618 4679
+ 4615 5058
+ 4613 5059
+ 64 5060
+ 17 5061
+ 17 4639
+ 4643 5063
+ 4640 5064
+ 4638 5065
+ 4636 5066
+ 112 5067
= 5068 1
+ 17 5060
+ 64 5070
+ 112 5066
+ 4636 5072
= 5073 4655
= 5072 1
+ 17 5059
+ 4613 5076
+ 112 5065
+ 4638 5078
= 5079 4662
= 5078 1
+ 17 5058
+ 4615 5082
+ 112 5064
+ 4640 5084
= 5085 4669
= 5084 1
+ 4618 4680
+ 112 5063
+ 4643 5089
= 5090 4676
refl 5088
law 5092
subst 5091 4680 4620 4687 5093
+ 112 4676
+ 4643 113
= 5095 5096
spec 4684 4618 4685
spec 5097 4679 5098
subst 5087 5088 4621 5094 5099
refl 5083
law 5101
subst 5086 5082 4621 5100 5102
+ 112 4669
+ 4640 113
= 5104 5105
spec 4684 4615 4685
spec 5106 5058 5107
subst 5081 5083 4622 5103 5108
refl 5077
law 5110
subst 5080 5076 4622 5109 5111
+ 112 4662
+ 4638 113
= 5113 5114
spec 4684 4613 4685
spec 5115 5059 5116
subst 5075 5077 4623 5112 5117
refl 5071
law 5119
subst 5074 5070 4623 5118 5120
+ 112 4655
+ 4636 113
= 5122 5123
spec 4684 64 4685
spec 5124 5060 5125
subst 5069 5071 4624 5121 5126
= 4611 113
= 4610 1
+ 1 1044
+ 51 5130
* 5131 4679
* 5 127
+ 5 5133
+ 51 5134
* 5135 5063
= 5136 1
+ 4613 4806
+ 64 5138
+ 4679 5139
+ 4638 4808
+ 4636 5141
+ 5063 5142
= 5143 1
+ 4618 4614
+ 4615 5145
+ 4613 5146
+ 64 5147
+ 5 5148
+ 4643 4639
+ 4640 5150
+ 4638 5151
+ 4636 5152
+ 17 5153
= 5154 1
+ 5 5147
+ 64 5156
+ 17 5152
+ 4636 5158
= 5159 4655
= 5158 1
+ 5 5146
+ 4613 5162
+ 17 5151
+ 4638 5164
= 5165 4662
= 5164 1
+ 5 5145
+ 4615 5168
+ 17 5150
+ 4640 5170
= 5171 4669
+ 17 4676
+ 4643 25
= 5173 5174
spec 4229 4618 4230
spec 5175 4614 5176
refl 5169
law 5178
subst 5172 5168 5058 5177 5179
+ 17 4669
+ 4640 25
= 5181 5182
spec 4229 4615 4230
spec 5183 5145 5184
subst 5167 5169 5059 5180 5185
refl 5163
law 5187
subst 5166 5162 5059 5186 5188
+ 17 4662
+ 4638 25
= 5190 5191
spec 4229 4613 4230
spec 5192 5146 5193
subst 5161 5163 5060 5189 5194
refl 5157
law 5196
subst 5160 5156 5060 5195 5197
+ 17 4655
+ 4636 25
= 5199 5200
spec 4229 64 4230
spec 5201 5147 5202
subst 5155 5157 5061 5198 5203
+ 4614 5139
+ 5 5205
+ 4639 5142
+ 17 5207
= 5208 25
= 5207 1
+ 4614 5138
+ 64 5211
+ 4639 5141
+ 4636 5213
= 5214 4655
= 5213 1
+ 4614 4806
+ 4613 5217
+ 4639 4808
+ 4638 5219
= 5220 4662
= 5219 1
+ 4614 4618
+ 4615 5223
+ 4639 4643
+ 4640 5225
= 5226 4669
spec 4695 4618 4696
refl 5224
law 5229
subst 5227 5223 5145 5228 5230
+ 4639 4669
+ 4640 4693
= 5232 5233
+ 3804 8
+ 3804 1
+ 5 5236
= 5235 5237
all 5238
spec 34 4614 764
spec 5239 4615 5240
spec 5234 4618 5241
subst 5222 5224 5146 5231 5242
refl 5218
law 5244
subst 5221 5217 5146 5243 5245
+ 4639 4662
+ 4638 4693
= 5247 5248
spec 5239 4613 5240
spec 5249 4806 5250
subst 5216 5218 5147 5246 5251
refl 5212
law 5253
subst 5215 5211 5147 5252 5254
+ 4639 4655
+ 4636 4693
= 5256 5257
spec 5239 64 5240
spec 5258 5138 5259
subst 5210 5212 5148 5255 5260
refl 5206
law 5262
subst 5209 5205 5148 5261 5263
+ 5063 1
+ 17 4693
= 5265 5266
spec 3882 4614 3883
spec 5267 5139 5268
subst 5144 5206 5149 5264 5269
subst 5144 5149 5061 5204 5270
* 51 4679
* 5130 4679
+ 5272 5273
* 51 5063
* 5134 5063
+ 5275 5276
= 5277 1
+ 4679 5273
+ 5063 5276
= 5280 5265
= 5276 1
+ 4613 4618
+ 5014 5283
+ 4638 4643
+ 5016 5285
= 5286 1
+ 4615 5283
+ 64 5288
+ 4640 5285
+ 4636 5290
= 5291 4655
+ 4640 4662
+ 4638 4669
= 5293 5294
+ 4736 1
+ 5 5296
= 4739 5297
all 5298
spec 34 4615 764
spec 5299 4613 5300
spec 5295 4618 5301
refl 5289
law 5303
subst 5292 5288 5138 5302 5304
spec 5019 5283 5020
subst 5287 5289 5139 5305 5306
* 1044 4679
+ 5024 5308
* 5 5063
* 5133 5063
+ 5310 5311
= 5312 1
+ 5014 5308
+ 5016 5311
= 5315 5017
= 5311 1
* 1044 5
* 1044 4614
+ 5318 5319
* 5133 17
* 5133 4639
+ 5321 5322
= 5323 1
+ 4613 5319
+ 4638 5322
= 5326 4662
= 5322 1
* 112 4614
* 1 5329
* 127 4639
* 5 5331
= 5332 59
= 5331 1
* 348 112
* 4608 127
= 5336 4476
refl 5335
law 5338
subst 5337 348 4614 5035 5339
= 1 5336
* 4608 1
* 127 238
= 5342 5343
all 4498
spec 86 112 764
spec 5345 17 5346
spec 5344 112 5347
subst 5341 5335 5329 5348 5339
subst 5334 5335 4862 5340 5349
subst 5334 4862 4617 4876 5350
refl 5330
law 5352
subst 5333 5329 4617 5351 5353
* 5133 1
* 5 4484
= 5355 5356
spec 85 112 4481
spec 5357 4614 5358
subst 5328 5330 4618 5354 5359
refl 5325
law 5361
subst 5327 5319 4618 5360 5362
+ 1 5322
= 5323 5364
= 5321 1
* 1 148
* 5 146
= 5368 59
spec 5033 5 5034
refl 5367
law 5371
subst 5369 148 769 5370 5372
spec 5357 5 5358
subst 5366 5367 4613 5373 5374
refl 5320
law 5376
subst 5365 5318 4613 5375 5377
subst 5324 5325 5283 5363 5378
* 5133 25
+ 5321 5355
= 5380 5381
* 17 364
* 5383 8
* 5383 5
* 5383 1
+ 5385 5386
= 5384 5387
all 5388
spec 74 1044 764
spec 5389 5 5390
spec 5382 4614 5391
subst 5317 5320 5283 5379 5392
refl 5314
law 5394
subst 5316 5308 5283 5393 5395
+ 1 5311
= 5312 5397
refl 5309
law 5399
subst 5398 5024 5014 5029 5400
subst 5313 5314 5284 5396 5401
* 5134 1
+ 59 5355
= 5403 5404
spec 79 1044 4056
spec 5405 4679 5406
subst 5282 5309 5284 5402 5407
subst 5282 5284 5139 5307 5408
refl 5279
law 5410
subst 5281 5273 5139 5409 5411
+ 1 5276
= 5277 5413
= 5275 1
* 51 4614
+ 4446 5416
* 51 4639
+ 1025 5418
= 5419 1
+ 5 5416
+ 17 5418
= 5422 25
spec 56 4614 764
refl 5421
law 5425
subst 5423 5416 4614 5424 5426
+ 1 5418
= 5419 5428
spec 56 5 764
refl 5417
law 5431
subst 5429 4446 5 5430 5432
subst 5420 5421 4679 5427 5433
* 51 25
+ 1025 55
= 5435 5436
* 51 8
+ 4446 55
= 5438 5439
all 5440
spec 74 51 764
spec 5441 5 5442
spec 5437 4614 5443
subst 5415 5417 4679 5434 5444
refl 5274
law 5446
subst 5414 5272 4679 5445 5447
subst 5278 5279 5140 5412 5448
* 5135 1
+ 55 5403
= 5450 5451
spec 1038 5130 1039
spec 5452 4679 5453
subst 5137 5274 5140 5449 5454
subst 5137 5140 5061 5271 5455
* 5131 445
* 5135 4609
= 5458 5450
refl 5457
law 5460
subst 5459 445 4679 5039 5461
* 1 4609
= 4610 5463
= 666 1
+ 5130 51
+ 5134 51
= 5467 1
+ 51 1044
+ 1 5469
+ 5 216
+ 51 8
= 5471 5472
spec 34 1 764
spec 33 51 5474
spec 5473 1044 5475
+ 1044 51
+ 1 5477
+ 5133 51
+ 5 5479
= 5480 8
+ 5133 1
+ 1 5133
= 5482 5483
spec 15 1044 764
spec 5484 51 5485
refl 5478
law 5487
subst 5481 5477 5469 5486 5488
+ 5134 1
+ 5 5482
= 5490 5491
spec 22 1044 3925
spec 5492 51 5493
subst 5468 5478 5470 5489 5494
subst 5468 5470 5131 5476 5495
s 5130
= 1 5467
+ 5130 0
s 5499
+ 5134 0
s 5501
= 5502 193
add0 5130
law 5504
refl 5500
law 5506
subst 5503 5499 5130 5505 5507
addS 5130 0
law 5509
subst 5468 5500 5497 5508 5510
refl 5466
law 5512
subst 5498 5466 5497 5511 5513
= 666 193
= 568 1
* 4781 1
* 4125 5
= 5518 1
+ 55 238
+ 4446 4837
= 5521 1
+ 1 238
+ 5 4837
= 5524 8
spec 5033 1 5034
refl 5523
law 5527
subst 5525 238 1044 5526 5528
+ 1 4837
= 5521 5530
refl 5520
law 5532
subst 5531 55 1 4543 5533
subst 5522 5523 5130 5529 5534
* 4125 1
+ 55 4484
= 5536 5537
spec 1038 112 1039
spec 5538 1 5539
subst 5519 5520 5130 5535 5540
= 568 64
refl 288
law 5543
subst 5542 283 4781 5007 5544
subst 5516 5517 5130 5541 5545
refl 444
law 5547
subst 5515 288 5130 5546 5548
subst 5465 5497 5466 5514 5549
subst 5465 5466 5131 5496 5550
refl 446
law 5552
subst 5464 444 5131 5551 5553
subst 5129 5457 5132 5462 5554
subst 5129 5132 5061 5456 5555
refl 447
law 5557
subst 5128 446 5061 5556 5558
subst 4612 5062 4624 5127 5559
subst 4612 4624 451 5057 5560
gen 5561
gen 5562
gen 5563
gen 5564
mp 456 4607 5565
intro 5566
imp 423 3319
all 5568
imp 5569 89
all 5570
imp 5571 89
imp 204 5572
all 5573
spec 5573 1 764
spec 92 1 764
mp 92 5575 5576
intro 5577
imp 287 3319
all 5579
imp 5580 89
all 5581
imp 5582 89
imp 379 5583
imp 5573 5584
all 5585
= 7 0
imp 5587 89
all 5588
imp 5589 89
imp 5590 434
all 5591
imp 5592 89
all 5593
imp 5594 89
imp 97 5595
ind 5573
* 933 1
* 303 0
s 5599
= 5598 5600
imp 5601 89
all 5602
imp 5603 89
imp 5590 5604
all 5605
spec 5593 0 764
spec 181 1 764
imp 97 186
imp 1799 5609
= 665 17
imp 5611 89
all 5612
imp 5613 89
imp 108 1839
imp 5614 5615
all 5616
spec 125 193 764
spec 5617 0 5618
spec 5610 1 5619
mp 5590 5620 764
spec 97 1 764
mp 97 5621 5622
mp 180 5608 5623
intro 5624
dne 5625
intro 5626
gen 5627
mp 5606 5607 5628
intro 5629
intro 5630
mp 5596 5597 5631
spec 1104 5 1106
mp 102 5633 1108
mp 379 5634 764
mp 204 764 5635
= 7 561
imp 5637 89
all 5638
imp 5639 89
* 833 17
s 5641
= 3329 5642
imp 5643 89
all 5644
imp 5645 89
imp 5640 5646
all 5647
imp 5648 89
all 5649
imp 5650 89
* 384 5
= 5652 3540
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
= 169 112
imp 5659 89
all 5660
imp 5661 89
* 514 5
= 5663 3551
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 931 5670
imp 3479 5671
imp 1945 5672
imp 1938 5673
imp 1420 1987
imp 229 5675
all 5676
* 685 5
s 3576
= 5678 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 379 5686
imp 2068 5687
imp 5677 5688
imp 1983 5689
all 5690
= 216 519
imp 5692 89
all 5693
imp 5694 89
= 59 690
imp 5696 89
all 5697
imp 5698 89
imp 363 5699
imp 229 5700
all 5701
* 1183 5
* 2159 1
s 5704
= 5703 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 379 5712
imp 375 5713
imp 5702 5714
imp 5695 5715
all 5716
all 5717
spec 400 112 764
spec 5718 17 5719
spec 5691 17 5720
spec 5674 5 5721
mp 359 5722 764
mp 371 5723 764
mp 922 5724 924
mp 5662 5725 764
= 7 563
imp 5727 89
all 5728
imp 5729 89
* 3684 17
s 5731
= 3716 5732
imp 5733 89
all 5734
imp 5735 89
imp 5730 5736
all 5737
imp 5738 89
all 5739
imp 5740 89
= 7 1337
imp 5742 89
all 5743
imp 5744 89
* 2261 1
* 2295 17
s 5747
= 5746 5748
imp 5749 89
all 5750
imp 5751 89
imp 5745 5752
all 5753
imp 5754 89
all 5755
imp 5756 89
* 127 5732
+ 5758 17
* 3684 5759
s 5760
= 3716 5761
imp 5762 89
all 5763
imp 5764 89
imp 5730 5765
all 5766
* 17 3540
+ 5768 1
spec 5755 5769 764
* 1183 1
= 5771 5
imp 5772 89
all 5773
imp 5774 89
s 3794
* 3378 5776
* 112 5776
+ 5778 5
* 833 5779
s 5780
= 1 5761
* 3684 1
s 5783
* 127 5784
+ 5785 1
* 3684 5786
s 5787
* 3686 5784
= 5788 5789
* 2295 1
s 5791
* 5 5792
+ 5793 1
* 2295 5794
s 5795
* 2295 5
s 5797
* 5798 5792
= 5796 5799
all 5800
spec 411 833 764
spec 5801 112 5802
spec 5790 5 5803
refl 5781
law 5805
subst 5782 5781 5777 5804 5806
= 1 127
imp 5808 89
* 3686 5732
= 3716 5810
imp 5811 89
all 5812
imp 5813 89
* 2295 364
s 5815
= 5771 5816
imp 5817 89
all 5818
imp 5819 89
* 5816 5
= 5771 5821
imp 5822 89
all 5823
imp 5824 89
imp 5820 5825
= 3636 17
imp 5827 89
all 5828
imp 5829 89
= 3636 69
imp 5831 89
all 5832
imp 5833 89
imp 5830 5834
all 5835
* 193 512
s 5837
spec 249 5838 764
spec 5836 3378 5839
spec 5826 5776 5840
= 7 364
imp 5842 89
all 5843
imp 5844 89
= 5746 5816
imp 5846 89
all 5847
imp 5848 89
imp 3713 5849
spec 5850 1 764
spec 209 127 3268
spec 252 1 764
spec 251 127 5853
mp 5730 5854 764
mp 1224 5852 5855
mp 5809 5856 764
mp 5845 5851 5857
mp 3720 5841 5858
mp 5814 764 5859
intro 5860
* 2295 112
s 5862
* 5816 5863
= 5746 5864
imp 5865 89
all 5866
imp 5867 89
subst 2730 1 127 764 2855
* 1337 690
s 5870
* 5871 1
= 5872 5
imp 5873 89
all 5874
imp 5875 89
* 5776 3378
= 1 5810
* 3686 1
* 1 3686
= 5879 5880
spec 66 3378 764
spec 5881 5776 5882
refl 5777
law 5884
subst 5878 5777 5877 5883 5885
* 563 519
s 5887
* 5888 1
= 5889 5732
imp 5890 89
all 5891
imp 5892 89
= 5872 5863
imp 5894 89
all 5895
imp 5896 89
* 5863 5
= 5872 5898
imp 5899 89
all 5900
imp 5901 89
imp 5897 5902
* 1549 893
s 5904
* 5905 1
= 5906 17
imp 5907 89
all 5908
imp 5909 89
= 5906 69
imp 5911 89
all 5912
imp 5913 89
imp 5910 5914
all 5915
* 561 512
s 5917
spec 249 5918 764
spec 5916 5776 5919
spec 5903 3378 5920
* 5918 17
= 5922 5776
spec 5891 17 764
mp 5923 5924 764
intro 5925
mp 5893 5921 5926
subst 5876 5877 5777 5886 5927
subst 5868 127 1 5869 5928
mp 5814 764 5929
intro 5930
mp 5809 5861 5931
intro 5932
dne 5933
subst 5775 5777 5781 5807 5934
intro 5935
gen 5936
mp 5767 5770 5937
intro 5938
mp 5757 764 5939
intro 5940
gen 5941
mp 5655 764 5942
intro 5943
dne 5944
mp 5741 764 5945
intro 5946
gen 5947
mp 5658 5726 5948
intro 5949
dne 5950
mp 5651 764 5951
intro 5952
gen 5953
mp 5571 5636 5954
intro 5955
dne 5956
intro 5957
intro 5958
gen 5959
mp 5586 5632 5960
mp 5574 5578 5961
intro 5962
intro 5963
gen 5964
gen 5965
mp 443 5567 5966
intro 5967
s 148
* 17 5969
+ 5970 5
* 112 5971
s 5972
= 5973 1
* 17 17
* 5 5975
* 1 5976
+ 1011 4636
+ 5977 5978
+ 51 5979
* 789 5969
= 1 5981
= 5981 1
+ 51 4636
+ 51 1011
* 5984 5985
+ 51 4614
+ 51 769
* 5987 5988
= 5989 1
+ 5977 4636
+ 5985 5991
* 5 4617
+ 5993 4614
+ 5988 5994
= 5995 1
+ 1011 5991
+ 51 5997
+ 769 5994
+ 51 5999
= 6000 216
+ 5993 1
+ 769 6002
+ 769 1
+ 5993 6004
= 6003 6005
+ 4637 8
+ 4637 1
+ 5 6008
= 6007 6009
all 6010
spec 34 1011 764
spec 6011 5977 6012
spec 6006 4636 6013
refl 5998
law 6015
subst 6001 5997 5979 6014 6016
+ 5988 1
+ 51 6004
= 6018 6019
+ 1017 1
= 6021 5472
all 6022
spec 23 51 764
spec 6023 1011 6024
spec 6020 5991 6025
subst 5996 5998 5980 6017 6026
* 51 5985
* 4636 5985
+ 6028 6029
* 51 5988
* 4614 5988
+ 6031 6032
= 6033 1
+ 5985 6029
+ 5988 6032
= 6036 6018
= 6032 1
+ 4636 5977
+ 4614 1
+ 1 4614
= 6040 6041
spec 15 4636 764
spec 6042 5977 6043
* 4636 1011
+ 4934 6045
* 4614 51
* 4614 769
+ 6047 6048
= 6049 1
+ 4636 6045
+ 4614 6048
= 6052 6040
= 6048 1
* 1 5975
* 5 6055
* 5 4616
* 17 6057
= 6058 1
* 64 5975
spec 4943 5975 4944
* 59 5975
* 69 4616
* 1 4616
= 6063 6064
= 70 1011
spec 66 5 764
spec 6066 1 6067
refl 6062
law 6069
subst 6065 59 64 6068 6070
= 1 6063
* 148 1
* 112 59
= 6073 6074
all 6075
spec 86 5 764
spec 6076 1 6077
spec 84 5975 6078
subst 6072 6062 6056 6079 6070
subst 6059 6062 6060 6071 6080
subst 6059 6060 5977 6061 6081
* 17 1011
* 5 6083
* 112 769
* 17 6085
= 6086 70
= 6085 1
* 1011 17
* 769 1
* 5 238
= 6090 6091
spec 85 17 4481
spec 6092 17 6093
* 70 17
* 148 112
= 6096 1044
= 238 1044
spec 66 17 764
spec 6098 1 6099
refl 6095
law 6101
subst 6097 70 1011 6100 6102
= 1 6096
spec 4873 1 4874
spec 6075 17 6105
subst 6104 6095 6083 6106 6102
subst 6088 6095 6089 6103 6107
subst 6088 6089 6055 6094 6108
refl 6084
law 6110
subst 6087 6083 6055 6109 6111
* 17 238
= 4961 6113
spec 6076 17 6077
spec 6114 1011 6115
subst 6054 6084 6056 6112 6116
subst 6054 6056 5977 6082 6117
refl 6051
law 6119
subst 6053 6045 5977 6118 6120
+ 1 6048
= 6049 6122
spec 53 4636 764
refl 6046
law 6125
subst 6123 4934 4636 6124 6126
subst 6050 6051 6039 6121 6127
* 4614 216
+ 6047 4961
= 6129 6130
* 4639 8
* 4639 5
+ 6133 4867
= 6132 6134
all 6135
spec 74 4636 764
spec 6136 51 6137
spec 6131 1011 6138
subst 6038 6046 6039 6128 6139
subst 6038 6039 5991 6044 6140
refl 6035
law 6142
subst 6037 6029 5991 6141 6143
+ 1 6032
= 6033 6145
= 6031 1
* 51 51
* 51 1011
+ 6148 6149
* 51 769
+ 6148 6151
= 6152 1
+ 51 6149
+ 51 6151
= 6155 216
spec 56 1011 764
refl 6154
law 6158
subst 6156 6149 1011 6157 6159
+ 1 6151
= 6152 6161
spec 56 51 764
refl 6150
law 6164
subst 6162 6148 51 6163 6165
subst 6153 6154 5985 6160 6166
* 51 216
+ 6148 55
= 6168 6169
spec 5441 51 5442
spec 6170 1011 6171
subst 6147 6150 5985 6167 6172
refl 6030
law 6174
subst 6146 6028 5985 6173 6175
subst 6034 6035 5992 6144 6176
* 5987 1
+ 55 4961
= 6178 6179
spec 1038 4636 1039
spec 6180 5985 6181
subst 5990 6030 5992 6177 6182
subst 5990 5992 5980 6027 6183
* 5984 402
* 5987 5969
= 6186 6178
= 5969 1
+ 1011 51
= 6004 1029
spec 15 1011 764
spec 6190 51 6191
s 1011
+ 769 51
= 1 6194
= 6194 1
+ 1011 0
s 6197
+ 769 0
s 6199
= 6200 193
add0 1011
law 6202
refl 6198
law 6204
subst 6201 6197 1011 6203 6205
addS 1011 0
law 6207
subst 6196 6198 6193 6206 6208
refl 6189
law 6210
subst 6195 6189 6193 6209 6211
= 5969 193
refl 402
law 6214
subst 6213 70 1011 6100 6215
subst 6188 6193 6189 6212 6216
subst 6188 6189 5985 6192 6217
refl 6185
law 6219
subst 6187 402 5985 6218 6220
* 1 5969
= 5981 6222
= 789 1
+ 4636 51
spec 6042 51 6043
s 4636
+ 4614 51
= 1 6228
= 6228 1
+ 4636 0
s 6231
+ 4614 0
s 6233
= 6234 193
add0 4636
law 6236
refl 6232
law 6238
subst 6235 6231 4636 6237 6239
addS 4636 0
law 6241
subst 6230 6232 6227 6240 6242
refl 6225
law 6244
subst 6229 6225 6227 6243 6245
= 789 193
spec 6098 5 6099
refl 407
law 6249
subst 6247 69 4636 6248 6250
subst 6224 6227 6225 6246 6251
subst 6224 6225 5984 6226 6252
refl 408
law 6254
subst 6223 407 5984 6253 6255
subst 5983 6185 5986 6221 6256
subst 5983 5986 5980 6184 6257
subst 5982 408 5980 6258 6255
+ 5979 51
+ 769 4614
+ 5993 6261
+ 6262 51
= 6263 1
+ 51 5978
+ 5977 6265
+ 5993 216
+ 51 6002
= 6267 6268
* 17 4642
+ 6270 8
+ 6270 1
+ 5 6272
= 6271 6273
all 6274
spec 34 5977 764
spec 6275 51 6276
spec 6269 5978 6277
+ 5978 51
+ 5977 6279
+ 6261 51
+ 5993 6281
= 6282 6002
= 6281 1
+ 1011 5984
+ 769 216
= 6286 6019
spec 6011 51 6012
spec 6287 4636 6288
+ 1011 6225
+ 769 6228
= 6291 6004
refl 6290
law 6293
subst 6292 6225 5984 6226 6294
+ 6261 1
+ 769 6040
= 6296 6297
+ 4637 5
+ 6299 1
= 6300 6007
all 6301
spec 23 1011 764
spec 6302 4636 6303
spec 6298 51 6304
subst 6284 6290 6285 6295 6305
subst 6284 6285 6265 6289 6306
refl 6280
law 6308
subst 6283 6279 6265 6307 6309
+ 6262 1
+ 5993 6296
= 6311 6312
+ 6270 5
+ 6314 1
= 6315 6271
all 6316
spec 23 5977 764
spec 6317 5978 6318
spec 6313 51 6319
subst 6264 6280 6266 6310 6320
subst 6264 6266 5980 6278 6321
s 5979
= 1 6263
+ 5979 0
s 6325
+ 6262 0
s 6327
= 6328 193
add0 5979
law 6330
refl 6326
law 6332
subst 6329 6325 5979 6331 6333
addS 5979 0
law 6335
subst 6264 6326 6323 6334 6336
refl 6260
law 6338
subst 6324 6260 6323 6337 6339
= 5973 193
= 5972 1
* 1 4636
+ 6343 5
+ 1 6344
* 17 6345
* 5 4614
+ 6347 17
+ 5 6348
* 112 6349
= 6350 1
* 17 6344
+ 70 6352
* 112 6348
+ 148 6354
= 6355 1
+ 1011 6352
+ 769 6354
= 6358 6004
= 6354 1
* 17 6343
+ 6361 69
* 112 6347
+ 6363 348
= 6364 1
+ 5977 69
+ 5993 348
= 6367 6002
refl 6366
law 6369
subst 6368 69 4636 6248 6370
+ 1 348
= 6364 6372
= 6363 1
* 17 4636
* 1 6375
* 5 5329
= 6377 59
= 5329 1
* 4636 17
spec 6114 17 6115
* 69 17
= 5335 1044
refl 6382
law 6384
subst 6383 69 4636 6248 6385
= 1 5335
* 348 1
* 112 70
= 6388 6389
spec 4873 5 4874
spec 6390 17 6391
subst 6387 6382 6375 6392 6385
subst 6379 6382 6380 6386 6393
subst 6379 6380 5976 6381 6394
refl 6376
law 6396
subst 6378 6375 5976 6395 6397
* 1011 4636
spec 6092 4636 6093
* 70 4636
* 148 4614
= 6402 4615
refl 6401
law 6404
subst 6403 70 1011 6100 6405
= 1 6402
spec 6075 4636 6105
subst 6407 6401 6361 6408 6405
subst 6374 6401 6399 6406 6409
subst 6374 6399 6376 6400 6410
subst 6374 6376 5977 6398 6411
refl 6362
law 6413
subst 6373 6361 5977 6412 6414
subst 6365 6366 5991 6371 6415
+ 6347 1
* 112 6417
+ 6363 238
= 6418 6419
spec 4840 6343 4841
spec 6420 5 6421
subst 6360 6362 5991 6416 6422
refl 6357
law 6424
subst 6359 6352 5991 6423 6425
+ 1 6354
= 6355 6427
refl 6353
law 6429
subst 6428 70 1011 6100 6430
subst 6356 6357 5997 6426 6431
spec 4840 1 4841
spec 3992 6344 6433
subst 6351 6353 5997 6432 6434
subst 6351 5997 5979 6014 6435
= 5972 238
= 5971 1
+ 6344 1
+ 6348 5
= 6440 1
+ 6343 13
+ 6347 8
+ 5 6417
= 6443 6444
* 17 4639
+ 6446 8
+ 6446 1
+ 5 6448
= 6447 6449
all 6450
spec 34 6343 764
spec 6451 1 6452
spec 6445 5 6453
+ 6343 8
+ 6347 18
= 6456 6417
refl 6455
law 6458
subst 6457 8 13 4187 6459
+ 6348 1
+ 6347 25
= 6461 6462
+ 6446 5
+ 6464 1
= 6465 6447
all 6466
spec 23 6343 764
spec 6467 5 6468
spec 6463 1 6469
subst 6441 6455 6442 6460 6470
subst 6441 6442 6345 6454 6471
= 5971 13
= 5970 1
* 5 5985
* 17 5988
= 6476 1
+ 5 6343
spec 3294 6343 3295
* 5 1011
+ 3976 6480
* 17 769
+ 3979 6482
= 6483 1
+ 5 6480
+ 17 6482
= 6486 25
= 6482 1
* 64 17
spec 4943 17 4944
* 59 17
* 69 112
= 6492 1044
refl 6491
law 6494
subst 6493 59 64 6068 6495
= 1 6492
spec 84 17 6078
subst 6497 6491 6480 6498 6495
subst 6488 6491 6489 6496 6499
subst 6488 6489 6343 6490 6500
refl 6485
law 6502
subst 6487 6480 6343 6501 6503
+ 1 6482
= 6483 6505
refl 6481
law 6507
subst 6506 3976 5 4002 6508
subst 6484 6485 6478 6504 6509
spec 4009 1011 4010
subst 6477 6481 6478 6510 6511
subst 6477 6478 6344 6479 6512
= 5970 70
refl 403
law 6515
subst 6514 402 5985 6218 6516
subst 6474 6475 6344 6513 6517
refl 404
law 6519
subst 6473 403 6344 6518 6520
subst 6438 6439 6345 6472 6521
refl 405
law 6523
subst 6437 404 6345 6522 6524
subst 6342 6346 5979 6436 6525
refl 406
law 6527
subst 6341 405 5979 6526 6528
subst 5974 6323 6260 6340 6529
subst 5974 6260 5980 6322 6530
subst 5974 5980 408 6259 6531
gen 6532
gen 6533
gen 6534
mp 412 5968 6535
intro 6536
* 1612 5
* 5918 1
s 6539
= 6538 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
= 58 364
imp 6548 89
all 6549
spec 1944 193 764
spec 220 1 764
mp 220 6551 6552
= 113 127
imp 6554 89
all 6555
imp 6556 89
imp 635 186
imp 1761 6558
spec 5617 17 5618
spec 6559 112 6560
+ 193 5
= 6562 17
spec 421 5 764
+ 6 17
= 6565 1
+ 51 13
+ 168 5
= 1 6568
= 6568 1
+ 51 17
+ 6571 5
= 6572 1
+ 51 18
= 6574 216
refl 5472
law 6576
subst 6575 8 13 4187 6577
+ 6571 1
+ 51 25
= 6579 6580
spec 6023 5 6024
spec 6581 1 6582
subst 6573 5472 6567 6578 6583
= 6568 13
= 168 1
spec 3294 51 3295
+ 17 51
= 1 6588
= 6588 1
+ 17 0
s 6591
= 6592 193
add0 5
law 6594
refl 1056
law 6596
subst 6593 1055 5 6595 6597
addS 5 0
law 6599
subst 6590 1056 6 6598 6600
refl 1050
law 6602
subst 6589 1050 6 6601 6603
subst 6586 1050 1017 6587 6604
refl 7
law 6606
subst 6585 6 1017 6605 6607
subst 6570 6021 6567 6584 6608
subst 6569 7 6567 6609 6607
+ 216 5
spec 6023 1 6024
spec 6022 5 6612
= 6565 42
refl 6562
law 6615
subst 6614 193 216 1069 6616
subst 6566 6611 6567 6613 6617
subst 6566 6567 7 6610 6618
subst 6566 7 17 764 6619
mp 6563 6564 6620
intro 6621
mp 423 6561 6622
mp 6557 6623 764
mp 931 6553 6624
* 2093 5
s 5889
= 6626 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
* 1612 1
* 1611 1611
* 1611 6636
s 6637
= 6635 6638
imp 6639 89
all 6640
= 216 1611
imp 6642 89
all 6643
imp 6644 89
spec 346 380 764
= 216 568
imp 6647 89
all 6648
imp 6649 89
imp 229 6650
imp 3487 6651
spec 236 168 764
spec 6652 364 6653
mp 3483 6654 3518
mp 1983 6655 764
mp 6645 6646 6656
* 563 690
s 6658
* 6659 5
s 5872
= 6660 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
* 561 17
* 561 2092
* 6669 6670
+ 6671 5
* 2093 6672
= 6673 6627
imp 6674 89
all 6675
imp 6676 89
* 283 5
* 283 1611
* 6678 6679
+ 6680 1
spec 6666 6681 764
* 1612 6681
* 5918 6680
s 6684
= 6683 6685
spec 6675 6680 764
= 6673 1
* 1612 6680
+ 6689 6635
* 2093 6671
+ 6691 6626
= 6692 1
+ 6689 6638
* 2092 2092
* 2092 6695
s 6696
+ 6691 6697
= 6698 1
* 513 6680
s 6700
+ 6689 6701
* 862 6671
s 6703
+ 6691 6704
= 6705 1
+ 1612 513
* 6707 6680
s 6708
+ 2093 862
* 6710 6671
s 6711
* 1 6671
s 6713
= 6712 6714
= 1 5888
= 5888 1
+ 283 168
* 6718 512
s 6719
+ 561 283
* 6721 519
s 6722
= 6723 1
+ 1611 513
s 6725
= 1 6710
+ 2093 1
+ 2092 1
s 6729
= 6728 6730
spec 11 1611 764
spec 6731 513 6732
refl 6707
law 6734
subst 6727 6707 6726 6733 6735
= 6723 193
* 6721 1
+ 571 288
= 6738 6739
+ 563 5
* 6741 1
+ 2726 59
= 6742 6743
all 6744
spec 80 283 764
spec 6745 168 6746
spec 6740 512 6747
refl 6720
law 6749
subst 6737 6719 6725 6748 6750
subst 6724 6726 6707 6736 6751
* 1 519
s 6753
= 5888 6754
+ 283 17
s 6756
= 1 6721
addS 283 17
law 6759
refl 6718
law 6761
subst 6758 6718 6757 6760 6762
= 563 193
+ 561 112
= 1 6765
refl 6756
law 6767
subst 6766 6756 127 764 6768
refl 561
law 6770
subst 6764 127 6756 6769 6771
subst 4150 6757 6718 6763 6772
refl 5918
law 6774
subst 6755 561 6718 6773 6775
subst 6717 6720 6707 6752 6776
subst 6716 5918 6707 6777 6775
refl 6709
law 6779
subst 6715 6707 5918 6778 6780
+ 6689 6700
s 6782
+ 6691 6703
s 6784
= 6785 193
= 1 6711
* 6710 1
* 2093 1
* 862 1
+ 6789 6790
= 6788 6791
+ 6659 5
* 6793 1
* 6659 1
+ 6795 59
= 6794 6796
all 6797
spec 80 1612 764
spec 6798 513 6799
spec 6792 6680 6800
refl 6708
law 6802
subst 6787 6708 6782 6801 6803
refl 6783
law 6805
subst 6786 6782 6708 6804 6806
addS 6689 6700
law 6808
subst 6706 6783 6709 6807 6809
subst 6706 6709 6685 6781 6810
+ 6691 193
= 6698 6812
= 1 6703
= 6703 1
* 168 6678
* 512 6679
* 6816 6817
* 519 6670
* 1 6819
= 6820 6696
* 283 6669
= 1 6822
= 6822 1
* 168 5
* 283 6825
* 283 17
* 561 6827
= 6828 571
refl 6826
law 6830
subst 6829 6825 512 764 6831
+ 6347 769
+ 4636 6833
+ 5 6834
= 1 6828
= 6828 1
+ 5 4636
* 4781 6838
* 4125 4619
= 6840 1
+ 6838 6833
+ 4619 1
+ 17 6040
= 6843 6844
spec 3882 4636 3883
spec 6845 6833 6846
* 51 6838
* 112 6838
+ 6848 6849
* 51 4619
* 127 4619
+ 6851 6852
= 6853 1
+ 6838 6849
+ 4619 6852
= 6856 6843
= 6852 1
+ 769 6347
+ 1 4637
= 6008 6860
spec 15 769 764
spec 6861 6347 6862
* 112 4636
+ 148 6864
* 127 4614
+ 146 6866
= 6867 1
+ 769 6864
+ 4637 6866
= 6870 6008
= 6866 1
* 5 348
* 17 4608
= 6874 70
refl 6873
law 6876
subst 6875 348 4614 5035 6877
* 769 17
* 4637 1
* 17 4484
= 6880 6881
spec 6076 112 6077
spec 6882 17 6883
* 148 17
* 146 112
= 6886 1044
refl 6885
law 6888
subst 6887 148 769 5370 6889
= 1 6886
* 146 1
* 127 70
= 6892 6893
spec 5345 5 5346
spec 6894 17 6895
subst 6891 6885 6864 6896 6889
subst 6872 6885 6879 6890 6897
subst 6872 6879 6873 6884 6898
subst 6872 6873 6347 6878 6899
refl 6869
law 6901
subst 6871 6864 6347 6900 6902
+ 1 6866
= 6867 6904
refl 6865
law 6906
subst 6905 148 769 5370 6907
subst 6868 6869 6859 6903 6908
* 127 25
+ 146 4484
= 6910 6911
* 364 8
+ 4486 4141
= 6913 6914
all 6915
spec 74 112 764
spec 6916 5 6917
spec 6912 4636 6918
subst 6858 6865 6859 6909 6919
subst 6858 6859 6833 6863 6920
refl 6855
law 6922
subst 6857 6849 6833 6921 6923
+ 1 6852
= 6853 6925
= 6851 1
* 51 4636
+ 4446 6928
+ 1025 5416
= 6930 1
+ 5 6928
+ 17 5416
= 6933 25
spec 56 4636 764
refl 6932
law 6936
subst 6934 6928 4636 6935 6937
+ 1 5416
= 6930 6939
refl 6929
law 6941
subst 6940 4446 5 5430 6942
subst 6931 6932 6838 6938 6943
spec 5437 4636 5443
subst 6927 6929 6838 6944 6945
refl 6850
law 6947
subst 6926 6848 6838 6946 6948
subst 6854 6855 6842 6924 6949
spec 5538 6838 5539
subst 6841 6850 6842 6950 6951
subst 6841 6842 6835 6847 6952
* 4781 6825
* 4125 6827
= 6955 5536
= 6827 1
* 6571 5
* 4781 17
= 6959 1
+ 4446 69
+ 1025 348
= 6962 1
+ 5 69
+ 17 348
= 6965 25
refl 6964
law 6967
subst 6966 69 4636 6248 6968
= 6962 6372
refl 6961
law 6971
subst 6970 4446 5 5430 6972
subst 6963 6964 6838 6969 6973
= 5517 5520
spec 1038 17 1039
spec 6975 5 6976
subst 6960 6961 6838 6974 6977
= 6827 1011
= 283 1
spec 1022 51 1023
= 1 4989
= 4989 1
= 4994 193
add0 17
law 6985
refl 6592
law 6987
subst 6984 6591 17 6986 6988
addS 17 0
law 6990
subst 6983 6592 168 6989 6991
refl 6588
law 6993
subst 6982 6588 168 6992 6994
subst 6980 6588 6571 6981 6995
refl 6825
law 6997
subst 6979 168 6571 6996 6998
subst 6957 6958 6838 6978 6999
refl 6954
law 7001
subst 6956 6825 6838 7000 7002
* 1 6827
= 6828 7004
subst 7005 283 4781 5007 6831
subst 6837 6954 6839 7003 7006
subst 6837 6839 6835 6953 7007
subst 6836 6826 6835 7008 6831
+ 5 769
* 6571 7010
+ 17 4637
* 4781 7012
= 7013 1
+ 4636 6347
+ 7010 7015
+ 4614 6446
+ 7012 7017
= 7018 1
+ 769 7015
+ 5 7020
+ 4637 7017
+ 17 7022
= 7023 25
= 7022 1
+ 4636 6859
+ 4637 6446
+ 4614 7027
= 7028 6040
refl 7026
law 7030
subst 7029 6859 6833 6863 7031
+ 4637 6040
+ 4614 6008
= 7033 7034
+ 4752 8
+ 4752 1
+ 5 7037
= 7036 7038
all 7039
spec 34 769 764
spec 7040 4636 7041
spec 7035 6347 7042
subst 7025 7026 6834 7032 7043
refl 7021
law 7045
subst 7024 7020 6834 7044 7046
+ 7012 1
+ 17 6008
= 7048 7049
spec 3882 769 3883
spec 7050 7015 7051
subst 7019 7021 6835 7047 7052
* 51 7010
* 17 7010
+ 7054 7055
* 51 7012
* 112 7012
+ 7057 7058
= 7059 1
+ 7010 7055
+ 7012 7058
= 7062 7048
= 7058 1
+ 69 6482
* 112 4637
+ 348 7066
= 7067 1
+ 4636 6482
+ 4614 7066
= 7070 6040
= 7066 1
* 4636 112
spec 6114 112 6115
* 348 127
= 7075 4476
refl 6492
law 7077
subst 7076 69 4636 6248 7078
= 1 7075
spec 6390 112 6391
subst 7080 6492 6482 7081 7078
subst 7072 6492 7073 7079 7082
subst 7072 7073 6347 7074 7083
refl 7069
law 7085
subst 7071 6482 6347 7084 7086
+ 1 7066
= 7067 7088
refl 7065
law 7090
subst 7089 69 4636 6248 7091
subst 7068 7069 7015 7087 7092
* 112 25
+ 348 238
= 7094 7095
spec 4840 5 4841
spec 7096 769 7097
subst 7064 7065 7015 7093 7098
refl 7061
law 7100
subst 7063 7055 7015 7099 7101
+ 1 7058
= 7059 7103
= 7057 1
+ 4446 6151
* 51 4637
+ 1025 7107
= 7108 1
+ 5 6151
+ 17 7107
= 7111 25
spec 56 769 764
refl 7110
law 7114
subst 7112 6151 769 7113 7115
+ 1 7107
= 7108 7117
refl 7106
law 7119
subst 7118 4446 5 5430 7120
subst 7109 7110 7010 7116 7121
spec 5437 769 5443
subst 7105 7106 7010 7122 7123
refl 7056
law 7125
subst 7104 7054 7010 7124 7126
subst 7060 7061 7016 7102 7127
spec 6975 7010 6976
subst 7014 7056 7016 7128 7129
subst 7014 7016 6835 7053 7130
* 6571 6678
* 4781 6669
= 7133 5517
= 6669 1
* 4781 5
* 4125 17
= 7137 1
+ 4446 148
+ 1025 146
= 7140 1
+ 5 148
+ 17 146
= 7143 25
refl 7142
law 7145
subst 7144 148 769 5370 7146
+ 1 146
= 7140 7148
refl 7139
law 7150
subst 7149 4446 5 5430 7151
subst 7141 7142 7010 7147 7152
spec 5538 5 5539
subst 7138 7139 7010 7153 7154
= 6669 1011
refl 6678
law 7157
subst 7156 283 4781 5007 7158
subst 7135 7136 7010 7155 7159
refl 7132
law 7161
subst 7134 6678 7010 7160 7162
* 1 6669
= 6822 7164
refl 6816
law 7166
subst 7165 168 6571 6996 7167
subst 6824 7132 7011 7163 7168
subst 6824 7011 6835 7131 7169
subst 6824 6835 6826 7009 7170
subst 6824 6826 1611 6832 7171
subst 6823 6816 1611 7172 7167
* 2092 1
= 7174 6696
= 1 6819
= 6819 1
* 512 283
* 7178 1611
* 519 561
* 7180 2092
* 1 2092
= 7181 7182
* 519 1
= 7184 6753
spec 66 512 764
spec 7185 283 7186
refl 7179
law 7188
subst 7183 7178 1611 7187 7189
= 1 7181
* 7180 1
* 519 571
= 7192 7193
* 690 5
* 7195 1
* 690 59
= 7196 7197
all 7198
spec 86 512 764
spec 7199 283 7200
spec 7194 1611 7201
subst 7191 7179 6817 7202 7189
subst 7177 7179 6636 7190 7203
refl 6817
law 7205
subst 7176 6817 6636 7204 7206
refl 6637
law 7208
subst 7175 6636 6817 7207 7209
subst 6821 1611 6816 7173 7210
* 6669 1
* 862 7212
* 6822 7184
= 7213 7214
* 3593 59
* 690 1
* 568 7217
= 7216 7218
all 7219
* 2722 59
* 1163 70
= 7221 7222
all 7223
all 7224
spec 354 168 764
spec 7225 512 7226
spec 7220 6678 7227
spec 7215 6679 7228
subst 6815 6818 6637 7211 7229
refl 6700
law 7231
subst 6814 6700 6637 7230 7232
refl 6694
law 7234
subst 6813 6637 6700 7233 7235
subst 6699 6702 6685 6811 7236
+ 6691 1
= 6692 7238
refl 6690
law 7240
subst 7239 6635 6638 764 7241
subst 6693 6694 6685 7237 7242
+ 6671 1
* 2093 7244
+ 6691 6789
= 7245 7246
* 6659 8
+ 6660 6795
= 7248 7249
all 7250
spec 74 1612 764
spec 7251 6680 7252
spec 7247 1 7253
subst 6688 6690 6685 7243 7254
mp 6686 6687 7255
intro 7256
mp 6677 6682 7257
intro 7258
mp 6668 764 7259
intro 7260
gen 7261
mp 6641 6657 7262
intro 7263
dne 7264
mp 6634 764 7265
intro 7266
gen 7267
mp 6550 6625 7268
intro 7269
dne 7270
mp 6547 764 7271
intro 7272
gen 7273
mp 378 764 7274
intro 7275
dne 7276
intro 7277
intro 7278
intro 7279
intro 7280
gen 7281
gen 7282
gen 7283
gen 7284
mp 401 6537 7285
intro 7286
* 4608 69
= 7288 1
* 112 83
* 112 69
* 127 7291
= 7292 1
* 112 4942
* 146 148
= 1 7295
spec 6894 70 6895
refl 350
law 7298
subst 7296 350 7294 7297 7299
= 7292 4484
= 7291 1
* 17 148
= 1 7303
= 7303 1
= 7303 70
refl 4942
law 7307
subst 7306 70 1011 6100 7308
subst 7305 6480 6343 6501 7309
subst 7304 4942 6343 7310 7308
* 17 64
= 6864 1
* 1 69
= 6873 59
refl 7314
law 7316
subst 7315 69 4636 6248 7317
* 1011 5
spec 6092 5 6093
* 70 5
= 6885 1011
refl 7321
law 7323
subst 7322 70 1011 6100 7324
= 1 6885
spec 6075 5 6105
subst 7326 7321 7312 7327 7324
subst 7313 7321 7319 7325 7328
subst 7313 7319 7314 7320 7329
subst 7313 7314 6343 7318 7330
= 7291 238
refl 83
law 7333
subst 7332 59 64 6068 7334
subst 7302 7312 6343 7331 7335
subst 7302 6343 4942 7311 7336
refl 7290
law 7338
subst 7301 83 4942 7337 7339
subst 7293 7294 350 7300 7340
spec 5344 59 5347
subst 7289 7290 350 7341 7342
gen 7343
gen 7344
gen 7345
gen 7346
mp 355 7287 7347
intro 7348
spec 337 1 764
mp 229 7350 764
* 168 1
* 17 5975
s 7353
= 7352 7354
imp 7355 89
all 7356
imp 7357 89
s 59
* 6 7359
= 7360 341
spec 7356 7359 764
s 64
* 193 7363
* 1 1
* 1 7365
s 7366
= 7364 7367
subst 2275 5 193 764 2277
* 6 5
s 7370
* 935 7371
= 7372 1
+ 7365 7366
+ 7365 7374
+ 7365 7375
+ 1 7376
+ 1 7377
+ 1 7378
+ 51 7379
+ 51 7380
* 193 193
* 193 7382
s 7383
* 6 6
* 6 7385
s 7386
= 1 7387
= 7387 1
+ 7380 51
+ 339 340
+ 339 7391
+ 339 7392
+ 5 7393
+ 5 7394
+ 5 7395
+ 51 7396
+ 7397 51
= 7398 1
+ 7379 51
+ 51 7400
+ 7396 51
+ 51 7402
= 7403 216
= 7402 1
+ 51 7378
+ 1 7406
spec 5473 7378 5475
+ 7378 51
+ 1 7409
+ 7395 51
+ 5 7411
= 7412 8
= 7411 1
+ 51 7377
+ 1 7415
spec 5473 7377 5475
+ 7377 51
+ 1 7418
+ 7394 51
+ 5 7420
= 7421 8
= 7420 1
+ 51 7376
+ 1 7424
spec 5473 7376 5475
+ 7376 51
+ 1 7427
+ 7393 51
+ 5 7429
= 7430 8
= 7429 1
+ 51 7375
+ 7365 7433
+ 339 216
+ 339 1
+ 51 7436
= 7435 7437
+ 5975 8
+ 5975 1
+ 5 7440
= 7439 7441
all 7442
spec 34 7365 764
spec 7443 51 7444
spec 7438 7375 7445
+ 7375 51
+ 7365 7447
+ 7392 51
+ 339 7449
= 7450 7436
= 7449 1
+ 51 7374
+ 7365 7453
spec 7438 7374 7445
+ 7374 51
+ 7365 7456
+ 7391 51
+ 339 7458
= 7459 7436
= 7458 1
+ 51 7366
+ 7365 7462
spec 7438 7366 7445
+ 7366 51
+ 7365 7465
+ 340 51
+ 339 7467
= 7468 7436
+ 340 1
+ 1 340
= 7470 7471
spec 15 7366 764
spec 7472 51 7473
refl 7466
law 7475
subst 7469 7465 7462 7474 7476
+ 7391 1
+ 339 7470
= 7478 7479
+ 5975 5
+ 7481 1
= 7482 7439
all 7483
spec 23 7365 764
spec 7484 7366 7485
spec 7480 51 7486
subst 7461 7466 7463 7477 7487
subst 7461 7463 7453 7464 7488
refl 7457
law 7490
subst 7460 7456 7453 7489 7491
+ 7392 1
+ 339 7478
= 7493 7494
spec 7484 7374 7485
spec 7495 51 7496
subst 7452 7457 7454 7492 7497
subst 7452 7454 7433 7455 7498
refl 7448
law 7500
subst 7451 7447 7433 7499 7501
+ 7393 1
+ 339 7493
= 7503 7504
spec 7484 7375 7485
spec 7505 51 7506
subst 7432 7448 7434 7502 7507
subst 7432 7434 7424 7446 7508
refl 7428
law 7510
subst 7431 7427 7424 7509 7511
+ 7394 1
+ 5 7503
= 7513 7514
spec 22 7376 3925
spec 7515 51 7516
subst 7423 7428 7425 7512 7517
subst 7423 7425 7415 7426 7518
refl 7419
law 7520
subst 7422 7418 7415 7519 7521
+ 7395 1
+ 5 7513
= 7523 7524
spec 22 7377 3925
spec 7525 51 7526
subst 7414 7419 7416 7522 7527
subst 7414 7416 7406 7417 7528
refl 7410
law 7530
subst 7413 7409 7406 7529 7531
+ 7396 1
+ 5 7523
= 7533 7534
spec 22 7378 3925
spec 7535 51 7536
subst 7405 7410 7407 7532 7537
subst 7405 7407 7380 7408 7538
refl 7401
law 7540
subst 7404 7400 7380 7539 7541
+ 7397 1
+ 51 7533
= 7543 7544
spec 6023 7379 6024
spec 7545 51 7546
subst 7399 7401 7381 7542 7547
s 7380
= 1 7398
+ 7380 0
s 7551
+ 7397 0
s 7553
= 7554 193
add0 7380
law 7556
refl 7552
law 7558
subst 7555 7551 7380 7557 7559
addS 7380 0
law 7561
subst 7399 7552 7549 7560 7562
refl 7390
law 7564
subst 7550 7390 7549 7563 7565
= 7387 193
= 7386 1
+ 1 7365
+ 1 7569
+ 51 7570
* 216 7571
+ 5 339
+ 5 7573
+ 51 7574
* 1017 7575
= 7576 1
+ 1 7375
+ 7571 7578
+ 5 7392
+ 7575 7580
= 7581 1
+ 7570 7578
+ 51 7583
+ 7574 7580
+ 51 7585
= 7586 216
= 7585 1
+ 7569 7578
+ 1 7589
+ 7573 7580
+ 5 7591
= 7592 8
= 7591 1
+ 7365 7578
+ 1 7595
+ 339 7580
+ 5 7597
= 7598 8
+ 339 8
+ 5 7436
= 7600 7601
spec 7443 1 7444
spec 7602 7375 7603
refl 7596
law 7605
subst 7599 7595 7377 7604 7606
+ 7573 1
= 7608 7601
spec 22 7365 3925
spec 7609 7578 7610
subst 7594 7596 7378 7607 7611
refl 7590
law 7613
subst 7593 7589 7378 7612 7614
+ 7574 1
+ 5 7608
= 7616 7617
spec 22 7569 3925
spec 7618 7578 7619
subst 7588 7590 7379 7615 7620
refl 7584
law 7622
subst 7587 7583 7379 7621 7623
+ 7575 1
+ 51 7616
= 7625 7626
spec 6023 7570 6024
spec 7627 7578 7628
subst 7582 7584 7380 7624 7629
* 51 7571
* 1 7571
+ 7631 7632
* 51 7575
* 5 7575
+ 7634 7635
= 7636 1
+ 7571 7632
+ 7575 7635
= 7639 7625
= 7635 1
* 1 7570
+ 52 7642
* 5 7574
+ 3976 7644
= 7645 1
+ 1 7642
+ 5 7644
= 7648 8
= 7644 1
* 1 7569
+ 7365 7651
* 5 7573
+ 339 7653
= 7654 7436
* 5 8
+ 339 59
= 7656 7657
spec 73 1 4030
spec 7658 7365 7659
refl 7652
law 7661
subst 7655 7651 7374 7660 7662
spec 7658 7569 7659
subst 7650 7652 7375 7663 7664
refl 7647
law 7666
subst 7649 7642 7375 7665 7667
+ 1 7644
= 7645 7669
refl 7643
law 7671
subst 7670 52 1 4038 7672
subst 7646 7647 7578 7668 7673
spec 4045 7570 4046
subst 7641 7643 7578 7674 7675
refl 7638
law 7677
subst 7640 7632 7578 7676 7678
+ 1 7635
= 7636 7680
= 7634 1
* 51 7570
+ 6148 7683
* 51 7574
+ 6148 7685
= 7686 1
+ 51 7683
+ 51 7685
= 7689 216
= 7685 1
* 51 7569
+ 55 7692
* 51 7573
+ 4446 7694
= 7695 1
+ 1 7692
+ 5 7694
= 7698 8
= 7694 1
* 51 7365
+ 55 7701
* 51 339
+ 4446 7703
= 7704 1
+ 1 7701
+ 5 7703
= 7707 8
spec 56 7365 764
refl 7706
law 7710
subst 7708 7701 7365 7709 7711
+ 1 7703
= 7704 7713
refl 7702
law 7715
subst 7714 55 1 4543 7716
subst 7705 7706 7569 7712 7717
spec 5441 1 5442
spec 5440 7365 7719
subst 7700 7702 7569 7718 7720
refl 7697
law 7722
subst 7699 7692 7569 7721 7723
+ 1 7694
= 7695 7725
refl 7693
law 7727
subst 7726 55 1 4543 7728
subst 7696 7697 7570 7724 7729
spec 5440 7569 7719
subst 7691 7693 7570 7730 7731
refl 7688
law 7733
subst 7690 7683 7570 7732 7734
+ 1 7685
= 7686 7736
refl 7684
law 7738
subst 7737 6148 51 6163 7739
subst 7687 7688 7571 7735 7740
spec 6170 7570 6171
subst 7682 7684 7571 7741 7742
refl 7633
law 7744
subst 7681 7631 7571 7743 7745
subst 7637 7638 7579 7679 7746
spec 1037 7571 1040
subst 7577 7633 7579 7747 7748
subst 7577 7579 7380 7630 7749
* 216 7382
* 1017 7385
= 7752 1035
= 7385 1
* 216 216
* 1017 1017
= 7756 1
+ 216 7569
spec 6022 7569 6612
* 1 216
+ 6168 7760
* 51 1017
* 5 1017
+ 7762 7763
= 7764 1
+ 216 7760
+ 1017 7763
= 7767 6021
= 7763 1
+ 52 7365
+ 3976 339
+ 1 339
= 7771 7772
refl 7770
law 7774
subst 7773 52 1 4038 7775
spec 4045 1 4046
subst 7769 7770 7569 7776 7777
refl 7766
law 7779
subst 7768 7760 7569 7778 7780
+ 1 7763
= 7764 7782
= 7762 1
+ 6148 4446
= 7785 1
+ 51 55
+ 51 4446
= 7788 216
refl 7787
law 7790
subst 7789 55 1 4543 7791
+ 1 4446
= 7785 7793
refl 6169
law 7795
subst 7794 6148 51 6163 7796
subst 7786 7787 216 7792 7797
spec 6170 1 6171
subst 7784 6169 216 7798 7799
refl 7761
law 7801
subst 7783 6168 216 7800 7802
subst 7765 7766 7758 7781 7803
spec 1037 216 1040
subst 7757 7761 7758 7804 7805
subst 7757 7758 7571 7759 7806
* 216 193
* 1017 6
= 7809 1035
refl 7808
law 7811
subst 7810 193 216 1069 7812
* 1 6
= 7385 7814
refl 7382
law 7816
subst 7815 193 216 1069 7817
subst 7754 7808 7755 7813 7818
subst 7754 7755 7571 7807 7819
refl 7751
law 7821
subst 7753 7382 7571 7820 7822
* 1 7385
= 7386 7824
refl 7383
law 7826
subst 7825 193 216 1069 7827
subst 7568 7751 7572 7823 7828
subst 7568 7572 7380 7750 7829
refl 7384
law 7831
subst 7567 7383 7380 7830 7832
subst 7389 7549 7390 7566 7833
subst 7389 7390 7381 7548 7834
subst 7388 7384 7381 7835 7832
+ 51 216
+ 51 7569
* 7837 7838
+ 51 1017
+ 51 7573
* 7840 7841
= 7842 1
+ 1 7578
+ 51 7844
+ 7838 7845
+ 5 7580
+ 51 7847
+ 7841 7848
= 7849 1
+ 7569 7845
+ 51 7851
+ 7573 7848
+ 51 7853
= 7854 216
= 7853 1
+ 7365 7845
+ 1 7857
+ 339 7848
+ 5 7859
= 7860 8
= 7859 1
+ 7365 7844
+ 51 7863
+ 339 7847
+ 51 7865
= 7866 216
= 7865 1
spec 7602 7578 7603
subst 7868 7596 7378 7607 7869
refl 7864
law 7871
subst 7867 7863 7378 7870 7872
spec 7438 7844 7445
subst 7862 7864 7406 7873 7874
refl 7858
law 7876
subst 7861 7857 7406 7875 7877
spec 7609 7845 7610
subst 7856 7858 7407 7878 7879
subst 7856 7407 7380 7408 7880
refl 7852
law 7882
subst 7855 7851 7380 7881 7883
+ 7841 1
+ 51 7608
= 7885 7886
spec 6023 7569 6024
spec 7887 7845 7888
subst 7850 7852 7381 7884 7889
* 51 7838
* 216 7838
+ 7891 7892
* 51 7841
* 1017 7841
+ 7894 7895
= 7896 1
+ 7838 7892
+ 7841 7895
= 7899 7885
= 7895 1
+ 1 7374
+ 7838 7902
+ 5 7391
+ 7841 7904
= 7905 1
+ 7569 7902
+ 51 7907
+ 7573 7904
+ 51 7909
= 7910 216
= 7909 1
+ 7365 7902
+ 1 7913
+ 339 7904
+ 5 7915
= 7916 8
spec 7602 7374 7603
refl 7914
law 7919
subst 7917 7913 7578 7918 7920
spec 7609 7902 7610
subst 7912 7914 7844 7921 7922
refl 7908
law 7924
subst 7911 7907 7844 7923 7925
spec 7887 7902 7888
subst 7906 7908 7845 7926 7927
* 1 7838
+ 7891 7929
* 5 7841
+ 7894 7931
= 7932 1
+ 7838 7929
+ 7841 7931
= 7935 7885
= 7931 1
+ 52 7651
+ 3976 7653
= 7939 1
+ 1 7651
+ 5 7653
= 7942 8
refl 7941
law 7944
subst 7943 7651 7374 7660 7945
+ 1 7653
= 7939 7947
refl 7938
law 7949
subst 7948 52 1 4038 7950
subst 7940 7941 7902 7946 7951
spec 4045 7569 4046
subst 7937 7938 7902 7952 7953
refl 7934
law 7955
subst 7936 7929 7902 7954 7956
+ 1 7931
= 7932 7958
= 7894 1
+ 6148 7692
+ 6148 7694
= 7962 1
+ 51 7692
+ 51 7694
= 7965 216
refl 7964
law 7967
subst 7966 7692 7569 7721 7968
= 7962 7725
refl 7961
law 7971
subst 7970 6148 51 6163 7972
subst 7963 7964 7838 7969 7973
spec 6170 7569 6171
subst 7960 7961 7838 7974 7975
refl 7930
law 7977
subst 7959 7891 7838 7976 7978
subst 7933 7934 7903 7957 7979
spec 1037 7838 1040
subst 7901 7930 7903 7980 7981
subst 7901 7903 7845 7928 7982
refl 7898
law 7984
subst 7900 7892 7845 7983 7985
+ 1 7895
= 7896 7987
refl 7893
law 7989
subst 7988 7891 7838 7976 7990
subst 7897 7898 7846 7986 7991
* 7840 1
+ 55 1035
= 7993 7994
spec 1038 216 1039
spec 7995 7838 7996
subst 7843 7893 7846 7992 7997
subst 7843 7846 7381 7890 7998
* 193 1
s 8000
* 7837 8001
* 7840 7371
= 8003 7993
= 7371 1
+ 7569 51
+ 7573 51
= 8007 1
+ 51 7365
+ 1 8009
spec 5473 7365 5475
+ 7365 51
+ 1 8012
+ 339 51
+ 5 8014
= 8015 8
= 7436 7772
spec 15 7365 764
spec 8017 51 8018
refl 8013
law 8020
subst 8016 8012 8009 8019 8021
spec 7609 51 7610
subst 8008 8013 8010 8022 8023
subst 8008 8010 7838 8011 8024
s 7569
= 1 8007
+ 7569 0
s 8028
+ 7573 0
s 8030
= 8031 193
add0 7569
law 8033
refl 8029
law 8035
subst 8032 8028 7569 8034 8036
addS 7569 0
law 8038
subst 8008 8029 8026 8037 8039
refl 8006
law 8041
subst 8027 8006 8026 8040 8042
= 7371 193
= 7370 1
* 216 1
* 1017 5
= 8047 1
+ 55 7365
+ 4446 339
= 8050 7772
refl 8049
law 8052
subst 8051 55 1 4543 8053
spec 1037 1 1040
subst 8048 8049 7569 8054 8055
= 7370 64
refl 8000
law 8058
subst 8057 193 216 1069 8059
subst 8045 8046 7569 8056 8060
refl 8001
law 8062
subst 8044 8000 7569 8061 8063
subst 8005 8026 8006 8043 8064
subst 8005 8006 7838 8025 8065
refl 8002
law 8067
subst 8004 8001 7838 8066 8068
* 1 7371
= 7372 8070
s 193
= 935 1
+ 216 51
+ 1017 51
= 8075 1
+ 51 1047
+ 51 1050
= 8078 216
refl 8077
law 8080
subst 8079 1047 216 1049 8081
spec 6022 51 6612
subst 8076 8077 7837 8082 8083
s 216
= 1 8075
+ 216 0
s 8087
+ 1017 0
s 8089
= 8090 193
add0 216
law 8092
refl 8088
law 8094
subst 8091 8087 216 8093 8095
addS 216 0
law 8097
subst 8076 8088 8085 8096 8098
refl 8074
law 8100
subst 8086 8074 8085 8099 8101
= 935 193
refl 8072
law 8104
subst 8103 193 216 1069 8105
subst 8073 8085 8074 8102 8106
subst 8073 8074 7837 8084 8107
* 8072 8001
refl 8109
law 8110
subst 8071 8072 7837 8108 8111
subst 7373 8002 7839 8069 8112
subst 7373 7839 7381 7999 8113
subst 7373 7381 7384 7836 8114
subst 7368 193 5 7369 8115
mp 7361 7362 8116
intro 8117
mp 7358 764 8118
intro 8119
gen 8120
mp 196 7351 8121
intro 8122
dne 8123
intro 8124
gen 8125
mp 347 7349 8126
intro 8127
spec 198 1 764
= 0 1
imp 8130 89
imp 229 8131
spec 189 0 764
spec 8132 1 8133
mp 229 8134 764
subst 2730 1 0 764 2855
mp 8130 8135 8136
intro 8137
mp 192 8129 8138
intro 8139
gen 8140
mp 338 8128 8141
intro 8142
imp 316 89
all 8144
= 2531 17
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 616 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
* 193 5
spec 300 8156 764
spec 8155 17 8157
imp 624 89
all 8159
imp 8160 89
spec 8159 1 764
imp 2538 624
* 381 1
+ 8164 5
= 8165 512
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 1388 8170
imp 8171 89
imp 8172 1814
all 8173
= 309 519
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 307 8179
imp 8180 89
= 519 318
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 307 8186
imp 8187 89
imp 8181 8188
all 8189
all 8190
spec 329 112 764
spec 8191 17 8192
spec 8174 5 8193
spec 8163 1 8194
mp 316 8195 764
mp 325 8162 8196
intro 8197
mp 8161 764 8198
intro 8199
gen 8200
mp 8145 8158 8201
intro 8202
dne 8203
gen 8204
gen 8205
gen 8206
mp 336 8143 8207
intro 8208
mp 315 764 2661
intro 8210
dne 8211
mp 307 764 8212
mp 313 764 764
intro 8214
intro 8215
mp 315 764 8216
intro 8217
dne 8218
spec 464 1 764
= 364 1
= 1 2674
subst 8222 309 127 764 2685
subst 8221 309 318 2686 8223
mp 319 8220 8224
intro 8225
mp 466 764 8226
intro 8227
gen 8228
mp 312 8219 8229
intro 8230
dne 8231
mp 322 8213 8232
intro 8233
intro 8234
gen 8235
gen 8236
gen 8237
gen 8238
mp 330 8209 8239
intro 8240
= 289 168
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 287 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 299 8251
all 8252
= 7 168
imp 8254 89
all 8255
imp 8256 89
+ 7352 5
= 8258 0
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8257 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
ind 299
+ 58 0
= 8270 0
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 220 8275
imp 8276 89
spec 8266 0 764
mp 220 764 6552
* 193 0
+ 8280 0
= 8281 0
spec 8272 0 764
* 6 0
+ 8284 0
= 8285 1
mul0 193
law 8287
add0 8280
law 8289
subst 8286 8280 0 8288 8290
mp 8282 8283 8291
intro 8292
mp 8274 8279 8293
intro 8294
mp 8277 8278 8295
intro 8296
mp 8268 8269 8297
+ 571 5
= 8299 283
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 5640 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
mp 293 764 764
intro 8310
intro 8311
mp 295 764 8312
intro 8313
dne 8314
+ 2726 5
= 8316 561
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 5730 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
= 6 283
imp 8327 89
+ 735 1
= 8329 561
imp 8330 89
all 8331
imp 8332 89
+ 571 168
= 8334 283
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
imp 8333 8339
imp 8340 89
spec 8324 6 764
imp 6586 89
s 283
+ 8344 1
= 8345 5
imp 8346 89
all 8347
imp 8348 89
imp 8343 8349
imp 1839 8350
spec 210 6 764
spec 8351 283 8352
mp 1782 8353 764
mp 8328 8354 764
mp 8333 764 8355
+ 288 6
= 8357 168
spec 8336 1 764
+ 568 168
= 8360 1
s 289
s 2708
= 8363 193
refl 8362
law 8365
subst 8364 289 17 764 8366
addS 288 5
law 8368
subst 8361 8362 168 8367 8369
mp 8358 8359 8370
intro 8371
mp 8338 8356 8372
intro 8373
mp 8341 8342 8374
intro 8375
mp 8326 764 8376
intro 8377
+ 571 0
= 8379 283
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 3487 8384
imp 8385 89
spec 8324 0 764
spec 220 112 764
mp 3487 764 8388
* 283 193
+ 8390 0
= 8391 168
spec 8381 193 764
+ 3161 0
= 8394 1
+ 288 283
= 3001 1
+ 64 1
+ 64 168
= 8398 8399
= 1 561
= 1 168
refl 6
law 8403
subst 8402 6 283 764 8404
refl 283
law 8406
subst 8401 283 6 8405 8407
+ 58 6
refl 8409
law 8410
subst 8400 6 283 8408 8411
subst 8397 8357 168 8370 8412
mulS 283 1
law 8414
add0 8390
law 8416
subst 8395 8390 8396 8415 8417
subst 8395 8396 168 8413 8418
mp 8392 8393 8419
intro 8420
mp 8383 8389 8421
intro 8422
mp 8386 8387 8423
intro 8424
mp 8326 764 8425
intro 8426
mp 8328 8378 8427
intro 8428
dne 8429
mp 8326 764 8430
intro 8431
gen 8432
mp 292 8315 8433
intro 8434
dne 8435
intro 8436
mp 295 764 2890
intro 8438
dne 8439
mp 287 8437 8440
mp 8309 764 8441
intro 8442
gen 8443
mp 298 764 8444
intro 8445
dne 8446
intro 8447
gen 8448
mp 8253 8298 8449
gen 8450
mp 301 8241 8451
intro 8452
= 8 283
imp 8454 89
all 8455
imp 8456 89
imp 8457 268
imp 229 8458
all 8459
imp 8460 272
imp 8461 89
imp 8462 89
imp 229 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 280 8468
all 8469
= 8 0
imp 8471 89
all 8472
imp 8473 89
imp 8474 268
imp 229 8475
all 8476
imp 8477 200
imp 8478 89
imp 8479 89
imp 229 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
ind 280
= 59 168
imp 8487 89
all 8488
imp 8489 89
imp 8474 8490
imp 229 8491
all 8492
imp 102 89
imp 8493 8494
imp 8495 89
imp 8496 89
imp 220 8497
imp 8498 89
spec 8483 193 764
= 216 0
imp 8501 89
all 8502
imp 8503 89
spec 181 0 764
imp 108 229
imp 225 8506
all 8507
spec 125 51 764
spec 8508 1 8509
spec 8507 0 8510
mp 229 8511 764
mp 8474 8512 764
mp 8504 8505 8513
intro 8514
dne 8515
intro 8516
intro 8517
gen 8518
mp 8493 764 8519
mp 102 8520 1108
intro 8521
mp 8496 8279 8522
intro 8523
mp 8499 8500 8524
intro 8525
mp 8485 8486 8526
= 8 561
imp 8528 89
all 8529
imp 8530 89
imp 8531 268
imp 229 8532
all 8533
imp 635 89
imp 8534 8535
imp 8536 89
imp 8537 89
imp 229 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
* 5 168
= 216 8544
imp 8545 89
all 8546
imp 8547 89
* 17 283
= 59 8549
imp 8550 89
all 8551
imp 8552 89
imp 8457 8553
imp 229 8554
all 8555
= 113 8544
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8556 8561
imp 8562 89
imp 8563 89
imp 8548 8564
imp 8565 89
spec 8541 7814 764
= 216 168
imp 8568 89
all 8569
imp 8570 89
spec 236 1 764
spec 235 6 8572
mp 229 8573 764
spec 220 5 764
mp 8571 8574 8575
mp 8548 764 8576
imp 8402 89
= 70 112
imp 8579 89
all 8580
imp 8581 89
= 70 148
imp 8583 89
all 8584
imp 8585 89
imp 8582 8586
spec 249 1 764
spec 248 5 8588
spec 8587 168 8589
imp 363 416
imp 229 8591
spec 8592 1 764
mp 229 8593 764
spec 251 17 5853
spec 209 168 3268
mp 8457 8596 764
mp 8578 8597 764
mp 287 8595 8598
mp 264 8594 8599
mp 268 8590 8600
mp 8553 764 8601
intro 8602
= 64 8544
spec 8551 5 764
= 1011 8549
subst 2730 1 168 764 2855
* 1 283
= 288 8608
spec 66 168 764
spec 8609 5 8610
subst 8606 168 1 8607 8611
mp 8604 8605 8612
intro 8613
mp 8553 764 8614
intro 8615
mp 8578 8603 8616
intro 8617
dne 8618
intro 8619
intro 8620
gen 8621
mp 8556 764 8622
= 8 8544
imp 8624 89
all 8625
imp 8626 89
spec 1535 1 1536
spec 3429 7814 8628
mp 121 8629 764
spec 259 1 764
spec 258 6 8631
mp 8571 8632 8575
mp 8627 8630 8633
mp 8560 8623 8634
intro 8635
mp 8563 8577 8636
intro 8637
mp 8566 8567 8638
intro 8639
intro 8640
mp 121 764 764
intro 8642
intro 8643
mp 273 764 8644
intro 8645
dne 8646
mp 121 8641 8647
intro 8648
mp 271 764 764
intro 8650
intro 8651
mp 273 764 8652
intro 8653
dne 8654
mp 271 8649 8655
intro 8656
mp 274 764 764
intro 8658
intro 8659
mp 276 764 8660
intro 8661
dne 8662
mp 274 8657 8663
intro 8664
mp 276 764 1739
intro 8666
dne 8667
mp 229 8665 8668
intro 8669
mp 277 8670 764
mp 8543 764 8671
intro 8672
gen 8673
mp 279 764 8674
intro 8675
dne 8676
intro 8677
gen 8678
mp 8470 8527 8679
gen 8680
mp 282 8453 8681
intro 8682
+ 3979 1
= 8684 69
imp 8685 89
all 8686
imp 8687 89
= 25 3979
imp 8689 89
all 8690
imp 8691 89
= 113 4826
imp 8693 89
all 8694
imp 8695 89
+ 4826 1
= 8697 5
imp 8698 89
all 8699
imp 8700 89
imp 8701 121
imp 8696 8702
spec 3430 3976 3431
spec 8703 59 8704
= 5 3976
spec 3275 3976 3276
= 1 3979
refl 3976
law 8709
subst 8708 3976 5 4002 8710
mp 8706 8707 8711
mp 8692 8705 8712
= 8697 148
imp 8714 89
all 8715
imp 8716 89
imp 229 8717
imp 922 8718
= 147 4837
imp 8720 89
all 8721
imp 8722 89
imp 108 8723
imp 3479 8724
all 8725
= 1216 112
imp 8727 89
all 8728
imp 8729 89
* 364 17
+ 8731 1
= 8732 148
imp 8733 89
all 8734
imp 8735 89
imp 108 8736
imp 8730 8737
all 8738
all 8739
spec 157 5 764
spec 8740 5 8741
spec 8726 51 8742
spec 8719 1 8743
mp 1774 8744 1776
mp 229 8745 764
mp 8688 8713 8746
intro 8747
gen 8748
gen 8749
mp 260 8683 8750
intro 8751
+ 6588 1
= 8753 1050
imp 8754 89
all 8755
imp 8756 89
= 4704 18
imp 8758 89
all 8759
imp 8760 89
imp 8761 3427
all 8762
spec 166 5 764
spec 8763 1 8764
spec 164 51 8765
= 169 1050
imp 8767 89
all 8768
imp 8769 89
= 8753 168
imp 8771 89
all 8772
imp 8773 89
+ 4989 1
= 8775 283
imp 8776 89
all 8777
imp 8778 89
= 8775 5
imp 8780 89
all 8781
imp 8782 89
imp 1839 8783
imp 8779 8784
+ 4151 1
= 8786 17
imp 8787 89
all 8788
imp 8789 89
= 8786 5
imp 8791 89
all 8792
imp 8793 89
imp 108 8794
imp 8790 8795
all 8796
spec 125 1050 764
spec 8797 6 8798
spec 8785 1047 8799
= 1050 6
imp 6590 8783
spec 110 1050 764
spec 8802 6 8803
subst 8402 6 1017 6605 8404
subst 6590 1017 6 8805 6587
mp 8801 8804 8806
mp 8774 8800 8807
= 7 1050
imp 8809 89
all 8810
imp 8811 89
= 665 168
imp 8813 89
all 8814
imp 8815 89
imp 186 1839
imp 8816 8817
spec 1852 193 1853
spec 8818 1047 8819
mp 173 8820 764
= 193 1047
imp 1046 186
spec 110 193 764
spec 8823 1047 8824
subst 1051 1047 216 1049 1067
subst 1046 216 1047 8826 1069
mp 8822 8825 8827
mp 8812 8821 8828
mp 8770 8808 8829
mp 8757 8766 8830
intro 8831
gen 8832
gen 8833
mp 253 8752 8834
intro 8835
= 4484 348
imp 8837 89
all 8838
imp 8839 89
* 112 64
= 8841 69
spec 8838 64 764
* 127 4636
= 8844 1
* 238 5
* 4837 17
= 8847 1011
refl 8846
law 8849
subst 8848 238 17 764 8850
= 1 8847
spec 5345 1 5346
spec 4872 5 8853
subst 8852 8846 8841 8854 8850
subst 8845 8846 69 8851 8855
mp 8842 8843 8856
intro 8857
mp 8840 764 8858
intro 8859
gen 8860
mp 241 764 8861
intro 8862
dne 8863
intro 8864
gen 8865
gen 8866
gen 8867
mp 250 8836 8868
intro 8869
+ 6148 1
= 8871 69
imp 8872 89
all 8873
imp 8874 89
= 216 6148
imp 8876 89
all 8877
imp 8878 89
= 8871 5
imp 8880 89
all 8881
imp 8882 89
imp 8883 229
imp 8879 8884
spec 8508 6148 8509
spec 8885 59 8886
= 51 6148
= 51 1
imp 8889 229
spec 110 51 764
spec 8890 6148 8891
= 1 6148
refl 6148
law 8894
subst 8893 6148 51 6163 8895
mp 8888 8892 8896
mp 8879 8887 8897
= 8871 148
imp 8899 89
all 8900
imp 8901 89
imp 229 8902
imp 493 8903
= 3498 4837
imp 8905 89
all 8906
imp 8907 89
imp 108 8908
imp 359 8909
all 8910
spec 3513 5 3514
spec 8911 51 8912
spec 8904 1 8913
mp 225 8914 764
mp 229 8915 764
mp 8875 8898 8916
intro 8917
intro 8918
gen 8919
gen 8920
mp 237 8870 8921
intro 8922
imp 97 220
spec 175 0 764
spec 8924 1 8925
mp 97 8926 5622
gen 8927
mp 221 8923 8928
intro 8929
spec 1852 1 1853
spec 5616 5 8931
spec 2244 1 2245
mp 108 8933 764
mp 187 8934 764
mp 186 8932 8935
mp 204 8936 764
mp 1830 1831 8937
intro 8938
dne 8939
intro 8940
intro 8941
gen 8942
gen 8943
mp 215 8930 8944
intro 8945
mp 192 8129 764
= 562 112
imp 8948 89
all 8949
imp 8950 89
spec 8949 1 764
+ 561 5
= 8953 1
= 1 133
refl 135
law 8956
subst 8955 135 17 764 8957
subst 3793 17 135 8958 3800
= 8953 128
+ 51 1021
+ 112 193
+ 127 6
= 1 8963
= 8963 1
+ 112 216
+ 127 1017
= 8967 1
+ 51 113
+ 51 1323
= 8970 216
spec 4376 1 4377
refl 8969
law 8973
subst 8971 113 1021 8972 8974
+ 127 216
+ 51 128
= 8976 8977
spec 4388 51 4389
spec 8978 1 8979
subst 8968 8969 8961 8975 8980
= 8963 128
refl 8962
law 8983
subst 8982 193 216 1069 8984
subst 8965 8966 8961 8981 8985
subst 8964 8962 8961 8986 8984
+ 4781 1
+ 4125 5
= 8989 1
+ 4125 1
= 8991 8977
spec 6023 112 6024
spec 8992 1 8993
subst 8990 8969 8961 8975 8994
= 8953 13
refl 665
law 8997
subst 8996 283 4781 5007 8998
subst 8954 8988 8961 8995 8999
subst 8954 8961 8962 8987 9000
subst 8960 193 5 7369 9001
subst 8954 135 17 8959 9002
mp 5611 8952 9003
intro 9004
mp 8951 764 9005
intro 9006
gen 9007
mp 196 8947 9008
intro 9009
dne 9010
mp 5614 764 9011
intro 9012
= 112 1
= 112 113
= 1 4993
refl 6591
law 9017
subst 9016 6591 17 6986 9018
subst 9015 0 1 8136 9019
subst 9014 25 5 764 9020
mp 37 764 9021
intro 9022
dne 9023
mp 5614 764 9024
intro 9025
mp 192 9013 9026
intro 9027
dne 9028
mp 5614 764 9029
intro 9030
gen 9031
mp 107 764 9032
intro 9033
dne 9034
intro 9035
intro 9036
gen 9037
gen 9038
mp 211 8946 9039
intro 9040
imp 186 89
= 8 168
imp 9043 89
all 9044
imp 9045 89
imp 9042 9046
all 9047
imp 206 9048
all 9049
imp 97 89
imp 9051 8474
all 9052
ind 206
mp 97 764 5622
intro 9055
dne 9056
intro 9057
gen 9058
mp 9053 9054 9059
= 25 283
imp 9061 89
all 9062
imp 9063 89
spec 175 1 764
spec 174 17 9065
imp 8535 363
spec 9067 1 764
= 562 6
imp 9069 89
all 9070
imp 9071 89
imp 635 9072
spec 175 17 764
spec 9073 1 9074
mp 121 9075 764
subst 1849 193 5 7369 9076
mp 5614 764 9077
intro 9078
mp 272 9068 9079
mp 264 9066 9080
subst 8531 193 5 7369 9081
mp 9064 764 9082
intro 9083
gen 9084
mp 196 8947 9085
intro 9086
dne 9087
mp 9046 764 9088
intro 9089
spec 97 6 764
subst 8457 0 1 8136 9091
mp 9046 764 9092
intro 9093
mp 192 9090 9094
intro 9095
dne 9096
intro 9097
gen 9098
intro 9099
gen 9100
mp 9050 9060 9101
mp 207 9041 9102
intro 9103
= 193 0
imp 9105 89
= 6 193
imp 9107 89
all 9108
imp 9109 89
imp 9106 9110
imp 198 9111
all 9112
= 0 0
imp 9114 89
= 0 193
imp 9116 89
all 9117
imp 9118 89
imp 9115 9119
ind 198
refl 0
law 9122
mp 9114 764 9123
intro 9124
dne 9125
intro 9126
mp 9120 9121 9127
= 193 193
spec 9108 1 764
refl 193
law 9131
mp 9129 9130 9132
intro 9133
intro 9134
intro 9135
gen 9136
mp 9113 9128 9137
mp 199 9104 9138
intro 9139
mp 186 8932 764
spec 110 1 764
spec 109 5 9142
subst 2275 5 1 764 2277
mp 2730 9143 9144
mp 204 9141 9145
mp 1830 1831 9146
intro 9147
intro 9148
gen 9149
gen 9150
mp 190 9140 9151
intro 9152
nz 1
law 9154
+ 5 193
= 9156 1055
+ 1 6
= 9158 1053
= 6 0
imp 9159 9160
+ 1 168
= 9162 13
= 168 5
imp 9163 9164
all 9165
spec 46 193 764
spec 9166 0 9167
spec 9161 5 9168
+ 17 6
= 9170 1
= 1 6591
refl 1055
law 9173
subst 9172 1055 5 6595 9174
subst 6570 5 1055 9175 764
+ 17 1017
= 9177 1
+ 17 216
= 9179 6580
spec 4229 51 4230
spec 9180 1 9181
subst 9178 5472 6567 6578 9182
= 9170 25
refl 9156
law 9185
subst 9184 193 216 1069 9186
subst 9171 5471 6567 9183 9187
subst 9171 6567 7 6610 9188
subst 9171 7 1055 9176 9189
mp 9157 9169 9190
mp 9105 9155 9191
mp 89 764 9192
intro 9193
gen 9194
mp 179 764 9195
intro 9196
dne 9197
intro 9198
gen 9199
mp 182 9153 9200
intro 9201
spec 8814 1 764
+ 283 5
= 9204 193
= 1 135
refl 25
law 9207
subst 9206 25 5 764 9208
subst 2275 5 25 9209 2277
= 9204 1
+ 51 42
s 25
s 135
= 1 9214
= 9214 1
+ 42 51
+ 5 112
+ 9218 51
= 9219 1
+ 1 6571
spec 5473 17 5475
+ 1 6588
+ 5 4989
= 9224 8
refl 9223
law 9226
subst 9225 6588 6571 6981 9227
+ 9218 1
= 9229 4227
spec 22 17 3925
spec 9230 51 9231
subst 9220 9223 9221 9228 9232
subst 9220 9221 9212 9222 9233
s 42
= 1 9219
+ 42 0
s 9237
+ 9218 0
s 9239
= 9240 193
add0 42
law 9242
refl 9238
law 9244
subst 9241 9237 42 9243 9245
addS 42 0
law 9247
subst 9220 9238 9235 9246 9248
refl 9217
law 9250
subst 9236 9217 9235 9249 9251
= 9214 193
spec 1022 1 1023
refl 9213
law 9255
subst 9253 25 42 9254 9256
subst 9216 9235 9217 9252 9257
subst 9216 9217 9212 9234 9258
subst 9215 9213 9212 9259 9256
+ 4781 5
= 9261 1
+ 51 135
= 9263 216
refl 6580
law 9265
subst 9264 25 42 9254 9266
= 8988 8969
spec 6023 17 6024
spec 9268 1 9269
subst 9262 6580 9212 9267 9270
= 9204 13
refl 169
law 9273
subst 9272 168 6571 6996 9274
subst 9211 6579 9212 9271 9275
subst 9211 9212 9213 9260 9276
subst 9205 25 5 9210 9277
mp 170 9203 9278
intro 9279
mp 8816 764 9280
intro 9281
gen 9282
mp 107 764 9283
intro 9284
dne 9285
intro 9286
gen 9287
gen 9288
mp 176 9202 9289
intro 9290
spec 130 1 764
+ 113 5
= 9293 18
= 4704 113
= 1323 112
imp 9295 9296
= 1133 8
= 1132 5
imp 9298 9299
all 9300
spec 40 113 764
spec 9301 17 9302
spec 9297 5 9303
+ 1323 17
= 9305 1
+ 1 9218
+ 133 5
= 1 9308
= 9308 1
+ 17 127
+ 9311 5
= 9312 1
+ 5 1021
spec 32 112 4245
+ 17 1323
= 9316 25
refl 4227
law 9318
subst 9317 113 1021 8972 9319
+ 9311 1
+ 17 128
= 9321 9322
spec 3882 112 3883
spec 9323 1 9324
subst 9313 4227 9314 9320 9325
subst 9313 9314 9307 9315 9326
= 9308 13
spec 4376 5 4377
refl 159
law 9330
subst 9328 135 9218 9329 9331
subst 9310 9229 9307 9327 9332
subst 9309 159 9307 9333 9331
+ 1021 5
+ 732 17
= 9336 1
+ 1 135
+ 5 133
= 9339 8
refl 9338
law 9341
subst 9340 135 9218 9329 9342
+ 732 1
= 9344 4397
spec 22 112 3925
spec 9345 5 9346
subst 9337 9338 9307 9343 9347
= 9305 42
refl 9293
law 9350
subst 9349 113 1021 8972 9351
subst 9306 9335 9307 9348 9352
subst 9306 9307 159 9334 9353
subst 9306 159 18 764 9354
mp 9294 9304 9355
mp 114 9292 9356
intro 9357
mp 132 764 9358
intro 9359
gen 9360
mp 162 764 9361
intro 9362
dne 9363
intro 9364
gen 9365
gen 9366
gen 9367
mp 167 9291 9368
intro 9369
* 364 112
+ 9371 1
= 9372 146
imp 9373 89
all 9374
imp 9375 89
* 512 127
+ 9377 1
= 9378 9371
imp 9379 89
all 9380
imp 9381 89
+ 769 4484
+ 9371 9383
= 9384 146
spec 9380 9383 764
+ 4637 64
+ 9377 9387
= 9388 1044
= 1 3762
refl 475
law 9391
subst 9390 475 127 764 9392
subst 2676 127 475 9393 2678
* 3762 5
+ 4637 9395
+ 9377 9396
* 3762 1
= 9397 9398
= 1 1323
refl 113
law 9401
subst 9400 113 17 764 9402
subst 3793 17 113 9403 3800
= 9397 1
+ 769 4752
+ 3806 9406
+ 64 9407
* 475 113
* 3762 1323
= 1 9410
= 9410 1
* 1075 1021
+ 17 512
* 9414 732
= 9415 1
+ 64 769
+ 3806 4752
+ 9417 9418
+ 4636 4637
* 127 512
+ 3825 9421
+ 9420 9422
= 9423 1
+ 769 9418
+ 64 9425
+ 4637 9422
+ 4636 9427
= 9428 4655
+ 4637 3852
+ 3825 6008
= 9430 9431
spec 7040 3806 7041
spec 9432 4752 9433
refl 9426
law 9435
subst 9429 9425 9407 9434 9436
+ 9420 1
+ 4636 6008
= 9438 9439
spec 4772 769 4773
spec 9440 9418 9441
subst 9424 9426 9408 9437 9442
* 5 1021
* 364 1021
+ 9444 9445
* 17 732
* 512 732
+ 9447 9448
= 9449 1
+ 9417 9445
+ 9420 9448
= 9452 9438
= 9448 1
+ 4141 9371
+ 4457 9377
= 9456 1
+ 3806 9371
+ 3825 9377
= 9459 3852
spec 4464 112 4465
refl 9458
law 9462
subst 9460 9371 4752 9461 9463
+ 1 9377
= 9456 9465
refl 9455
law 9467
subst 9466 4141 3806 4466 9468
subst 9457 9458 9418 9464 9469
* 512 8
+ 4457 4463
= 9471 9472
* 519 8
* 519 5
+ 9475 7184
= 9474 9476
all 9477
spec 74 364 764
spec 9478 1 9479
spec 9473 112 9480
subst 9454 9455 9418 9470 9481
refl 9451
law 9483
subst 9453 9445 9418 9482 9484
+ 1 9448
= 9449 9486
= 9447 1
+ 59 769
+ 69 4637
= 9490 6860
refl 9489
law 9492
subst 9491 59 64 6068 9493
spec 3993 1 3994
spec 72 112 9495
subst 9488 9489 9417 9494 9496
refl 9446
law 9498
subst 9487 9444 9417 9497 9499
subst 9450 9451 9419 9485 9500
* 9414 1
+ 70 4463
= 9502 9503
* 135 1
+ 238 59
= 9505 9506
all 9507
spec 80 5 764
spec 9508 364 9509
spec 9504 1021 9510
subst 9416 9446 9419 9501 9511
subst 9416 9419 9408 9443 9512
* 1075 113
* 9414 1323
= 9515 9502
refl 9514
law 9517
subst 9516 113 1021 8972 9518
* 1 1323
= 9410 9520
spec 4087 5 4088
refl 9409
law 9523
subst 9521 475 1075 9522 9524
subst 9412 9514 9413 9519 9525
subst 9412 9413 9408 9513 9526
subst 9411 9409 9408 9527 9524
+ 3806 769
+ 64 9529
+ 4752 9530
+ 3825 4637
+ 4636 9532
+ 9421 9533
= 9534 1
+ 4752 9529
+ 64 9536
+ 9421 9532
+ 4636 9538
= 9539 4655
= 9538 1
+ 4752 769
+ 3806 9542
+ 9421 4637
+ 3825 9544
= 9545 3852
+ 9421 1
+ 1 9421
= 9547 9548
spec 15 4752 764
spec 9549 769 9550
refl 9543
law 9552
subst 9546 9542 9406 9551 9553
+ 9421 3852
+ 3825 9547
= 9555 9556
* 364 519
+ 9558 8
+ 9558 1
+ 5 9560
= 9559 9561
all 9562
spec 34 4752 764
spec 9563 3806 9564
spec 9557 769 9565
subst 9541 9543 9407 9554 9566
refl 9537
law 9568
subst 9540 9536 9407 9567 9569
+ 9421 4655
+ 4636 9547
= 9571 9572
spec 9563 64 9564
spec 9573 9529 9574
subst 9535 9537 9408 9570 9575
* 475 1
+ 769 9577
+ 4752 9578
+ 9421 9396
= 9580 9547
= 9396 1
+ 64 3806
+ 769 9583
+ 4636 3825
+ 4637 9585
= 9586 1
+ 769 3806
+ 64 9588
+ 4637 3825
+ 4636 9590
= 9591 4655
spec 6861 3806 6862
refl 9589
law 9594
subst 9592 9588 9529 9593 9595
+ 4637 4655
= 9597 9439
spec 7040 64 7041
spec 9598 3806 9599
subst 9587 9589 9530 9596 9600
= 9396 6008
= 9395 1
* 1075 1
* 9414 5
= 9605 1
+ 59 4141
+ 69 4457
= 9608 1
+ 64 4141
+ 4636 4457
= 9611 4655
refl 9610
law 9613
subst 9612 4141 3806 4466 9614
= 9608 4470
refl 9607
law 9617
subst 9616 59 64 6068 9618
subst 9609 9610 9583 9615 9619
spec 9504 1 9510
subst 9606 9607 9583 9620 9621
= 9395 64
refl 9577
law 9624
subst 9623 475 1075 9522 9625
subst 9603 9604 9583 9622 9626
refl 9578
law 9628
subst 9602 9577 9583 9627 9629
subst 9582 9584 9530 9601 9630
refl 9579
law 9632
subst 9581 9578 9530 9631 9633
+ 1 9396
= 9397 9635
+ 9371 9578
refl 9637
law 9638
subst 9636 9371 4752 9461 9639
subst 9405 9579 9531 9634 9640
subst 9405 9531 9408 9576 9641
subst 9405 9408 9409 9528 9642
subst 9399 113 17 9404 9643
subst 9389 475 127 9394 9644
mp 9385 9386 9645
intro 9646
mp 9382 764 9647
intro 9648
gen 9649
mp 116 764 9650
intro 9651
dne 9652
mp 9376 764 9653
intro 9654
gen 9655
mp 131 764 9656
intro 9657
dne 9658
intro 9659
intro 9660
gen 9661
gen 9662
gen 9663
gen 9664
mp 158 9370 9665
intro 9666
+ 364 112
+ 9668 1
= 9669 133
imp 9670 89
all 9671
imp 9672 89
+ 512 127
+ 9674 1
= 9675 9668
imp 9676 89
all 9677
imp 9678 89
+ 9668 8
= 9680 133
spec 9677 8 764
+ 9674 18
= 9683 1021
+ 3762 1
= 9683 9685
= 9683 1
+ 112 364
+ 5 9688
+ 1 9689
+ 475 113
+ 3762 1323
= 1 9692
= 9692 1
+ 1075 1021
+ 9414 732
= 9696 1
+ 1 9688
+ 5 9698
spec 32 9688 4245
+ 364 1021
+ 5 9701
+ 512 732
+ 17 9703
= 9704 25
= 9703 1
+ 1 9668
+ 5 9674
= 9708 8
spec 4087 112 4088
refl 9707
law 9711
subst 9709 9668 9688 9710 9712
+ 512 8
+ 5 1228
= 9714 9715
+ 519 8
+ 5 1243
= 9717 9718
all 9719
spec 34 364 764
spec 9720 1 9721
spec 9716 112 9722
subst 9706 9707 9698 9713 9723
refl 9702
law 9725
subst 9705 9701 9698 9724 9726
+ 9414 1
+ 17 1228
= 9728 9729
spec 3882 364 3883
spec 9730 1021 9731
subst 9697 9702 9699 9727 9732
subst 9697 9699 9690 9700 9733
+ 1075 113
+ 9414 1323
= 9736 9728
refl 9735
law 9738
subst 9737 113 1021 8972 9739
+ 1 1323
= 9692 9741
refl 9691
law 9743
subst 9742 475 1075 9522 9744
subst 9694 9735 9695 9740 9745
subst 9694 9695 9690 9734 9746
subst 9693 9691 9690 9747 9744
+ 9688 13
+ 127 512
+ 9750 3934
= 9751 1
+ 1 1075
+ 112 9753
+ 5 9414
+ 127 9755
= 9756 1
+ 112 1075
+ 1 9758
+ 127 9414
+ 5 9760
= 9761 8
+ 127 25
= 9763 9322
spec 4388 5 4389
spec 9764 364 9765
refl 9759
law 9767
subst 9762 9758 9689 9766 9768
spec 4398 1075 4399
subst 9757 9759 9690 9769 9770
+ 364 13
+ 112 9772
+ 512 3934
+ 127 9774
= 9775 128
= 9774 1
+ 1 475
+ 5 3762
= 9779 8
refl 9778
law 9781
subst 9780 475 1075 9522 9782
spec 9716 5 9722
subst 9777 9778 9753 9783 9784
refl 9773
law 9786
subst 9776 9772 9753 9785 9787
+ 9750 1
+ 127 1228
= 9789 9790
+ 475 1
= 9792 4385
all 9793
spec 23 112 764
spec 9794 364 9795
spec 9791 13 9796
subst 9752 9773 9754 9788 9797
subst 9752 9754 9690 9771 9798
+ 9688 8
+ 9750 18
= 9801 9789
refl 9800
law 9803
subst 9802 8 13 4187 9804
+ 1 18
= 9683 9806
refl 9680
law 9808
subst 9807 9668 9688 9710 9809
subst 9687 9800 9749 9805 9810
subst 9687 9749 9690 9799 9811
subst 9687 9690 9691 9748 9812
subst 9686 113 17 9404 9813
subst 9684 475 127 9394 9814
mp 9681 9682 9815
intro 9816
mp 9679 764 9817
intro 9818
gen 9819
mp 116 764 9820
intro 9821
dne 9822
mp 9673 764 9823
intro 9824
gen 9825
mp 131 764 9826
intro 9827
dne 9828
intro 9829
intro 9830
gen 9831
gen 9832
gen 9833
gen 9834
mp 145 9667 9835
intro 9836
= 4396 17
spec 8728 8 764
+ 364 18
= 9840 1
= 9840 13
= 1 1132
subst 9843 1323 112 764 1330
refl 112
law 9845
subst 5808 112 1323 9844 9846
+ 1 732
+ 1132 5
= 1 9849
= 9849 1
+ 1539 5
= 9852 1
+ 5 2710
spec 32 127 4245
+ 17 475
= 9856 25
spec 4152 1 4153
refl 4397
law 9859
subst 9857 128 2710 9858 9860
+ 1539 1
+ 17 1216
= 9862 9863
spec 3882 127 3883
spec 9864 1 9865
subst 9853 4397 9854 9861 9866
subst 9853 9854 9848 9855 9867
= 9849 13
spec 4152 5 4153
refl 4704
law 9871
subst 9869 1323 732 9870 9872
subst 9851 9344 9848 9868 9873
subst 9850 4704 9848 9874 9872
+ 127 13
+ 364 3934
= 9877 1
+ 5 1132
= 9879 8
refl 9741
law 9881
subst 9880 1323 732 9870 9882
all 9716
spec 34 127 764
spec 9884 1 9885
spec 4387 5 9886
subst 9878 9741 9848 9883 9887
= 9840 1216
refl 4396
law 9890
subst 9889 8 13 4187 9891
subst 9841 9876 9848 9888 9892
subst 9841 9848 4704 9875 9893
subst 9842 1323 112 9847 9894
subst 9841 113 17 9404 9895
mp 9838 9839 9896
intro 9897
mp 8730 764 9898
intro 9899
gen 9900
mp 116 764 9901
intro 9902
dne 9903
mp 3427 764 9904
intro 9905
gen 9906
mp 116 764 9907
intro 9908
dne 9909
intro 9910
intro 9911
gen 9912
gen 9913
gen 9914
mp 126 9837 9915
intro 9916
= 1055 1
spec 106 0 764
= 6591 1
subst 9920 5 1 764 6595
mp 9918 9919 9921
intro 9922
intro 9923
gen 9924
gen 9925
mp 111 9917 9926
intro 9927
= 1047 193
spec 100 51 764
= 1 6
subst 9931 193 216 1069 9132
subst 1052 216 193 9932 1049
mp 9929 9930 9933
intro 9934
gen 9935
mp 103 9928 9936
intro 9937
spec 95 1 764
spec 3 1 764
mp 3 9939 9940
intro 9941
gen 9942
mp 98 9938 9943
intro 9944
= 1053 1
spec 90 0 764
mp 9946 9947 1059
intro 9948
gen 9949
mp 93 9945 9950
intro 9951
* 69 193
* 5 193
* 17 9954
= 9953 9955
imp 84 9956
all 9957
* 59 0
* 1 0
* 5 9960
= 9959 9961
ind 84
* 69 0
= 9964 1
* 5 0
* 17 0
= 9967 70
= 1 9966
mul0 1
law 9970
refl 9960
law 9972
subst 9969 9960 0 9971 9973
refl 9966
law 9975
subst 9968 0 9960 9974 9976
= 1 9967
mul0 5
law 9979
subst 9978 9966 0 9980 9976
subst 8130 9966 9961 9977 9981
mul0 59
law 9983
subst 9965 0 9961 9982 9984
mp 9962 9963 9985
* 348 6
= 9987 1
+ 82 69
* 348 5
+ 9990 348
= 9991 1
+ 83 69
+ 7291 348
= 9994 1
+ 59 5
* 17 9996
+ 69 17
* 112 9998
= 9999 238
* 17 6
= 1 10001
mulS 5 1
law 10003
refl 9954
law 10005
subst 10002 9954 9996 10004 10006
refl 9997
law 10008
subst 10000 9996 9954 10007 10009
= 1 9999
+ 69 1
* 112 10012
+ 7291 238
= 10013 10014
spec 4840 59 4841
spec 10015 5 10016
subst 10011 9997 9993 10017 10009
subst 9995 9997 9955 10010 10018
= 9991 6372
refl 9989
law 10021
subst 10020 82 83 764 10022
subst 9992 9993 9955 10019 10023
mulS 69 1
law 10025
subst 9988 9989 9955 10024 10026
intro 10027
gen 10028
mp 9958 9986 10029
gen 10030
gen 10031
mp 87 9952 10032
intro 10033
+ 112 17
* 10035 5
= 10036 1
* 1 18
* 5 10035
= 10039 1
+ 1011 64
+ 769 4636
= 10042 1
+ 70 64
+ 148 4636
+ 148 1
= 10045 10046
spec 66 1 764
spec 65 5 10048
refl 10044
law 10050
subst 10047 64 59 10049 10051
+ 1 4636
= 10042 10053
spec 65 17 10048
refl 10041
law 10056
subst 10054 1011 70 10055 10057
subst 10043 10044 77 10052 10058
* 5 113
+ 769 59
= 10060 10061
spec 73 17 4030
spec 10062 5 10063
subst 10040 10041 77 10059 10064
* 10035 1
* 1 10035
= 10066 10067
spec 66 18 764
spec 10068 1 10069
subst 10037 10038 77 10065 10070
gen 10071
gen 10072
gen 10073
mp 81 10034 10074
intro 10075
* 17 9156
* 17 193
+ 69 10078
= 10077 10079
imp 72 10080
all 10081
* 5 1053
+ 59 9966
= 10083 10084
ind 72
* 17 1055
= 10087 1
= 69 1
+ 59 0
+ 69 0
= 10091 10012
refl 10090
law 10093
subst 10092 0 9966 9981 10094
= 1 10091
add0 59
law 10097
subst 10096 10090 59 10098 10094
subst 10089 10090 10084 10095 10099
= 10087 70
refl 10083
law 10102
subst 10101 1053 1 1059 10103
subst 10088 59 10084 10100 10104
mp 10085 10086 10105
* 112 9170
= 10107 1
* 17 9
s 18
* 112 10110
= 10111 1
+ 68 17
* 112 18
+ 10114 112
= 10115 1
+ 71 17
+ 348 148
+ 10118 112
= 10119 1
+ 70 17
+ 69 10121
+ 148 112
+ 348 10123
+ 348 1
= 10124 10125
* 112 6
= 1 10127
mulS 17 1
law 10129
refl 10078
law 10131
subst 10128 10078 10121 10130 10132
refl 10122
law 10134
subst 10126 10121 10078 10133 10135
+ 10118 1
+ 348 10046
= 10137 10138
+ 4608 5
+ 10140 1
+ 4608 8
= 10141 10142
all 10143
spec 23 69 764
spec 10144 70 10145
spec 10139 17 10146
subst 10120 10122 10079 10136 10147
= 10115 1021
refl 10113
law 10150
subst 10149 68 71 764 10151
subst 10116 10117 10079 10148 10152
mulS 17 8
law 10154
subst 10112 10113 10079 10153 10155
= 10107 238
addS 5 1
law 10158
refl 10077
law 10160
subst 10157 9156 9 10159 10161
subst 10108 10109 10079 10156 10162
intro 10163
gen 10164
mp 10082 10106 10165
gen 10166
gen 10167
mp 75 10076 10168
intro 10169
= 9954 8156
imp 65 10171
all 10172
= 9960 48
ind 65
= 9966 1
= 1 990
spec 49 1 764
refl 48
law 10179
subst 10177 48 0 10178 10180
subst 10176 0 48 10181 9971
mp 10174 10175 10182
= 10001 1
= 9998 1
+ 64 5
* 6 17
= 1 10187
spec 62 1 764
spec 61 5 10189
refl 8156
law 10191
subst 10188 8156 10186 10190 10192
= 9998 42
refl 9996
law 10195
subst 10194 59 64 764 10196
subst 10185 10186 8156 10193 10197
subst 10184 9996 8156 10198 10004
intro 10199
gen 10200
mp 10173 10183 10201
gen 10202
mp 67 10170 10203
intro 10204
* 6 193
+ 9954 193
= 10206 10207
imp 61 10208
all 10209
+ 9960 0
= 8280 10211
ind 61
= 8284 1
+ 9966 0
= 1 10215
add0 9960
law 10217
refl 10211
law 10219
subst 10216 10211 9960 10218 10220
subst 8130 9960 10211 10221 9974
subst 10214 0 10211 10222 8288
mp 10212 10213 10223
* 168 6
= 10225 1
+ 6825 168
= 10227 1
+ 60 6
+ 69 5
+ 10230 168
= 10231 1
+ 60 5
s 10233
+ 10230 17
s 10235
= 10236 1
+ 9996 1
s 10238
+ 9998 5
s 10240
= 10241 1
+ 9996 193
+ 9998 6
= 10244 9158
refl 10243
law 10246
subst 10245 9996 9954 10007 10247
= 1 10244
addS 9996 1
law 10250
subst 10249 10243 10239 10251 10247
subst 10242 10243 10207 10248 10252
= 10236 193
+ 10230 1
+ 10012 5
= 10255 10256
+ 445 1
+ 10125 5
= 10258 10259
all 10260
spec 29 59 764
spec 10261 1 10262
spec 10257 5 10263
refl 10234
law 10265
subst 10254 10233 10238 10264 10266
subst 10237 10239 10207 10253 10267
addS 60 5
law 10269
subst 10232 10234 10207 10268 10270
= 10227 9162
subst 10272 58 60 764 8411
subst 10228 10229 10207 10271 10273
mulS 6 1
law 10275
subst 10226 8409 10207 10274 10276
intro 10277
gen 10278
mp 10210 10224 10279
gen 10280
mp 63 10205 10281
intro 10282
* 51 193
= 10284 193
imp 56 10285
all 10286
* 51 0
= 10288 0
ind 56
mul0 51
law 10291
mp 10289 10290 10292
* 51 6
= 10294 1
+ 55 51
+ 4446 51
= 10297 1
+ 55 0
s 10299
+ 4446 0
s 10301
= 10302 1
s 55
s 4446
= 10305 193
refl 10304
law 10307
subst 10306 55 1 764 10308
= 10302 193
add0 55
law 10311
refl 10300
law 10313
subst 10310 10299 55 10312 10314
subst 10303 10304 193 10309 10315
addS 55 0
law 10317
subst 10298 10300 193 10316 10318
mulS 51 1
law 10320
subst 10295 10296 193 10319 10321
intro 10322
gen 10323
mp 10287 10293 10324
mp 57 10283 10325
intro 10326
= 3976 1
+ 9960 1
+ 9966 5
= 10330 1
= 10330 13
refl 10329
law 10333
subst 10332 9960 0 9971 10334
subst 10331 2 1 9940 10335
mulS 1 0
law 10337
subst 10328 10329 1 10336 10338
gen 10339
mp 54 10327 10340
intro 10341
* 0 193
= 10343 0
imp 49 10344
all 10345
* 0 0
= 10347 0
ind 49
mul0 0
law 10350
mp 10348 10349 10351
* 0 6
= 10353 1
+ 48 0
+ 990 0
= 10356 1
add0 48
law 10358
subst 10357 48 0 764 10359
mulS 0 1
law 10361
subst 10354 10355 0 10360 10362
intro 10363
gen 10364
mp 10346 10352 10365
mp 50 10342 10366
intro 10367
= 113 25
imp 10369 2707
= 128 8
= 127 5
imp 10371 10372
all 10373
spec 40 17 764
spec 10374 5 10375
spec 10370 1 10376
= 135 1
= 9218 1
spec 14 5 1048
subst 10379 13 8 10380 764
subst 10378 42 8 10381 9254
mp 36 10377 10382
intro 10383
gen 10384
gen 10385
gen 10386
mp 47 10368 10387
intro 10388
+ 17 193
= 10390 9156
imp 10391 37
imp 38 10392
all 10393
= 1055 1053
imp 10395 104
ind 38
subst 9920 1053 1 1059 764
subst 2241 1055 1 10398 9175
intro 10399
mp 10396 10397 10400
= 9213 9
inj 25 8
law 10403
+ 112 6
= 10405 1
subst 10406 9156 9 10159 764
= 1 10405
addS 17 1
law 10409
refl 10390
law 10411
subst 10408 10390 9213 10410 10412
subst 9216 10390 9 10407 10413
mp 10402 10404 10414
mp 36 764 10415
intro 10416
intro 10417
gen 10418
mp 10394 10401 10419
gen 10420
gen 10421
mp 41 10389 10422
intro 10423
+ 112 18
= 10425 1
+ 10035 5
= 10427 1
+ 3934 1
+ 17 112
+ 10430 1
= 10431 4682
spec 3882 17 3883
spec 10432 1 10433
= 10427 13
spec 1022 5 1023
refl 19
law 10437
subst 10435 18 3934 10436 10438
subst 10428 10429 31 10434 10439
= 1 10427
+ 10035 1
= 10442 4681
spec 4706 5 4707
spec 10443 1 10444
subst 10441 19 20 10445 10438
subst 10426 19 31 10440 10446
gen 10447
gen 10448
gen 10449
mp 35 10424 10450
intro 10451
+ 17 13
+ 135 17
= 1 10454
spec 4706 1 4707
spec 3881 5 10456
refl 26
law 10458
subst 10455 26 10453 10457 10459
= 10425 113
refl 20
law 10462
subst 10461 8 13 4187 10463
subst 10426 10453 26 10460 10464
subst 10428 20 26 10465 10445
gen 10466
gen 10467
gen 10468
mp 30 10452 10469
intro 10470
+ 18 193
+ 17 9156
= 10472 10473
imp 21 10474
all 10475
+ 8 0
+ 5 1053
= 10477 10478
ind 21
+ 18 0
= 10481 1
= 18 25
= 1 1055
refl 1053
law 10485
subst 10484 1053 1 1059 10486
refl 8
law 10488
subst 10483 1 1053 10487 10489
add0 8
law 10491
subst 10482 8 10478 10490 10492
mp 10479 10480 10493
+ 10035 6
= 10495 1
s 19
s 10427
= 10498 1
s 20
s 10425
= 10501 1
+ 17 9
+ 112 10110
= 10504 113
= 1 9170
subst 10506 9156 9 10159 9186
refl 10503
law 10508
subst 10505 9 9156 10507 10509
= 1 10504
addS 17 8
law 10512
subst 10511 10503 10500 10513 10509
subst 10502 10503 10473 10510 10514
= 10498 193
refl 10497
law 10517
subst 10516 19 20 764 10518
subst 10499 10500 10473 10515 10519
addS 18 1
law 10521
subst 10496 10497 10473 10520 10522
intro 10523
gen 10524
mp 10476 10494 10525
gen 10526
gen 10527
mp 24 10471 10528
intro 10529
= 9156 6562
imp 14 10531
all 10532
= 1053 2
ind 14
+ 0 5
= 1 10536
refl 2
law 10538
subst 10537 2 1 9940 10539
subst 9918 1 2 10540 1059
mp 10534 10535 10541
= 10110 1
s 13
= 1 6565
spec 11 1 764
spec 10 5 10546
subst 10545 6562 10544 10547 6616
= 10110 193
refl 9
law 10550
subst 10549 8 13 764 10551
subst 10543 10544 6562 10548 10552
subst 9171 9 6562 10553 10159
intro 10554
gen 10555
mp 10533 10542 10556
gen 10557
mp 16 10530 10558
intro 10559
+ 6 193
s 9156
= 10561 10562
imp 10 10563
all 10564
+ 193 0
= 10566 1054
ind 10
+ 6 0
= 10569 1
subst 9107 1 1053 10487 9132
add0 193
law 10572
subst 10570 193 1054 10571 10573
mp 10567 10568 10574
+ 168 6
= 10576 1
s 7
s 6568
= 10579 1
s 9
s 10110
= 10582 193
refl 10581
law 10584
subst 10583 9 9156 10507 10585
= 10579 193
refl 10578
law 10588
subst 10587 7 9 764 10589
subst 10580 10581 10562 10586 10590
addS 6 1
law 10592
subst 10577 10578 10562 10591 10593
intro 10594
gen 10595
mp 10565 10575 10596
gen 10597
mp 12 10560 10598
intro 10599
+ 0 193
= 10601 193
imp 3 10602
all 10603
+ 0 0
= 10605 0
ind 3
add0 0
law 10608
mp 10606 10607 10609
+ 0 6
= 10611 1
s 2
s 10536
= 10614 193
refl 10613
law 10616
subst 10615 2 1 764 10617
addS 0 1
law 10619
subst 10612 10613 193 10618 10620
intro 10621
gen 10622
mp 10604 10610 10623
mp 4 10600 10624"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 + n3)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n3))) → False)) → False) → False)) → False))))) → (n4 = (n2 * n3)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 + n3)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n3))))))))) → (n4 = (n2 * n3))))))))))) :=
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
