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
v n9
* 83 84
s 85
= 3 86
imp 87 10
all 88
imp 89 10
v n10
* 2 86
+ 92 0
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
* 83 33
s 101
= 3 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 0
= 40 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
= 25 40
imp 116 10
all 117
imp 118 10
v n11
* 24 120
s 121
= 32 122
imp 123 10
all 124
imp 125 10
v n12
* 2 122
+ 128 6
= 127 129
imp 130 10
all 131
imp 132 10
imp 133 10
imp 126 134
imp 135 10
= 33 82
* 6 6
+ 138 26
= 2 139
imp 137 140
+ 83 2
= 142 40
imp 143 10
all 144
imp 145 10
= 32 40
imp 147 10
all 148
imp 149 10
* 40 2
+ 151 6
* 14 14
+ 153 33
= 152 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 150 159
imp 160 10
imp 146 161
imp 162 10
imp 141 163
imp 164 10
s 1
* 166 127
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n13
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
imp 182 10
imp 165 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 136 188
imp 119 189
all 190
all 191
* 24 84
s 193
= 32 194
imp 195 10
all 196
imp 197 10
* 2 194
+ 199 6
= 91 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 198 205
imp 206 10
* 166 91
s 208
= 32 209
imp 210 10
all 211
imp 212 10
* 2 209
+ 214 6
= 120 215
imp 216 10
all 217
imp 218 10
imp 219 10
imp 213 220
imp 221 10
imp 222 10
imp 165 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 207 228
imp 119 229
all 230
all 231
s 26
* 233 84
s 234
= 25 235
imp 236 10
all 237
imp 238 10
* 2 235
+ 240 14
= 91 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 239 246
imp 247 10
* 233 33
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 40 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
= 6 2
imp 263 264
imp 248 265
imp 232 266
imp 192 267
imp 115 268
imp 100 269
all 270
all 271
all 272
all 273
all 274
all 275
all 276
all 277
all 278
all 279
imp 280 10
imp 81 281
imp 282 10"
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
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 112
imp 750 751
= 169 112
imp 753 89
all 754
imp 755 89
+ 238 17
= 757 127
imp 758 89
all 759
imp 760 89
imp 761 89
imp 756 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
imp 782 104
imp 768 783
all 784
all 785
all 786
all 787
v n9
* 51 789
s 790
= 665 791
imp 792 89
all 793
imp 794 89
v n10
* 1 791
+ 797 112
= 796 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 795 803
imp 804 89
* 51 519
s 806
= 665 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 112
= 690 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 169 690
imp 821 89
all 822
imp 823 89
v n11
* 168 825
s 826
= 7 827
imp 828 89
all 829
imp 830 89
v n12
* 1 827
+ 833 5
= 832 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 831 839
imp 840 89
= 519 0
+ 339 512
= 1 843
imp 842 844
= 216 690
imp 846 89
all 847
imp 848 89
= 7 690
imp 850 89
all 851
imp 852 89
* 690 1
+ 854 5
* 17 17
+ 856 519
= 855 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 853 862
imp 863 89
imp 849 864
imp 865 89
imp 845 866
imp 867 89
s 283
* 869 832
s 870
= 7 871
imp 872 89
all 873
imp 874 89
v n13
* 1 871
+ 877 5
= 876 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 875 883
imp 884 89
imp 885 89
imp 868 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 841 891
imp 824 892
all 893
all 894
* 168 789
s 896
= 7 897
imp 898 89
all 899
imp 900 89
* 1 897
+ 902 5
= 796 903
imp 904 89
all 905
imp 906 89
imp 907 89
imp 901 908
imp 909 89
* 869 796
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 825 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 89
imp 868 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 910 931
imp 824 932
all 933
all 934
s 512
* 936 789
s 937
= 169 938
imp 939 89
all 940
imp 941 89
* 1 938
+ 943 17
= 796 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 942 949
imp 950 89
* 936 519
s 952
= 7 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 5
= 690 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 104
imp 951 967
imp 935 968
imp 895 969
imp 820 970
imp 805 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
hyp
mp 716 983 983
mp 982 984 983
intro 985
intro 986
s 519
* 988 796
s 989
= 665 990
imp 991 89
all 992
imp 993 89
* 1 990
+ 995 112
= 825 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 994 1001
imp 1002 89
* 988 690
s 1004
= 7 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 5
= 789 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 738
imp 1003 1019
s 690
* 1021 825
s 1022
= 169 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 17
= 832 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
* 1021 789
s 1037
= 7 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 5
= 796 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 1051 104
imp 1036 1052
all 1053
+ 512 1
= 1055 512
imp 1056 89
all 1057
imp 1058 89
= 8 519
imp 1060 89
all 1061
imp 1062 89
* 283 832
s 1064
= 169 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 17
= 876 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
* 283 796
s 1079
= 7 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 5
= 825 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 104
imp 1078 1094
all 1095
all 1096
imp 1063 1097
= 7 519
imp 1099 89
all 1100
imp 1101 89
= 169 871
imp 1103 89
all 1104
imp 1105 89
+ 877 17
= 876 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 925 104
imp 1114 1115
all 1116
all 1117
imp 1102 1118
imp 1098 1119
all 1120
= 2 512
imp 1122 89
all 1123
imp 1124 89
* 51 825
s 1126
= 169 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 17
= 832 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
= 7 791
imp 1141 89
all 1142
imp 1143 89
+ 797 5
= 796 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
imp 1144 1150
imp 1151 89
imp 1152 104
imp 1140 1153
all 1154
all 1155
imp 1125 1156
ind 1098
+ 563 1
= 1159 791
imp 1160 89
all 1161
imp 1162 89
+ 797 364
= 796 1164
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1163 1169
imp 1170 89
+ 936 1
* 51 796
s 1173
= 1172 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 512
= 825 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
= 7 1174
imp 1188 89
all 1189
imp 1190 89
+ 1179 5
= 825 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1191 1197
imp 1198 89
= 364 1
imp 1199 1200
imp 1187 1201
= 7 1127
imp 1203 89
all 1204
imp 1205 89
+ 1132 5
= 832 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1206 1212
imp 1213 89
imp 1214 104
imp 1140 1215
all 1216
= 7 1065
imp 1218 89
all 1219
imp 1220 89
+ 1070 5
= 876 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1221 1227
imp 1228 89
imp 1229 104
imp 1078 1230
all 1231
all 1232
v n14
= 1234 462
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 460 1239
imp 1240 89
= 1234 617
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 616 1246
imp 1247 89
imp 1248 104
imp 1241 1249
all 1250
all 1251
all 1252
spec 630 789 983
spec 1253 690 1254
spec 1233 0 1255
spec 1217 127 1256
spec 1202 1 1257
mp 1171 1258 983
mp 1152 1259 983
= 1159 1127
imp 1261 89
all 1262
imp 1263 89
+ 1132 364
= 832 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
* 51 832
s 1273
= 665 1274
imp 1275 89
all 1276
imp 1277 89
* 1 1274
+ 1279 112
= 876 1280
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
imp 1278 1285
imp 1286 89
= 7 1274
imp 1288 89
all 1289
imp 1290 89
+ 1279 5
= 876 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1291 1297
imp 1298 89
imp 1299 738
imp 1287 1300
* 51 876
s 1302
= 169 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 17
= 1234 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
= 7 1303
imp 1317 89
all 1318
imp 1319 89
+ 1308 5
= 1234 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 104
imp 1316 1329
all 1330
* 283 1234
s 1332
= 169 1333
imp 1334 89
all 1335
imp 1336 89
v n15
* 1 1333
+ 1339 17
= 1338 1340
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1337 1345
imp 1346 89
= 7 1333
imp 1348 89
all 1349
imp 1350 89
+ 1339 5
= 1338 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1359 104
imp 1347 1360
all 1361
all 1362
v n16
= 1364 462
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 460 1369
imp 1370 89
= 1364 617
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 616 1376
imp 1377 89
imp 1378 104
imp 1371 1379
all 1380
all 1381
all 1382
spec 630 825 983
spec 1383 796 1384
spec 1363 0 1385
spec 1331 5 1386
spec 1301 127 1387
mp 1140 1388 983
mp 1272 1389 983
subst 738 127 1 1260 1390
intro 1391
intro 1392
gen 1393
gen 1394
intro 1395
mp 1157 1158 1396
* 561 876
s 1398
= 7 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 5
= 1234 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 89
all 1413
* 168 1234
s 1415
= 7 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 5
= 1338 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
= 1364 318
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 307 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
all 1442
spec 335 832 983
spec 1443 825 1444
spec 1432 17 1445
* 563 832
s 1447
= 7 1448
imp 1449 89
all 1450
imp 1451 89
* 1 1448
+ 1453 5
= 876 1454
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
imp 1452 1459
imp 1460 89
imp 1461 89
all 1462
* 168 876
s 1464
= 7 1465
imp 1466 89
all 1467
imp 1468 89
* 1 1465
+ 1470 5
= 1234 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1469 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
= 1338 318
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 307 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
all 1491
spec 335 825 983
spec 1492 796 1493
spec 1481 112 1494
= 112 17
= 796 0
+ 856 789
= 1 1498
imp 1497 1499
= 216 825
imp 1501 89
all 1502
imp 1503 89
= 7 825
imp 1505 89
all 1506
imp 1507 89
* 825 1
+ 1509 5
* 112 112
+ 1511 796
= 1510 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1508 1517
imp 1518 89
imp 1504 1519
imp 1520 89
imp 1500 1521
imp 1522 89
s 936
* 1524 1338
s 1525
= 7 1526
imp 1527 89
all 1528
imp 1529 89
* 1 1526
+ 1531 5
= 1364 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1530 1537
imp 1538 89
imp 1539 89
imp 1523 1540
imp 1541 89
imp 1542 89
all 1543
* 563 1234
s 1545
= 169 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 17
= 1338 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
= 1159 825
imp 1560 89
all 1561
imp 1562 89
= 1172 832
imp 1564 89
all 1565
imp 1566 89
* 936 1338
s 1568
= 7 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 5
= 1364 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
= 825 0
+ 339 796
= 1 1584
imp 1583 1585
= 216 832
imp 1587 89
all 1588
imp 1589 89
= 7 832
imp 1591 89
all 1592
imp 1593 89
* 832 1
+ 1595 5
+ 856 825
= 1596 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1594 1602
imp 1603 89
imp 1590 1604
imp 1605 89
imp 1586 1606
imp 1607 89
s 988
* 1609 1364
s 1610
= 7 1611
imp 1612 89
all 1613
imp 1614 89
v n17
* 1 1611
+ 1617 5
= 1616 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1615 1623
imp 1624 89
imp 1625 89
imp 1608 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1582 1631
imp 1567 1632
= 169 876
imp 1634 89
all 1635
imp 1636 89
* 168 1364
s 1638
= 7 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 5
= 1616 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
= 832 0
+ 339 825
= 1 1654
imp 1653 1655
= 216 876
imp 1657 89
all 1658
imp 1659 89
= 7 876
imp 1661 89
all 1662
imp 1663 89
* 876 1
+ 1665 5
+ 856 832
= 1666 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1664 1672
imp 1673 89
imp 1660 1674
imp 1675 89
imp 1656 1676
imp 1677 89
* 869 1616
s 1679
= 7 1680
imp 1681 89
all 1682
imp 1683 89
v n18
* 1 1680
+ 1686 5
= 1685 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1684 1692
imp 1693 89
imp 1694 89
imp 1678 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1652 1700
imp 1637 1701
all 1702
spec 1703 127 983
spec 1633 5 1704
mp 1563 1705 983
mp 1559 1706 983
= 127 112
+ 856 796
= 1 1709
imp 1583 1710
+ 1511 825
= 1596 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1594 1717
imp 1718 89
imp 1590 1719
imp 1720 89
imp 1711 1721
imp 1722 89
* 1609 1234
s 1724
= 7 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 5
= 1338 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1738 89
imp 1723 1739
imp 1740 89
imp 1741 89
all 1742
* 936 876
s 1744
= 169 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 17
= 1234 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
+ 988 1
= 1759 876
imp 1760 89
all 1761
imp 1762 89
* 988 1234
s 1764
= 7 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 5
= 1338 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
s 1021
* 1779 1338
s 1780
= 7 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 5
= 1364 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1678 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1778 1800
imp 1763 1801
= 169 1234
imp 1803 89
all 1804
imp 1805 89
* 168 1338
s 1807
= 7 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 5
= 1364 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
= 876 0
+ 339 832
= 1 1823
imp 1822 1824
= 216 1234
imp 1826 89
all 1827
imp 1828 89
= 7 1234
imp 1830 89
all 1831
imp 1832 89
* 1234 1
+ 1834 5
+ 856 876
= 1835 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1833 1841
imp 1842 89
imp 1829 1843
imp 1844 89
imp 1825 1845
imp 1846 89
* 869 1364
s 1848
= 7 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 5
= 1616 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1847 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1821 1868
imp 1806 1869
all 1870
spec 1871 364 983
spec 1802 5 1872
mp 1567 1873 983
mp 1758 1874 983
= 364 127
= 512 1
= 1159 1725
imp 1878 89
all 1879
imp 1880 89
+ 1730 364
= 1338 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1881 1887
imp 1888 89
= 169 1781
imp 1890 89
all 1891
imp 1892 89
+ 1786 17
= 1364 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1893 1899
imp 1900 89
imp 1794 104
imp 1901 1902
s 789
s 1904
* 1905 1364
s 1906
= 169 1907
imp 1908 89
all 1909
imp 1910 89
* 1 1907
+ 1912 17
= 1616 1913
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 1911 1918
imp 1919 89
= 7 1907
imp 1921 89
all 1922
imp 1923 89
+ 1912 5
= 1616 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 1932 104
imp 1920 1933
all 1934
* 283 1616
s 1936
= 169 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 17
= 1685 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
= 7 1937
imp 1951 89
all 1952
imp 1953 89
+ 1942 5
= 1685 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1954 1960
imp 1961 89
imp 1962 104
imp 1950 1963
all 1964
all 1965
v n19
= 1967 462
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 460 1972
imp 1973 89
= 1967 617
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 616 1979
imp 1980 89
imp 1981 104
imp 1974 1982
all 1983
all 1984
all 1985
spec 630 1234 983
spec 1986 876 1987
spec 1966 936 1988
spec 1935 1 1989
spec 1903 127 1990
mp 1738 1991 983
mp 1889 1992 983
= 5 1709
imp 1583 1994
= 169 832
imp 1996 89
all 1997
imp 1998 89
+ 1595 17
= 2000 1712
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1999 2005
imp 2006 89
imp 1590 2007
imp 2008 89
imp 1995 2009
imp 2010 89
= 17 1712
imp 1653 2012
= 665 876
imp 2014 89
all 2015
imp 2016 89
+ 1665 112
* 127 127
+ 2019 832
= 2018 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2017 2025
imp 2026 89
imp 1660 2027
imp 2028 89
imp 2013 2029
imp 2030 89
= 1 1712
imp 1653 2032
= 1666 2020
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 1664 2038
imp 2039 89
imp 1660 2040
imp 2041 89
imp 2033 2042
imp 2043 89
imp 2044 738
imp 2031 2045
= 5 2020
imp 1822 2047
+ 1834 17
* 364 364
+ 2050 876
= 2049 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 1806 2056
imp 2057 89
imp 1829 2058
imp 2059 89
imp 2048 2060
imp 2061 89
= 1 2020
imp 1822 2063
= 1835 2051
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 1833 2069
imp 2070 89
imp 1829 2071
imp 2072 89
imp 2064 2073
imp 2074 89
imp 2075 104
imp 2062 2076
all 2077
= 5 2051
imp 750 2079
* 512 512
+ 2081 1234
= 757 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 756 2087
imp 2088 89
imp 493 2089
imp 2090 89
imp 2080 2091
imp 2092 89
= 1 2051
imp 750 2094
= 771 2082
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 423 2100
imp 2101 89
imp 493 2102
imp 2103 89
imp 2095 2104
imp 2105 89
imp 2106 104
imp 2093 2107
all 2108
all 2109
spec 787 1709 983
spec 2110 825 2111
spec 2078 5 2112
spec 2046 1 2113
* 1 1
+ 2115 825
= 17 2116
imp 1653 2117
= 2018 1823
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2017 2123
imp 2124 89
imp 1660 2125
imp 2126 89
imp 2118 2127
imp 2128 89
= 665 1765
imp 2130 89
all 2131
imp 2132 89
+ 1770 112
= 1338 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
* 988 1364
s 2142
= 562 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 127
= 1616 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
* 1021 1616
s 2157
= 1159 2158
imp 2159 89
all 2160
imp 2161 89
* 1 2158
+ 2163 364
= 1685 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2162 2169
imp 2170 89
* 1021 1338
s 2172
= 7 2173
imp 2174 89
all 2175
imp 2176 89
* 1 2173
+ 2178 5
= 1364 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
= 127 1
imp 2186 2187
imp 2171 2188
* 1904 1685
s 2190
= 169 2191
imp 2192 89
all 2193
imp 2194 89
* 1 2191
+ 2196 17
= 1967 2197
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 2195 2202
imp 2203 89
* 1904 1364
s 2205
= 7 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 5
= 1616 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 104
imp 2204 2220
all 2221
+ 519 1
= 2223 876
imp 2224 89
all 2225
imp 2226 89
= 2223 988
imp 2228 89
all 2229
imp 2230 89
+ 690 1
= 2232 1021
imp 2233 89
all 2234
imp 2235 89
+ 1021 1
= 2237 5
imp 2238 89
all 2239
imp 2240 89
= 2232 5
imp 2242 89
all 2243
imp 2244 89
imp 2241 2245
imp 2236 2246
+ 789 1
= 2248 17
imp 2249 89
all 2250
imp 2251 89
= 2248 5
imp 2253 89
all 2254
imp 2255 89
imp 108 2256
imp 2252 2257
all 2258
spec 125 512 983
spec 2259 936 2260
spec 2247 832 2261
spec 102 512 983
mp 2231 2262 2263
mp 1763 2264 983
mp 2227 983 2265
spec 2222 112 2266
spec 2189 17 2267
mp 2156 2268 983
mp 2141 2269 983
subst 2129 112 17 2270 983
mp 2011 2114 2271
mp 1723 2272 983
subst 738 1 127 1993 2273
= 169 1611
imp 2275 89
all 2276
imp 2277 89
+ 1617 17
= 1616 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
= 1172 1611
imp 2287 89
all 2288
imp 2289 89
+ 1617 512
= 1616 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
* 1779 1616
s 2299
= 1759 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 519
= 1685 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
= 7 2300
imp 2314 89
all 2315
imp 2316 89
+ 2305 5
= 1685 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 2325 1877
imp 2313 2326
* 1905 1685
s 2328
= 169 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 17
= 1967 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
= 7 2329
imp 2343 89
all 2344
imp 2345 89
+ 2334 5
= 1967 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2346 2352
imp 2353 89
imp 2354 104
imp 2342 2355
all 2356
* 283 1967
s 2358
= 169 2359
imp 2360 89
all 2361
imp 2362 89
v n20
* 1 2359
+ 2365 17
= 2364 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2363 2371
imp 2372 89
= 7 2359
imp 2374 89
all 2375
imp 2376 89
+ 2365 5
= 2364 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 104
imp 2373 2386
all 2387
all 2388
v n21
= 2390 462
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 460 2395
imp 2396 89
= 2390 617
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 616 2402
imp 2403 89
imp 2404 104
imp 2397 2405
all 2406
all 2407
all 2408
spec 630 1364 983
spec 2409 1338 2410
spec 2389 936 2411
spec 2357 364 2412
spec 2327 5 2413
mp 2298 2414 983
mp 2286 2415 983
subst 1877 5 127 2274 2416
intro 2417
mp 1738 983 983
intro 2419
intro 2420
mp 1740 983 2421
intro 2422
dne 2423
mp 1738 2418 2424
intro 2425
mp 1723 983 983
intro 2427
intro 2428
mp 1740 983 2429
intro 2430
dne 2431
mp 1723 2426 2432
intro 2433
mp 1741 2434 983
mp 1876 983 2435
intro 2436
gen 2437
mp 1743 1875 2438
intro 2439
dne 2440
intro 2441
mp 1539 983 983
intro 2443
intro 2444
mp 1541 983 2445
intro 2446
dne 2447
mp 1539 2442 2448
intro 2449
mp 1523 983 983
intro 2451
intro 2452
mp 1541 983 2453
intro 2454
dne 2455
mp 1523 2450 2456
intro 2457
mp 1542 2458 983
mp 1708 983 2459
intro 2460
gen 2461
mp 1544 1707 2462
intro 2463
dne 2464
mp 1496 983 2465
intro 2466
gen 2467
mp 1463 1495 2468
intro 2469
dne 2470
mp 37 983 2471
intro 2472
gen 2473
mp 1414 1446 2474
intro 2475
dne 2476
intro 2477
intro 2478
gen 2479
gen 2480
intro 2481
intro 2482
gen 2483
mp 1121 1397 2484
spec 1098 364 2485
spec 92 364 983
mp 1059 2486 2487
spec 1054 5 2488
spec 1020 1 2489
mp 951 2490 983
mp 966 2491 983
intro 2492
intro 2493
intro 2494
intro 2495
intro 2496
intro 2497
gen 2498
gen 2499
gen 2500
gen 2501
gen 2502
gen 2503
gen 2504
gen 2505
gen 2506
gen 2507
mp 982 987 2508
intro 2509
imp 750 89
= 665 127
imp 2512 89
all 2513
imp 2514 89
imp 2515 759
imp 2516 89
= 169 127
imp 2518 89
all 2519
imp 2520 89
* 127 1
+ 2522 17
= 2523 364
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 720 2525
imp 2531 89
imp 1496 89
imp 104 2533
= 562 364
imp 2535 89
all 2536
imp 2537 89
+ 731 112
= 2539 364
imp 2540 89
imp 2538 2541
imp 2542 89
= 1159 512
imp 2544 89
all 2545
imp 2546 89
* 364 17
+ 2548 127
= 2549 512
imp 2550 89
imp 2547 2551
imp 2552 89
= 7 512
imp 2554 89
all 2555
imp 2556 89
* 364 5
+ 2558 1
= 2559 512
imp 2560 89
imp 2557 2561
imp 2562 89
imp 2187 89
imp 37 2564
imp 2565 89
imp 2563 2566
imp 2553 2567
= 1172 519
imp 2569 89
all 2570
imp 2571 89
* 512 112
+ 2573 364
= 2574 519
imp 2575 89
imp 2572 2576
imp 2577 89
* 512 5
+ 2579 1
= 2580 519
imp 2581 89
imp 1102 2582
imp 2583 89
imp 1200 89
imp 737 2585
imp 2586 89
imp 2584 2587
imp 2578 2588
all 2589
= 665 690
imp 2591 89
all 2592
imp 2593 89
* 519 127
+ 2595 17
= 2596 690
imp 2597 89
imp 2594 2598
imp 2599 89
* 519 5
+ 2601 1
= 2602 690
imp 2603 89
imp 853 2604
imp 2605 89
= 127 5
imp 2607 739
imp 2608 89
imp 2606 2609
imp 2600 2610
all 2611
all 2612
= 665 789
imp 2614 89
all 2615
imp 2616 89
* 690 112
+ 2618 17
= 2619 789
imp 2620 89
imp 2617 2621
imp 2622 89
= 7 789
imp 2624 89
all 2625
imp 2626 89
* 690 5
+ 2628 1
= 2629 789
imp 2630 89
imp 2627 2631
imp 2632 89
imp 2633 741
imp 2623 2634
all 2635
all 2636
all 2637
= 722 796
imp 2639 89
imp 720 2640
imp 2641 89
= 732 796
imp 2643 89
imp 730 2644
imp 2645 89
imp 2646 741
imp 2642 2647
all 2648
all 2649
all 2650
all 2651
spec 748 364 983
spec 2652 127 2653
spec 2638 5 2654
spec 2613 112 2655
spec 2590 1 2656
spec 2568 17 2657
mp 2543 2658 983
mp 2532 2659 983
mp 1496 983 983
intro 2661
intro 2662
mp 2534 2660 2663
intro 2664
dne 2665
intro 2666
mp 720 983 983
mp 2524 2668 983
intro 2669
mp 2532 2667 2670
mp 1496 983 2671
intro 2672
gen 2673
mp 2526 983 2674
intro 2675
dne 2676
intro 2677
mp 2527 983 983
intro 2679
intro 2680
mp 2529 983 2681
intro 2682
dne 2683
mp 2527 2678 2684
intro 2685
mp 2521 983 983
intro 2687
intro 2688
mp 2529 983 2689
intro 2690
dne 2691
mp 2521 2686 2692
intro 2693
= 112 0
= 5 127
imp 2695 2696
imp 359 2530
imp 2698 89
imp 2697 2699
mp 2698 983 983
intro 2701
intro 2702
mp 2700 983 2703
intro 2704
dne 2705
= 0 112
imp 2707 89
= 2 127
imp 2709 89
all 2710
imp 2711 89
= 0 1
imp 2713 89
imp 2714 229
imp 97 2715
spec 210 0 983
spec 2716 112 2717
spec 97 112 983
mp 2712 2718 2719
refl 0
law 2721
subst 191 0 112 983 2722
mp 2695 983 2723
intro 2724
mp 2708 2720 2725
mp 359 2706 2726
mp 2530 2694 2727
intro 2728
mp 2515 983 983
mp 758 2730 983
intro 2731
mp 2517 2729 2732
mp 37 983 2733
intro 2734
gen 2735
mp 760 983 2736
intro 2737
dne 2738
intro 2739
mp 761 983 983
intro 2741
intro 2742
mp 763 983 2743
intro 2744
dne 2745
mp 761 2740 2746
intro 2747
mp 756 983 983
intro 2749
intro 2750
mp 763 983 2751
intro 2752
dne 2753
mp 756 2748 2754
intro 2755
mp 765 983 983
intro 2757
intro 2758
mp 767 983 2759
intro 2760
dne 2761
= 0 17
imp 2763 89
= 2 112
imp 2765 89
all 2766
imp 2767 89
spec 2716 17 2717
spec 97 17 983
mp 2768 2769 2770
subst 191 0 17 983 2722
mp 750 983 2772
intro 2773
mp 2764 2771 2774
mp 493 2762 2775
mp 764 2756 2776
mp 104 983 2777
intro 2778
= 1 5
mp 770 983 983
intro 2781
intro 2782
mp 781 983 2783
intro 2784
dne 2785
mp 750 2786 983
refl 1
law 2788
subst 2780 1 112 2787 2789
mp 752 983 983
intro 2791
intro 2792
mp 767 983 2793
intro 2794
dne 2795
mp 750 2796 983
subst 738 112 1 2790 2797
mp 104 983 2798
intro 2799
mp 2511 2779 2800
intro 2801
dne 2802
intro 2803
intro 2804
gen 2805
gen 2806
gen 2807
gen 2808
mp 788 2510 2809
intro 2810
= 364 193
imp 2812 89
all 2813
= 216 364
imp 2815 89
all 2816
imp 2817 89
spec 337 127 983
= 216 283
imp 2820 89
all 2821
imp 2822 89
= 216 561
imp 2824 89
all 2825
imp 2826 89
= 562 5
imp 2828 89
all 2829
imp 2830 89
imp 2831 229
imp 2827 2832
imp 108 229
imp 225 2834
all 2835
spec 125 51 983
spec 2836 168 2837
spec 2833 127 2838
imp 97 220
spec 175 0 983
spec 2840 17 2841
mp 2768 2842 2770
mp 2823 2839 2843
intro 2668
intro 2845
mp 725 983 2846
intro 2847
dne 2848
mp 720 2844 2849
mp 2818 2819 2850
= 127 17
imp 737 89
imp 2852 2853
imp 2854 89
= 562 6
imp 2856 89
all 2857
imp 2858 89
* 193 127
+ 2860 112
= 2861 512
imp 2862 89
imp 2859 2863
imp 2864 89
* 193 17
+ 2866 5
= 2867 512
imp 2868 89
imp 173 2869
imp 2870 89
= 113 364
imp 2872 89
all 2873
imp 2874 89
+ 364 1
= 2876 112
imp 2877 89
all 2878
imp 2879 89
= 1055 5
imp 2881 89
all 2882
imp 2883 89
= 8 512
imp 2885 89
all 2886
imp 2887 89
imp 2888 1200
imp 2884 2889
spec 214 127 983
spec 2890 17 2891
= 665 168
imp 2893 89
all 2894
imp 2895 89
* 6 112
+ 2897 17
= 2898 519
+ 58 127
= 2900 519
imp 2901 363
imp 2899 2902
imp 2896 2903
= 562 283
imp 2905 89
all 2906
imp 2907 89
* 168 5
+ 2909 112
= 2910 690
* 168 1
+ 2912 364
= 2913 690
imp 2914 204
imp 2911 2915
imp 2908 2916
all 2917
= 1159 561
imp 2919 89
all 2920
imp 2921 89
* 283 5
+ 2923 127
= 2924 789
= 587 789
imp 2926 204
imp 2925 2927
imp 2922 2928
all 2929
all 2930
= 569 796
= 572 796
imp 2933 204
imp 2932 2934
imp 567 2935
all 2936
all 2937
all 2938
= 569 825
= 572 825
imp 2941 204
imp 2940 2942
imp 567 2943
all 2944
all 2945
all 2946
all 2947
spec 581 512 983
spec 2948 1 2949
spec 2939 5 2950
spec 2931 112 2951
spec 2918 17 2952
spec 2904 127 2953
mp 173 2954 983
mp 2868 2955 983
mp 2862 2956 983
mp 2880 2892 2957
= 1159 168
imp 2959 89
all 2960
imp 2961 89
* 6 364
+ 2963 127
= 2964 519
+ 58 17
= 2966 519
imp 2967 2888
imp 2965 2968
imp 2962 2969
= 1172 283
imp 2971 89
all 2972
imp 2973 89
+ 2909 364
= 2975 690
+ 2912 112
= 2977 690
imp 2978 204
imp 2976 2979
imp 2974 2980
all 2981
= 1759 561
imp 2983 89
all 2984
imp 2985 89
+ 2923 512
= 2987 789
imp 2988 2927
imp 2986 2989
all 2990
all 2991
spec 2939 112 2950
spec 2992 5 2993
spec 2982 127 2994
spec 2970 17 2995
mp 2859 2996 983
mp 2862 2997 983
mp 2868 2998 983
mp 2875 2958 2999
mp 2852 983 3000
+ 2860 5
= 2861 3002
+ 1 127
= 3004 42
imp 3005 2852
+ 1 364
= 3007 13
= 364 5
imp 3008 3009
all 3010
spec 46 112 983
spec 3011 5 3012
spec 3006 2860 3013
= 2964 1
= 519 1
= 2898 2966
= 1 364
refl 127
law 3019
subst 3018 127 17 3000 3020
refl 2867
law 3022
subst 3017 17 127 3021 3023
= 1 2898
subst 3025 2867 512 983 3023
subst 3016 2867 3002 3024 3026
subst 3015 512 3002 3027 983
mp 3003 3014 3028
mp 737 3001 3029
intro 3030
intro 3031
mp 2868 983 983
intro 3033
intro 3034
mp 2870 983 3035
intro 3036
dne 3037
mp 2868 3032 3038
intro 3039
mp 173 983 983
intro 3041
intro 3042
mp 2870 983 3043
intro 3044
dne 3045
mp 173 3040 3046
intro 3047
= 665 5
imp 3049 89
all 3050
imp 3051 89
* 1 112
+ 3053 17
= 3054 519
imp 3055 89
imp 3052 3056
imp 3057 89
subst 3058 364 193 983 983
mp 2871 3048 3059
intro 3060
mp 2862 983 983
intro 3062
intro 3063
mp 2864 983 3064
intro 3065
dne 3066
mp 2862 3061 3067
intro 3068
mp 2859 983 983
intro 3070
intro 3071
mp 2864 983 3072
intro 3073
dne 3074
mp 2859 3069 3075
intro 3076
= 1159 5
imp 3078 89
all 3079
imp 3080 89
* 1 364
+ 3082 127
= 3083 519
imp 3084 89
imp 3081 3085
imp 3086 89
subst 3087 364 193 983 983
mp 2865 3077 3088
mp 2855 983 3089
intro 3090
gen 3091
mp 2814 2851 3092
intro 3093
dne 3094
intro 3095
intro 3096
gen 3097
gen 3098
gen 3099
gen 3100
gen 3101
gen 3102
mp 749 2811 3103
intro 3104
imp 363 268
imp 229 3106
all 3107
+ 364 17
+ 3109 1
= 3110 5
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 229 3118
imp 3119 89
imp 3120 89
all 3121
+ 512 112
+ 3123 1
= 3124 5
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 271 3129
imp 3130 89
imp 3131 89
imp 229 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
spec 281 113 983
spec 3137 5 3138
* 563 5
s 3140
= 562 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 127
= 17 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
= 169 519
imp 3155 89
all 3156
imp 3157 89
* 168 690
s 3159
= 7 3160
imp 3161 89
all 3162
imp 3163 89
* 1 3160
+ 3165 5
= 789 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
imp 3164 3171
imp 3172 89
imp 3173 325
imp 3158 3174
all 3175
all 3176
imp 3177 89
imp 3154 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 699 650
imp 683 3187
all 3188
all 3189
imp 3190 89
all 3191
= 2876 5
imp 3193 89
all 3194
imp 3195 89
= 8 364
imp 3197 89
all 3198
imp 3199 89
imp 3200 268
imp 229 3201
all 3202
imp 3173 650
imp 3158 3204
all 3205
all 3206
imp 3207 89
all 3208
imp 3209 89
imp 2884 3210
imp 3203 3211
imp 229 3212
= 2223 5
imp 3214 89
all 3215
imp 3216 89
imp 910 650
imp 511 3218
all 3219
all 3220
imp 3221 89
all 3222
imp 3223 89
imp 3217 3224
imp 271 3225
imp 229 3226
all 3227
= 825 521
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 518 3233
imp 3234 89
imp 3235 650
imp 511 3236
all 3237
all 3238
imp 3239 89
all 3240
imp 3241 89
imp 2245 3242
imp 271 3243
imp 229 3244
all 3245
all 3246
spec 663 127 983
spec 3247 112 3248
spec 3228 17 3249
spec 3213 1 3250
mp 229 3251 983
mp 3108 3252 983
= 2876 3109
imp 3254 89
all 3255
imp 3256 89
= 1055 3123
imp 3258 89
all 3259
imp 3260 89
imp 3128 2884
imp 3261 3262
= 2223 17
imp 3264 89
all 3265
imp 3266 89
imp 108 3217
imp 3267 3268
all 3269
+ 127 5
spec 125 127 983
spec 3270 3271 3272
spec 3263 1 3273
= 3271 3271
spec 3255 5 983
refl 3271
law 3277
mp 3275 3276 3278
intro 3279
mp 3257 3274 3280
mp 3114 3281 983
mp 3196 3253 3282
* 936 5
s 3284
= 1159 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 364
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 910 325
imp 824 3299
all 3300
all 3301
imp 3302 89
imp 3298 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
* 563 112
s 3312
= 562 3313
imp 3314 89
all 3315
imp 3316 89
* 1 3313
+ 3318 127
= 5 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3317 3324
imp 3325 89
= 7 381
imp 3327 89
all 3328
imp 3329 89
* 1 381
+ 3331 5
= 127 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3330 3337
imp 3338 89
= 112 3332
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3330 3344
imp 3345 89
imp 3339 3346
imp 3158 3347
all 3348
all 3349
imp 3350 89
imp 3326 3351
imp 3352 89
imp 3353 89
all 3354
imp 3200 416
imp 229 3356
all 3357
imp 2888 497
imp 229 3359
all 3360
* 936 127
s 3362
= 169 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 17
= 5 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
= 364 521
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 518 3381
imp 3382 89
imp 3383 535
imp 824 3384
all 3385
all 3386
imp 3387 89
imp 3376 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 264 3393
imp 3361 3394
imp 493 3395
imp 264 368
imp 229 3397
all 3398
= 169 384
imp 3400 89
all 3401
imp 3402 89
* 1 384
+ 3404 17
= 5 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 3403 3410
imp 3411 89
= 512 692
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 689 3417
imp 3418 89
= 112 692
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 689 3424
imp 3425 89
imp 3419 3426
imp 511 3427
all 3428
all 3429
imp 3430 89
imp 3412 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 363 3436
imp 3399 3437
imp 359 3438
all 3439
spec 551 1 983
spec 550 5 3441
spec 3440 112 3442
spec 3396 17 3443
mp 225 3444 983
mp 3358 3445 983
= 3124 17
imp 3447 89
all 3448
imp 3449 89
= 113 3123
imp 3451 89
all 3452
imp 3453 89
+ 519 127
= 128 3455
imp 3456 89
all 3457
imp 3458 89
+ 3455 1
= 3460 5
imp 3461 89
all 3462
imp 3463 89
imp 3464 635
imp 3459 3465
= 2876 17
imp 3467 89
all 3468
imp 3469 89
imp 108 3196
imp 3470 3471
all 3472
spec 125 17 983
spec 3473 3109 3474
spec 3466 5 3475
+ 17 364
= 3477 3109
spec 3452 364 983
+ 1 112
= 113 3480
spec 15 17 983
spec 3481 364 3482
mp 3478 3479 3483
intro 3484
mp 3454 3476 3485
mp 3450 3486 983
mp 117 3446 3487
* 988 5
s 3489
= 1172 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 512
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
= 169 789
imp 3504 89
all 3505
imp 3506 89
* 168 796
s 3508
= 7 3509
imp 3510 89
all 3511
imp 3512 89
* 1 3509
+ 3514 5
= 825 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3513 3520
imp 3521 89
imp 3522 325
imp 3507 3523
all 3524
all 3525
imp 3526 89
imp 3503 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
spec 3533 1 983
imp 3173 3346
imp 3158 3537
all 3538
all 3539
imp 3540 89
imp 3326 3541
imp 3542 89
spec 3306 17 983
mp 3326 983 983
* 283 512
s 3546
= 7 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 5
= 364 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
= 127 3553
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3551 3565
imp 3566 89
imp 3560 3567
imp 2594 3568
= 364 692
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 689 3574
imp 3575 89
imp 3419 3576
imp 3507 3577
all 3578
spec 3579 5 983
spec 3569 1 3580
mp 3158 3581 983
* 283 789
s 3583
= 7 3584
imp 3585 89
all 3586
imp 3587 89
* 1 3584
+ 3589 5
= 796 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3588 3595
imp 3596 89
imp 3597 3560
imp 2594 3598
imp 3522 3419
imp 3507 3600
all 3601
spec 3602 5 983
spec 3599 1 3603
mp 3158 3604 983
mp 3173 3605 983
mp 3339 3582 3606
intro 3607
intro 3608
gen 3609
gen 3610
mp 3540 3545 3611
intro 3612
mp 3543 3544 3613
intro 3614
mp 3308 3536 3615
intro 3616
intro 3617
mp 3350 983 983
intro 3619
intro 3620
mp 3352 983 3621
intro 3622
dne 3623
mp 3350 3618 3624
intro 3625
intro 3545
intro 3627
mp 3352 983 3628
intro 3629
dne 3630
mp 3326 3626 3631
intro 3632
mp 3353 3633 983
mp 3535 983 3634
intro 3635
gen 3636
mp 3355 3488 3637
intro 3638
dne 3639
mp 3311 983 3640
intro 3641
gen 3642
mp 3192 3283 3643
intro 3644
dne 3645
intro 3646
mp 3114 983 983
intro 3648
intro 3649
mp 3116 983 3650
intro 3651
dne 3652
mp 3114 3647 3653
intro 3654
mp 3108 983 983
intro 3656
intro 3657
mp 3116 983 3658
intro 3659
dne 3660
mp 3108 3655 3661
intro 3662
mp 3117 983 983
intro 3664
intro 3665
mp 3119 983 3666
intro 3667
dne 3668
mp 3117 3663 3669
intro 3670
mp 229 983 983
intro 3672
intro 3673
mp 3119 983 3674
intro 3675
dne 3676
mp 229 3671 3677
intro 3678
mp 3120 3679 983
mp 3186 983 3680
intro 3681
gen 3682
mp 3122 3139 3683
intro 3684
dne 3685
gen 3686
gen 3687
gen 3688
gen 3689
mp 716 3105 3690
intro 3691
imp 699 3346
imp 2521 3693
all 3694
all 3695
imp 3696 89
all 3697
imp 3698 89
imp 264 3699
all 3700
= 25 17
imp 3702 89
all 3703
imp 3704 89
spec 3700 5 983
spec 92 5 983
mp 3705 3706 3707
intro 3708
= 169 561
imp 3710 89
all 3711
imp 3712 89
imp 3713 3693
all 3714
all 3715
imp 3716 89
all 3717
imp 3718 89
imp 423 3719
imp 3700 3720
all 3721
= 2 17
imp 3723 89
all 3724
imp 3725 89
= 169 0
imp 3727 89
all 3728
imp 3729 89
imp 3730 651
all 3731
all 3732
imp 3733 89
all 3734
imp 3735 89
imp 3726 3736
ind 3700
= 512 3332
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3330 3743
imp 3744 89
= 0 318
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 307 3750
imp 3751 89
imp 3745 3752
imp 3730 3753
all 3754
all 3755
spec 3734 0 983
= 169 17
imp 3758 89
all 3759
imp 3760 89
spec 181 5 983
= 665 0
imp 3763 89
all 3764
imp 3765 89
imp 97 3052
imp 3766 3767
= 562 17
imp 3769 89
all 3770
imp 3771 89
imp 108 2831
imp 3772 3773
all 3774
spec 125 6 983
spec 3775 0 3776
spec 3768 5 3777
mp 3730 3778 983
spec 97 5 983
mp 3726 3779 3780
mp 3761 3762 3781
intro 3782
dne 3783
intro 3784
intro 3785
gen 3786
gen 3787
mp 3756 3757 3788
intro 3789
intro 3790
mp 3737 3738 3791
mp 264 983 983
= 169 563
imp 3794 89
all 3795
imp 3796 89
imp 3173 535
imp 3797 3798
all 3799
all 3800
imp 3801 89
all 3802
imp 3803 89
= 519 3553
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3551 3809
imp 3810 89
imp 3811 89
all 3812
imp 699 89
all 3814
imp 3815 89
= 789 318
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 307 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
all 3826
spec 335 364 983
spec 3827 127 3828
spec 3816 5 3829
= 169 936
imp 3831 89
all 3832
imp 3833 89
imp 910 3426
imp 3834 3835
all 3836
all 3837
imp 3838 89
all 3839
imp 3840 89
* 561 364
s 3842
= 169 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 17
= 5 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
imp 3576 3426
imp 683 3857
all 3858
all 3859
imp 3860 89
imp 3856 3861
imp 3862 89
imp 3863 89
all 3864
= 59 512
imp 3866 89
all 3867
imp 3868 89
imp 3200 3869
imp 229 3870
all 3871
* 563 512
s 3873
= 169 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 17
= 5 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
= 512 3166
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3164 3892
imp 3893 89
= 112 3166
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3164 3899
imp 3900 89
imp 3894 3901
imp 3158 3902
all 3903
all 3904
imp 3905 89
imp 3887 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3200 3911
imp 3872 3912
imp 2818 3913
= 216 512
imp 3915 89
all 3916
imp 3917 89
= 59 519
imp 3919 89
all 3920
imp 3921 89
imp 264 3922
imp 229 3923
all 3924
* 283 519
s 3926
= 169 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 17
= 5 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
= 519 903
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
imp 901 3945
imp 3946 89
= 112 903
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 901 3952
imp 3953 89
imp 3947 3954
imp 511 3955
all 3956
all 3957
imp 3958 89
imp 3940 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 2888 3964
imp 3925 3965
imp 3918 3966
all 3967
= 690 521
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 518 3973
imp 3974 89
imp 3975 535
imp 511 3976
all 3977
all 3978
imp 3979 89
imp 507 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 264 3985
imp 500 3986
imp 493 3987
all 3988
all 3989
spec 551 5 983
spec 3990 112 3991
spec 3968 17 3992
spec 3914 1 3993
mp 359 3994 983
imp 1063 3869
imp 229 3996
spec 3997 1 983
mp 229 3998 983
= 128 512
imp 4000 89
all 4001
imp 4002 89
= 25 364
imp 4004 89
all 4005
imp 4006 89
imp 3196 108
imp 4007 4008
spec 125 1 983
spec 124 112 4010
spec 4009 364 4011
mp 363 4012 983
mp 4003 4013 983
mp 2888 3999 4014
intro 4015
intro 4016
gen 4017
mp 371 3995 4018
= 2223 127
imp 4020 89
all 4021
imp 4022 89
= 25 690
imp 4024 89
all 4025
imp 4026 89
imp 2245 108
imp 4027 4028
spec 124 512 4010
spec 4029 112 4030
* 561 519
s 4032
= 7 4033
imp 4034 89
all 4035
imp 4036 89
* 1 4033
+ 4038 5
= 690 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
= 8 690
imp 4047 89
all 4048
imp 4049 89
imp 4046 4050
= 8 789
imp 4052 89
all 4053
imp 4054 89
imp 3173 4055
all 4056
= 796 318
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 307 4062
imp 4063 89
= 8 796
imp 4065 89
all 4066
imp 4067 89
imp 4064 4068
all 4069
all 4070
spec 556 512 983
spec 4071 364 4072
spec 4057 17 4073
spec 4051 1 4074
mp 3811 4075 983
mp 1063 4031 4076
mp 4023 4077 983
mp 363 4019 4078
= 169 988
imp 4080 89
all 4081
imp 4082 89
imp 3522 3901
imp 4083 4084
all 4085
all 4086
imp 4087 89
all 4088
imp 4089 89
spec 4088 1 983
= 5 364
imp 4092 89
= 665 519
imp 4094 89
all 4095
imp 4096 89
* 283 690
s 4098
= 7 4099
imp 4100 89
all 4101
imp 4102 89
* 1 4099
+ 4104 5
= 512 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
= 127 4105
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4103 4117
imp 4118 89
imp 4112 4119
imp 4097 4120
= 364 903
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 901 4126
imp 4127 89
imp 3947 4128
imp 824 4129
all 4130
spec 4131 5 983
spec 4121 1 4132
mp 683 4133 983
imp 1093 4112
imp 4097 4135
imp 841 3947
imp 824 4137
all 4138
spec 4139 5 983
spec 4136 1 4140
mp 683 4141 983
mp 910 4142 983
mp 3576 4134 4143
intro 4144
= 25 512
imp 4146 89
all 4147
imp 4148 89
imp 739 3052
imp 121 4150
spec 210 5 983
spec 4151 364 4152
= 665 6
imp 4154 89
all 4155
imp 4156 89
imp 4157 121
spec 252 5 983
spec 4158 364 4159
mp 3834 4160 983
mp 4149 4153 4161
mp 4093 4162 983
mp 683 4145 4163
mp 3426 983 4164
intro 4165
* 6 690
s 4167
= 169 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 17
= 127 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
= 1 17
refl 5
law 4183
subst 4182 5 364 983 4184
= 7 938
imp 4186 89
all 4187
imp 4188 89
+ 943 5
= 796 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
= 127 1011
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 1009 4202
imp 4203 89
= 562 938
imp 4205 89
all 4206
imp 4207 89
+ 943 127
= 796 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
= 1159 990
imp 4217 89
all 4218
imp 4219 89
+ 995 364
= 825 4221
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 4220 4226
imp 4227 89
= 7 990
imp 4229 89
all 4230
imp 4231 89
+ 995 5
= 825 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 2187
imp 4228 4241
= 7 1023
imp 4243 89
all 4244
imp 4245 89
+ 1028 5
= 832 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4246 4252
imp 4253 89
imp 4254 104
imp 1036 4255
all 4256
spec 1233 364 1255
spec 4257 112 4258
spec 4242 1 4259
mp 4216 4260 983
mp 4197 4261 983
subst 4204 112 1 4262 983
intro 4263
* 6 796
s 4265
= 169 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 17
= 825 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
= 1 512
refl 364
law 4281
subst 4280 364 5 4185 4282
subst 4279 5 364 4283 983
mp 4197 4264 4284
subst 4181 364 5 4185 4285
mp 3426 983 4286
intro 4287
mp 4093 4166 4288
intro 4289
dne 4290
intro 4291
intro 4292
gen 4293
gen 4294
mp 3838 4091 4295
intro 4296
intro 4297
mp 3860 983 983
intro 4299
intro 4300
mp 3862 983 4301
intro 4302
dne 4303
mp 3860 4298 4304
intro 4305
mp 3856 983 983
intro 4307
intro 4308
mp 3862 983 4309
intro 4310
dne 4311
mp 3856 4306 4312
intro 4313
mp 3863 4314 983
mp 4090 983 4315
intro 4316
gen 4317
mp 3865 4079 4318
intro 4319
dne 4320
mp 3841 983 4321
intro 4322
gen 4323
mp 3813 3830 4324
intro 4325
dne 4326
mp 3804 983 4327
intro 4328
gen 4329
mp 3698 3793 4330
intro 4331
dne 4332
intro 4333
= 25 168
imp 4335 89
all 4336
imp 4337 89
imp 186 108
imp 4338 4339
spec 124 193 4010
spec 4340 17 4341
spec 102 1 983
mp 102 4342 4343
mp 423 4344 983
mp 264 4334 4345
intro 4346
intro 4347
gen 4348
mp 3722 3792 4349
mp 3701 3709 4350
intro 4351
intro 4352
intro 4353
gen 4354
gen 4355
gen 4356
gen 4357
mp 664 3692 4358
intro 4359
+ 470 5
= 4361 364
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 616 4366
imp 4367 89
+ 470 17
= 4369 364
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 460 4374
imp 4375 89
= 665 3843
imp 4377 89
all 4378
imp 4379 89
* 3843 1
+ 4381 112
= 4382 512
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4380 4387
imp 4388 89
= 7 3843
imp 4390 89
all 4391
imp 4392 89
+ 4381 5
= 4394 512
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4393 4399
imp 4400 89
imp 4401 738
imp 4389 4402
* 3874 1
+ 4404 17
= 4405 519
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 3878 4410
imp 4411 89
= 7 3874
imp 4413 89
all 4414
imp 4415 89
+ 4404 5
= 4417 519
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
imp 4424 104
imp 4412 4425
all 4426
= 587 690
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 586 4432
imp 4433 89
= 289 690
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 287 4439
imp 4440 89
imp 4441 104
imp 4434 4442
all 4443
all 4444
spec 606 127 983
spec 4445 302 4446
spec 4427 5 4447
spec 4403 1 4448
+ 3848 5
= 512 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4393 4455
imp 4456 89
imp 4457 4401
* 514 1
+ 4459 5
= 4460 519
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 518 4465
imp 4466 89
imp 528 4467
all 4468
= 690 318
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 307 4474
imp 4475 89
= 309 690
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 307 4481
imp 4482 89
imp 4476 4483
all 4484
all 4485
spec 611 127 983
spec 4486 112 4487
spec 4469 17 4488
spec 4458 5 4489
mp 469 4490 983
mp 4376 4449 4491
spec 4458 1 4489
mp 624 4493 983
mp 4368 4492 4494
intro 4495
intro 4496
gen 4497
gen 4498
gen 4499
gen 4500
gen 4501
mp 631 4360 4502
intro 4503
mp 307 983 983
intro 4505
intro 4506
mp 324 983 4507
intro 4508
dne 4509
mp 307 983 4510
mp 322 983 983
intro 4512
intro 4513
mp 324 983 4514
intro 4515
dne 4516
spec 4371 1 983
* 428 5
+ 4519 17
= 4520 1
subst 3018 127 318 983 3020
= 4520 42
= 470 461
spec 66 303 983
spec 4524 1 4525
refl 309
law 4527
subst 4523 308 317 4526 4528
subst 4521 318 127 4522 4529
mp 310 4518 4530
intro 4531
mp 4373 983 4532
intro 4533
gen 4534
mp 321 4517 4535
intro 4536
dne 4537
mp 313 4511 4538
intro 4539
intro 4540
gen 4541
gen 4542
gen 4543
gen 4544
mp 612 4504 4545
intro 4546
imp 573 89
all 4548
+ 568 17
= 569 4550
= 3004 3480
imp 4552 1708
spec 3011 17 3012
spec 4553 568 4554
* 563 17
+ 4556 127
= 4557 1
* 563 1
+ 4559 112
+ 4556 112
= 4560 4561
imp 264 738
imp 121 4563
spec 214 5 983
spec 4564 1 4565
= 665 563
imp 4567 89
all 4568
imp 4569 89
= 562 936
imp 4571 89
all 4572
imp 4573 89
+ 3140 112
= 4575 512
+ 4559 127
= 4577 512
imp 4578 204
imp 4576 4579
imp 4574 4580
= 1159 988
imp 4582 89
all 4583
imp 4584 89
+ 3284 127
= 4586 519
* 936 1
+ 4588 364
= 4589 519
imp 4590 204
imp 4587 4591
imp 4585 4592
all 4593
= 1172 1021
imp 4595 89
all 4596
imp 4597 89
+ 3489 364
= 4599 690
* 988 1
+ 4601 17
= 4602 690
imp 4603 204
imp 4600 4604
imp 4598 4605
all 4606
all 4607
= 562 1904
imp 4609 89
all 4610
imp 4611 89
* 1021 5
+ 4613 112
= 4614 789
* 1021 1
+ 4616 17
= 4617 789
imp 4618 204
imp 4615 4619
imp 4612 4620
all 4621
all 4622
all 4623
all 2939
spec 581 364 983
spec 4625 127 4626
spec 4624 17 4627
spec 4608 112 4628
spec 4594 1 4629
spec 4581 5 4630
mp 4570 4631 983
mp 573 4632 983
mp 570 4633 983
mp 108 4566 4634
= 1159 936
imp 4636 89
all 4637
imp 4638 89
= 4557 512
= 4560 512
imp 4641 264
imp 4640 4642
imp 4639 4643
= 1172 988
imp 4645 89
all 4646
imp 4647 89
+ 3284 364
= 4649 519
+ 4588 127
= 4651 519
imp 4652 204
imp 4650 4653
imp 4648 4654
all 4655
= 1759 1021
imp 4657 89
all 4658
imp 4659 89
+ 3489 512
= 4661 690
imp 4662 4604
imp 4660 4663
all 4664
all 4665
spec 4624 112 4627
spec 4666 17 4667
spec 4656 5 4668
spec 4644 1 4669
mp 567 4670 983
mp 570 4671 983
mp 573 4672 983
mp 204 4635 4673
subst 4182 5 1 4674 4184
subst 2780 1 5 4675 2789
refl 4550
law 4677
subst 4562 5 1 4676 4678
= 1 4575
refl 572
law 4681
subst 4680 572 364 983 4682
subst 1877 572 4550 4679 4683
subst 4558 364 4550 4684 983
mp 4551 4555 4685
mp 1496 983 4686
intro 4687
gen 4688
mp 4549 983 4689
intro 4690
dne 4691
mp 37 983 4692
intro 4693
gen 4694
mp 590 983 4695
intro 4696
dne 4697
intro 4698
mp 598 983 983
intro 4700
intro 4701
mp 600 983 4702
intro 4703
dne 4704
mp 598 4699 4705
intro 4706
mp 287 983 983
intro 4708
intro 4709
mp 600 983 4710
intro 4711
dne 4712
mp 287 4707 4713
intro 4714
mp 601 4715 983
intro 4716
mp 591 983 983
intro 4718
intro 4719
mp 593 983 4720
intro 4721
dne 4722
mp 591 4717 4723
intro 4724
mp 586 983 983
intro 4726
intro 4727
mp 593 983 4728
intro 4729
dne 4730
mp 586 4725 4731
intro 4732
mp 594 4733 983
intro 4734
intro 4735
gen 4736
gen 4737
gen 4738
gen 4739
mp 607 4547 4740
intro 4741
s 4557
+ 4743 1
= 4744 4557
imp 4745 89
all 4746
imp 4747 89
spec 181 569 983
+ 4575 1
= 4750 4557
imp 4751 89
all 4752
imp 4753 89
= 4744 4575
imp 4755 89
all 4756
imp 4757 89
* 936 112
+ 4759 364
s 4760
+ 4761 1
* 936 17
+ 4763 127
= 4762 4764
imp 4765 89
all 4766
imp 4767 89
+ 4764 1
= 4769 5
imp 4770 89
all 4771
imp 4772 89
= 4762 5
imp 4774 89
all 4775
imp 4776 89
imp 4773 4777
imp 4768 4778
* 988 127
+ 4780 512
s 4781
+ 4782 1
= 4783 17
imp 4784 89
all 4785
imp 4786 89
= 4783 5
imp 4788 89
all 4789
imp 4790 89
imp 108 4791
imp 4787 4792
all 4793
s 569
spec 125 4795 983
spec 4794 572 4796
spec 4779 569 4797
+ 4556 563
+ 4799 1
= 4800 4575
imp 4801 89
all 4802
imp 4803 89
= 4744 4799
imp 4805 89
all 4806
imp 4807 89
+ 4759 936
= 4762 4809
imp 4810 89
all 4811
imp 4812 89
+ 4809 1
= 4814 5
imp 4815 89
all 4816
imp 4817 89
imp 4818 4777
imp 4813 4819
+ 568 561
spec 4794 4821 4796
spec 4820 572 4822
+ 4556 561
+ 4824 1
= 4825 4799
imp 4826 89
all 4827
imp 4828 89
= 4744 4824
imp 4830 89
all 4831
imp 4832 89
+ 4759 563
= 4762 4834
imp 4835 89
all 4836
imp 4837 89
+ 4834 1
= 4839 5
imp 4840 89
all 4841
imp 4842 89
imp 4843 4777
imp 4838 4844
+ 568 283
spec 4794 4846 4796
spec 4845 4821 4847
= 4795 4846
= 4743 1
imp 4850 4777
spec 110 4795 983
spec 4851 4846 4852
= 1 4824
addS 568 112
law 4855
refl 4846
law 4857
subst 4854 4846 4795 4856 4858
mp 4849 4853 4859
mp 4833 4848 4860
+ 4556 1
= 4862 4556
imp 4863 89
all 4864
imp 4865 89
+ 4759 1
= 4867 4759
imp 4868 89
all 4869
imp 4870 89
+ 4759 5
= 4839 4872
imp 4873 89
all 4874
imp 4875 89
imp 3081 4876
imp 4871 4877
+ 4780 1
= 4879 4780
imp 4880 89
all 4881
imp 4882 89
+ 4780 17
+ 4884 1
+ 4780 5
= 4885 4886
imp 4887 89
all 4888
imp 4889 89
imp 108 4890
imp 4883 4891
all 4892
* 1021 364
+ 4894 1
= 4895 112
imp 4896 89
all 4897
imp 4898 89
+ 4894 17
+ 4900 1
= 4901 135
imp 4902 89
all 4903
imp 4904 89
imp 108 4905
imp 4899 4906
all 4907
all 4908
spec 144 568 983
spec 4909 568 4910
spec 4893 283 4911
spec 4878 561 4912
spec 92 568 983
mp 4866 4913 4914
mp 567 4915 983
mp 4829 4861 4916
mp 4808 4823 4917
+ 3140 1
= 4919 4575
imp 4920 89
all 4921
imp 4922 89
= 4800 3140
imp 4924 89
all 4925
imp 4926 89
= 4814 4763
imp 4928 89
all 4929
imp 4930 89
+ 4763 1
= 4932 5
imp 4933 89
all 4934
imp 4935 89
imp 4936 4818
imp 4931 4937
+ 4780 988
+ 4939 1
= 4940 17
imp 4941 89
all 4942
imp 4943 89
= 4940 5
imp 4945 89
all 4946
imp 4947 89
imp 108 4948
imp 4944 4949
all 4950
spec 125 4821 983
spec 4951 571 4952
spec 4938 572 4953
* 563 168
+ 4955 1
= 4956 3140
imp 4957 89
all 4958
imp 4959 89
= 4800 4955
imp 4961 89
all 4962
imp 4963 89
* 936 283
= 4814 4965
imp 4966 89
all 4967
imp 4968 89
+ 4965 1
= 4970 5
imp 4971 89
all 4972
imp 4973 89
imp 4974 4818
imp 4969 4975
* 561 6
spec 4951 4977 4952
spec 4976 571 4978
= 4821 4977
= 4799 1
imp 4981 4818
spec 110 4821 983
spec 4982 4977 4983
= 1 4955
mulS 561 5
law 4986
refl 4977
law 4988
subst 4985 4977 4821 4987 4989
mp 4980 4984 4990
mp 4964 4979 4991
= 1159 563
imp 4993 89
all 4994
imp 4995 89
= 1172 936
imp 4997 89
all 4998
imp 4999 89
= 4970 3284
imp 5001 89
all 5002
imp 5003 89
imp 3052 5004
imp 5000 5005
= 1759 988
imp 5007 89
all 5008
imp 5009 89
* 988 17
+ 5011 1
= 5012 3489
imp 5013 89
all 5014
imp 5015 89
imp 108 5016
imp 5010 5017
all 5018
= 2237 112
imp 5020 89
all 5021
imp 5022 89
* 1021 17
+ 5024 1
= 5025 148
imp 5026 89
all 5027
imp 5028 89
imp 108 5029
imp 5023 5030
all 5031
all 5032
spec 157 561 983
spec 5033 561 5034
spec 5019 6 5035
spec 5006 1 5036
spec 92 561 983
mp 4996 5037 5038
mp 186 5039 983
mp 4960 4992 5040
mp 4927 4954 5041
= 572 572
spec 4921 17 983
mp 5043 5044 4682
intro 5045
mp 4923 5042 5046
mp 4804 4918 5047
mp 4758 4798 5048
= 572 569
= 4575 1
imp 5051 4773
spec 110 572 983
spec 5052 569 5053
= 1 4557
refl 569
law 5056
subst 5055 569 364 983 5057
subst 5051 364 569 5058 983
mp 5050 5054 5059
mp 4754 5049 5060
mp 4748 4749 5061
intro 5062
imp 204 89
spec 559 1 983
spec 558 5 5065
mp 5064 5066 983
mp 186 5063 5067
intro 5068
dne 5069
intro 5070
intro 5071
intro 5072
gen 5073
gen 5074
gen 5075
gen 5076
gen 5077
gen 5078
mp 582 4742 5079
intro 5080
imp 2780 89
spec 210 1 983
spec 209 5 5083
imp 272 264
spec 206 5 983
spec 5085 1 5086
mp 200 5087 983
mp 204 5084 5088
imp 738 121
spec 110 5 983
spec 5090 1 5091
subst 2780 1 5 983 2789
mp 104 5092 5093
mp 108 983 5094
intro 5095
mp 5082 5089 5096
intro 5097
gen 5098
gen 5099
mp 560 5081 5100
intro 5101
+ 5 317
= 5103 127
spec 4005 317 983
* 5 428
+ 17 5106
= 5107 1
= 25 42
spec 15 5 983
spec 5109 317 5110
subst 5108 318 127 4522 5111
mp 5104 5105 5112
intro 5113
mp 4007 983 5114
intro 5115
gen 5116
mp 321 4517 5117
intro 5118
dne 5119
intro 5120
gen 5121
gen 5122
gen 5123
gen 5124
mp 557 5102 5125
intro 5126
= 7 127
imp 5128 89
all 5129
imp 5130 89
s 2963
* 5132 1
* 3843 17
s 5134
= 5133 5135
imp 5136 89
all 5137
imp 5138 89
imp 5131 5139
all 5140
imp 5141 89
all 5142
imp 204 368
imp 229 5144
all 5145
* 6 512
s 5147
* 5148 1
* 3547 17
s 5150
= 5149 5151
imp 5152 89
all 5153
imp 5154 89
imp 423 5155
all 5156
imp 5157 89
all 5158
imp 5159 89
imp 5146 5160
imp 359 5161
spec 442 17 983
spec 5162 5 5163
mp 493 5164 983
mp 500 5165 983
+ 3848 112
= 5 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 4380 5172
imp 5173 89
imp 699 3426
imp 683 5175
all 5176
all 5177
imp 5178 89
imp 5174 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
s 4519
* 427 364
+ 5186 17
* 5185 5187
+ 364 5188
= 5189 462
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 460 5194
imp 5195 89
* 3874 112
s 5197
* 3873 519
+ 5199 127
* 5198 5200
+ 519 5201
= 5202 521
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
imp 518 5207
imp 5208 89
imp 528 5209
imp 511 5210
all 5211
all 5212
imp 5213 89
imp 5196 5214
imp 5215 89
s 308
* 302 127
+ 5218 5
* 5217 5219
+ 127 5220
spec 5182 5221 983
= 25 427
imp 5223 89
all 5224
imp 5225 89
imp 121 4157
spec 175 5 983
spec 5227 302 5228
= 128 427
imp 5230 89
all 5231
imp 5232 89
= 25 127
imp 5234 89
all 5235
imp 5236 89
imp 3196 121
imp 2875 5238
= 128 17
imp 5240 89
all 5241
imp 5242 89
imp 108 635
imp 5243 5244
all 5245
spec 125 5 983
spec 5246 112 5247
spec 5239 302 5248
mp 5237 5249 983
* 51 127
+ 5251 1
= 5252 427
imp 5253 89
all 5254
imp 5255 89
= 128 5251
imp 5257 89
all 5258
imp 5259 89
* 51 364
= 2876 5261
imp 5262 89
all 5263
imp 5264 89
+ 5261 1
= 5266 5
imp 5267 89
all 5268
imp 5269 89
imp 5270 3196
imp 5265 5271
= 1055 17
imp 5273 89
all 5274
imp 5275 89
imp 108 2884
imp 5276 5277
all 5278
* 51 112
spec 125 112 983
spec 5279 5280 5281
spec 5272 302 5282
= 112 5280
imp 2187 3196
spec 110 112 983
spec 5285 5280 5286
= 1 5251
spec 56 112 983
refl 5280
law 5290
subst 5288 5280 112 5289 5291
mp 5284 5287 5292
mp 5260 5283 5293
= 128 127
imp 5295 89
all 5296
imp 5297 89
= 5266 568
imp 5299 89
all 5300
imp 5301 89
imp 3196 5302
imp 2827 5303
= 216 563
imp 5305 89
all 5306
imp 5307 89
* 51 17
+ 5309 1
= 5310 3140
imp 5311 89
all 5312
imp 5313 89
imp 108 5314
imp 5308 5315
all 5316
= 5310 148
imp 5318 89
all 5319
imp 5320 89
imp 108 5321
imp 493 5322
all 5323
all 5324
spec 157 51 983
spec 5325 168 5326
spec 5317 112 5327
spec 5304 112 5328
spec 220 17 983
mp 2823 5329 5330
spec 92 112 983
mp 5298 5331 5332
mp 5256 5294 5333
mp 5233 5250 5334
mp 5226 5229 5335
mp 460 983 5336
* 1 5219
+ 5338 127
* 5339 303
+ 5340 5
= 5221 5341
spec 5191 5339 983
s 470
* 5344 5187
+ 364 5345
* 1 5187
+ 5347 364
* 5348 428
+ 5349 17
= 5346 5350
s 4381
* 3842 512
+ 5353 5
* 5352 5354
+ 512 5355
* 1 5354
+ 5357 512
* 5358 3843
+ 5359 5
= 5356 5360
all 5361
s 4404
* 3873 17
+ 5364 5
* 5363 5365
+ 17 5366
* 1 5365
+ 5368 17
* 5369 3874
+ 5370 5
= 5367 5371
all 5372
all 5373
spec 455 302 983
spec 5374 127 5375
spec 5362 5 5376
spec 5351 1 5377
mp 5342 5343 5378
intro 5379
mp 5193 5337 5380
intro 5381
mp 5196 983 5382
= 4459 5201
imp 5384 89
all 5385
imp 5386 89
= 690 3933
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 3931 5392
imp 5393 89
* 3927 1
= 5395 5
imp 5396 89
all 5397
imp 5398 89
+ 690 5
= 5400 3933
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
imp 3931 5405
imp 5406 89
imp 5399 5407
imp 5394 5408
+ 5353 112
* 5135 5410
* 561 690
s 5412
= 169 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 17
= 789 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
* 5413 1
= 5427 5
imp 5428 89
all 5429
imp 5430 89
+ 789 5
= 5432 5419
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5417 5437
imp 5438 89
imp 5431 5439
imp 5426 5440
all 5441
= 169 3584
imp 5443 89
all 5444
imp 5445 89
+ 3589 17
= 796 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
* 3584 1
= 5455 5
imp 5456 89
all 5457
imp 5458 89
+ 796 5
= 5460 5447
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5446 5465
imp 5466 89
imp 5459 5467
imp 5454 5468
all 5469
all 5470
= 825 462
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 460 5476
imp 5477 89
+ 825 5
= 5479 462
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 460 5484
imp 5485 89
imp 474 5486
imp 5478 5487
all 5488
all 5489
all 5490
spec 488 512 983
spec 5491 364 5492
spec 5471 5 5493
spec 5442 1 5494
spec 5409 5411 5495
mp 528 5496 983
= 4459 5198
imp 5498 89
all 5499
imp 5500 89
* 953 127
s 5502
= 5395 5503
imp 5504 89
all 5505
imp 5506 89
* 5503 5
= 5395 5508
imp 5509 89
all 5510
imp 5511 89
imp 5507 5512
= 5427 17
imp 5514 89
all 5515
imp 5516 89
= 5427 69
imp 5518 89
all 5519
imp 5520 89
imp 5517 5521
all 5522
spec 249 5132 983
spec 5523 5135 5524
spec 5513 5410 5525
* 6 519
s 5527
* 5528 1
= 5529 5503
imp 5530 89
all 5531
imp 5532 89
imp 2557 5533
spec 5534 5 983
mp 511 5535 983
mp 5501 5526 5536
mp 5387 5497 5537
intro 5538
intro 5539
gen 5540
gen 5541
mp 5213 5383 5542
intro 5543
mp 5216 5222 5544
intro 5545
mp 5184 983 5546
intro 5547
gen 5548
mp 5143 5166 5549
intro 5550
dne 5551
intro 5552
intro 5553
intro 5554
gen 5555
gen 5556
gen 5557
gen 5558
mp 552 5127 5559
intro 5560
mp 460 983 983
intro 5562
intro 5563
mp 468 983 5564
intro 5565
dne 5566
mp 460 983 5567
mp 466 983 983
intro 5569
intro 5570
mp 468 983 5571
intro 5572
dne 5573
+ 512 17
= 5575 5167
imp 5576 89
all 5577
imp 5578 89
= 4381 17
imp 5580 89
all 5581
+ 519 112
+ 3879 127
= 5583 5584
imp 5585 89
all 5586
imp 5587 89
* 8 3843
+ 5589 112
= 5575 5590
spec 5586 8 983
* 18 3874
+ 5593 127
= 3480 5594
* 5 3843
+ 5596 112
= 1 519
refl 512
law 5599
subst 5598 512 5597 983 5600
* 17 3874
+ 5602 127
+ 5603 1
= 5604 5594
* 3874 5
= 1 5606
refl 4381
law 5608
subst 5607 4381 17 983 5609
refl 17
law 5611
subst 769 17 4381 5610 5612
+ 5603 5606
= 5614 1
* 127 364
* 1 5616
* 5 5616
* 5 364
+ 5619 112
+ 5618 5620
+ 5 5621
+ 3082 5622
+ 5617 5623
+ 1 5624
= 1 5594
= 5594 1
+ 5618 5619
+ 5 5628
+ 3082 5629
+ 5617 5630
+ 1 5631
+ 5632 112
* 364 512
* 5 5634
* 5 512
* 17 5634
* 17 512
+ 5637 5638
+ 17 5639
+ 5636 5640
+ 5635 5641
+ 5 5642
+ 5643 127
= 5644 1
+ 5631 112
+ 1 5646
+ 5642 127
+ 5 5648
= 5649 8
= 5648 1
+ 5630 112
+ 5617 5652
+ 5641 127
+ 5635 5654
+ 5635 1
= 5655 5656
= 5654 1
+ 5629 112
+ 3082 5659
+ 5640 127
+ 5636 5661
+ 5636 1
= 5662 5663
= 5661 1
+ 5628 112
+ 5 5666
+ 5639 127
+ 17 5668
= 5669 25
+ 5639 1
+ 5638 1
+ 5637 5672
= 5671 5673
* 512 519
* 112 5675
+ 5676 5
+ 5677 1
+ 5676 8
= 5678 5679
all 5680
spec 23 5618 983
spec 5681 5619 5682
spec 5674 112 5683
refl 5667
law 5685
subst 5670 5666 5621 5684 5686
+ 5640 1
+ 17 5671
= 5688 5689
+ 112 8
= 159 5691
all 5692
spec 23 5 983
spec 5693 5628 5694
spec 5690 112 5695
subst 5665 5667 5622 5687 5696
refl 5660
law 5698
subst 5664 5659 5622 5697 5699
+ 5641 1
+ 5636 5688
= 5701 5702
* 17 519
+ 5704 5
+ 5705 1
+ 5704 8
= 5706 5707
all 5708
spec 23 3082 983
spec 5709 5629 5710
spec 5703 112 5711
subst 5658 5660 5623 5700 5712
refl 5653
law 5714
subst 5657 5652 5623 5713 5715
+ 5642 1
+ 5635 5701
= 5717 5718
* 17 5675
+ 5720 5
+ 5721 1
+ 5720 8
= 5722 5723
all 5724
spec 23 5617 983
spec 5725 5630 5726
spec 5719 112 5727
subst 5651 5653 5624 5716 5728
refl 5647
law 5730
subst 5650 5646 5624 5729 5731
+ 5643 1
+ 5 5717
= 5733 5734
spec 23 1 983
spec 22 5631 5736
spec 5735 112 5737
subst 5645 5647 5625 5732 5738
= 5594 3004
= 5593 1
+ 5616 364
+ 51 5742
* 13 5743
+ 5 17
+ 5634 512
+ 51 5746
* 5745 5747
= 5748 1
+ 5617 3082
+ 1 5750
+ 5751 5629
+ 5635 5636
+ 5 5753
+ 5754 5640
= 5755 1
+ 5750 5629
+ 1 5757
+ 5753 5640
+ 5 5759
= 5760 8
+ 5753 1
+ 5635 5663
= 5762 5763
spec 5725 3082 5726
spec 5764 5629 5765
refl 5758
law 5767
subst 5761 5757 5631 5766 5768
+ 5754 1
+ 5 5762
= 5770 5771
spec 22 5750 5736
spec 5772 5629 5773
subst 5756 5758 5632 5769 5774
* 1 5743
* 5 5743
+ 5776 5777
* 5 5747
* 17 5747
+ 5779 5780
= 5781 1
+ 5751 5777
+ 5754 5780
= 5784 5770
= 5780 1
* 5 51
* 5 5742
+ 5787 5788
* 17 51
* 17 5746
+ 5790 5791
= 5792 1
+ 5 5788
+ 17 5791
= 5795 25
+ 5634 1
* 17 5797
+ 5637 70
= 5798 5799
* 112 8
+ 148 238
= 5801 5802
all 5803
spec 74 5 983
spec 5804 5616 5805
spec 5800 364 5806
refl 5794
law 5808
subst 5796 5788 5628 5807 5809
+ 1 5791
= 5792 5811
spec 53 5 983
refl 5789
law 5814
subst 5812 5787 5 5813 5815
subst 5793 5794 5629 5810 5816
* 17 216
+ 5790 70
= 5818 5819
spec 5804 51 5805
spec 5820 5742 5821
subst 5786 5789 5629 5817 5822
refl 5783
law 5824
subst 5785 5777 5629 5823 5825
+ 1 5780
= 5781 5827
= 5779 1
* 1 5742
+ 52 5830
* 5 5746
+ 5787 5832
= 5833 1
+ 1 5830
+ 5 5832
= 5836 8
* 5 5797
+ 5635 59
= 5838 5839
spec 74 1 983
spec 73 5616 5841
spec 5840 364 5842
refl 5835
law 5844
subst 5837 5830 5750 5843 5845
+ 1 5832
= 5833 5847
spec 53 1 983
refl 5831
law 5850
subst 5848 52 1 5849 5851
subst 5834 5835 5751 5846 5852
* 5 216
+ 5787 59
= 5854 5855
spec 73 51 5841
spec 5856 5742 5857
subst 5829 5831 5751 5853 5858
refl 5778
law 5860
subst 5828 5776 5751 5859 5861
subst 5782 5783 5752 5826 5862
* 5745 1
+ 59 70
= 5864 5865
spec 80 1 983
spec 79 5 5867
spec 5866 5743 5868
subst 5749 5778 5752 5863 5869
subst 5749 5752 5632 5775 5870
* 13 3843
* 5745 3874
= 5873 5864
= 3874 1
+ 5742 51
+ 5746 51
= 5877 1
+ 51 364
+ 5616 5879
+ 5634 216
+ 51 5797
= 5881 5882
+ 5675 8
+ 5675 1
+ 5 5885
= 5884 5886
all 5887
spec 34 5616 983
spec 5888 51 5889
spec 5883 364 5890
+ 364 51
+ 5616 5892
+ 512 51
+ 5634 5894
= 5895 5797
+ 1 512
= 1055 5897
spec 15 364 983
spec 5898 51 5899
refl 5893
law 5901
subst 5896 5892 5879 5900 5902
+ 5746 1
+ 5634 1055
= 5904 5905
+ 5675 5
+ 5907 1
= 5908 5884
all 5909
spec 23 5616 983
spec 5910 364 5911
spec 5906 51 5912
subst 5878 5893 5880 5903 5913
subst 5878 5880 5743 5891 5914
s 5742
= 1 5877
+ 5742 0
s 5918
+ 5746 0
s 5920
= 5921 193
add0 5742
law 5923
refl 5919
law 5925
subst 5922 5918 5742 5924 5926
addS 5742 0
law 5928
subst 5878 5919 5916 5927 5929
refl 5876
law 5931
subst 5917 5876 5916 5930 5932
= 3874 193
= 3873 1
+ 51 127
* 5936 364
* 5879 512
= 5938 1
+ 364 5616
spec 5898 5616 5899
+ 5261 5616
* 51 512
+ 5943 5634
+ 1 5634
= 5944 5945
spec 56 364 983
refl 5942
law 5948
subst 5946 5261 364 5947 5949
* 5879 1
* 364 1
+ 55 5952
= 5951 5953
+ 51 5
* 5955 1
+ 55 59
= 5956 5957
all 5958
spec 80 51 983
spec 5959 127 5960
spec 5954 364 5961
subst 5939 5942 5940 5950 5962
subst 5939 5940 5742 5941 5963
* 1 512
= 3873 5965
= 563 1
+ 127 51
= 2876 3007
spec 15 127 983
spec 5969 51 5970
= 1 5892
= 5892 1
+ 127 0
s 5974
+ 364 0
s 5976
= 5977 193
add0 127
law 5979
refl 5975
law 5981
subst 5978 5974 127 5980 5982
addS 127 0
law 5984
subst 5973 5975 561 5983 5985
refl 5968
law 5987
subst 5972 5968 561 5986 5988
subst 5967 5968 5936 5971 5989
refl 3842
law 5991
subst 5966 561 5936 5990 5992
subst 5935 5937 5742 5964 5993
refl 3843
law 5995
subst 5934 3842 5742 5994 5996
subst 5875 5916 5876 5933 5997
subst 5875 5876 5743 5915 5998
refl 5872
law 6000
subst 5874 3843 5743 5999 6001
= 5593 3879
spec 5109 1 5110
refl 5589
law 6005
subst 6003 8 13 6004 6006
subst 5741 5872 5744 6002 6007
subst 5741 5744 5632 5871 6008
refl 5590
law 6010
subst 5740 5589 5632 6009 6011
subst 5627 5633 5625 5739 6012
subst 5626 5590 5625 6013 6011
+ 5622 5751
+ 5638 127
+ 5637 6016
+ 17 6017
+ 6018 5754
= 6019 1
+ 3082 5621
+ 5617 6021
+ 1 6022
+ 5 6023
+ 5636 6017
+ 5635 6025
+ 5 6026
+ 17 6027
= 6028 1
+ 5 6022
+ 1 6030
+ 17 6026
+ 5 6032
= 6033 8
= 6032 1
+ 5 6021
+ 5617 6036
+ 17 6025
+ 5635 6038
= 6039 5656
+ 17 5663
+ 5636 25
= 6041 6042
+ 5 113
= 5691 6044
all 6045
spec 34 5 983
spec 6046 3082 6047
spec 6043 5621 6048
refl 6037
law 6050
subst 6040 6036 5623 6049 6051
+ 17 5656
+ 5635 25
= 6053 6054
spec 6046 5617 6047
spec 6055 6021 6056
subst 6035 6037 5624 6052 6057
refl 6031
law 6059
subst 6034 6030 5624 6058 6060
spec 6046 1 6047
spec 32 6022 6062
subst 6029 6031 5625 6061 6063
+ 5621 5751
+ 5 6065
+ 6017 5754
+ 17 6067
= 6068 25
= 6067 1
+ 3082 5620
+ 5617 6071
+ 1 6072
+ 5618 6073
+ 5636 6016
+ 5635 6075
+ 5 6076
+ 5637 6077
= 6078 1
+ 5618 6072
+ 1 6080
+ 5637 6076
+ 5 6082
= 6083 8
= 6082 1
+ 5618 6071
+ 5617 6086
+ 5637 6075
+ 5635 6088
= 6089 5656
+ 5637 5663
+ 5637 1
+ 5636 6092
= 6091 6093
+ 5676 1
+ 5 6095
= 5679 6096
all 6097
spec 34 5618 983
spec 6098 3082 6099
spec 6094 5620 6100
refl 6087
law 6102
subst 6090 6086 6021 6101 6103
+ 5637 5656
+ 5635 6092
= 6105 6106
spec 6098 5617 6099
spec 6107 6071 6108
subst 6085 6087 6022 6104 6109
refl 6081
law 6111
subst 6084 6080 6022 6110 6112
+ 5637 8
+ 5 6092
= 6114 6115
spec 6098 1 6099
spec 6116 6072 6117
subst 6079 6081 6023 6113 6118
+ 5620 5751
+ 5618 6120
+ 6016 5754
+ 5637 6122
= 6123 6092
= 6122 1
+ 3082 112
+ 5617 6126
+ 1 6127
+ 5619 6128
+ 5636 127
+ 5635 6130
+ 5 6131
+ 5638 6132
= 6133 1
+ 5619 6127
+ 1 6135
+ 5638 6131
+ 5 6137
= 6138 8
= 6137 1
+ 5619 6126
+ 5617 6141
+ 5638 6130
+ 5635 6143
= 6144 5656
+ 5638 5663
+ 5636 5672
= 6146 6147
* 112 519
+ 6149 8
+ 6149 1
+ 5 6151
= 6150 6152
all 6153
spec 34 5619 983
spec 6154 3082 6155
spec 6148 112 6156
refl 6142
law 6158
subst 6145 6141 6071 6157 6159
+ 5638 5656
+ 5635 5672
= 6161 6162
spec 6154 5617 6155
spec 6163 6126 6164
subst 6140 6142 6072 6160 6165
refl 6136
law 6167
subst 6139 6135 6072 6166 6168
+ 5638 8
+ 5 5672
= 6170 6171
spec 6154 1 6155
spec 6172 6127 6173
subst 6134 6136 6073 6169 6174
+ 112 5751
+ 5619 6176
+ 127 5754
+ 5638 6178
= 6179 5672
= 6178 1
+ 112 5750
+ 1 6182
+ 127 5753
+ 5 6184
= 6185 8
= 6184 1
+ 112 3082
+ 5617 6188
+ 127 5636
+ 5635 6190
= 6191 5656
= 128 3004
spec 15 112 983
spec 6193 3082 6194
refl 6189
law 6196
subst 6192 6188 6126 6195 6197
+ 127 5656
+ 5635 128
= 6199 6200
+ 364 8
+ 5 2876
= 6202 6203
all 6204
spec 34 112 983
spec 6205 5617 6206
spec 6201 3082 6207
subst 6187 6189 6127 6198 6208
refl 6183
law 6210
subst 6186 6182 6127 6209 6211
+ 127 8
+ 5 128
= 6213 6214
spec 6205 1 6206
spec 6215 5750 6216
subst 6181 6183 6128 6212 6217
refl 6177
law 6219
subst 6180 6176 6128 6218 6220
+ 6016 1
+ 5638 128
= 6222 6223
+ 6149 5
+ 6225 1
= 6226 6150
all 6227
spec 23 5619 983
spec 6228 112 6229
spec 6224 5751 6230
subst 6125 6177 6129 6221 6231
subst 6125 6129 6073 6175 6232
refl 6121
law 6234
subst 6124 6120 6073 6233 6235
+ 6017 1
+ 5637 6222
= 6237 6238
spec 5681 5620 5682
spec 6239 5751 6240
subst 6070 6121 6074 6236 6241
subst 6070 6074 6023 6119 6242
refl 6066
law 6244
subst 6069 6065 6023 6243 6245
+ 6018 1
+ 17 6237
= 6247 6248
spec 5693 5621 5694
spec 6249 5751 6250
subst 6020 6066 6024 6246 6251
subst 6020 6024 5625 6064 6252
+ 5622 4381
+ 6018 5606
= 6255 6247
= 5606 1
* 5743 1
* 5747 5
= 6259 1
* 5742 1
+ 55 6261
* 51 5
* 5746 5
+ 6263 6264
= 6265 1
+ 1 6261
+ 5 6264
= 6268 8
= 6264 1
* 5616 1
+ 6271 5952
* 5634 5
+ 6273 2579
= 6274 1
+ 5617 5952
+ 5635 2579
= 6277 5656
* 512 1
= 6279 5965
spec 66 364 983
spec 6280 1 6281
refl 6276
law 6283
subst 6278 5952 3082 6282 6284
+ 1 2579
= 6274 6286
= 6273 1
* 127 3082
* 364 5636
= 6290 1
* 1 127
* 6292 364
* 5619 1
* 5 5952
= 6294 6295
spec 86 1 983
spec 85 127 6297
spec 6296 364 6298
* 2522 364
* 2558 512
= 6301 5965
= 5952 3082
spec 66 127 983
spec 6303 1 6304
refl 6300
law 6306
subst 6302 2522 6292 6305 6307
= 1 6301
* 2558 1
* 364 59
= 6310 6311
* 2579 1
* 512 59
= 6313 6314
all 6315
spec 86 127 983
spec 6316 1 6317
spec 6312 364 6318
subst 6309 6300 6289 6319 6307
subst 6291 6300 6293 6308 6320
subst 6291 6293 5617 6299 6321
* 127 5952
* 364 2579
= 6324 5952
refl 6323
law 6326
subst 6325 5952 3082 6282 6327
* 5634 1
* 364 6279
= 6329 6330
spec 6316 364 6317
spec 6331 1 6332
subst 6288 6323 6289 6328 6333
subst 6288 6289 5617 6322 6334
refl 6272
law 6336
subst 6287 6271 5617 6335 6337
subst 6275 6276 5750 6285 6338
* 5746 1
+ 6329 6279
= 6340 6341
* 5907 1
* 5675 1
+ 6344 59
= 6343 6345
all 6346
spec 80 5616 983
spec 6347 364 6348
spec 6342 1 6349
subst 6270 6272 5750 6339 6350
refl 6267
law 6352
subst 6269 6261 5750 6351 6353
+ 1 6264
= 6265 6355
spec 56 1 983
refl 6262
law 6358
subst 6356 55 1 6357 6359
subst 6266 6267 5751 6354 6360
* 5747 1
+ 55 6340
= 6362 6363
spec 5959 5742 5960
spec 6364 1 6365
subst 6260 6262 5751 6361 6366
= 5606 64
subst 6368 3843 5743 5999 5609
subst 6257 6258 5751 6367 6369
refl 6254
law 6371
subst 6256 4381 5751 6370 6372
+ 1 5606
= 5614 6374
= 5603 1
= 5603 3004
= 5602 1
= 5602 70
refl 5596
law 6380
subst 6379 3843 5743 5999 6381
subst 6378 5777 5629 5823 6382
refl 5597
law 6384
subst 6377 5596 5629 6383 6385
subst 6376 5659 5622 5697 6386
+ 5597 4381
refl 6388
law 6389
subst 6375 5597 5622 6387 6390
subst 5615 6254 6015 6373 6391
subst 5615 6015 5625 6253 6392
subst 5615 5625 5590 6014 6393
subst 5605 4381 17 5613 6394
subst 5595 5597 512 5601 6395
mp 5591 5592 6396
intro 6397
mp 5588 983 6398
intro 6399
gen 6400
mp 5582 983 6401
intro 6402
dne 6403
mp 5579 983 6404
intro 6405
gen 6406
mp 465 5574 6407
intro 6408
dne 6409
mp 479 5568 6410
intro 6411
intro 6412
intro 6413
gen 6414
gen 6415
gen 6416
gen 6417
gen 6418
mp 489 5561 6419
intro 6420
* 666 722
+ 112 6422
= 6423 1
* 5 112
* 1 6425
* 17 112
* 1 6427
* 17 1511
* 1 6429
+ 17 6427
+ 5 6431
+ 6430 6432
+ 6428 6433
+ 6426 6434
+ 64 6435
* 5 722
+ 6437 112
* 6438 561
+ 6439 17
= 1 6440
= 6440 1
+ 6430 6431
+ 6428 6443
+ 6426 6444
+ 64 6445
+ 6446 5
* 5 17
* 17 127
* 5 6449
* 112 127
* 5 6451
* 112 2019
* 5 6453
+ 112 6451
+ 6454 6455
+ 6452 6456
+ 6450 6457
+ 6448 6458
+ 6459 17
= 6460 1
+ 6445 5
+ 64 6462
+ 6458 17
+ 6448 6464
+ 6448 1
= 6465 6466
= 6464 1
+ 6444 5
+ 6426 6469
+ 6457 17
+ 6450 6471
+ 6450 1
= 6472 6473
= 6471 1
+ 6443 5
+ 6428 6476
+ 6456 17
+ 6452 6478
+ 6452 1
= 6479 6480
= 6478 1
+ 6431 5
+ 6430 6483
+ 6455 17
+ 6454 6485
+ 6454 1
= 6486 6487
= 6485 1
+ 5 6427
+ 17 6490
+ 112 25
+ 17 113
= 6492 6493
all 6215
spec 34 17 983
spec 6495 5 6496
spec 6494 6427 6497
+ 6427 5
+ 17 6499
+ 6451 17
+ 112 6501
= 6502 113
+ 6451 1
+ 1 6451
= 6504 6505
spec 15 6427 983
spec 6506 5 6507
refl 6500
law 6509
subst 6503 6499 6490 6508 6510
+ 6455 1
+ 112 6504
= 6512 6513
+ 3271 1
= 6515 6213
all 6516
spec 23 17 983
spec 6517 6427 6518
spec 6514 5 6519
subst 6489 6500 6491 6511 6520
subst 6489 6491 6432 6498 6521
refl 6484
law 6523
subst 6488 6483 6432 6522 6524
+ 6456 1
+ 6454 6512
= 6526 6527
* 127 2050
* 17 6529
+ 6530 5
+ 6531 1
+ 6530 8
= 6532 6533
all 6534
spec 23 6430 983
spec 6535 6431 6536
spec 6528 5 6537
subst 6482 6484 6433 6525 6538
refl 6477
law 6540
subst 6481 6476 6433 6539 6541
+ 6457 1
+ 6452 6526
= 6543 6544
* 17 5616
+ 6546 5
+ 6547 1
+ 6546 8
= 6548 6549
all 6550
spec 23 6428 983
spec 6551 6443 6552
spec 6545 5 6553
subst 6475 6477 6434 6542 6554
refl 6470
law 6556
subst 6474 6469 6434 6555 6557
+ 6458 1
+ 6450 6543
= 6559 6560
* 112 364
* 17 6562
+ 6563 5
+ 6564 1
+ 6563 8
= 6565 6566
all 6567
spec 23 6426 983
spec 6568 6444 6569
spec 6561 5 6570
subst 6468 6470 6435 6558 6571
refl 6463
law 6573
subst 6467 6462 6435 6572 6574
+ 6459 1
+ 6448 6559
= 6576 6577
+ 6499 1
+ 6427 8
= 6579 6580
all 6581
spec 23 64 983
spec 6582 6445 6583
spec 6578 5 6584
subst 6461 6463 6436 6575 6585
= 6440 42
= 6439 1
+ 6428 17
+ 64 6589
+ 51 112
* 6590 6591
+ 6452 112
+ 6448 6593
* 6594 5936
= 6595 1
+ 64 6426
+ 6597 6444
+ 6448 6450
+ 6599 1
+ 6448 6473
= 6600 6601
spec 6582 6426 6583
spec 6602 6444 6603
* 64 6591
* 6589 6591
+ 6605 6606
* 6448 5936
* 6593 5936
+ 6608 6609
= 6610 1
+ 6597 6606
+ 6599 6609
= 6613 6600
= 6609 1
+ 6428 6430
+ 6616 6431
+ 6452 6454
+ 6618 1
+ 6452 6487
= 6619 6620
spec 6551 6430 6552
spec 6621 6431 6622
* 6428 6591
* 17 6591
+ 6624 6625
* 6452 5936
* 112 5936
+ 6627 6628
= 6629 1
+ 6616 6625
+ 6618 6628
= 6632 6619
= 6628 1
+ 5790 6427
* 112 51
+ 6636 6451
= 6637 6505
spec 53 17 983
refl 6635
law 6640
subst 6638 5790 17 6639 6641
* 112 216
+ 6636 238
= 6643 6644
* 127 8
+ 731 2522
= 6646 6647
all 6648
spec 74 17 983
spec 6649 51 6650
spec 6645 112 6651
subst 6634 6635 6431 6642 6652
refl 6631
law 6654
subst 6633 6625 6431 6653 6655
+ 1 6628
= 6629 6657
= 6627 1
* 6428 51
* 6428 112
+ 6660 6661
* 6452 51
* 6452 127
+ 6663 6664
= 6665 1
+ 6428 6661
+ 6452 6664
= 6668 6480
= 6664 1
* 6427 112
* 1 6671
* 6451 127
* 5 6673
= 6674 59
* 6451 1
* 112 2522
= 6676 6677
* 731 1
* 127 59
= 6679 6680
all 6681
spec 86 17 983
spec 6682 112 6683
spec 6678 112 6684
refl 6672
law 6686
subst 6675 6671 6429 6685 6687
* 6452 1
* 5 6676
= 6689 6690
spec 85 6427 6297
spec 6691 112 6692
subst 6670 6672 6430 6688 6693
refl 6667
law 6695
subst 6669 6661 6430 6694 6696
+ 1 6664
= 6665 6698
spec 53 6428 983
refl 6662
law 6701
subst 6699 6660 6428 6700 6702
subst 6666 6667 6616 6697 6703
* 6452 216
+ 6663 6689
= 6705 6706
* 6546 8
* 6546 5
* 6546 1
+ 6709 6710
= 6708 6711
all 6712
spec 74 6428 983
spec 6713 51 6714
spec 6707 112 6715
subst 6659 6662 6616 6704 6716
refl 6626
law 6718
subst 6658 6624 6616 6717 6719
subst 6630 6631 6617 6656 6720
* 6593 1
+ 6689 238
= 6722 6723
* 6547 1
+ 6710 59
= 6725 6726
all 6727
spec 80 6428 983
spec 6728 17 6729
spec 6724 6591 6730
subst 6615 6626 6617 6721 6731
subst 6615 6617 6444 6623 6732
refl 6612
law 6734
subst 6614 6606 6444 6733 6735
+ 1 6609
= 6610 6737
= 6608 1
* 64 51
* 64 112
+ 6740 6741
* 6448 51
* 6448 127
+ 6743 6744
= 6745 1
+ 64 6741
+ 6448 6744
= 6748 6466
* 6448 1
* 5 70
= 6750 6751
spec 85 5 6297
spec 6752 112 6753
refl 6747
law 6755
subst 6749 6741 6426 6754 6756
+ 1 6744
= 6745 6758
spec 53 64 983
refl 6742
law 6761
subst 6759 6740 64 6760 6762
subst 6746 6747 6597 6757 6763
* 6448 216
+ 6743 6750
= 6765 6766
* 6427 8
* 6427 5
* 6427 1
+ 6769 6770
= 6768 6771
all 6772
spec 74 64 983
spec 6773 51 6774
spec 6767 112 6775
subst 6739 6742 6597 6764 6776
refl 6607
law 6778
subst 6738 6605 6597 6777 6779
subst 6611 6612 6598 6736 6780
* 6594 1
+ 6750 6722
= 6782 6783
* 6499 1
+ 6770 59
= 6785 6786
all 6787
spec 80 64 983
spec 6788 6589 6789
spec 6784 6591 6790
subst 6596 6607 6598 6781 6791
subst 6596 6598 6446 6604 6792
* 6590 283
* 6594 561
= 6795 6782
= 561 1
+ 112 51
spec 6193 51 6194
= 1 5968
= 5968 1
+ 112 0
s 6802
= 5975 193
add0 112
law 6805
refl 6803
law 6807
subst 6804 6802 112 6806 6808
addS 112 0
law 6810
subst 6801 6803 283 6809 6811
refl 6798
law 6813
subst 6800 6798 283 6812 6814
subst 6797 6798 6591 6799 6815
refl 6794
law 6817
subst 6796 283 6591 6816 6818
* 1 561
= 6439 6820
= 6438 1
+ 64 6428
+ 6823 17
+ 6448 6452
+ 6825 1
+ 6448 6480
= 6826 6827
spec 6582 6428 6583
spec 6828 17 6829
= 6438 3480
= 6437 1
* 1 6490
* 5 25
+ 6448 59
= 6834 6835
spec 73 5 5841
spec 6836 6427 6837
= 6437 59
= 722 1
= 722 42
= 2522 6292
spec 66 112 983
spec 6842 17 6843
refl 445
law 6845
subst 6841 348 6427 6844 6846
subst 6840 6499 6490 6508 6847
refl 448
law 6849
subst 6839 445 6490 6848 6850
subst 6832 6833 6823 6838 6851
refl 449
law 6853
subst 6831 448 6823 6852 6854
subst 6822 6824 6590 6830 6855
refl 450
law 6857
subst 6821 449 6590 6856 6858
subst 6588 6794 6592 6819 6859
subst 6588 6592 6446 6793 6860
refl 451
law 6862
subst 6587 450 6446 6861 6863
subst 6442 6447 6436 6586 6864
subst 6441 451 6436 6865 6863
+ 6430 6490
+ 6428 6867
+ 6426 6868
+ 64 6869
+ 17 6870
+ 17 6451
+ 6454 6872
+ 6452 6873
+ 6450 6874
+ 6448 6875
+ 112 6876
= 6877 1
+ 17 6869
+ 64 6879
+ 112 6875
+ 6448 6881
= 6882 6466
= 6881 1
+ 17 6868
+ 6426 6885
+ 112 6874
+ 6450 6887
= 6888 6473
= 6887 1
+ 17 6867
+ 6428 6891
+ 112 6873
+ 6452 6893
= 6894 6480
= 6893 1
+ 6430 6491
+ 112 6872
+ 6454 6898
= 6899 6487
refl 6897
law 6901
subst 6900 6491 6432 6498 6902
+ 112 6487
+ 6454 113
= 6904 6905
spec 6495 6430 6496
spec 6906 6490 6907
subst 6896 6897 6433 6903 6908
refl 6892
law 6910
subst 6895 6891 6433 6909 6911
+ 112 6480
+ 6452 113
= 6913 6914
spec 6495 6428 6496
spec 6915 6867 6916
subst 6890 6892 6434 6912 6917
refl 6886
law 6919
subst 6889 6885 6434 6918 6920
+ 112 6473
+ 6450 113
= 6922 6923
spec 6495 6426 6496
spec 6924 6868 6925
subst 6884 6886 6435 6921 6926
refl 6880
law 6928
subst 6883 6879 6435 6927 6929
+ 112 6466
+ 6448 113
= 6931 6932
spec 6495 64 6496
spec 6933 6869 6934
subst 6878 6880 6436 6930 6935
= 6423 113
= 6422 1
+ 1 3053
+ 51 6939
* 6940 6490
* 5 127
+ 5 6942
+ 51 6943
* 6944 6872
= 6945 1
+ 6426 6616
+ 64 6947
+ 6490 6948
+ 6450 6618
+ 6448 6950
+ 6872 6951
= 6952 1
+ 6430 6427
+ 6428 6954
+ 6426 6955
+ 64 6956
+ 5 6957
+ 6454 6451
+ 6452 6959
+ 6450 6960
+ 6448 6961
+ 17 6962
= 6963 1
+ 5 6956
+ 64 6965
+ 17 6961
+ 6448 6967
= 6968 6466
= 6967 1
+ 5 6955
+ 6426 6971
+ 17 6960
+ 6450 6973
= 6974 6473
= 6973 1
+ 5 6954
+ 6428 6977
+ 17 6959
+ 6452 6979
= 6980 6480
+ 17 6487
+ 6454 25
= 6982 6983
spec 6046 6430 6047
spec 6984 6427 6985
refl 6978
law 6987
subst 6981 6977 6867 6986 6988
+ 17 6480
+ 6452 25
= 6990 6991
spec 6046 6428 6047
spec 6992 6954 6993
subst 6976 6978 6868 6989 6994
refl 6972
law 6996
subst 6975 6971 6868 6995 6997
+ 17 6473
+ 6450 25
= 6999 7000
spec 6046 6426 6047
spec 7001 6955 7002
subst 6970 6972 6869 6998 7003
refl 6966
law 7005
subst 6969 6965 6869 7004 7006
+ 17 6466
+ 6448 25
= 7008 7009
spec 6046 64 6047
spec 7010 6956 7011
subst 6964 6966 6870 7007 7012
+ 6427 6948
+ 5 7014
+ 6451 6951
+ 17 7016
= 7017 25
= 7016 1
+ 6427 6947
+ 64 7020
+ 6451 6950
+ 6448 7022
= 7023 6466
= 7022 1
+ 6427 6616
+ 6426 7026
+ 6451 6618
+ 6450 7028
= 7029 6473
= 7028 1
+ 6427 6430
+ 6428 7032
+ 6451 6454
+ 6452 7034
= 7035 6480
spec 6506 6430 6507
refl 7033
law 7038
subst 7036 7032 6954 7037 7039
+ 6451 6480
+ 6452 6504
= 7041 7042
+ 5616 8
+ 5616 1
+ 5 7045
= 7044 7046
all 7047
spec 34 6427 983
spec 7048 6428 7049
spec 7043 6430 7050
subst 7031 7033 6955 7040 7051
refl 7027
law 7053
subst 7030 7026 6955 7052 7054
+ 6451 6473
+ 6450 6504
= 7056 7057
spec 7048 6426 7049
spec 7058 6616 7059
subst 7025 7027 6956 7055 7060
refl 7021
law 7062
subst 7024 7020 6956 7061 7063
+ 6451 6466
+ 6448 6504
= 7065 7066
spec 7048 64 7049
spec 7067 6947 7068
subst 7019 7021 6957 7064 7069
refl 7015
law 7071
subst 7018 7014 6957 7070 7072
+ 6872 1
+ 17 6504
= 7074 7075
spec 5693 6427 5694
spec 7076 6948 7077
subst 6953 7015 6958 7073 7078
subst 6953 6958 6870 7013 7079
* 51 6490
* 6939 6490
+ 7081 7082
* 51 6872
* 6943 6872
+ 7084 7085
= 7086 1
+ 6490 7082
+ 6872 7085
= 7089 7074
= 7085 1
+ 6426 6430
+ 6823 7092
+ 6450 6454
+ 6825 7094
= 7095 1
+ 6428 7092
+ 64 7097
+ 6452 7094
+ 6448 7099
= 7100 6466
+ 6452 6473
+ 6450 6480
= 7102 7103
+ 6546 1
+ 5 7105
= 6549 7106
all 7107
spec 34 6428 983
spec 7108 6426 7109
spec 7104 6430 7110
refl 7098
law 7112
subst 7101 7097 6947 7111 7113
spec 6828 7092 6829
subst 7096 7098 6948 7114 7115
* 3053 6490
+ 6833 7117
* 5 6872
* 6942 6872
+ 7119 7120
= 7121 1
+ 6823 7117
+ 6825 7120
= 7124 6826
= 7120 1
* 3053 5
* 3053 6427
+ 7127 7128
* 6942 17
* 6942 6451
+ 7130 7131
= 7132 1
+ 6426 7128
+ 6450 7131
= 7135 6473
= 7131 1
* 112 6427
* 1 7138
* 127 6451
* 5 7140
= 7141 59
= 7140 1
* 348 112
* 721 127
= 7145 6292
refl 7144
law 7147
subst 7146 348 6427 6844 7148
= 1 7145
* 721 1
* 127 238
= 7151 7152
all 6312
spec 86 112 983
spec 7154 17 7155
spec 7153 112 7156
subst 7150 7144 7138 7157 7148
subst 7143 7144 6671 7149 7158
subst 7143 6671 6429 6685 7159
refl 7139
law 7161
subst 7142 7138 6429 7160 7162
* 6942 1
* 5 2522
= 7164 7165
spec 85 112 6297
spec 7166 6427 7167
subst 7137 7139 6430 7163 7168
refl 7134
law 7170
subst 7136 7128 6430 7169 7171
+ 1 7131
= 7132 7173
= 7130 1
* 1 148
* 5 146
= 7177 59
spec 6842 5 6843
refl 7176
law 7180
subst 7178 148 6425 7179 7181
spec 7166 5 7167
subst 7175 7176 6426 7182 7183
refl 7129
law 7185
subst 7174 7127 6426 7184 7186
subst 7133 7134 7092 7172 7187
* 6942 25
+ 7130 7164
= 7189 7190
* 17 364
* 7192 8
* 7192 5
* 7192 1
+ 7194 7195
= 7193 7196
all 7197
spec 74 3053 983
spec 7198 5 7199
spec 7191 6427 7200
subst 7126 7129 7092 7188 7201
refl 7123
law 7203
subst 7125 7117 7092 7202 7204
+ 1 7120
= 7121 7206
refl 7118
law 7208
subst 7207 6833 6823 6838 7209
subst 7122 7123 7093 7205 7210
* 6943 1
+ 59 7164
= 7212 7213
spec 79 3053 5867
spec 7214 6490 7215
subst 7091 7118 7093 7211 7216
subst 7091 7093 6948 7116 7217
refl 7088
law 7219
subst 7090 7082 6948 7218 7220
+ 1 7085
= 7086 7222
= 7084 1
* 51 6427
+ 6263 7225
* 51 6451
+ 5309 7227
= 7228 1
+ 5 7225
+ 17 7227
= 7231 25
spec 56 6427 983
refl 7230
law 7234
subst 7232 7225 6427 7233 7235
+ 1 7227
= 7228 7237
spec 56 5 983
refl 7226
law 7240
subst 7238 6263 5 7239 7241
subst 7229 7230 6490 7236 7242
* 51 25
+ 5309 55
= 7244 7245
* 51 8
+ 6263 55
= 7247 7248
all 7249
spec 74 51 983
spec 7250 5 7251
spec 7246 6427 7252
subst 7224 7226 6490 7243 7253
refl 7083
law 7255
subst 7223 7081 6490 7254 7256
subst 7087 7088 6949 7221 7257
* 6944 1
+ 55 7212
= 7259 7260
spec 5959 6939 5960
spec 7261 6490 7262
subst 6946 7083 6949 7258 7263
subst 6946 6949 6870 7080 7264
* 6940 445
* 6944 722
= 7267 7259
refl 7266
law 7269
subst 7268 445 6490 6848 7270
* 1 722
= 6422 7272
= 666 1
+ 6939 51
+ 6943 51
= 7276 1
+ 51 3053
+ 1 7278
+ 5 216
+ 51 8
= 7280 7281
spec 34 1 983
spec 33 51 7283
spec 7282 3053 7284
+ 3053 51
+ 1 7286
+ 6942 51
+ 5 7288
= 7289 8
+ 6942 1
+ 1 6942
= 7291 7292
spec 15 3053 983
spec 7293 51 7294
refl 7287
law 7296
subst 7290 7286 7278 7295 7297
+ 6943 1
+ 5 7291
= 7299 7300
spec 22 3053 5736
spec 7301 51 7302
subst 7277 7287 7279 7298 7303
subst 7277 7279 6940 7285 7304
s 6939
= 1 7276
+ 6939 0
s 7308
+ 6943 0
s 7310
= 7311 193
add0 6939
law 7313
refl 7309
law 7315
subst 7312 7308 6939 7314 7316
addS 6939 0
law 7318
subst 7277 7309 7306 7317 7319
refl 7275
law 7321
subst 7307 7275 7306 7320 7322
= 666 193
= 568 1
* 6591 1
* 5936 5
= 7327 1
+ 55 238
+ 6263 731
= 7330 1
+ 1 238
+ 5 731
= 7333 8
spec 6842 1 6843
refl 7332
law 7336
subst 7334 238 3053 7335 7337
+ 1 731
= 7330 7339
refl 7329
law 7341
subst 7340 55 1 6357 7342
subst 7331 7332 6939 7338 7343
* 5936 1
+ 55 2522
= 7345 7346
spec 5959 112 5960
spec 7347 1 7348
subst 7328 7329 6939 7344 7349
= 568 64
refl 288
law 7352
subst 7351 283 6591 6816 7353
subst 7325 7326 6939 7350 7354
refl 444
law 7356
subst 7324 288 6939 7355 7357
subst 7274 7306 7275 7323 7358
subst 7274 7275 6940 7305 7359
refl 446
law 7361
subst 7273 444 6940 7360 7362
subst 6938 7266 6941 7271 7363
subst 6938 6941 6870 7265 7364
refl 447
law 7366
subst 6937 446 6870 7365 7367
subst 6424 6871 6436 6936 7368
subst 6424 6436 451 6866 7369
gen 7370
gen 7371
gen 7372
gen 7373
mp 456 6421 7374
intro 7375
imp 423 5139
all 7377
imp 7378 89
all 7379
imp 7380 89
imp 204 7381
all 7382
spec 7382 1 983
spec 92 1 983
mp 92 7384 7385
intro 7386
imp 287 5139
all 7388
imp 7389 89
all 7390
imp 7391 89
imp 379 7392
imp 7382 7393
all 7394
= 7 0
imp 7396 89
all 7397
imp 7398 89
imp 7399 434
all 7400
imp 7401 89
all 7402
imp 7403 89
imp 97 7404
ind 7382
s 2897
* 7407 1
* 303 0
s 7409
= 7408 7410
imp 7411 89
all 7412
imp 7413 89
imp 7399 7414
all 7415
spec 7402 0 983
spec 181 1 983
imp 97 186
imp 3730 7419
= 665 17
imp 7421 89
all 7422
imp 7423 89
imp 108 3052
imp 7424 7425
all 7426
spec 125 193 983
spec 7427 0 7428
spec 7420 1 7429
mp 7399 7430 983
spec 97 1 983
mp 97 7431 7432
mp 180 7418 7433
intro 7434
dne 7435
intro 7436
gen 7437
mp 7416 7417 7438
intro 7439
intro 7440
mp 7405 7406 7441
spec 4340 5 4341
mp 102 7443 4343
mp 379 7444 983
mp 204 983 7445
= 7 561
imp 7447 89
all 7448
imp 7449 89
* 3874 17
s 7451
= 5149 7452
imp 7453 89
all 7454
imp 7455 89
imp 7450 7456
all 7457
imp 7458 89
all 7459
imp 7460 89
* 384 5
= 7462 5352
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
= 113 112
imp 7469 89
all 7470
imp 7471 89
* 514 5
= 7473 5363
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 5131 7480
imp 5298 7481
imp 3872 7482
imp 2818 7483
imp 2888 3922
imp 229 7485
all 7486
* 685 5
s 5395
= 7488 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 379 7496
imp 4007 7497
imp 7487 7498
imp 3918 7499
all 7500
= 216 519
imp 7502 89
all 7503
imp 7504 89
= 59 690
imp 7506 89
all 7507
imp 7508 89
imp 363 7509
imp 229 7510
all 7511
* 3160 5
* 4099 1
s 7514
= 7513 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 379 7522
imp 375 7523
imp 7512 7524
imp 7505 7525
all 7526
all 7527
spec 400 112 983
spec 7528 17 7529
spec 7501 17 7530
spec 7484 5 7531
mp 359 7532 983
mp 371 7533 983
spec 92 17 983
mp 7472 7534 7535
mp 756 7536 983
= 7 563
imp 7538 89
all 7539
imp 7540 89
* 953 17
s 7542
= 5529 7543
imp 7544 89
all 7545
imp 7546 89
imp 7541 7547
all 7548
imp 7549 89
all 7550
imp 7551 89
= 7 936
imp 7553 89
all 7554
imp 7555 89
* 4168 1
* 1005 17
s 7558
= 7557 7559
imp 7560 89
all 7561
imp 7562 89
imp 7556 7563
all 7564
imp 7565 89
all 7566
imp 7567 89
* 127 7543
+ 7569 17
* 953 7570
s 7571
= 5529 7572
imp 7573 89
all 7574
imp 7575 89
imp 7541 7576
all 7577
* 17 5352
+ 7579 1
spec 7566 7580 983
* 3160 1
= 7582 5
imp 7583 89
all 7584
imp 7585 89
s 5606
* 5198 7587
* 112 7587
+ 7589 5
* 3874 7590
s 7591
= 1 7572
* 953 1
s 7594
* 127 7595
+ 7596 1
* 953 7597
s 7598
* 5503 7595
= 7599 7600
* 1005 1
s 7602
* 5 7603
+ 7604 1
* 1005 7605
s 7606
* 1005 5
s 7608
* 7609 7603
= 7607 7610
all 7611
spec 411 3874 983
spec 7612 112 7613
spec 7601 5 7614
refl 7592
law 7616
subst 7593 7592 7588 7615 7617
= 1 127
imp 7619 89
* 5503 7543
= 5529 7621
imp 7622 89
all 7623
imp 7624 89
* 1005 364
s 7626
= 7582 7627
imp 7628 89
all 7629
imp 7630 89
* 7627 5
= 7582 7632
imp 7633 89
all 7634
imp 7635 89
imp 7631 7636
= 5455 17
imp 7638 89
all 7639
imp 7640 89
= 5455 69
imp 7642 89
all 7643
imp 7644 89
imp 7641 7645
all 7646
* 193 512
s 7648
spec 249 7649 983
spec 7647 5198 7650
spec 7637 7587 7651
= 7557 7627
imp 7653 89
all 7654
imp 7655 89
imp 2557 7656
spec 7657 1 983
spec 209 127 5083
spec 252 1 983
spec 251 127 7660
mp 7541 7661 983
mp 3200 7659 7662
mp 7620 7663 983
mp 730 7658 7664
mp 5533 7652 7665
mp 7625 983 7666
intro 7667
* 1005 112
s 7669
* 7627 7670
= 7557 7671
imp 7672 89
all 7673
imp 7674 89
subst 2780 1 127 983 2789
* 936 690
s 7677
* 7678 1
= 7679 5
imp 7680 89
all 7681
imp 7682 89
* 7587 5198
= 1 7621
* 5503 1
* 1 5503
= 7686 7687
spec 66 5198 983
spec 7688 7587 7689
refl 7588
law 7691
subst 7685 7588 7684 7690 7692
* 563 519
s 7694
* 7695 1
= 7696 7543
imp 7697 89
all 7698
imp 7699 89
= 7679 7670
imp 7701 89
all 7702
imp 7703 89
* 7670 5
= 7679 7705
imp 7706 89
all 7707
imp 7708 89
imp 7704 7709
* 988 789
s 7711
* 7712 1
= 7713 17
imp 7714 89
all 7715
imp 7716 89
= 7713 69
imp 7718 89
all 7719
imp 7720 89
imp 7717 7721
all 7722
* 561 512
s 7724
spec 249 7725 983
spec 7723 7587 7726
spec 7710 5198 7727
* 7725 17
= 7729 7587
spec 7698 17 983
mp 7730 7731 983
intro 7732
mp 7700 7728 7733
subst 7683 7684 7588 7693 7734
subst 7675 127 1 7676 7735
mp 7625 983 7736
intro 7737
mp 7620 7668 7738
intro 7739
dne 7740
subst 7586 7588 7592 7618 7741
intro 7742
gen 7743
mp 7578 7581 7744
intro 7745
mp 7568 983 7746
intro 7747
gen 7748
mp 7465 983 7749
intro 7750
dne 7751
mp 7552 983 7752
intro 7753
gen 7754
mp 7468 7537 7755
intro 7756
dne 7757
mp 7461 983 7758
intro 7759
gen 7760
mp 7380 7446 7761
intro 7762
dne 7763
intro 7764
intro 7765
gen 7766
mp 7395 7442 7767
mp 7383 7387 7768
intro 7769
intro 7770
gen 7771
gen 7772
mp 443 7376 7773
intro 7774
s 148
* 17 7776
+ 7777 5
* 112 7778
s 7779
= 7780 1
* 5 856
* 1 7782
* 1 17
+ 7784 6448
+ 7783 7785
+ 51 7786
s 348
* 7788 7776
= 1 7789
= 7789 1
+ 51 6448
+ 51 7784
* 7792 7793
+ 51 6427
+ 51 6425
* 7795 7796
= 7797 1
+ 7783 6448
+ 7793 7799
* 5 6429
+ 7801 6427
+ 7796 7802
= 7803 1
+ 7784 7799
+ 51 7805
+ 6425 7802
+ 51 7807
= 7808 216
+ 7801 1
+ 6425 7810
+ 6425 1
+ 7801 7812
= 7811 7813
+ 6449 8
+ 6449 1
+ 5 7816
= 7815 7817
all 7818
spec 34 7784 983
spec 7819 7783 7820
spec 7814 6448 7821
refl 7806
law 7823
subst 7809 7805 7786 7822 7824
+ 7796 1
+ 51 7812
= 7826 7827
+ 5955 1
= 7829 7281
all 7830
spec 23 51 983
spec 7831 7784 7832
spec 7828 7799 7833
subst 7804 7806 7787 7825 7834
* 51 7793
* 6448 7793
+ 7836 7837
* 51 7796
* 6427 7796
+ 7839 7840
= 7841 1
+ 7793 7837
+ 7796 7840
= 7844 7826
= 7840 1
+ 6448 7783
+ 6427 1
+ 1 6427
= 7848 7849
spec 15 6448 983
spec 7850 7783 7851
* 6448 7784
+ 6743 7853
* 6427 51
* 6427 6425
+ 7855 7856
= 7857 1
+ 6448 7853
+ 6427 7856
= 7860 7848
= 7856 1
* 1 856
* 5 7863
* 5 1511
* 17 7865
= 7866 1
* 64 856
spec 6752 856 6753
* 59 856
* 69 1511
* 1 1511
= 7871 7872
= 70 7784
spec 66 5 983
spec 7874 1 7875
refl 7870
law 7877
subst 7873 59 64 7876 7878
= 1 7871
* 148 1
* 112 59
= 7881 7882
all 7883
spec 86 5 983
spec 7884 1 7885
spec 84 856 7886
subst 7880 7870 7864 7887 7878
subst 7867 7870 7868 7879 7888
subst 7867 7868 7783 7869 7889
* 17 7784
* 5 7891
* 112 6425
* 17 7893
= 7894 70
= 7893 1
* 7784 17
* 6425 1
* 5 238
= 7898 7899
spec 85 17 6297
spec 7900 17 7901
* 70 17
* 148 112
= 7904 3053
= 238 3053
spec 66 17 983
spec 7906 1 7907
refl 7903
law 7909
subst 7905 70 7784 7908 7910
= 1 7904
spec 6682 1 6683
spec 7883 17 7913
subst 7912 7903 7891 7914 7910
subst 7896 7903 7897 7911 7915
subst 7896 7897 7863 7902 7916
refl 7892
law 7918
subst 7895 7891 7863 7917 7919
* 17 238
= 6770 7921
spec 7884 17 7885
spec 7922 7784 7923
subst 7862 7892 7864 7920 7924
subst 7862 7864 7783 7890 7925
refl 7859
law 7927
subst 7861 7853 7783 7926 7928
+ 1 7856
= 7857 7930
spec 53 6448 983
refl 7854
law 7933
subst 7931 6743 6448 7932 7934
subst 7858 7859 7847 7929 7935
* 6427 216
+ 7855 6770
= 7937 7938
* 6451 8
* 6451 5
+ 7941 6676
= 7940 7942
all 7943
spec 74 6448 983
spec 7944 51 7945
spec 7939 7784 7946
subst 7846 7854 7847 7936 7947
subst 7846 7847 7799 7852 7948
refl 7843
law 7950
subst 7845 7837 7799 7949 7951
+ 1 7840
= 7841 7953
= 7839 1
* 51 51
* 51 7784
+ 7956 7957
* 51 6425
+ 7956 7959
= 7960 1
+ 51 7957
+ 51 7959
= 7963 216
spec 56 7784 983
refl 7962
law 7966
subst 7964 7957 7784 7965 7967
+ 1 7959
= 7960 7969
spec 56 51 983
refl 7958
law 7972
subst 7970 7956 51 7971 7973
subst 7961 7962 7793 7968 7974
* 51 216
+ 7956 55
= 7976 7977
spec 7250 51 7251
spec 7978 7784 7979
subst 7955 7958 7793 7975 7980
refl 7838
law 7982
subst 7954 7836 7793 7981 7983
subst 7842 7843 7800 7952 7984
* 7795 1
+ 55 6770
= 7986 7987
spec 5959 6448 5960
spec 7988 7793 7989
subst 7798 7838 7800 7985 7990
subst 7798 7800 7787 7835 7991
* 7792 402
* 7795 7776
= 7994 7986
= 7776 1
+ 7784 51
+ 1 6425
= 7812 7998
spec 15 7784 983
spec 7999 51 8000
s 7784
+ 6425 51
= 1 8003
= 8003 1
+ 7784 0
s 8006
+ 6425 0
s 8008
= 8009 193
add0 7784
law 8011
refl 8007
law 8013
subst 8010 8006 7784 8012 8014
addS 7784 0
law 8016
subst 8005 8007 8002 8015 8017
refl 7997
law 8019
subst 8004 7997 8002 8018 8020
= 7776 193
refl 402
law 8023
subst 8022 70 7784 7908 8024
subst 7996 8002 7997 8021 8025
subst 7996 7997 7793 8001 8026
refl 7993
law 8028
subst 7995 402 7793 8027 8029
* 1 7776
= 7789 8031
= 7788 1
+ 6448 51
spec 7850 51 7851
s 6448
+ 6427 51
= 1 8037
= 8037 1
+ 6448 0
s 8040
+ 6427 0
s 8042
= 8043 193
add0 6448
law 8045
refl 8041
law 8047
subst 8044 8040 6448 8046 8048
addS 6448 0
law 8050
subst 8039 8041 8036 8049 8051
refl 8034
law 8053
subst 8038 8034 8036 8052 8054
= 7788 193
spec 7906 5 7907
refl 407
law 8058
subst 8056 69 6448 8057 8059
subst 8033 8036 8034 8055 8060
subst 8033 8034 7792 8035 8061
refl 408
law 8063
subst 8032 407 7792 8062 8064
subst 7791 7993 7794 8030 8065
subst 7791 7794 7787 7992 8066
subst 7790 408 7787 8067 8064
+ 7786 51
+ 6425 6427
+ 7801 8070
+ 8071 51
= 8072 1
+ 51 7785
+ 7783 8074
+ 7801 216
+ 51 7810
= 8076 8077
* 17 6453
+ 8079 8
+ 8079 1
+ 5 8081
= 8080 8082
all 8083
spec 34 7783 983
spec 8084 51 8085
spec 8078 7785 8086
+ 7785 51
+ 7783 8088
+ 8070 51
+ 7801 8090
= 8091 7810
= 8090 1
+ 7784 7792
+ 6425 216
= 8095 7827
spec 7819 51 7820
spec 8096 6448 8097
+ 7784 8034
+ 6425 8037
= 8100 7812
refl 8099
law 8102
subst 8101 8034 7792 8035 8103
+ 8070 1
+ 6425 7848
= 8105 8106
+ 6449 5
+ 8108 1
= 8109 7815
all 8110
spec 23 7784 983
spec 8111 6448 8112
spec 8107 51 8113
subst 8093 8099 8094 8104 8114
subst 8093 8094 8074 8098 8115
refl 8089
law 8117
subst 8092 8088 8074 8116 8118
+ 8071 1
+ 7801 8105
= 8120 8121
+ 8079 5
+ 8123 1
= 8124 8080
all 8125
spec 23 7783 983
spec 8126 7785 8127
spec 8122 51 8128
subst 8073 8089 8075 8119 8129
subst 8073 8075 7787 8087 8130
s 7786
= 1 8072
+ 7786 0
s 8134
+ 8071 0
s 8136
= 8137 193
add0 7786
law 8139
refl 8135
law 8141
subst 8138 8134 7786 8140 8142
addS 7786 0
law 8144
subst 8073 8135 8132 8143 8145
refl 8069
law 8147
subst 8133 8069 8132 8146 8148
= 7780 193
= 7779 1
* 1 6448
+ 8152 5
+ 1 8153
* 17 8154
* 5 6427
+ 8156 17
+ 5 8157
* 112 8158
= 8159 1
* 17 8153
+ 70 8161
* 112 8157
+ 148 8163
= 8164 1
+ 7784 8161
+ 6425 8163
= 8167 7812
= 8163 1
* 17 8152
+ 8170 69
* 112 8156
+ 8172 348
= 8173 1
+ 7783 69
+ 7801 348
= 8176 7810
refl 8175
law 8178
subst 8177 69 6448 8057 8179
+ 1 348
= 8173 8181
= 8172 1
* 17 6448
* 1 8184
* 5 7138
= 8186 59
= 7138 1
* 6448 17
spec 7922 17 7923
* 69 17
= 7144 3053
refl 8191
law 8193
subst 8192 69 6448 8057 8194
= 1 7144
* 348 1
* 112 70
= 8197 8198
spec 6682 5 6683
spec 8199 17 8200
subst 8196 8191 8184 8201 8194
subst 8188 8191 8189 8195 8202
subst 8188 8189 7782 8190 8203
refl 8185
law 8205
subst 8187 8184 7782 8204 8206
* 7784 6448
spec 7900 6448 7901
* 70 6448
* 148 6427
= 8211 6428
refl 8210
law 8213
subst 8212 70 7784 7908 8214
= 1 8211
spec 7883 6448 7913
subst 8216 8210 8170 8217 8214
subst 8183 8210 8208 8215 8218
subst 8183 8208 8185 8209 8219
subst 8183 8185 7783 8207 8220
refl 8171
law 8222
subst 8182 8170 7783 8221 8223
subst 8174 8175 7799 8180 8224
+ 8156 1
* 112 8226
+ 8172 238
= 8227 8228
spec 6649 8152 6650
spec 8229 5 8230
subst 8169 8171 7799 8225 8231
refl 8166
law 8233
subst 8168 8161 7799 8232 8234
+ 1 8163
= 8164 8236
refl 8162
law 8238
subst 8237 70 7784 7908 8239
subst 8165 8166 7805 8235 8240
spec 6649 1 6650
spec 5803 8153 8242
subst 8160 8162 7805 8241 8243
subst 8160 7805 7786 7822 8244
= 7779 238
= 7778 1
+ 8153 1
+ 8157 5
= 8249 1
+ 8152 13
+ 8156 8
+ 5 8226
= 8252 8253
* 17 6451
+ 8255 8
+ 8255 1
+ 5 8257
= 8256 8258
all 8259
spec 34 8152 983
spec 8260 1 8261
spec 8254 5 8262
+ 8152 8
+ 8156 18
= 8265 8226
refl 8264
law 8267
subst 8266 8 13 6004 8268
+ 8157 1
+ 8156 25
= 8270 8271
+ 8255 5
+ 8273 1
= 8274 8256
all 8275
spec 23 8152 983
spec 8276 5 8277
spec 8272 1 8278
subst 8250 8264 8251 8269 8279
subst 8250 8251 8154 8263 8280
= 7778 13
= 7777 1
* 5 7793
* 17 7796
= 8285 1
+ 5 8152
spec 5109 8152 5110
* 5 7784
+ 5787 8289
* 17 6425
+ 5790 8291
= 8292 1
+ 5 8289
+ 17 8291
= 8295 25
= 8291 1
* 64 17
spec 6752 17 6753
* 59 17
* 69 112
= 8301 3053
refl 8300
law 8303
subst 8302 59 64 7876 8304
= 1 8301
spec 84 17 7886
subst 8306 8300 8289 8307 8304
subst 8297 8300 8298 8305 8308
subst 8297 8298 8152 8299 8309
refl 8294
law 8311
subst 8296 8289 8152 8310 8312
+ 1 8291
= 8292 8314
refl 8290
law 8316
subst 8315 5787 5 5813 8317
subst 8293 8294 8287 8313 8318
spec 5820 7784 5821
subst 8286 8290 8287 8319 8320
subst 8286 8287 8153 8288 8321
= 7777 70
refl 403
law 8324
subst 8323 402 7793 8027 8325
subst 8283 8284 8153 8322 8326
refl 404
law 8328
subst 8282 403 8153 8327 8329
subst 8247 8248 8154 8281 8330
refl 405
law 8332
subst 8246 404 8154 8331 8333
subst 8151 8155 7786 8245 8334
refl 406
law 8336
subst 8150 405 7786 8335 8337
subst 7781 8132 8069 8149 8338
subst 7781 8069 7787 8131 8339
subst 7781 7787 408 8068 8340
gen 8341
gen 8342
gen 8343
mp 412 7775 8344
intro 8345
* 3547 5
* 7725 1
s 8348
= 8347 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
= 58 364
imp 8357 89
all 8358
spec 3871 193 983
spec 220 1 983
mp 220 8360 8361
= 113 127
imp 8363 89
all 8364
imp 8365 89
imp 635 186
imp 2521 8367
spec 7427 17 7428
spec 8368 112 8369
+ 193 5
= 8371 17
spec 421 5 983
+ 6 17
= 8374 1
+ 51 13
+ 168 5
= 1 8377
= 8377 1
+ 51 17
+ 8380 5
= 8381 1
+ 51 18
= 8383 216
refl 7281
law 8385
subst 8384 8 13 6004 8386
+ 8380 1
+ 51 25
= 8388 8389
spec 7831 5 7832
spec 8390 1 8391
subst 8382 7281 8376 8387 8392
= 8377 13
= 168 1
+ 5 51
spec 5109 51 5110
+ 17 51
= 1 8398
= 8398 1
+ 5 0
s 8401
+ 17 0
s 8403
= 8404 193
add0 5
law 8406
refl 8402
law 8408
subst 8405 8401 5 8407 8409
addS 5 0
law 8411
subst 8400 8402 6 8410 8412
refl 8396
law 8414
subst 8399 8396 6 8413 8415
subst 8395 8396 5955 8397 8416
refl 7
law 8418
subst 8394 6 5955 8417 8419
subst 8379 7829 8376 8393 8420
subst 8378 7 8376 8421 8419
+ 216 5
spec 7831 1 7832
spec 7830 5 8424
= 8374 42
= 6 1
+ 1 51
spec 15 1 983
spec 14 51 8429
= 1 8396
= 8396 1
+ 1 0
s 8433
= 8402 193
add0 1
law 8436
refl 8434
law 8438
subst 8435 8433 1 8437 8439
addS 1 0
law 8441
subst 8432 8434 193 8440 8442
refl 8428
law 8444
subst 8431 8428 193 8443 8445
subst 8427 8428 216 8430 8446
refl 8371
law 8448
subst 8426 193 216 8447 8449
subst 8375 8423 8376 8425 8450
subst 8375 8376 7 8422 8451
subst 8375 7 17 983 8452
mp 8372 8373 8453
intro 8454
mp 423 8370 8455
mp 8366 8456 983
mp 5131 8362 8457
* 4033 5
s 7696
= 8459 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
* 3547 1
* 3546 3546
* 3546 8469
s 8470
= 8468 8471
imp 8472 89
all 8473
= 216 3546
imp 8475 89
all 8476
imp 8477 89
spec 346 380 983
= 216 568
imp 8480 89
all 8481
imp 8482 89
imp 229 8483
imp 2827 8484
spec 236 168 983
spec 8485 364 8486
mp 2823 8487 5330
mp 3918 8488 983
mp 8478 8479 8489
* 563 690
s 8491
* 8492 5
s 7679
= 8493 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
* 561 17
* 561 4032
* 8502 8503
+ 8504 5
* 4033 8505
= 8506 8460
imp 8507 89
all 8508
imp 8509 89
* 283 3546
* 2923 8511
+ 8512 1
spec 8499 8513 983
* 3547 8513
* 7725 8512
s 8516
= 8515 8517
spec 8508 8512 983
= 8506 1
* 3547 8512
+ 8521 8468
* 4033 8504
+ 8523 8459
= 8524 1
+ 8521 8471
* 4032 4032
* 4032 8527
s 8528
+ 8523 8529
= 8530 1
* 513 8512
s 8532
+ 8521 8533
* 3926 8504
s 8535
+ 8523 8536
= 8537 1
+ 3547 513
* 8539 8512
s 8540
+ 4033 3926
* 8542 8504
s 8543
* 1 8504
s 8545
= 8544 8546
= 1 7695
= 7695 1
+ 283 168
* 8550 512
s 8551
+ 561 283
* 8553 519
s 8554
= 8555 1
+ 3546 513
s 8557
= 1 8542
+ 4033 1
+ 4032 1
s 8561
= 8560 8562
spec 11 3546 983
spec 8563 513 8564
refl 8539
law 8566
subst 8559 8539 8558 8565 8567
= 8555 193
* 8553 1
+ 571 288
= 8570 8571
+ 563 5
* 8573 1
+ 4559 59
= 8574 8575
all 8576
spec 80 283 983
spec 8577 168 8578
spec 8572 512 8579
refl 8552
law 8581
subst 8569 8551 8557 8580 8582
subst 8556 8558 8539 8568 8583
* 1 519
s 8585
= 7695 8586
+ 283 17
s 8588
= 1 8553
addS 283 17
law 8591
refl 8550
law 8593
subst 8590 8550 8589 8592 8594
= 563 193
+ 561 112
= 1 8597
refl 8588
law 8599
subst 8598 8588 127 983 8600
refl 561
law 8602
subst 8596 127 8588 8601 8603
subst 5967 8589 8550 8595 8604
refl 7725
law 8606
subst 8587 561 8550 8605 8607
subst 8549 8552 8539 8584 8608
subst 8548 7725 8539 8609 8607
refl 8541
law 8611
subst 8547 8539 7725 8610 8612
+ 8521 8532
s 8614
+ 8523 8535
s 8616
= 8617 193
= 1 8543
* 8542 1
* 4033 1
* 3926 1
+ 8621 8622
= 8620 8623
+ 8492 5
* 8625 1
* 8492 1
+ 8627 59
= 8626 8628
all 8629
spec 80 3547 983
spec 8630 513 8631
spec 8624 8512 8632
refl 8540
law 8634
subst 8619 8540 8614 8633 8635
refl 8615
law 8637
subst 8618 8614 8540 8636 8638
addS 8521 8532
law 8640
subst 8538 8615 8541 8639 8641
subst 8538 8541 8517 8613 8642
+ 8523 193
= 8530 8644
= 1 8535
= 8535 1
* 168 2923
* 512 8511
* 8648 8649
* 519 8503
* 1 8651
= 8652 8528
* 283 8502
= 1 8654
= 8654 1
* 283 2909
* 283 17
* 561 8658
= 8659 571
refl 8657
law 8661
subst 8660 2909 512 983 8662
+ 8156 6425
+ 6448 8664
+ 5 8665
= 1 8659
= 8659 1
+ 5 6448
* 6591 8669
* 5936 6431
= 8671 1
+ 8669 8664
+ 6431 1
+ 17 7848
= 8674 8675
spec 5693 6448 5694
spec 8676 8664 8677
* 51 8669
* 112 8669
+ 8679 8680
* 51 6431
* 127 6431
+ 8682 8683
= 8684 1
+ 8669 8680
+ 6431 8683
= 8687 8674
= 8683 1
+ 6425 8156
+ 1 6449
= 7816 8691
spec 15 6425 983
spec 8692 8156 8693
* 112 6448
+ 148 8695
* 127 6427
+ 146 8697
= 8698 1
+ 6425 8695
+ 6449 8697
= 8701 7816
= 8697 1
* 5 348
* 17 721
= 8705 70
refl 8704
law 8707
subst 8706 348 6427 6844 8708
* 6425 17
* 6449 1
* 17 2522
= 8711 8712
spec 7884 112 7885
spec 8713 17 8714
* 148 17
* 146 112
= 8717 3053
refl 8716
law 8719
subst 8718 148 6425 7179 8720
= 1 8717
* 146 1
* 127 70
= 8723 8724
spec 7154 5 7155
spec 8725 17 8726
subst 8722 8716 8695 8727 8720
subst 8703 8716 8710 8721 8728
subst 8703 8710 8704 8715 8729
subst 8703 8704 8156 8709 8730
refl 8700
law 8732
subst 8702 8695 8156 8731 8733
+ 1 8697
= 8698 8735
refl 8696
law 8737
subst 8736 148 6425 7179 8738
subst 8699 8700 8690 8734 8739
* 127 25
+ 146 2522
= 8741 8742
* 364 8
+ 2558 5952
= 8744 8745
all 8746
spec 74 112 983
spec 8747 5 8748
spec 8743 6448 8749
subst 8689 8696 8690 8740 8750
subst 8689 8690 8664 8694 8751
refl 8686
law 8753
subst 8688 8680 8664 8752 8754
+ 1 8683
= 8684 8756
= 8682 1
* 51 6448
+ 6263 8759
+ 5309 7225
= 8761 1
+ 5 8759
+ 17 7225
= 8764 25
spec 56 6448 983
refl 8763
law 8767
subst 8765 8759 6448 8766 8768
+ 1 7225
= 8761 8770
refl 8760
law 8772
subst 8771 6263 5 7239 8773
subst 8762 8763 8669 8769 8774
spec 7246 6448 7252
subst 8758 8760 8669 8775 8776
refl 8681
law 8778
subst 8757 8679 8669 8777 8779
subst 8685 8686 8673 8755 8780
spec 7347 8669 7348
subst 8672 8681 8673 8781 8782
subst 8672 8673 8666 8678 8783
* 6591 2909
* 5936 8658
= 8786 7345
= 8658 1
* 8380 5
* 6591 17
= 8790 1
+ 6263 69
+ 5309 348
= 8793 1
+ 5 69
+ 17 348
= 8796 25
refl 8795
law 8798
subst 8797 69 6448 8057 8799
= 8793 8181
refl 8792
law 8802
subst 8801 6263 5 7239 8803
subst 8794 8795 8669 8800 8804
= 7326 7329
spec 5959 17 5960
spec 8806 5 8807
subst 8791 8792 8669 8805 8808
= 8658 7784
= 283 1
spec 3481 51 3482
= 1 6798
= 6798 1
= 6803 193
add0 17
law 8816
refl 8404
law 8818
subst 8815 8403 17 8817 8819
addS 17 0
law 8821
subst 8814 8404 168 8820 8822
refl 8398
law 8824
subst 8813 8398 168 8823 8825
subst 8811 8398 8380 8812 8826
refl 2909
law 8828
subst 8810 168 8380 8827 8829
subst 8788 8789 8669 8809 8830
refl 8785
law 8832
subst 8787 2909 8669 8831 8833
* 1 8658
= 8659 8835
subst 8836 283 6591 6816 8662
subst 8668 8785 8670 8834 8837
subst 8668 8670 8666 8784 8838
subst 8667 8657 8666 8839 8662
+ 5 6425
* 8380 8841
+ 17 6449
* 6591 8843
= 8844 1
+ 6448 8156
+ 8841 8846
+ 6427 8255
+ 8843 8848
= 8849 1
+ 6425 8846
+ 5 8851
+ 6449 8848
+ 17 8853
= 8854 25
= 8853 1
+ 6448 8690
+ 6449 8255
+ 6427 8858
= 8859 7848
refl 8857
law 8861
subst 8860 8690 8664 8694 8862
+ 6449 7848
+ 6427 7816
= 8864 8865
+ 6562 8
+ 6562 1
+ 5 8868
= 8867 8869
all 8870
spec 34 6425 983
spec 8871 6448 8872
spec 8866 8156 8873
subst 8856 8857 8665 8863 8874
refl 8852
law 8876
subst 8855 8851 8665 8875 8877
+ 8843 1
+ 17 7816
= 8879 8880
spec 5693 6425 5694
spec 8881 8846 8882
subst 8850 8852 8666 8878 8883
* 51 8841
* 17 8841
+ 8885 8886
* 51 8843
* 112 8843
+ 8888 8889
= 8890 1
+ 8841 8886
+ 8843 8889
= 8893 8879
= 8889 1
+ 69 8291
* 112 6449
+ 348 8897
= 8898 1
+ 6448 8291
+ 6427 8897
= 8901 7848
= 8897 1
* 6448 112
spec 7922 112 7923
* 348 127
= 8906 6292
refl 8301
law 8908
subst 8907 69 6448 8057 8909
= 1 8906
spec 8199 112 8200
subst 8911 8301 8291 8912 8909
subst 8903 8301 8904 8910 8913
subst 8903 8904 8156 8905 8914
refl 8900
law 8916
subst 8902 8291 8156 8915 8917
+ 1 8897
= 8898 8919
refl 8896
law 8921
subst 8920 69 6448 8057 8922
subst 8899 8900 8846 8918 8923
* 112 25
+ 348 238
= 8925 8926
spec 6649 5 6650
spec 8927 6425 8928
subst 8895 8896 8846 8924 8929
refl 8892
law 8931
subst 8894 8886 8846 8930 8932
+ 1 8889
= 8890 8934
= 8888 1
+ 6263 7959
* 51 6449
+ 5309 8938
= 8939 1
+ 5 7959
+ 17 8938
= 8942 25
spec 56 6425 983
refl 8941
law 8945
subst 8943 7959 6425 8944 8946
+ 1 8938
= 8939 8948
refl 8937
law 8950
subst 8949 6263 5 7239 8951
subst 8940 8941 8841 8947 8952
spec 7246 6425 7252
subst 8936 8937 8841 8953 8954
refl 8887
law 8956
subst 8935 8885 8841 8955 8957
subst 8891 8892 8847 8933 8958
spec 8806 8841 8807
subst 8845 8887 8847 8959 8960
subst 8845 8847 8666 8884 8961
* 8380 2923
* 6591 8502
= 8964 7326
= 8502 1
* 6591 5
* 5936 17
= 8968 1
+ 6263 148
+ 5309 146
= 8971 1
+ 5 148
+ 17 146
= 8974 25
refl 8973
law 8976
subst 8975 148 6425 7179 8977
+ 1 146
= 8971 8979
refl 8970
law 8981
subst 8980 6263 5 7239 8982
subst 8972 8973 8841 8978 8983
spec 7347 5 7348
subst 8969 8970 8841 8984 8985
= 8502 7784
refl 2923
law 8988
subst 8987 283 6591 6816 8989
subst 8966 8967 8841 8986 8990
refl 8963
law 8992
subst 8965 2923 8841 8991 8993
* 1 8502
= 8654 8995
refl 8648
law 8997
subst 8996 168 8380 8827 8998
subst 8656 8963 8842 8994 8999
subst 8656 8842 8666 8962 9000
subst 8656 8666 8657 8840 9001
subst 8656 8657 3546 8663 9002
subst 8655 8648 3546 9003 8998
* 4032 1
= 9005 8528
= 1 8651
= 8651 1
* 512 283
* 9009 3546
* 519 561
* 9011 4032
* 1 4032
= 9012 9013
* 519 1
= 9015 8585
spec 66 512 983
spec 9016 283 9017
refl 9010
law 9019
subst 9014 9009 3546 9018 9020
= 1 9012
* 9011 1
* 519 571
= 9023 9024
* 2628 1
* 690 59
= 9026 9027
all 9028
spec 86 512 983
spec 9029 283 9030
spec 9025 3546 9031
subst 9022 9010 8649 9032 9020
subst 9008 9010 8469 9021 9033
refl 8649
law 9035
subst 9007 8649 8469 9034 9036
refl 8470
law 9038
subst 9006 8469 8649 9037 9039
subst 8653 3546 8648 9004 9040
* 8502 1
* 3926 9042
* 8654 9015
= 9043 9044
* 5412 59
* 568 854
= 9046 9047
all 9048
* 4556 59
* 3140 70
= 9050 9051
all 9052
all 9053
spec 354 168 983
spec 9054 512 9055
spec 9049 2923 9056
spec 9045 8511 9057
subst 8647 8650 8470 9041 9058
refl 8532
law 9060
subst 8646 8532 8470 9059 9061
refl 8526
law 9063
subst 8645 8470 8532 9062 9064
subst 8531 8534 8517 8643 9065
+ 8523 1
= 8524 9067
refl 8522
law 9069
subst 9068 8468 8471 983 9070
subst 8525 8526 8517 9066 9071
+ 8504 1
* 4033 9073
+ 8523 8621
= 9074 9075
* 8492 8
+ 8493 8627
= 9077 9078
all 9079
spec 74 3547 983
spec 9080 8512 9081
spec 9076 1 9082
subst 8520 8522 8517 9072 9083
mp 8518 8519 9084
intro 9085
mp 8510 8514 9086
intro 9087
mp 8501 983 9088
intro 9089
gen 9090
mp 8474 8490 9091
intro 9092
dne 9093
mp 8467 983 9094
intro 9095
gen 9096
mp 8359 8458 9097
intro 9098
dne 9099
mp 8356 983 9100
intro 9101
gen 9102
mp 378 983 9103
intro 9104
dne 9105
intro 9106
intro 9107
intro 9108
intro 9109
gen 9110
gen 9111
gen 9112
gen 9113
mp 401 8346 9114
intro 9115
* 721 69
= 9117 1
* 112 83
* 112 69
* 127 9120
= 9121 1
* 112 6751
* 146 148
= 1 9124
spec 8725 70 8726
refl 350
law 9127
subst 9125 350 9123 9126 9128
= 9121 2522
= 9120 1
* 17 148
= 1 9132
= 9132 1
= 9132 70
refl 6751
law 9136
subst 9135 70 7784 7908 9137
subst 9134 8289 8152 8310 9138
subst 9133 6751 8152 9139 9137
* 17 64
= 8695 1
* 1 69
= 8704 59
refl 9143
law 9145
subst 9144 69 6448 8057 9146
* 7784 5
spec 7900 5 7901
* 70 5
= 8716 7784
refl 9150
law 9152
subst 9151 70 7784 7908 9153
= 1 8716
spec 7883 5 7913
subst 9155 9150 9141 9156 9153
subst 9142 9150 9148 9154 9157
subst 9142 9148 9143 9149 9158
subst 9142 9143 8152 9147 9159
= 9120 238
refl 83
law 9162
subst 9161 59 64 7876 9163
subst 9131 9141 8152 9160 9164
subst 9131 8152 6751 9140 9165
refl 9119
law 9167
subst 9130 83 6751 9166 9168
subst 9122 9123 350 9129 9169
spec 7153 59 7156
subst 9118 9119 350 9170 9171
gen 9172
gen 9173
gen 9174
gen 9175
mp 355 9116 9176
intro 9177
spec 337 1 983
mp 229 9179 983
* 17 856
s 9181
= 2912 9182
imp 9183 89
all 9184
imp 9185 89
s 59
* 6 9187
= 9188 341
spec 9184 9187 983
s 64
* 193 9191
* 1 2115
s 9193
= 9192 9194
subst 4182 5 193 983 4184
s 6
* 6 5
s 9198
* 9197 9199
= 9200 1
+ 2115 9193
+ 2115 9202
+ 2115 9203
+ 1 9204
+ 1 9205
+ 1 9206
+ 51 9207
+ 51 9208
* 193 193
* 193 9210
s 9211
* 6 6
* 6 9213
s 9214
= 1 9215
= 9215 1
+ 9208 51
+ 339 340
+ 339 9219
+ 339 9220
+ 5 9221
+ 5 9222
+ 5 9223
+ 51 9224
+ 9225 51
= 9226 1
+ 9207 51
+ 51 9228
+ 9224 51
+ 51 9230
= 9231 216
= 9230 1
+ 51 9206
+ 1 9234
spec 7282 9206 7284
+ 9206 51
+ 1 9237
+ 9223 51
+ 5 9239
= 9240 8
= 9239 1
+ 51 9205
+ 1 9243
spec 7282 9205 7284
+ 9205 51
+ 1 9246
+ 9222 51
+ 5 9248
= 9249 8
= 9248 1
+ 51 9204
+ 1 9252
spec 7282 9204 7284
+ 9204 51
+ 1 9255
+ 9221 51
+ 5 9257
= 9258 8
= 9257 1
+ 51 9203
+ 2115 9261
+ 339 216
+ 339 1
+ 51 9264
= 9263 9265
+ 856 8
+ 856 1
+ 5 9268
= 9267 9269
all 9270
spec 34 2115 983
spec 9271 51 9272
spec 9266 9203 9273
+ 9203 51
+ 2115 9275
+ 9220 51
+ 339 9277
= 9278 9264
= 9277 1
+ 51 9202
+ 2115 9281
spec 9266 9202 9273
+ 9202 51
+ 2115 9284
+ 9219 51
+ 339 9286
= 9287 9264
= 9286 1
+ 51 9193
+ 2115 9290
spec 9266 9193 9273
+ 9193 51
+ 2115 9293
+ 340 51
+ 339 9295
= 9296 9264
+ 340 1
+ 1 340
= 9298 9299
spec 15 9193 983
spec 9300 51 9301
refl 9294
law 9303
subst 9297 9293 9290 9302 9304
+ 9219 1
+ 339 9298
= 9306 9307
+ 856 5
+ 9309 1
= 9310 9267
all 9311
spec 23 2115 983
spec 9312 9193 9313
spec 9308 51 9314
subst 9289 9294 9291 9305 9315
subst 9289 9291 9281 9292 9316
refl 9285
law 9318
subst 9288 9284 9281 9317 9319
+ 9220 1
+ 339 9306
= 9321 9322
spec 9312 9202 9313
spec 9323 51 9324
subst 9280 9285 9282 9320 9325
subst 9280 9282 9261 9283 9326
refl 9276
law 9328
subst 9279 9275 9261 9327 9329
+ 9221 1
+ 339 9321
= 9331 9332
spec 9312 9203 9313
spec 9333 51 9334
subst 9260 9276 9262 9330 9335
subst 9260 9262 9252 9274 9336
refl 9256
law 9338
subst 9259 9255 9252 9337 9339
+ 9222 1
+ 5 9331
= 9341 9342
spec 22 9204 5736
spec 9343 51 9344
subst 9251 9256 9253 9340 9345
subst 9251 9253 9243 9254 9346
refl 9247
law 9348
subst 9250 9246 9243 9347 9349
+ 9223 1
+ 5 9341
= 9351 9352
spec 22 9205 5736
spec 9353 51 9354
subst 9242 9247 9244 9350 9355
subst 9242 9244 9234 9245 9356
refl 9238
law 9358
subst 9241 9237 9234 9357 9359
+ 9224 1
+ 5 9351
= 9361 9362
spec 22 9206 5736
spec 9363 51 9364
subst 9233 9238 9235 9360 9365
subst 9233 9235 9208 9236 9366
refl 9229
law 9368
subst 9232 9228 9208 9367 9369
+ 9225 1
+ 51 9361
= 9371 9372
spec 7831 9207 7832
spec 9373 51 9374
subst 9227 9229 9209 9370 9375
s 9208
= 1 9226
+ 9208 0
s 9379
+ 9225 0
s 9381
= 9382 193
add0 9208
law 9384
refl 9380
law 9386
subst 9383 9379 9208 9385 9387
addS 9208 0
law 9389
subst 9227 9380 9377 9388 9390
refl 9218
law 9392
subst 9378 9218 9377 9391 9393
= 9215 193
= 9214 1
+ 1 2115
+ 1 9397
+ 51 9398
* 216 9399
+ 5 339
+ 5 9401
+ 51 9402
* 5955 9403
= 9404 1
+ 1 9203
+ 9399 9406
+ 5 9220
+ 9403 9408
= 9409 1
+ 9398 9406
+ 51 9411
+ 9402 9408
+ 51 9413
= 9414 216
= 9413 1
+ 9397 9406
+ 1 9417
+ 9401 9408
+ 5 9419
= 9420 8
= 9419 1
+ 2115 9406
+ 1 9423
+ 339 9408
+ 5 9425
= 9426 8
+ 339 8
+ 5 9264
= 9428 9429
spec 9271 1 9272
spec 9430 9203 9431
refl 9424
law 9433
subst 9427 9423 9205 9432 9434
+ 9401 1
= 9436 9429
spec 22 2115 5736
spec 9437 9406 9438
subst 9422 9424 9206 9435 9439
refl 9418
law 9441
subst 9421 9417 9206 9440 9442
+ 9402 1
+ 5 9436
= 9444 9445
spec 22 9397 5736
spec 9446 9406 9447
subst 9416 9418 9207 9443 9448
refl 9412
law 9450
subst 9415 9411 9207 9449 9451
+ 9403 1
+ 51 9444
= 9453 9454
spec 7831 9398 7832
spec 9455 9406 9456
subst 9410 9412 9208 9452 9457
* 51 9399
* 1 9399
+ 9459 9460
* 51 9403
* 5 9403
+ 9462 9463
= 9464 1
+ 9399 9460
+ 9403 9463
= 9467 9453
= 9463 1
* 1 9398
+ 52 9470
* 5 9402
+ 5787 9472
= 9473 1
+ 1 9470
+ 5 9472
= 9476 8
= 9472 1
* 1 9397
+ 2115 9479
* 5 9401
+ 339 9481
= 9482 9264
* 5 8
+ 339 59
= 9484 9485
spec 73 1 5841
spec 9486 2115 9487
refl 9480
law 9489
subst 9483 9479 9202 9488 9490
spec 9486 9397 9487
subst 9478 9480 9203 9491 9492
refl 9475
law 9494
subst 9477 9470 9203 9493 9495
+ 1 9472
= 9473 9497
refl 9471
law 9499
subst 9498 52 1 5849 9500
subst 9474 9475 9406 9496 9501
spec 5856 9398 5857
subst 9469 9471 9406 9502 9503
refl 9466
law 9505
subst 9468 9460 9406 9504 9506
+ 1 9463
= 9464 9508
= 9462 1
* 51 9398
+ 7956 9511
* 51 9402
+ 7956 9513
= 9514 1
+ 51 9511
+ 51 9513
= 9517 216
= 9513 1
* 51 9397
+ 55 9520
* 51 9401
+ 6263 9522
= 9523 1
+ 1 9520
+ 5 9522
= 9526 8
= 9522 1
* 51 2115
+ 55 9529
* 51 339
+ 6263 9531
= 9532 1
+ 1 9529
+ 5 9531
= 9535 8
spec 56 2115 983
refl 9534
law 9538
subst 9536 9529 2115 9537 9539
+ 1 9531
= 9532 9541
refl 9530
law 9543
subst 9542 55 1 6357 9544
subst 9533 9534 9397 9540 9545
spec 7250 1 7251
spec 7249 2115 9547
subst 9528 9530 9397 9546 9548
refl 9525
law 9550
subst 9527 9520 9397 9549 9551
+ 1 9522
= 9523 9553
refl 9521
law 9555
subst 9554 55 1 6357 9556
subst 9524 9525 9398 9552 9557
spec 7249 9397 9547
subst 9519 9521 9398 9558 9559
refl 9516
law 9561
subst 9518 9511 9398 9560 9562
+ 1 9513
= 9514 9564
refl 9512
law 9566
subst 9565 7956 51 7971 9567
subst 9515 9516 9399 9563 9568
spec 7978 9398 7979
subst 9510 9512 9399 9569 9570
refl 9461
law 9572
subst 9509 9459 9399 9571 9573
subst 9465 9466 9407 9507 9574
spec 5959 1 5960
spec 5958 9399 9576
subst 9405 9461 9407 9575 9577
subst 9405 9407 9208 9458 9578
* 216 9210
* 5955 9213
= 9581 5956
= 9213 1
* 216 216
* 5955 5955
= 9585 1
+ 216 9397
spec 7830 9397 8424
* 1 216
+ 7976 9589
* 51 5955
* 5 5955
+ 9591 9592
= 9593 1
+ 216 9589
+ 5955 9592
= 9596 7829
= 9592 1
+ 52 2115
+ 5787 339
+ 1 339
= 9600 9601
refl 9599
law 9603
subst 9602 52 1 5849 9604
spec 5856 1 5857
subst 9598 9599 9397 9605 9606
refl 9595
law 9608
subst 9597 9589 9397 9607 9609
+ 1 9592
= 9593 9611
= 9591 1
+ 7956 6263
= 9614 1
+ 51 55
+ 51 6263
= 9617 216
refl 9616
law 9619
subst 9618 55 1 6357 9620
+ 1 6263
= 9614 9622
refl 7977
law 9624
subst 9623 7956 51 7971 9625
subst 9615 9616 216 9621 9626
spec 7978 1 7979
subst 9613 7977 216 9627 9628
refl 9590
law 9630
subst 9612 7976 216 9629 9631
subst 9594 9595 9587 9610 9632
spec 5958 216 9576
subst 9586 9590 9587 9633 9634
subst 9586 9587 9399 9588 9635
* 216 193
* 5955 6
= 9638 5956
refl 9637
law 9640
subst 9639 193 216 8447 9641
* 1 6
= 9213 9643
refl 9210
law 9645
subst 9644 193 216 8447 9646
subst 9583 9637 9584 9642 9647
subst 9583 9584 9399 9636 9648
refl 9580
law 9650
subst 9582 9210 9399 9649 9651
* 1 9213
= 9214 9653
refl 9211
law 9655
subst 9654 193 216 8447 9656
subst 9396 9580 9400 9652 9657
subst 9396 9400 9208 9579 9658
refl 9212
law 9660
subst 9395 9211 9208 9659 9661
subst 9217 9377 9218 9394 9662
subst 9217 9218 9209 9376 9663
subst 9216 9212 9209 9664 9661
+ 51 216
+ 51 9397
* 9666 9667
+ 51 5955
+ 51 9401
* 9669 9670
= 9671 1
+ 1 9406
+ 51 9673
+ 9667 9674
+ 5 9408
+ 51 9676
+ 9670 9677
= 9678 1
+ 9397 9674
+ 51 9680
+ 9401 9677
+ 51 9682
= 9683 216
= 9682 1
+ 2115 9674
+ 1 9686
+ 339 9677
+ 5 9688
= 9689 8
= 9688 1
+ 2115 9673
+ 51 9692
+ 339 9676
+ 51 9694
= 9695 216
= 9694 1
spec 9430 9406 9431
subst 9697 9424 9206 9435 9698
refl 9693
law 9700
subst 9696 9692 9206 9699 9701
spec 9266 9673 9273
subst 9691 9693 9234 9702 9703
refl 9687
law 9705
subst 9690 9686 9234 9704 9706
spec 9437 9674 9438
subst 9685 9687 9235 9707 9708
subst 9685 9235 9208 9236 9709
refl 9681
law 9711
subst 9684 9680 9208 9710 9712
+ 9670 1
+ 51 9436
= 9714 9715
spec 7831 9397 7832
spec 9716 9674 9717
subst 9679 9681 9209 9713 9718
* 51 9667
* 216 9667
+ 9720 9721
* 51 9670
* 5955 9670
+ 9723 9724
= 9725 1
+ 9667 9721
+ 9670 9724
= 9728 9714
= 9724 1
+ 1 9202
+ 9667 9731
+ 5 9219
+ 9670 9733
= 9734 1
+ 9397 9731
+ 51 9736
+ 9401 9733
+ 51 9738
= 9739 216
= 9738 1
+ 2115 9731
+ 1 9742
+ 339 9733
+ 5 9744
= 9745 8
spec 9430 9202 9431
refl 9743
law 9748
subst 9746 9742 9406 9747 9749
spec 9437 9731 9438
subst 9741 9743 9673 9750 9751
refl 9737
law 9753
subst 9740 9736 9673 9752 9754
spec 9716 9731 9717
subst 9735 9737 9674 9755 9756
* 1 9667
+ 9720 9758
* 5 9670
+ 9723 9760
= 9761 1
+ 9667 9758
+ 9670 9760
= 9764 9714
= 9760 1
+ 52 9479
+ 5787 9481
= 9768 1
+ 1 9479
+ 5 9481
= 9771 8
refl 9770
law 9773
subst 9772 9479 9202 9488 9774
+ 1 9481
= 9768 9776
refl 9767
law 9778
subst 9777 52 1 5849 9779
subst 9769 9770 9731 9775 9780
spec 5856 9397 5857
subst 9766 9767 9731 9781 9782
refl 9763
law 9784
subst 9765 9758 9731 9783 9785
+ 1 9760
= 9761 9787
= 9723 1
+ 7956 9520
+ 7956 9522
= 9791 1
+ 51 9520
+ 51 9522
= 9794 216
refl 9793
law 9796
subst 9795 9520 9397 9549 9797
= 9791 9553
refl 9790
law 9800
subst 9799 7956 51 7971 9801
subst 9792 9793 9667 9798 9802
spec 7978 9397 7979
subst 9789 9790 9667 9803 9804
refl 9759
law 9806
subst 9788 9720 9667 9805 9807
subst 9762 9763 9732 9786 9808
spec 5958 9667 9576
subst 9730 9759 9732 9809 9810
subst 9730 9732 9674 9757 9811
refl 9727
law 9813
subst 9729 9721 9674 9812 9814
+ 1 9724
= 9725 9816
refl 9722
law 9818
subst 9817 9720 9667 9805 9819
subst 9726 9727 9675 9815 9820
* 9669 1
+ 55 5956
= 9822 9823
spec 5959 216 5960
spec 9824 9667 9825
subst 9672 9722 9675 9821 9826
subst 9672 9675 9209 9719 9827
* 193 1
s 9829
* 9666 9830
* 9669 9199
= 9832 9822
= 9199 1
+ 9397 51
+ 9401 51
= 9836 1
+ 51 2115
+ 1 9838
spec 7282 2115 7284
+ 2115 51
+ 1 9841
+ 339 51
+ 5 9843
= 9844 8
= 9264 9601
spec 15 2115 983
spec 9846 51 9847
refl 9842
law 9849
subst 9845 9841 9838 9848 9850
spec 9437 51 9438
subst 9837 9842 9839 9851 9852
subst 9837 9839 9667 9840 9853
s 9397
= 1 9836
+ 9397 0
s 9857
+ 9401 0
s 9859
= 9860 193
add0 9397
law 9862
refl 9858
law 9864
subst 9861 9857 9397 9863 9865
addS 9397 0
law 9867
subst 9837 9858 9855 9866 9868
refl 9835
law 9870
subst 9856 9835 9855 9869 9871
= 9199 193
= 9198 1
* 216 1
* 5955 5
= 9876 1
+ 55 2115
+ 6263 339
= 9879 9601
refl 9878
law 9881
subst 9880 55 1 6357 9882
spec 5958 1 9576
subst 9877 9878 9397 9883 9884
= 9198 64
refl 9829
law 9887
subst 9886 193 216 8447 9888
subst 9874 9875 9397 9885 9889
refl 9830
law 9891
subst 9873 9829 9397 9890 9892
subst 9834 9855 9835 9872 9893
subst 9834 9835 9667 9854 9894
refl 9831
law 9896
subst 9833 9830 9667 9895 9897
* 1 9199
= 9200 9899
s 193
= 9197 1
+ 216 51
+ 5955 51
= 9904 1
+ 51 8428
+ 51 8396
= 9907 216
refl 9906
law 9909
subst 9908 8428 216 8430 9910
spec 7830 51 8424
subst 9905 9906 9666 9911 9912
s 216
= 1 9904
+ 216 0
s 9916
+ 5955 0
s 9918
= 9919 193
add0 216
law 9921
refl 9917
law 9923
subst 9920 9916 216 9922 9924
addS 216 0
law 9926
subst 9905 9917 9914 9925 9927
refl 9903
law 9929
subst 9915 9903 9914 9928 9930
= 9197 193
refl 9901
law 9933
subst 9932 193 216 8447 9934
subst 9902 9914 9903 9931 9935
subst 9902 9903 9666 9913 9936
* 9901 9830
refl 9938
law 9939
subst 9900 9901 9666 9937 9940
subst 9201 9831 9668 9898 9941
subst 9201 9668 9209 9828 9942
subst 9201 9209 9212 9665 9943
subst 9195 193 5 9196 9944
mp 9189 9190 9945
intro 9946
mp 9186 983 9947
intro 9948
gen 9949
mp 196 9180 9950
intro 9951
dne 9952
intro 9953
gen 9954
mp 347 9178 9955
intro 9956
spec 198 1 983
imp 229 2714
spec 189 0 983
spec 9959 1 9960
mp 229 9961 983
subst 2780 1 0 983 2789
mp 2713 9962 9963
intro 9964
mp 192 9958 9965
intro 9966
gen 9967
mp 338 9957 9968
intro 9969
imp 316 89
all 9971
= 4361 17
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 616 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
* 193 5
spec 300 9983 983
spec 9982 17 9984
imp 624 89
all 9986
imp 9987 89
spec 9986 1 983
imp 4368 624
* 381 1
+ 9991 5
= 9992 512
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 3330 9997
imp 9998 89
imp 9999 3745
all 10000
= 309 519
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
imp 307 10006
imp 10007 89
= 519 318
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 307 10013
imp 10014 89
imp 10008 10015
all 10016
all 10017
spec 329 112 983
spec 10018 17 10019
spec 10001 5 10020
spec 9990 1 10021
mp 316 10022 983
mp 325 9989 10023
intro 10024
mp 9988 983 10025
intro 10026
gen 10027
mp 9972 9985 10028
intro 10029
dne 10030
gen 10031
gen 10032
gen 10033
mp 336 9970 10034
intro 10035
mp 315 983 4507
intro 10037
dne 10038
mp 307 983 10039
mp 313 983 983
intro 10041
intro 10042
mp 315 983 10043
intro 10044
dne 10045
spec 464 1 983
= 1 4520
subst 10048 309 127 983 4528
subst 1200 309 318 4529 10049
mp 319 10047 10050
intro 10051
mp 466 983 10052
intro 10053
gen 10054
mp 312 10046 10055
intro 10056
dne 10057
mp 322 10040 10058
intro 10059
intro 10060
gen 10061
gen 10062
gen 10063
gen 10064
mp 330 10036 10065
intro 10066
= 289 168
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
imp 287 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 299 10077
all 10078
= 7 168
imp 10080 89
all 10081
imp 10082 89
+ 2912 5
= 10084 0
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
ind 299
+ 58 0
= 10096 0
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 220 10101
imp 10102 89
spec 10092 0 983
mp 220 983 8361
* 193 0
+ 10106 0
= 10107 0
spec 10098 0 983
* 6 0
+ 10110 0
= 10111 1
mul0 193
law 10113
add0 10106
law 10115
subst 10112 10106 0 10114 10116
mp 10108 10109 10117
intro 10118
mp 10100 10105 10119
intro 10120
mp 10103 10104 10121
intro 10122
mp 10094 10095 10123
+ 571 5
= 10125 283
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 7450 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
mp 293 983 983
intro 10136
intro 10137
mp 295 983 10138
intro 10139
dne 10140
+ 4559 5
= 10142 561
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 7541 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
= 6 283
imp 10153 89
s 168
+ 10155 1
= 10156 561
imp 10157 89
all 10158
imp 10159 89
+ 571 168
= 10161 283
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 10160 10166
imp 10167 89
spec 10150 6 983
imp 8395 89
+ 869 1
= 10171 5
imp 10172 89
all 10173
imp 10174 89
imp 10170 10175
imp 3052 10176
spec 210 6 983
spec 10177 283 10178
mp 3713 10179 983
mp 10154 10180 983
mp 10160 983 10181
+ 288 6
= 10183 168
spec 10163 1 983
+ 568 168
= 10186 1
s 289
s 4550
= 10189 193
refl 10188
law 10191
subst 10190 289 17 983 10192
addS 288 5
law 10194
subst 10187 10188 168 10193 10195
mp 10184 10185 10196
intro 10197
mp 10165 10182 10198
intro 10199
mp 10168 10169 10200
intro 10201
mp 10152 983 10202
intro 10203
+ 571 0
= 10205 283
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 2827 10210
imp 10211 89
spec 10150 0 983
spec 220 112 983
mp 2827 983 10214
* 283 193
+ 10216 0
= 10217 168
spec 10207 193 983
+ 4977 0
= 10220 1
+ 288 283
= 4821 1
+ 64 1
+ 64 168
= 10224 10225
= 1 561
= 1 168
refl 6
law 10229
subst 10228 6 283 983 10230
refl 283
law 10232
subst 10227 283 6 10231 10233
+ 58 6
refl 10235
law 10236
subst 10226 6 283 10234 10237
subst 10223 10183 168 10196 10238
mulS 283 1
law 10240
add0 10216
law 10242
subst 10221 10216 10222 10241 10243
subst 10221 10222 168 10239 10244
mp 10218 10219 10245
intro 10246
mp 10209 10215 10247
intro 10248
mp 10212 10213 10249
intro 10250
mp 10152 983 10251
intro 10252
mp 10154 10204 10253
intro 10254
dne 10255
mp 10152 983 10256
intro 10257
gen 10258
mp 292 10141 10259
intro 10260
dne 10261
intro 10262
mp 295 983 4710
intro 10264
dne 10265
mp 287 10263 10266
mp 10135 983 10267
intro 10268
gen 10269
mp 298 983 10270
intro 10271
dne 10272
intro 10273
gen 10274
mp 10079 10124 10275
gen 10276
mp 301 10067 10277
intro 10278
= 8 283
imp 10280 89
all 10281
imp 10282 89
imp 10283 268
imp 229 10284
all 10285
imp 10286 272
imp 10287 89
imp 10288 89
imp 229 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 280 10294
all 10295
= 8 0
imp 10297 89
all 10298
imp 10299 89
imp 10300 268
imp 229 10301
all 10302
imp 10303 200
imp 10304 89
imp 10305 89
imp 229 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
ind 280
= 59 168
imp 10313 89
all 10314
imp 10315 89
imp 10300 10316
imp 229 10317
all 10318
imp 102 89
imp 10319 10320
imp 10321 89
imp 10322 89
imp 220 10323
imp 10324 89
spec 10309 193 983
= 216 0
imp 10327 89
all 10328
imp 10329 89
spec 181 0 983
spec 2836 1 2837
spec 2835 0 10332
mp 229 10333 983
mp 10300 10334 983
mp 10330 10331 10335
intro 10336
dne 10337
intro 10338
intro 10339
gen 10340
mp 10319 983 10341
mp 102 10342 4343
intro 10343
mp 10322 10105 10344
intro 10345
mp 10325 10326 10346
intro 10347
mp 10311 10312 10348
= 8 561
imp 10350 89
all 10351
imp 10352 89
imp 10353 268
imp 229 10354
all 10355
imp 635 89
imp 10356 10357
imp 10358 89
imp 10359 89
imp 229 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
* 5 168
= 216 10366
imp 10367 89
all 10368
imp 10369 89
* 17 283
= 59 10371
imp 10372 89
all 10373
imp 10374 89
imp 10283 10375
imp 229 10376
all 10377
= 113 10366
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10378 10383
imp 10384 89
imp 10385 89
imp 10370 10386
imp 10387 89
spec 10363 9643 983
= 216 168
imp 10390 89
all 10391
imp 10392 89
spec 236 1 983
spec 235 6 10394
mp 229 10395 983
spec 220 5 983
mp 10393 10396 10397
mp 10370 983 10398
imp 10228 89
= 70 112
imp 10401 89
all 10402
imp 10403 89
= 70 148
imp 10405 89
all 10406
imp 10407 89
imp 10404 10408
spec 249 1 983
spec 248 5 10410
spec 10409 168 10411
imp 363 416
imp 229 10413
spec 10414 1 983
mp 229 10415 983
spec 251 17 7660
spec 209 168 5083
mp 10283 10418 983
mp 10400 10419 983
mp 287 10417 10420
mp 264 10416 10421
mp 268 10412 10422
mp 10375 983 10423
intro 10424
= 64 10366
spec 10373 5 983
= 7784 10371
subst 2780 1 168 983 2789
* 1 283
= 288 10430
spec 66 168 983
spec 10431 5 10432
subst 10428 168 1 10429 10433
mp 10426 10427 10434
intro 10435
mp 10375 983 10436
intro 10437
mp 10400 10425 10438
intro 10439
dne 10440
intro 10441
intro 10442
gen 10443
mp 10378 983 10444
= 8 10366
imp 10446 89
all 10447
imp 10448 89
spec 3473 1 3474
spec 5245 9643 10450
mp 121 10451 983
spec 259 1 983
spec 258 6 10453
mp 10393 10454 10397
mp 10449 10452 10455
mp 10382 10445 10456
intro 10457
mp 10385 10399 10458
intro 10459
mp 10388 10389 10460
intro 10461
intro 10462
mp 121 983 983
intro 10464
intro 10465
mp 273 983 10466
intro 10467
dne 10468
mp 121 10463 10469
intro 10470
mp 271 983 983
intro 10472
intro 10473
mp 273 983 10474
intro 10475
dne 10476
mp 271 10471 10477
intro 10478
mp 274 983 983
intro 10480
intro 10481
mp 276 983 10482
intro 10483
dne 10484
mp 274 10479 10485
intro 10486
mp 276 983 3674
intro 10488
dne 10489
mp 229 10487 10490
intro 10491
mp 277 10492 983
mp 10365 983 10493
intro 10494
gen 10495
mp 279 983 10496
intro 10497
dne 10498
intro 10499
gen 10500
mp 10296 10349 10501
gen 10502
mp 282 10279 10503
intro 10504
+ 5790 1
= 10506 69
imp 10507 89
all 10508
imp 10509 89
= 25 5790
imp 10511 89
all 10512
imp 10513 89
= 113 6636
imp 10515 89
all 10516
imp 10517 89
+ 6636 1
= 10519 5
imp 10520 89
all 10521
imp 10522 89
imp 10523 121
imp 10518 10524
spec 5246 5787 5247
spec 10525 59 10526
= 5 5787
spec 5090 5787 5091
= 1 5790
refl 5787
law 10531
subst 10530 5787 5 5813 10532
mp 10528 10529 10533
mp 10514 10527 10534
= 10519 148
imp 10536 89
all 10537
imp 10538 89
imp 229 10539
imp 7472 10540
= 147 731
imp 10542 89
all 10543
imp 10544 89
imp 108 10545
imp 5298 10546
all 10547
+ 2548 1
= 10549 148
imp 10550 89
all 10551
imp 10552 89
imp 108 10553
imp 2880 10554
all 10555
all 10556
spec 157 5 983
spec 10557 5 10558
spec 10548 51 10559
spec 10541 1 10560
mp 3705 10561 3707
mp 229 10562 983
mp 10510 10535 10563
intro 10564
gen 10565
gen 10566
mp 260 10505 10567
intro 10568
+ 8398 1
= 10570 8396
imp 10571 89
all 10572
imp 10573 89
= 6515 18
imp 10575 89
all 10576
imp 10577 89
imp 10578 5243
all 10579
spec 166 5 983
spec 10580 1 10581
spec 164 51 10582
= 169 8396
imp 10584 89
all 10585
imp 10586 89
= 10570 168
imp 10588 89
all 10589
imp 10590 89
+ 6798 1
= 10592 283
imp 10593 89
all 10594
imp 10595 89
= 10592 5
imp 10597 89
all 10598
imp 10599 89
imp 3052 10600
imp 10596 10601
+ 5968 1
= 10603 17
imp 10604 89
all 10605
imp 10606 89
= 10603 5
imp 10608 89
all 10609
imp 10610 89
imp 108 10611
imp 10607 10612
all 10613
spec 125 8396 983
spec 10614 6 10615
spec 10602 8428 10616
= 8396 6
imp 8400 10600
spec 110 8396 983
spec 10619 6 10620
subst 10228 6 5955 8417 10230
subst 8400 5955 6 10622 8397
mp 10618 10621 10623
mp 10591 10617 10624
= 7 8396
imp 10626 89
all 10627
imp 10628 89
imp 186 3052
imp 2896 10630
spec 3775 193 3776
spec 10631 8428 10632
mp 173 10633 983
= 193 8428
imp 8427 186
spec 110 193 983
spec 10636 8428 10637
subst 8431 8428 216 8430 8445
subst 8427 216 8428 10639 8447
mp 10635 10638 10640
mp 10629 10634 10641
mp 10587 10625 10642
mp 10574 10583 10643
intro 10644
gen 10645
gen 10646
mp 253 10569 10647
intro 10648
= 2522 348
imp 10650 89
all 10651
imp 10652 89
* 112 64
= 10654 69
spec 10651 64 983
* 127 6448
= 10657 1
* 238 5
* 731 17
= 10660 7784
refl 10659
law 10662
subst 10661 238 17 983 10663
= 1 10660
spec 7154 1 7155
spec 6681 5 10666
subst 10665 10659 10654 10667 10663
subst 10658 10659 69 10664 10668
mp 10655 10656 10669
intro 10670
mp 10653 983 10671
intro 10672
gen 10673
mp 241 983 10674
intro 10675
dne 10676
intro 10677
gen 10678
gen 10679
gen 10680
mp 250 10649 10681
intro 10682
+ 7956 1
= 10684 69
imp 10685 89
all 10686
imp 10687 89
= 216 7956
imp 10689 89
all 10690
imp 10691 89
= 10684 5
imp 10693 89
all 10694
imp 10695 89
imp 10696 229
imp 10692 10697
spec 2836 7956 2837
spec 10698 59 10699
= 51 7956
= 51 1
imp 10702 229
spec 110 51 983
spec 10703 7956 10704
= 1 7956
refl 7956
law 10707
subst 10706 7956 51 7971 10708
mp 10701 10705 10709
mp 10692 10700 10710
= 10684 148
imp 10712 89
all 10713
imp 10714 89
imp 229 10715
imp 493 10716
= 5310 731
imp 10718 89
all 10719
imp 10720 89
imp 108 10721
imp 359 10722
all 10723
spec 5325 5 5326
spec 10724 51 10725
spec 10717 1 10726
mp 225 10727 983
mp 229 10728 983
mp 10688 10711 10729
intro 10730
intro 10731
gen 10732
gen 10733
mp 237 10683 10734
intro 10735
spec 2840 1 2841
mp 97 10737 7432
gen 10738
mp 221 10736 10739
intro 10740
spec 3775 1 3776
spec 7426 5 10742
spec 4151 1 4152
mp 108 10744 983
mp 187 10745 983
mp 186 10743 10746
mp 204 10747 983
mp 3761 3762 10748
intro 10749
dne 10750
intro 10751
intro 10752
gen 10753
gen 10754
mp 215 10741 10755
intro 10756
mp 192 9958 983
= 562 112
imp 10759 89
all 10760
imp 10761 89
spec 10760 1 983
+ 561 5
= 10764 1
= 1 133
refl 135
law 10767
subst 10766 135 17 983 10768
subst 769 17 135 10769 5612
= 10764 128
+ 51 3480
+ 112 193
+ 127 6
= 1 10774
= 10774 1
+ 112 216
+ 127 5955
= 10778 1
+ 51 113
+ 51 3271
= 10781 216
spec 6193 1 6194
refl 10780
law 10784
subst 10782 113 3480 10783 10785
+ 127 216
+ 51 128
= 10787 10788
spec 6205 51 6206
spec 10789 1 10790
subst 10779 10780 10772 10786 10791
= 10774 128
refl 10773
law 10794
subst 10793 193 216 8447 10795
subst 10776 10777 10772 10792 10796
subst 10775 10773 10772 10797 10795
+ 6591 1
+ 5936 5
= 10800 1
+ 5936 1
= 10802 10788
spec 7831 112 7832
spec 10803 1 10804
subst 10801 10780 10772 10786 10805
= 10764 13
refl 665
law 10808
subst 10807 283 6591 6816 10809
subst 10765 10799 10772 10806 10810
subst 10765 10772 10773 10798 10811
subst 10771 193 5 9196 10812
subst 10765 135 17 10770 10813
mp 7421 10763 10814
intro 10815
mp 10762 983 10816
intro 10817
gen 10818
mp 196 10758 10819
intro 10820
dne 10821
mp 7424 983 10822
intro 10823
= 112 1
= 112 113
= 1 6802
refl 8403
law 10828
subst 10827 8403 17 8817 10829
subst 10826 0 1 9963 10830
subst 10825 25 5 983 10831
mp 37 983 10832
intro 10833
dne 10834
mp 7424 983 10835
intro 10836
mp 192 10824 10837
intro 10838
dne 10839
mp 7424 983 10840
intro 10841
gen 10842
mp 107 983 10843
intro 10844
dne 10845
intro 10846
intro 10847
gen 10848
gen 10849
mp 211 10757 10850
intro 10851
imp 186 89
= 8 168
imp 10854 89
all 10855
imp 10856 89
imp 10853 10857
all 10858
imp 206 10859
all 10860
imp 97 89
imp 10862 10300
all 10863
ind 206
mp 97 983 7432
intro 10866
dne 10867
intro 10868
gen 10869
mp 10864 10865 10870
= 25 283
imp 10872 89
all 10873
imp 10874 89
spec 175 1 983
spec 174 17 10876
imp 10357 363
spec 10878 1 983
imp 635 2859
spec 175 17 983
spec 10880 1 10881
mp 121 10882 983
subst 2831 193 5 9196 10883
mp 7424 983 10884
intro 10885
mp 272 10879 10886
mp 264 10877 10887
subst 10353 193 5 9196 10888
mp 10875 983 10889
intro 10890
gen 10891
mp 196 10758 10892
intro 10893
dne 10894
mp 10857 983 10895
intro 10896
spec 97 6 983
subst 10283 0 1 9963 10898
mp 10857 983 10899
intro 10900
mp 192 10897 10901
intro 10902
dne 10903
intro 10904
gen 10905
intro 10906
gen 10907
mp 10861 10871 10908
mp 207 10852 10909
intro 10910
= 193 0
imp 10912 89
= 6 193
imp 10914 89
all 10915
imp 10916 89
imp 10913 10917
imp 198 10918
all 10919
= 0 0
imp 10921 89
= 0 193
imp 10923 89
all 10924
imp 10925 89
imp 10922 10926
ind 198
mp 10921 983 2722
intro 10929
dne 10930
intro 10931
mp 10927 10928 10932
= 193 193
spec 10915 1 983
refl 193
law 10936
mp 10934 10935 10937
intro 10938
intro 10939
intro 10940
gen 10941
mp 10920 10933 10942
mp 199 10911 10943
intro 10944
mp 186 10743 983
spec 110 1 983
spec 109 5 10947
subst 4182 5 1 983 4184
mp 2780 10948 10949
mp 204 10946 10950
mp 3761 3762 10951
intro 10952
intro 10953
gen 10954
gen 10955
mp 190 10945 10956
intro 10957
nz 1
law 10959
+ 5 193
= 10961 8401
+ 1 6
= 10963 8433
= 6 0
imp 10964 10965
+ 1 168
= 10967 13
= 168 5
imp 10968 10969
all 10970
spec 46 193 983
spec 10971 0 10972
spec 10966 5 10973
+ 17 6
= 10975 1
= 1 8403
refl 8401
law 10978
subst 10977 8401 5 8407 10979
subst 8379 5 8401 10980 983
+ 17 5955
= 10982 1
+ 17 216
= 10984 8389
spec 6046 51 6047
spec 10985 1 10986
subst 10983 7281 8376 8387 10987
= 10975 25
refl 10961
law 10990
subst 10989 193 216 8447 10991
subst 10976 7280 8376 10988 10992
subst 10976 8376 7 8422 10993
subst 10976 7 8401 10981 10994
mp 10962 10974 10995
mp 10912 10960 10996
mp 89 983 10997
intro 10998
gen 10999
mp 179 983 11000
intro 11001
dne 11002
intro 11003
gen 11004
mp 182 10958 11005
intro 11006
spec 2894 1 983
+ 283 5
= 11009 193
= 1 135
refl 25
law 11012
subst 11011 25 5 983 11013
subst 4182 5 25 11014 4184
= 11009 1
+ 51 42
s 25
s 135
= 1 11019
= 11019 1
+ 42 51
+ 5 112
+ 11023 51
= 11024 1
+ 1 8380
spec 7282 17 7284
+ 1 8398
+ 5 6798
= 11029 8
refl 11028
law 11031
subst 11030 8398 8380 8812 11032
+ 11023 1
= 11034 6044
spec 22 17 5736
spec 11035 51 11036
subst 11025 11028 11026 11033 11037
subst 11025 11026 11017 11027 11038
s 42
= 1 11024
+ 42 0
s 11042
+ 11023 0
s 11044
= 11045 193
add0 42
law 11047
refl 11043
law 11049
subst 11046 11042 42 11048 11050
addS 42 0
law 11052
subst 11025 11043 11040 11051 11053
refl 11022
law 11055
subst 11041 11022 11040 11054 11056
= 11019 193
spec 3481 1 3482
refl 11018
law 11060
subst 11058 25 42 11059 11061
subst 11021 11040 11022 11057 11062
subst 11021 11022 11017 11039 11063
subst 11020 11018 11017 11064 11061
+ 6591 5
= 11066 1
+ 51 135
= 11068 216
refl 8389
law 11070
subst 11069 25 42 11059 11071
= 10799 10780
spec 7831 17 7832
spec 11073 1 11074
subst 11067 8389 11017 11072 11075
= 11009 13
refl 169
law 11078
subst 11077 168 8380 8827 11079
subst 11016 8388 11017 11076 11080
subst 11016 11017 11018 11065 11081
subst 11010 25 5 11015 11082
mp 170 11008 11083
intro 11084
mp 2896 983 11085
intro 11086
gen 11087
mp 107 983 11088
intro 11089
dne 11090
intro 11091
gen 11092
gen 11093
mp 176 11007 11094
intro 11095
spec 130 1 983
+ 113 5
= 11098 18
= 6515 113
= 3271 112
imp 11100 11101
= 3110 8
= 3109 5
imp 11103 11104
all 11105
spec 40 113 983
spec 11106 17 11107
spec 11102 5 11108
+ 3271 17
= 11110 1
+ 1 11023
+ 133 5
= 1 11113
= 11113 1
+ 17 127
+ 11116 5
= 11117 1
+ 5 3480
spec 32 112 6062
+ 17 3271
= 11121 25
refl 6044
law 11123
subst 11122 113 3480 10783 11124
+ 11116 1
+ 17 128
= 11126 11127
spec 5693 112 5694
spec 11128 1 11129
subst 11118 6044 11119 11125 11130
subst 11118 11119 11112 11120 11131
= 11113 13
spec 6193 5 6194
refl 159
law 11135
subst 11133 135 11023 11134 11136
subst 11115 11034 11112 11132 11137
subst 11114 159 11112 11138 11136
+ 3480 5
+ 5 127
+ 11141 17
= 11142 1
+ 1 135
+ 5 133
= 11145 8
refl 11144
law 11147
subst 11146 135 11023 11134 11148
+ 11141 1
= 11150 6214
spec 22 112 5736
spec 11151 5 11152
subst 11143 11144 11112 11149 11153
= 11110 42
refl 11098
law 11156
subst 11155 113 3480 10783 11157
subst 11111 11140 11112 11154 11158
subst 11111 11112 159 11139 11159
subst 11111 159 18 983 11160
mp 11099 11109 11161
mp 114 11097 11162
intro 11163
mp 132 983 11164
intro 11165
gen 11166
mp 162 983 11167
intro 11168
dne 11169
intro 11170
gen 11171
gen 11172
gen 11173
mp 167 11096 11174
intro 11175
* 364 112
+ 11177 1
= 11178 146
imp 11179 89
all 11180
imp 11181 89
* 512 127
+ 11183 1
= 11184 11177
imp 11185 89
all 11186
imp 11187 89
+ 6425 2522
+ 11177 11189
= 11190 146
spec 11186 11189 983
+ 6449 64
+ 11183 11193
= 11194 3053
= 1 5575
refl 475
law 11197
subst 11196 475 127 983 11198
subst 3018 127 475 11199 3020
* 5575 5
+ 6449 11201
+ 11183 11202
* 5575 1
= 11203 11204
= 1 3271
refl 113
law 11207
subst 11206 113 17 983 11208
subst 769 17 113 11209 5612
= 11203 1
+ 6425 6562
+ 3082 11212
+ 64 11213
* 475 113
* 5575 3271
= 1 11216
= 11216 1
+ 5 364
* 11219 3480
+ 17 512
* 11221 11141
= 11222 1
+ 64 6425
+ 3082 6562
+ 11224 11225
+ 6448 6449
* 127 512
+ 5636 11228
+ 11227 11229
= 11230 1
+ 6425 11225
+ 64 11232
+ 6449 11229
+ 6448 11234
= 11235 6466
+ 6449 5663
+ 5636 7816
= 11237 11238
spec 8871 3082 8872
spec 11239 6562 11240
refl 11233
law 11242
subst 11236 11232 11213 11241 11243
+ 11227 1
+ 6448 7816
= 11245 11246
spec 6582 6425 6583
spec 11247 11225 11248
subst 11231 11233 11214 11244 11249
* 5 3480
* 364 3480
+ 11251 11252
* 17 11141
* 512 11141
+ 11254 11255
= 11256 1
+ 11224 11252
+ 11227 11255
= 11259 11245
= 11255 1
+ 5952 11177
+ 2579 11183
= 11263 1
+ 3082 11177
+ 5636 11183
= 11266 5663
spec 6280 112 6281
refl 11265
law 11269
subst 11267 11177 6562 11268 11270
+ 1 11183
= 11263 11272
refl 11262
law 11274
subst 11273 5952 3082 6282 11275
subst 11264 11265 11225 11271 11276
* 512 8
+ 2579 6279
= 11278 11279
* 519 8
+ 2601 9015
= 11281 11282
all 11283
spec 74 364 983
spec 11284 1 11285
spec 11280 112 11286
subst 11261 11262 11225 11277 11287
refl 11258
law 11289
subst 11260 11252 11225 11288 11290
+ 1 11255
= 11256 11292
= 11254 1
+ 59 6425
+ 69 6449
= 11296 8691
refl 11295
law 11298
subst 11297 59 64 7876 11299
spec 5804 1 5805
spec 72 112 11301
subst 11294 11295 11224 11300 11302
refl 11253
law 11304
subst 11293 11251 11224 11303 11305
subst 11257 11258 11226 11291 11306
* 11221 1
+ 70 6279
= 11308 11309
* 135 1
+ 238 59
= 11311 11312
all 11313
spec 80 5 983
spec 11314 364 11315
spec 11310 3480 11316
subst 11223 11253 11226 11307 11317
subst 11223 11226 11214 11250 11318
* 11219 113
* 11221 3271
= 11321 11308
refl 11320
law 11323
subst 11322 113 3480 10783 11324
* 1 3271
= 11216 11326
spec 5898 5 5899
refl 11215
law 11329
subst 11327 475 11219 11328 11330
subst 11218 11320 11220 11325 11331
subst 11218 11220 11214 11319 11332
subst 11217 11215 11214 11333 11330
+ 3082 6425
+ 64 11335
+ 6562 11336
+ 5636 6449
+ 6448 11338
+ 11228 11339
= 11340 1
+ 6562 11335
+ 64 11342
+ 11228 11338
+ 6448 11344
= 11345 6466
= 11344 1
+ 6562 6425
+ 3082 11348
+ 11228 6449
+ 5636 11350
= 11351 5663
+ 11228 1
+ 1 11228
= 11353 11354
spec 15 6562 983
spec 11355 6425 11356
refl 11349
law 11358
subst 11352 11348 11212 11357 11359
+ 11228 5663
+ 5636 11353
= 11361 11362
* 364 519
+ 11364 8
+ 11364 1
+ 5 11366
= 11365 11367
all 11368
spec 34 6562 983
spec 11369 3082 11370
spec 11363 6425 11371
subst 11347 11349 11213 11360 11372
refl 11343
law 11374
subst 11346 11342 11213 11373 11375
+ 11228 6466
+ 6448 11353
= 11377 11378
spec 11369 64 11370
spec 11379 11335 11380
subst 11341 11343 11214 11376 11381
* 475 1
+ 6425 11383
+ 6562 11384
+ 11228 11202
= 11386 11353
= 11202 1
+ 64 3082
+ 6425 11389
+ 6448 5636
+ 6449 11391
= 11392 1
+ 6425 3082
+ 64 11394
+ 6449 5636
+ 6448 11396
= 11397 6466
spec 8692 3082 8693
refl 11395
law 11400
subst 11398 11394 11335 11399 11401
+ 6449 6466
= 11403 11246
spec 8871 64 8872
spec 11404 3082 11405
subst 11393 11395 11336 11402 11406
= 11202 7816
= 11201 1
* 11219 1
* 11221 5
= 11411 1
+ 59 5952
+ 69 2579
= 11414 1
+ 64 5952
+ 6448 2579
= 11417 6466
refl 11416
law 11419
subst 11418 5952 3082 6282 11420
= 11414 6286
refl 11413
law 11423
subst 11422 59 64 7876 11424
subst 11415 11416 11389 11421 11425
spec 11310 1 11316
subst 11412 11413 11389 11426 11427
= 11201 64
refl 11383
law 11430
subst 11429 475 11219 11328 11431
subst 11409 11410 11389 11428 11432
refl 11384
law 11434
subst 11408 11383 11389 11433 11435
subst 11388 11390 11336 11407 11436
refl 11385
law 11438
subst 11387 11384 11336 11437 11439
+ 1 11202
= 11203 11441
+ 11177 11384
refl 11443
law 11444
subst 11442 11177 6562 11268 11445
subst 11211 11385 11337 11440 11446
subst 11211 11337 11214 11382 11447
subst 11211 11214 11215 11334 11448
subst 11205 113 17 11210 11449
subst 11195 475 127 11200 11450
mp 11191 11192 11451
intro 11452
mp 11188 983 11453
intro 11454
gen 11455
mp 116 983 11456
intro 11457
dne 11458
mp 11182 983 11459
intro 11460
gen 11461
mp 131 983 11462
intro 11463
dne 11464
intro 11465
intro 11466
gen 11467
gen 11468
gen 11469
gen 11470
mp 158 11176 11471
intro 11472
+ 364 112
+ 11474 1
= 11475 133
imp 11476 89
all 11477
imp 11478 89
+ 512 127
+ 11480 1
= 11481 11474
imp 11482 89
all 11483
imp 11484 89
+ 11474 8
= 11486 133
spec 11483 8 983
+ 11480 18
= 11489 3480
+ 5575 1
= 11489 11491
= 11489 1
+ 112 364
+ 5 11494
+ 1 11495
+ 475 113
+ 5575 3271
= 1 11498
= 11498 1
+ 11219 3480
+ 11221 11141
= 11502 1
+ 1 11494
+ 5 11504
spec 32 11494 6062
+ 364 3480
+ 5 11507
+ 512 11141
+ 17 11509
= 11510 25
= 11509 1
+ 1 11474
+ 5 11480
= 11514 8
spec 5898 112 5899
refl 11513
law 11517
subst 11515 11474 11494 11516 11518
+ 512 8
+ 5 1055
= 11520 11521
+ 519 8
+ 5 2223
= 11523 11524
all 11525
spec 34 364 983
spec 11526 1 11527
spec 11522 112 11528
subst 11512 11513 11504 11519 11529
refl 11508
law 11531
subst 11511 11507 11504 11530 11532
+ 11221 1
+ 17 1055
= 11534 11535
spec 5693 364 5694
spec 11536 3480 11537
subst 11503 11508 11505 11533 11538
subst 11503 11505 11496 11506 11539
+ 11219 113
+ 11221 3271
= 11542 11534
refl 11541
law 11544
subst 11543 113 3480 10783 11545
+ 1 3271
= 11498 11547
refl 11497
law 11549
subst 11548 475 11219 11328 11550
subst 11500 11541 11501 11546 11551
subst 11500 11501 11496 11540 11552
subst 11499 11497 11496 11553 11550
+ 11494 13
+ 127 512
+ 11556 5745
= 11557 1
+ 1 11219
+ 112 11559
+ 5 11221
+ 127 11561
= 11562 1
+ 112 11219
+ 1 11564
+ 127 11221
+ 5 11566
= 11567 8
+ 127 25
= 11569 11127
spec 6205 5 6206
spec 11570 364 11571
refl 11565
law 11573
subst 11568 11564 11495 11572 11574
spec 6215 11219 6216
subst 11563 11565 11496 11575 11576
+ 364 13
+ 112 11578
+ 512 5745
+ 127 11580
= 11581 128
= 11580 1
+ 1 475
+ 5 5575
= 11585 8
refl 11584
law 11587
subst 11586 475 11219 11328 11588
spec 11522 5 11528
subst 11583 11584 11559 11589 11590
refl 11579
law 11592
subst 11582 11578 11559 11591 11593
+ 11556 1
+ 127 1055
= 11595 11596
+ 475 1
= 11598 6202
all 11599
spec 23 112 983
spec 11600 364 11601
spec 11597 13 11602
subst 11558 11579 11560 11594 11603
subst 11558 11560 11496 11577 11604
+ 11494 8
+ 11556 18
= 11607 11595
refl 11606
law 11609
subst 11608 8 13 6004 11610
+ 1 18
= 11489 11612
refl 11486
law 11614
subst 11613 11474 11494 11516 11615
subst 11493 11606 11555 11611 11616
subst 11493 11555 11496 11605 11617
subst 11493 11496 11497 11554 11618
subst 11492 113 17 11210 11619
subst 11490 475 127 11200 11620
mp 11487 11488 11621
intro 11622
mp 11485 983 11623
intro 11624
gen 11625
mp 116 983 11626
intro 11627
dne 11628
mp 11479 983 11629
intro 11630
gen 11631
mp 131 983 11632
intro 11633
dne 11634
intro 11635
intro 11636
gen 11637
gen 11638
gen 11639
gen 11640
mp 145 11473 11641
intro 11642
= 6213 17
spec 2878 8 983
+ 364 18
= 11646 1
= 11646 13
= 1 3109
subst 11649 3271 112 983 3278
refl 112
law 11651
subst 7619 112 3271 11650 11652
+ 1 11141
+ 3109 5
= 1 11655
= 11655 1
+ 3477 5
= 11658 1
+ 5 3004
spec 32 127 6062
+ 17 475
= 11662 25
spec 5969 1 5970
refl 6214
law 11665
subst 11663 128 3004 11664 11666
+ 3477 1
+ 17 2876
= 11668 11669
spec 5693 127 5694
spec 11670 1 11671
subst 11659 6214 11660 11667 11672
subst 11659 11660 11654 11661 11673
= 11655 13
spec 5969 5 5970
refl 6515
law 11677
subst 11675 3271 11141 11676 11678
subst 11657 11150 11654 11674 11679
subst 11656 6515 11654 11680 11678
+ 127 13
+ 364 5745
= 11683 1
+ 5 3109
= 11685 8
refl 11547
law 11687
subst 11686 3271 11141 11676 11688
all 11522
spec 34 127 983
spec 11690 1 11691
spec 6204 5 11692
subst 11684 11547 11654 11689 11693
= 11646 2876
refl 6213
law 11696
subst 11695 8 13 6004 11697
subst 11647 11682 11654 11694 11698
subst 11647 11654 6515 11681 11699
subst 11648 3271 112 11653 11700
subst 11647 113 17 11210 11701
mp 11644 11645 11702
intro 11703
mp 2880 983 11704
intro 11705
gen 11706
mp 116 983 11707
intro 11708
dne 11709
mp 5243 983 11710
intro 11711
gen 11712
mp 116 983 11713
intro 11714
dne 11715
intro 11716
intro 11717
gen 11718
gen 11719
gen 11720
mp 126 11643 11721
intro 11722
= 8401 1
spec 106 0 983
= 8403 1
subst 11726 5 1 983 8407
mp 11724 11725 11727
intro 11728
intro 11729
gen 11730
gen 11731
mp 111 11723 11732
intro 11733
= 8428 193
spec 100 51 983
= 1 6
subst 11737 193 216 8447 10937
subst 8432 216 193 11738 8430
mp 11735 11736 11739
intro 11740
gen 11741
mp 103 11734 11742
intro 11743
spec 95 1 983
spec 3 1 983
mp 3 11745 11746
intro 11747
gen 11748
mp 98 11744 11749
intro 11750
= 8433 1
spec 90 0 983
mp 11752 11753 8437
intro 11754
gen 11755
mp 93 11751 11756
intro 11757
* 69 193
* 5 193
* 17 11760
= 11759 11761
imp 84 11762
all 11763
* 59 0
* 1 0
* 5 11766
= 11765 11767
ind 84
* 69 0
= 11770 1
* 5 0
* 17 0
= 11773 70
= 1 11772
mul0 1
law 11776
refl 11766
law 11778
subst 11775 11766 0 11777 11779
refl 11772
law 11781
subst 11774 0 11766 11780 11782
= 1 11773
mul0 5
law 11785
subst 11784 11772 0 11786 11782
subst 2713 11772 11767 11783 11787
mul0 59
law 11789
subst 11771 0 11767 11788 11790
mp 11768 11769 11791
* 348 6
= 11793 1
+ 82 69
* 348 5
+ 11796 348
= 11797 1
+ 83 69
+ 9120 348
= 11800 1
+ 59 5
* 17 11802
+ 69 17
* 112 11804
= 11805 238
* 17 6
= 1 11807
mulS 5 1
law 11809
refl 11760
law 11811
subst 11808 11760 11802 11810 11812
refl 11803
law 11814
subst 11806 11802 11760 11813 11815
= 1 11805
+ 69 1
* 112 11818
+ 9120 238
= 11819 11820
spec 6649 59 6650
spec 11821 5 11822
subst 11817 11803 11799 11823 11815
subst 11801 11803 11761 11816 11824
= 11797 8181
refl 11795
law 11827
subst 11826 82 83 983 11828
subst 11798 11799 11761 11825 11829
mulS 69 1
law 11831
subst 11794 11795 11761 11830 11832
intro 11833
gen 11834
mp 11764 11792 11835
gen 11836
gen 11837
mp 87 11758 11838
intro 11839
+ 112 17
* 11841 5
= 11842 1
* 1 18
* 5 11841
= 11845 1
+ 7784 64
+ 6425 6448
= 11848 1
+ 70 64
+ 148 6448
+ 148 1
= 11851 11852
spec 66 1 983
spec 65 5 11854
refl 11850
law 11856
subst 11853 64 59 11855 11857
+ 1 6448
= 11848 11859
spec 65 17 11854
refl 11847
law 11862
subst 11860 7784 70 11861 11863
subst 11849 11850 77 11858 11864
* 5 113
+ 6425 59
= 11866 11867
spec 73 17 5841
spec 11868 5 11869
subst 11846 11847 77 11865 11870
* 11841 1
* 1 11841
= 11872 11873
spec 66 18 983
spec 11874 1 11875
subst 11843 11844 77 11871 11876
gen 11877
gen 11878
gen 11879
mp 81 11840 11880
intro 11881
* 17 10961
* 17 193
+ 69 11884
= 11883 11885
imp 72 11886
all 11887
* 5 8433
+ 59 11772
= 11889 11890
ind 72
* 17 8401
= 11893 1
= 69 1
+ 59 0
+ 69 0
= 11897 11818
refl 11896
law 11899
subst 11898 0 11772 11787 11900
= 1 11897
add0 59
law 11903
subst 11902 11896 59 11904 11900
subst 11895 11896 11890 11901 11905
= 11893 70
refl 11889
law 11908
subst 11907 8433 1 8437 11909
subst 11894 59 11890 11906 11910
mp 11891 11892 11911
* 112 10975
= 11913 1
* 17 9
s 18
* 112 11916
= 11917 1
+ 68 17
* 112 18
+ 11920 112
= 11921 1
+ 71 17
+ 348 148
+ 11924 112
= 11925 1
+ 70 17
+ 69 11927
+ 148 112
+ 348 11929
+ 348 1
= 11930 11931
* 112 6
= 1 11933
mulS 17 1
law 11935
refl 11884
law 11937
subst 11934 11884 11927 11936 11938
refl 11928
law 11940
subst 11932 11927 11884 11939 11941
+ 11924 1
+ 348 11852
= 11943 11944
+ 721 5
+ 11946 1
+ 721 8
= 11947 11948
all 11949
spec 23 69 983
spec 11950 70 11951
spec 11945 17 11952
subst 11926 11928 11885 11942 11953
= 11921 3480
refl 11919
law 11956
subst 11955 68 71 983 11957
subst 11922 11923 11885 11954 11958
mulS 17 8
law 11960
subst 11918 11919 11885 11959 11961
= 11913 238
addS 5 1
law 11964
refl 11883
law 11966
subst 11963 10961 9 11965 11967
subst 11914 11915 11885 11962 11968
intro 11969
gen 11970
mp 11888 11912 11971
gen 11972
gen 11973
mp 75 11882 11974
intro 11975
= 11760 9983
imp 65 11977
all 11978
= 11766 48
ind 65
= 11772 1
* 0 5
= 1 11983
spec 49 1 983
refl 48
law 11986
subst 11984 48 0 11985 11987
subst 11982 0 48 11988 11777
mp 11980 11981 11989
= 11807 1
= 11804 1
+ 64 5
* 6 17
= 1 11994
spec 62 1 983
spec 61 5 11996
refl 9983
law 11998
subst 11995 9983 11993 11997 11999
= 11804 42
refl 11802
law 12002
subst 12001 59 64 983 12003
subst 11992 11993 9983 12000 12004
subst 11991 11802 9983 12005 11810
intro 12006
gen 12007
mp 11979 11990 12008
gen 12009
mp 67 11976 12010
intro 12011
* 6 193
+ 11760 193
= 12013 12014
imp 61 12015
all 12016
+ 11766 0
= 10106 12018
ind 61
= 10110 1
+ 11772 0
= 1 12022
add0 11766
law 12024
refl 12018
law 12026
subst 12023 12018 11766 12025 12027
subst 2713 11766 12018 12028 11780
subst 12021 0 12018 12029 10114
mp 12019 12020 12030
* 168 6
= 12032 1
+ 2909 168
= 12034 1
+ 60 6
+ 69 5
+ 12037 168
= 12038 1
+ 60 5
s 12040
+ 12037 17
s 12042
= 12043 1
+ 11802 1
s 12045
+ 11804 5
s 12047
= 12048 1
+ 11802 193
+ 11804 6
= 12051 10963
refl 12050
law 12053
subst 12052 11802 11760 11813 12054
= 1 12051
addS 11802 1
law 12057
subst 12056 12050 12046 12058 12054
subst 12049 12050 12014 12055 12059
= 12043 193
+ 12037 1
+ 11818 5
= 12062 12063
+ 445 1
+ 11931 5
= 12065 12066
all 12067
spec 29 59 983
spec 12068 1 12069
spec 12064 5 12070
refl 12041
law 12072
subst 12061 12040 12045 12071 12073
subst 12044 12046 12014 12060 12074
addS 60 5
law 12076
subst 12039 12041 12014 12075 12077
= 12034 10967
subst 12079 58 60 983 10237
subst 12035 12036 12014 12078 12080
mulS 6 1
law 12082
subst 12033 10235 12014 12081 12083
intro 12084
gen 12085
mp 12017 12031 12086
gen 12087
mp 63 12012 12088
intro 12089
* 51 193
= 12091 193
imp 56 12092
all 12093
* 51 0
= 12095 0
ind 56
mul0 51
law 12098
mp 12096 12097 12099
* 51 6
= 12101 1
+ 55 51
+ 6263 51
= 12104 1
+ 55 0
s 12106
+ 6263 0
s 12108
= 12109 1
s 55
s 6263
= 12112 193
refl 12111
law 12114
subst 12113 55 1 983 12115
= 12109 193
add0 55
law 12118
refl 12107
law 12120
subst 12117 12106 55 12119 12121
subst 12110 12111 193 12116 12122
addS 55 0
law 12124
subst 12105 12107 193 12123 12125
mulS 51 1
law 12127
subst 12102 12103 193 12126 12128
intro 12129
gen 12130
mp 12094 12100 12131
mp 57 12090 12132
intro 12133
= 5787 1
+ 11766 1
+ 11772 5
= 12137 1
= 12137 13
refl 12136
law 12140
subst 12139 11766 0 11777 12141
subst 12138 2 1 11746 12142
mulS 1 0
law 12144
subst 12135 12136 1 12143 12145
gen 12146
mp 54 12134 12147
intro 12148
* 0 193
= 12150 0
imp 49 12151
all 12152
* 0 0
= 12154 0
ind 49
mul0 0
law 12157
mp 12155 12156 12158
* 0 6
= 12160 1
+ 48 0
+ 11983 0
= 12163 1
add0 48
law 12165
subst 12164 48 0 983 12166
mulS 0 1
law 12168
subst 12161 12162 0 12167 12169
intro 12170
gen 12171
mp 12153 12159 12172
mp 50 12149 12173
intro 12174
= 113 25
imp 12176 1496
= 128 8
imp 12178 2607
all 12179
spec 40 17 983
spec 12180 5 12181
spec 12177 1 12182
= 135 1
= 11023 1
spec 14 5 8429
subst 12185 13 8 12186 983
subst 12184 42 8 12187 11059
mp 36 12183 12188
intro 12189
gen 12190
gen 12191
gen 12192
mp 47 12175 12193
intro 12194
+ 17 193
= 12196 10961
imp 12197 37
imp 38 12198
all 12199
= 8401 8433
imp 12201 104
ind 38
subst 11726 8433 1 8437 983
subst 738 8401 1 12204 10980
intro 12205
mp 12202 12203 12206
= 11018 9
inj 25 8
law 12209
+ 112 6
= 12211 1
subst 12212 10961 9 11965 983
= 1 12211
addS 17 1
law 12215
refl 12196
law 12217
subst 12214 12196 11018 12216 12218
subst 11021 12196 9 12213 12219
mp 12208 12210 12220
mp 36 983 12221
intro 12222
intro 12223
gen 12224
mp 12200 12207 12225
gen 12226
gen 12227
mp 41 12195 12228
intro 12229
+ 112 18
= 12231 1
+ 11841 5
= 12233 1
+ 5745 1
+ 17 112
+ 12236 1
= 12237 6493
spec 5693 17 5694
spec 12238 1 12239
= 12233 13
spec 3481 5 3482
refl 19
law 12243
subst 12241 18 5745 12242 12244
subst 12234 12235 31 12240 12245
= 1 12233
+ 11841 1
= 12248 6492
spec 6517 5 6518
spec 12249 1 12250
subst 12247 19 20 12251 12244
subst 12232 19 31 12246 12252
gen 12253
gen 12254
gen 12255
mp 35 12230 12256
intro 12257
+ 17 13
+ 135 17
= 1 12260
spec 6517 1 6518
spec 5692 5 12262
refl 26
law 12264
subst 12261 26 12259 12263 12265
= 12231 113
refl 20
law 12268
subst 12267 8 13 6004 12269
subst 12232 12259 26 12266 12270
subst 12234 20 26 12271 12251
gen 12272
gen 12273
gen 12274
mp 30 12258 12275
intro 12276
+ 18 193
+ 17 10961
= 12278 12279
imp 21 12280
all 12281
+ 8 0
+ 5 8433
= 12283 12284
ind 21
+ 18 0
= 12287 1
= 18 25
= 1 8401
refl 8433
law 12291
subst 12290 8433 1 8437 12292
refl 8
law 12294
subst 12289 1 8433 12293 12295
add0 8
law 12297
subst 12288 8 12284 12296 12298
mp 12285 12286 12299
+ 11841 6
= 12301 1
s 19
s 12233
= 12304 1
s 20
s 12231
= 12307 1
+ 17 9
+ 112 11916
= 12310 113
= 1 10975
subst 12312 10961 9 11965 10991
refl 12309
law 12314
subst 12311 9 10961 12313 12315
= 1 12310
addS 17 8
law 12318
subst 12317 12309 12306 12319 12315
subst 12308 12309 12279 12316 12320
= 12304 193
refl 12303
law 12323
subst 12322 19 20 983 12324
subst 12305 12306 12279 12321 12325
addS 18 1
law 12327
subst 12302 12303 12279 12326 12328
intro 12329
gen 12330
mp 12282 12300 12331
gen 12332
gen 12333
mp 24 12277 12334
intro 12335
= 10961 8371
imp 14 12337
all 12338
= 8433 2
ind 14
+ 0 5
= 1 12342
refl 2
law 12344
subst 12343 2 1 11746 12345
subst 11724 1 2 12346 8437
mp 12340 12341 12347
= 11916 1
s 13
= 1 8374
spec 11 1 983
spec 10 5 12352
subst 12351 8371 12350 12353 8449
= 11916 193
refl 9
law 12356
subst 12355 8 13 983 12357
subst 12349 12350 8371 12354 12358
subst 10976 9 8371 12359 11965
intro 12360
gen 12361
mp 12339 12348 12362
gen 12363
mp 16 12336 12364
intro 12365
+ 6 193
s 10961
= 12367 12368
imp 10 12369
all 12370
+ 193 0
= 12372 8434
ind 10
+ 6 0
= 12375 1
subst 10914 1 8433 12293 10937
add0 193
law 12378
subst 12376 193 8434 12377 12379
mp 12373 12374 12380
+ 168 6
= 12382 1
s 7
s 8377
= 12385 1
s 9
s 11916
= 12388 193
refl 12387
law 12390
subst 12389 9 10961 12313 12391
= 12385 193
refl 12384
law 12394
subst 12393 7 9 983 12395
subst 12386 12387 12368 12392 12396
addS 6 1
law 12398
subst 12383 12384 12368 12397 12399
intro 12400
gen 12401
mp 12371 12381 12402
gen 12403
mp 12 12366 12404
intro 12405
+ 0 193
= 12407 193
imp 3 12408
all 12409
+ 0 0
= 12411 0
ind 3
add0 0
law 12414
mp 12412 12413 12415
+ 0 6
= 12417 1
s 2
s 12342
= 12420 193
refl 12419
law 12422
subst 12421 2 1 983 12423
addS 0 1
law 12425
subst 12418 12419 193 12424 12426
intro 12427
gen 12428
mp 12410 12416 12429
mp 4 12406 12430"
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
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9)))))))))))))))))) :=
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
