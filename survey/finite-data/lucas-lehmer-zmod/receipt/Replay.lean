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
s 83
+ 281 2
* 83 6
s 283
= 282 284
imp 285 10
all 286
imp 287 10
* 2 284
+ 289 83
= 14 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 288 295
imp 296 10
* 6 281
s 298
+ 299 2
s 24
* 301 0
s 302
= 300 303
imp 304 10
all 305
imp 306 10
* 2 303
+ 308 298
= 4 309
imp 310 10
all 311
imp 312 10
imp 313 10
imp 307 314
imp 315 10
imp 64 316
imp 30 317
all 318
all 319
+ 166 2
= 321 8
imp 322 10
all 323
imp 324 10
+ 15 1
= 14 326
imp 327 10
all 328
imp 329 10
imp 330 10
imp 325 331
imp 332 10
imp 333 10
imp 320 334
imp 335 10
imp 336 10
imp 297 337
imp 338 10
imp 339 10
all 340
imp 341 10
imp 342 10
all 343
imp 344 10
= 142 14
imp 346 10
all 347
imp 348 10
= 142 6
imp 350 10
all 351
imp 352 10
imp 349 353
imp 345 354
all 355
all 356
= 282 14
imp 358 10
all 359
imp 360 10
= 282 6
imp 362 10
all 363
imp 364 10
imp 361 365
imp 345 366
all 367
all 368
= 6 82
= 2 14
imp 370 371
= 32 14
imp 373 10
all 374
imp 375 10
* 14 2
+ 377 6
= 378 0
imp 379 10
all 380
imp 381 10
imp 382 10
imp 376 383
imp 384 10
imp 349 385
imp 386 10
imp 372 387
imp 388 10
imp 349 376
imp 389 390
all 391
all 392
all 393
= 14 82
= 6 0
imp 395 396
= 142 0
imp 398 10
all 399
imp 400 10
= 25 0
imp 402 10
all 403
imp 404 10
* 0 2
+ 406 14
= 407 4
imp 408 10
all 409
imp 410 10
imp 411 10
imp 405 412
imp 413 10
imp 401 414
imp 415 10
imp 397 416
imp 417 10
imp 405 373
+ 0 2
= 420 24
imp 421 10
all 422
imp 423 10
= 2 82
imp 424 425
imp 426 10
imp 419 427
imp 428 10
= 32 0
imp 430 10
all 431
imp 432 10
imp 429 433
imp 401 434
imp 418 435
all 436
all 437
all 438
all 439
= 3 14
imp 441 10
all 442
imp 443 10
imp 444 371
imp 389 445
all 446
all 447
all 448
v n5
= 282 450
imp 451 10
all 452
imp 453 10
* 26 26
= 282 455
imp 456 10
all 457
imp 458 10
+ 281 0
* 450 450
= 460 461
imp 459 462
+ 455 2
= 464 281
imp 465 10
all 466
imp 467 10
= 0 82
imp 468 469
imp 470 10
imp 463 471
imp 472 10
+ 281 14
= 474 4
imp 454 475
+ 450 2
= 477 281
imp 478 10
all 479
imp 480 10
imp 481 395
imp 482 10
imp 476 483
imp 484 10
= 4 82
imp 486 396
= 142 450
imp 488 10
all 489
imp 490 10
= 25 450
imp 492 10
all 493
imp 494 10
* 450 2
+ 496 14
= 497 4
imp 498 10
all 499
imp 500 10
imp 501 10
imp 495 502
imp 503 10
imp 491 504
imp 505 10
imp 487 506
imp 507 10
+ 461 14
= 2 509
imp 486 510
= 32 450
imp 512 10
all 513
imp 514 10
+ 496 6
+ 455 0
= 516 517
imp 518 10
all 519
imp 520 10
imp 521 10
imp 515 522
imp 523 10
imp 491 524
imp 525 10
imp 511 526
imp 527 10
imp 528 264
imp 508 529
imp 485 530
imp 473 531
imp 459 532
imp 454 533
all 534
all 535
all 536
all 537
all 538
all 539
= 4 450
imp 395 541
s 450
+ 543 2
= 544 0
imp 545 10
all 546
imp 547 10
+ 406 450
= 549 26
imp 550 10
all 551
imp 552 10
imp 553 10
imp 548 554
imp 555 10
imp 401 556
imp 557 10
imp 542 558
imp 559 10
+ 450 0
= 6 561
imp 395 562
+ 26 4
= 407 564
imp 565 10
all 566
imp 567 10
imp 568 10
imp 405 569
imp 570 10
imp 401 571
imp 572 10
imp 563 573
imp 574 10
+ 4 0
= 2 576
imp 395 577
+ 406 6
+ 450 4
= 579 580
imp 581 10
all 582
imp 583 10
imp 584 10
imp 433 585
imp 586 10
imp 401 587
imp 588 10
imp 578 589
imp 590 10
imp 591 264
imp 575 592
imp 560 593
all 594
all 595
all 596
all 597
all 598
all 599
+ 461 0
= 6 601
imp 395 602
+ 455 4
= 407 604
imp 605 10
all 606
imp 607 10
imp 608 10
imp 405 609
imp 610 10
imp 401 611
imp 612 10
imp 603 613
imp 614 10
* 4 4
+ 616 0
= 2 617
imp 395 618
+ 461 4
= 579 620
imp 621 10
all 622
imp 623 10
imp 624 10
imp 433 625
imp 626 10
imp 401 627
imp 628 10
imp 619 629
imp 630 10
imp 631 264
imp 615 632
imp 560 633
all 634
all 635
all 636
all 637
all 638
all 639
= 460 4
imp 454 641
imp 481 469
imp 643 10
imp 642 644
imp 645 10
s 281
s 647
= 14 648
imp 486 649
= 3 450
imp 651 10
all 652
imp 653 10
+ 496 0
= 655 648
imp 656 10
all 657
imp 658 10
imp 659 10
imp 654 660
imp 661 10
imp 491 662
imp 663 10
imp 650 664
imp 665 10
s 648
+ 667 2
= 668 86
imp 669 10
all 670
imp 671 10
+ 92 648
= 91 673
imp 674 10
all 675
imp 676 10
imp 677 10
imp 672 678
imp 679 10
= 282 153
imp 681 10
all 682
imp 683 10
= 282 138
imp 684 685
+ 153 2
= 687 281
imp 688 10
all 689
imp 690 10
imp 691 425
imp 692 10
imp 686 693
imp 694 10
imp 684 183
imp 696 10
imp 697 10
imp 695 698
imp 699 10
imp 700 10
all 701
imp 702 10
imp 136 703
imp 119 704
all 705
all 706
= 2 6
imp 486 708
= 516 14
imp 710 10
all 711
imp 712 10
imp 713 10
imp 515 714
imp 715 10
imp 491 716
imp 717 10
imp 709 718
imp 719 10
imp 263 720
imp 248 721
imp 232 722
imp 707 723
imp 115 724
imp 680 725
imp 666 726
imp 646 727
imp 454 728
all 729
all 730
all 731
all 732
all 733
all 734
all 735
all 736
all 737
all 738
+ 647 2
= 740 6
imp 741 10
all 742
imp 743 10
imp 361 744
imp 345 745
all 746
all 747
= 2 0
imp 395 749
= 579 4
imp 751 10
all 752
imp 753 10
imp 754 10
imp 433 755
imp 756 10
imp 401 757
imp 758 10
imp 750 759
imp 760 10
imp 761 264
imp 418 762
all 763
all 764
all 765
all 766
imp 767 10
imp 748 768
imp 769 10
imp 770 10
imp 739 771
imp 772 10
imp 773 10
imp 640 774
imp 775 10
imp 776 10
imp 600 777
imp 778 10
imp 779 10
imp 540 780
imp 781 10
imp 782 10
imp 449 783
imp 784 10
imp 785 10
imp 440 786
imp 787 10
imp 788 10
imp 394 789
imp 790 10
imp 791 10
imp 369 792
imp 793 10
imp 794 10
imp 357 795
imp 796 10
imp 797 10
imp 280 798
imp 799 10
imp 800 10
imp 81 801
imp 802 10"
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
= 670 369
imp 722 89
all 723
imp 724 89
* 132 117
+ 726 17
= 727 369
imp 728 89
imp 725 729
imp 730 89
= 7 369
imp 732 89
all 733
imp 734 89
* 132 5
+ 736 1
= 737 369
imp 738 89
imp 735 739
imp 740 89
= 117 5
= 17 1
imp 743 89
imp 742 744
imp 745 89
imp 741 746
imp 731 747
all 748
all 749
all 750
all 751
all 752
all 753
= 17 0
= 5 117
imp 755 756
= 174 117
imp 758 89
all 759
imp 760 89
+ 243 17
= 762 132
imp 763 89
all 764
imp 765 89
imp 766 89
imp 761 767
imp 768 89
imp 498 769
imp 770 89
imp 757 771
imp 772 89
= 1 117
imp 755 774
+ 243 5
= 776 132
imp 777 89
all 778
imp 779 89
imp 780 89
imp 428 781
imp 782 89
imp 498 783
imp 784 89
imp 775 785
imp 786 89
imp 787 109
imp 773 788
all 789
all 790
all 791
all 792
v n9
* 51 794
s 795
= 670 796
imp 797 89
all 798
imp 799 89
v n10
* 1 796
+ 802 117
= 801 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 800 808
imp 809 89
* 51 524
s 811
= 670 812
imp 813 89
all 814
imp 815 89
* 1 812
+ 817 117
= 695 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 816 823
imp 824 89
= 174 695
imp 826 89
all 827
imp 828 89
v n11
* 173 830
s 831
= 7 832
imp 833 89
all 834
imp 835 89
v n12
* 1 832
+ 838 5
= 837 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 836 844
imp 845 89
= 524 0
+ 344 517
= 1 848
imp 847 849
= 221 695
imp 851 89
all 852
imp 853 89
= 7 695
imp 855 89
all 856
imp 857 89
* 695 1
+ 859 5
* 17 17
+ 861 524
= 860 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 858 867
imp 868 89
imp 854 869
imp 870 89
imp 850 871
imp 872 89
s 288
* 874 837
s 875
= 7 876
imp 877 89
all 878
imp 879 89
v n13
* 1 876
+ 882 5
= 881 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 880 888
imp 889 89
imp 890 89
imp 873 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 846 896
imp 829 897
all 898
all 899
* 173 794
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 801 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
* 874 801
s 916
= 7 917
imp 918 89
all 919
imp 920 89
* 1 917
+ 922 5
= 830 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 921 928
imp 929 89
imp 930 89
imp 873 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 915 936
imp 829 937
all 938
all 939
s 517
* 941 794
s 942
= 174 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 17
= 801 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
* 941 524
s 957
= 7 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 5
= 695 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 109
imp 956 972
imp 940 973
imp 900 974
imp 825 975
imp 810 976
all 977
all 978
all 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
= 567 117
imp 988 89
all 989
imp 990 89
s 151
+ 992 1
= 993 153
imp 994 89
all 995
imp 996 89
imp 113 997
imp 230 998
imp 991 999
all 1000
all 1001
all 1002
all 1003
s 51
+ 1005 1
* 51 5
s 1007
= 1006 1008
imp 1009 89
all 1010
imp 1011 89
* 1 1008
+ 1013 51
= 17 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1012 1019
imp 1020 89
= 174 0
imp 1022 89
all 1023
imp 1024 89
* 5 517
s 1026
+ 1027 1
s 173
* 1029 117
s 1030
= 1028 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1026
= 132 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 330 1044
imp 1025 1045
all 1046
all 1047
= 670 1008
imp 1049 89
all 1050
imp 1051 89
+ 1013 117
= 17 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
imp 1060 89
imp 1048 1061
imp 1062 89
imp 1063 89
imp 1021 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
= 1 51
imp 1072 1073
all 1074
all 1075
= 174 941
imp 1077 89
all 1078
imp 1079 89
* 5 524
s 1081
+ 1082 1
= 1083 1031
imp 1084 89
all 1085
imp 1086 89
+ 1036 1081
= 132 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
imp 330 1095
imp 1080 1096
all 1097
all 1098
s 566
* 1100 5
s 1101
= 670 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 117
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1099 1116
imp 1117 89
imp 1118 89
imp 1021 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
= 174 524
imp 1128 89
all 1129
imp 1130 89
* 5 695
s 1132
+ 1133 1
= 1134 1031
imp 1135 89
all 1136
imp 1137 89
+ 1036 1132
= 132 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 330 1146
imp 1131 1147
all 1148
all 1149
* 568 5
s 1151
= 670 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 117
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
imp 1165 89
imp 1150 1166
imp 1167 89
imp 1168 89
imp 1021 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
* 1 117
= 5 1178
imp 1179 89
imp 1177 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1127 1185
all 1186
all 1187
all 1188
imp 688 1096
all 1190
all 1191
imp 684 89
imp 1192 1193
imp 1194 89
imp 1195 89
imp 1021 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 234
all 1205
all 1206
imp 234 1207
all 1208
= 70 5
imp 1210 89
all 1211
imp 1212 89
imp 197 113
imp 1213 1214
all 1215
all 1216
* 5 369
s 1218
+ 1219 1
= 1220 1031
imp 1221 89
all 1222
imp 1223 89
+ 1036 1218
= 132 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 330 1232
imp 1025 1233
all 1234
all 1235
imp 1021 89
imp 1236 1237
imp 1238 89
imp 1239 89
imp 1021 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
all 1248
* 173 695
s 1250
= 7 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 5
= 794 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 533
imp 516 1265
all 1266
all 1267
= 369 648
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 646 1273
imp 1274 89
imp 1275 533
imp 761 1276
imp 1268 1277
all 1278
all 1279
all 1280
all 1281
all 1282
all 1283
all 1284
* 117 369
s 1286
+ 1287 1
= 1288 1102
imp 1289 89
all 1290
imp 1291 89
+ 1107 1286
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1292 1298
imp 1299 89
imp 1300 89
imp 1099 1301
imp 1302 89
imp 1303 89
imp 1021 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1204 1312
all 1313
all 1314
all 1315
imp 1204 89
all 1317
imp 1318 89
all 1319
all 1320
= 567 1152
imp 1322 89
all 1323
imp 1324 89
+ 1157 132
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 89
imp 1150 1334
imp 1335 89
imp 1336 89
imp 1021 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1177 109
imp 1345 1346
all 1347
all 1348
all 1349
all 1350
* 5 794
s 1352
+ 1353 1
= 1354 1031
imp 1355 89
all 1356
imp 1357 89
+ 1036 1352
= 132 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 330 1366
imp 688 1367
all 1368
all 1369
imp 1370 1193
imp 1371 89
imp 1372 89
imp 1021 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
+ 695 517
= 174 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 1367
all 1387
all 1388
* 369 117
s 1390
+ 1391 1
+ 517 132
s 1393
* 1394 5
s 1395
= 1392 1396
imp 1397 89
all 1398
imp 1399 89
* 1 1396
+ 1401 1390
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1400 1407
imp 1408 89
imp 1409 89
imp 1389 1410
imp 1411 89
imp 1412 89
imp 1021 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1381 1421
all 1422
all 1423
imp 1204 1424
all 1425
all 1426
all 1427
imp 829 1367
all 1429
all 1430
* 941 5
s 1432
= 567 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 132
= 17 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 1431 1447
imp 1448 89
imp 1449 89
imp 1021 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1131 1367
all 1459
all 1460
imp 1461 1166
imp 1462 89
imp 1463 89
imp 1021 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 1213
imp 1458 1473
imp 137 1474
all 1475
all 1476
all 1477
all 1478
all 1479
= 221 369
imp 1481 89
all 1482
imp 1483 89
imp 1472 113
imp 1458 1485
imp 137 1486
imp 1484 1487
all 1488
all 1489
all 1490
all 1491
all 1492
= 1006 369
imp 1494 89
all 1495
imp 1496 89
imp 1472 191
imp 1458 1498
imp 991 1499
imp 1497 1500
all 1501
all 1502
all 1503
all 1504
all 1505
* 5 1005
s 1507
+ 1508 1
= 1509 1031
imp 1510 89
all 1511
imp 1512 89
+ 1036 1507
= 132 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 330 1521
imp 688 1522
all 1523
all 1524
+ 874 1
= 1526 671
imp 1527 89
all 1528
imp 1529 89
+ 676 288
= 17 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1530 1536
imp 1537 89
imp 1538 89
imp 1525 1539
imp 1540 89
imp 1541 89
imp 1021 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 230 234
imp 1550 1551
all 1552
all 1553
= 174 51
imp 1555 89
all 1556
imp 1557 89
imp 1558 1233
all 1559
all 1560
* 1005 5
s 1562
= 670 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 117
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1576 89
imp 1561 1577
imp 1578 89
imp 1579 89
imp 1021 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
all 1588
= 174 1005
imp 1590 89
all 1591
imp 1592 89
imp 1593 1233
all 1594
all 1595
* 117 117
s 1597
+ 1598 1
s 1005
* 1600 5
s 1601
= 1599 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 1597
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 89
imp 1596 1616
imp 1617 89
imp 1618 89
imp 1021 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
all 1627
= 1006 17
imp 1629 89
all 1630
imp 1631 89
= 1006 5
imp 1633 89
all 1634
imp 1635 89
imp 1632 1636
imp 1550 1637
all 1638
all 1639
= 5 0
= 1 17
imp 1641 1642
+ 70 5
= 1644 117
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 384 1649
imp 1650 89
imp 230 1651
imp 1652 89
imp 1643 1653
imp 1654 89
imp 230 384
imp 1655 1656
all 1657
all 1658
all 1659
imp 761 381
= 118 173
imp 1662 89
all 1663
imp 1664 89
imp 1665 196
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1669 428
imp 498 1670
imp 773 1671
all 1672
all 1673
all 1674
all 1675
+ 69 1
= 1677 117
imp 1678 89
imp 428 1679
imp 1680 89
imp 1681 787
all 1682
all 1683
all 1684
all 1685
= 670 17
imp 1687 89
all 1688
imp 1689 89
imp 1690 1642
imp 1655 1691
all 1692
all 1693
all 1694
* 517 517
= 1006 1696
imp 1697 89
all 1698
imp 1699 89
+ 1005 117
* 369 369
= 1701 1702
imp 1700 1703
+ 1696 1
= 1705 1005
imp 1706 89
all 1707
imp 1708 89
= 117 0
imp 1709 1710
imp 1711 89
imp 1704 1712
imp 1713 89
+ 1005 17
= 1715 132
imp 1497 1716
+ 369 1
= 1718 1005
imp 1719 89
all 1720
imp 1721 89
imp 1722 755
imp 1723 89
imp 1717 1724
imp 1725 89
= 132 0
imp 1727 756
* 369 1
+ 1729 17
= 1730 132
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 516 1735
imp 1736 89
imp 1484 1737
imp 1738 89
imp 1728 1739
imp 1740 89
+ 1702 17
= 1 1742
imp 1727 1743
+ 1729 5
+ 1696 117
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 735 1751
imp 1752 89
imp 1484 1753
imp 1754 89
imp 1744 1755
imp 1756 89
imp 1757 109
imp 1741 1758
imp 1726 1759
imp 1714 1760
imp 1700 1761
imp 1497 1762
all 1763
all 1764
all 1765
all 1766
all 1767
all 1768
= 8 0
imp 1770 89
all 1771
imp 1772 89
imp 1773 196
all 1774
= 243 18
imp 1776 89
all 1777
imp 1778 89
= 243 5
imp 1780 89
all 1781
imp 1782 89
imp 1779 1783
imp 247 1784
all 1785
all 1786
all 1787
imp 1779 247
imp 1783 1789
all 1790
all 1791
all 1792
+ 17 153
+ 0 243
= 1794 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 1213
all 1803
all 1804
+ 17 132
* 369 5
+ 1806 1807
+ 17 117
+ 1809 1729
= 1808 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
+ 132 1807
+ 117 1729
= 1818 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1817 1826
all 1827
all 1828
all 1829
all 1830
+ 117 736
* 132 1
+ 17 1833
= 1832 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
+ 17 736
+ 117 1833
= 1842 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1841 1850
all 1851
all 1852
all 1853
imp 1826 1817
all 1855
all 1856
all 1857
all 1858
imp 1213 1802
all 1860
all 1861
+ 117 17
+ 1863 1833
= 1832 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 1783
imp 1783 1871
imp 1873 89
imp 1872 1874
imp 1875 89
all 1876
all 1877
all 1878
+ 1809 1
= 1880 5
imp 1881 89
all 1882
imp 1883 89
imp 191 1884
imp 1841 1885
all 1886
all 1887
all 1888
+ 5 117
= 174 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 113
imp 1841 1895
all 1896
all 1897
all 1898
imp 428 109
imp 761 1900
imp 1841 1901
all 1902
all 1903
all 1904
+ 117 1807
+ 17 1729
= 1906 1907
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
= 1818 1907
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1914 1921
imp 1826 1922
all 1923
all 1924
all 1925
all 1926
imp 1681 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 234 1933
all 1934
all 1935
imp 755 1641
= 7 132
imp 1938 89
all 1939
imp 1940 89
+ 353 1
= 1942 132
imp 1943 89
imp 1941 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 498 1949
imp 1950 89
imp 1937 1951
imp 1952 89
imp 1681 1953
all 1954
all 1955
all 1956
all 1957
imp 1641 196
imp 230 1930
imp 1960 89
imp 1959 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
all 1966
all 1967
imp 787 1681
imp 1953 1969
imp 498 1970
all 1971
all 1972
all 1973
all 1974
imp 787 1678
imp 1953 1976
all 1977
all 1978
all 1979
all 1980
+ 132 243
= 1794 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1655 1989
all 1990
all 1991
all 1992
+ 17 243
= 1794 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
all 2001
all 2002
* 0 5
+ 117 2004
+ 17 48
= 2005 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 109
imp 109 2013
imp 2015 89
imp 2014 2016
imp 2017 89
all 2018
all 2019
imp 1727 1642
= 1745 117
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 735 2026
imp 2027 89
imp 1484 2028
imp 2029 89
imp 2021 2030
imp 2031 89
* 517 5
+ 369 2033
* 517 1
+ 132 2035
= 2034 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 109
imp 109 2043
imp 2045 89
imp 2044 2046
imp 2047 89
imp 2032 2048
imp 1741 2049
all 2050
all 2051
all 2052
all 2053
all 2054
+ 138 1807
+ 1863 1729
= 2056 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 1826 2064
all 2065
all 2066
all 2067
all 2068
= 132 369
imp 755 2070
+ 568 1
= 2072 117
imp 2073 89
all 2074
imp 2075 89
+ 243 369
= 2077 517
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 498 2084
imp 2085 89
imp 2071 2086
imp 2087 89
+ 369 117
= 5 2089
imp 755 2090
= 762 1393
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 761 2096
imp 2097 89
imp 498 2098
imp 2099 89
imp 2091 2100
imp 2101 89
+ 132 117
= 1 2103
imp 755 2104
+ 369 132
= 776 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 428 2111
imp 2112 89
imp 498 2113
imp 2114 89
imp 2105 2115
imp 2116 89
imp 2117 109
imp 2102 2118
imp 2088 2119
all 2120
all 2121
all 2122
all 2123
all 2124
all 2125
+ 151 1807
+ 353 1729
= 2127 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 1826 2135
all 2136
all 2137
all 2138
all 2139
* 17 132
+ 2141 1807
* 17 117
+ 2143 1729
= 2142 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 1826 2151
all 2152
all 2153
all 2154
all 2155
+ 117 2033
+ 17 2035
= 2157 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
+ 1390 2033
+ 151 2035
= 2166 2167
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2165 2174
imp 2043 2175
all 2176
all 2177
all 2178
all 2179
all 2180
+ 1702 117
= 5 2182
imp 755 2183
+ 1696 132
= 762 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 761 2190
imp 2191 89
imp 498 2192
imp 2193 89
imp 2184 2194
imp 2195 89
* 132 132
+ 2197 117
= 1 2198
imp 755 2199
+ 1702 132
= 776 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 428 2206
imp 2207 89
imp 498 2208
imp 2209 89
imp 2200 2210
imp 2211 89
imp 2212 109
imp 2196 2213
imp 2088 2214
all 2215
all 2216
all 2217
all 2218
all 2219
all 2220
imp 1655 89
all 2222
imp 2223 89
all 2224
all 2225
= 1701 132
imp 1497 2227
imp 1722 1710
imp 2229 89
imp 2228 2230
imp 2231 89
s 1600
= 17 2233
imp 1727 2234
+ 1729 117
= 2236 2233
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 725 2241
imp 2242 89
imp 1484 2243
imp 2244 89
imp 2235 2245
imp 2246 89
s 2233
+ 2248 1
= 2249 796
imp 2250 89
all 2251
imp 2252 89
+ 802 2233
= 801 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2253 2259
imp 2260 89
= 1006 861
imp 2262 89
all 2263
imp 2264 89
= 1006 344
imp 2265 2266
+ 861 1
= 2268 1005
imp 2269 89
all 2270
imp 2271 89
imp 2272 196
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2265 891
imp 2277 89
imp 2278 89
imp 2276 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 846 2284
imp 829 2285
all 2286
all 2287
= 1 5
imp 1727 2289
= 1745 17
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 735 2295
imp 2296 89
imp 1484 2297
imp 2298 89
imp 2290 2299
imp 2300 89
imp 971 2301
imp 956 2302
imp 940 2303
imp 2288 2304
imp 825 2305
imp 2261 2306
imp 2247 2307
imp 2232 2308
imp 1497 2309
all 2310
all 2311
all 2312
all 2313
all 2314
all 2315
all 2316
all 2317
all 2318
all 2319
+ 1600 1
= 2321 5
imp 2322 89
all 2323
imp 2324 89
imp 1632 2325
imp 1550 2326
all 2327
all 2328
imp 793 89
imp 2329 2330
imp 2331 89
imp 2332 89
imp 2320 2333
imp 2334 89
imp 2335 89
imp 2221 2336
imp 2337 89
imp 2338 89
imp 2126 2339
imp 2340 89
imp 2341 89
imp 1769 2342
imp 2343 89
imp 2344 89
imp 1695 2345
imp 2346 89
imp 2347 89
imp 1676 2348
imp 2349 89
imp 2350 89
imp 1660 2351
imp 2352 89
imp 2353 89
imp 1640 2354
imp 2355 89
imp 2356 89
imp 1554 2357
imp 2358 89
imp 2359 89
imp 987 2360
imp 2361 89
hyp
mp 721 2363 2363
mp 987 2363 2363
mp 1554 2363 2363
mp 1640 2363 2363
mp 1660 2363 2363
mp 1676 2363 2363
mp 1695 2363 2363
mp 1769 2363 2363
mp 2126 2363 2363
mp 2221 2363 2363
mp 2320 2363 2363
mp 2329 2363 2363
mp 793 2375 2363
intro 2376
mp 2332 2374 2377
intro 2378
mp 2335 2373 2379
intro 2380
mp 2338 2372 2381
intro 2382
mp 2341 2371 2383
intro 2384
mp 2344 2370 2385
intro 2386
mp 2347 2369 2387
intro 2388
mp 2350 2368 2389
intro 2390
mp 2353 2367 2391
intro 2392
mp 2356 2366 2393
intro 2394
mp 2359 2365 2395
intro 2396
mp 2362 2364 2397
intro 2398
intro 2399
+ 2233 1
= 2401 6
imp 2402 89
all 2403
imp 2404 89
imp 2405 2325
spec 257 1600 2363
spec 2406 1 2407
imp 1593 1522
all 2409
all 2410
= 2249 1602
imp 2412 89
all 2413
imp 2414 89
+ 1607 2233
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2415 2421
imp 2422 89
imp 2423 89
imp 2411 2424
imp 2425 89
imp 2426 89
imp 1021 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
= 221 1005
imp 2436 89
all 2437
imp 2438 89
= 1006 117
imp 2440 89
all 2441
imp 2442 89
imp 1131 1522
all 2444
all 2445
imp 2446 1166
imp 2447 89
imp 2448 89
imp 1021 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
= 2401 5
imp 2458 89
all 2459
imp 2460 89
imp 2457 2461
imp 2435 2462
imp 2443 2463
imp 2439 2464
= 1006 132
imp 2466 89
all 2467
imp 2468 89
= 567 1602
imp 2470 89
all 2471
imp 2472 89
+ 1607 132
= 17 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2473 2479
imp 2480 89
imp 2481 89
imp 2411 2482
imp 2483 89
imp 2484 89
imp 1021 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 829 1522
all 2494
all 2495
= 670 1433
imp 2497 89
all 2498
imp 2499 89
+ 1438 117
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
imp 2508 89
imp 2496 2509
imp 2510 89
imp 2511 89
imp 1021 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 113
imp 2493 2521
imp 2469 2522
imp 2439 2523
all 2524
imp 2457 113
imp 2493 2526
imp 2443 2527
imp 2439 2528
all 2529
all 2530
imp 2496 1447
imp 2532 89
imp 2533 89
imp 1021 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 2526
imp 137 2543
imp 2439 2544
all 2545
all 2546
all 2547
spec 1492 1005 2363
spec 2548 1005 2549
spec 2531 5 2550
spec 2525 2233 2551
spec 2465 198 2552
spec 225 51 2363
mp 2439 2553 2554
mp 1632 2555 2363
= 670 1602
imp 2557 89
all 2558
imp 2559 89
+ 1607 117
= 17 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2560 2566
imp 2567 89
imp 2568 89
imp 2411 2569
imp 2570 89
imp 2571 89
imp 1021 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
* 1005 1005
= 2581 1
+ 51 51
+ 51 2583
+ 51 2584
= 1 2233
= 2233 1
+ 2584 51
= 2588 1
+ 2583 51
+ 51 2590
= 2591 221
+ 2583 1
+ 51 221
= 2593 2594
+ 51 5
+ 2596 1
+ 51 8
= 2597 2598
all 2599
spec 23 51 2363
spec 2600 51 2601
spec 2595 51 2602
refl 2591
law 2604
subst 2592 2590 2584 2603 2605
+ 2584 1
+ 51 2593
= 2607 2608
spec 2600 2583 2601
spec 2609 51 2610
subst 2589 2591 2585 2606 2611
s 2584
= 1 2588
+ 2584 0
s 2615
= 2616 198
add0 2584
law 2618
refl 2616
law 2620
subst 2617 2615 2584 2619 2621
addS 2584 0
law 2623
subst 2589 2616 2613 2622 2624
refl 2588
law 2626
subst 2614 2588 2613 2625 2627
= 2233 198
= 1600 1
s 2583
= 1 2590
= 2590 1
+ 2583 0
s 2634
= 2635 198
add0 2583
law 2637
refl 2635
law 2639
subst 2636 2634 2583 2638 2640
addS 2583 0
law 2642
subst 2633 2635 2631 2641 2643
refl 2590
law 2645
subst 2632 2590 2631 2644 2646
= 1600 198
= 1 2583
= 2583 1
+ 51 0
s 2651
= 2652 198
add0 51
law 2654
refl 2652
law 2656
subst 2653 2651 51 2655 2657
addS 51 0
law 2659
subst 2650 2652 1005 2658 2660
refl 2583
law 2662
subst 2649 2583 1005 2661 2663
refl 1600
law 2665
subst 2648 1005 2583 2664 2666
subst 2630 2631 2590 2647 2667
subst 2630 2590 2584 2603 2668
refl 2233
law 2670
subst 2629 1600 2584 2669 2671
subst 2587 2613 2588 2628 2672
subst 2587 2588 2585 2612 2673
subst 2586 2233 2585 2674 2671
* 2583 2583
= 2676 1
+ 2583 2583
spec 2595 2583 2602
* 51 2583
+ 2680 2680
= 2681 1
+ 2583 2680
= 2683 2593
= 2680 1
* 51 51
+ 2686 2686
= 2687 1
+ 51 2686
= 2689 221
spec 56 51 2363
refl 2689
law 2692
subst 2690 2686 51 2691 2693
+ 1 2686
= 2687 2695
refl 2687
law 2697
subst 2696 2686 51 2691 2698
subst 2688 2689 2583 2694 2699
* 51 221
+ 2686 55
= 2701 2702
* 51 8
+ 1007 55
= 2704 2705
all 2706
spec 74 51 2363
spec 2707 51 2708
spec 2703 51 2709
subst 2685 2687 2583 2700 2710
refl 2683
law 2712
subst 2684 2680 2583 2711 2713
+ 1 2680
= 2681 2715
refl 2681
law 2717
subst 2716 2680 2583 2711 2718
subst 2682 2683 2678 2714 2719
* 2583 1
+ 55 55
= 2721 2722
* 2596 1
+ 55 59
= 2724 2725
all 2726
spec 80 51 2363
spec 2727 51 2728
spec 2723 2583 2729
subst 2677 2681 2678 2720 2730
subst 2677 2678 2585 2679 2731
* 2583 1005
= 2733 2721
refl 2733
law 2735
subst 2734 1005 2583 2664 2736
* 1 1005
= 2581 2738
refl 2581
law 2740
subst 2739 1005 2583 2664 2741
subst 2582 2733 2676 2737 2742
subst 2582 2676 2585 2732 2743
subst 2582 2585 2233 2675 2744
spec 1627 1005 2363
subst 2580 2581 2233 2745 2746
mp 2435 2556 2747
mp 1550 2748 2363
mp 2405 2408 2749
intro 2750
intro 2751
gen 2752
gen 2753
mp 2329 2400 2754
intro 2755
s 524
* 2757 801
s 2758
= 670 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 117
= 830 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
* 2757 695
s 2773
= 7 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 5
= 794 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
= 369 0
imp 2788 1642
= 221 517
imp 2790 89
all 2791
imp 2792 89
= 7 517
imp 2794 89
all 2795
imp 2796 89
+ 2035 5
= 2798 117
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2793 2805
imp 2806 89
imp 2789 2807
imp 2808 89
imp 2787 2809
imp 2772 2810
s 695
* 2812 830
s 2813
= 174 2814
imp 2815 89
all 2816
imp 2817 89
* 1 2814
+ 2819 17
= 837 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
* 2812 794
s 2828
= 7 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 5
= 801 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
= 517 0
imp 2843 2289
= 221 524
imp 2845 89
all 2846
imp 2847 89
= 7 524
imp 2849 89
all 2850
imp 2851 89
* 524 1
+ 2853 5
= 2854 17
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2848 2861
imp 2862 89
imp 2844 2863
imp 2864 89
imp 2842 2865
imp 2827 2866
all 2867
+ 517 1
= 2869 517
imp 2870 89
all 2871
imp 2872 89
= 8 524
imp 2874 89
all 2875
imp 2876 89
* 288 837
s 2878
= 174 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 17
= 881 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
* 288 801
s 2893
= 7 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 5
= 830 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 847 2289
= 860 17
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 858 2913
imp 2914 89
imp 854 2915
imp 2916 89
imp 2908 2917
imp 2918 89
imp 2907 2919
imp 2892 2920
all 2921
all 2922
imp 2877 2923
= 174 876
imp 2925 89
all 2926
imp 2927 89
+ 882 17
= 881 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 930 2919
imp 2936 2937
all 2938
all 2939
imp 2852 2940
imp 2924 2941
all 2942
= 2 517
imp 2944 89
all 2945
imp 2946 89
* 51 830
s 2948
= 174 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 17
= 837 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
= 7 796
imp 2963 89
all 2964
imp 2965 89
+ 802 5
= 801 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 2974 2865
imp 2962 2975
all 2976
all 2977
imp 2947 2978
ind 2924
imp 847 1642
= 860 117
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 858 2986
imp 2987 89
imp 854 2988
imp 2989 89
imp 2981 2990
imp 2991 89
= 2072 796
imp 2993 89
all 2994
imp 2995 89
+ 802 369
= 801 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2996 3002
imp 3003 89
* 51 801
s 3005
= 174 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 17
= 830 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
= 7 3006
imp 3020 89
all 3021
imp 3022 89
+ 3011 5
= 830 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 109
imp 3019 3032
= 7 2949
imp 3034 89
all 3035
imp 3036 89
+ 2954 5
= 837 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3037 3043
imp 3044 89
imp 3045 109
imp 2962 3046
all 3047
= 7 2879
imp 3049 89
all 3050
imp 3051 89
+ 2884 5
= 881 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3052 3058
imp 3059 89
imp 3060 109
imp 2892 3061
all 3062
all 3063
v n14
= 3065 467
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 465 3070
imp 3071 89
= 3065 622
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 621 3077
imp 3078 89
imp 3079 109
imp 3072 3080
all 3081
all 3082
all 3083
spec 635 794 2363
spec 3084 695 3085
spec 3064 0 3086
spec 3048 1 3087
spec 3033 132 3088
mp 2974 3089 2363
mp 3004 3090 2363
refl 1
law 3092
subst 2289 1 132 3091 3093
= 369 1
imp 847 3095
+ 941 1
= 3097 695
imp 3098 89
all 3099
imp 3100 89
+ 859 517
= 3102 5
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
imp 3101 3107
imp 3108 89
imp 854 3109
imp 3110 89
imp 3096 3111
imp 3112 89
= 2249 2949
imp 3114 89
all 3115
imp 3116 89
+ 2954 2233
= 837 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
* 51 837
s 3126
= 670 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 117
= 881 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
= 7 3127
imp 3141 89
all 3142
imp 3143 89
+ 3132 5
= 881 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 743
imp 3140 3153
* 51 881
s 3155
= 174 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 17
= 3065 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
= 7 3156
imp 3170 89
all 3171
imp 3172 89
+ 3161 5
= 3065 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
imp 3181 109
imp 3169 3182
all 3183
* 288 3065
s 3185
= 174 3186
imp 3187 89
all 3188
imp 3189 89
v n15
* 1 3186
+ 3192 17
= 3191 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3190 3198
imp 3199 89
= 7 3186
imp 3201 89
all 3202
imp 3203 89
+ 3192 5
= 3191 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3204 3210
imp 3211 89
imp 3212 109
imp 3200 3213
all 3214
all 3215
v n16
= 3217 467
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 465 3222
imp 3223 89
= 3217 622
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 621 3229
imp 3230 89
imp 3231 109
imp 3224 3232
all 3233
all 3234
all 3235
spec 635 830 2363
spec 3236 801 3237
spec 3216 0 3238
spec 3184 5 3239
spec 3154 2233 3240
mp 2962 3241 2363
mp 3125 3242 2363
refl 5
law 3244
subst 1642 5 2233 3243 3245
subst 3113 2233 5 3246 2363
subst 2992 132 1 3094 3247
intro 3248
intro 3249
gen 3250
gen 3251
intro 3252
mp 2979 2980 3253
* 566 881
s 3255
= 7 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 5
= 3065 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
imp 3269 89
all 3270
* 173 3065
s 3272
= 7 3273
imp 3274 89
all 3275
imp 3276 89
* 1 3273
+ 3278 5
= 3191 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
= 3217 323
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 312 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
all 3299
spec 340 837 2363
spec 3300 830 3301
spec 3289 17 3302
= 695 0
= 5 17
imp 3304 3305
= 221 794
imp 3307 89
all 3308
imp 3309 89
= 174 794
imp 3311 89
all 3312
imp 3313 89
* 794 1
+ 3315 17
= 3316 117
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
imp 3310 3323
imp 3324 89
imp 3306 3325
imp 3326 89
* 568 837
s 3328
= 7 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 5
= 881 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
all 3343
* 173 881
s 3345
= 7 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 5
= 3065 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
= 3191 323
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 312 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
all 3372
spec 340 830 2363
spec 3373 801 3374
spec 3362 117 3375
= 794 0
= 17 117
imp 3377 3378
= 221 801
imp 3380 89
all 3381
imp 3382 89
= 670 801
imp 3384 89
all 3385
imp 3386 89
* 801 1
+ 3388 117
= 3389 132
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 3383 3396
imp 3397 89
imp 3379 3398
imp 3399 89
= 1006 1597
imp 3401 89
all 3402
imp 3403 89
imp 3404 2262
+ 1597 1
= 3406 1005
imp 3407 89
all 3408
imp 3409 89
imp 3410 196
imp 3411 89
imp 3405 3412
imp 3413 89
s 941
* 3415 3191
s 3416
= 7 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 5
= 3217 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
imp 3430 89
imp 3404 3431
imp 3432 89
imp 3433 89
imp 3414 3434
imp 3435 89
imp 3436 89
all 3437
* 568 3065
s 3439
= 174 3440
imp 3441 89
all 3442
imp 3443 89
* 1 3440
+ 3445 17
= 3191 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 3444 3451
imp 3452 89
= 2072 830
imp 3454 89
all 3455
imp 3456 89
= 3097 837
imp 3458 89
all 3459
imp 3460 89
* 941 3191
s 3462
= 7 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 5
= 3217 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
s 2757
* 3477 3217
s 3478
= 7 3479
imp 3480 89
all 3481
imp 3482 89
v n17
* 1 3479
+ 3485 5
= 3484 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3483 3491
imp 3492 89
imp 3493 89
imp 2265 3494
imp 3495 89
imp 3496 89
imp 2276 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3476 3502
imp 3461 3503
= 174 881
imp 3505 89
all 3506
imp 3507 89
* 173 3217
s 3509
= 7 3510
imp 3511 89
all 3512
imp 3513 89
* 1 3510
+ 3515 5
= 3484 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3514 3521
imp 3522 89
* 874 3484
s 3524
= 7 3525
imp 3526 89
all 3527
imp 3528 89
v n18
* 1 3525
+ 3531 5
= 3530 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3529 3537
imp 3538 89
imp 3539 89
imp 2265 3540
imp 3541 89
imp 3542 89
imp 2276 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3523 3548
imp 3508 3549
all 3550
spec 3551 132 2363
spec 3504 5 3552
mp 3457 3553 2363
mp 3453 3554 2363
= 801 0
= 117 132
imp 3556 3557
= 221 830
imp 3559 89
all 3560
imp 3561 89
= 567 830
imp 3563 89
all 3564
imp 3565 89
* 830 1
+ 3567 132
= 3568 369
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3566 3573
imp 3574 89
imp 3562 3575
imp 3576 89
imp 3558 3577
imp 3578 89
= 830 0
+ 861 801
= 1 3581
imp 3580 3582
= 221 837
imp 3584 89
all 3585
imp 3586 89
= 7 837
imp 3588 89
all 3589
imp 3590 89
* 837 1
+ 3592 5
+ 1597 830
= 3593 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3591 3599
imp 3600 89
imp 3587 3601
imp 3602 89
imp 3583 3603
imp 3604 89
* 3477 3065
s 3606
= 7 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 5
= 3191 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
imp 3620 89
imp 3605 3621
imp 3622 89
imp 3623 89
all 3624
* 941 881
s 3626
= 174 3627
imp 3628 89
all 3629
imp 3630 89
* 1 3627
+ 3632 17
= 3065 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3631 3638
imp 3639 89
+ 2757 1
= 3641 881
imp 3642 89
all 3643
imp 3644 89
* 2757 3065
s 3646
= 7 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 5
= 3191 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
= 837 0
+ 344 830
= 1 3662
imp 3661 3663
= 221 881
imp 3665 89
all 3666
imp 3667 89
= 7 881
imp 3669 89
all 3670
imp 3671 89
* 881 1
+ 3673 5
+ 861 837
= 3674 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3672 3680
imp 3681 89
imp 3668 3682
imp 3683 89
imp 3664 3684
imp 3685 89
s 2812
* 3687 3191
s 3688
= 7 3689
imp 3690 89
all 3691
imp 3692 89
* 1 3689
+ 3694 5
= 3217 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3693 3700
imp 3701 89
imp 3702 89
imp 3686 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3660 3708
imp 3645 3709
= 174 3065
imp 3711 89
all 3712
imp 3713 89
* 173 3191
s 3715
= 7 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 5
= 3217 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
= 881 0
+ 344 837
= 1 3731
imp 3730 3732
= 221 3065
imp 3734 89
all 3735
imp 3736 89
= 7 3065
imp 3738 89
all 3739
imp 3740 89
* 3065 1
+ 3742 5
+ 861 881
= 3743 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
imp 3741 3749
imp 3750 89
imp 3737 3751
imp 3752 89
imp 3733 3753
imp 3754 89
* 874 3217
s 3756
= 7 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 5
= 3484 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
imp 3770 89
imp 3755 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3729 3776
imp 3714 3777
all 3778
spec 3779 369 2363
spec 3710 5 3780
mp 3461 3781 2363
mp 3640 3782 2363
imp 3580 2070
= 2072 837
imp 3785 89
all 3786
imp 3787 89
+ 3592 369
= 3789 517
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3587 3796
imp 3797 89
imp 3784 3798
imp 3799 89
imp 3661 1642
= 3674 117
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3672 3806
imp 3807 89
imp 3668 3808
imp 3809 89
imp 3801 3810
imp 3811 89
imp 3812 89
all 3813
imp 1641 774
= 1644 132
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 384 3820
imp 3821 89
imp 230 3822
imp 3823 89
imp 3815 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
spec 2225 5 2363
spec 3829 830 3830
= 369 517
imp 3661 3832
= 3097 881
imp 3834 89
all 3835
imp 3836 89
+ 3673 517
= 3838 524
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3837 3843
imp 3844 89
imp 3668 3845
imp 3846 89
imp 3833 3847
imp 3848 89
+ 1702 837
= 1 3850
imp 3730 3851
+ 1696 881
= 3743 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3741 3858
imp 3859 89
imp 3737 3860
imp 3861 89
imp 3852 3862
imp 3863 89
imp 3864 89
all 3865
= 1 3853
imp 1641 3867
* 524 524
+ 3869 3065
= 1644 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
imp 384 3875
imp 3876 89
imp 230 3877
imp 3878 89
imp 3868 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
+ 2197 830
spec 2225 3885 2363
spec 3884 837 3886
= 517 524
imp 3730 3888
= 3641 3065
imp 3890 89
all 3891
imp 3892 89
+ 3742 524
= 3894 695
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3737 3901
imp 3902 89
imp 3889 3903
imp 3904 89
= 3065 0
= 524 1
imp 3906 3907
= 221 3191
imp 3909 89
all 3910
imp 3911 89
+ 2812 1
= 3913 3191
imp 3914 89
all 3915
imp 3916 89
* 3191 1
+ 3918 695
= 3919 5
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3917 3924
imp 3925 89
imp 3912 3926
imp 3927 89
imp 3908 3928
imp 3929 89
s 794
s 3931
* 3932 3530
s 3933
= 3913 3934
imp 3935 89
all 3936
imp 3937 89
v n19
* 1 3934
+ 3940 695
= 3939 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3938 3946
imp 3947 89
= 567 3934
imp 3949 89
all 3950
imp 3951 89
+ 3940 132
= 3939 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3952 3958
imp 3959 89
s 801
s 3961
* 3962 3939
s 3963
= 2072 3964
imp 3965 89
all 3966
imp 3967 89
v n20
* 1 3964
+ 3970 369
= 3969 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3968 3976
imp 3977 89
= 7 3964
imp 3979 89
all 3980
imp 3981 89
+ 3970 5
= 3969 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3982 3988
imp 3989 89
= 132 1
imp 3990 3991
imp 3978 3992
s 830
s 3994
* 3995 3969
s 3996
= 174 3997
imp 3998 89
all 3999
imp 4000 89
v n21
* 1 3997
+ 4003 17
= 4002 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4001 4009
imp 4010 89
= 7 3997
imp 4012 89
all 4013
imp 4014 89
+ 4003 5
= 4002 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 4023 109
imp 4011 4024
all 4025
* 288 4002
s 4027
= 174 4028
imp 4029 89
all 4030
imp 4031 89
v n22
* 1 4028
+ 4034 17
= 4033 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4032 4040
imp 4041 89
= 7 4028
imp 4043 89
all 4044
imp 4045 89
+ 4034 5
= 4033 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 109
imp 4042 4055
all 4056
all 4057
v n23
= 4059 467
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 465 4064
imp 4065 89
= 4059 622
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 621 4071
imp 4072 89
imp 4073 109
imp 4066 4074
all 4075
all 4076
all 4077
spec 635 3530 2363
spec 4078 3484 4079
spec 4058 2812 4080
spec 4026 117 4081
spec 3993 524 4082
mp 3960 4083 2363
mp 3948 4084 2363
= 1 132
imp 3906 4086
= 7 3191
imp 4088 89
all 4089
imp 4090 89
+ 3918 5
= 4092 369
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 3912 4099
imp 4100 89
imp 4087 4101
imp 4102 89
* 3932 3217
s 4104
= 3641 4105
imp 4106 89
all 4107
imp 4108 89
* 1 4105
+ 4110 524
= 3484 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4109 4116
imp 4117 89
= 670 4105
imp 4119 89
all 4120
imp 4121 89
+ 4110 117
= 3484 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
* 3962 3484
s 4131
= 567 4132
imp 4133 89
all 4134
imp 4135 89
* 1 4132
+ 4137 132
= 3530 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4136 4143
imp 4144 89
= 7 4132
imp 4146 89
all 4147
imp 4148 89
+ 4137 5
= 3530 4150
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 4149 4155
imp 4156 89
= 117 1
imp 4157 4158
imp 4145 4159
* 3995 3530
s 4161
= 174 4162
imp 4163 89
all 4164
imp 4165 89
* 1 4162
+ 4167 17
= 3939 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4166 4173
imp 4174 89
= 7 4162
imp 4176 89
all 4177
imp 4178 89
+ 4167 5
= 3939 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 109
imp 4175 4188
all 4189
* 288 3939
s 4191
= 174 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 17
= 3969 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
= 7 4192
imp 4206 89
all 4207
imp 4208 89
+ 4197 5
= 3969 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4217 109
imp 4205 4218
all 4219
all 4220
= 4002 467
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 465 4226
imp 4227 89
= 4002 622
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 621 4233
imp 4234 89
imp 4235 109
imp 4228 4236
all 4237
all 4238
all 4239
spec 635 3217 2363
spec 4240 3191 4241
spec 4221 2812 4242
spec 4190 17 4243
spec 4160 517 4244
mp 4130 4245 2363
mp 4118 4246 2363
+ 2197 837
= 17 4248
imp 3730 4249
= 670 3065
imp 4251 89
all 4252
imp 4253 89
+ 3742 117
+ 1702 881
= 4255 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
imp 3737 4263
imp 4264 89
imp 4250 4265
imp 4266 89
imp 3730 2070
= 2072 3065
imp 4269 89
all 4270
imp 4271 89
+ 3742 369
= 4273 517
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4272 4278
imp 4279 89
imp 3737 4280
imp 4281 89
imp 4268 4282
imp 4283 89
imp 3906 3832
= 3097 3191
imp 4286 89
all 4287
imp 4288 89
+ 3918 517
= 4290 524
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
imp 4289 4295
imp 4296 89
imp 3912 4297
imp 4298 89
imp 4285 4299
imp 4300 89
= 5 3853
imp 3906 4302
= 174 3191
imp 4304 89
all 4305
imp 4306 89
+ 3918 17
= 4308 3870
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4307 4313
imp 4314 89
imp 3912 4315
imp 4316 89
imp 4303 4317
imp 4318 89
= 1 4256
imp 3906 4320
+ 1696 3065
= 4092 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4091 4327
imp 4328 89
imp 3912 4329
imp 4330 89
imp 4321 4331
imp 4332 89
imp 4333 109
imp 4319 4334
imp 4301 4335
= 3191 0
imp 4337 3888
= 221 3217
imp 4339 89
all 4340
imp 4341 89
= 3641 3217
imp 4343 89
all 4344
imp 4345 89
* 3217 1
+ 4347 524
= 4348 695
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4342 4355
imp 4356 89
imp 4338 4357
imp 4358 89
= 5 3870
imp 4337 4360
= 174 3217
imp 4362 89
all 4363
imp 4364 89
+ 4347 17
* 695 695
+ 4367 3191
= 4366 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4365 4373
imp 4374 89
imp 4342 4375
imp 4376 89
imp 4361 4377
imp 4378 89
= 1 4322
imp 4337 4380
= 7 3217
imp 4382 89
all 4383
imp 4384 89
+ 4347 5
+ 3869 3191
= 4386 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
imp 4342 4394
imp 4395 89
imp 4381 4396
imp 4397 89
imp 4398 109
imp 4379 4399
imp 4359 4400
all 4401
= 524 695
imp 755 4403
= 3913 117
imp 4405 89
all 4406
imp 4407 89
+ 243 695
= 4409 794
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 498 4416
imp 4417 89
imp 4404 4418
imp 4419 89
= 5 4368
imp 755 4421
* 794 794
+ 4423 3217
= 762 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 761 4429
imp 4430 89
imp 498 4431
imp 4432 89
imp 4422 4433
imp 4434 89
= 1 4387
imp 755 4436
+ 4367 3217
= 776 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 428 4443
imp 4444 89
imp 498 4445
imp 4446 89
imp 4437 4447
imp 4448 89
imp 4449 109
imp 4435 4450
imp 4420 4451
all 4452
all 4453
= 695 794
imp 755 4455
+ 3931 1
= 4457 117
imp 4458 89
all 4459
imp 4460 89
+ 243 794
= 4462 801
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 498 4469
imp 4470 89
imp 4456 4471
imp 4472 89
+ 4423 117
= 5 4474
imp 755 4475
* 801 801
+ 4477 132
= 762 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 761 4483
imp 4484 89
imp 498 4485
imp 4486 89
imp 4476 4487
imp 4488 89
+ 4367 117
= 1 4490
imp 755 4491
+ 4423 132
= 776 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 428 4498
imp 4499 89
imp 498 4500
imp 4501 89
imp 4492 4502
imp 4503 89
imp 4504 109
imp 4489 4505
imp 4473 4506
all 4507
all 4508
all 4509
= 132 801
imp 755 4511
= 2077 830
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 2076 4517
imp 4518 89
imp 498 4519
imp 4520 89
imp 4512 4521
imp 4522 89
+ 4477 117
= 5 4524
imp 755 4525
* 830 830
+ 4527 132
= 762 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 761 4533
imp 4534 89
imp 498 4535
imp 4536 89
imp 4526 4537
imp 4538 89
imp 4539 2213
imp 4523 4540
all 4541
all 4542
all 4543
all 4544
spec 2220 369 2363
spec 4545 132 4546
spec 4510 837 4547
spec 4454 881 4548
spec 4402 1 4549
spec 4336 17 4550
* 3931 3217
s 4552
= 2072 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 369
= 3484 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
* 3931 3530
s 4567
= 3097 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 517
= 3939 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
* 3961 3939
s 4582
= 3641 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 524
= 3969 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
* 3961 3484
s 4597
= 7 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 5
= 3530 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
= 1 517
imp 3906 4612
= 4092 524
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4091 4618
imp 4619 89
imp 3912 4620
imp 4621 89
imp 4613 4622
imp 4623 89
imp 4611 4624
imp 4596 4625
* 3994 3969
s 4627
= 174 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 17
= 4002 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
* 3994 3530
s 4642
= 7 4643
imp 4644 89
all 4645
imp 4646 89
* 1 4643
+ 4648 5
= 3939 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4647 4654
imp 4655 89
imp 4337 2289
= 4386 17
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4385 4662
imp 4663 89
imp 4342 4664
imp 4665 89
imp 4657 4666
imp 4667 89
imp 4656 4668
imp 4641 4669
all 4670
+ 794 1
= 4672 3191
imp 4673 89
all 4674
imp 4675 89
= 4457 3191
imp 4677 89
all 4678
imp 4679 89
= 4672 3931
imp 4681 89
all 4682
imp 4683 89
+ 801 1
= 4685 3961
imp 4686 89
all 4687
imp 4688 89
+ 3961 1
= 4690 5
imp 4691 89
all 4692
imp 4693 89
= 4685 5
imp 4695 89
all 4696
imp 4697 89
imp 4694 4698
imp 4689 4699
+ 830 1
= 4701 17
imp 4702 89
all 4703
imp 4704 89
= 4701 5
imp 4706 89
all 4707
imp 4708 89
imp 113 4709
imp 4705 4710
all 4711
spec 130 695 2363
spec 4712 2812 4713
spec 4700 3065 4714
spec 107 695 2363
mp 4684 4715 4716
mp 4680 4717 2363
mp 4676 2363 4718
spec 4671 369 4719
spec 4626 132 4720
mp 4581 4721 2363
mp 4566 4722 2363
mp 4284 4551 4723
mp 3864 4724 2363
mp 4267 4725 2363
imp 3730 756
+ 3742 17
= 4728 132
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 3714 4733
imp 4734 89
imp 3737 4735
imp 4736 89
imp 4727 4737
imp 4738 89
= 1006 3065
imp 4740 89
all 4741
imp 4742 89
+ 1005 837
= 4744 881
imp 4743 4745
+ 3065 1
= 4747 1005
imp 4748 89
all 4749
imp 4750 89
imp 4751 3661
imp 4752 89
imp 4746 4753
imp 4754 89
= 1006 3191
imp 4756 89
all 4757
imp 4758 89
= 1006 3869
imp 4760 89
all 4761
imp 4762 89
+ 1005 132
= 4764 1696
imp 4763 4765
+ 3869 1
= 4767 1005
imp 4768 89
all 4769
imp 4770 89
imp 4771 1727
imp 4772 89
imp 4766 4773
imp 4774 89
+ 1005 881
= 4776 3065
imp 4759 4777
+ 3191 1
= 4779 1005
imp 4780 89
all 4781
imp 4782 89
imp 4783 3730
imp 4784 89
imp 4778 4785
imp 4786 89
= 17 132
imp 3906 4788
= 670 3191
imp 4790 89
all 4791
imp 4792 89
+ 3918 117
= 4794 369
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4793 4799
imp 4800 89
imp 3912 4801
imp 4802 89
imp 4789 4803
imp 4804 89
imp 3906 3867
= 4092 3870
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4091 4811
imp 4812 89
imp 3912 4813
imp 4814 89
imp 4806 4815
imp 4816 89
imp 4817 743
imp 4805 4818
imp 4787 4819
imp 4775 4820
imp 4763 4821
imp 4759 4822
= 1006 3217
imp 4824 89
all 4825
imp 4826 89
= 1006 4367
imp 4828 89
all 4829
imp 4830 89
+ 1005 369
= 4832 3869
imp 4831 4833
+ 4367 1
= 4835 1005
imp 4836 89
all 4837
imp 4838 89
imp 4839 2788
imp 4840 89
imp 4834 4841
imp 4842 89
+ 1005 3065
= 4844 3191
imp 4827 4845
+ 3217 1
= 4847 1005
imp 4848 89
all 4849
imp 4850 89
imp 4851 3906
imp 4852 89
imp 4846 4853
imp 4854 89
= 5 369
imp 4337 4856
= 4366 517
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4365 4862
imp 4863 89
imp 4342 4864
imp 4865 89
imp 4857 4866
imp 4867 89
= 1 3870
imp 4337 4869
= 4386 4368
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4385 4875
imp 4876 89
imp 4342 4877
imp 4878 89
imp 4870 4879
imp 4880 89
imp 4881 109
imp 4868 4882
imp 4855 4883
imp 4843 4884
imp 4831 4885
imp 4827 4886
all 4887
= 1006 3484
imp 4889 89
all 4890
imp 4891 89
= 1006 4423
imp 4893 89
all 4894
imp 4895 89
+ 1005 517
= 4897 4367
imp 4896 4898
+ 4423 1
= 4900 1005
imp 4901 89
all 4902
imp 4903 89
imp 4904 2843
imp 4905 89
imp 4899 4906
imp 4907 89
= 1715 3217
imp 4892 4909
+ 3484 1
= 4911 1005
imp 4912 89
all 4913
imp 4914 89
imp 4915 755
imp 4916 89
imp 4910 4917
imp 4918 89
= 3217 0
= 5 517
imp 4920 4921
= 221 3484
imp 4923 89
all 4924
imp 4925 89
= 174 3484
imp 4927 89
all 4928
imp 4929 89
* 3484 1
+ 4931 17
= 4932 524
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
imp 4926 4939
imp 4940 89
imp 4922 4941
imp 4942 89
+ 4367 17
= 1 4944
imp 4920 4945
= 7 3484
imp 4947 89
all 4948
imp 4949 89
+ 4931 5
= 4951 4474
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4950 4956
imp 4957 89
imp 4926 4958
imp 4959 89
imp 4946 4960
imp 4961 89
imp 4962 109
imp 4943 4963
imp 4919 4964
imp 4908 4965
imp 4896 4966
imp 4892 4967
all 4968
all 4969
= 1006 3530
imp 4971 89
all 4972
imp 4973 89
= 1006 4477
imp 4975 89
all 4976
imp 4977 89
= 1701 4423
imp 4978 4979
+ 4477 1
= 4981 1005
imp 4982 89
all 4983
imp 4984 89
imp 4985 1710
imp 4986 89
imp 4980 4987
imp 4988 89
= 1715 3484
imp 4974 4990
+ 3530 1
= 4992 1005
imp 4993 89
all 4994
imp 4995 89
imp 4996 755
imp 4997 89
imp 4991 4998
imp 4999 89
= 3484 0
imp 5001 756
= 221 3530
imp 5003 89
all 5004
imp 5005 89
= 174 3530
imp 5007 89
all 5008
imp 5009 89
* 3530 1
+ 5011 17
= 5012 132
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
imp 5006 5019
imp 5020 89
imp 5002 5021
imp 5022 89
+ 4423 17
= 1 5024
imp 5001 5025
= 7 3530
imp 5027 89
all 5028
imp 5029 89
+ 5011 5
= 5031 4524
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5030 5036
imp 5037 89
imp 5006 5038
imp 5039 89
imp 5026 5040
imp 5041 89
imp 5042 109
imp 5023 5043
imp 5000 5044
imp 4989 5045
imp 4978 5046
imp 4974 5047
all 5048
all 5049
all 5050
= 1006 4527
imp 5052 89
all 5053
imp 5054 89
= 1701 4477
imp 5055 5056
+ 4527 1
= 5058 1005
imp 5059 89
all 5060
imp 5061 89
imp 5062 1710
imp 5063 89
imp 5057 5064
imp 5065 89
+ 4477 17
= 1 5067
imp 1727 5068
+ 4527 117
= 1745 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 735 5075
imp 5076 89
imp 1484 5077
imp 5078 89
imp 5069 5079
imp 5080 89
imp 5081 109
imp 1741 5082
imp 1726 5083
imp 5066 5084
imp 5055 5085
imp 1497 5086
all 5087
all 5088
all 5089
all 5090
spec 1768 369 2363
spec 5091 881 5092
spec 5051 117 5093
spec 4970 837 5094
spec 4888 5 5095
spec 4823 1 5096
mp 4743 5097 2363
mp 1700 5098 2363
mp 1714 5099 2363
mp 4755 5100 2363
mp 4739 5101 2363
mp 3864 5102 2363
subst 743 1 17 4726 5103
subst 4103 5 17 5104 2363
subst 4103 17 517 4247 5105
subst 3930 117 524 4085 5106
mp 3905 2363 5107
intro 5108
gen 5109
mp 3866 3887 5110
intro 5111
dne 5112
mp 3849 2363 5113
intro 5114
gen 5115
mp 3814 3831 5116
intro 5117
dne 5118
intro 5119
mp 3620 2363 2363
intro 5121
intro 5122
mp 3622 2363 5123
intro 5124
dne 5125
mp 3620 5120 5126
intro 5127
mp 3605 2363 2363
intro 5129
intro 5130
mp 3622 2363 5131
intro 5132
dne 5133
mp 3605 5128 5134
intro 5135
mp 3623 5136 2363
mp 3800 2363 5137
intro 5138
gen 5139
mp 3625 3783 5140
intro 5141
dne 5142
intro 5143
mp 3430 2363 2363
intro 5145
intro 5146
mp 3432 2363 5147
intro 5148
dne 5149
mp 3430 5144 5150
intro 5151
mp 3404 2363 2363
intro 5153
intro 5154
mp 3432 2363 5155
intro 5156
dne 5157
mp 3404 5152 5158
intro 5159
mp 3433 2363 2363
intro 5161
intro 5162
mp 3435 2363 5163
intro 5164
dne 5165
mp 3433 5160 5166
intro 5167
mp 3414 2363 2363
intro 5169
intro 5170
mp 3435 2363 5171
intro 5172
dne 5173
mp 3414 5168 5174
intro 5175
mp 3436 5176 2363
mp 3579 2363 5177
intro 5178
gen 5179
mp 3438 3555 5180
intro 5181
dne 5182
mp 3400 2363 5183
intro 5184
gen 5185
mp 3344 3376 5186
intro 5187
dne 5188
mp 3327 2363 5189
intro 5190
gen 5191
mp 3271 3303 5192
intro 5193
dne 5194
intro 5195
intro 5196
gen 5197
gen 5198
intro 5199
intro 5200
gen 5201
mp 2943 3254 5202
spec 2924 369 5203
spec 97 369 2363
mp 2873 5204 5205
spec 2868 5 5206
spec 2811 1 5207
mp 956 5208 2363
mp 971 5209 2363
intro 5210
intro 5211
intro 5212
intro 5213
intro 5214
intro 5215
intro 5216
intro 5217
intro 5218
gen 5219
gen 5220
gen 5221
gen 5222
gen 5223
gen 5224
gen 5225
gen 5226
gen 5227
gen 5228
mp 2320 2756 5229
intro 5230
= 1677 132
imp 5232 89
imp 428 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 234 5241
spec 1935 5 2363
spec 5242 1 5243
= 0 1
imp 5245 89
imp 5246 234
imp 102 5247
spec 215 0 2363
spec 5248 1 5249
spec 102 1 2363
mp 102 5250 5251
refl 0
law 5253
subst 196 0 1 2363 5254
mp 196 2363 5255
intro 5256
mp 5246 5252 5257
mp 234 5244 5258
imp 787 89
all 5260
imp 5261 89
imp 1710 4086
+ 1833 5
= 5264 369
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 1941 5269
imp 5270 89
imp 364 5271
imp 5272 89
imp 5263 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
spec 5276 1 2363
imp 1946 5275
= 1 369
imp 1727 5281
= 1745 517
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 735 5287
imp 5288 89
imp 1484 5289
imp 5290 89
imp 5282 5291
imp 5292 89
imp 741 5293
all 5294
= 1677 517
imp 5296 89
imp 428 5297
imp 5298 89
imp 755 4612
= 776 524
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 428 5305
imp 5306 89
imp 498 5307
imp 5308 89
imp 5300 5309
imp 5310 89
imp 5299 5311
all 5312
all 5313
spec 1685 117 2363
spec 5314 17 5315
spec 5295 5 5316
spec 5280 1 5317
mp 1681 5318 2363
mp 787 5279 5319
intro 5320
mp 5278 2363 5321
intro 5322
gen 5323
mp 1929 2363 5324
intro 5325
dne 5326
mp 5262 2363 5327
intro 5328
gen 5329
mp 1932 5259 5330
intro 5331
dne 5332
mp 2224 2363 5333
intro 5334
= 5 5
imp 196 5336
+ 59 17
= 5338 17
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 191 5343
imp 5344 89
imp 234 5345
imp 5346 89
imp 5337 5347
imp 5348 89
spec 2222 5 2363
intro 3245
mp 5337 2363 5351
imp 234 5246
spec 194 0 2363
spec 5353 1 5354
mp 234 5355 2363
subst 2289 1 0 2363 3093
mp 5245 5356 5357
intro 5358
dne 5359
intro 5360
mp 5346 5352 5361
intro 5362
mp 5349 5350 5363
intro 5364
mp 2224 2363 5365
intro 5366
mp 197 5335 5367
intro 5368
dne 5369
gen 5370
gen 5371
mp 2226 5231 5372
intro 5373
+ 1696 369
+ 5375 736
+ 3869 369
+ 5377 1833
= 5376 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 2289
imp 2289 5385
imp 5387 89
imp 5386 5388
= 5 2201
imp 1710 5390
= 174 132
imp 5392 89
all 5393
imp 5394 89
+ 1833 17
= 5396 5375
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 364 5403
imp 5404 89
imp 5391 5405
imp 5406 89
= 1 2185
imp 1710 5408
= 5264 5377
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 1941 5414
imp 5415 89
imp 364 5416
imp 5417 89
imp 5409 5418
imp 5419 89
+ 3869 517
+ 5421 1807
+ 4367 517
+ 5423 1729
= 5422 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 109
imp 109 5431
imp 5433 89
imp 5432 5434
imp 5435 89
imp 5420 5436
imp 5407 5437
= 5 5375
imp 1727 5439
= 1730 5421
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 516 5445
imp 5446 89
imp 1484 5447
imp 5448 89
imp 5440 5449
imp 5450 89
= 1 5377
imp 1727 5452
= 1745 5423
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 735 5458
imp 5459 89
imp 1484 5460
imp 5461 89
imp 5453 5462
imp 5463 89
+ 4367 524
+ 5465 2033
+ 4423 524
+ 5467 2035
= 5466 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 109
imp 109 5475
imp 5477 89
imp 5476 5478
imp 5479 89
imp 5464 5480
imp 5451 5481
all 5482
= 5 5421
imp 2788 5484
+ 2035 17
= 5486 5465
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 688 5491
imp 5492 89
imp 2793 5493
imp 5494 89
imp 5485 5495
imp 5496 89
+ 4423 695
* 524 5
+ 5498 5499
+ 132 2853
= 5500 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
imp 5508 109
imp 109 5508
imp 5510 89
imp 5509 5511
imp 5512 89
imp 2809 5513
imp 5497 5514
all 5515
all 5516
imp 2843 756
+ 2853 17
= 5519 132
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 1131 5524
imp 5525 89
imp 2848 5526
imp 5527 89
imp 5518 5528
imp 5529 89
imp 2843 1642
= 2854 117
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 2852 5536
imp 5537 89
imp 2848 5538
imp 5539 89
imp 5531 5540
imp 5541 89
* 695 5
+ 369 5543
+ 132 859
= 5544 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 109
imp 109 5552
imp 5554 89
imp 5553 5555
imp 5556 89
imp 5542 5557
imp 5530 5558
all 5559
all 5560
all 5561
spec 2054 17 2363
spec 5562 2198 5563
spec 5517 2182 5564
spec 5483 1 5565
spec 5438 5 5566
mp 2212 5567 2363
mp 2196 5568 2363
mp 5386 2363 2363
intro 5570
intro 5571
mp 5389 5569 5572
intro 5573
dne 5574
+ 1696 736
+ 3869 1833
= 5576 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
+ 3869 1807
+ 4367 1729
= 5585 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
+ 3869 17
+ 5594 1807
+ 4944 1729
= 5595 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5593 5603
+ 4367 2033
+ 117 2035
= 5605 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
+ 4944 2033
+ 1863 2035
= 5614 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5613 5622
all 5623
+ 132 5499
+ 117 2853
= 5625 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
+ 138 5499
+ 1863 2853
= 5634 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5633 5642
all 5643
all 5644
spec 2068 17 2363
spec 5645 2197 5646
spec 5624 1702 5647
spec 5604 117 5648
+ 517 736
+ 524 1833
= 5650 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
+ 524 1807
+ 695 1729
= 5659 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
= 5659 1907
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
* 695 17
+ 5675 1729
= 5585 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5674 5683
imp 5667 5684
+ 695 2033
+ 794 2035
= 5686 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
* 695 117
+ 5695 2033
* 794 17
+ 5697 2035
= 5696 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 2165 5705
imp 5694 5706
all 5707
+ 794 5499
= 5709 5501
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
+ 117 5499
+ 17 2853
= 5717 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
* 794 117
+ 5726 5499
+ 151 2853
= 5727 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5725 5735
imp 5716 5736
all 5737
all 5738
+ 117 5543
+ 17 859
= 5740 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
+ 1390 5543
+ 151 859
= 5749 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5748 5757
imp 5552 5758
all 5759
all 5760
all 5761
spec 2180 17 2363
spec 5762 132 5763
spec 5739 369 5764
spec 5708 132 5765
spec 5685 369 5766
imp 1710 4612
= 5264 524
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 1941 5773
imp 5774 89
imp 364 5775
imp 5776 89
imp 5768 5777
imp 5778 89
+ 17 1807
= 5780 5660
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5779 5787
= 1 524
imp 1641 5789
= 1644 695
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 384 5795
imp 5796 89
imp 230 5797
imp 5798 89
imp 5790 5799
imp 5800 89
+ 794 243
= 1794 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5801 5809
all 5810
spec 1992 369 2363
spec 5811 17 5812
spec 5788 132 5813
mp 2088 5814 2363
mp 5658 5767 5815
mp 5658 5816 5815
mp 5584 5649 5817
mp 5385 5575 5818
subst 2289 1 5 5819 3093
intro 5820
intro 5821
intro 5822
gen 5823
gen 5824
gen 5825
gen 5826
gen 5827
gen 5828
mp 2221 5374 5829
intro 5830
+ 726 2033
= 5832 2167
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
+ 726 2035
= 2166 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
* 517 132
+ 5848 5499
* 369 132
+ 5850 2853
= 5849 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
+ 5850 5499
= 5859 5718
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
= 5849 5718
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5866 5873
imp 5858 5874
* 524 369
+ 5876 5543
+ 117 859
= 5877 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 5877 5741
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5748 5892
imp 5885 5893
all 5894
* 794 5
+ 132 5896
+ 117 3315
= 5897 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
+ 117 5896
+ 17 3315
= 5906 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 5897 5907
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5914 5921
imp 5905 5922
all 5923
all 5924
spec 1926 132 2363
spec 5925 153 5926
spec 5895 69 5927
spec 5875 70 5928
+ 517 5499
+ 369 2853
= 5930 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
* 517 17
+ 5939 5499
* 369 17
+ 5941 2853
= 5940 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5938 5949
+ 524 5543
= 5951 5878
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
* 524 17
+ 5959 5543
+ 353 859
= 5960 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5958 5968
all 5969
+ 151 5896
+ 353 3315
= 5971 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5905 5979
all 5980
all 5981
spec 2139 132 2363
spec 5982 117 5983
spec 5970 17 5984
spec 5950 5 5985
mp 2043 5986 2363
mp 5847 5929 5987
+ 2141 5499
+ 2143 2853
= 5989 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5633 5997
= 5544 5878
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
* 17 369
+ 6006 5543
+ 2143 859
= 6007 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6005 6015
all 6016
+ 2141 5896
+ 2143 3315
= 6018 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 5905 6026
all 6027
all 6028
spec 2155 132 2363
spec 6029 5 6030
spec 6017 1 6031
spec 5998 17 6032
mp 2165 6033 2363
mp 5839 5988 6034
intro 6035
intro 6036
gen 6037
gen 6038
gen 6039
gen 6040
gen 6041
mp 2181 5831 6042
intro 6043
+ 1286 2033
* 117 132
+ 6046 2035
= 6045 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
* 132 517
+ 6055 5499
* 132 369
+ 6057 2853
= 6056 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
* 517 353
+ 1286 6066
= 6067 6047
imp 6068 89
all 6069
imp 6070 89
spec 6063 69 2363
* 369 69
+ 2141 6073
* 369 70
+ 2143 6075
= 6074 6076
spec 6069 70 2363
= 6067 1
* 17 1818
+ 369 5939
* 117 6081
= 6082 1
* 17 1819
+ 132 2033
* 117 6085
= 6086 1
* 1 6006
+ 6088 2143
* 517 153
+ 6046 6090
= 1 6091
= 6091 1
+ 2143 6088
+ 6046 1
+ 1 6046
= 6095 6096
spec 15 2143 2363
spec 6097 6088 6098
= 6091 6095
= 6090 1
* 1 17
* 369 6102
* 5 117
* 517 6104
= 6105 1
* 1 5941
* 517 117
* 5 6108
= 6109 59
* 1 517
= 2035 6111
spec 66 369 2363
spec 6112 17 6113
refl 6107
law 6115
subst 6110 5941 6006 6114 6116
* 1 369
* 6118 17
* 1026 1
* 5 2035
= 6120 6121
spec 86 1 2363
spec 85 369 6123
spec 6122 17 6124
* 1729 17
* 2033 117
= 6127 1178
spec 6112 1 6113
refl 6126
law 6130
subst 6128 1729 6118 6129 6131
= 1 6127
* 2033 1
* 517 59
= 6134 6135
* 5499 1
* 524 59
= 6137 6138
all 6139
spec 86 369 2363
spec 6140 1 6141
spec 6136 17 6142
subst 6133 6126 6103 6143 6131
subst 6106 6126 6119 6132 6144
subst 6106 6119 6107 6125 6145
subst 6106 6107 6088 6117 6146
= 6090 2035
= 243 1178
spec 66 17 2363
spec 6149 1 6150
refl 6075
law 6152
subst 6148 70 6102 6151 6153
subst 6101 6103 6088 6147 6154
refl 6076
law 6156
subst 6100 6075 6088 6155 6157
subst 6093 6094 6089 6099 6158
subst 6092 6076 6089 6159 6157
+ 6118 117
* 17 6161
+ 1026 132
* 117 6163
= 6164 1
* 17 6118
+ 6166 2143
* 117 1026
+ 6168 6046
= 6169 6096
= 6168 1
* 6102 369
* 6104 1
* 5 243
= 6173 6174
spec 85 17 6123
spec 6175 369 6176
* 70 369
* 153 517
= 6179 6111
refl 6178
law 6181
subst 6180 70 6102 6151 6182
= 1 6179
* 153 1
* 117 59
= 6185 6186
* 736 1
* 132 59
= 6188 6189
all 6190
spec 86 17 2363
spec 6191 1 6192
spec 6187 369 6193
subst 6184 6178 6166 6194 6182
subst 6171 6178 6172 6183 6195
subst 6171 6172 6088 6177 6196
refl 6167
law 6198
subst 6170 6166 6088 6197 6199
+ 1026 1
* 117 6201
+ 6168 243
= 6202 6203
* 132 8
+ 736 1833
= 6205 6206
all 6207
spec 74 17 2363
spec 6208 6118 6209
spec 6204 117 6210
subst 6165 6167 6089 6200 6211
= 6086 243
= 6085 1
+ 117 6118
+ 1 132
= 133 6216
spec 15 117 2363
spec 6217 6118 6218
= 6085 133
refl 1819
law 6221
subst 6220 1729 6118 6129 6222
subst 6214 6215 6161 6219 6223
refl 6084
law 6225
subst 6213 1819 6161 6224 6226
subst 6087 6162 6089 6212 6227
subst 6087 6089 6076 6160 6228
= 6082 243
refl 6080
law 6231
subst 6230 1818 1819 2363 6232
subst 6083 6084 6076 6229 6233
* 5 6006
+ 6235 2141
= 1 6082
+ 1218 132
* 17 6238
* 17 517
+ 6240 369
* 117 6241
= 6242 1
* 17 1218
+ 6244 2141
* 117 6240
+ 6246 1286
+ 1 1286
= 6247 6248
= 6246 1
* 5 17
* 6251 369
* 2143 1
* 17 243
= 6253 6254
all 6187
spec 86 5 2363
spec 6256 17 6257
spec 6255 369 6258
* 69 369
* 353 517
= 6261 6111
spec 6149 5 6150
refl 6260
law 6264
subst 6262 69 6251 6263 6265
= 1 6261
* 353 1
* 117 70
= 6268 6269
spec 6191 5 6192
spec 6270 369 6271
subst 6267 6260 6244 6272 6265
subst 6250 6260 6252 6266 6273
subst 6250 6252 6235 6259 6274
refl 6245
law 6276
subst 6249 6244 6235 6275 6277
+ 6240 1
* 117 6279
+ 6246 243
= 6280 6281
spec 6208 1218 6209
spec 6282 132 6283
subst 6243 6245 6236 6278 6284
= 6081 1
+ 132 1218
+ 1 369
= 1718 6288
spec 15 132 2363
spec 6289 1218 6290
= 6081 1718
spec 6112 5 6113
refl 1818
law 6294
subst 6292 1807 1218 6293 6295
subst 6286 6287 6238 6291 6296
subst 6230 1818 6238 6297 6232
subst 6083 6239 6236 6285 6298
subst 6237 6080 6236 6299 6232
+ 2141 6235
+ 1286 1
= 6302 6248
spec 15 2141 2363
spec 6303 6235 6304
= 6067 6302
= 6066 1
* 369 6251
* 517 2143
= 6309 1
* 5 5941
* 17 6108
= 6312 70
refl 6311
law 6314
subst 6313 5941 6006 6114 6315
* 1218 17
* 6240 1
* 17 2035
= 6318 6319
spec 6256 369 6257
spec 6320 17 6321
* 1807 17
* 5939 117
= 6324 1178
refl 6323
law 6326
subst 6325 1807 1218 6293 6327
= 1 6324
* 5939 1
* 517 70
= 6330 6331
spec 6140 5 6141
spec 6332 17 6333
subst 6329 6323 6308 6334 6327
subst 6310 6323 6317 6328 6335
subst 6310 6317 6311 6322 6336
subst 6310 6311 6235 6316 6337
= 6066 2035
refl 6073
law 6340
subst 6339 69 6251 6263 6341
subst 6307 6308 6235 6338 6342
refl 6074
law 6344
subst 6306 6073 6235 6343 6345
subst 6079 6301 6236 6305 6346
subst 6079 6236 6080 6300 6347
subst 6079 6080 6076 6234 6348
mp 6077 6078 6349
intro 6350
mp 6071 6072 6351
intro 6352
mp 6065 2363 6353
intro 6354
gen 6355
mp 1822 2363 6356
intro 6357
dne 6358
mp 6054 2363 6359
intro 6360
gen 6361
mp 1825 2363 6362
intro 6363
dne 6364
intro 6365
gen 6366
gen 6367
gen 6368
gen 6369
mp 2156 6044 6370
intro 6371
+ 1390 6066
= 6373 5840
imp 6374 89
all 6375
imp 6376 89
spec 5856 69 2363
+ 151 6073
+ 353 6075
= 6379 6380
spec 6375 70 2363
= 6373 1
* 1818 17
* 6081 117
= 6385 1
* 1819 17
* 6085 117
= 6388 1
+ 726 6090
= 1 6390
= 6390 1
+ 1 6090
= 6390 6393
* 1 132
= 1833 6395
spec 66 117 2363
spec 6396 17 6397
refl 6380
law 6399
subst 6394 353 2143 6398 6400
subst 6392 6076 6094 6158 6401
subst 6392 6094 6089 6099 6402
subst 6391 6380 6089 6403 6400
* 6161 17
* 6163 117
= 6406 1
+ 6119 353
* 1026 117
+ 6409 726
= 6410 1
+ 6088 353
* 117 517
* 5 6413
+ 6414 726
+ 6414 1
= 6415 6416
refl 6412
law 6418
subst 6417 353 2143 6398 6419
+ 1 726
= 6410 6421
= 6409 1
subst 6423 6107 6088 6117 6125
refl 6408
law 6425
subst 6422 6119 6088 6424 6426
subst 6411 6412 6089 6420 6427
* 6163 1
+ 6120 1833
= 6429 6430
* 17 524
+ 6432 5
* 6433 1
* 6432 1
+ 6435 59
= 6434 6436
all 6437
spec 80 6118 2363
spec 6438 117 6439
spec 6431 17 6440
subst 6407 6408 6089 6428 6441
= 6388 1178
refl 6387
law 6444
subst 6443 1819 6161 6224 6445
subst 6389 6405 6089 6442 6446
subst 6389 6089 6380 6404 6447
= 6385 1178
refl 6384
law 6450
subst 6449 1818 1819 2363 6451
subst 6386 6387 6380 6448 6452
= 1 6385
* 6238 17
* 6241 117
= 6456 1
+ 6317 151
* 6240 117
+ 6459 1390
= 6460 1
+ 6235 151
* 17 6413
+ 6463 1390
+ 6463 1
= 6464 6465
= 1729 6118
spec 66 132 2363
spec 6467 17 6468
refl 6462
law 6470
subst 6466 151 2141 6469 6471
+ 1 1390
= 6460 6473
= 6459 1
subst 6475 6311 6235 6316 6322
refl 6458
law 6477
subst 6474 6317 6235 6476 6478
subst 6461 6462 6236 6472 6479
* 6241 1
+ 6318 1729
= 6481 6482
* 117 524
+ 6484 5
* 6485 1
* 6484 1
+ 6487 59
= 6486 6488
all 6489
spec 80 1218 2363
spec 6490 132 6491
spec 6483 17 6492
subst 6457 6458 6236 6480 6493
subst 6449 1818 6238 6297 6451
subst 6386 6455 6236 6494 6495
subst 6454 6384 6236 6496 6451
+ 1 6066
= 6373 6498
refl 6379
law 6500
subst 6499 151 2141 6469 6501
subst 6383 6074 6301 6346 6502
subst 6383 6301 6236 6305 6503
subst 6383 6236 6384 6497 6504
subst 6383 6384 6380 6453 6505
mp 6381 6382 6506
intro 6507
mp 6377 6378 6508
intro 6509
mp 5858 2363 6510
intro 6511
gen 6512
mp 1822 2363 6513
intro 6514
dne 6515
mp 5847 2363 6516
intro 6517
gen 6518
mp 1825 2363 6519
intro 6520
dne 6521
intro 6522
gen 6523
gen 6524
gen 6525
gen 6526
mp 2140 6372 6527
intro 6528
+ 517 369
+ 6530 736
+ 524 369
+ 6532 1833
= 6531 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 2289
imp 2289 6540
imp 6542 89
imp 6541 6543
= 5 2106
imp 1710 6545
= 5396 6530
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 5395 6551
imp 6552 89
imp 364 6553
imp 6554 89
imp 6546 6555
imp 6556 89
= 1 1393
imp 1710 6558
= 5264 6532
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 1941 6564
imp 6565 89
imp 364 6566
imp 6567 89
imp 6559 6568
imp 6569 89
+ 524 517
+ 6571 1807
+ 1382 1729
= 6572 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 109
imp 109 6580
imp 6582 89
imp 6581 6583
imp 6584 89
imp 6570 6585
imp 6557 6586
= 5 6530
imp 1727 6588
= 1730 6571
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 516 6594
imp 6595 89
imp 1484 6596
imp 6597 89
imp 6589 6598
imp 6599 89
= 1 6532
imp 1727 6601
= 1745 1382
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 735 6607
imp 6608 89
imp 1484 6609
imp 6610 89
imp 6602 6611
imp 6612 89
+ 695 524
+ 6614 2033
+ 794 524
+ 6616 2035
= 6615 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 109
imp 109 6624
imp 6626 89
imp 6625 6627
imp 6628 89
imp 6613 6629
imp 6600 6630
all 6631
= 5 6571
imp 2788 6633
= 5486 6614
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 688 6639
imp 6640 89
imp 2793 6641
imp 6642 89
imp 6634 6643
imp 6644 89
+ 794 695
+ 6646 5499
= 6647 5501
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 109
imp 109 6654
imp 6656 89
imp 6655 6657
imp 6658 89
imp 2809 6659
imp 6645 6660
all 6661
all 6662
spec 5562 2103 5563
spec 6663 2089 6664
spec 6632 1 6665
spec 6587 5 6666
mp 2117 6667 2363
mp 2102 6668 2363
mp 6541 2363 2363
intro 6670
intro 6671
mp 6544 6669 6672
intro 6673
dne 6674
+ 524 17
+ 6676 1807
+ 695 17
+ 6678 1729
= 6677 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 5667 6686
= 5686 5606
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
+ 6678 2033
= 6695 5615
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6694 6702
all 6703
spec 5645 132 5646
spec 6704 369 6705
spec 6687 117 6706
mp 5658 6707 5815
mp 6540 6675 6708
subst 2289 1 5 6709 3093
intro 6710
intro 6711
intro 6712
gen 6713
gen 6714
gen 6715
gen 6716
gen 6717
gen 6718
mp 2126 6529 6719
intro 6720
+ 2089 2033
+ 2103 2035
= 6722 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
+ 1393 5499
+ 2106 2853
= 6731 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
+ 2089 5939
= 6740 6723
imp 6741 89
all 6742
imp 6743 89
spec 6737 5 2363
spec 6742 1 2363
= 6740 1
+ 1818 17
+ 6081 117
= 6749 1
+ 1819 17
+ 6085 117
= 6752 1
+ 6118 1809
+ 2103 2033
= 1 6755
= 6755 1
+ 1809 6118
+ 117 132
+ 6759 1026
= 6760 1
+ 17 6161
+ 117 6201
+ 1026 118
= 6763 6764
+ 132 8
+ 5 133
= 6766 6767
all 6768
spec 34 17 2363
spec 6769 6118 6770
spec 6765 117 6771
+ 17 6215
+ 132 1026
+ 117 6774
= 6775 118
refl 6773
law 6777
subst 6776 6215 6161 6219 6778
+ 6759 1
+ 117 133
= 6780 6781
+ 132 5
+ 6783 1
= 6784 6766
all 6785
spec 23 17 2363
spec 6786 117 6787
spec 6782 6118 6788
subst 6761 6773 6762 6779 6789
subst 6761 6762 6754 6772 6790
+ 6759 2033
= 6792 6780
refl 1810
law 6794
subst 6793 1729 6118 6129 6795
+ 1 2033
= 6755 6797
spec 6217 17 6218
refl 2057
law 6800
subst 6798 1863 1809 6799 6801
subst 6757 1810 6758 6796 6802
subst 6757 6758 6754 6791 6803
subst 6756 2057 6754 6804 6801
+ 6161 17
+ 6163 117
= 6807 1
+ 6118 1863
+ 1026 2103
= 6810 6201
refl 6809
law 6812
subst 6811 1863 1809 6799 6813
+ 6163 1
+ 1026 133
= 6815 6816
+ 6433 1
+ 6432 8
= 6818 6819
all 6820
spec 23 6118 2363
spec 6821 117 6822
spec 6817 17 6823
subst 6808 6809 6754 6814 6824
+ 1 117
= 6752 6826
refl 6751
law 6828
subst 6827 1819 6161 6224 6829
subst 6753 6806 6754 6825 6830
subst 6753 6754 2057 6805 6831
= 6749 6826
refl 6748
law 6834
subst 6833 1818 1819 2363 6835
subst 6750 6751 2057 6832 6836
+ 1218 1806
= 1 6749
+ 6238 17
+ 6241 117
= 6841 1
+ 1218 138
+ 6240 2089
= 6844 6279
spec 6289 17 6290
refl 6843
law 6847
subst 6845 138 1806 6846 6848
+ 6241 1
+ 6240 1718
= 6850 6851
+ 6485 1
+ 6484 8
= 6853 6854
all 6855
spec 23 1218 2363
spec 6856 132 6857
spec 6852 17 6858
subst 6842 6843 6838 6849 6859
subst 6833 1818 6238 6297 6835
subst 6750 6840 6838 6860 6861
subst 6839 6748 6838 6862 6835
+ 1806 1218
+ 117 369
+ 6865 6240
= 6866 1
+ 17 6238
+ 117 6279
+ 6240 118
= 6869 6870
spec 6769 1218 6770
spec 6871 132 6872
+ 17 6287
+ 369 6240
+ 117 6875
= 6876 118
refl 6874
law 6878
subst 6877 6287 6238 6291 6879
+ 6865 1
+ 117 1718
= 6881 6882
spec 6786 132 6787
spec 6883 1218 6884
subst 6867 6874 6868 6880 6885
subst 6867 6868 6838 6873 6886
+ 6865 5939
= 6888 6881
refl 1808
law 6890
subst 6889 1807 1218 6293 6891
+ 1 5939
= 6740 6893
refl 2056
law 6895
subst 6894 138 1806 6846 6896
subst 6747 1808 6864 6892 6897
subst 6747 6864 6838 6887 6898
subst 6747 6838 6748 6863 6899
subst 6747 6748 2057 6837 6900
mp 2058 6746 6901
intro 6902
mp 6744 6745 6903
intro 6904
mp 6739 2363 6905
intro 6906
gen 6907
mp 1822 2363 6908
intro 6909
dne 6910
mp 6730 2363 6911
intro 6912
gen 6913
mp 1825 2363 6914
intro 6915
dne 6916
intro 6917
gen 6918
gen 6919
gen 6920
gen 6921
mp 2069 6721 6922
intro 6923
imp 1727 89
= 5625 5718
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
= 670 517
imp 6933 89
all 6934
imp 6935 89
imp 2797 743
imp 6936 6937
imp 6932 6938
imp 2852 109
imp 1131 6940
imp 5748 6941
all 6942
spec 1904 132 2363
spec 6943 5 6944
spec 6939 1 6945
= 2034 2158
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
+ 369 2035
= 2157 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
+ 517 2853
= 5625 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
= 5930 5718
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 6932
imp 6969 6977
= 5544 5741
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 5748 6985
imp 6005 6986
all 6987
spec 5925 5 5926
spec 6988 117 6989
spec 6978 1 6990
imp 2788 4086
= 2798 369
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 2797 6997
imp 6998 89
imp 2793 6999
imp 7000 89
imp 6992 7001
imp 7002 89
+ 17 5499
= 7004 6962
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7003 7011
imp 1641 5281
= 1644 517
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 384 7018
imp 7019 89
imp 230 7020
imp 7021 89
imp 7013 7022
imp 7023 89
+ 524 243
= 1794 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7024 7032
all 7033
spec 1992 117 2363
spec 7034 132 7035
spec 7012 5 7036
mp 1741 7037 2363
mp 6961 6991 7038
= 6085 2158
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
+ 369 5499
= 7047 5718
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 6976
imp 5938 7055
= 5951 5741
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 5748 7063
imp 5958 7064
all 7065
spec 5925 117 5926
spec 7066 17 7067
spec 7056 1 7068
mp 2043 7069 2363
+ 17 2033
= 7071 2036
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
= 7004 5626
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 5725 7085
+ 17 5543
= 7087 5878
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 5748 7094
all 7095
spec 1853 132 2363
spec 7096 1 7097
spec 7086 17 7098
imp 2788 774
= 2798 132
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 2797 7105
imp 7106 89
imp 2793 7107
imp 7108 89
imp 7100 7109
imp 7110 89
= 7004 5931
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7111 7118
imp 1641 4086
= 1644 369
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 384 7125
imp 7126 89
imp 230 7127
imp 7128 89
imp 7120 7129
imp 7130 89
+ 517 243
= 1794 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
all 7137
imp 7138 89
imp 7131 7139
all 7140
spec 1992 17 2363
spec 7141 132 7142
spec 7119 1 7143
mp 2032 7144 2363
mp 7078 7099 7145
mp 7046 7070 7146
mp 6953 7039 7147
mp 2165 6946 7148
mp 1738 2363 2363
intro 7150
intro 7151
mp 1740 2363 7152
intro 7153
dne 7154
= 0 132
imp 7156 89
= 2 369
imp 7158 89
all 7159
imp 7160 89
spec 5248 132 5249
spec 102 132 2363
mp 7161 7162 7163
subst 196 0 132 2363 5254
mp 1727 2363 7165
intro 7166
mp 7157 7164 7167
mp 1484 7155 7168
mp 516 2363 2363
intro 7170
intro 7171
mp 1736 7169 7172
intro 7173
dne 7174
mp 516 7149 7175
mp 2029 2363 2363
intro 7177
intro 7178
mp 2031 2363 7179
intro 7180
dne 7181
mp 1484 7182 7168
mp 735 2363 2363
intro 7184
intro 7185
mp 2027 7183 7186
intro 7187
dne 7188
mp 735 7176 7189
mp 109 2363 7190
intro 7191
mp 2021 2363 2363
intro 7193
intro 7194
mp 2031 2363 7195
intro 7196
dne 7197
mp 1727 7198 2363
subst 2289 1 17 7199 3093
+ 369 2004
+ 132 48
= 7201 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
= 117 17
imp 7209 7210
imp 7210 7209
imp 7212 89
imp 7211 7213
+ 517 2004
= 7215 2006
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 3991
imp 3991 7222
imp 7224 89
imp 7223 7225
imp 7226 89
spec 2019 117 2363
spec 7227 17 7228
mp 7211 2363 2363
intro 7230
intro 7231
mp 7214 7229 7232
intro 7233
dne 7234
+ 517 69
+ 369 70
= 7236 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
subst 7244 132 0 2363 2363
mp 7209 7235 7245
subst 3991 17 1 7200 7246
mp 1728 2363 2363
intro 7248
intro 7249
mp 1740 2363 7250
intro 7251
dne 7252
mp 1727 7253 2363
subst 743 117 1 7247 7254
mp 109 2363 7255
intro 7256
mp 6925 7192 7257
intro 7258
dne 7259
intro 7260
mp 2044 2363 7261
= 2157 2036
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
= 2034 5606
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
= 5930 5501
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 6932 6976
imp 7283 7284
spec 7066 5 7067
spec 7285 17 7286
= 7004 5501
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 6932 7294
spec 7096 5 7097
spec 7295 117 7296
mp 6961 7297 7038
mp 7276 7287 7298
subst 1642 5 1 2363 3245
subst 7118 1 5 7300 7145
mp 7269 7299 7301
intro 7302
mp 2045 7262 7303
intro 7304
intro 7305
intro 7306
gen 7307
gen 7308
gen 7309
gen 7310
gen 7311
mp 2055 6924 7312
intro 7313
* 0 17
+ 132 7315
= 7316 1
= 2005 1
+ 17 0
add0 17
law 7320
= 2005 118
spec 49 1 2363
refl 2006
law 7324
subst 7322 48 0 7323 7325
subst 7318 7319 17 7321 7326
subst 7317 2006 17 7327 2363
= 1 7316
+ 117 0
add0 117
law 7331
= 7316 133
spec 49 5 2363
refl 2005
law 7335
subst 7333 2004 0 7334 7336
subst 7317 7330 117 7332 7337
subst 7329 2005 117 7338 7336
subst 3991 2005 17 7328 7339
mp 7210 2363 7340
intro 7341
gen 7342
mp 2009 2363 7343
intro 7344
dne 7345
mp 37 2363 7346
intro 7347
gen 7348
mp 2012 2363 7349
intro 7350
dne 7351
intro 7352
mp 2014 2363 7353
+ 132 2004
= 7355 2006
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
+ 17 2004
= 7363 2006
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
spec 2002 0 2363
spec 7370 5 7371
subst 7362 5 1 2363 7372
intro 7373
mp 2015 7354 7374
intro 7375
gen 7376
gen 7377
mp 2020 7314 7378
intro 7379
* 17 0
+ 5 7381
+ 5 70
= 7382 7383
imp 7384 89
all 7385
imp 7386 89
spec 1999 0 2363
* 5 0
+ 1 7389
= 7390 7390
spec 7385 0 2363
refl 7390
law 7393
mp 7391 7392 7394
intro 7395
mp 7387 7388 7396
intro 7397
gen 7398
gen 7399
mp 2003 7380 7400
intro 7401
imp 755 196
+ 153 1
= 7404 132
imp 7405 89
imp 1941 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 498 7411
imp 7412 89
imp 7403 7413
imp 7414 89
imp 7415 89
all 7416
= 1677 369
imp 7418 89
imp 428 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 230 7424
imp 7425 89
imp 1959 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
spec 1967 17 2363
spec 7431 5 7432
+ 369 1833
= 1832 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
spec 7439 1 2363
+ 117 7381
= 7383 7443
spec 1984 0 2363
= 1794 1
+ 153 17
= 7447 1
* 117 0
+ 132 7449
= 1 7450
= 7450 1
= 7450 133
mul0 17
law 7454
refl 7443
law 7456
subst 7453 7381 0 7455 7457
subst 7452 7330 117 7332 7458
subst 7451 7443 117 7459 7457
imp 1710 1641
= 152 369
imp 7462 89
imp 735 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 364 7468
imp 7469 89
imp 7461 7470
imp 7471 89
imp 5275 7405
imp 7472 7473
imp 1727 1641
+ 5941 1
= 7476 517
imp 7477 89
imp 2797 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 1484 7483
imp 7484 89
imp 7475 7485
imp 7486 89
imp 5293 738
imp 7487 7488
all 7489
= 1942 524
imp 7491 89
imp 1941 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 498 7497
imp 7498 89
imp 1937 7499
imp 7500 89
imp 5311 5296
imp 7501 7502
all 7503
all 7504
spec 1980 117 2363
spec 7505 17 7506
spec 7490 1 7507
spec 7474 5 7508
mp 7415 7509 2363
mp 773 7510 2363
subst 7448 117 7443 7460 7511
+ 6102 5
= 1 7447
= 7447 42
refl 1644
law 7516
subst 7515 70 6102 6151 7517
subst 7514 1644 7513 7518 7517
+ 5 6102
= 25 42
spec 15 5 2363
spec 7521 6102 7522
= 1794 25
refl 7383
law 7525
subst 7524 70 6102 6151 7526
subst 7446 7520 7513 7523 7527
subst 7446 7513 1644 7519 7528
subst 7446 1644 7443 7512 7529
mp 7444 7445 7530
intro 7531
mp 1986 7442 7532
intro 7533
mp 7441 2363 7534
intro 7535
gen 7536
mp 7417 7433 7537
intro 7538
dne 7539
intro 7540
gen 7541
gen 7542
gen 7543
mp 1993 7402 7544
intro 7545
imp 755 89
imp 1710 755
+ 726 1
= 7549 369
imp 7550 89
imp 735 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 364 7556
imp 7557 89
imp 7548 7558
imp 7559 89
imp 5275 1946
imp 7560 7561
imp 364 7562
imp 5293 741
imp 7487 7564
imp 1484 7565
all 7566
imp 5311 5299
imp 7501 7568
imp 498 7569
all 7570
all 7571
spec 1974 117 2363
spec 7572 17 7573
spec 7567 5 7574
spec 7563 1 7575
= 0 17
imp 7577 89
= 2 117
imp 7579 89
all 7580
imp 7581 89
spec 5248 17 5249
spec 102 17 2363
mp 7582 7583 7584
subst 196 0 17 2363 5254
mp 755 2363 7586
intro 7587
mp 7578 7585 7588
mp 498 7576 7589
mp 1953 7590 2363
mp 787 7591 2363
mp 1678 2363 2363
intro 7593
intro 7594
mp 1680 7592 7595
intro 7596
dne 7597
mp 1678 2363 7598
intro 7599
= 450 1
mp 775 2363 2363
intro 7602
intro 7603
mp 786 2363 7604
intro 7605
dne 7606
mp 755 7607 2363
spec 3 1 2363
= 450 13
= 353 1
= 353 6102
refl 69
law 7613
subst 7612 17 0 2363 7614
subst 7611 2004 0 7334 7615
refl 1677
law 7617
subst 7610 69 0 7616 7618
subst 7601 2 1 7609 7619
subst 7601 1 117 7608 7620
mp 1678 2363 7621
intro 7622
mp 7547 7600 7623
intro 7624
dne 7625
intro 7626
intro 7627
gen 7628
gen 7629
gen 7630
gen 7631
mp 1981 7546 7632
intro 7633
mp 1950 2363 2363
intro 7635
intro 7636
mp 1952 2363 7637
intro 7638
dne 7639
mp 498 7640 2363
= 450 132
imp 7642 89
imp 5395 7643
imp 7644 89
= 5396 369
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 5395 7650
imp 7651 89
imp 725 7647
imp 7653 89
+ 5850 1
= 7655 517
imp 7656 89
imp 2797 7657
imp 7658 89
imp 3305 89
imp 4158 7660
+ 726 5
= 7662 369
imp 7663 89
imp 516 7664
imp 7665 89
+ 5850 17
= 7667 517
imp 7668 89
imp 6936 7669
imp 7670 89
+ 1807 1
= 7672 517
imp 7673 89
imp 2797 7674
imp 7675 89
= 132 5
imp 7677 744
imp 7678 89
imp 7676 7679
imp 7671 7680
= 567 524
imp 7682 89
all 7683
imp 7684 89
* 517 369
+ 7686 117
= 7687 524
imp 7688 89
imp 7685 7689
imp 7690 89
+ 2033 1
= 7692 524
imp 7693 89
imp 2852 7694
imp 7695 89
= 369 5
imp 4158 89
imp 7697 7698
imp 7699 89
imp 7696 7700
imp 7691 7701
all 7702
= 670 695
imp 7704 89
all 7705
imp 7706 89
* 524 517
+ 7708 17
= 7709 695
imp 7710 89
imp 7707 7711
imp 7712 89
+ 5499 1
= 7714 695
imp 7715 89
imp 858 7716
imp 7717 89
= 517 5
imp 7719 744
imp 7720 89
imp 7718 7721
imp 7713 7722
all 7723
all 7724
= 670 794
imp 7726 89
all 7727
imp 7728 89
+ 5695 17
= 7730 794
imp 7731 89
imp 7729 7732
imp 7733 89
= 7 794
imp 7735 89
all 7736
imp 7737 89
+ 5543 1
= 7739 794
imp 7740 89
imp 7738 7741
imp 7742 89
imp 7743 746
imp 7734 7744
all 7745
all 7746
all 7747
= 727 801
imp 7749 89
imp 725 7750
imp 7751 89
= 737 801
imp 7753 89
imp 735 7754
imp 7755 89
imp 7756 746
imp 7752 7757
all 7758
all 7759
all 7760
all 7761
spec 753 369 2363
spec 7762 132 7763
spec 7748 117 7764
spec 7725 5 7765
spec 7703 1 7766
spec 7681 17 7767
mp 7666 7768 2363
mp 7654 7769 2363
mp 3305 2363 2363
intro 7771
intro 7772
mp 7661 7770 7773
intro 7774
dne 7775
subst 7659 5 17 7776 2363
intro 7777
mp 725 2363 2363
mp 7646 7779 2363
intro 7780
mp 7654 7778 7781
mp 731 2363 7782
intro 7783
gen 7784
mp 7648 2363 7785
intro 7786
dne 7787
intro 7788
mp 7649 2363 2363
intro 7790
intro 7791
mp 7651 2363 7792
intro 7793
dne 7794
mp 7649 7789 7795
intro 7796
mp 5395 2363 2363
intro 7798
intro 7799
mp 7651 2363 7800
intro 7801
dne 7802
mp 5395 7797 7803
intro 7804
= 5 132
imp 1710 7806
imp 364 7652
imp 7808 89
imp 7807 7809
mp 7808 2363 2363
intro 7811
intro 7812
mp 7810 2363 7813
intro 7814
dne 7815
mp 364 7816 2363
mp 7652 7805 7817
intro 7818
mp 1943 2363 2363
intro 7820
intro 7821
mp 1945 2363 7822
intro 7823
dne 7824
mp 1943 7819 7825
intro 7826
mp 1941 2363 2363
intro 7828
intro 7829
mp 1945 2363 7830
intro 7831
dne 7832
mp 1941 7827 7833
intro 7834
mp 1946 7835 2363
mp 7645 2363 7836
intro 7837
gen 7838
mp 1948 7641 7839
intro 7840
dne 7841
intro 7842
intro 7843
intro 7844
gen 7845
gen 7846
gen 7847
gen 7848
mp 1975 7634 7849
intro 7850
imp 7417 89
imp 1710 196
imp 741 89
all 7854
imp 7855 89
imp 364 7856
imp 7857 89
imp 7853 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
spec 7861 5 2363
imp 1946 7560
imp 741 7487
all 7866
imp 5299 7501
all 7868
all 7869
spec 1957 117 2363
spec 7870 17 7871
spec 7867 5 7872
spec 7865 1 7873
mp 1681 7874 2363
mp 1953 7864 7875
intro 7876
mp 7863 2363 7877
intro 7878
gen 7879
mp 1929 2363 7880
intro 7881
dne 7882
mp 7852 2363 7883
intro 7884
gen 7885
mp 1932 5259 7886
intro 7887
dne 7888
mp 1966 2363 7889
intro 7890
= 0 0
imp 196 7892
+ 7389 1
= 7894 17
imp 7895 89
imp 384 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 234 7901
imp 7902 89
imp 7893 7903
imp 7904 89
spec 1964 0 2363
intro 5254
mp 7893 2363 7907
mp 7902 7908 5361
intro 7909
mp 7905 7906 7910
intro 7911
mp 1966 2363 7912
intro 7913
mp 197 7891 7914
intro 7915
dne 7916
gen 7917
gen 7918
mp 1968 7851 7919
intro 7920
spec 5353 17 5354
= 221 173
imp 7923 89
all 7924
imp 7925 89
imp 191 234
imp 7926 7927
imp 113 234
imp 230 7929
all 7930
spec 130 51 2363
spec 7931 198 7932
spec 7928 17 7933
imp 102 225
spec 180 0 2363
spec 7935 1 7936
mp 102 7937 5251
mp 225 7934 7938
mp 428 2363 2363
intro 7940
intro 7941
mp 1680 2363 7942
intro 7943
dne 7944
mp 428 7939 7945
mp 498 7922 7946
refl 17
law 7948
subst 774 17 0 2363 7949
mp 7577 7947 7950
intro 7951
dne 7952
intro 7953
mp 1937 2363 7954
spec 1947 1 2363
mp 1681 7956 2363
intro 7957
intro 7958
mp 1950 7955 7959
intro 7960
intro 7961
gen 7962
gen 7963
gen 7964
gen 7965
mp 1958 7921 7966
intro 7967
spec 342 1 2363
mp 234 7969 2363
imp 7411 89
all 7971
imp 7972 89
imp 7424 89
all 7974
imp 7975 89
subst 1642 5 198 2363 3245
= 7 173
imp 7978 89
all 7979
imp 7980 89
* 173 1
+ 7982 5
= 7983 132
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7981 7988
imp 7989 89
imp 7990 89
all 7991
spec 305 1 2363
spec 304 17 7993
= 7 566
imp 7995 89
all 7996
imp 7997 89
* 288 5
+ 7999 1
= 8000 369
imp 8001 89
imp 7998 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
= 7 568
imp 8011 89
all 8012
imp 8013 89
+ 573 1
= 8015 517
imp 8016 89
imp 8014 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
spec 8023 1 2363
imp 591 7985
imp 8027 89
spec 8005 5 2363
mp 591 2363 2363
mp 7984 8030 2363
intro 8031
mp 8028 8029 8032
intro 8033
mp 8007 8026 8034
intro 8035
mp 8025 2363 8036
intro 8037
gen 8038
mp 7986 2363 8039
intro 8040
dne 8041
intro 8042
mp 7987 2363 2363
intro 8044
intro 8045
mp 7989 2363 8046
intro 8047
dne 8048
mp 7987 8043 8049
intro 8050
mp 7981 2363 2363
intro 8052
intro 8053
mp 7989 2363 8054
intro 8055
dne 8056
mp 7981 8051 8057
intro 8058
mp 7990 8059 2363
mp 8010 2363 8060
intro 8061
gen 8062
mp 7992 7994 8063
intro 8064
dne 8065
subst 7976 198 5 7977 8066
mp 7973 2363 8067
intro 8068
gen 8069
mp 201 7970 8070
intro 8071
dne 8072
intro 8073
gen 8074
gen 8075
mp 1936 7968 8076
intro 8077
= 7047 5501
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
+ 369 859
= 5951 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
+ 695 5896
+ 517 3315
= 8093 8094
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
* 695 138
+ 524 8102
= 8103 8085
imp 8104 89
all 8105
imp 8106 89
spec 8099 140 2363
* 524 140
+ 517 8109
* 524 25
+ 132 8111
= 8110 8112
spec 8105 25 2363
= 8103 1
* 524 117
+ 517 8116
+ 8117 5499
* 695 132
+ 524 8119
+ 8120 5675
= 8121 1
+ 369 5959
+ 8123 5499
+ 517 5695
+ 8125 5675
= 8126 1
+ 7047 5959
+ 517 5675
+ 8129 5695
= 8130 1
+ 5501 5959
+ 5544 5695
= 8133 1
* 1 524
+ 6432 132
+ 8135 8136
* 695 140
+ 369 8138
= 1 8139
= 8139 1
+ 8135 6432
+ 132 8142
* 117 695
+ 1132 8144
+ 369 8145
= 8146 1
+ 132 6432
+ 8135 8148
+ 369 8144
+ 1132 8150
+ 1132 1
= 8151 8152
spec 6289 6432 6290
refl 8149
law 8155
subst 8153 8148 8136 8154 8156
+ 369 8152
+ 1132 1718
= 8158 8159
+ 517 8
+ 5 2869
= 8161 8162
all 8163
spec 34 132 2363
spec 8164 8135 8165
spec 8160 6432 8166
subst 8147 8149 8137 8157 8167
= 8139 1718
= 8138 1
* 524 42
* 695 1890
= 8172 1
+ 2853 5959
+ 5543 5695
= 8175 1
+ 8135 5959
+ 1132 5695
= 8178 8152
* 1 695
= 859 8180
spec 66 524 2363
spec 8181 17 8182
refl 8177
law 8184
subst 8179 5959 6432 8183 8185
+ 1 5695
= 8175 8187
spec 8181 1 8182
refl 8174
law 8190
subst 8188 2853 8135 8189 8191
subst 8176 8177 8142 8186 8192
* 695 8
+ 5543 859
= 8194 8195
* 794 8
+ 5896 3315
= 8197 8198
all 8199
spec 74 524 2363
spec 8200 1 8201
spec 8196 17 8202
subst 8173 8174 8142 8193 8203
= 8138 859
= 118 6826
spec 15 17 2363
spec 8206 1 8207
refl 8111
law 8209
subst 8205 25 42 8208 8210
subst 8170 8171 8142 8204 8211
refl 8112
law 8213
subst 8169 8111 8142 8212 8214
subst 8141 8143 8137 8168 8215
subst 8140 8112 8137 8216 8214
+ 8135 132
+ 8218 6432
+ 1132 369
+ 8220 8144
= 8221 1
+ 8220 1
= 8223 8159
* 17 794
+ 8225 5
+ 8226 1
+ 8225 8
= 8227 8228
all 8229
spec 23 8135 2363
spec 8230 132 8231
spec 8224 6432 8232
subst 8222 8149 8137 8157 8233
+ 8218 5959
+ 8220 5695
= 8236 8223
refl 8235
law 8238
subst 8237 5959 6432 8183 8239
= 8133 8187
= 5544 1
+ 132 8135
spec 6289 8135 6290
= 5544 1718
refl 5501
law 8246
subst 8245 2853 8135 8189 8247
subst 8242 8243 8218 8244 8248
refl 8132
law 8250
subst 8241 5501 8218 8249 8251
subst 8134 8235 8219 8240 8252
subst 8134 8219 8137 8234 8253
subst 8134 8137 8112 8217 8254
= 8130 8187
refl 8128
law 8257
subst 8256 7047 5501 2363 8258
subst 8131 8132 8112 8255 8259
+ 6432 369
+ 1081 8261
= 1 8130
+ 1081 369
+ 8264 6432
* 17 695
+ 8266 517
+ 8267 8144
= 8268 1
+ 369 6432
+ 1081 8270
+ 517 8144
+ 8266 8272
+ 8266 1
= 8273 8274
+ 1 517
= 2869 8276
spec 15 369 2363
spec 8277 6432 8278
refl 8271
law 8280
subst 8275 8270 8261 8279 8281
+ 8267 1
+ 8266 2869
= 8283 8284
* 117 794
+ 8286 5
+ 8287 1
+ 8286 8
= 8288 8289
all 8290
spec 23 1081 2363
spec 8291 369 8292
spec 8285 6432 8293
subst 8269 8271 8262 8282 8294
+ 8264 5959
+ 8267 5695
= 8297 8283
refl 8296
law 8299
subst 8298 5959 6432 8183 8300
= 8129 1
+ 369 1081
spec 8277 1081 8278
= 8129 2869
spec 8181 5 8182
refl 7047
law 8307
subst 8305 5499 1081 8306 8308
subst 8302 8303 8264 8304 8309
subst 8256 7047 8264 8310 8258
subst 8131 8296 8265 8301 8311
subst 8131 8265 8262 8295 8312
subst 8263 8128 8262 8313 8258
+ 8261 1081
+ 8144 517
+ 8316 8266
= 8317 1
+ 6432 8264
+ 8144 8274
+ 8144 1
+ 8266 8321
= 8320 8322
* 132 794
+ 8324 8
+ 8324 1
+ 5 8326
= 8325 8327
all 8328
spec 34 6432 2363
spec 8329 1081 8330
spec 8323 369 8331
+ 6432 8303
+ 517 8266
+ 8144 8334
= 8335 8321
refl 8333
law 8337
subst 8336 8303 8264 8304 8338
+ 8316 1
+ 8144 2869
= 8340 8341
+ 8324 5
+ 8343 1
= 8344 8325
all 8345
spec 23 6432 2363
spec 8346 369 8347
spec 8342 1081 8348
subst 8318 8333 8319 8339 8349
subst 8318 8319 8262 8332 8350
+ 8261 5499
+ 8316 5675
= 8353 8340
refl 8352
law 8355
subst 8354 5499 1081 8306 8356
+ 1 5675
= 8126 8358
= 8125 1
= 8125 2869
refl 8123
law 8362
subst 8361 5959 6432 8183 8363
subst 8360 8270 8261 8279 8364
refl 8124
law 8366
subst 8359 8123 8261 8365 8367
subst 8127 8352 8315 8357 8368
subst 8127 8315 8262 8351 8369
subst 8127 8262 8128 8314 8370
subst 8127 8128 8112 8260 8371
= 8121 8358
refl 8118
law 8374
subst 8373 8117 8123 2363 8375
subst 8122 8124 8112 8372 8376
+ 6484 517
+ 1081 8378
= 1 8121
+ 8378 1081
* 132 695
+ 8382 524
+ 8383 8266
= 8384 1
+ 1081 517
+ 6484 8386
+ 8382 8274
+ 8382 1
+ 8266 8389
= 8388 8390
* 369 794
+ 8392 8
+ 8392 1
+ 5 8394
= 8393 8395
all 8396
spec 34 6484 2363
spec 8397 1081 8398
spec 8391 517 8399
+ 517 1081
+ 6484 8401
+ 524 8266
+ 8382 8403
= 8404 8389
+ 524 1
+ 1 524
= 8406 8407
spec 15 517 2363
spec 8408 1081 8409
refl 8402
law 8411
subst 8405 8401 8386 8410 8412
+ 8383 1
+ 8382 8406
= 8414 8415
+ 8392 5
+ 8417 1
= 8418 8393
all 8419
spec 23 6484 2363
spec 8420 517 8421
spec 8416 1081 8422
subst 8385 8402 8387 8413 8423
subst 8385 8387 8379 8400 8424
+ 8378 5499
+ 8383 5675
= 8427 8414
refl 8426
law 8429
subst 8428 5499 1081 8306 8430
= 8120 1
+ 517 6484
spec 8408 6484 8409
= 8120 8406
spec 8181 117 8182
refl 8117
law 8437
subst 8435 8116 6484 8436 8438
subst 8432 8433 8378 8434 8439
subst 8373 8117 8378 8440 8375
subst 8122 8426 8381 8431 8441
subst 8122 8381 8379 8425 8442
subst 8380 8118 8379 8443 8375
+ 1081 6484
+ 517 8445
+ 8266 8382
+ 524 8447
= 8448 1
+ 1081 8433
+ 524 8382
+ 8266 8451
= 8452 8274
refl 8450
law 8454
subst 8453 8433 8378 8434 8455
+ 524 8274
+ 8266 8406
= 8457 8458
+ 695 8
+ 695 1
+ 5 8461
= 8460 8462
all 8463
spec 34 517 2363
spec 8464 1081 8465
spec 8459 6484 8466
subst 8449 8450 8379 8456 8467
= 8103 8406
= 8102 1
* 524 1890
* 695 1806
= 8472 1
+ 5499 8116
+ 5675 8119
= 8475 1
+ 1081 8116
+ 8266 8119
= 8478 8274
refl 8477
law 8480
subst 8479 8116 6484 8436 8481
+ 1 8119
= 8475 8483
refl 8474
law 8485
subst 8484 5499 1081 8306 8486
subst 8476 8477 8445 8482 8487
* 695 25
+ 5675 859
= 8489 8490
spec 8200 5 8201
spec 8491 117 8492
subst 8473 8474 8445 8488 8493
= 8102 859
spec 6217 5 6218
refl 8109
law 8497
subst 8495 140 1890 8496 8498
subst 8470 8471 8445 8494 8499
refl 8110
law 8501
subst 8469 8109 8445 8500 8502
subst 8115 8446 8379 8468 8503
subst 8115 8379 8118 8444 8504
subst 8115 8118 8112 8377 8505
mp 8113 8114 8506
intro 8507
mp 8107 8108 8508
intro 8509
mp 8101 2363 8510
intro 8511
gen 8512
mp 8081 2363 8513
intro 8514
dne 8515
mp 8092 2363 8516
intro 8517
gen 8518
mp 8084 2363 8519
intro 8520
dne 8521
mp 7283 2363 8522
intro 8523
gen 8524
mp 1822 2363 8525
intro 8526
dne 8527
mp 7276 2363 8528
intro 8529
gen 8530
mp 1825 2363 8531
intro 8532
dne 8533
intro 8534
intro 8535
gen 8536
gen 8537
gen 8538
gen 8539
mp 1927 8078 8540
intro 8541
imp 269 743
imp 126 8543
spec 219 5 2363
spec 8544 1 8545
+ 5 132
= 670 8547
imp 8548 89
all 8549
imp 8550 89
imp 8551 126
imp 1921 8552
+ 5 369
= 174 8554
imp 8555 89
all 8556
imp 8557 89
imp 8558 113
imp 2165 8559
all 8560
spec 1898 17 2363
spec 8561 5 8562
spec 8553 1 8563
mp 1841 8564 2363
= 118 1890
imp 8566 89
all 8567
imp 8568 89
= 670 132
imp 8570 89
all 8571
imp 8572 89
= 670 5
imp 8574 89
all 8575
imp 8576 89
imp 640 8577
imp 8573 8578
= 567 17
imp 8580 89
all 8581
imp 8582 89
= 567 5
imp 8584 89
all 8585
imp 8586 89
imp 113 8587
imp 8583 8588
all 8589
spec 130 6 2363
spec 8590 17 8591
spec 8579 42 8592
mp 761 8593 2363
spec 8567 1 2363
mp 7521 8595 8208
intro 8596
mp 8569 8594 8597
mp 1894 8565 8598
mp 113 8546 8599
= 7 1809
imp 8601 89
all 8602
imp 8603 89
= 174 8547
imp 8605 89
all 8606
imp 8607 89
imp 8608 113
imp 1914 8609
spec 8561 1 8562
spec 8610 5 8611
+ 132 1729
= 5780 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 1921 8620
= 7071 5606
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 2165 8628
all 8629
spec 1853 17 2363
spec 8630 5 8631
spec 8621 1 8632
mp 1841 8633 2363
mp 1850 8612 8634
= 118 1809
imp 8636 89
all 8637
imp 8638 89
imp 640 191
imp 5395 8640
+ 5 17
imp 113 8577
imp 1690 8643
all 8644
spec 130 198 2363
spec 8645 17 8646
spec 8641 8642 8647
mp 428 8648 2363
= 18 8642
spec 8637 5 2363
spec 8206 5 8207
mp 8650 8651 8652
intro 8653
mp 8639 8649 8654
mp 8604 8635 8655
mp 209 8600 8656
intro 8657
intro 8658
intro 8659
gen 8660
gen 8661
gen 8662
mp 1905 8542 8663
intro 8664
= 174 17
imp 8666 89
all 8667
imp 8668 89
spec 186 5 2363
+ 1890 1
= 8671 17
imp 8672 89
all 8673
imp 8674 89
= 670 1806
imp 8676 89
all 8677
imp 8678 89
+ 1806 1
= 8680 5
imp 8681 89
all 8682
imp 8683 89
imp 8684 8577
imp 8679 8685
spec 8590 42 8591
spec 8686 5 8687
mp 1894 8688 2363
imp 191 8684
imp 1914 8690
+ 17 369
+ 8692 1
= 8693 5
imp 8694 89
all 8695
imp 8696 89
imp 191 8697
imp 2165 8698
all 8699
spec 1888 17 2363
spec 8700 1 8701
spec 8691 5 8702
mp 1850 8703 8634
imp 277 428
spec 564 5 2363
spec 8705 1 8706
mp 205 8707 2363
mp 384 8704 8708
mp 8675 8689 8709
mp 8669 8670 8710
intro 8711
dne 8712
intro 8713
intro 8714
gen 8715
gen 8716
gen 8717
mp 1899 8665 8718
intro 8719
= 25 173
imp 8721 89
all 8722
imp 8723 89
= 118 288
imp 8725 89
all 8726
imp 8727 89
imp 8577 126
imp 8728 8729
= 133 17
imp 8731 89
all 8732
imp 8733 89
imp 113 640
imp 8734 8735
all 8736
spec 130 5 2363
spec 8737 6 8738
spec 8730 1 8739
spec 107 5 2363
mp 8724 8740 8741
mp 191 8742 2363
= 6780 17
imp 8744 89
all 8745
imp 8746 89
= 164 17
imp 8748 89
all 8749
imp 8750 89
= 6780 140
imp 8752 89
all 8753
imp 8754 89
+ 132 369
+ 8756 1
= 8757 138
imp 8758 89
all 8759
imp 8760 89
= 139 5
imp 8762 89
all 8763
imp 8764 89
= 8757 5
imp 8766 89
all 8767
imp 8768 89
imp 8765 8769
imp 8761 8770
+ 369 517
+ 8772 1
= 8773 17
imp 8774 89
all 8775
imp 8776 89
= 8773 5
imp 8778 89
all 8779
imp 8780 89
imp 113 8781
imp 8777 8782
all 8783
spec 130 1809 2363
spec 8784 25 8785
spec 8771 5 8786
= 118 117
imp 8788 89
all 8789
imp 8790 89
= 133 132
imp 8792 89
all 8793
imp 8794 89
= 1718 5
imp 8796 89
all 8797
imp 8798 89
= 8757 6783
imp 8800 89
all 8801
imp 8802 89
imp 8799 8803
imp 8795 8804
= 1718 369
imp 8806 89
all 8807
imp 8808 89
+ 369 17
+ 8810 1
= 8811 480
imp 8812 89
all 8813
imp 8814 89
imp 113 8815
imp 8809 8816
all 8817
= 2869 117
imp 8819 89
all 8820
imp 8821 89
+ 517 17
+ 8823 1
= 8824 140
imp 8825 89
all 8826
imp 8827 89
imp 113 8828
imp 8822 8829
all 8830
all 8831
spec 149 17 2363
spec 8832 17 8833
spec 8818 117 8834
spec 8805 1 8835
spec 97 17 2363
mp 8791 8836 8837
= 1833 5
imp 8839 89
all 8840
imp 8841 89
= 1729 5
imp 8843 89
all 8844
imp 8845 89
imp 197 8799
imp 8846 8847
spec 1216 117 2363
spec 8848 1 8849
+ 138 1729
= 1818 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 8842
imp 8842 8858
imp 8860 89
imp 8859 8861
+ 8810 2035
= 2034 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 8846
imp 8846 8870
imp 8872 89
imp 8871 8873
imp 8874 89
= 5717 5635
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
= 2035 5
imp 8883 89
all 8884
imp 8885 89
imp 8882 8886
imp 8886 8882
imp 8888 89
imp 8887 8889
imp 8890 89
all 8891
spec 1878 117 2363
spec 8892 17 8893
spec 8875 1 8894
mp 8859 2363 2363
intro 8896
intro 8897
mp 8862 8895 8898
intro 8899
dne 8900
= 1 140
refl 25
law 8903
subst 8902 25 5 2363 8904
subst 6953 5 25 8905 2363
mp 8858 8901 8906
mp 8842 8850 8907
mp 197 8908 2363
mp 640 8838 8909
mp 8755 8787 8910
= 140 1
imp 8912 8765
spec 115 25 2363
spec 8913 5 8914
mp 110 8915 2363
mp 8751 8911 8916
intro 8917
imp 8587 7698
spec 194 17 2363
spec 8919 5 8920
mp 1690 8921 2363
= 7330 1
= 7330 118
refl 7319
law 8925
subst 8924 0 1 5357 8926
subst 8923 25 5 2363 8927
= 1 7330
subst 8929 7319 17 7321 8926
subst 4158 7319 5 8928 8930
mp 37 8922 8931
intro 8932
mp 197 8918 8933
mp 8747 2363 8934
intro 8935
gen 8936
mp 112 8743 8937
intro 8938
dne 8939
intro 8940
intro 8941
gen 8942
gen 8943
gen 8944
mp 1889 8720 8945
intro 8946
+ 0 1833
= 1842 8948
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
+ 0 1729
= 5780 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 8842
spec 1804 17 2363
spec 8964 1 8965
+ 1863 736
+ 7330 1833
= 8967 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
+ 1809 1807
+ 7319 1729
= 8976 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
= 1906 8956
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8984 8991
+ 1806 2033
+ 1809 2035
= 8993 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
= 6085 5606
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9001 9008
all 9009
+ 1806 5499
+ 1809 2853
= 9011 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 9019 5633
all 9020
all 9021
spec 1830 17 2363
spec 9022 1 9023
spec 9010 0 9024
spec 8992 5 9025
+ 2103 1807
= 9027 1907
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
+ 5 0
= 1 7319
add0 5
law 9037
refl 9035
law 9039
subst 9036 9035 5 9038 9040
refl 8
law 9042
spec 8621 8 8632
mp 1871 9044 2363
subst 8620 8 8 9043 9045
subst 9034 5 9035 9041 9046
mp 8975 9026 9047
mp 8955 8966 9048
intro 9049
mp 1872 2363 9050
= 8967 1843
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
+ 2103 1729
= 5780 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9034 9066
spec 8630 8 8631
spec 9067 5 9068
+ 132 0
+ 9070 1729
= 5780 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 8991 8984
imp 9008 9001
all 9080
imp 5633 9019
all 9082
all 9083
spec 1858 17 2363
spec 9084 1 9085
spec 9081 0 9086
spec 9079 5 9087
imp 8842 8963
spec 1861 17 2363
spec 9089 1 9090
mp 1783 9091 2363
mp 8955 9088 9092
subst 9078 8 8 9043 9093
subst 9034 9035 5 9038 9094
mp 9058 9069 9095
intro 9096
mp 1873 9051 9097
intro 9098
gen 9099
gen 9100
gen 9101
mp 1879 8947 9102
intro 9103
= 1832 8948
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
+ 17 7449
= 9112 1795
imp 9113 89
all 9114
imp 9115 89
spec 9109 0 2363
+ 0 70
= 7382 9118
spec 9114 1 2363
= 9112 1
= 153 1
+ 0 153
= 1 9123
= 9123 1
+ 0 6102
spec 3 6102 2363
= 9123 2
refl 9118
law 9129
subst 9128 70 6102 6151 9130
subst 9125 9126 6102 9127 9131
subst 9124 9118 6102 9132 9130
subst 9122 6102 9118 9133 6151
= 1 153
refl 70
law 9136
subst 9135 70 5 2363 9137
subst 743 70 9118 9134 9138
= 9112 25
refl 7382
law 9141
subst 9140 7381 0 7455 9142
subst 9121 9035 5 9038 9143
subst 9121 5 9118 9139 9144
mp 9119 9120 9145
intro 9146
mp 9116 9117 9147
intro 9148
mp 9111 2363 9149
intro 9150
gen 9151
mp 1212 2363 9152
intro 9153
dne 9154
intro 9155
gen 9156
gen 9157
mp 1862 9104 9158
intro 9159
+ 6865 2033
+ 6759 2035
= 9161 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
+ 132 517
+ 9170 5499
+ 8756 2853
= 9171 9172
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
= 6888 9162
imp 9180 89
all 9181
imp 9182 89
spec 9177 5 2363
spec 9181 1 2363
= 6888 1
+ 17 1818
+ 117 6081
= 9188 1
+ 17 1819
+ 117 6085
= 9191 1
= 1 6792
= 6792 1
subst 9194 6758 6754 6791 6796
subst 9193 1810 6754 9195 6795
= 9191 118
refl 9190
law 9198
subst 9197 1819 6161 6224 9199
subst 9192 6762 6754 6772 9200
subst 9192 6754 1810 9196 9201
= 9188 118
refl 9187
law 9204
subst 9203 1818 1819 2363 9205
subst 9189 9190 1810 9202 9206
= 1 9188
subst 9203 1818 6238 6297 9205
subst 9189 6868 6838 6873 9209
subst 9208 9187 6838 9210 9205
subst 9186 6864 6838 6887 6892
subst 9186 6838 9187 9211 9212
subst 9186 9187 1810 9207 9213
mp 1811 9185 9214
intro 9215
mp 9183 9184 9216
intro 9217
mp 9179 2363 9218
intro 9219
gen 9220
mp 1822 2363 9221
intro 9222
dne 9223
mp 9169 2363 9224
intro 9225
gen 9226
mp 1825 2363 9227
intro 9228
dne 9229
intro 9230
gen 9231
gen 9232
gen 9233
gen 9234
mp 1859 9160 9235
intro 9236
= 1906 8613
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
= 6085 6954
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
spec 9249 1 2363
= 1834 1832
spec 9239 5 2363
+ 132 5941
= 1 9255
refl 1832
law 9257
subst 9256 1832 1834 2363 9258
mp 9253 9254 9259
intro 9260
mp 9241 9252 9261
intro 9262
mp 9251 2363 9263
intro 9264
gen 9265
mp 1837 2363 9266
intro 9267
dne 9268
mp 9244 2363 9269
intro 9270
gen 9271
mp 1840 2363 9272
intro 9273
dne 9274
intro 9275
gen 9276
gen 9277
gen 9278
mp 1854 9237 9279
intro 9280
= 6081 2036
imp 9282 89
all 9283
imp 9284 89
spec 5936 5 2363
spec 9283 1 2363
= 9187 9190
+ 1 6081
+ 1 6085
= 9289 9290
= 6081 6085
imp 9291 9292
+ 1 8117
= 9294 13
= 8117 5
imp 9295 9296
all 9297
spec 46 1818 2363
spec 9298 1819 9299
spec 9293 17 9300
= 1 9191
subst 9302 9190 6754 9201 9199
subst 9194 6754 9190 9303 9195
subst 9186 1810 9190 9304 2363
= 1 6888
subst 9306 1808 6838 9212 6891
subst 9189 6838 1808 9307 9210
subst 9189 1808 9190 9305 9308
mp 9288 9301 9309
mp 1820 9287 9310
intro 9311
mp 9285 9286 9312
intro 9313
mp 5938 2363 9314
intro 9315
gen 9316
mp 1813 2363 9317
intro 9318
dne 9319
mp 2043 2363 9320
intro 9321
gen 9322
mp 1816 2363 9323
intro 9324
dne 9325
intro 9326
gen 9327
gen 9328
gen 9329
gen 9330
mp 1831 9281 9331
intro 9332
= 1833 117
imp 9334 89
all 9335
imp 9336 89
+ 117 151
= 1833 9338
imp 9339 89
all 9340
imp 9341 89
= 1833 151
imp 9343 89
all 9344
imp 9345 89
= 1729 6783
imp 9347 89
all 9348
imp 9349 89
= 1729 132
imp 9351 89
all 9352
imp 9353 89
imp 9350 9354
imp 8846 9355
= 2035 18
imp 9357 89
all 9358
imp 9359 89
= 2035 17
imp 9361 89
all 9362
imp 9363 89
imp 9360 9364
imp 8886 9365
all 9366
spec 1792 117 2363
spec 9367 17 9368
spec 9356 153 9369
= 153 153
spec 9344 5 2363
refl 153
law 9373
mp 9371 9372 9374
intro 9375
mp 9346 9370 9376
= 243 1794
spec 9340 1 2363
= 736 1
= 1 9338
refl 1794
law 9382
subst 9381 1794 1795 2363 9383
+ 0 736
= 1 9385
= 9385 1
+ 0 1178
spec 3 1178 2363
= 9385 2
spec 6396 1 6397
refl 1795
law 9392
subst 9390 243 1178 9391 9393
subst 9387 9388 1178 9389 9394
subst 9386 1795 1178 9395 9393
subst 9380 1178 1795 9396 9391
subst 9380 1795 1794 9384 9397
mp 9378 9379 9398
intro 9399
mp 9342 9377 9400
mp 9337 2363 9401
intro 9402
gen 9403
mp 1798 2363 9404
intro 9405
dne 9406
mp 247 2363 9407
intro 9408
gen 9409
mp 1801 2363 9410
intro 9411
dne 9412
intro 9413
gen 9414
gen 9415
mp 1805 9333 9416
intro 9417
= 243 8642
imp 9419 89
all 9420
imp 9421 89
= 1833 17
imp 9423 89
all 9424
imp 9425 89
= 1833 18
imp 9427 89
all 9428
imp 9429 89
imp 9430 8842
imp 9426 9431
= 1729 17
imp 9433 89
all 9434
imp 9435 89
= 1729 18
imp 9437 89
all 9438
imp 9439 89
imp 9440 8846
imp 9436 9441
all 9442
spec 1787 17 2363
spec 9443 1 9444
spec 9432 5 9445
mp 1783 9446 2363
spec 7521 1 7522
subst 8842 8 13 9448 2363
mp 9422 9447 9449
intro 9450
intro 9451
gen 9452
gen 9453
gen 9454
mp 1793 9418 9455
intro 9456
= 1833 1863
imp 9458 89
all 9459
= 1729 117
imp 9461 89
all 9462
imp 9463 89
+ 2103 1
= 9465 132
imp 9466 89
all 9467
imp 9468 89
spec 92 132 2363
subst 8886 0 17 7950 9470
intro 9471
= 118 0
imp 9473 89
all 9474
imp 9475 89
spec 1774 17 2363
+ 0 132
= 6780 9478
imp 9479 89
all 9480
imp 9481 89
+ 0 5
= 6784 9483
imp 9484 89
all 9485
imp 9486 89
= 133 0
imp 9488 89
all 9489
imp 9490 89
imp 9487 9491
+ 480 1
= 9493 18
imp 9494 89
all 9495
imp 9496 89
= 1718 17
imp 9498 89
all 9499
imp 9500 89
imp 9497 9501
all 9502
spec 171 17 2363
spec 9503 0 9504
spec 9492 117 9505
= 9465 9478
imp 9507 89
all 9508
imp 9509 89
= 6780 2103
imp 9511 89
all 9512
imp 9513 89
= 8757 2106
imp 9515 89
all 9516
imp 9517 89
+ 2106 1
= 9519 5
imp 9520 89
all 9521
imp 9522 89
imp 9523 8769
imp 9518 9524
+ 0 117
spec 8784 1863 8785
spec 9525 9526 9527
= 1809 1863
= 6759 1
imp 9530 8769
spec 115 1809 2363
spec 9531 1863 9532
refl 1863
law 9534
subst 2104 1863 1809 6799 9535
mp 9529 9533 9536
mp 9514 9528 9537
= 133 9478
imp 9539 89
all 9540
imp 9541 89
= 9519 369
imp 9543 89
all 9544
imp 9545 89
imp 8799 9523
imp 9546 9547
+ 6530 1
= 9549 17
imp 9550 89
all 9551
imp 9552 89
= 9549 5
imp 9554 89
all 9555
imp 9556 89
imp 113 9557
imp 9553 9558
all 9559
spec 130 1863 2363
spec 9560 117 9561
spec 9548 9526 9562
mp 9469 9563 2363
= 117 9526
imp 3991 8799
spec 115 117 2363
spec 9566 9526 9567
= 1 9478
spec 3 117 2363
refl 9526
law 9571
subst 9569 9526 117 9570 9572
mp 9565 9568 9573
mp 9542 9564 9574
mp 9510 9538 9575
mp 9482 9506 9576
mp 9476 9477 9577
mp 755 9472 9578
intro 9579
= 7672 132
imp 9581 89
all 9582
imp 9583 89
= 9465 1807
imp 9585 89
all 9586
imp 9587 89
= 9519 5939
imp 9589 89
all 9590
imp 9591 89
+ 5939 1
= 9593 5
imp 9594 89
all 9595
imp 9596 89
imp 9597 9523
imp 9592 9598
spec 9560 1833 9561
spec 9599 117 9600
= 1863 1833
= 2103 1
imp 9603 9523
spec 115 1863 2363
spec 9604 1833 9605
= 1 1807
refl 1833
law 9608
subst 9607 1833 1863 2363 9609
mp 9602 9606 9610
mp 9588 9601 9611
= 7476 132
imp 9613 89
all 9614
imp 9615 89
= 7672 5941
imp 9617 89
all 9618
imp 9619 89
= 9593 6108
imp 9621 89
all 9622
imp 9623 89
+ 6108 1
= 9625 5
imp 9626 89
all 9627
imp 9628 89
imp 9629 9597
imp 9624 9630
+ 8116 1
= 9632 17
imp 9633 89
all 9634
imp 9635 89
= 9632 5
imp 9637 89
all 9638
imp 9639 89
imp 113 9640
imp 9636 9641
all 9642
spec 130 1833 2363
spec 9643 736 9644
spec 9631 117 9645
= 9593 2033
imp 9647 89
all 9648
imp 9649 89
imp 113 9650
imp 2873 9651
= 8406 524
imp 9653 89
all 9654
imp 9655 89
+ 5959 1
= 9657 5499
imp 9658 89
all 9659
imp 9660 89
imp 113 9661
imp 9656 9662
all 9663
= 8461 117
imp 9665 89
all 9666
imp 9667 89
+ 5675 1
= 9669 153
imp 9670 89
all 9671
imp 9672 89
imp 113 9673
imp 9668 9674
all 9675
all 9676
spec 162 132 2363
spec 9677 132 9678
spec 9664 1 9679
spec 9652 5 9680
spec 97 132 2363
mp 8809 9681 9682
imp 277 269
spec 211 5 2363
spec 9684 1 9685
mp 205 9686 2363
mp 209 9683 9687
mp 9620 9646 9688
= 736 117
= 5941 1
imp 9691 9629
spec 115 736 2363
spec 9692 117 9693
mp 9690 9694 2363
mp 9616 9689 9695
mp 9584 9612 9696
mp 9469 9580 9697
mp 9464 2363 9698
intro 9699
= 2035 132
imp 9701 89
all 9702
imp 9703 89
spec 9702 1 2363
= 8613 2103
= 6797 6216
= 2033 132
imp 9707 9708
+ 1 5959
= 9710 13
= 5959 5
imp 9711 9712
all 9713
spec 46 1729 2363
spec 9714 117 9715
spec 9709 132 9716
= 2034 1
+ 5941 1729
+ 6108 2033
= 9720 1
* 369 25
* 517 140
= 9723 1
= 9723 2035
refl 9722
law 9726
subst 9725 25 5 2363 9727
subst 9724 1807 2103 2363 9728
= 1 9723
* 517 118
+ 6108 2035
= 9731 9732
* 524 8
+ 5499 2853
= 9734 9735
all 9736
spec 74 369 2363
spec 9737 17 9738
spec 9733 1 9739
subst 9730 9722 9719 9740 9727
subst 9721 9722 2103 9729 9741
= 2034 6797
= 1 6108
refl 5941
law 9745
subst 9744 5941 132 2363 9746
refl 8613
law 9748
subst 9743 132 5941 9747 9749
subst 9718 9719 2103 9742 9750
mp 9706 9717 9751
mp 9461 9705 9752
intro 9753
mp 9704 2363 9754
intro 9755
gen 9756
mp 112 2363 9757
intro 9758
dne 9759
mp 9464 2363 9760
intro 9761
mp 205 9700 9762
intro 9763
dne 9764
mp 9464 2363 9765
intro 9766
gen 9767
mp 9460 2363 9768
intro 9769
dne 9770
mp 9426 2363 9771
intro 9772
gen 9773
mp 246 2363 9774
intro 9775
dne 9776
intro 9777
intro 9778
gen 9779
gen 9780
gen 9781
mp 1788 9457 9782
intro 9783
spec 219 1 2363
spec 218 0 9785
mp 1773 9786 2363
mp 102 9787 5251
intro 9788
gen 9789
mp 1775 9784 9790
intro 9791
imp 1636 234
imp 2439 9793
spec 7931 1005 7932
spec 9794 132 9795
mp 2439 9796 2554
mp 1497 9797 2363
mp 1484 7155 9798
mp 1734 2363 2363
intro 9800
intro 9801
mp 1736 9799 9802
intro 9803
dne 9804
= 5 1746
imp 2788 9806
+ 3869 132
= 5486 9808
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 688 9813
imp 9814 89
imp 2793 9815
imp 9816 89
imp 9807 9817
imp 9818 89
= 17 1746
imp 2788 9820
+ 2035 117
= 9822 9808
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 6936 9827
imp 9828 89
imp 2793 9829
imp 9830 89
imp 9821 9831
imp 9832 89
= 117 9808
imp 2843 9834
+ 2853 132
+ 4367 369
= 9836 9837
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 7685 9842
imp 9843 89
imp 2848 9844
imp 9845 89
imp 9835 9846
imp 9847 89
= 1 9808
imp 2843 9849
= 2854 9837
imp 9851 89
all 9852
imp 9853 89
imp 9854 89
imp 2852 9855
imp 9856 89
imp 2848 9857
imp 9858 89
imp 9850 9859
imp 9860 89
imp 9861 4158
imp 9848 9862
= 5 9837
imp 847 9864
+ 859 17
+ 4423 517
= 9866 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 829 9872
imp 9873 89
imp 854 9874
imp 9875 89
imp 9865 9876
imp 9877 89
= 1 9837
imp 847 9879
= 860 9867
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 858 9885
imp 9886 89
imp 854 9887
imp 9888 89
imp 9880 9889
imp 9890 89
imp 9891 109
imp 9878 9892
all 9893
= 5 9867
imp 755 9895
+ 4477 524
= 762 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 761 9902
imp 9903 89
imp 498 9904
imp 9905 89
imp 9896 9906
imp 9907 89
= 1 9867
imp 755 9909
= 776 9897
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 428 9915
imp 9916 89
imp 498 9917
imp 9918 89
imp 9910 9919
imp 9920 89
imp 9921 109
imp 9908 9922
all 9923
all 9924
spec 792 1746 2363
spec 9925 369 9926
spec 9894 17 9927
spec 9863 5 9928
* 369 198
+ 9930 17
= 9931 1746
imp 9932 89
imp 6936 9933
imp 9934 89
* 517 6
+ 9936 1
= 9937 9808
imp 9938 89
imp 2852 9939
imp 9940 89
imp 9941 9861
= 7714 9837
imp 9943 89
imp 858 9944
imp 9945 89
imp 9946 9891
all 9947
= 1677 9867
imp 9949 89
imp 428 9950
imp 9951 89
imp 9952 9921
all 9953
all 9954
spec 1685 1746 2363
spec 9955 369 9956
spec 9948 198 9957
spec 9942 17 9958
= 9822 369
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 6936 9964
imp 2788 4788
imp 9965 89
imp 2793 9967
imp 9968 89
imp 9966 9969
mp 9968 2363 2363
intro 9971
intro 9972
mp 9970 2363 9973
intro 9974
dne 9975
= 1006 517
imp 9977 89
all 9978
imp 9979 89
spec 9794 369 9795
mp 2439 9981 2554
mp 9980 9982 2363
mp 2793 9976 9983
mp 6936 2363 2363
intro 9985
intro 9986
mp 9965 9984 9987
intro 9988
dne 9989
mp 6936 2363 9990
+ 9936 117
= 9992 1
+ 369 1730
+ 2033 117
+ 517 9995
= 9996 1
= 6530 1
+ 1701 132
+ 4764 369
= 10000 1
+ 4764 117
= 6216 9808
= 1 4832
mp 4766 2363 2363
intro 10005
intro 10006
mp 4774 2363 10007
intro 10008
dne 10009
mp 4763 10010 2363
refl 4764
law 10012
subst 10004 4764 1696 10011 10013
refl 1746
law 10015
subst 10003 1696 4764 10014 10016
+ 51 6759
+ 51 10018
+ 4832 132
= 1 10020
= 10020 1
+ 51 132
+ 51 10023
+ 10024 117
+ 51 369
+ 51 10026
+ 10027 132
= 10028 1
+ 10023 117
+ 51 10030
+ 10026 132
+ 51 10032
= 10033 221
= 10032 1
+ 51 2103
+ 51 2106
= 10037 221
spec 6289 117 6290
refl 10036
law 10040
subst 10038 2103 6759 10039 10041
+ 10026 1
+ 51 1718
= 10043 10044
spec 2600 132 2601
spec 10045 117 10046
subst 10035 10036 10018 10042 10047
refl 10031
law 10049
subst 10034 10030 10018 10048 10050
+ 10027 1
+ 51 10043
= 10052 10053
spec 2600 10023 2601
spec 10054 117 10055
subst 10029 10031 10019 10051 10056
= 10020 6216
= 4832 1
+ 2583 132
spec 2595 132 2602
= 4832 6288
subst 10062 1005 2583 2664 10013
subst 10059 10060 10024 10061 10063
refl 10002
law 10065
subst 10058 4764 10024 10064 10066
subst 10022 10025 10019 10057 10067
subst 10021 10002 10019 10068 10066
+ 51 117
+ 51 10070
+ 10071 132
+ 10024 369
= 10073 1
+ 10070 132
+ 51 10075
+ 10023 369
+ 51 10077
= 10078 221
+ 10023 1
+ 51 133
= 10080 10081
spec 2600 117 2601
spec 10082 132 10083
refl 10076
law 10085
subst 10079 10075 10018 10084 10086
+ 10024 1
+ 51 10080
= 10088 10089
spec 2600 10070 2601
spec 10090 132 10091
subst 10074 10076 10019 10087 10092
= 10000 6288
= 4764 1
+ 2583 117
spec 2595 117 2602
= 4764 6216
refl 1701
law 10099
subst 10098 1005 2583 2664 10100
subst 10095 10096 10071 10097 10101
refl 9999
law 10103
subst 10094 1701 10071 10102 10104
subst 10001 10072 10019 10093 10105
subst 10001 10019 10002 10069 10106
subst 10001 10002 1746 10017 10107
= 6288 10000
= 1 4764
= 1701 369
imp 9980 10111
= 2869 1005
imp 10113 89
all 10114
imp 10115 89
imp 10116 1710
imp 10117 89
imp 10112 10118
mp 10112 2363 2363
intro 10120
intro 10121
mp 10119 2363 10122
intro 10123
dne 10124
mp 9980 10125 2363
subst 10110 1701 369 10126 10100
refl 369
law 10128
subst 4612 369 1701 10127 10129
subst 10109 1701 369 10130 10104
subst 9998 9999 1746 10108 10131
= 2869 6530
= 1 9995
refl 1730
law 10135
subst 10134 1730 132 2363 10136
refl 2106
law 10138
subst 10133 132 1730 10137 10139
subst 9997 2106 1746 10132 10140
+ 6118 8692
= 1 9996
+ 6118 17
+ 369 10144
+ 1026 117
+ 517 10146
= 10147 1
+ 6118 8810
+ 517 117
+ 1026 10150
= 10151 6201
spec 8277 17 8278
refl 10149
law 10154
subst 10152 8810 8692 10153 10155
+ 517 6201
+ 1026 2869
= 10157 10158
+ 524 8
+ 5 8406
= 10160 10161
all 10162
spec 34 369 2363
spec 10163 6118 10164
spec 10159 17 10165
subst 10148 10149 10142 10156 10166
= 9996 2869
= 9995 6826
subst 10169 1729 6118 6129 10136
refl 9994
law 10171
subst 10168 1730 10144 10170 10172
subst 9997 10145 10142 10167 10173
subst 10143 9994 10142 10174 10172
+ 6118 369
+ 10176 17
+ 1026 517
+ 10178 117
= 10179 1
+ 10178 1
= 10181 10158
spec 6821 369 6822
spec 10182 17 10183
subst 10180 10149 10142 10156 10184
= 9992 6826
= 9936 1
* 369 221
* 517 2596
= 10189 1
+ 369 6118
spec 8277 6118 8278
* 369 51
+ 10193 1729
* 517 51
+ 10195 2033
= 10196 1
+ 369 1729
+ 517 2033
= 10199 2869
refl 10198
law 10201
subst 10200 1729 6118 6129 10202
= 10196 6797
spec 53 369 2363
refl 10194
law 10206
subst 10204 10193 369 10205 10207
subst 10197 10198 10191 10203 10208
* 517 221
+ 10195 2035
= 10210 10211
spec 9737 51 9738
spec 10212 1 10213
subst 10190 10194 10191 10209 10214
subst 10190 10191 10176 10192 10215
= 9936 2035
= 6 1
+ 1 51
spec 15 1 2363
spec 14 51 10220
+ 5 51
= 1 10222
= 10222 1
+ 1 0
s 10225
s 9035
= 10227 198
add0 1
law 10229
refl 10226
law 10231
subst 10228 10225 1 10230 10232
addS 1 0
law 10234
subst 10224 10226 198 10233 10235
refl 10219
law 10237
subst 10223 10219 198 10236 10238
subst 10218 10219 221 10221 10239
refl 9930
law 10241
subst 10217 198 221 10240 10242
subst 10187 10188 10176 10216 10243
refl 9931
law 10245
subst 10186 9930 10176 10244 10246
subst 9993 10177 10142 10185 10247
subst 9993 10142 9994 10175 10248
subst 9993 9994 1746 10141 10249
mp 9932 9991 10250
intro 10251
mp 9935 9959 10252
mp 9833 9929 10253
mp 9819 10254 2363
mp 37 2363 10255
intro 10256
gen 10257
mp 1733 9805 10258
intro 10259
dne 10260
intro 10261
intro 10262
intro 10263
intro 10264
intro 10265
intro 10266
gen 10267
gen 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 1769 9792 10273
intro 10274
= 17 17
imp 1641 10276
+ 70 117
= 10278 117
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 1690 10283
imp 10284 89
imp 230 10285
imp 10286 89
imp 10277 10287
imp 10288 89
imp 7810 89
imp 5275 109
imp 10290 10291
all 10292
imp 755 4856
= 762 517
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 761 10299
imp 10300 89
imp 498 10301
imp 10302 89
imp 10294 10303
imp 10304 89
imp 755 5281
= 776 517
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 428 10311
imp 10312 89
imp 498 10313
imp 10314 89
imp 10306 10315
imp 10316 89
imp 10317 109
imp 10305 10318
all 10319
all 10320
spec 792 17 2363
spec 10321 5 10322
spec 10293 1 10323
spec 789 17 10324
mp 1655 10325 2363
+ 7389 17
= 10327 17
imp 10328 89
imp 1690 10329
imp 10330 89
+ 7381 1
= 10332 117
imp 10333 89
imp 428 10334
imp 10335 89
imp 10336 787
imp 7408 5275
all 10338
imp 7421 10317
all 10340
all 10341
spec 1685 17 2363
spec 10342 5 10343
spec 10339 0 10344
spec 10337 17 10345
mp 1690 2363 2363
+ 7381 117
= 10348 1
+ 0 17
spec 3 17 2363
= 10348 6826
mul0 5
law 10353
refl 10327
law 10355
subst 10352 7389 0 10354 10356
subst 10349 10350 17 10351 10357
mp 10328 10347 10358
intro 10359
mp 10331 10346 10360
mp 10289 10326 10361
intro 10362
intro 10363
gen 10364
gen 10365
gen 10366
mp 1695 10275 10367
intro 10368
mp 775 2363 7954
mp 428 2363 7945
spec 778 5 2363
mp 1680 2363 7595
intro 10373
dne 10374
mp 1678 10372 10375
intro 10376
mp 780 10371 10377
intro 10378
intro 10379
mp 784 10370 10380
intro 10381
intro 10382
gen 10383
gen 10384
gen 10385
gen 10386
mp 1686 10369 10387
intro 10388
+ 198 5
= 10390 17
spec 426 5 2363
+ 6 17
= 10393 1
mp 1661 2363 2363
intro 10395
intro 10396
mp 1668 2363 10397
intro 10398
dne 10399
mp 770 2363 2363
intro 10401
intro 10402
mp 772 2363 10403
intro 10404
dne 10405
mp 498 10406 2363
mp 761 2363 2363
intro 10408
intro 10409
mp 768 10407 10410
intro 10411
dne 10412
mp 761 10400 10413
+ 51 13
+ 173 5
= 1 10416
= 10416 1
+ 51 17
+ 10419 5
= 10420 1
+ 51 18
= 10422 221
refl 2598
law 10424
subst 10423 8 13 9448 10425
+ 10419 1
+ 51 25
= 10427 10428
spec 2600 5 2601
spec 10429 1 10430
subst 10421 2598 10415 10426 10431
= 10416 13
= 173 1
spec 7521 51 7522
+ 17 51
= 1 10436
= 10436 1
s 7319
= 10439 198
refl 10227
law 10441
subst 10440 9035 5 9038 10442
addS 5 0
law 10444
subst 10438 10227 6 10443 10445
refl 10222
law 10447
subst 10437 10222 6 10446 10448
subst 10434 10222 2596 10435 10449
refl 7
law 10451
subst 10433 6 2596 10450 10452
subst 10418 2597 10415 10432 10453
subst 10417 7 10415 10454 10452
+ 221 5
spec 2600 1 2601
spec 2599 5 10457
= 10393 42
refl 10390
law 10460
subst 10459 198 221 10240 10461
subst 10394 10456 10415 10458 10462
subst 10394 10415 7 10455 10463
subst 10394 7 17 10414 10464
mp 10391 10392 10465
intro 10466
intro 10467
intro 10468
intro 10469
gen 10470
gen 10471
gen 10472
gen 10473
mp 1676 10389 10474
intro 10475
mp 1652 2363 2363
intro 10477
intro 10478
mp 1654 2363 10479
intro 10480
dne 10481
mp 230 10482 2363
mp 384 2363 2363
intro 10484
intro 10485
mp 1650 10483 10486
intro 10487
dne 10488
intro 10489
intro 10490
gen 10491
gen 10492
gen 10493
mp 1660 10476 10494
intro 10495
= 1006 1600
imp 10497 89
all 10498
imp 10499 89
imp 2325 1636
imp 10500 10501
imp 113 1636
imp 1632 10503
all 10504
spec 130 1005 2363
spec 10505 1600 10506
spec 10502 1 10507
+ 1005 51
= 10509 1600
spec 10498 51 2363
= 10509 1
= 1 1600
subst 10513 1600 2584 2669 2666
= 10509 10219
refl 10509
law 10516
subst 10515 1005 2583 2664 10517
subst 10512 2590 2584 2603 10518
subst 10512 2584 1600 10514 10519
mp 10510 10511 10520
intro 10521
mp 10500 10508 10522
mp 2325 10523 2750
intro 10524
intro 10525
gen 10526
gen 10527
mp 1640 10496 10528
intro 10529
imp 1558 1045
all 10531
all 10532
imp 10533 1577
imp 10534 89
imp 10535 89
imp 1021 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 1593 1045
all 10545
all 10546
s 6046
+ 10548 1
= 10549 1602
imp 10550 89
all 10551
imp 10552 89
+ 1607 6046
= 17 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10553 10559
imp 10560 89
imp 10561 89
imp 10547 10562
imp 10563 89
imp 10564 89
imp 1021 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10544 10573
spec 1315 1 2363
spec 1314 51 10575
spec 10574 1 10576
spec 1588 1 2363
mp 1588 10577 10578
gen 10579
mp 1628 10530 10580
intro 10581
spec 56 1 2363
= 10549 1563
imp 10584 89
all 10585
imp 10586 89
+ 1568 6046
= 17 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 10587 10593
imp 10594 89
imp 10595 89
imp 10533 10596
imp 10597 89
imp 10598 89
imp 1021 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 1072 10607
spec 1314 0 10575
spec 10608 51 10609
spec 1248 1 2363
mp 1248 10610 10611
subst 10544 55 1 10583 10612
gen 10613
mp 1589 10582 10614
intro 10615
= 1006 6
imp 10617 89
all 10618
imp 10619 89
imp 10620 234
spec 257 51 2363
spec 10621 1 10622
imp 1025 1522
all 10624
all 10625
imp 10626 1237
imp 10627 89
imp 10628 89
imp 1021 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
= 1006 1005
imp 10638 89
all 10639
imp 10640 89
imp 2457 1636
imp 10637 10642
imp 498 10643
imp 10641 10644
= 567 1008
imp 10646 89
all 10647
imp 10648 89
+ 1013 132
= 17 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10657 89
imp 10626 10658
imp 10659 89
imp 10660 89
imp 1021 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 2520 191
imp 10669 10670
imp 364 10671
imp 10641 10672
all 10673
imp 2457 191
imp 10669 10675
imp 498 10676
imp 10641 10677
all 10678
all 10679
imp 2542 10675
imp 991 10681
imp 10641 10682
all 10683
all 10684
all 10685
spec 1505 1005 2363
spec 10686 0 10687
spec 10680 5 10688
spec 10674 51 10689
spec 10645 198 10690
spec 97 1005 2363
mp 10641 10691 10692
mp 230 10693 2363
spec 1248 1005 2363
mp 10637 10694 10695
mp 1550 10696 2363
mp 10620 10623 10697
intro 10698
intro 10699
gen 10700
gen 10701
mp 1554 10616 10702
intro 10703
+ 6006 1
= 10705 5
imp 10706 89
all 10707
imp 10708 89
= 174 6006
imp 10710 89
all 10711
imp 10712 89
= 670 6413
imp 10714 89
all 10715
imp 10716 89
+ 6413 1
= 10718 5
imp 10719 89
all 10720
imp 10721 89
imp 10722 8577
imp 10717 10723
* 5 132
spec 8590 10725 8591
spec 10724 1 10726
* 51 17
s 10728
+ 10729 1
= 10730 6006
imp 10731 89
all 10732
imp 10733 89
= 174 10729
imp 10735 89
all 10736
imp 10737 89
* 51 117
s 10739
= 670 10740
imp 10741 89
all 10742
imp 10743 89
+ 10740 1
= 10745 5
imp 10746 89
all 10747
imp 10748 89
imp 10749 8577
imp 10744 10750
spec 8590 1008 8591
spec 10751 10725 10752
= 6 1008
imp 10434 8577
spec 115 6 2363
spec 10755 1008 10756
= 1 10729
= 10729 1
= 10729 198
spec 56 5 2363
refl 1008
law 10762
subst 10760 1007 5 10761 10763
subst 10759 6 10222 10449 10764
subst 10759 10222 2596 10435 10765
subst 10758 1008 2596 10766 10763
subst 10434 2596 1008 10767 10450
mp 10754 10757 10768
mp 10738 10753 10769
= 7476 6006
imp 10771 89
all 10772
imp 10773 89
= 10730 5941
imp 10775 89
all 10776
imp 10777 89
= 10745 6108
imp 10779 89
all 10780
imp 10781 89
imp 9629 10749
imp 10782 10783
* 51 132
s 10785
+ 10786 1
= 10787 17
imp 10788 89
all 10789
imp 10790 89
= 10787 5
imp 10792 89
all 10793
imp 10794 89
imp 113 10795
imp 10791 10796
all 10797
spec 130 1008 2363
spec 10798 736 10799
spec 10784 10725 10800
= 25 17
imp 10802 89
all 10803
imp 10804 89
= 10745 2033
imp 10806 89
all 10807
imp 10808 89
imp 126 10809
imp 498 10810
imp 9980 10811
= 1006 524
imp 10813 89
all 10814
imp 10815 89
= 10730 5499
imp 10817 89
all 10818
imp 10819 89
imp 113 10820
imp 230 10821
imp 10816 10822
all 10823
= 10730 153
imp 10825 89
all 10826
imp 10827 89
imp 113 10828
imp 230 10829
imp 2443 10830
all 10831
all 10832
spec 1003 51 2363
spec 10833 132 10834
spec 10824 5 10835
spec 10812 5 10836
mp 1497 10837 2363
* 5 801
s 10839
+ 10840 1
= 10841 1031
imp 10842 89
all 10843
imp 10844 89
+ 1036 10839
= 132 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 330 10853
imp 3314 10854
all 10855
all 10856
* 2757 5
s 10858
= 670 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 117
= 17 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
imp 10872 89
imp 10857 10873
imp 10874 89
imp 10875 89
imp 1021 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 234
* 5 830
s 10886
+ 10887 1
= 10888 1031
imp 10889 89
all 10890
imp 10891 89
+ 1036 10886
= 132 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10892 10898
imp 10899 89
imp 330 10900
imp 688 10901
all 10902
all 10903
imp 10904 1193
imp 10905 89
imp 10906 89
imp 1021 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 234
all 10916
spec 1208 132 2363
spec 107 51 2363
mp 2439 9796 10919
mp 1497 10920 2363
mp 1484 10918 10921
spec 10917 117 10922
spec 10885 5 10923
mp 1458 10924 2363
mp 230 10838 10925
spec 97 5 2363
mp 10805 10926 10927
mp 10778 10801 10928
= 736 10725
spec 9692 10725 9693
spec 6467 5 6468
mp 10930 10931 10932
mp 10774 10929 10933
mp 10734 10770 10934
mp 10713 10727 10935
= 174 2812
imp 10937 89
all 10938
imp 10939 89
imp 10940 1367
all 10941
all 10942
* 132 524
s 10944
+ 10945 1
* 3415 5
s 10947
= 10946 10948
imp 10949 89
all 10950
imp 10951 89
* 1 10948
+ 10953 10944
= 17 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10952 10959
imp 10960 89
imp 10961 89
imp 10943 10962
imp 10963 89
imp 10964 89
imp 1021 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
= 2072 132
imp 10974 89
all 10975
imp 10976 89
= 174 3931
imp 10978 89
all 10979
imp 10980 89
imp 10981 10854
all 10982
all 10983
* 369 695
s 10985
+ 10986 1
* 3477 5
s 10988
= 10987 10989
imp 10990 89
all 10991
imp 10992 89
* 1 10989
+ 10994 10985
= 17 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10993 11000
imp 11001 89
imp 11002 89
imp 10984 11003
imp 11004 89
imp 11005 89
imp 1021 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 829 10854
all 11015
all 11016
imp 11017 2509
imp 11018 89
imp 11019 89
imp 1021 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 10722
imp 11014 11029
imp 10977 11030
imp 2793 11031
= 3097 369
imp 11033 89
all 11034
imp 11035 89
= 174 3961
imp 11037 89
all 11038
imp 11039 89
imp 11040 10901
all 11041
all 11042
* 3687 5
s 11044
= 567 11045
imp 11046 89
all 11047
imp 11048 89
* 1 11045
+ 11050 132
= 17 11051
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 11049 11056
imp 11057 89
imp 11058 89
imp 11043 11059
imp 11060 89
imp 11061 89
imp 1021 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 3314 10901
all 11071
all 11072
imp 11073 10873
imp 11074 89
imp 11075 89
imp 1021 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 113
imp 11070 11085
imp 11036 11086
imp 2848 11087
all 11088
= 3641 117
imp 11090 89
all 11091
imp 11092 89
= 174 3994
imp 11094 89
all 11095
imp 11096 89
* 5 837
s 11098
+ 11099 1
= 11100 1031
imp 11101 89
all 11102
imp 11103 89
+ 1036 11098
= 132 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11104 11110
imp 11111 89
imp 330 11112
imp 11097 11113
all 11114
all 11115
* 3932 5
s 11117
= 567 11118
imp 11119 89
all 11120
imp 11121 89
* 1 11118
+ 11123 132
= 17 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11122 11129
imp 11130 89
imp 11131 89
imp 11116 11132
imp 11133 89
imp 11134 89
imp 1021 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 1131 11113
all 11144
all 11145
imp 11146 1166
imp 11147 89
imp 11148 89
imp 1021 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 113
imp 11143 11158
imp 11093 11159
imp 854 11160
all 11161
all 11162
* 5 881
s 11164
+ 11165 1
= 11166 1031
imp 11167 89
all 11168
imp 11169 89
+ 1036 11164
= 132 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11170 11176
imp 11177 89
imp 330 11178
imp 829 11179
all 11180
all 11181
imp 11182 1447
imp 11183 89
imp 11184 89
imp 1021 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 1131 11179
all 11194
all 11195
imp 11196 1166
imp 11197 89
imp 11198 89
imp 1021 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 113
imp 11193 11208
imp 137 11209
imp 3310 11210
all 11211
all 11212
all 11213
spec 1492 132 2363
spec 11214 288 11215
spec 11163 17 11216
spec 11089 10725 11217
spec 11032 1 11218
mp 1484 11219 10921
mp 991 11220 2363
s 8144
+ 11222 1
= 11223 10989
imp 11224 89
all 11225
imp 11226 89
+ 10994 8144
= 17 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11227 11233
imp 11234 89
imp 11235 89
imp 10984 11236
imp 11237 89
imp 11238 89
imp 1021 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
imp 10884 11247
imp 1080 10901
all 11249
all 11250
s 8286
+ 11252 1
= 11253 1102
imp 11254 89
all 11255
imp 11256 89
+ 1107 8286
= 17 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
imp 11265 89
imp 11251 11266
imp 11267 89
imp 11268 89
imp 1021 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 10915 11277
all 11278
spec 1315 132 2363
spec 11279 117 11280
spec 11248 5 11281
mp 1458 11282 2363
mp 10973 11221 11283
mp 1472 11284 2363
mp 10709 10936 11285
intro 11286
intro 11287
intro 11288
intro 11289
gen 11290
gen 11291
gen 11292
gen 11293
gen 11294
mp 1506 10704 11295
intro 11296
imp 197 126
imp 1783 11298
spec 1216 5 2363
spec 11299 1 11300
= 1718 132
imp 11302 89
all 11303
imp 11304 89
= 2072 10859
imp 11306 89
all 11307
imp 11308 89
+ 10864 369
= 17 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11309 11315
imp 11316 89
imp 11317 89
imp 10857 11318
imp 11319 89
imp 11320 89
imp 1021 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11028 1783
imp 11329 11330
imp 11305 11331
= 2869 369
imp 11333 89
all 11334
imp 11335 89
= 174 801
imp 11337 89
all 11338
imp 11339 89
imp 11340 10901
all 11341
all 11342
* 2812 5
s 11344
= 567 11345
imp 11346 89
all 11347
imp 11348 89
* 1 11345
+ 11350 132
= 17 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 11349 11356
imp 11357 89
imp 11358 89
imp 11343 11359
imp 11360 89
imp 11361 89
imp 1021 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11084 1213
imp 11370 11371
imp 11336 11372
all 11373
= 8406 117
imp 11375 89
all 11376
imp 11377 89
= 174 830
imp 11379 89
all 11380
imp 11381 89
imp 11382 11113
all 11383
all 11384
* 3931 5
s 11386
= 567 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 132
= 17 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
imp 11400 89
imp 11385 11401
imp 11402 89
imp 11403 89
imp 1021 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11157 1213
imp 11412 11413
imp 11378 11414
all 11415
all 11416
imp 11207 1213
imp 11193 11418
imp 137 11419
all 11420
all 11421
all 11422
spec 1479 132 2363
spec 11423 117 11424
spec 11417 17 11425
spec 11374 5 11426
spec 11332 1 11427
mp 137 11428 2363
mp 1458 11429 2363
mp 1472 11430 2363
mp 1213 11301 11431
imp 11028 234
mp 1484 10918 2363
spec 10917 17 11434
spec 11433 1 11435
mp 1472 11436 2363
mp 234 5355 11437
mp 5245 11438 5357
intro 11439
mp 197 11432 11440
intro 11441
intro 11442
intro 11443
intro 11444
gen 11445
gen 11446
gen 11447
gen 11448
gen 11449
mp 1493 11297 11450
intro 11451
imp 10915 89
all 11453
imp 688 11113
all 11455
all 11456
imp 11457 1193
imp 11458 89
imp 11459 89
imp 1021 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
spec 1320 369 2363
spec 11471 1 11472
imp 11073 11318
imp 11474 89
imp 11475 89
imp 1021 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
s 6108
+ 11485 1
= 11486 10859
imp 11487 89
all 11488
imp 11489 89
+ 10864 6108
= 17 11491
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 11490 11496
imp 11497 89
imp 11498 89
imp 11073 11499
imp 11500 89
imp 11501 89
imp 1021 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11340 11113
all 11511
all 11512
* 524 132
s 11514
+ 11515 1
= 11516 11345
imp 11517 89
all 11518
imp 11519 89
+ 11350 11514
= 17 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11520 11526
imp 11527 89
imp 11528 89
imp 11513 11529
imp 11530 89
imp 11531 89
imp 1021 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
all 11538
imp 11539 89
= 670 11345
imp 11541 89
all 11542
imp 11543 89
+ 11350 117
= 17 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11544 11550
imp 11551 89
imp 11552 89
imp 11513 11553
imp 11554 89
imp 11555 89
imp 1021 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 9380
imp 11540 11565
imp 11382 11179
all 11567
all 11568
imp 11569 11401
imp 11570 89
imp 11571 89
imp 1021 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
= 670 11387
imp 11581 89
all 11582
imp 11583 89
+ 11392 117
= 17 11585
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 11584 11590
imp 11591 89
imp 11592 89
imp 11569 11593
imp 11594 89
imp 11595 89
imp 1021 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 109
imp 11580 11605
all 11606
* 5 3065
s 11608
+ 11609 1
= 11610 1031
imp 11611 89
all 11612
imp 11613 89
+ 1036 11608
= 132 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11614 11620
imp 11621 89
imp 330 11622
imp 1131 11623
all 11624
all 11625
imp 11626 1334
imp 11627 89
imp 11628 89
imp 1021 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11626 1166
imp 11638 89
imp 11639 89
imp 1021 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 11648 109
imp 11637 11649
all 11650
all 11651
spec 1350 517 2363
spec 11652 132 11653
spec 11607 243 11654
spec 11566 17 11655
imp 516 11113
all 11657
all 11658
s 7999
= 11516 11660
imp 11661 89
all 11662
imp 11663 89
* 1 11660
+ 11665 11514
= 17 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11664 11671
imp 11672 89
imp 11673 89
imp 11659 11674
imp 11675 89
imp 11676 89
imp 1021 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
+ 830 524
= 174 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 11113
all 11691
all 11692
s 8116
+ 11694 1
+ 794 369
s 11696
* 11697 5
s 11698
= 11695 11699
imp 11700 89
all 11701
imp 11702 89
* 1 11699
+ 11704 8116
= 17 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11703 11710
imp 11711 89
imp 11712 89
imp 11693 11713
imp 11714 89
imp 11715 89
imp 1021 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11157 11724
imp 688 11179
all 11726
all 11727
imp 11728 1193
imp 11729 89
imp 11730 89
imp 1021 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
+ 837 517
= 174 11740
imp 11741 89
all 11742
imp 11743 89
imp 11744 11179
all 11745
all 11746
s 5695
+ 11748 1
+ 801 132
s 11750
* 11751 5
s 11752
= 11749 11753
imp 11754 89
all 11755
imp 11756 89
* 1 11753
+ 11758 5695
= 17 11759
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 11757 11764
imp 11765 89
imp 11766 89
imp 11747 11767
imp 11768 89
imp 11769 89
imp 1021 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11739 11778
all 11779
= 3097 11345
imp 11781 89
all 11782
imp 11783 89
+ 11350 517
= 17 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11784 11790
imp 11791 89
imp 11792 89
imp 11343 11793
imp 11794 89
imp 11795 89
imp 1021 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11385 11593
imp 11805 89
imp 11806 89
imp 1021 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 688 11623
all 11816
all 11817
imp 11818 1193
imp 11819 89
imp 11820 89
imp 1021 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
+ 881 517
= 174 11830
imp 11831 89
all 11832
imp 11833 89
imp 11834 11623
all 11835
all 11836
+ 830 132
s 11838
* 11839 5
s 11840
= 1392 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 1390
= 17 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
imp 11854 89
imp 11837 11855
imp 11856 89
imp 11857 89
imp 1021 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11829 11866
all 11867
all 11868
imp 11815 11869
* 5 3191
s 11871
+ 11872 1
= 11873 1031
imp 11874 89
all 11875
imp 11876 89
+ 1036 11871
= 132 11878
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
imp 11877 11883
imp 11884 89
imp 330 11885
imp 688 11886
all 11887
all 11888
imp 11889 1193
imp 11890 89
imp 11891 89
imp 1021 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
imp 1386 11886
all 11901
all 11902
imp 11903 1410
imp 11904 89
imp 11905 89
imp 1021 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11900 11914
all 11915
all 11916
imp 11739 11917
all 11918
spec 1427 517 2363
spec 11919 369 11920
spec 11870 117 11921
mp 11804 11922 2363
spec 11780 5 11923
spec 11725 1 11924
mp 10915 11925 2363
subst 11685 480 132 2363 11926
mp 11510 11656 11927
mp 11484 11928 2363
= 243 243
= 1833 736
imp 11931 89
spec 11932 1 2363
refl 243
law 11934
mp 11930 11933 11935
intro 11936
subst 8846 243 17 11929 11937
mp 9337 2363 11938
intro 11939
gen 11940
mp 11454 11473 11941
intro 11942
dne 11943
mp 247 2363 11944
intro 11945
gen 11946
mp 136 2363 11947
intro 11948
dne 11949
intro 11950
intro 11951
intro 11952
gen 11953
gen 11954
gen 11955
gen 11956
gen 11957
mp 1480 11452 11958
intro 11959
imp 1080 1367
all 11961
all 11962
imp 11963 1116
imp 11964 89
imp 11965 89
imp 1021 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
+ 695 941
= 174 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 1367
all 11980
all 11981
+ 517 566
s 11983
* 11984 5
s 11985
= 1392 11986
imp 11987 89
all 11988
imp 11989 89
* 1 11986
+ 11991 1390
= 17 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11990 11997
imp 11998 89
imp 11999 89
imp 11982 12000
imp 12001 89
imp 12002 89
imp 1021 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11974 12011
all 12012
imp 1423 12013
all 12014
imp 1025 1147
all 12016
all 12017
imp 12018 1061
imp 12019 89
imp 12020 89
imp 1021 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
+ 524 0
= 174 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 1147
all 12035
all 12036
s 726
+ 12038 1
+ 369 0
s 12040
* 12041 5
s 12042
= 12039 12043
imp 12044 89
all 12045
imp 12046 89
* 1 12043
+ 12048 726
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12047 12054
imp 12055 89
imp 12056 89
imp 12037 12057
imp 12058 89
imp 12059 89
imp 1021 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12029 12068
all 12069
ind 1423
+ 695 0
= 174 12072
imp 12073 89
all 12074
imp 12075 89
imp 12076 1367
all 12077
all 12078
+ 517 0
s 12080
* 12081 5
s 12082
= 670 12083
imp 12084 89
all 12085
imp 12086 89
* 1 12083
+ 12088 117
= 17 12089
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 12087 12094
imp 12095 89
imp 12096 89
imp 12079 12097
imp 12098 89
imp 12099 89
imp 1021 12100
imp 12101 89
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
= 1 69
= 70 17
imp 1025 1367
all 12111
all 12112
imp 12113 1061
imp 12114 89
imp 12115 89
imp 1021 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 1073
spec 1075 117 2363
spec 12125 1 12126
mp 12029 12127 2363
subst 2289 1 51 12128 3093
spec 53 5 2363
subst 12110 51 1 12129 12130
refl 59
law 12132
subst 12109 59 5 12131 12133
imp 516 1367
all 12135
all 12136
= 2072 11660
imp 12138 89
all 12139
imp 12140 89
+ 11665 369
= 17 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12141 12147
imp 12148 89
imp 12149 89
imp 12137 12150
imp 12151 89
imp 12152 89
imp 1021 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
subst 12161 17 7319 8930 2363
subst 12108 5 59 12134 12162
intro 12163
gen 12164
mp 12070 12071 12165
imp 1131 10854
all 12167
all 12168
imp 12169 1166
imp 12170 89
imp 12171 89
imp 1021 12172
imp 12173 89
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
= 5 6118
imp 12181 89
imp 12180 12182
imp 12183 89
imp 12184 89
all 12185
= 174 2757
imp 12187 89
all 12188
imp 12189 89
imp 12190 10854
all 12191
all 12192
s 568
* 12194 5
s 12195
= 670 12196
imp 12197 89
all 12198
imp 12199 89
* 1 12196
+ 12201 117
= 17 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12200 12207
imp 12208 89
imp 12209 89
imp 12193 12210
imp 12211 89
imp 12212 89
imp 1021 12213
imp 12214 89
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 829 10901
all 12222
all 12223
imp 12224 2509
imp 12225 89
imp 12226 89
imp 1021 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
= 5 6111
imp 12236 89
imp 12235 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12221 12242
imp 11251 1116
imp 12244 89
imp 12245 89
imp 1021 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
= 5 8135
imp 12255 89
imp 11157 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12254 12261
all 12262
spec 1188 132 2363
spec 12263 5 12264
spec 12243 1 12265
mp 11974 12266 2363
+ 794 2757
= 174 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 10854
all 12273
all 12274
s 5848
+ 12276 1
+ 524 568
s 12278
* 12279 5
s 12280
= 12277 12281
imp 12282 89
all 12283
imp 12284 89
* 1 12281
+ 12286 5848
= 17 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
imp 12294 89
imp 12275 12295
imp 12296 89
imp 12297 89
imp 1021 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
+ 801 2812
= 174 12307
imp 12308 89
all 12309
imp 12310 89
imp 12311 10901
all 12312
all 12313
s 11975
* 12315 5
s 12316
= 670 12317
imp 12318 89
all 12319
imp 12320 89
* 1 12317
+ 12322 117
= 17 12323
imp 12324 89
all 12325
imp 12326 89
imp 12327 89
imp 12321 12328
imp 12329 89
imp 12330 89
imp 12314 12331
imp 12332 89
imp 12333 89
imp 1021 12334
imp 12335 89
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
* 243 369
* 736 517
= 12344 1
* 117 6118
* 132 1026
= 12347 1833
subst 1642 5 6118 2363 3245
refl 12346
law 12350
subst 12348 6118 5 12349 12351
* 1 1286
= 1 12347
= 12347 1
* 1178 369
* 10725 1
* 5 1833
= 12357 12358
spec 85 117 6123
spec 12359 369 12360
= 12344 6111
refl 12343
law 12363
subst 12362 243 1178 9391 12364
= 1 12344
* 1807 1
* 369 59
= 12367 12368
all 12369
spec 86 117 2363
spec 12370 1 12371
spec 6190 369 12372
subst 12366 12343 12346 12373 12364
subst 12355 12343 12356 12365 12374
subst 12355 12356 12353 12361 12375
subst 12354 12346 12353 12376 12351
subst 12345 12356 12353 12361 12365
subst 12345 12353 12346 12377 12378
subst 12345 12346 153 12352 12379
imp 516 10901
all 12381
all 12382
* 11514 794
s 12384
+ 12385 1
= 12386 11660
imp 12387 89
all 12388
imp 12389 89
+ 11665 12384
= 17 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12390 12396
imp 12397 89
imp 12398 89
imp 12383 12399
imp 12400 89
imp 12401 89
imp 1021 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
s 138
+ 132 173
s 2089
= 12413 1
+ 51 1806
+ 369 288
= 1 12416
= 12416 1
+ 132 10419
+ 369 10070
= 12420 1
+ 51 138
+ 51 2089
= 12423 221
refl 12422
law 12425
subst 12424 138 1806 6846 12426
+ 369 221
= 12428 10044
spec 8164 51 8165
spec 12429 17 12430
subst 12421 12422 12415 12427 12431
= 12416 1718
= 288 1
spec 8206 51 8207
+ 117 51
= 1 12436
= 12436 1
s 7330
= 12439 198
refl 10439
law 12441
subst 12440 7319 17 7321 12442
addS 17 0
law 12444
subst 12438 10439 173 12443 12445
refl 10436
law 12447
subst 12437 10436 173 12446 12448
subst 12434 10436 10419 12435 12449
refl 12412
law 12451
subst 12433 173 10419 12450 12452
subst 12418 12419 12415 12432 12453
subst 12417 12412 12415 12454 12452
+ 1806 51
+ 6865 51
= 12457 1
+ 17 10023
+ 117 221
+ 51 118
= 12460 12461
spec 6769 51 6770
spec 12462 132 12463
+ 132 51
+ 17 12465
+ 369 51
+ 117 12467
= 12468 118
spec 6289 51 6290
refl 12466
law 12471
subst 12469 12465 10023 12470 12472
spec 6883 51 6884
subst 12458 12466 12459 12473 12474
subst 12458 12459 12415 12464 12475
s 1806
= 1 12457
+ 1806 0
s 12479
+ 6865 0
s 12481
= 12482 198
add0 1806
law 12484
refl 12480
law 12486
subst 12483 12479 1806 12485 12487
addS 1806 0
law 12489
subst 12458 12480 12477 12488 12490
refl 12456
law 12492
subst 12478 12456 12477 12491 12493
= 12413 198
refl 12411
law 12496
subst 12495 138 1806 6846 12497
subst 12414 12477 12456 12494 12498
subst 12414 12456 12415 12476 12499
subst 12414 12415 12412 12455 12500
= 174 6616
imp 12502 89
all 12503
imp 12504 89
imp 12505 10854
all 12506
all 12507
s 6532
* 12509 5
s 12510
= 11486 12511
imp 12512 89
all 12513
imp 12514 89
* 1 12511
+ 12516 6108
= 17 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12515 12522
imp 12523 89
imp 12524 89
imp 12508 12525
imp 12526 89
imp 12527 89
imp 1021 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
+ 801 695
= 174 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 10901
all 12542
all 12543
s 1382
* 12545 5
s 12546
= 670 12547
imp 12548 89
all 12549
imp 12550 89
* 1 12547
+ 12552 117
= 17 12553
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 12551 12558
imp 12559 89
imp 12560 89
imp 12544 12561
imp 12562 89
imp 12563 89
imp 1021 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
all 12570
imp 12571 89
s 12537
= 174 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 10901
all 12578
all 12579
s 12545
* 12581 5
s 12582
= 11253 12583
imp 12584 89
all 12585
imp 12586 89
* 1 12583
+ 12588 8286
= 17 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12587 12594
imp 12595 89
imp 12596 89
imp 12580 12597
imp 12598 89
imp 12599 89
imp 1021 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12572 12608
imp 1080 11113
all 12610
all 12611
* 117 801
s 12613
+ 12614 1
= 12615 1102
imp 12616 89
all 12617
imp 12618 89
+ 1107 12613
= 17 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12619 12625
imp 12626 89
imp 12627 89
imp 12612 12628
imp 12629 89
imp 12630 89
imp 1021 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 11468 12639
all 12640
spec 1315 369 2363
spec 12641 138 12642
spec 12609 243 12643
= 11695 12547
imp 12645 89
all 12646
imp 12647 89
+ 12552 8116
= 17 12649
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 12648 12654
imp 12655 89
imp 12656 89
imp 12544 12657
imp 12658 89
imp 12659 89
imp 1021 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12235 12668
spec 12669 1 2363
mp 12180 12670 2363
mp 12536 12644 12671
subst 12410 12411 12412 12501 12672
subst 12342 12343 153 12380 12673
intro 12674
mp 12181 2363 2363
intro 12676
intro 12677
mp 12183 2363 12678
intro 12679
dne 12680
mp 12181 12675 12681
intro 12682
mp 12180 2363 2363
intro 12684
intro 12685
mp 12183 2363 12686
intro 12687
dne 12688
mp 12180 12683 12689
intro 12690
mp 12184 12691 2363
mp 12306 2363 12692
intro 12693
gen 12694
mp 12186 12267 12695
intro 12696
dne 12697
intro 12698
gen 12699
intro 12700
gen 12701
mp 12015 12166 12702
intro 12703
gen 12704
gen 12705
gen 12706
mp 1428 11960 12707
intro 12708
imp 12190 1147
all 12710
all 12711
= 567 12196
imp 12713 89
all 12714
imp 12715 89
+ 12201 132
= 17 12717
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 12716 12722
imp 12723 89
imp 12724 89
imp 12712 12725
imp 12726 89
imp 12727 89
imp 1021 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12712 12210
imp 12737 89
imp 12738 89
imp 1021 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
all 12745
imp 12746 89
imp 12747 109
imp 12736 12748
all 12749
all 12750
imp 1349 12751
all 12752
imp 1025 1096
all 12754
all 12755
imp 12756 10658
imp 12757 89
imp 12758 89
imp 1021 12759
imp 12760 89
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
imp 12756 1061
imp 12768 89
imp 12769 89
imp 1021 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 109
imp 12767 12779
all 12780
all 12781
ind 1349
imp 12029 1073
spec 1075 17 2363
spec 12784 1 12785
mp 12778 12786 2363
subst 2289 1 51 12787 3093
spec 12784 5 12785
mp 12767 12789 2363
subst 743 51 1 12788 12790
intro 12791
intro 12792
gen 12793
gen 12794
mp 12782 12783 12795
imp 1431 2509
imp 12797 89
imp 12798 89
imp 1021 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
= 17 6395
imp 12808 89
imp 12807 12809
imp 12810 89
imp 12811 89
all 12812
= 670 10948
imp 12814 89
all 12815
imp 12816 89
+ 10953 117
= 17 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 12817 12823
imp 12824 89
imp 12825 89
imp 10943 12826
imp 12827 89
imp 12828 89
imp 1021 12829
imp 12830 89
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 10884 12182
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 12837 12842
imp 1080 10854
all 12844
all 12845
imp 12846 1116
imp 12847 89
imp 12848 89
imp 1021 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
imp 1131 10901
all 12858
all 12859
imp 12860 1166
imp 12861 89
imp 12862 89
imp 1021 12863
imp 12864 89
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 12237
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12857 12876
all 12877
spec 1188 117 2363
spec 12878 17 12879
spec 12843 5 12880
mp 12736 12881 2363
= 17 6118
imp 12883 89
imp 10884 12884
imp 12885 89
imp 12886 89
all 12887
= 567 10948
imp 12889 89
all 12890
imp 12891 89
+ 10953 132
= 17 12893
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 12892 12898
imp 12899 89
imp 12900 89
imp 10943 12901
imp 12902 89
imp 12903 89
imp 1021 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
= 670 10989
imp 12913 89
all 12914
imp 12915 89
+ 10994 117
= 17 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12916 12922
imp 12923 89
imp 12924 89
imp 10984 12925
imp 12926 89
imp 12927 89
imp 1021 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
imp 11343 11553
imp 12937 89
imp 12938 89
imp 1021 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 12237
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
imp 12936 12952
spec 12263 117 12264
spec 12953 5 12954
mp 12912 12955 2363
= 6240 1
mp 12883 2363 2363
intro 12958
intro 12959
mp 12885 2363 12960
intro 12961
dne 12962
subst 774 17 6118 12963 7949
= 6240 6111
= 567 10859
imp 12966 89
all 12967
imp 12968 89
+ 10864 132
= 17 12970
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 12969 12975
imp 12976 89
imp 12977 89
imp 10857 12978
imp 12979 89
imp 12980 89
imp 1021 12981
imp 12982 89
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
= 2072 11345
imp 12990 89
all 12991
imp 12992 89
+ 11350 369
= 17 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 13001 89
imp 11343 13002
imp 13003 89
imp 13004 89
imp 1021 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 12947 743
imp 13013 13014
imp 11815 109
imp 11412 13016
all 13017
spec 13018 5 2363
spec 13015 1 13019
= 117 1218
imp 13021 89
imp 12989 13022
mp 12989 2363 2363
intro 13024
intro 13025
mp 13023 2363 13026
intro 13027
dne 13028
mp 12989 13020 13029
mp 10884 2363 2363
intro 13031
intro 13032
mp 12885 2363 13033
intro 13034
dne 13035
mp 10884 13030 13036
refl 1218
law 13038
subst 12965 5 1 13037 13039
subst 12957 6118 17 12964 13040
mp 13021 2363 2363
intro 13042
intro 13043
mp 13023 2363 13044
intro 13045
dne 13046
subst 3991 1218 17 13041 13047
mp 7210 2363 13048
intro 13049
gen 13050
mp 12888 12956 13051
intro 13052
dne 13053
mp 37 2363 13054
intro 13055
gen 13056
mp 12813 12882 13057
intro 13058
dne 13059
intro 13060
intro 13061
gen 13062
gen 13063
intro 13064
gen 13065
mp 12753 12796 13066
gen 13067
mp 1351 12709 13068
intro 13069
imp 1127 89
all 13071
imp 13072 89
imp 1319 13073
all 13074
imp 1072 89
all 13076
imp 13077 89
ind 1319
spec 13076 51 2363
mp 1248 13080 10611
intro 13081
mp 13078 13079 13082
imp 12747 89
all 13084
imp 13085 89
spec 13084 6102 2363
s 6413
+ 13088 1
= 13089 12196
imp 13090 89
all 13091
imp 13092 89
+ 12201 6413
= 17 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13093 13099
imp 13100 89
imp 13101 89
imp 12712 13102
imp 13103 89
imp 13104 89
imp 1021 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 1177 13113
s 6484
+ 13115 1
= 13116 1102
imp 13117 89
all 13118
imp 13119 89
+ 1107 6484
= 17 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13120 13126
imp 13127 89
imp 13128 89
imp 11963 13129
imp 13130 89
imp 13131 89
imp 1021 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 1381 13140
all 13141
spec 1315 17 2363
spec 13142 5 13143
spec 13114 1 13144
mp 1204 13145 2363
mp 1312 13087 13146
intro 13147
mp 13086 2363 13148
intro 13149
gen 13150
mp 1318 2363 13151
intro 13152
dne 13153
intro 13154
gen 13155
mp 13075 13083 13156
gen 13157
mp 1321 13070 13158
intro 13159
s 6055
+ 13161 1
= 13162 12196
imp 13163 89
all 13164
imp 13165 89
+ 12201 6055
= 17 13167
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 13166 13172
imp 13173 89
imp 13174 89
imp 12712 13175
imp 13176 89
imp 13177 89
imp 1021 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
* 369 524
s 13187
+ 13188 1
= 13189 10948
imp 13190 89
all 13191
imp 13192 89
+ 10953 13187
= 17 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
imp 13201 89
imp 10943 13202
imp 13203 89
imp 13204 89
imp 1021 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
= 7 386
imp 13214 89
all 13215
imp 13216 89
* 1 386
+ 13218 5
= 517 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13217 13224
imp 13225 89
imp 13226 330
imp 10940 13227
all 13228
all 13229
imp 13230 89
imp 13201 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 533 330
imp 10981 13239
all 13240
all 13241
imp 13242 89
imp 12924 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
all 13249
imp 13250 89
= 794 697
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 694 13256
imp 13257 89
imp 13258 330
imp 688 13259
all 13260
all 13261
imp 13262 89
imp 684 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
all 13271
all 13272
spec 720 5 2363
spec 13273 1 13274
spec 718 288 13275
spec 13251 2141 13276
* 517 695
s 13278
+ 13279 1
= 13280 10989
imp 13281 89
all 13282
imp 13283 89
+ 10994 13278
= 17 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13284 13290
imp 13291 89
imp 13292 89
imp 10984 13293
imp 13294 89
imp 13295 89
imp 1021 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
* 524 794
s 13305
+ 13306 1
= 13307 11045
imp 13308 89
all 13309
imp 13310 89
+ 11050 13305
= 17 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13311 13317
imp 13318 89
imp 13319 89
imp 11043 13320
imp 13321 89
imp 13322 89
imp 1021 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
= 117 1014
imp 13332 89
all 13333
imp 13334 89
imp 13335 89
imp 1012 13336
imp 13337 89
= 369 323
imp 13339 89
all 13340
imp 13341 89
imp 13342 89
imp 312 13343
imp 13344 89
= 369 10846
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 10845 13350
imp 13351 89
imp 13345 13352
imp 10981 13353
all 13354
all 13355
= 117 13285
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 13284 13361
imp 13362 89
imp 13363 89
imp 13356 13364
imp 13365 89
imp 13366 89
imp 13338 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
spec 13329 5 2363
spec 13370 1 2363
= 1006 10740
imp 13375 89
all 13376
imp 13377 89
* 1 10740
+ 13379 51
= 132 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
= 221 941
imp 13388 89
all 13389
imp 13390 89
= 221 2757
imp 13392 89
all 13393
imp 13394 89
= 7 10786
imp 13396 89
all 13397
imp 13398 89
* 1 10786
+ 13400 5
= 369 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
= 7 10729
imp 13409 89
all 13410
imp 13411 89
* 1 10729
+ 13413 5
= 117 13414
imp 13415 89
all 13416
imp 13417 89
imp 13418 89
imp 13412 13419
imp 13420 89
imp 13408 13421
imp 13395 13422
spec 13229 0 2363
spec 13423 51 13424
spec 225 369 2363
mp 13391 13425 13426
mp 13387 13427 2363
mp 1021 2363 13428
= 5 524
imp 13430 89
* 1029 369
s 13432
= 1354 13433
imp 13434 89
all 13435
imp 13436 89
* 1 13433
+ 13438 1352
= 517 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13437 13444
imp 13445 89
+ 1029 1
= 13447 2812
imp 13448 89
all 13449
imp 13450 89
= 1526 3931
imp 13452 89
all 13453
imp 13454 89
* 874 517
s 13456
= 7 13457
imp 13458 89
all 13459
imp 13460 89
* 1 13457
+ 13462 5
= 524 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13461 13468
imp 13469 89
* 874 132
s 13471
= 7 13472
imp 13473 89
all 13474
imp 13475 89
* 1 13472
+ 13477 5
= 369 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13476 13483
imp 13484 89
imp 13470 13485
imp 13455 13486
imp 704 13226
imp 11040 13488
all 13489
spec 13490 6 2363
spec 13487 8180 13491
= 1526 6
imp 13493 89
all 13494
imp 13495 89
imp 8577 13496
spec 180 6 2363
spec 13497 524 13498
mp 829 13499 2363
mp 13451 13492 13500
* 288 517
s 13502
= 7 13503
imp 13504 89
all 13505
imp 13506 89
* 1 13503
+ 13508 5
= 524 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13507 13514
imp 13515 89
= 10841 13457
imp 13517 89
all 13518
imp 13519 89
+ 13462 10839
= 524 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
imp 13516 13528
imp 7729 13529
* 1029 524
s 13531
= 10888 13532
imp 13533 89
all 13534
imp 13535 89
* 1 13532
+ 13537 10886
= 695 13538
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 13536 13543
imp 13544 89
imp 704 13545
imp 11340 13546
all 13547
spec 13548 5 2363
spec 13530 1 13549
mp 829 13550 2363
all 13490
imp 11097 1265
all 13553
all 13554
= 670 3931
imp 13556 89
all 13557
imp 13558 89
imp 629 13516
imp 13559 13560
imp 13555 13561
s 837
= 174 13563
imp 13564 89
all 13565
imp 13566 89
imp 915 704
imp 13567 13568
all 13569
all 13570
imp 13226 704
imp 11040 13572
imp 13571 13573
all 13574
* 173 801
s 13576
= 7 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 5
= 830 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
imp 13590 1264
imp 516 13591
all 13592
all 13593
imp 533 1264
imp 761 13595
imp 13594 13596
all 13597
all 13598
= 801 526
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 523 13604
imp 13605 89
imp 846 13606
imp 516 13607
all 13608
all 13609
= 695 648
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 646 13615
imp 13616 89
imp 13617 915
imp 761 13618
imp 13610 13619
all 13620
all 13621
all 13622
* 173 837
s 13624
= 7 13625
imp 13626 89
all 13627
imp 13628 89
* 1 13625
+ 13630 5
= 881 13631
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13629 13636
imp 13637 89
imp 13638 533
imp 516 13639
all 13640
all 13641
imp 1275 13590
imp 761 13643
imp 13642 13644
all 13645
all 13646
all 13647
all 13648
= 3065 1257
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 1255 13654
imp 13655 89
imp 13656 533
imp 516 13657
all 13658
all 13659
= 837 526
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 523 13665
imp 13666 89
imp 1275 13667
imp 761 13668
imp 13660 13669
all 13670
all 13671
all 13672
all 13673
all 13674
spec 1284 369 2363
spec 13675 132 13676
spec 13649 117 13677
spec 13623 17 13678
spec 13599 2757 13679
spec 13575 5 13680
spec 13562 1 13681
mp 13552 13682 2363
mp 10940 13683 2363
mp 330 13684 2363
mp 13226 13551 13685
mp 13446 13501 13686
intro 13687
= 25 695
imp 13689 89
all 13690
imp 13691 89
imp 744 8577
imp 126 13693
spec 215 5 2363
spec 13694 524 13695
= 670 6
imp 13697 89
all 13698
imp 13699 89
imp 13700 126
spec 257 5 2363
spec 13701 524 13702
mp 10940 13703 2363
mp 13692 13696 13704
mp 13431 13705 2363
mp 829 13688 13706
mp 1366 2363 13707
intro 13708
* 17 801
s 13710
+ 13711 1
s 6
* 13713 132
s 13714
= 13712 13715
imp 13716 89
all 13717
imp 13718 89
* 1 13715
+ 13720 13710
= 369 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13719 13726
imp 13727 89
subst 1642 5 524 2363 3245
* 3932 132
s 13730
= 10841 13731
imp 13732 89
all 13733
imp 13734 89
* 1 13731
+ 13736 10839
= 369 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 13735 13742
imp 13743 89
* 2812 117
s 13745
= 7 13746
imp 13747 89
all 13748
imp 13749 89
* 1 13746
+ 13751 5
= 132 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13750 13757
imp 13758 89
= 3641 13746
imp 13760 89
all 13761
imp 13762 89
+ 13751 524
= 132 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13763 13769
imp 13770 89
* 3931 132
s 13772
= 3913 13773
imp 13774 89
all 13775
imp 13776 89
* 1 13773
+ 13778 695
= 369 13779
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 13777 13784
imp 13785 89
= 7 13773
imp 13787 89
all 13788
imp 13789 89
+ 13778 5
= 369 13791
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 13790 13796
imp 13797 89
imp 13798 3907
imp 13786 13799
* 3961 369
s 13801
= 174 13802
imp 13803 89
all 13804
imp 13805 89
* 1 13802
+ 13807 17
= 517 13808
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 13806 13813
imp 13814 89
= 7 13802
imp 13816 89
all 13817
imp 13818 89
+ 13807 5
= 517 13820
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 13819 13825
imp 13826 89
imp 13827 109
imp 13815 13828
all 13829
= 174 13503
imp 13831 89
all 13832
imp 13833 89
+ 13508 17
= 524 13835
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 13834 13840
imp 13841 89
imp 13516 109
imp 13842 13843
all 13844
all 13845
= 695 467
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 465 13851
imp 13852 89
= 695 622
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 621 13858
imp 13859 89
imp 13860 109
imp 13853 13861
all 13862
all 13863
all 13864
spec 635 117 2363
spec 13865 17 13866
spec 13846 524 13867
spec 13830 517 13868
spec 13800 1 13869
* 2812 369
s 13871
= 3641 13872
imp 13873 89
all 13874
imp 13875 89
* 1 13872
+ 13877 524
= 517 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13876 13883
imp 13884 89
= 3913 2812
imp 13886 89
all 13887
imp 13888 89
= 4457 3931
imp 13890 89
all 13891
imp 13892 89
* 3931 517
s 13894
= 7 13895
imp 13896 89
all 13897
imp 13898 89
* 1 13895
+ 13900 5
= 524 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13899 13906
imp 13907 89
imp 13908 13798
imp 13893 13909
spec 13490 524 2363
spec 13910 517 13911
spec 97 2757 2363
mp 13889 13912 13913
mp 13885 13914 2363
mp 13771 13870 13915
= 174 430
imp 13917 89
all 13918
imp 13919 89
* 1 430
+ 13921 17
= 369 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13920 13927
imp 13928 89
subst 13929 5 524 2363 2363
mp 13759 13916 13930
subst 13744 517 1 13931 2363
subst 13728 524 5 13729 13932
mp 1366 2363 13933
intro 13934
mp 13431 13709 13935
intro 13936
dne 13937
intro 13938
intro 13939
gen 13940
gen 13941
mp 10943 2363 13942
mp 13201 13943 2363
intro 13944
mp 13204 13429 13945
intro 13946
mp 13207 13374 13947
intro 13948
mp 13372 13373 13949
intro 13950
intro 13951
mp 13230 2363 2363
intro 13953
intro 13954
mp 13232 2363 13955
intro 13956
dne 13957
mp 13230 13952 13958
intro 13959
mp 13201 2363 2363
intro 13961
intro 13962
mp 13232 2363 13963
intro 13964
dne 13965
mp 13201 13960 13966
intro 13967
mp 13233 13968 2363
mp 13331 2363 13969
intro 13970
gen 13971
mp 13235 2363 13972
intro 13973
dne 13974
mp 13304 2363 13975
intro 13976
gen 13977
mp 13238 13277 13978
intro 13979
dne 13980
intro 13981
mp 684 2363 2363
intro 13983
intro 13984
mp 1194 2363 13985
intro 13986
dne 13987
mp 684 13982 13988
intro 13989
mp 1192 2363 2363
intro 13991
intro 13992
mp 1194 2363 13993
intro 13994
dne 13995
mp 1192 13990 13996
intro 13997
mp 1195 2363 2363
intro 13999
intro 14000
mp 1197 2363 14001
intro 14002
dne 14003
mp 1195 13998 14004
intro 14005
mp 1021 2363 2363
intro 14007
intro 14008
mp 1197 2363 14009
intro 14010
dne 14011
mp 1021 14006 14012
intro 14013
mp 1198 14014 2363
mp 13213 2363 14015
intro 14016
gen 14017
mp 1200 2363 14018
intro 14019
dne 14020
mp 13186 2363 14021
intro 14022
gen 14023
mp 1203 2363 14024
intro 14025
dne 14026
intro 14027
gen 14028
gen 14029
gen 14030
mp 1316 13160 14031
intro 14032
* 288 524
s 14034
= 7 14035
imp 14036 89
all 14037
imp 14038 89
* 1 14035
+ 14040 5
= 695 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14039 14046
imp 14047 89
imp 14048 89
all 14049
imp 1264 89
all 14051
imp 14052 89
= 801 323
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 312 14058
imp 14059 89
imp 14060 89
all 14061
imp 14062 89
all 14063
spec 340 517 2363
spec 14064 369 14065
spec 14053 5 14066
= 174 14035
imp 14068 89
all 14069
imp 14070 89
+ 14040 17
= 695 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 14071 14077
imp 14078 89
* 566 695
s 14080
= 7 14081
imp 14082 89
all 14083
imp 14084 89
* 1 14081
+ 14086 5
= 794 14087
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 14085 14092
imp 14093 89
= 174 389
imp 14095 89
all 14096
imp 14097 89
* 1 389
+ 14099 17
= 517 14100
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
imp 14098 14105
imp 14106 89
= 7 389
imp 14108 89
all 14109
imp 14110 89
+ 14099 5
= 517 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 14111 14117
imp 14118 89
* 566 517
s 14120
= 174 14121
imp 14122 89
all 14123
imp 14124 89
* 1 14121
+ 14126 17
= 524 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14125 14132
imp 14133 89
= 7 14121
imp 14135 89
all 14136
imp 14137 89
+ 14126 5
= 524 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14138 14144
imp 14145 89
imp 14146 109
imp 14134 14147
* 568 524
s 14149
= 174 14150
imp 14151 89
all 14152
imp 14153 89
* 1 14150
+ 14155 17
= 695 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14154 14161
imp 14162 89
= 7 14150
imp 14164 89
all 14165
imp 14166 89
+ 14155 5
= 695 14168
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 14167 14173
imp 14174 89
imp 14175 109
imp 14163 14176
all 14177
* 288 695
s 14179
= 174 14180
imp 14181 89
all 14182
imp 14183 89
* 1 14180
+ 14185 17
= 794 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14184 14191
imp 14192 89
= 7 14180
imp 14194 89
all 14195
imp 14196 89
+ 14185 5
= 794 14198
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
imp 14197 14203
imp 14204 89
imp 14205 109
imp 14193 14206
all 14207
all 14208
= 801 467
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 465 14214
imp 14215 89
= 801 622
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 621 14221
imp 14222 89
imp 14223 109
imp 14216 14224
all 14225
all 14226
all 14227
spec 635 369 2363
spec 14228 132 14229
spec 14209 17 14230
spec 14178 1 14231
spec 14148 5 14232
= 567 369
imp 14234 89
all 14235
imp 14236 89
imp 14094 14146
imp 14237 14238
imp 688 13568
all 14240
spec 14241 17 2363
spec 14239 1 14242
mp 8573 14243 2363
mp 14048 14244 2363
mp 14119 14233 14245
mp 14107 14246 2363
subst 14094 1 5 14247 2363
mp 14079 2363 14248
intro 14249
gen 14250
mp 14050 14067 14251
intro 14252
dne 14253
intro 14254
intro 14255
intro 14256
gen 14257
gen 14258
gen 14259
gen 14260
gen 14261
gen 14262
gen 14263
mp 1285 14033 14264
intro 14265
= 51 1014
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 1012 14271
imp 14272 89
= 51 323
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 312 14278
imp 14279 89
s 10725
+ 14281 1
= 14282 1031
imp 14283 89
all 14284
imp 14285 89
+ 1036 10725
= 51 14287
imp 14288 89
all 14289
imp 14290 89
imp 14291 89
imp 14286 14292
imp 14293 89
imp 14280 14294
imp 1025 14295
all 14296
all 14297
imp 14273 89
imp 14298 14299
imp 14300 89
imp 14301 89
imp 14273 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
spec 1246 51 2363
s 2686
= 1006 14309
imp 14310 89
all 14311
imp 14312 89
* 1 14309
+ 14314 51
= 51 14315
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
imp 14313 14320
imp 14321 89
* 173 51
s 14323
= 7 14324
imp 14325 89
all 14326
imp 14327 89
* 1 14324
+ 14329 5
= 51 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14328 14335
imp 14336 89
s 6104
+ 14338 1
* 1029 51
s 14340
= 14339 14341
imp 14342 89
all 14343
imp 14344 89
* 1 14341
+ 14346 6104
= 51 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 14345 14352
imp 14353 89
imp 14337 14354
imp 1025 14355
all 14356
all 14357
imp 14322 89
imp 14358 14359
imp 14360 89
imp 14361 89
imp 14322 14362
imp 14363 89
spec 14305 51 2363
+ 1005 0
= 14366 14309
spec 14311 0 2363
= 14366 1
= 1 14309
= 14309 1
= 14309 198
refl 14309
law 14373
subst 14372 2686 51 2691 14374
subst 14371 1005 2583 2664 14375
subst 14370 14309 2583 14376 14374
= 14366 10225
refl 14366
law 14379
subst 14378 1005 2583 2664 14380
subst 14369 2634 2583 2638 14381
subst 14369 2583 14309 14377 14382
mp 14367 14368 14383
intro 14384
mp 14313 2363 14385
* 0 14309
+ 14387 51
= 51 14388
spec 14317 0 2363
= 1 14388
= 14388 1
+ 0 51
spec 3 51 2363
= 14388 10219
= 14387 1
* 0 2583
spec 49 2583 2363
= 14387 48
refl 14387
law 14400
subst 14399 14309 2583 14376 14401
subst 14396 14397 0 14398 14402
refl 14388
law 14404
subst 14395 14387 0 14403 14405
subst 14392 14393 51 14394 14406
subst 14391 14388 51 14407 14405
mp 14389 14390 14408
intro 14409
mp 14319 14386 14410
intro 14411
mp 14322 2363 14412
= 2 17
imp 14414 89
all 14415
imp 14416 89
= 670 0
imp 14418 89
all 14419
imp 14420 89
imp 102 8577
imp 14421 14422
spec 8590 0 8591
spec 14423 5 14424
mp 1025 14425 2363
spec 102 5 2363
mp 14417 14426 14427
mp 8669 8670 14428
intro 14429
dne 14430
intro 14431
intro 14432
gen 14433
gen 14434
mp 14358 2363 14435
mp 14322 14436 14412
intro 14437
mp 14361 14413 14438
intro 14439
mp 14364 14365 14440
intro 14441
mp 14307 14308 14442
intro 14443
gen 14444
mp 1249 14266 14445
intro 14446
= 7404 17
imp 14448 89
all 14449
imp 14450 89
= 118 153
imp 14452 89
all 14453
imp 14454 89
= 133 151
imp 14456 89
all 14457
imp 14458 89
= 152 5
imp 14460 89
all 14461
imp 14462 89
imp 14463 640
imp 14459 14464
imp 113 8799
imp 9501 14466
all 14467
spec 130 17 2363
spec 14468 70 14469
spec 14465 5 14470
= 133 736
imp 14472 89
all 14473
imp 14474 89
imp 234 14475
spec 264 17 2363
spec 14476 1 14477
mp 234 14478 5258
mp 14455 14471 14479
imp 9122 14463
spec 115 70 2363
spec 14481 5 14482
mp 1210 14483 2363
mp 14451 14480 14484
intro 14485
= 153 243
subst 14487 1 0 2363 9137
subst 9122 7381 0 7455 14488
subst 743 70 0 14489 9138
mp 1641 2363 14490
intro 14491
mp 197 14486 14492
mp 122 2363 14493
intro 14494
gen 14495
mp 1212 2363 14496
intro 14497
dne 14498
intro 14499
intro 14500
gen 14501
gen 14502
mp 1217 14447 14503
intro 14504
imp 1127 234
all 14506
imp 1206 14507
all 14508
imp 1072 234
all 14510
ind 1206
imp 12778 1073
spec 1075 5 2363
spec 14513 1 14514
mp 1072 14515 2363
subst 2289 1 51 14516 3093
spec 97 51 2363
subst 234 51 1 14517 14518
intro 14519
gen 14520
mp 14511 14512 14521
= 5 6395
imp 14523 89
imp 12807 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 12747 14529
imp 12186 89
imp 11974 14531
all 14532
spec 1188 17 2363
spec 14533 5 14534
spec 14530 1 14535
mp 1127 14536 2363
mp 1179 2363 2363
intro 14538
intro 14539
mp 1181 2363 14540
intro 14541
dne 14542
subst 1642 5 1178 14543 3245
spec 241 1 2363
spec 240 117 14545
imp 12807 234
spec 14547 1 2363
mp 1177 2363 2363
intro 14549
intro 14550
mp 1181 2363 14551
intro 14552
dne 14553
mp 1177 14548 14554
mp 234 14546 14555
mp 364 14556 2363
subst 234 1178 5 14544 14557
mp 230 2363 14558
intro 14559
gen 14560
mp 1184 14537 14561
intro 14562
dne 14563
intro 14564
gen 14565
intro 14566
gen 14567
mp 14509 14522 14568
intro 14569
gen 14570
mp 1209 14505 14571
intro 14572
imp 12813 89
= 117 6118
imp 14575 89
imp 10884 14576
imp 14577 89
imp 14578 89
all 14579
imp 14580 89
* 568 17
s 14582
= 7 14583
imp 14584 89
all 14585
imp 14586 89
* 1 14583
+ 14588 5
= 117 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14587 14594
imp 14595 89
imp 14596 89
all 14597
imp 13345 89
all 14599
imp 14600 89
all 14601
spec 340 5 2363
spec 14602 1 14603
spec 338 117 14604
= 132 6111
imp 14606 89
imp 12947 14607
imp 14608 89
imp 14609 89
all 14610
imp 14611 89
spec 14610 1 2363
= 132 1014
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 1012 14618
imp 14619 89
= 517 323
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
imp 312 14625
imp 14626 89
= 517 1359
imp 14628 89
all 14629
imp 14630 89
imp 14631 89
imp 1358 14632
imp 14633 89
imp 14627 14634
imp 829 14635
all 14636
all 14637
= 174 1433
imp 14639 89
all 14640
imp 14641 89
+ 1438 17
= 132 14643
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
imp 14642 14648
imp 14649 89
imp 14650 89
imp 14638 14651
imp 14652 89
imp 14653 89
imp 14620 14654
imp 14655 89
imp 14656 89
all 14657
imp 14658 89
spec 10882 17 2363
= 1006 10729
imp 14661 89
all 14662
imp 14663 89
+ 13413 51
= 117 14665
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
imp 14664 14670
imp 14671 89
* 1029 132
s 14673
= 1134 14674
imp 14675 89
all 14676
imp 14677 89
* 1 14674
+ 14679 1132
= 369 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14678 14685
imp 14686 89
imp 1275 14687
imp 1131 14688
all 14689
all 14690
imp 14691 14597
imp 14692 89
imp 14693 89
imp 14672 14694
imp 14695 89
spec 14657 5 2363
mp 14672 2363 2363
= 670 2812
imp 14699 89
all 14700
imp 14701 89
* 874 369
s 14703
= 1354 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 1352
= 517 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
imp 14119 14717
imp 14702 14718
* 1029 517
s 14720
= 10841 14721
imp 14722 89
all 14723
imp 14724 89
* 1 14721
+ 14726 10839
= 524 14727
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 14725 14732
imp 14733 89
imp 533 14734
imp 10981 14735
all 14736
spec 14737 5 2363
spec 14719 1 14738
= 8406 2757
imp 14740 89
all 14741
imp 14742 89
= 8461 5
imp 14744 89
all 14745
imp 14746 89
imp 14747 8577
imp 7707 14748
spec 8590 517 8591
spec 14749 941 14750
mp 1131 14751 2363
spec 107 517 2363
mp 14743 14752 14753
mp 12190 14739 14754
mp 1275 14755 2363
intro 14756
intro 14757
gen 14758
gen 14759
mp 14691 2363 14760
mp 14596 14761 2363
intro 14762
mp 14693 14698 14763
intro 14764
mp 14696 14697 14765
intro 14766
mp 14659 14660 14767
intro 14768
mp 10884 2363 14769
* 12194 17
s 14771
= 1028 14772
imp 14773 89
all 14774
imp 14775 89
* 1 14772
+ 14777 1026
= 117 14778
imp 14779 89
all 14780
imp 14781 89
imp 14782 89
imp 14776 14783
imp 14784 89
= 567 14772
imp 14786 89
all 14787
imp 14788 89
+ 14777 132
= 117 14790
imp 14791 89
all 14792
imp 14793 89
imp 14794 89
imp 14789 14795
imp 14796 89
* 3415 117
s 14798
= 2072 14799
imp 14800 89
all 14801
imp 14802 89
* 1 14799
+ 14804 369
= 132 14805
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
imp 14803 14810
imp 14811 89
= 7 14799
imp 14813 89
all 14814
imp 14815 89
+ 14804 5
= 132 14817
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 14816 14822
imp 14823 89
imp 14824 3991
imp 14812 14825
* 3477 132
s 14827
= 174 14828
imp 14829 89
all 14830
imp 14831 89
* 1 14828
+ 14833 17
= 369 14834
imp 14835 89
all 14836
imp 14837 89
imp 14838 89
imp 14832 14839
imp 14840 89
= 7 14828
imp 14842 89
all 14843
imp 14844 89
+ 14833 5
= 369 14846
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 14845 14851
imp 14852 89
imp 14853 109
imp 14841 14854
all 14855
imp 14119 109
imp 14107 14857
all 14858
all 14859
= 524 467
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 465 14865
imp 14866 89
= 524 622
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 621 14872
imp 14873 89
imp 14874 109
imp 14867 14875
all 14876
all 14877
all 14878
spec 635 17 2363
spec 14879 5 14880
spec 14860 566 14881
spec 14856 117 14882
spec 14826 6118 14883
mp 14797 14884 2363
= 2072 568
imp 14886 89
all 14887
imp 14888 89
= 3097 941
imp 14890 89
all 14891
imp 14892 89
* 941 117
s 14894
= 7 14895
imp 14896 89
all 14897
imp 14898 89
* 1 14895
+ 14900 5
= 132 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14899 14906
imp 14907 89
= 1083 14799
imp 14909 89
all 14910
imp 14911 89
+ 14804 1081
= 132 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14912 14918
imp 14919 89
imp 14908 14920
imp 14893 14921
imp 12190 14688
all 14923
spec 14924 132 2363
spec 14922 1 14925
spec 97 566 2363
mp 14889 14926 14927
mp 14596 14928 2363
mp 14785 14885 14929
mp 14575 14770 14930
intro 14931
mp 14578 14613 14932
intro 14933
mp 14612 2363 14934
intro 14935
gen 14936
mp 14598 14605 14937
intro 14938
dne 14939
intro 14940
mp 1115 2363 2363
intro 14942
intro 14943
mp 1117 2363 14944
intro 14945
dne 14946
mp 1115 14941 14947
intro 14948
mp 1099 2363 2363
intro 14950
intro 14951
mp 1117 2363 14952
intro 14953
dne 14954
mp 1099 14949 14955
intro 14956
mp 1118 2363 2363
intro 14958
intro 14959
mp 1120 2363 14960
intro 14961
dne 14962
mp 1118 14957 14963
intro 14964
mp 1120 2363 14009
intro 14966
dne 14967
mp 1021 14965 14968
intro 14969
mp 1121 14970 2363
mp 14581 2363 14971
intro 14972
gen 14973
mp 1123 2363 14974
intro 14975
dne 14976
mp 14574 2363 14977
intro 14978
gen 14979
mp 1126 2363 14980
intro 14981
dne 14982
intro 14983
gen 14984
gen 14985
gen 14986
mp 1189 14573 14987
intro 14988
= 5 51
= 17 51
= 567 10729
imp 14992 89
all 14993
imp 14994 89
+ 13413 132
= 117 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14995 15001
imp 15002 89
imp 13421 4158
imp 15003 15004
= 174 10740
imp 15006 89
all 15007
imp 15008 89
+ 13379 17
= 132 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
= 7 10740
imp 15018 89
all 15019
imp 15020 89
+ 13379 5
= 132 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
imp 15029 109
imp 15017 15030
all 15031
= 517 467
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
imp 465 15037
imp 15038 89
= 517 622
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
imp 621 15044
imp 15045 89
imp 15046 109
imp 15039 15047
all 15048
all 15049
all 15050
spec 635 5 2363
spec 15051 1 15052
spec 633 0 15053
spec 15032 17 15054
spec 15005 51 15055
mp 1060 15056 2363
mp 1021 15057 2363
intro 15058
mp 1060 2363 2363
intro 15060
intro 15061
mp 1062 2363 15062
intro 15063
dne 15064
mp 1060 15059 15065
intro 15066
mp 1048 2363 2363
intro 15068
intro 15069
mp 1062 2363 15070
intro 15071
dne 15072
mp 1048 15067 15073
intro 15074
mp 1063 2363 2363
intro 15076
intro 15077
mp 1065 2363 15078
intro 15079
dne 15080
mp 1063 15075 15081
intro 15082
mp 1065 2363 14009
intro 15084
dne 15085
mp 1021 15083 15086
intro 15087
mp 1066 15088 2363
mp 14991 2363 15089
intro 15090
gen 15091
mp 1068 2363 15092
intro 15093
dne 15094
mp 14990 2363 15095
intro 15096
gen 15097
mp 1071 2363 15098
intro 15099
dne 15100
intro 15101
gen 15102
gen 15103
mp 1076 14989 15104
intro 15105
* 566 17
+ 15107 1
= 15108 153
imp 15109 89
all 15110
imp 15111 89
= 993 15107
imp 15113 89
all 15114
imp 15115 89
* 568 117
= 1392 15117
imp 15118 89
all 15119
imp 15120 89
+ 15117 1
= 15122 5
imp 15123 89
all 15124
imp 15125 89
= 1392 5
imp 15127 89
all 15128
imp 15129 89
imp 15126 15130
imp 15121 15131
= 12277 17
imp 15133 89
all 15134
imp 15135 89
= 12277 5
imp 15137 89
all 15138
imp 15139 89
imp 113 15140
imp 15136 15141
all 15142
s 153
spec 130 15144 2363
spec 15143 7999 15145
spec 15132 70 15146
+ 151 51
+ 15148 1
= 15149 15107
imp 15150 89
all 15151
imp 15152 89
= 993 15148
imp 15154 89
all 15155
imp 15156 89
+ 1390 51
= 1392 15158
imp 15159 89
all 15160
imp 15161 89
+ 15158 1
= 15163 5
imp 15164 89
all 15165
imp 15166 89
imp 15167 15130
imp 15162 15168
+ 153 51
spec 15143 15170 15145
spec 15169 7999 15171
= 15144 15170
= 992 1
imp 15174 15130
spec 115 15144 2363
spec 15175 15170 15176
+ 51 6104
= 1 15148
= 15148 1
+ 6104 51
+ 2141 1
+ 1 2141
= 15182 15183
spec 15 6104 2363
spec 15184 51 15185
= 15148 10219
spec 6396 5 6397
refl 15170
law 15189
subst 15187 153 6104 15188 15190
subst 15180 15181 15178 15186 15191
subst 15179 15170 15178 15192 15190
+ 2141 51
= 1 15194
= 15194 1
+ 6104 0
s 15197
+ 2141 0
s 15199
= 15200 198
add0 6104
law 15202
refl 15198
law 15204
subst 15201 15197 6104 15203 15205
addS 6104 0
law 15207
subst 15196 15198 14338 15206 15208
refl 15181
law 15210
subst 15195 15181 14338 15209 15211
= 992 198
refl 15144
law 15214
subst 15213 153 6104 15188 15215
subst 15174 14338 15181 15212 15216
subst 15174 15181 15178 15186 15217
subst 15174 15178 15170 15193 15218
mp 15173 15177 15219
mp 15157 15172 15220
+ 151 17
+ 15222 1
= 15223 15107
imp 15224 89
all 15225
imp 15226 89
= 15149 15222
imp 15228 89
all 15229
imp 15230 89
+ 1390 117
= 15163 15232
imp 15233 89
all 15234
imp 15235 89
+ 15232 1
= 15237 5
imp 15238 89
all 15239
imp 15240 89
imp 15241 15167
imp 15236 15242
+ 5848 51
+ 15244 1
= 15245 17
imp 15246 89
all 15247
imp 15248 89
= 15245 5
imp 15250 89
all 15251
imp 15252 89
imp 113 15253
imp 15249 15254
all 15255
+ 153 5
spec 130 15170 2363
spec 15256 15257 15258
spec 15243 7999 15259
= 152 151
imp 15261 89
all 15262
imp 15263 89
+ 1390 1
= 15265 1390
imp 15266 89
all 15267
imp 15268 89
+ 1390 5
= 15163 15270
imp 15271 89
all 15272
imp 15273 89
imp 234 15274
imp 15269 15275
+ 5848 1
= 15277 5848
imp 15278 89
all 15279
imp 15280 89
+ 5848 17
+ 15282 1
+ 5848 5
= 15283 15284
imp 15285 89
all 15286
imp 15287 89
imp 113 15288
imp 15281 15289
all 15290
+ 5876 1
= 15292 117
imp 15293 89
all 15294
imp 15295 89
+ 5876 17
+ 15297 1
= 15298 140
imp 15299 89
all 15300
imp 15301 89
imp 113 15302
imp 15296 15303
all 15304
all 15305
spec 149 153 2363
spec 15306 153 15307
spec 15291 51 15308
spec 15276 5 15309
spec 97 153 2363
mp 15264 15310 15311
mp 230 15312 2363
mp 15231 15260 15313
= 15257 7999
= 15222 1
imp 15316 15241
spec 115 15257 2363
spec 15317 7999 15318
+ 5 6104
= 1 15107
= 15107 1
* 10070 5
* 10023 17
= 15324 1
+ 1007 153
+ 10728 151
= 15327 1
+ 5 153
+ 17 151
= 15330 25
refl 15329
law 15332
subst 15331 153 6104 15188 15333
+ 1 151
= 15327 15335
refl 15326
law 15337
subst 15336 1007 5 10761 15338
subst 15328 15329 15320 15334 15339
* 10023 1
+ 55 1833
= 15341 15342
spec 2727 117 2728
spec 15343 5 15344
subst 15325 15326 15320 15340 15345
= 15107 6102
= 566 1
spec 6217 51 6218
= 1 12465
= 12465 1
s 9070
= 15352 198
refl 12439
law 15354
subst 15353 7330 117 7332 15355
addS 117 0
law 15357
subst 15351 12439 288 15356 15358
refl 12436
law 15360
subst 15350 12436 288 15359 15361
subst 15348 12436 10070 15349 15362
refl 7999
law 15364
subst 15347 288 10070 15363 15365
subst 15322 15323 15320 15346 15366
subst 15321 7999 15320 15367 15365
+ 6104 5
spec 15184 5 15185
= 15222 42
refl 15257
law 15372
subst 15371 153 6104 15188 15373
subst 15316 15369 15320 15370 15374
subst 15316 15320 7999 15368 15375
mp 15315 15319 15376
mp 15227 15314 15377
mp 15153 15221 15378
mp 15116 15147 15379
= 15122 736
imp 15381 89
all 15382
imp 15383 89
imp 126 15384
imp 10977 15385
* 941 17
+ 15387 1
= 15388 1807
imp 15389 89
all 15390
imp 15391 89
imp 113 15392
imp 11036 15393
all 15394
* 2757 17
+ 15396 1
= 15397 153
imp 15398 89
all 15399
imp 15400 89
imp 113 15401
imp 11093 15402
all 15403
all 15404
spec 162 288 2363
spec 15405 17 15406
spec 15395 5 15407
spec 15386 1 15408
mp 991 15409 2363
mp 113 15410 2363
mp 15112 15380 15411
intro 15412
intro 15413
intro 15414
gen 15415
gen 15416
gen 15417
gen 15418
mp 1004 15106 15419
intro 15420
imp 2787 743
imp 2772 15422
imp 2842 109
imp 2827 15424
all 15425
imp 2907 109
imp 2892 15427
all 15428
all 15429
imp 2877 15430
imp 930 109
imp 2936 15432
all 15433
all 15434
imp 2852 15435
imp 15431 15436
all 15437
imp 2974 109
imp 2962 15439
all 15440
all 15441
imp 2947 15442
ind 15431
= 3097 3006
imp 15445 89
all 15446
imp 15447 89
+ 3011 517
= 830 15449
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 15448 15454
imp 15455 89
imp 3031 3095
imp 15456 15457
spec 3048 132 3087
spec 15458 1 15459
mp 3004 15460 2363
mp 2974 15461 2363
= 2072 2949
imp 15463 89
all 15464
imp 15465 89
+ 2954 369
= 837 15467
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
imp 15466 15472
imp 15473 89
spec 3154 132 3240
mp 2962 15475 2363
mp 15474 15476 2363
subst 743 132 1 15462 15477
intro 15478
intro 15479
gen 15480
gen 15481
intro 15482
mp 15443 15444 15483
+ 861 794
= 1 15485
imp 3556 15486
= 7 830
imp 15488 89
all 15489
imp 15490 89
+ 3567 5
+ 1597 801
= 15492 15493
imp 15494 89
all 15495
imp 15496 89
imp 15497 89
imp 15491 15498
imp 15499 89
imp 3562 15500
imp 15501 89
imp 15487 15502
imp 15503 89
imp 15504 3431
imp 15505 89
imp 15506 89
all 15507
+ 344 801
= 1 15509
imp 3580 15510
+ 861 830
= 3593 15512
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 3591 15517
imp 15518 89
imp 3587 15519
imp 15520 89
imp 15511 15521
imp 15522 89
imp 15523 3494
imp 15524 89
imp 15525 89
all 15526
imp 15527 89
imp 3476 15528
imp 3461 15529
imp 3686 3540
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 3523 15535
imp 3508 15536
all 15537
spec 15538 132 2363
spec 15530 5 15539
mp 3457 15540 2363
mp 3453 15541 2363
= 132 117
= 369 132
= 517 1
= 2072 3607
imp 15546 89
all 15547
imp 15548 89
+ 3612 369
= 3191 15550
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 15549 15555
imp 15556 89
= 174 3689
imp 15558 89
all 15559
imp 15560 89
+ 3694 17
= 3217 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15561 15567
imp 15568 89
imp 3702 109
imp 15569 15570
= 174 4105
imp 15572 89
all 15573
imp 15574 89
+ 4110 17
= 3484 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15575 15581
imp 15582 89
= 7 4105
imp 15584 89
all 15585
imp 15586 89
+ 4110 5
= 3484 15588
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
imp 15587 15593
imp 15594 89
imp 15595 109
imp 15583 15596
all 15597
* 288 3484
s 15599
= 174 15600
imp 15601 89
all 15602
imp 15603 89
* 1 15600
+ 15605 17
= 3530 15606
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 15604 15611
imp 15612 89
= 7 15600
imp 15614 89
all 15615
imp 15616 89
+ 15605 5
= 3530 15618
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 15617 15623
imp 15624 89
imp 15625 109
imp 15613 15626
all 15627
all 15628
= 3939 467
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 465 15634
imp 15635 89
= 3939 622
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 621 15641
imp 15642 89
imp 15643 109
imp 15636 15644
all 15645
all 15646
all 15647
spec 635 3065 2363
spec 15648 881 15649
spec 15629 941 15650
spec 15598 1 15651
spec 15571 132 15652
mp 3620 15653 2363
mp 15557 15654 2363
= 5 3581
imp 3580 15656
= 174 837
imp 15658 89
all 15659
imp 15660 89
+ 3592 17
= 15662 3594
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
imp 15661 15667
imp 15668 89
imp 3587 15669
imp 15670 89
imp 15657 15671
imp 15672 89
= 17 3594
imp 3661 15674
= 670 881
imp 15676 89
all 15677
imp 15678 89
+ 3673 117
= 15680 4248
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 15679 15685
imp 15686 89
imp 3668 15687
imp 15688 89
imp 15675 15689
imp 15690 89
= 1 3594
imp 3661 15692
= 3674 4248
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 3672 15698
imp 15699 89
imp 3668 15700
imp 15701 89
imp 15693 15702
imp 15703 89
imp 15704 743
imp 15691 15705
= 5 4248
imp 3730 15707
= 4728 4256
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
imp 3714 15713
imp 15714 89
imp 3737 15715
imp 15716 89
imp 15708 15717
imp 15718 89
= 1 4248
imp 3730 15720
= 3743 4256
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
imp 3741 15726
imp 15727 89
imp 3737 15728
imp 15729 89
imp 15721 15730
imp 15731 89
imp 15732 109
imp 15719 15733
all 15734
= 5 4256
imp 755 15736
= 762 4322
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 761 15742
imp 15743 89
imp 498 15744
imp 15745 89
imp 15737 15746
imp 15747 89
imp 755 4320
= 776 4322
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 428 15754
imp 15755 89
imp 498 15756
imp 15757 89
imp 15749 15758
imp 15759 89
imp 15760 109
imp 15748 15761
all 15762
all 15763
spec 792 3581 2363
spec 15764 830 15765
spec 15735 5 15766
spec 15706 1 15767
* 1 1
+ 15769 830
= 17 15770
imp 3661 15771
= 15680 3731
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15679 15777
imp 15778 89
imp 3668 15779
imp 15780 89
imp 15772 15781
imp 15782 89
= 670 3647
imp 15784 89
all 15785
imp 15786 89
+ 3652 117
= 3191 15788
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 15787 15793
imp 15794 89
* 2757 3217
s 15796
= 567 15797
imp 15798 89
all 15799
imp 15800 89
* 1 15797
+ 15802 132
= 3484 15803
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
imp 15801 15808
imp 15809 89
* 2812 3484
s 15811
= 2072 15812
imp 15813 89
all 15814
imp 15815 89
* 1 15812
+ 15817 369
= 3530 15818
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 15816 15823
imp 15824 89
* 2812 3191
s 15826
= 7 15827
imp 15828 89
all 15829
imp 15830 89
* 1 15827
+ 15832 5
= 3217 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15831 15838
imp 15839 89
imp 15840 3991
imp 15825 15841
= 174 4568
imp 15843 89
all 15844
imp 15845 89
+ 4573 17
= 3939 15847
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 15846 15852
imp 15853 89
= 7 4553
imp 15855 89
all 15856
imp 15857 89
+ 4558 5
= 3484 15859
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 15858 15864
imp 15865 89
imp 15866 109
imp 15854 15867
all 15868
= 8406 881
imp 15870 89
all 15871
imp 15872 89
= 8461 2812
imp 15874 89
all 15875
imp 15876 89
= 3913 5
imp 15878 89
all 15879
imp 15880 89
imp 15881 14747
imp 15877 15882
= 4672 17
imp 15884 89
all 15885
imp 15886 89
= 4672 5
imp 15888 89
all 15889
imp 15890 89
imp 113 15891
imp 15887 15892
all 15893
spec 130 517 2363
spec 15894 941 15895
spec 15883 837 15896
mp 14743 15897 14753
mp 3645 15898 2363
mp 15873 2363 15899
spec 15869 117 15900
spec 15842 17 15901
mp 15810 15902 2363
mp 15795 15903 2363
subst 15783 117 17 15904 2363
mp 15673 15768 15905
mp 3605 15906 2363
subst 743 1 132 15655 15907
= 174 3479
imp 15909 89
all 15910
imp 15911 89
+ 3485 17
= 3484 15913
imp 15914 89
all 15915
imp 15916 89
imp 15917 89
imp 15912 15918
imp 15919 89
= 3097 3479
imp 15921 89
all 15922
imp 15923 89
+ 3485 517
= 3484 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
imp 15924 15930
imp 15931 89
* 3687 3484
s 15933
= 3641 15934
imp 15935 89
all 15936
imp 15937 89
* 1 15934
+ 15939 524
= 3530 15940
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15938 15945
imp 15946 89
= 7 15934
imp 15948 89
all 15949
imp 15950 89
+ 15939 5
= 3530 15952
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 15951 15957
imp 15958 89
imp 15959 15545
imp 15947 15960
= 174 3934
imp 15962 89
all 15963
imp 15964 89
+ 3940 17
= 3939 15966
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 15965 15971
imp 15972 89
= 7 3934
imp 15974 89
all 15975
imp 15976 89
+ 3940 5
= 3939 15978
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15977 15983
imp 15984 89
imp 15985 109
imp 15973 15986
all 15987
spec 4221 941 4242
spec 15988 369 15989
spec 15961 5 15990
mp 15932 15991 2363
mp 15920 15992 2363
subst 15545 5 132 15908 15993
intro 15994
mp 3620 15995 5126
intro 15996
mp 3605 15997 5134
intro 15998
mp 3623 15999 2363
mp 15544 2363 16000
intro 16001
gen 16002
mp 3625 3783 16003
intro 16004
dne 16005
intro 16006
mp 15505 2363 5147
intro 16008
dne 16009
mp 3430 16007 16010
intro 16011
mp 15504 2363 2363
intro 16013
intro 16014
mp 15505 2363 16015
intro 16016
dne 16017
mp 15504 16012 16018
intro 16019
mp 15506 16020 2363
mp 15543 2363 16021
intro 16022
gen 16023
mp 15508 15542 16024
intro 16025
dne 16026
mp 7210 2363 16027
intro 16028
gen 16029
mp 3344 3376 16030
intro 16031
dne 16032
mp 37 2363 16033
intro 16034
gen 16035
mp 3271 3303 16036
intro 16037
dne 16038
intro 16039
intro 16040
gen 16041
gen 16042
intro 16043
intro 16044
gen 16045
mp 15438 15484 16046
spec 15431 369 16047
mp 2873 16048 5205
spec 15426 5 16049
spec 15423 1 16050
mp 956 16051 2363
mp 971 16052 2363
intro 16053
intro 16054
intro 16055
intro 16056
intro 16057
intro 16058
gen 16059
gen 16060
gen 16061
gen 16062
gen 16063
gen 16064
gen 16065
gen 16066
gen 16067
gen 16068
mp 987 15421 16069
intro 16070
imp 8573 764
imp 16072 89
imp 7210 89
imp 109 16074
+ 736 117
= 16076 369
imp 16077 89
imp 14237 16078
imp 16079 89
= 2072 517
imp 16081 89
all 16082
imp 16083 89
+ 5941 132
= 16085 517
imp 16086 89
imp 16084 16087
imp 16088 89
imp 3991 89
imp 37 16090
imp 16091 89
imp 7676 16092
imp 16089 16093
= 3097 524
imp 16095 89
all 16096
imp 16097 89
+ 6108 369
= 16099 524
imp 16100 89
imp 16098 16101
imp 16102 89
imp 3095 89
imp 742 16104
imp 16105 89
imp 7696 16106
imp 16103 16107
all 16108
+ 11514 17
= 16110 695
imp 16111 89
imp 7707 16112
imp 16113 89
imp 7718 7679
imp 16114 16115
all 16116
all 16117
spec 7748 5 7764
spec 16118 117 16119
spec 16109 1 16120
spec 16094 17 16121
mp 16080 16122 2363
mp 7654 16123 2363
mp 7210 2363 2363
intro 16125
intro 16126
mp 16075 16124 16127
intro 16128
dne 16129
intro 16130
mp 7654 16131 7781
mp 7210 2363 16132
intro 16133
gen 16134
mp 7648 2363 16135
intro 16136
dne 16137
intro 16138
mp 7649 16139 7795
intro 16140
mp 5395 16141 7803
intro 16142
= 0 117
imp 16144 89
= 2 132
imp 16146 89
all 16147
imp 16148 89
spec 5248 117 5249
spec 102 117 2363
mp 16149 16150 16151
subst 196 0 117 2363 5254
mp 1710 2363 16153
intro 16154
mp 16145 16152 16155
mp 364 7816 16156
mp 7652 16143 16157
intro 16158
mp 8573 2363 2363
mp 763 16160 2363
intro 16161
mp 16073 16159 16162
mp 37 2363 16163
intro 16164
gen 16165
mp 765 2363 16166
intro 16167
dne 16168
intro 16169
mp 766 2363 2363
intro 16171
intro 16172
mp 768 2363 16173
intro 16174
dne 16175
mp 766 16170 16176
intro 16177
mp 768 2363 10410
intro 16179
dne 16180
mp 761 16178 16181
intro 16182
mp 498 10406 7589
mp 769 16183 16184
mp 109 2363 16185
intro 16186
subst 2289 1 117 7608 3093
mp 757 2363 2363
intro 16189
intro 16190
mp 772 2363 16191
intro 16192
dne 16193
mp 755 16194 2363
subst 743 117 1 16188 16195
mp 109 2363 16196
intro 16197
mp 7547 16187 16198
intro 16199
dne 16200
intro 16201
intro 16202
gen 16203
gen 16204
gen 16205
gen 16206
mp 793 16071 16207
intro 16208
= 369 198
imp 16210 89
all 16211
spec 342 132 2363
= 221 288
imp 16214 89
all 16215
imp 16216 89
= 221 566
imp 16218 89
all 16219
imp 16220 89
imp 8587 234
imp 16221 16222
spec 7931 173 7932
spec 16223 132 16224
spec 7935 17 7936
mp 7582 16226 7584
mp 16217 16225 16227
intro 7779
intro 16229
mp 730 2363 16230
intro 16231
dne 16232
mp 725 16228 16233
mp 1484 16213 16234
= 132 17
imp 742 89
imp 16236 16237
imp 16238 89
= 567 6
imp 16240 89
all 16241
imp 16242 89
* 198 132
+ 16244 117
= 16245 517
imp 16246 89
imp 16243 16247
imp 16248 89
* 198 17
+ 16250 5
= 16251 517
imp 16252 89
imp 178 16253
imp 16254 89
= 118 369
imp 16256 89
all 16257
imp 16258 89
= 1718 117
imp 16260 89
all 16261
imp 16262 89
= 2869 5
imp 16264 89
all 16265
imp 16266 89
= 8 517
imp 16268 89
all 16269
imp 16270 89
imp 16271 3095
imp 16267 16272
spec 219 132 2363
spec 16273 17 16274
= 670 173
imp 16276 89
all 16277
imp 16278 89
* 6 117
+ 16280 17
= 16281 524
+ 58 132
= 16283 524
imp 16284 368
imp 16282 16285
imp 16279 16286
= 567 288
imp 16288 89
all 16289
imp 16290 89
* 173 5
+ 16292 117
= 16293 695
+ 7982 369
= 16295 695
imp 16296 209
imp 16294 16297
imp 16291 16298
all 16299
= 2072 566
imp 16301 89
all 16302
imp 16303 89
+ 7999 132
= 16305 794
= 592 794
imp 16307 209
imp 16306 16308
imp 16304 16309
all 16310
all 16311
= 574 801
= 577 801
imp 16314 209
imp 16313 16315
imp 572 16316
all 16317
all 16318
all 16319
= 574 830
= 577 830
imp 16322 209
imp 16321 16323
imp 572 16324
all 16325
all 16326
all 16327
all 16328
spec 586 517 2363
spec 16329 1 16330
spec 16320 5 16331
spec 16312 117 16332
spec 16300 17 16333
spec 16287 132 16334
mp 178 16335 2363
mp 16252 16336 2363
mp 16246 16337 2363
mp 16263 16275 16338
= 2072 173
imp 16340 89
all 16341
imp 16342 89
* 6 369
+ 16344 132
= 16345 524
+ 58 17
= 16347 524
imp 16348 16271
imp 16346 16349
imp 16343 16350
= 3097 288
imp 16352 89
all 16353
imp 16354 89
+ 16292 369
= 16356 695
+ 7982 117
= 16358 695
imp 16359 209
imp 16357 16360
imp 16355 16361
all 16362
= 3641 566
imp 16364 89
all 16365
imp 16366 89
+ 7999 517
= 16368 794
imp 16369 16308
imp 16367 16370
all 16371
all 16372
spec 16320 117 16331
spec 16373 5 16374
spec 16363 132 16375
spec 16351 17 16376
mp 16243 16377 2363
mp 16246 16378 2363
mp 16252 16379 2363
mp 16259 16339 16380
mp 16236 2363 16381
+ 16244 5
= 16245 16383
= 6216 42
imp 16385 16236
= 6288 13
imp 16387 7697
all 16388
spec 46 117 2363
spec 16389 5 16390
spec 16386 16244 16391
= 16345 1
= 16281 16347
refl 132
law 16395
subst 5281 132 17 16381 16396
refl 16251
law 16398
subst 16394 17 132 16397 16399
= 1 16281
subst 16401 16251 517 2363 16399
subst 3907 16251 16383 16400 16402
subst 16393 517 16383 16403 2363
mp 16384 16392 16404
mp 742 16382 16405
intro 16406
intro 16407
mp 16252 2363 2363
intro 16409
intro 16410
mp 16254 2363 16411
intro 16412
dne 16413
mp 16252 16408 16414
intro 16415
mp 178 2363 2363
intro 16417
intro 16418
mp 16254 2363 16419
intro 16420
dne 16421
mp 178 16416 16422
intro 16423
+ 1178 17
= 16425 524
imp 16426 89
imp 8577 16427
imp 16428 89
subst 16429 369 198 2363 2363
mp 16255 16424 16430
intro 16431
mp 16246 2363 2363
intro 16433
intro 16434
mp 16248 2363 16435
intro 16436
dne 16437
mp 16246 16432 16438
intro 16439
mp 16243 2363 2363
intro 16441
intro 16442
mp 16248 2363 16443
intro 16444
dne 16445
mp 16243 16440 16446
intro 16447
= 2072 5
imp 16449 89
all 16450
imp 16451 89
+ 6118 132
= 16453 524
imp 16454 89
imp 16452 16455
imp 16456 89
subst 16457 369 198 2363 2363
mp 16249 16448 16458
mp 16239 2363 16459
intro 16460
gen 16461
mp 16212 16235 16462
intro 16463
dne 16464
intro 16465
intro 16466
gen 16467
gen 16468
gen 16469
gen 16470
gen 16471
gen 16472
mp 754 16209 16473
intro 16474
imp 368 273
imp 234 16476
all 16477
= 8811 5
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 16478 16483
imp 16484 89
imp 16485 89
imp 234 16486
imp 16487 89
imp 16488 89
all 16489
+ 10150 1
= 16491 5
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 276 16496
imp 16497 89
imp 16498 89
imp 234 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
spec 286 118 2363
spec 16504 5 16505
imp 1264 330
imp 1131 16507
all 16508
all 16509
imp 16510 89
imp 1333 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 704 655
imp 688 16520
all 16521
all 16522
imp 16523 89
all 16524
= 8 369
imp 16526 89
all 16527
imp 16528 89
imp 16529 273
imp 234 16530
all 16531
imp 1264 655
imp 1131 16533
all 16534
all 16535
imp 16536 89
all 16537
imp 16538 89
imp 16267 16539
imp 16532 16540
imp 234 16541
= 8406 5
imp 16543 89
all 16544
imp 16545 89
imp 915 655
imp 516 16547
all 16548
all 16549
imp 16550 89
all 16551
imp 16552 89
imp 16546 16553
imp 276 16554
imp 234 16555
all 16556
= 830 526
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 523 16562
imp 16563 89
imp 16564 655
imp 516 16565
all 16566
all 16567
imp 16568 89
all 16569
imp 16570 89
imp 14747 16571
imp 276 16572
imp 234 16573
all 16574
all 16575
spec 668 132 2363
spec 16576 117 16577
spec 16557 17 16578
spec 16542 1 16579
mp 234 16580 2363
mp 16478 16581 2363
= 1718 8810
imp 16583 89
all 16584
imp 16585 89
= 2869 10150
imp 16587 89
all 16588
imp 16589 89
imp 16495 16267
imp 16590 16591
= 8406 17
imp 16593 89
all 16594
imp 16595 89
imp 113 16546
imp 16596 16597
all 16598
spec 130 132 2363
spec 16599 6783 16600
spec 16592 1 16601
= 6783 6783
spec 16584 5 2363
refl 6783
law 16605
mp 16603 16604 16606
intro 16607
mp 16586 16602 16608
mp 16482 16609 2363
mp 8799 16582 16610
= 2072 1433
imp 16612 89
all 16613
imp 16614 89
+ 1438 369
= 17 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16615 16621
imp 16622 89
imp 915 330
imp 829 16624
all 16625
all 16626
imp 16627 89
imp 16623 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
s 15117
= 567 16637
imp 16638 89
all 16639
imp 16640 89
* 1 16637
+ 16642 132
= 5 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16641 16648
imp 16649 89
= 132 13219
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 13217 16655
imp 16656 89
= 117 13219
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 13217 16662
imp 16663 89
imp 16657 16664
imp 1131 16665
all 16666
all 16667
imp 16668 89
imp 16650 16669
imp 16670 89
imp 16671 89
all 16672
imp 16529 421
imp 234 16674
all 16675
imp 16271 502
imp 234 16677
all 16678
* 941 132
s 16680
= 174 16681
imp 16682 89
all 16683
imp 16684 89
* 1 16681
+ 16686 17
= 5 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16685 16692
imp 16693 89
= 369 526
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 523 16699
imp 16700 89
imp 16701 540
imp 829 16702
all 16703
all 16704
imp 16705 89
imp 16694 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 269 16711
imp 16679 16712
imp 498 16713
imp 269 373
imp 234 16715
all 16716
= 5 14100
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 14098 16722
imp 16723 89
= 517 697
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 694 16729
imp 16730 89
= 117 697
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 694 16736
imp 16737 89
imp 16731 16738
imp 516 16739
all 16740
all 16741
imp 16742 89
imp 16724 16743
imp 16744 89
imp 16745 89
all 16746
imp 16747 89
imp 368 16748
imp 16717 16749
imp 364 16750
all 16751
spec 556 1 2363
spec 555 5 16753
spec 16752 117 16754
spec 16714 17 16755
mp 230 16756 2363
mp 16676 16757 2363
= 16491 17
imp 16759 89
all 16760
imp 16761 89
= 118 10150
imp 16763 89
all 16764
imp 16765 89
+ 524 132
= 133 16767
imp 16768 89
all 16769
imp 16770 89
+ 16767 1
= 16772 5
imp 16773 89
all 16774
imp 16775 89
imp 16776 640
imp 16771 16777
spec 14468 8810 14469
spec 16778 5 16779
= 8692 8810
spec 16764 369 2363
spec 8206 369 8207
mp 16781 16782 16783
intro 16784
mp 16766 16780 16785
mp 16762 16786 2363
mp 122 16758 16787
= 3097 10859
imp 16789 89
all 16790
imp 16791 89
+ 10864 517
= 17 16793
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16792 16798
imp 16799 89
imp 13590 330
imp 3314 16801
all 16802
all 16803
imp 16804 89
imp 16800 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
spec 16811 1 2363
imp 1264 16664
imp 1131 16815
all 16816
all 16817
imp 16818 89
imp 16650 16819
imp 16820 89
spec 16631 17 2363
mp 16650 2363 2363
= 369 13509
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 13507 16828
imp 16829 89
= 132 13509
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 13507 16835
imp 16836 89
imp 16830 16837
imp 7707 16838
= 369 697
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 694 16844
imp 16845 89
imp 16731 16846
imp 3314 16847
all 16848
spec 16849 5 2363
spec 16839 1 16850
mp 1131 16851 2363
* 288 794
s 16853
= 7 16854
imp 16855 89
all 16856
imp 16857 89
* 1 16854
+ 16859 5
= 801 16860
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 16858 16865
imp 16866 89
imp 16867 16830
imp 7707 16868
imp 13590 16731
imp 3314 16870
all 16871
spec 16872 5 2363
spec 16869 1 16873
mp 1131 16874 2363
mp 1264 16875 2363
mp 16657 16852 16876
intro 16877
intro 16878
gen 16879
gen 16880
mp 16818 16823 16881
intro 16882
mp 16821 16822 16883
intro 16884
mp 16633 16814 16885
intro 16886
intro 16887
mp 16668 2363 2363
intro 16889
intro 16890
mp 16670 2363 16891
intro 16892
dne 16893
mp 16668 16888 16894
intro 16895
intro 16823
intro 16897
mp 16670 2363 16898
intro 16899
dne 16900
mp 16650 16896 16901
intro 16902
mp 16671 16903 2363
mp 16813 2363 16904
intro 16905
gen 16906
mp 16673 16788 16907
intro 16908
dne 16909
mp 16636 2363 16910
intro 16911
gen 16912
mp 16525 16611 16913
intro 16914
dne 16915
intro 16916
mp 16482 2363 2363
intro 16918
intro 16919
mp 16484 2363 16920
intro 16921
dne 16922
mp 16482 16917 16923
intro 16924
mp 16478 2363 2363
intro 16926
intro 16927
mp 16484 2363 16928
intro 16929
dne 16930
mp 16478 16925 16931
intro 16932
mp 16485 2363 2363
intro 16934
intro 16935
mp 16487 2363 16936
intro 16937
dne 16938
mp 16485 16933 16939
intro 16940
mp 234 2363 2363
intro 16942
intro 16943
mp 16487 2363 16944
intro 16945
dne 16946
mp 234 16941 16947
intro 16948
mp 16488 16949 2363
mp 16519 2363 16950
intro 16951
gen 16952
mp 16490 16506 16953
intro 16954
dne 16955
gen 16956
gen 16957
gen 16958
gen 16959
mp 721 16475 16960
intro 16961
imp 704 16664
imp 5395 16963
all 16964
all 16965
imp 16966 89
all 16967
imp 16968 89
imp 269 16969
all 16970
spec 16970 5 2363
mp 10805 16972 10927
intro 16973
= 174 566
imp 16975 89
all 16976
imp 16977 89
imp 16978 16963
all 16979
all 16980
imp 16981 89
all 16982
imp 16983 89
imp 428 16984
imp 16970 16985
all 16986
imp 1025 656
all 16988
all 16989
imp 16990 89
all 16991
imp 16992 89
imp 14417 16993
ind 16970
= 0 323
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 312 17000
imp 17001 89
imp 13226 17002
imp 1025 17003
all 17004
all 17005
spec 16991 0 2363
mp 17006 17007 14435
intro 17008
intro 17009
mp 16994 16995 17010
mp 269 2363 2363
= 174 568
imp 17013 89
all 17014
imp 17015 89
imp 1264 540
imp 17016 17017
all 17018
all 17019
imp 17020 89
all 17021
imp 17022 89
imp 13516 89
all 17024
imp 704 89
all 17026
imp 17027 89
= 794 323
imp 17029 89
all 17030
imp 17031 89
imp 17032 89
imp 312 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
all 17038
spec 340 369 2363
spec 17039 132 17040
spec 17028 5 17041
imp 915 16738
imp 1080 17043
all 17044
all 17045
imp 17046 89
all 17047
imp 17048 89
* 566 369
s 17050
= 174 17051
imp 17052 89
all 17053
imp 17054 89
* 1 17051
+ 17056 17
= 5 17057
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
imp 17055 17062
imp 17063 89
imp 16846 16738
imp 688 17065
all 17066
all 17067
imp 17068 89
imp 17064 17069
imp 17070 89
imp 17071 89
all 17072
= 59 517
imp 17074 89
all 17075
imp 17076 89
imp 16529 17077
imp 234 17078
all 17079
* 568 517
s 17081
= 174 17082
imp 17083 89
all 17084
imp 17085 89
* 1 17082
+ 17087 17
= 5 17088
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 17086 17093
imp 17094 89
= 517 1257
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 1255 17100
imp 17101 89
= 117 1257
imp 17103 89
all 17104
imp 17105 89
imp 17106 89
imp 1255 17107
imp 17108 89
imp 17102 17109
imp 1131 17110
all 17111
all 17112
imp 17113 89
imp 17095 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 16529 17119
imp 17080 17120
imp 1484 17121
= 59 524
imp 17123 89
all 17124
imp 17125 89
imp 269 17126
imp 234 17127
all 17128
= 5 14072
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 14071 17134
imp 17135 89
= 524 908
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
imp 906 17141
imp 17142 89
= 117 908
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
imp 906 17148
imp 17149 89
imp 17143 17150
imp 516 17151
all 17152
all 17153
imp 17154 89
imp 17136 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 16271 17160
imp 17129 17161
imp 2793 17162
all 17163
= 695 526
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 523 17169
imp 17170 89
imp 17171 540
imp 516 17172
all 17173
all 17174
imp 17175 89
imp 512 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 269 17181
imp 505 17182
imp 498 17183
all 17184
all 17185
spec 556 5 2363
spec 17186 117 17187
spec 17164 17 17188
spec 17122 1 17189
mp 364 17190 2363
imp 2877 17077
imp 234 17192
spec 17193 1 2363
mp 234 17194 2363
= 133 517
imp 17196 89
all 17197
imp 17198 89
= 25 369
imp 17200 89
all 17201
imp 17202 89
imp 8799 113
imp 17203 17204
spec 130 1 2363
spec 129 117 17206
spec 17205 369 17207
mp 368 17208 2363
mp 17199 17209 2363
mp 16271 17195 17210
intro 17211
intro 17212
gen 17213
mp 376 17191 17214
= 8406 132
imp 17216 89
all 17217
imp 17218 89
imp 14747 113
imp 13692 17220
spec 129 517 17206
spec 17221 117 17222
* 566 524
s 17224
= 7 17225
imp 17226 89
all 17227
imp 17228 89
* 1 17225
+ 17230 5
= 695 17231
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
imp 17229 17236
imp 17237 89
= 8 695
imp 17239 89
all 17240
imp 17241 89
imp 17238 17242
= 8 794
imp 17244 89
all 17245
imp 17246 89
imp 1264 17247
all 17248
= 8 801
imp 17250 89
all 17251
imp 17252 89
imp 14060 17253
all 17254
all 17255
spec 561 517 2363
spec 17256 369 17257
spec 17249 17 17258
spec 17243 1 17259
mp 13516 17260 2363
mp 2877 17223 17261
mp 17219 17262 2363
mp 368 17215 17263
imp 13590 17109
imp 12190 17265
all 17266
all 17267
imp 17268 89
all 17269
imp 17270 89
spec 17269 1 2363
imp 4856 89
= 670 524
imp 17274 89
all 17275
imp 17276 89
= 517 14198
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 14197 17282
imp 17283 89
= 132 14198
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 14197 17289
imp 17290 89
imp 17284 17291
imp 17277 17292
= 369 908
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
imp 906 17298
imp 17299 89
imp 17143 17300
imp 829 17301
all 17302
spec 17303 5 2363
spec 17293 1 17304
mp 688 17305 2363
imp 2907 17284
imp 17277 17307
imp 846 17143
imp 829 17309
all 17310
spec 17311 5 2363
spec 17308 1 17312
mp 688 17313 2363
mp 915 17314 2363
mp 16846 17306 17315
intro 17316
= 25 517
imp 17318 89
all 17319
imp 17320 89
spec 13694 369 13695
spec 13701 369 13702
mp 1080 17323 2363
mp 17321 17322 17324
mp 17273 17325 2363
mp 688 17317 17326
mp 16738 2363 17327
intro 17328
* 6 695
s 17330
= 174 17331
imp 17332 89
all 17333
imp 17334 89
* 1 17331
+ 17336 17
= 132 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 17335 17342
imp 17343 89
subst 1642 5 369 2363 3245
= 7 943
imp 17346 89
all 17347
imp 17348 89
+ 948 5
= 801 17350
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
imp 17349 17355
imp 17356 89
= 132 2780
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 2778 17362
imp 17363 89
= 567 943
imp 17365 89
all 17366
imp 17367 89
+ 948 132
= 801 17369
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 17368 17374
imp 17375 89
= 2072 2759
imp 17377 89
all 17378
imp 17379 89
+ 2764 369
= 830 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17380 17386
imp 17387 89
= 7 2759
imp 17389 89
all 17390
imp 17391 89
+ 2764 5
= 830 17393
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 17392 17398
imp 17399 89
imp 17400 3991
imp 17388 17401
= 7 2814
imp 17403 89
all 17404
imp 17405 89
+ 2819 5
= 837 17407
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 17406 17412
imp 17413 89
imp 17414 109
imp 2827 17415
all 17416
spec 3064 369 3086
spec 17417 117 17418
spec 17402 1 17419
mp 17376 17420 2363
mp 17357 17421 2363
subst 17364 117 1 17422 2363
intro 17423
* 6 801
s 17425
= 174 17426
imp 17427 89
all 17428
imp 17429 89
* 1 17426
+ 17431 17
= 830 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17430 17437
imp 17438 89
subst 4612 369 5 17345 10129
subst 17439 5 369 17440 2363
mp 17357 17424 17441
subst 17344 369 5 17345 17442
mp 16738 2363 17443
intro 17444
mp 17273 17329 17445
intro 17446
dne 17447
intro 17448
intro 17449
gen 17450
gen 17451
mp 17046 17272 17452
intro 17453
intro 17454
mp 17068 2363 2363
intro 17456
intro 17457
mp 17070 2363 17458
intro 17459
dne 17460
mp 17068 17455 17461
intro 17462
mp 17064 2363 2363
intro 17464
intro 17465
mp 17070 2363 17466
intro 17467
dne 17468
mp 17064 17463 17469
intro 17470
mp 17071 17471 2363
mp 17271 2363 17472
intro 17473
gen 17474
mp 17073 17264 17475
intro 17476
dne 17477
mp 17049 2363 17478
intro 17479
gen 17480
mp 17025 17042 17481
intro 17482
dne 17483
mp 17023 2363 17484
intro 17485
gen 17486
mp 16968 17012 17487
intro 17488
dne 17489
intro 17490
imp 191 113
imp 8724 17492
spec 129 198 17206
spec 17493 17 17494
spec 107 1 2363
mp 107 17495 17496
mp 428 17497 2363
mp 269 17491 17498
intro 17499
intro 17500
gen 17501
mp 16987 17011 17502
mp 16971 16974 17503
intro 17504
intro 17505
intro 17506
gen 17507
gen 17508
gen 17509
gen 17510
mp 669 16962 17511
intro 17512
+ 475 5
= 17514 369
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 621 17519
imp 17520 89
+ 475 17
= 17522 369
imp 17523 89
all 17524
imp 17525 89
imp 17526 89
imp 465 17527
imp 17528 89
= 670 17051
imp 17530 89
all 17531
imp 17532 89
* 17051 1
+ 17534 117
= 17535 517
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 17533 17540
imp 17541 89
= 7 17051
imp 17543 89
all 17544
imp 17545 89
+ 17534 5
= 17547 517
imp 17548 89
all 17549
imp 17550 89
imp 17551 89
imp 17546 17552
imp 17553 89
imp 17554 743
imp 17542 17555
* 17082 1
+ 17557 17
= 17558 524
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
imp 17086 17563
imp 17564 89
= 7 17082
imp 17566 89
all 17567
imp 17568 89
+ 17557 5
= 17570 524
imp 17571 89
all 17572
imp 17573 89
imp 17574 89
imp 17569 17575
imp 17576 89
imp 17577 109
imp 17565 17578
all 17579
= 592 695
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 591 17585
imp 17586 89
= 294 695
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 292 17592
imp 17593 89
imp 17594 109
imp 17587 17595
all 17596
all 17597
spec 611 132 2363
spec 17598 307 17599
spec 17580 5 17600
spec 17556 1 17601
+ 17056 5
= 517 17603
imp 17604 89
all 17605
imp 17606 89
imp 17607 89
imp 17546 17608
imp 17609 89
imp 17610 17554
* 519 1
+ 17612 5
= 17613 524
imp 17614 89
all 17615
imp 17616 89
imp 17617 89
imp 523 17618
imp 17619 89
imp 533 17620
all 17621
= 695 323
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 312 17627
imp 17628 89
= 314 695
imp 17630 89
all 17631
imp 17632 89
imp 17633 89
imp 312 17634
imp 17635 89
imp 17629 17636
all 17637
all 17638
spec 616 132 2363
spec 17639 117 17640
spec 17622 17 17641
spec 17611 5 17642
mp 474 17643 2363
mp 17529 17602 17644
spec 17611 1 17642
mp 629 17646 2363
mp 17521 17645 17647
intro 17648
intro 17649
gen 17650
gen 17651
gen 17652
gen 17653
gen 17654
mp 636 17513 17655
intro 17656
mp 312 2363 2363
intro 17658
intro 17659
mp 329 2363 17660
intro 17661
dne 17662
mp 312 2363 17663
mp 327 2363 2363
intro 17665
intro 17666
mp 329 2363 17667
intro 17668
dne 17669
spec 17524 1 2363
* 433 5
+ 17672 17
= 17673 1
subst 5281 132 323 2363 16396
= 17673 42
= 475 466
spec 66 308 2363
spec 17677 1 17678
refl 314
law 17680
subst 17676 313 322 17679 17681
subst 17674 323 132 17675 17682
mp 315 17671 17683
intro 17684
mp 17526 2363 17685
intro 17686
gen 17687
mp 326 17670 17688
intro 17689
dne 17690
mp 318 17664 17691
intro 17692
intro 17693
gen 17694
gen 17695
gen 17696
gen 17697
mp 617 17657 17698
intro 17699
imp 578 89
all 17701
+ 573 17
= 574 17703
= 6216 6826
imp 17705 15543
spec 16389 17 16390
spec 17706 573 17707
+ 14582 132
= 17709 1
* 568 1
+ 17711 117
+ 14582 117
= 17712 17713
= 670 568
imp 17715 89
all 17716
imp 17717 89
= 567 941
imp 17719 89
all 17720
imp 17721 89
+ 1151 117
= 17723 517
+ 17711 132
= 17725 517
imp 17726 209
imp 17724 17727
imp 17722 17728
= 2072 2757
imp 17730 89
all 17731
imp 17732 89
+ 1432 132
= 17734 524
* 941 1
+ 17736 369
= 17737 524
imp 17738 209
imp 17735 17739
imp 17733 17740
all 17741
= 3097 2812
imp 17743 89
all 17744
imp 17745 89
+ 10858 369
= 17747 695
* 2757 1
+ 17749 17
= 17750 695
imp 17751 209
imp 17748 17752
imp 17746 17753
all 17754
all 17755
= 567 3931
imp 17757 89
all 17758
imp 17759 89
+ 11344 117
= 17761 794
* 2812 1
+ 17763 17
= 17764 794
imp 17765 209
imp 17762 17766
imp 17760 17767
all 17768
all 17769
all 17770
all 16320
spec 586 369 2363
spec 17772 132 17773
spec 17771 17 17774
spec 17756 117 17775
spec 17742 1 17776
spec 17729 5 17777
mp 17718 17778 2363
mp 578 17779 2363
mp 575 17780 2363
mp 113 8546 17781
= 2072 941
imp 17783 89
all 17784
imp 17785 89
= 17709 517
= 17712 517
imp 17788 269
imp 17787 17789
imp 17786 17790
= 3097 2757
imp 17792 89
all 17793
imp 17794 89
+ 1432 369
= 17796 524
+ 17736 132
= 17798 524
imp 17799 209
imp 17797 17800
imp 17795 17801
all 17802
= 3641 2812
imp 17804 89
all 17805
imp 17806 89
+ 10858 517
= 17808 695
imp 17809 17752
imp 17807 17810
all 17811
all 17812
spec 17771 117 17774
spec 17813 17 17814
spec 17803 5 17815
spec 17791 1 17816
mp 572 17817 2363
mp 575 17818 2363
mp 578 17819 2363
mp 209 17782 17820
subst 1642 5 1 17821 3245
subst 2289 1 5 17822 3093
refl 17703
law 17824
subst 17714 5 1 17823 17825
= 1 17723
refl 577
law 17828
subst 17827 577 369 2363 17829
subst 15545 577 17703 17826 17830
subst 17710 369 17703 17831 2363
mp 17704 17708 17832
mp 7210 2363 17833
intro 17834
gen 17835
mp 17702 2363 17836
intro 17837
dne 17838
mp 37 2363 17839
intro 17840
gen 17841
mp 595 2363 17842
intro 17843
dne 17844
intro 17845
mp 603 2363 2363
intro 17847
intro 17848
mp 605 2363 17849
intro 17850
dne 17851
mp 603 17846 17852
intro 17853
mp 292 2363 2363
intro 17855
intro 17856
mp 605 2363 17857
intro 17858
dne 17859
mp 292 17854 17860
intro 17861
mp 606 17862 2363
intro 17863
mp 596 2363 2363
intro 17865
intro 17866
mp 598 2363 17867
intro 17868
dne 17869
mp 596 17864 17870
intro 17871
intro 8030
intro 17873
mp 598 2363 17874
intro 17875
dne 17876
mp 591 17872 17877
intro 17878
mp 599 17879 2363
intro 17880
intro 17881
gen 17882
gen 17883
gen 17884
gen 17885
mp 612 17700 17886
intro 17887
s 17709
+ 17889 1
= 17890 17709
imp 17891 89
all 17892
imp 17893 89
spec 186 574 2363
+ 17723 1
= 17896 17709
imp 17897 89
all 17898
imp 17899 89
= 17890 17723
imp 17901 89
all 17902
imp 17903 89
+ 14894 369
s 17905
+ 17906 1
+ 15387 132
= 17907 17908
imp 17909 89
all 17910
imp 17911 89
+ 17908 1
= 17913 5
imp 17914 89
all 17915
imp 17916 89
= 17907 5
imp 17918 89
all 17919
imp 17920 89
imp 17917 17921
imp 17912 17922
* 2757 132
+ 17924 517
s 17925
+ 17926 1
= 17927 17
imp 17928 89
all 17929
imp 17930 89
= 17927 5
imp 17932 89
all 17933
imp 17934 89
imp 113 17935
imp 17931 17936
all 17937
s 574
spec 130 17939 2363
spec 17938 577 17940
spec 17923 574 17941
+ 14582 568
+ 17943 1
= 17944 17723
imp 17945 89
all 17946
imp 17947 89
= 17890 17943
imp 17949 89
all 17950
imp 17951 89
+ 14894 941
= 17907 17953
imp 17954 89
all 17955
imp 17956 89
+ 17953 1
= 17958 5
imp 17959 89
all 17960
imp 17961 89
imp 17962 17921
imp 17957 17963
+ 573 566
spec 17938 17965 17940
spec 17964 577 17966
+ 14582 566
+ 17968 1
= 17969 17943
imp 17970 89
all 17971
imp 17972 89
= 17890 17968
imp 17974 89
all 17975
imp 17976 89
+ 14894 568
= 17907 17978
imp 17979 89
all 17980
imp 17981 89
+ 17978 1
= 17983 5
imp 17984 89
all 17985
imp 17986 89
imp 17987 17921
imp 17982 17988
+ 573 288
spec 17938 17990 17940
spec 17989 17965 17991
= 17939 17990
= 17889 1
imp 17994 17921
spec 115 17939 2363
spec 17995 17990 17996
= 1 17968
addS 573 117
law 17999
refl 17990
law 18001
subst 17998 17990 17939 18000 18002
mp 17993 17997 18003
mp 17977 17992 18004
+ 14582 1
= 18006 14582
imp 18007 89
all 18008
imp 18009 89
+ 14894 1
= 18011 14894
imp 18012 89
all 18013
imp 18014 89
+ 14894 5
= 17983 18016
imp 18017 89
all 18018
imp 18019 89
imp 16452 18020
imp 18015 18021
+ 17924 1
= 18023 17924
imp 18024 89
all 18025
imp 18026 89
+ 17924 17
+ 18028 1
+ 17924 5
= 18029 18030
imp 18031 89
all 18032
imp 18033 89
imp 113 18034
imp 18027 18035
all 18036
+ 13871 1
= 18038 117
imp 18039 89
all 18040
imp 18041 89
+ 13871 17
+ 18043 1
= 18044 140
imp 18045 89
all 18046
imp 18047 89
imp 113 18048
imp 18042 18049
all 18050
all 18051
spec 149 573 2363
spec 18052 573 18053
spec 18037 288 18054
spec 18022 566 18055
spec 97 573 2363
mp 18010 18056 18057
mp 572 18058 2363
mp 17973 18005 18059
mp 17952 17967 18060
+ 1151 1
= 18062 17723
imp 18063 89
all 18064
imp 18065 89
= 17944 1151
imp 18067 89
all 18068
imp 18069 89
= 17958 15387
imp 18071 89
all 18072
imp 18073 89
= 15388 5
imp 18075 89
all 18076
imp 18077 89
imp 18078 17962
imp 18074 18079
+ 17924 2757
+ 18081 1
= 18082 17
imp 18083 89
all 18084
imp 18085 89
= 18082 5
imp 18087 89
all 18088
imp 18089 89
imp 113 18090
imp 18086 18091
all 18092
spec 130 17965 2363
spec 18093 576 18094
spec 18080 577 18095
* 568 173
+ 18097 1
= 18098 1151
imp 18099 89
all 18100
imp 18101 89
= 17944 18097
imp 18103 89
all 18104
imp 18105 89
* 941 288
= 17958 18107
imp 18108 89
all 18109
imp 18110 89
+ 18107 1
= 18112 5
imp 18113 89
all 18114
imp 18115 89
imp 18116 17962
imp 18111 18117
* 566 6
spec 18093 18119 18094
spec 18118 576 18120
= 17965 18119
= 17943 1
imp 18123 17962
spec 115 17965 2363
spec 18124 18119 18125
= 1 18097
mulS 566 5
law 18128
refl 18119
law 18130
subst 18127 18119 17965 18129 18131
mp 18122 18126 18132
mp 18106 18121 18133
= 18112 1432
imp 18135 89
all 18136
imp 18137 89
imp 8577 18138
imp 14893 18139
= 3641 2757
imp 18141 89
all 18142
imp 18143 89
= 15397 10858
imp 18145 89
all 18146
imp 18147 89
imp 113 18148
imp 18144 18149
all 18150
* 2812 17
+ 18152 1
= 18153 153
imp 18154 89
all 18155
imp 18156 89
imp 113 18157
imp 4408 18158
all 18159
all 18160
spec 162 566 2363
spec 18161 566 18162
spec 18151 6 18163
spec 18140 1 18164
mp 14889 18165 14927
mp 191 18166 2363
mp 18102 18134 18167
mp 18070 18096 18168
= 577 577
spec 18064 17 2363
mp 18170 18171 17829
intro 18172
mp 18066 18169 18173
mp 17948 18061 18174
mp 17904 17942 18175
= 577 574
= 17723 1
imp 18178 17917
spec 115 577 2363
spec 18179 574 18180
= 1 17709
refl 574
law 18183
subst 18182 574 369 2363 18184
subst 18178 369 574 18185 2363
mp 18177 18181 18186
mp 17900 18176 18187
mp 17894 17895 18188
intro 18189
imp 209 89
spec 564 1 2363
spec 563 5 18192
mp 18191 18193 2363
mp 191 18190 18194
intro 18195
dne 18196
intro 18197
intro 18198
intro 18199
gen 18200
gen 18201
gen 18202
gen 18203
gen 18204
gen 18205
mp 587 17888 18206
intro 18207
imp 2289 89
spec 215 1 2363
spec 214 5 18210
mp 209 18211 9687
imp 743 126
spec 115 5 2363
spec 18213 1 18214
subst 2289 1 5 2363 3093
mp 109 18215 18216
mp 113 2363 18217
intro 18218
mp 18209 18212 18219
intro 18220
gen 18221
gen 18222
mp 565 18208 18223
intro 18224
+ 5 322
= 18226 132
spec 17201 322 2363
* 5 433
+ 17 18229
= 18230 1
spec 7521 322 7522
subst 18231 323 132 17675 18232
mp 18227 18228 18233
intro 18234
mp 17203 2363 18235
intro 18236
gen 18237
mp 326 17670 18238
intro 18239
dne 18240
intro 18241
gen 18242
gen 18243
gen 18244
gen 18245
mp 562 18225 18246
intro 18247
s 16344
* 18249 1
* 17051 17
s 18251
= 18250 18252
imp 18253 89
all 18254
imp 18255 89
imp 1941 18256
all 18257
imp 18258 89
all 18259
imp 209 373
imp 234 18261
all 18262
* 6 517
s 18264
* 18265 1
* 13503 17
s 18267
= 18266 18268
imp 18269 89
all 18270
imp 18271 89
imp 428 18272
all 18273
imp 18274 89
all 18275
imp 18276 89
imp 18263 18277
imp 364 18278
spec 447 17 2363
spec 18279 5 18280
mp 498 18281 2363
mp 505 18282 2363
+ 17056 117
= 5 18284
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
imp 17533 18289
imp 18290 89
imp 704 16738
imp 688 18292
all 18293
all 18294
imp 18295 89
imp 18291 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
s 17672
* 432 369
+ 18303 17
* 18302 18304
+ 369 18305
= 18306 467
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 465 18311
imp 18312 89
* 17082 117
s 18314
* 17081 524
+ 18316 132
* 18315 18317
+ 524 18318
= 18319 526
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
imp 523 18324
imp 18325 89
imp 533 18326
imp 516 18327
all 18328
all 18329
imp 18330 89
imp 18313 18331
imp 18332 89
s 313
* 307 132
+ 18335 5
* 18334 18336
+ 132 18337
spec 18299 18338 2363
= 25 432
imp 18340 89
all 18341
imp 18342 89
imp 126 13700
spec 180 5 2363
spec 18344 307 18345
= 133 432
imp 18347 89
all 18348
imp 18349 89
= 25 132
imp 18351 89
all 18352
imp 18353 89
imp 8799 126
imp 16259 18355
spec 8737 117 8738
spec 18356 307 18357
mp 18354 18358 2363
+ 10785 1
= 18360 432
imp 18361 89
all 18362
imp 18363 89
= 133 10785
imp 18365 89
all 18366
imp 18367 89
* 51 369
= 1718 18369
imp 18370 89
all 18371
imp 18372 89
+ 18369 1
= 18374 5
imp 18375 89
all 18376
imp 18377 89
imp 18378 8799
imp 18373 18379
= 2869 17
imp 18381 89
all 18382
imp 18383 89
imp 113 16267
imp 18384 18385
all 18386
spec 130 117 2363
spec 18387 10739 18388
spec 18380 307 18389
= 117 10739
spec 9566 10739 9567
= 1 10785
spec 56 117 2363
refl 10739
law 18395
subst 18393 10739 117 18394 18396
mp 18391 18392 18397
mp 18368 18390 18398
= 18374 573
imp 18400 89
all 18401
imp 18402 89
imp 8799 18403
imp 16221 18404
= 221 568
imp 18406 89
all 18407
imp 18408 89
+ 10728 1
= 18410 1151
imp 18411 89
all 18412
imp 18413 89
imp 113 18414
imp 18409 18415
all 18416
= 18410 153
imp 18418 89
all 18419
imp 18420 89
imp 113 18421
imp 498 18422
all 18423
all 18424
spec 162 51 2363
spec 18425 173 18426
spec 18417 117 18427
spec 18405 117 18428
spec 225 17 2363
mp 16217 18429 18430
spec 97 117 2363
mp 8795 18431 18432
mp 18364 18399 18433
mp 18350 18359 18434
mp 18343 18346 18435
mp 465 2363 18436
* 1 18336
+ 18438 132
* 18439 308
+ 18440 5
= 18338 18441
spec 18308 18439 2363
s 475
* 18444 18304
+ 369 18445
* 1 18304
+ 18447 369
* 18448 433
+ 18449 17
= 18446 18450
s 17534
* 17050 517
+ 18453 5
* 18452 18454
+ 517 18455
* 1 18454
+ 18457 517
* 18458 17051
+ 18459 5
= 18456 18460
all 18461
s 17557
* 17081 17
+ 18464 5
* 18463 18465
+ 17 18466
* 1 18465
+ 18468 17
* 18469 17082
+ 18470 5
= 18467 18471
all 18472
all 18473
spec 460 307 2363
spec 18474 132 18475
spec 18462 5 18476
spec 18451 1 18477
mp 18442 18443 18478
intro 18479
mp 18310 18437 18480
intro 18481
mp 18313 2363 18482
= 17612 18318
imp 18484 89
all 18485
imp 18486 89
* 14035 1
= 18488 5
imp 18489 89
all 18490
imp 18491 89
+ 695 5
= 18493 14072
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
imp 14071 18498
imp 18499 89
imp 18492 18500
imp 14079 18501
+ 18453 117
* 18252 18503
= 174 14081
imp 18505 89
all 18506
imp 18507 89
+ 14086 17
= 794 18509
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
imp 18508 18514
imp 18515 89
* 14081 1
= 18517 5
imp 18518 89
all 18519
imp 18520 89
+ 794 5
= 18522 18509
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18508 18527
imp 18528 89
imp 18521 18529
imp 18516 18530
all 18531
= 174 16854
imp 18533 89
all 18534
imp 18535 89
+ 16859 17
= 801 18537
imp 18538 89
all 18539
imp 18540 89
imp 18541 89
imp 18536 18542
imp 18543 89
* 16854 1
= 18545 5
imp 18546 89
all 18547
imp 18548 89
+ 801 5
= 18550 18537
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 18536 18555
imp 18556 89
imp 18549 18557
imp 18544 18558
all 18559
all 18560
= 830 467
imp 18562 89
all 18563
imp 18564 89
imp 18565 89
imp 465 18566
imp 18567 89
+ 830 5
= 18569 467
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
imp 465 18574
imp 18575 89
imp 479 18576
imp 18568 18577
all 18578
all 18579
all 18580
spec 493 517 2363
spec 18581 369 18582
spec 18561 5 18583
spec 18532 1 18584
spec 18502 18504 18585
mp 533 18586 2363
= 17612 18315
imp 18588 89
all 18589
imp 18590 89
* 958 132
s 18592
= 18488 18593
imp 18594 89
all 18595
imp 18596 89
* 18593 5
= 18488 18598
imp 18599 89
all 18600
imp 18601 89
imp 18597 18602
= 18517 17
imp 18604 89
all 18605
imp 18606 89
= 18517 69
imp 18608 89
all 18609
imp 18610 89
imp 18607 18611
all 18612
spec 254 18249 2363
spec 18613 18252 18614
spec 18603 18503 18615
* 6 524
s 18617
* 18618 1
= 18619 18593
imp 18620 89
all 18621
imp 18622 89
imp 2797 18623
spec 18624 5 2363
mp 516 18625 2363
mp 18591 18616 18626
mp 18487 18587 18627
intro 18628
intro 18629
gen 18630
gen 18631
mp 18330 18483 18632
intro 18633
mp 18333 18339 18634
intro 18635
mp 18301 2363 18636
intro 18637
gen 18638
mp 18260 18283 18639
intro 18640
dne 18641
intro 18642
intro 18643
intro 18644
gen 18645
gen 18646
gen 18647
gen 18648
mp 557 18248 18649
intro 18650
mp 465 2363 2363
intro 18652
intro 18653
mp 473 2363 18654
intro 18655
dne 18656
mp 465 2363 18657
mp 471 2363 2363
intro 18659
intro 18660
mp 473 2363 18661
intro 18662
dne 18663
= 8823 18284
imp 18665 89
all 18666
imp 18667 89
= 17534 17
imp 18669 89
all 18670
+ 524 117
+ 17087 132
= 18672 18673
imp 18674 89
all 18675
imp 18676 89
* 8 17051
+ 18678 117
= 8823 18679
spec 18675 8 2363
* 18 17082
+ 18682 132
= 6826 18683
* 5 17051
+ 18685 117
refl 517
law 18687
subst 5789 517 18686 2363 18688
* 17 17082
+ 18690 132
+ 18691 1
= 18692 18683
* 17082 5
= 1 18694
refl 17534
law 18696
subst 18695 17534 17 2363 18697
subst 774 17 17534 18698 7949
+ 18691 18694
= 18700 1
* 1 6057
* 5 6057
+ 1218 117
+ 18703 18704
+ 5 18705
+ 6118 18706
+ 18702 18707
+ 1 18708
= 1 18683
= 18683 1
+ 18703 1218
+ 5 18712
+ 6118 18713
+ 18702 18714
+ 1 18715
+ 18716 117
* 369 517
* 5 18718
* 17 18718
+ 18720 6240
+ 17 18721
+ 1026 18722
+ 18719 18723
+ 5 18724
+ 18725 132
= 18726 1
+ 18715 117
+ 1 18728
+ 18724 132
+ 5 18730
= 18731 8
= 18730 1
+ 18714 117
+ 18702 18734
+ 18723 132
+ 18719 18736
+ 18719 1
= 18737 18738
= 18736 1
+ 18713 117
+ 6118 18741
+ 18722 132
+ 1026 18743
= 18744 6201
= 18743 1
+ 18712 117
+ 5 18747
+ 18721 132
+ 17 18749
= 18750 25
+ 18721 1
+ 18720 6279
= 18752 18753
* 517 524
* 117 18755
+ 18756 5
+ 18757 1
+ 18756 8
= 18758 18759
all 18760
spec 23 18703 2363
spec 18761 1218 18762
spec 18754 117 18763
refl 18748
law 18765
subst 18751 18747 18705 18764 18766
+ 18722 1
+ 17 18752
= 18768 18769
+ 117 8
= 164 18771
all 18772
spec 23 5 2363
spec 18773 18712 18774
spec 18770 117 18775
subst 18746 18748 18706 18767 18776
refl 18742
law 18778
subst 18745 18741 18706 18777 18779
+ 18723 1
+ 1026 18768
= 18781 18782
spec 6821 18713 6822
spec 18783 117 18784
subst 18740 18742 18707 18780 18785
refl 18735
law 18787
subst 18739 18734 18707 18786 18788
+ 18724 1
+ 18719 18781
= 18790 18791
* 17 18755
+ 18793 5
+ 18794 1
+ 18793 8
= 18795 18796
all 18797
spec 23 18702 2363
spec 18798 18714 18799
spec 18792 117 18800
subst 18733 18735 18708 18789 18801
refl 18729
law 18803
subst 18732 18728 18708 18802 18804
+ 18725 1
+ 5 18790
= 18806 18807
spec 23 1 2363
spec 22 18715 18809
spec 18808 117 18810
subst 18727 18729 18709 18805 18811
= 18683 6216
= 18682 1
+ 6057 369
+ 51 18815
* 13 18816
+ 18718 517
+ 51 18818
* 8642 18819
= 18820 1
+ 18702 6118
+ 1 18822
+ 18823 18713
+ 18719 1026
+ 5 18825
+ 18826 18722
= 18827 1
+ 18822 18713
+ 1 18829
+ 18825 18722
+ 5 18831
= 18832 8
+ 18825 1
+ 18719 6201
= 18834 18835
spec 18798 6118 18799
spec 18836 18713 18837
refl 18830
law 18839
subst 18833 18829 18715 18838 18840
+ 18826 1
+ 5 18834
= 18842 18843
spec 22 18822 18809
spec 18844 18713 18845
subst 18828 18830 18716 18841 18846
* 1 18816
* 5 18816
+ 18848 18849
* 5 18819
* 17 18819
+ 18851 18852
= 18853 1
+ 18823 18849
+ 18826 18852
= 18856 18842
= 18852 1
* 5 51
* 5 18815
+ 18859 18860
* 17 51
* 17 18818
+ 18862 18863
= 18864 1
+ 5 18860
+ 17 18863
= 18867 25
+ 18718 1
* 17 18869
+ 18720 70
= 18870 18871
* 117 8
+ 153 243
= 18873 18874
all 18875
spec 74 5 2363
spec 18876 6057 18877
spec 18872 369 18878
refl 18866
law 18880
subst 18868 18860 18712 18879 18881
+ 1 18863
= 18864 18883
refl 18861
law 18885
subst 18884 18859 5 12130 18886
subst 18865 18866 18713 18882 18887
* 17 221
+ 18862 70
= 18889 18890
spec 18876 51 18877
spec 18891 18815 18892
subst 18858 18861 18713 18888 18893
refl 18855
law 18895
subst 18857 18849 18713 18894 18896
+ 1 18852
= 18853 18898
= 18851 1
* 1 18815
+ 52 18901
* 5 18818
+ 18859 18903
= 18904 1
+ 1 18901
+ 5 18903
= 18907 8
* 5 18869
+ 18719 59
= 18909 18910
spec 74 1 2363
spec 73 6057 18912
spec 18911 369 18913
refl 18906
law 18915
subst 18908 18901 18822 18914 18916
+ 1 18903
= 18904 18918
spec 53 1 2363
refl 18902
law 18921
subst 18919 52 1 18920 18922
subst 18905 18906 18823 18917 18923
* 5 221
+ 18859 59
= 18925 18926
spec 73 51 18912
spec 18927 18815 18928
subst 18900 18902 18823 18924 18929
refl 18850
law 18931
subst 18899 18848 18823 18930 18932
subst 18854 18855 18824 18897 18933
* 8642 1
+ 59 70
= 18935 18936
spec 80 1 2363
spec 79 5 18938
spec 18937 18816 18939
subst 18821 18850 18824 18934 18940
subst 18821 18824 18716 18847 18941
* 13 17051
* 8642 17082
= 18944 18935
= 17082 1
+ 18815 51
+ 18818 51
= 18948 1
+ 6057 10026
+ 18718 221
+ 51 18869
= 18951 18952
+ 18755 8
+ 18755 1
+ 5 18955
= 18954 18956
all 18957
spec 34 6057 2363
spec 18958 51 18959
spec 18953 369 18960
+ 6057 12467
+ 517 51
+ 18718 18963
= 18964 18869
spec 8277 51 8278
refl 18962
law 18967
subst 18965 12467 10026 18966 18968
+ 18818 1
+ 18718 2869
= 18970 18971
+ 18755 5
+ 18973 1
= 18974 18954
all 18975
spec 23 6057 2363
spec 18976 369 18977
spec 18972 51 18978
subst 18949 18962 18950 18969 18979
subst 18949 18950 18816 18961 18980
s 18815
= 1 18948
+ 18815 0
s 18984
+ 18818 0
s 18986
= 18987 198
add0 18815
law 18989
refl 18985
law 18991
subst 18988 18984 18815 18990 18992
addS 18815 0
law 18994
subst 18949 18985 18982 18993 18995
refl 18947
law 18997
subst 18983 18947 18982 18996 18998
= 17082 198
= 17081 1
* 10023 369
* 10026 517
= 19003 1
+ 369 6057
spec 8277 6057 8278
+ 18369 6057
* 51 517
+ 19008 18718
+ 1 18718
= 19009 19010
spec 56 369 2363
refl 19007
law 19013
subst 19011 18369 369 19012 19014
* 10026 1
+ 55 1729
= 19016 19017
spec 2727 132 2728
spec 19018 369 19019
subst 19004 19007 19005 19015 19020
subst 19004 19005 18815 19006 19021
= 17081 6111
= 568 1
= 1 12467
= 12467 1
= 12041 198
add0 132
law 19028
refl 15352
law 19030
subst 19027 9070 132 19029 19031
addS 132 0
law 19033
subst 19026 15352 566 19032 19034
refl 12465
law 19036
subst 19025 12465 566 19035 19037
subst 19024 12465 10023 12470 19038
refl 17050
law 19040
subst 19023 566 10023 19039 19041
subst 19001 19002 18815 19022 19042
refl 17051
law 19044
subst 19000 17050 18815 19043 19045
subst 18946 18982 18947 18999 19046
subst 18946 18947 18816 18981 19047
refl 18943
law 19049
subst 18945 17051 18816 19048 19050
= 18682 17087
refl 18678
law 19053
subst 19052 8 13 9448 19054
subst 18814 18943 18817 19051 19055
subst 18814 18817 18716 18942 19056
refl 18679
law 19058
subst 18813 18678 18716 19057 19059
subst 18711 18717 18709 18812 19060
subst 18710 18679 18709 19061 19059
+ 18706 18823
+ 6240 132
+ 18720 19064
+ 17 19065
+ 19066 18826
= 19067 1
+ 6118 18705
+ 18702 19069
+ 1 19070
+ 5 19071
+ 1026 19065
+ 18719 19073
+ 5 19074
+ 17 19075
= 19076 1
+ 5 19070
+ 1 19078
+ 17 19074
+ 5 19080
= 19081 8
= 19080 1
+ 5 19069
+ 18702 19084
+ 17 19073
+ 18719 19086
= 19087 18738
+ 17 6201
+ 1026 25
= 19089 19090
+ 5 118
= 18771 19092
all 19093
spec 34 5 2363
spec 19094 6118 19095
spec 19091 18705 19096
refl 19085
law 19098
subst 19088 19084 18707 19097 19099
+ 17 18738
+ 18719 25
= 19101 19102
spec 19094 18702 19095
spec 19103 19069 19104
subst 19083 19085 18708 19100 19105
refl 19079
law 19107
subst 19082 19078 18708 19106 19108
spec 19094 1 19095
spec 32 19070 19110
subst 19077 19079 18709 19109 19111
+ 18705 18823
+ 5 19113
+ 19065 18826
+ 17 19115
= 19116 25
= 19115 1
+ 6118 18704
+ 18702 19119
+ 1 19120
+ 18703 19121
+ 1026 19064
+ 18719 19123
+ 5 19124
+ 18720 19125
= 19126 1
+ 18703 19120
+ 1 19128
+ 18720 19124
+ 5 19130
= 19131 8
= 19130 1
+ 18703 19119
+ 18702 19134
+ 18720 19123
+ 18719 19136
= 19137 18738
+ 18720 6201
+ 18720 1
+ 1026 19140
= 19139 19141
+ 18756 1
+ 5 19143
= 18759 19144
all 19145
spec 34 18703 2363
spec 19146 6118 19147
spec 19142 18704 19148
refl 19135
law 19150
subst 19138 19134 19069 19149 19151
+ 18720 18738
+ 18719 19140
= 19153 19154
spec 19146 18702 19147
spec 19155 19119 19156
subst 19133 19135 19070 19152 19157
refl 19129
law 19159
subst 19132 19128 19070 19158 19160
+ 18720 8
+ 5 19140
= 19162 19163
spec 19146 1 19147
spec 19164 19120 19165
subst 19127 19129 19071 19161 19166
+ 18704 18823
+ 18703 19168
+ 19064 18826
+ 18720 19170
= 19171 19140
= 19170 1
+ 18702 6161
+ 1 19174
+ 1218 19175
+ 18719 6163
+ 5 19177
+ 6240 19178
= 19179 1
+ 1218 19174
+ 1 19181
+ 6240 19177
+ 5 19183
= 19184 8
= 19183 1
+ 1218 6161
+ 18702 19187
+ 6240 6163
+ 18719 19189
= 19190 18738
+ 6240 6201
+ 1026 6279
= 19192 19193
+ 6484 1
+ 5 19195
= 6854 19196
all 19197
spec 34 1218 2363
spec 19198 6118 19199
spec 19194 117 19200
refl 19188
law 19202
subst 19191 19187 19119 19201 19203
+ 6240 18738
+ 18719 6279
= 19205 19206
spec 19198 18702 19199
spec 19207 6161 19208
subst 19186 19188 19120 19204 19209
refl 19182
law 19211
subst 19185 19181 19120 19210 19212
+ 6240 8
+ 5 6279
= 19214 19215
spec 19198 1 19199
spec 19216 19174 19217
subst 19180 19182 19121 19213 19218
+ 117 18823
+ 1218 19220
+ 132 18826
+ 6240 19222
= 19223 6279
= 19222 1
+ 117 18822
+ 1 19226
+ 132 18825
+ 5 19228
= 19229 8
= 19228 1
+ 18702 6215
+ 18719 6774
= 19233 18738
refl 19232
law 19235
subst 19234 6215 6161 6219 19236
+ 132 18738
+ 18719 133
= 19238 19239
+ 369 8
+ 5 1718
= 19241 19242
all 19243
spec 34 117 2363
spec 19244 18702 19245
spec 19240 6118 19246
subst 19231 19232 19174 19237 19247
refl 19227
law 19249
subst 19230 19226 19174 19248 19250
spec 19244 1 19245
spec 6768 18822 19252
subst 19225 19227 19175 19251 19253
refl 19221
law 19255
subst 19224 19220 19175 19254 19256
+ 19064 1
+ 6240 133
= 19258 19259
spec 6856 117 6857
spec 19260 18823 19261
subst 19173 19221 19176 19257 19262
subst 19173 19176 19121 19219 19263
refl 19169
law 19265
subst 19172 19168 19121 19264 19266
+ 19065 1
+ 18720 19258
= 19268 19269
spec 18761 18704 18762
spec 19270 18823 19271
subst 19118 19169 19122 19267 19272
subst 19118 19122 19071 19167 19273
refl 19114
law 19275
subst 19117 19113 19071 19274 19276
+ 19066 1
+ 17 19268
= 19278 19279
spec 18773 18705 18774
spec 19280 18823 19281
subst 19068 19114 19072 19277 19282
subst 19068 19072 18709 19112 19283
+ 18706 17534
+ 19066 18694
= 19286 19278
= 18694 1
* 18816 1
* 18819 5
= 19290 1
* 18815 1
+ 55 19292
* 18818 5
+ 1007 19294
= 19295 1
+ 1 19292
+ 5 19294
= 19298 8
= 19294 1
* 6057 1
+ 19301 1729
* 18718 5
+ 19303 2033
= 19304 1
+ 18702 1729
+ 18719 2033
= 19307 18738
refl 19306
law 19309
subst 19308 1729 6118 6129 19310
= 19304 6797
= 19303 1
* 132 6118
* 369 1026
= 19315 1
* 6395 369
* 1218 1
* 5 1729
= 19318 19319
spec 85 132 6123
spec 19320 369 19321
* 1833 369
* 1807 517
= 19324 6111
spec 6467 1 6468
refl 19323
law 19327
subst 19325 1833 6395 19326 19328
= 1 19324
all 6136
spec 86 132 2363
spec 19331 1 19332
spec 12369 369 19333
subst 19330 19323 19314 19334 19328
subst 19316 19323 19317 19329 19335
subst 19316 19317 18702 19322 19336
* 132 1729
* 369 2033
= 19339 1729
refl 19338
law 19341
subst 19340 1729 6118 6129 19342
* 18718 1
* 369 2035
= 19344 19345
spec 19331 369 19332
spec 19346 1 19347
subst 19313 19338 19314 19343 19348
subst 19313 19314 18702 19337 19349
refl 19302
law 19351
subst 19312 19301 18702 19350 19352
subst 19305 19306 18822 19311 19353
* 18818 1
+ 19344 2035
= 19355 19356
* 18973 1
* 18755 1
+ 19359 59
= 19358 19360
all 19361
spec 80 6057 2363
spec 19362 369 19363
spec 19357 1 19364
subst 19300 19302 18822 19354 19365
refl 19297
law 19367
subst 19299 19292 18822 19366 19368
+ 1 19294
= 19295 19370
refl 19293
law 19372
subst 19371 55 1 10583 19373
subst 19296 19297 18823 19369 19374
* 18819 1
+ 55 19355
= 19376 19377
spec 2727 18815 2728
spec 19378 1 19379
subst 19291 19293 18823 19375 19380
= 18694 64
subst 19382 17051 18816 19048 18697
subst 19288 19289 18823 19381 19383
refl 19285
law 19385
subst 19287 17534 18823 19384 19386
+ 1 18694
= 18700 19388
= 18691 1
= 18691 6216
= 18690 1
= 18690 70
refl 18685
law 19394
subst 19393 17051 18816 19048 19395
subst 19392 18849 18713 18894 19396
refl 18686
law 19398
subst 19391 18685 18713 19397 19399
subst 19390 18741 18706 18777 19400
+ 18686 17534
refl 19402
law 19403
subst 19389 18686 18706 19401 19404
subst 18701 19285 19063 19387 19405
subst 18701 19063 18709 19284 19406
subst 18701 18709 18679 19062 19407
subst 18693 17534 17 18699 19408
subst 18684 18686 517 18689 19409
mp 18680 18681 19410
intro 19411
mp 18677 2363 19412
intro 19413
gen 19414
mp 18671 2363 19415
intro 19416
dne 19417
mp 18668 2363 19418
intro 19419
gen 19420
mp 470 18664 19421
intro 19422
dne 19423
mp 484 18658 19424
intro 19425
intro 19426
intro 19427
gen 19428
gen 19429
gen 19430
gen 19431
gen 19432
mp 494 18651 19433
intro 19434
* 671 727
+ 117 19436
= 19437 1
* 1 6104
* 1 2143
* 17 1597
* 1 19441
+ 17 2143
+ 5 19443
+ 19442 19444
+ 19440 19445
+ 19439 19446
+ 64 19447
* 5 727
+ 19449 117
* 19450 566
+ 19451 17
= 1 19452
= 19452 1
+ 19442 19443
+ 19440 19455
+ 19439 19456
+ 64 19457
+ 19458 5
* 5 2141
* 5 6046
* 117 2197
* 5 19462
+ 117 6046
+ 19463 19464
+ 19461 19465
+ 19460 19466
+ 6251 19467
+ 19468 17
= 19469 1
+ 19457 5
+ 64 19471
+ 19467 17
+ 6251 19473
+ 6251 1
= 19474 19475
= 19473 1
+ 19456 5
+ 19439 19478
+ 19466 17
+ 19460 19480
+ 19460 1
= 19481 19482
= 19480 1
+ 19455 5
+ 19440 19485
+ 19465 17
+ 19461 19487
+ 19461 1
= 19488 19489
= 19487 1
+ 19443 5
+ 19442 19492
+ 19464 17
+ 19463 19494
+ 19463 1
= 19495 19496
= 19494 1
+ 5 2143
+ 17 19499
+ 117 25
+ 17 118
= 19501 19502
spec 6769 5 6770
spec 19503 2143 19504
+ 2143 5
+ 17 19506
+ 6046 17
+ 117 19508
= 19509 118
spec 6097 5 6098
refl 19507
law 19512
subst 19510 19506 19499 19511 19513
+ 19464 1
+ 117 6095
= 19515 19516
spec 6786 2143 6787
spec 19517 5 19518
subst 19498 19507 19500 19514 19519
subst 19498 19500 19444 19505 19520
refl 19493
law 19522
subst 19497 19492 19444 19521 19523
+ 19465 1
+ 19463 19515
= 19525 19526
* 132 1702
* 17 19528
+ 19529 5
+ 19530 1
+ 19529 8
= 19531 19532
all 19533
spec 23 19442 2363
spec 19534 19443 19535
spec 19527 5 19536
subst 19491 19493 19445 19524 19537
refl 19486
law 19539
subst 19490 19485 19445 19538 19540
+ 19466 1
+ 19461 19525
= 19542 19543
* 17 6057
+ 19545 5
+ 19546 1
+ 19545 8
= 19547 19548
all 19549
spec 23 19440 2363
spec 19550 19455 19551
spec 19544 5 19552
subst 19484 19486 19446 19541 19553
refl 19479
law 19555
subst 19483 19478 19446 19554 19556
+ 19467 1
+ 19460 19542
= 19558 19559
* 17 1286
+ 19561 5
+ 19562 1
+ 19561 8
= 19563 19564
all 19565
spec 23 19439 2363
spec 19566 19456 19567
spec 19560 5 19568
subst 19477 19479 19447 19557 19569
refl 19472
law 19571
subst 19476 19471 19447 19570 19572
+ 19468 1
+ 6251 19558
= 19574 19575
+ 19506 1
+ 2143 8
= 19577 19578
all 19579
spec 23 64 2363
spec 19580 19457 19581
spec 19576 5 19582
subst 19470 19472 19448 19573 19583
= 19452 42
= 19451 1
+ 19440 17
+ 64 19587
* 19588 10070
+ 19461 117
+ 6251 19590
* 19591 10023
= 19592 1
+ 64 19439
+ 19594 19456
+ 6251 19460
+ 19596 1
+ 6251 19482
= 19597 19598
spec 19580 19439 19581
spec 19599 19456 19600
* 64 10070
* 19587 10070
+ 19602 19603
* 6251 10023
* 19590 10023
+ 19605 19606
= 19607 1
+ 19594 19603
+ 19596 19606
= 19610 19597
= 19606 1
+ 19440 19442
+ 19613 19443
+ 19461 19463
+ 19615 1
+ 19461 19496
= 19616 19617
spec 19550 19442 19551
spec 19618 19443 19619
* 19440 10070
* 17 10070
+ 19621 19622
* 19461 10023
* 117 10023
+ 19624 19625
= 19626 1
+ 19613 19622
+ 19615 19625
= 19629 19616
= 19625 1
+ 18862 2143
* 117 51
+ 19633 6046
= 19634 6096
spec 53 17 2363
refl 19632
law 19637
subst 19635 18862 17 19636 19638
* 117 221
+ 19633 243
= 19640 19641
spec 6208 51 6209
spec 19642 117 19643
subst 19631 19632 19443 19639 19644
refl 19628
law 19646
subst 19630 19622 19443 19645 19647
+ 1 19625
= 19626 19649
= 19624 1
* 19440 51
* 19440 117
+ 19652 19653
* 19461 51
* 19461 132
+ 19655 19656
= 19657 1
+ 19440 19653
+ 19461 19656
= 19660 19489
= 19656 1
* 2143 117
* 1 19663
* 6046 132
* 5 19665
= 19666 59
* 6046 1
* 117 1833
= 19668 19669
spec 6191 117 6192
spec 19670 117 19671
refl 19664
law 19673
subst 19667 19663 19441 19672 19674
* 19461 1
* 5 19668
= 19676 19677
spec 85 2143 6123
spec 19678 117 19679
subst 19662 19664 19442 19675 19680
refl 19659
law 19682
subst 19661 19653 19442 19681 19683
+ 1 19656
= 19657 19685
spec 53 19440 2363
refl 19654
law 19688
subst 19686 19652 19440 19687 19689
subst 19658 19659 19613 19684 19690
* 19461 221
+ 19655 19676
= 19692 19693
* 19545 8
* 19545 5
* 19545 1
+ 19696 19697
= 19695 19698
all 19699
spec 74 19440 2363
spec 19700 51 19701
spec 19694 117 19702
subst 19651 19654 19613 19691 19703
refl 19623
law 19705
subst 19650 19621 19613 19704 19706
subst 19627 19628 19614 19648 19707
* 19590 1
+ 19676 243
= 19709 19710
* 19546 1
+ 19697 59
= 19712 19713
all 19714
spec 80 19440 2363
spec 19715 17 19716
spec 19711 10070 19717
subst 19612 19623 19614 19708 19718
subst 19612 19614 19456 19620 19719
refl 19609
law 19721
subst 19611 19603 19456 19720 19722
+ 1 19606
= 19607 19724
= 19605 1
* 64 51
* 64 117
+ 19727 19728
* 6251 51
* 6251 132
+ 19730 19731
= 19732 1
+ 64 19728
+ 6251 19731
= 19735 19475
* 6251 1
* 5 70
= 19737 19738
spec 85 5 6123
spec 19739 117 19740
refl 19734
law 19742
subst 19736 19728 19439 19741 19743
+ 1 19731
= 19732 19745
spec 53 64 2363
refl 19729
law 19748
subst 19746 19727 64 19747 19749
subst 19733 19734 19594 19744 19750
* 6251 221
+ 19730 19737
= 19752 19753
* 2143 8
* 2143 5
+ 19756 6253
= 19755 19757
all 19758
spec 74 64 2363
spec 19759 51 19760
spec 19754 117 19761
subst 19726 19729 19594 19751 19762
refl 19604
law 19764
subst 19725 19602 19594 19763 19765
subst 19608 19609 19595 19723 19766
* 19591 1
+ 19737 19709
= 19768 19769
* 19506 1
+ 6253 59
= 19771 19772
all 19773
spec 80 64 2363
spec 19774 19587 19775
spec 19770 10070 19776
subst 19593 19604 19595 19767 19777
subst 19593 19595 19458 19601 19778
* 19588 288
* 19591 566
= 19781 19768
refl 19780
law 19783
subst 19782 288 10070 15363 19784
* 1 566
= 19451 19786
= 19450 1
+ 64 19440
+ 19789 17
+ 6251 19461
+ 19791 1
+ 6251 19489
= 19792 19793
spec 19580 19440 19581
spec 19794 17 19795
= 19450 6826
= 19449 1
* 1 19499
* 5 25
+ 6251 59
= 19800 19801
spec 73 5 18912
spec 19802 2143 19803
= 19449 59
= 727 1
= 727 42
refl 450
law 19808
subst 19807 353 2143 6398 19809
subst 19806 19506 19499 19511 19810
refl 453
law 19812
subst 19805 450 19499 19811 19813
subst 19798 19799 19789 19804 19814
refl 454
law 19816
subst 19797 453 19789 19815 19817
subst 19788 19790 19588 19796 19818
refl 455
law 19820
subst 19787 454 19588 19819 19821
subst 19586 19780 19589 19785 19822
subst 19586 19589 19458 19779 19823
refl 456
law 19825
subst 19585 455 19458 19824 19826
subst 19454 19459 19448 19584 19827
subst 19453 456 19448 19828 19826
+ 19442 19499
+ 19440 19830
+ 19439 19831
+ 64 19832
+ 17 19833
+ 17 6046
+ 19463 19835
+ 19461 19836
+ 19460 19837
+ 6251 19838
+ 117 19839
= 19840 1
+ 17 19832
+ 64 19842
+ 117 19838
+ 6251 19844
= 19845 19475
= 19844 1
+ 17 19831
+ 19439 19848
+ 117 19837
+ 19460 19850
= 19851 19482
= 19850 1
+ 17 19830
+ 19440 19854
+ 117 19836
+ 19461 19856
= 19857 19489
= 19856 1
+ 19442 19500
+ 117 19835
+ 19463 19861
= 19862 19496
refl 19860
law 19864
subst 19863 19500 19444 19505 19865
+ 117 19496
+ 19463 118
= 19867 19868
spec 6769 19442 6770
spec 19869 19499 19870
subst 19859 19860 19445 19866 19871
refl 19855
law 19873
subst 19858 19854 19445 19872 19874
+ 117 19489
+ 19461 118
= 19876 19877
spec 6769 19440 6770
spec 19878 19830 19879
subst 19853 19855 19446 19875 19880
refl 19849
law 19882
subst 19852 19848 19446 19881 19883
+ 117 19482
+ 19460 118
= 19885 19886
spec 6769 19439 6770
spec 19887 19831 19888
subst 19847 19849 19447 19884 19889
refl 19843
law 19891
subst 19846 19842 19447 19890 19892
+ 117 19475
+ 6251 118
= 19894 19895
spec 6769 64 6770
spec 19896 19832 19897
subst 19841 19843 19448 19893 19898
= 19437 118
= 19436 1
+ 1 1178
+ 51 19902
* 19903 19499
+ 5 10725
+ 51 19905
* 19906 19835
= 19907 1
+ 19439 19613
+ 64 19909
+ 19499 19910
+ 19460 19615
+ 6251 19912
+ 19835 19913
= 19914 1
+ 19442 2143
+ 19440 19916
+ 19439 19917
+ 64 19918
+ 5 19919
+ 19463 6046
+ 19461 19921
+ 19460 19922
+ 6251 19923
+ 17 19924
= 19925 1
+ 5 19918
+ 64 19927
+ 17 19923
+ 6251 19929
= 19930 19475
= 19929 1
+ 5 19917
+ 19439 19933
+ 17 19922
+ 19460 19935
= 19936 19482
= 19935 1
+ 5 19916
+ 19440 19939
+ 17 19921
+ 19461 19941
= 19942 19489
+ 17 19496
+ 19463 25
= 19944 19945
spec 19094 19442 19095
spec 19946 2143 19947
refl 19940
law 19949
subst 19943 19939 19830 19948 19950
+ 17 19489
+ 19461 25
= 19952 19953
spec 19094 19440 19095
spec 19954 19916 19955
subst 19938 19940 19831 19951 19956
refl 19934
law 19958
subst 19937 19933 19831 19957 19959
+ 17 19482
+ 19460 25
= 19961 19962
spec 19094 19439 19095
spec 19963 19917 19964
subst 19932 19934 19832 19960 19965
refl 19928
law 19967
subst 19931 19927 19832 19966 19968
+ 17 19475
+ 6251 25
= 19970 19971
spec 19094 64 19095
spec 19972 19918 19973
subst 19926 19928 19833 19969 19974
+ 2143 19910
+ 5 19976
+ 6046 19913
+ 17 19978
= 19979 25
= 19978 1
+ 2143 19909
+ 64 19982
+ 6046 19912
+ 6251 19984
= 19985 19475
= 19984 1
+ 2143 19613
+ 19439 19988
+ 6046 19615
+ 19460 19990
= 19991 19482
= 19990 1
+ 2143 19442
+ 19440 19994
+ 6046 19463
+ 19461 19996
= 19997 19489
spec 6097 19442 6098
refl 19995
law 20000
subst 19998 19994 19916 19999 20001
+ 6046 19489
+ 19461 6095
= 20003 20004
+ 6057 8
+ 6057 1
+ 5 20007
= 20006 20008
all 20009
spec 34 2143 2363
spec 20010 19440 20011
spec 20005 19442 20012
subst 19993 19995 19917 20002 20013
refl 19989
law 20015
subst 19992 19988 19917 20014 20016
+ 6046 19482
+ 19460 6095
= 20018 20019
spec 20010 19439 20011
spec 20020 19613 20021
subst 19987 19989 19918 20017 20022
refl 19983
law 20024
subst 19986 19982 19918 20023 20025
+ 6046 19475
+ 6251 6095
= 20027 20028
spec 20010 64 20011
spec 20029 19909 20030
subst 19981 19983 19919 20026 20031
refl 19977
law 20033
subst 19980 19976 19919 20032 20034
+ 19835 1
+ 17 6095
= 20036 20037
spec 18773 2143 18774
spec 20038 19910 20039
subst 19915 19977 19920 20035 20040
subst 19915 19920 19833 19975 20041
* 51 19499
* 19902 19499
+ 20043 20044
* 51 19835
* 19905 19835
+ 20046 20047
= 20048 1
+ 19499 20044
+ 19835 20047
= 20051 20036
= 20047 1
+ 19439 19442
+ 19789 20054
+ 19460 19463
+ 19791 20056
= 20057 1
+ 19440 20054
+ 64 20059
+ 19461 20056
+ 6251 20061
= 20062 19475
+ 19461 19482
+ 19460 19489
= 20064 20065
+ 19545 1
+ 5 20067
= 19548 20068
all 20069
spec 34 19440 2363
spec 20070 19439 20071
spec 20066 19442 20072
refl 20060
law 20074
subst 20063 20059 19909 20073 20075
spec 19794 20054 19795
subst 20058 20060 19910 20076 20077
* 1178 19499
+ 19799 20079
* 5 19835
* 10725 19835
+ 20081 20082
= 20083 1
+ 19789 20079
+ 19791 20082
= 20086 19792
= 20082 1
* 1178 5
* 1178 2143
+ 20089 20090
* 10725 17
* 10725 6046
+ 20092 20093
= 20094 1
+ 19439 20090
+ 19460 20093
= 20097 19482
= 20093 1
* 117 2143
* 1 20100
* 132 6046
* 5 20102
= 20103 59
= 20102 1
* 353 117
* 726 132
= 20107 6395
refl 20106
law 20109
subst 20108 353 2143 6398 20110
= 1 20107
* 726 1
* 132 243
= 20113 20114
spec 12370 17 12371
spec 20115 117 20116
subst 20112 20106 20100 20117 20110
subst 20105 20106 19663 20111 20118
subst 20105 19663 19441 19672 20119
refl 20101
law 20121
subst 20104 20100 19441 20120 20122
spec 12359 2143 12360
subst 20099 20101 19442 20123 20124
refl 20096
law 20126
subst 20098 20090 19442 20125 20127
+ 1 20093
= 20094 20129
= 20092 1
* 1 153
* 5 151
= 20133 59
refl 20132
law 20135
subst 20134 153 6104 15188 20136
spec 12359 5 12360
subst 20131 20132 19439 20137 20138
refl 20091
law 20140
subst 20130 20089 19439 20139 20141
subst 20095 20096 20054 20128 20142
* 10725 25
+ 20092 12357
= 20144 20145
* 6006 8
* 6006 5
* 6006 1
+ 20148 20149
= 20147 20150
all 20151
spec 74 1178 2363
spec 20152 5 20153
spec 20146 2143 20154
subst 20088 20091 20054 20143 20155
refl 20085
law 20157
subst 20087 20079 20054 20156 20158
+ 1 20082
= 20083 20160
refl 20080
law 20162
subst 20161 19799 19789 19804 20163
subst 20084 20085 20055 20159 20164
* 19905 1
+ 59 12357
= 20166 20167
spec 79 1178 18938
spec 20168 19499 20169
subst 20053 20080 20055 20165 20170
subst 20053 20055 19910 20078 20171
refl 20050
law 20173
subst 20052 20044 19910 20172 20174
+ 1 20047
= 20048 20176
= 20046 1
* 51 2143
+ 1007 20179
* 51 6046
+ 10728 20181
= 20182 1
+ 5 20179
+ 17 20181
= 20185 25
spec 56 2143 2363
refl 20184
law 20188
subst 20186 20179 2143 20187 20189
+ 1 20181
= 20182 20191
refl 20180
law 20193
subst 20192 1007 5 10761 20194
subst 20183 20184 19499 20190 20195
* 51 25
+ 10728 55
= 20197 20198
spec 2707 5 2708
spec 20199 2143 20200
subst 20178 20180 19499 20196 20201
refl 20045
law 20203
subst 20177 20043 19499 20202 20204
subst 20049 20050 19911 20175 20205
* 19906 1
+ 55 20166
= 20207 20208
spec 2727 19902 2728
spec 20209 19499 20210
subst 19908 20045 19911 20206 20211
subst 19908 19911 19833 20042 20212
* 19903 450
* 19906 727
= 20215 20207
refl 20214
law 20217
subst 20216 450 19499 19811 20218
* 1 727
= 19436 20220
= 671 1
+ 19902 51
+ 19905 51
= 20224 1
+ 51 1178
+ 1 20226
+ 5 221
= 20228 2598
spec 34 1 2363
spec 33 51 20230
spec 20229 1178 20231
+ 1178 51
+ 1 20233
+ 10725 51
+ 5 20235
= 20236 8
+ 10725 1
+ 1 10725
= 20238 20239
spec 15 1178 2363
spec 20240 51 20241
refl 20234
law 20243
subst 20237 20233 20226 20242 20244
+ 19905 1
+ 5 20238
= 20246 20247
spec 22 1178 18809
spec 20248 51 20249
subst 20225 20234 20227 20245 20250
subst 20225 20227 19903 20232 20251
s 19902
= 1 20224
+ 19902 0
s 20255
+ 19905 0
s 20257
= 20258 198
add0 19902
law 20260
refl 20256
law 20262
subst 20259 20255 19902 20261 20263
addS 19902 0
law 20265
subst 20225 20256 20253 20264 20266
refl 20223
law 20268
subst 20254 20223 20253 20267 20269
= 671 198
= 573 1
* 10070 1
* 10023 5
= 20274 1
+ 55 243
+ 1007 736
= 20277 1
+ 1 243
+ 5 736
= 20280 8
refl 20279
law 20282
subst 20281 243 1178 9391 20283
+ 1 736
= 20277 20285
refl 20276
law 20287
subst 20286 55 1 10583 20288
subst 20278 20279 19902 20284 20289
spec 15343 1 15344
subst 20275 20276 19902 20290 20291
= 573 64
refl 293
law 20294
subst 20293 288 10070 15363 20295
subst 20272 20273 19902 20292 20296
refl 449
law 20298
subst 20271 293 19902 20297 20299
subst 20222 20253 20223 20270 20300
subst 20222 20223 19903 20252 20301
refl 451
law 20303
subst 20221 449 19903 20302 20304
subst 19901 20214 19904 20219 20305
subst 19901 19904 19833 20213 20306
refl 452
law 20308
subst 19900 451 19833 20307 20309
subst 19438 19834 19448 19899 20310
subst 19438 19448 456 19829 20311
gen 20312
gen 20313
gen 20314
gen 20315
mp 461 19435 20316
intro 20317
imp 428 18256
all 20319
imp 20320 89
all 20321
imp 20322 89
imp 209 20323
all 20324
spec 20324 1 2363
spec 97 1 2363
mp 97 20326 20327
intro 20328
imp 292 18256
all 20330
imp 20331 89
all 20332
imp 20333 89
imp 384 20334
imp 20324 20335
all 20336
= 7 0
imp 20338 89
all 20339
imp 20340 89
imp 20341 439
all 20342
imp 20343 89
all 20344
imp 20345 89
imp 102 20346
ind 20324
s 16280
* 20349 1
* 308 0
s 20351
= 20350 20352
imp 20353 89
all 20354
imp 20355 89
imp 20341 20356
all 20357
spec 20344 0 2363
spec 186 1 2363
imp 102 191
imp 1025 20361
spec 8645 0 8646
spec 20362 1 20363
mp 20341 20364 2363
mp 102 20365 5251
mp 185 20360 20366
intro 20367
dne 20368
intro 20369
gen 20370
mp 20358 20359 20371
intro 20372
intro 20373
mp 20347 20348 20374
spec 17493 5 17494
mp 107 20376 17496
mp 384 20377 2363
mp 209 2363 20378
* 17082 17
s 20380
= 18266 20381
imp 20382 89
all 20383
imp 20384 89
imp 7998 20385
all 20386
imp 20387 89
all 20388
imp 20389 89
* 389 5
= 20391 18452
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
all 20396
* 519 5
= 20398 18463
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
all 20403
imp 20404 89
imp 1941 20405
imp 8795 20406
imp 17080 20407
imp 1484 20408
imp 16271 17126
imp 234 20410
all 20411
* 690 5
s 18488
= 20413 20414
imp 20415 89
all 20416
imp 20417 89
imp 20418 89
all 20419
imp 20420 89
imp 384 20421
imp 17203 20422
imp 20412 20423
imp 2793 20424
all 20425
= 59 695
imp 20427 89
all 20428
imp 20429 89
imp 368 20430
imp 234 20431
all 20432
* 1251 5
* 14180 1
s 20435
= 20434 20436
imp 20437 89
all 20438
imp 20439 89
imp 20440 89
all 20441
imp 20442 89
imp 384 20443
imp 380 20444
imp 20433 20445
imp 2848 20446
all 20447
all 20448
spec 405 117 2363
spec 20449 17 20450
spec 20426 17 20451
spec 20409 5 20452
mp 364 20453 2363
mp 376 20454 2363
mp 8791 20455 8837
mp 761 20456 2363
* 958 17
s 20458
= 18619 20459
imp 20460 89
all 20461
imp 20462 89
imp 8014 20463
all 20464
imp 20465 89
all 20466
imp 20467 89
= 7 941
imp 20469 89
all 20470
imp 20471 89
* 17331 1
* 2774 17
s 20474
= 20473 20475
imp 20476 89
all 20477
imp 20478 89
imp 20472 20479
all 20480
imp 20481 89
all 20482
imp 20483 89
* 132 20459
+ 20485 17
* 958 20486
s 20487
= 18619 20488
imp 20489 89
all 20490
imp 20491 89
imp 8014 20492
all 20493
* 17 18452
+ 20495 1
spec 20482 20496 2363
* 1251 1
= 20498 5
imp 20499 89
all 20500
imp 20501 89
s 18694
* 18315 20503
* 117 20503
+ 20505 5
* 17082 20506
s 20507
= 1 20488
* 958 1
s 20510
* 132 20511
+ 20512 1
* 958 20513
s 20514
* 18593 20511
= 20515 20516
* 2774 1
s 20518
* 5 20519
+ 20520 1
* 2774 20521
s 20522
* 2774 5
s 20524
* 20525 20519
= 20523 20526
all 20527
spec 416 17082 2363
spec 20528 117 20529
spec 20517 5 20530
refl 20508
law 20532
subst 20509 20508 20504 20531 20533
imp 4086 89
* 18593 20459
= 18619 20536
imp 20537 89
all 20538
imp 20539 89
* 2774 369
s 20541
= 20498 20542
imp 20543 89
all 20544
imp 20545 89
* 20542 5
= 20498 20547
imp 20548 89
all 20549
imp 20550 89
imp 20546 20551
= 18545 17
imp 20553 89
all 20554
imp 20555 89
= 18545 69
imp 20557 89
all 20558
imp 20559 89
imp 20556 20560
all 20561
* 198 517
s 20563
spec 254 20564 2363
spec 20562 18315 20565
spec 20552 20503 20566
= 20473 20542
imp 20568 89
all 20569
imp 20570 89
imp 2797 20571
spec 20572 1 2363
spec 214 132 18210
spec 257 1 2363
spec 256 132 20575
mp 8014 20576 2363
mp 16529 20574 20577
mp 20535 20578 2363
mp 735 20573 20579
mp 18623 20567 20580
mp 20540 2363 20581
intro 20582
* 2774 117
s 20584
* 20542 20585
= 20473 20586
imp 20587 89
all 20588
imp 20589 89
subst 2289 1 132 2363 3093
* 941 695
s 20592
* 20593 1
= 20594 5
imp 20595 89
all 20596
imp 20597 89
* 20503 18315
= 1 20536
* 18593 1
* 1 18593
= 20601 20602
spec 66 18315 2363
spec 20603 20503 20604
refl 20504
law 20606
subst 20600 20504 20599 20605 20607
* 14150 1
= 20609 20459
imp 20610 89
all 20611
imp 20612 89
= 20594 20585
imp 20614 89
all 20615
imp 20616 89
* 20585 5
= 20594 20618
imp 20619 89
all 20620
imp 20621 89
imp 20617 20622
* 2757 794
s 20624
* 20625 1
= 20626 17
imp 20627 89
all 20628
imp 20629 89
= 20626 69
imp 20631 89
all 20632
imp 20633 89
imp 20630 20634
all 20635
spec 254 14121 2363
spec 20636 20503 20637
spec 20623 18315 20638
* 14121 17
= 20640 20503
spec 20611 17 2363
mp 20641 20642 2363
intro 20643
mp 20613 20639 20644
subst 20598 20599 20504 20608 20645
subst 20590 132 1 20591 20646
mp 20540 2363 20647
intro 20648
mp 20535 20583 20649
intro 20650
dne 20651
subst 20502 20504 20508 20534 20652
intro 20653
gen 20654
mp 20494 20497 20655
intro 20656
mp 20484 2363 20657
intro 20658
gen 20659
mp 20394 2363 20660
intro 20661
dne 20662
mp 20468 2363 20663
intro 20664
gen 20665
mp 20397 20457 20666
intro 20667
dne 20668
mp 20390 2363 20669
intro 20670
gen 20671
mp 20322 20379 20672
intro 20673
dne 20674
intro 20675
intro 20676
gen 20677
mp 20337 20375 20678
mp 20325 20329 20679
intro 20680
intro 20681
gen 20682
gen 20683
mp 448 20318 20684
intro 20685
* 17 15144
+ 20687 5
* 117 20688
s 20689
= 20690 1
* 5 861
* 1 20692
+ 6102 6251
+ 20693 20694
+ 51 20695
s 353
* 20697 15144
= 1 20698
= 20698 1
+ 51 6251
+ 51 6102
* 20701 20702
+ 51 2143
* 20704 15178
= 20705 1
+ 20693 6251
+ 20702 20707
* 5 19441
+ 20709 2143
+ 15178 20710
= 20711 1
+ 6102 20707
+ 51 20713
+ 6104 20710
+ 51 20715
= 20716 221
+ 20709 1
+ 6104 20718
+ 6104 1
+ 20709 20720
= 20719 20721
+ 2141 8
+ 5 15182
= 20723 20724
all 20725
spec 34 6102 2363
spec 20726 20693 20727
spec 20722 6251 20728
refl 20714
law 20730
subst 20717 20713 20695 20729 20731
+ 15178 1
+ 51 20720
= 20733 20734
spec 2600 6102 2601
spec 20735 20707 20736
subst 20712 20714 20696 20732 20737
* 51 20702
* 6251 20702
+ 20739 20740
* 51 15178
* 2143 15178
+ 20742 20743
= 20744 1
+ 20702 20740
+ 15178 20743
= 20747 20733
= 20743 1
+ 6251 20693
+ 2143 1
+ 1 2143
= 20751 20752
spec 15 6251 2363
spec 20753 20693 20754
* 6251 6102
+ 19730 20756
* 2143 51
* 2143 6104
+ 20758 20759
= 20760 1
+ 6251 20756
+ 2143 20759
= 20763 20751
= 20759 1
* 1 861
* 5 20766
* 5 1597
* 17 20768
= 20769 1
* 64 861
spec 19739 861 19740
* 59 861
* 69 1597
* 1 1597
= 20774 20775
= 70 6102
spec 66 5 2363
spec 20777 1 20778
refl 20773
law 20780
subst 20776 59 64 20779 20781
= 1 20774
spec 6256 1 6257
spec 84 861 20784
subst 20783 20773 20767 20785 20781
subst 20770 20773 20771 20782 20786
subst 20770 20771 20693 20772 20787
* 17 6102
* 5 20789
* 117 6104
* 17 20791
= 20792 70
= 20791 1
* 6102 17
spec 6175 17 6176
* 70 17
* 153 117
= 20798 1178
refl 20797
law 20800
subst 20799 70 6102 6151 20801
= 1 20798
spec 6187 17 6193
subst 20803 20797 20789 20804 20801
subst 20794 20797 20795 20802 20805
subst 20794 20795 20766 20796 20806
refl 20790
law 20808
subst 20793 20789 20766 20807 20809
spec 6255 6102 6258
subst 20765 20790 20767 20810 20811
subst 20765 20767 20693 20788 20812
refl 20762
law 20814
subst 20764 20756 20693 20813 20815
+ 1 20759
= 20760 20817
spec 53 6251 2363
refl 20757
law 20820
subst 20818 19730 6251 20819 20821
subst 20761 20762 20750 20816 20822
* 2143 221
+ 20758 6253
= 20824 20825
* 6046 8
* 6046 5
+ 20828 19668
= 20827 20829
all 20830
spec 74 6251 2363
spec 20831 51 20832
spec 20826 6102 20833
subst 20749 20757 20750 20823 20834
subst 20749 20750 20707 20755 20835
refl 20746
law 20837
subst 20748 20740 20707 20836 20838
+ 1 20743
= 20744 20840
= 20742 1
* 51 6102
+ 2686 20843
* 51 6104
+ 2686 20845
= 20846 1
+ 51 20843
+ 51 20845
= 20849 221
spec 56 6102 2363
refl 20848
law 20852
subst 20850 20843 6102 20851 20853
+ 1 20845
= 20846 20855
refl 20844
law 20857
subst 20856 2686 51 2691 20858
subst 20847 20848 20702 20854 20859
spec 2703 6102 2709
subst 20842 20844 20702 20860 20861
refl 20741
law 20863
subst 20841 20739 20702 20862 20864
subst 20745 20746 20708 20839 20865
* 20704 1
+ 55 6253
= 20867 20868
spec 2727 6251 2728
spec 20869 20702 20870
subst 20706 20741 20708 20866 20871
subst 20706 20708 20696 20738 20872
* 20701 407
* 20704 15144
= 20875 20867
= 15144 1
+ 6102 51
+ 1 6104
= 20720 20879
spec 15 6102 2363
spec 20880 51 20881
s 6102
= 1 15181
= 15181 1
+ 6102 0
s 20886
= 15198 198
add0 6102
law 20889
refl 20887
law 20891
subst 20888 20886 6102 20890 20892
addS 6102 0
law 20894
subst 20885 20887 20883 20893 20895
refl 20878
law 20897
subst 20884 20878 20883 20896 20898
= 15144 198
refl 407
law 20901
subst 20900 70 6102 6151 20902
subst 20877 20883 20878 20899 20903
subst 20877 20878 20702 20882 20904
refl 20874
law 20906
subst 20876 407 20702 20905 20907
* 1 15144
= 20698 20909
= 20697 1
+ 6251 51
spec 20753 51 20754
s 6251
+ 2143 51
= 1 20915
= 20915 1
+ 6251 0
s 20918
+ 2143 0
s 20920
= 20921 198
add0 6251
law 20923
refl 20919
law 20925
subst 20922 20918 6251 20924 20926
addS 6251 0
law 20928
subst 20917 20919 20914 20927 20929
refl 20912
law 20931
subst 20916 20912 20914 20930 20932
= 20697 198
refl 412
law 20935
subst 20934 69 6251 6263 20936
subst 20911 20914 20912 20933 20937
subst 20911 20912 20701 20913 20938
refl 413
law 20940
subst 20910 412 20701 20939 20941
subst 20700 20874 20703 20908 20942
subst 20700 20703 20696 20873 20943
subst 20699 413 20696 20944 20941
+ 20695 51
+ 6104 2143
+ 20709 20947
+ 20948 51
= 20949 1
+ 51 20694
+ 20693 20951
+ 20709 221
+ 51 20718
= 20953 20954
* 17 19462
+ 20956 8
+ 20956 1
+ 5 20958
= 20957 20959
all 20960
spec 34 20693 2363
spec 20961 51 20962
spec 20955 20694 20963
+ 20694 51
+ 20693 20965
+ 20947 51
+ 20709 20967
= 20968 20718
= 20967 1
+ 6102 20701
+ 6104 221
= 20972 20734
spec 20726 51 20727
spec 20973 6251 20974
+ 6102 20912
+ 6104 20915
= 20977 20720
refl 20976
law 20979
subst 20978 20912 20701 20913 20980
+ 20947 1
+ 6104 20751
= 20982 20983
+ 2141 5
+ 20985 1
= 20986 20723
all 20987
spec 23 6102 2363
spec 20988 6251 20989
spec 20984 51 20990
subst 20970 20976 20971 20981 20991
subst 20970 20971 20951 20975 20992
refl 20966
law 20994
subst 20969 20965 20951 20993 20995
+ 20948 1
+ 20709 20982
= 20997 20998
+ 20956 5
+ 21000 1
= 21001 20957
all 21002
spec 23 20693 2363
spec 21003 20694 21004
spec 20999 51 21005
subst 20950 20966 20952 20996 21006
subst 20950 20952 20696 20964 21007
s 20695
= 1 20949
+ 20695 0
s 21011
+ 20948 0
s 21013
= 21014 198
add0 20695
law 21016
refl 21012
law 21018
subst 21015 21011 20695 21017 21019
addS 20695 0
law 21021
subst 20950 21012 21009 21020 21022
refl 20946
law 21024
subst 21010 20946 21009 21023 21025
= 20690 198
= 20689 1
* 1 6251
+ 21029 5
+ 1 21030
* 17 21031
* 5 2143
+ 21033 17
+ 5 21034
* 117 21035
= 21036 1
* 17 21030
+ 70 21038
* 117 21034
+ 153 21040
= 21041 1
+ 6102 21038
+ 6104 21040
= 21044 20720
= 21040 1
* 17 21029
+ 21047 69
* 117 21033
+ 21049 353
= 21050 1
+ 20693 69
+ 20709 353
= 21053 20718
refl 21052
law 21055
subst 21054 69 6251 6263 21056
+ 1 353
= 21050 21058
= 21049 1
* 17 6251
* 1 21061
* 5 20100
= 21063 59
= 20100 1
* 6251 17
spec 6255 17 6258
* 69 17
= 20106 1178
refl 21068
law 21070
subst 21069 69 6251 6263 21071
= 1 20106
spec 6270 17 6271
subst 21073 21068 21061 21074 21071
subst 21065 21068 21066 21072 21075
subst 21065 21066 20692 21067 21076
refl 21062
law 21078
subst 21064 21061 20692 21077 21079
* 6102 6251
spec 6175 6251 6176
* 70 6251
* 153 2143
= 21084 19440
refl 21083
law 21086
subst 21085 70 6102 6151 21087
= 1 21084
spec 6187 6251 6193
subst 21089 21083 21047 21090 21087
subst 21060 21083 21081 21088 21091
subst 21060 21081 21062 21082 21092
subst 21060 21062 20693 21080 21093
refl 21048
law 21095
subst 21059 21047 20693 21094 21096
subst 21051 21052 20707 21057 21097
+ 21033 1
* 117 21099
+ 21049 243
= 21100 21101
spec 6208 21029 6209
spec 21102 5 21103
subst 21046 21048 20707 21098 21104
refl 21043
law 21106
subst 21045 21038 20707 21105 21107
+ 1 21040
= 21041 21109
refl 21039
law 21111
subst 21110 70 6102 6151 21112
subst 21042 21043 20713 21108 21113
spec 6208 1 6209
spec 18875 21030 21115
subst 21037 21039 20713 21114 21116
subst 21037 20713 20695 20729 21117
= 20689 243
= 20688 1
+ 21030 1
+ 21034 5
= 21122 1
+ 21029 13
+ 21033 8
+ 5 21099
= 21125 21126
* 17 6046
+ 21128 8
+ 21128 1
+ 5 21130
= 21129 21131
all 21132
spec 34 21029 2363
spec 21133 1 21134
spec 21127 5 21135
+ 21029 8
+ 21033 18
= 21138 21099
refl 21137
law 21140
subst 21139 8 13 9448 21141
+ 21034 1
+ 21033 25
= 21143 21144
+ 21128 5
+ 21146 1
= 21147 21129
all 21148
spec 23 21029 2363
spec 21149 5 21150
spec 21145 1 21151
subst 21123 21137 21124 21142 21152
subst 21123 21124 21031 21136 21153
= 20688 13
= 20687 1
* 5 20702
* 17 15178
= 21158 1
+ 5 21029
spec 7521 21029 7522
* 5 6102
+ 18859 21162
* 17 6104
+ 18862 21164
= 21165 1
+ 5 21162
+ 17 21164
= 21168 25
= 21164 1
* 64 17
spec 19739 17 19740
* 59 17
* 69 117
= 21174 1178
refl 21173
law 21176
subst 21175 59 64 20779 21177
= 1 21174
spec 84 17 20784
subst 21179 21173 21162 21180 21177
subst 21170 21173 21171 21178 21181
subst 21170 21171 21029 21172 21182
refl 21167
law 21184
subst 21169 21162 21029 21183 21185
+ 1 21164
= 21165 21187
refl 21163
law 21189
subst 21188 18859 5 12130 21190
subst 21166 21167 21160 21186 21191
spec 18891 6102 18892
subst 21159 21163 21160 21192 21193
subst 21159 21160 21030 21161 21194
= 20687 70
refl 408
law 21197
subst 21196 407 20702 20905 21198
subst 21156 21157 21030 21195 21199
refl 409
law 21201
subst 21155 408 21030 21200 21202
subst 21120 21121 21031 21154 21203
refl 410
law 21205
subst 21119 409 21031 21204 21206
subst 21028 21032 20695 21118 21207
refl 411
law 21209
subst 21027 410 20695 21208 21210
subst 20691 21009 20946 21026 21211
subst 20691 20946 20696 21008 21212
subst 20691 20696 413 20945 21213
gen 21214
gen 21215
gen 21216
mp 417 20686 21217
intro 21218
* 13503 5
* 14121 1
s 21221
= 21220 21222
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
= 58 369
imp 21230 89
all 21231
spec 17079 198 2363
spec 225 1 2363
mp 225 21233 21234
= 118 132
imp 21236 89
all 21237
imp 21238 89
spec 8641 117 8647
subst 10394 7 17 2363 10464
mp 10391 10392 21241
intro 21242
mp 428 21240 21243
mp 21239 21244 2363
mp 1941 21235 21245
* 17225 5
s 20609
= 21247 21248
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
* 13503 1
* 13502 13502
* 13502 21257
s 21258
= 21256 21259
imp 21260 89
all 21261
= 221 13502
imp 21263 89
all 21264
imp 21265 89
spec 351 385 2363
= 221 573
imp 21268 89
all 21269
imp 21270 89
imp 234 21271
imp 16221 21272
spec 241 173 2363
spec 21273 369 21274
mp 16217 21275 18430
mp 2793 21276 2363
mp 21266 21267 21277
* 568 695
s 21279
* 21280 5
s 20594
= 21281 21282
imp 21283 89
all 21284
imp 21285 89
imp 21286 89
all 21287
imp 21288 89
* 566 17224
* 15107 21290
+ 21291 5
* 17225 21292
= 21293 21248
imp 21294 89
all 21295
imp 21296 89
* 288 13502
* 7999 21298
+ 21299 1
spec 21287 21300 2363
* 13503 21300
* 14121 21299
s 21303
= 21302 21304
spec 21295 21299 2363
= 21293 1
* 13503 21299
+ 21308 21256
* 17225 21291
+ 21310 21247
= 21311 1
+ 21308 21259
* 17224 17224
* 17224 21314
s 21315
+ 21310 21316
= 21317 1
* 518 21299
s 21319
+ 21308 21320
* 14034 21291
s 21322
+ 21310 21323
= 21324 1
+ 13503 518
* 21326 21299
s 21327
+ 17225 14034
* 21329 21291
s 21330
* 1 21291
s 21332
= 21331 21333
= 1 14150
= 14150 1
+ 288 173
* 21337 517
s 21338
+ 566 288
* 21340 524
s 21341
= 21342 1
+ 13502 518
s 21344
= 1 21329
+ 17225 1
+ 17224 1
s 21348
= 21347 21349
spec 11 13502 2363
spec 21350 518 21351
refl 21326
law 21353
subst 21346 21326 21345 21352 21354
= 21342 198
* 21340 1
+ 576 293
= 21357 21358
+ 568 5
* 21360 1
+ 17711 59
= 21361 21362
all 21363
spec 80 288 2363
spec 21364 173 21365
spec 21359 517 21366
refl 21339
law 21368
subst 21356 21338 21344 21367 21369
subst 21343 21345 21326 21355 21370
s 8135
= 14150 21372
+ 288 17
s 21374
= 1 21340
addS 288 17
law 21377
refl 21337
law 21379
subst 21376 21337 21375 21378 21380
= 568 198
+ 566 117
= 1 21383
refl 21374
law 21385
subst 21384 21374 132 2363 21386
refl 566
law 21388
subst 21382 132 21374 21387 21389
subst 19024 21375 21337 21381 21390
refl 14121
law 21392
subst 21373 566 21337 21391 21393
subst 21336 21339 21326 21371 21394
subst 21335 14121 21326 21395 21393
refl 21328
law 21397
subst 21334 21326 14121 21396 21398
+ 21308 21319
s 21400
+ 21310 21322
s 21402
= 21403 198
= 1 21330
* 21329 1
* 17225 1
* 14034 1
+ 21407 21408
= 21406 21409
+ 21280 5
* 21411 1
* 21280 1
+ 21413 59
= 21412 21414
all 21415
spec 80 13503 2363
spec 21416 518 21417
spec 21410 21299 21418
refl 21327
law 21420
subst 21405 21327 21400 21419 21421
refl 21401
law 21423
subst 21404 21400 21327 21422 21424
addS 21308 21319
law 21426
subst 21325 21401 21328 21425 21427
subst 21325 21328 21304 21399 21428
+ 21310 198
= 21317 21430
= 1 21322
= 21322 1
* 173 7999
* 517 21298
* 21434 21435
* 524 21290
* 1 21437
= 21438 21315
* 288 15107
= 1 21440
= 21440 1
* 288 16292
* 288 17
* 566 21444
= 21445 576
refl 21443
law 21447
subst 21446 16292 517 2363 21448
+ 21033 6104
+ 6251 21450
+ 5 21451
= 1 21445
= 21445 1
+ 5 6251
* 10070 21455
* 10023 19443
= 21457 1
+ 21455 21450
+ 19443 1
+ 17 20751
= 21460 21461
spec 18773 6251 18774
spec 21462 21450 21463
* 51 21455
* 117 21455
+ 21465 21466
* 51 19443
* 132 19443
+ 21468 21469
= 21470 1
+ 21455 21466
+ 19443 21469
= 21473 21460
= 21469 1
+ 6104 21033
spec 15184 21033 15185
* 117 6251
+ 153 21478
* 132 2143
+ 151 21480
= 21481 1
+ 6104 21478
+ 2141 21480
= 21484 15182
= 21480 1
* 5 353
* 17 726
= 21488 70
refl 21487
law 21490
subst 21489 353 2143 6398 21491
* 6104 17
* 2141 1
* 17 1833
= 21494 21495
spec 6256 117 6257
spec 21496 17 21497
* 153 17
* 151 117
= 21500 1178
refl 21499
law 21502
subst 21501 153 6104 15188 21503
= 1 21500
* 151 1
* 132 70
= 21506 21507
spec 12370 5 12371
spec 21508 17 21509
subst 21505 21499 21478 21510 21503
subst 21486 21499 21493 21504 21511
subst 21486 21493 21487 21498 21512
subst 21486 21487 21033 21492 21513
refl 21483
law 21515
subst 21485 21478 21033 21514 21516
+ 1 21480
= 21481 21518
refl 21479
law 21520
subst 21519 153 6104 15188 21521
subst 21482 21483 21476 21517 21522
* 132 25
+ 151 1833
= 21524 21525
* 369 8
+ 1807 1729
= 21527 21528
all 21529
spec 74 117 2363
spec 21530 5 21531
spec 21526 6251 21532
subst 21475 21479 21476 21523 21533
subst 21475 21476 21450 21477 21534
refl 21472
law 21536
subst 21474 21466 21450 21535 21537
+ 1 21469
= 21470 21539
= 21468 1
* 51 6251
+ 1007 21542
+ 10728 20179
= 21544 1
+ 5 21542
+ 17 20179
= 21547 25
spec 56 6251 2363
refl 21546
law 21550
subst 21548 21542 6251 21549 21551
+ 1 20179
= 21544 21553
refl 21543
law 21555
subst 21554 1007 5 10761 21556
subst 21545 21546 21455 21552 21557
spec 20199 6251 20200
subst 21541 21543 21455 21558 21559
refl 21467
law 21561
subst 21540 21465 21455 21560 21562
subst 21471 21472 21459 21538 21563
spec 15343 21455 15344
subst 21458 21467 21459 21564 21565
subst 21458 21459 21452 21464 21566
* 10070 16292
* 10023 21444
= 21569 15341
= 21444 1
* 10419 5
* 10070 17
= 21573 1
+ 1007 69
+ 10728 353
= 21576 1
+ 5 69
+ 17 353
= 21579 25
refl 21578
law 21581
subst 21580 69 6251 6263 21582
= 21576 21058
refl 21575
law 21585
subst 21584 1007 5 10761 21586
subst 21577 21578 21455 21583 21587
= 20273 20276
spec 2727 17 2728
spec 21589 5 21590
subst 21574 21575 21455 21588 21591
= 21444 6102
refl 16292
law 21594
subst 21593 173 10419 12450 21595
subst 21571 21572 21455 21592 21596
refl 21568
law 21598
subst 21570 16292 21455 21597 21599
* 1 21444
= 21445 21601
subst 21602 288 10070 15363 21448
subst 21454 21568 21456 21600 21603
subst 21454 21456 21452 21567 21604
subst 21453 21443 21452 21605 21448
* 10419 15320
+ 17 2141
* 10070 21608
= 21609 1
+ 6251 21033
+ 15320 21611
+ 2143 21128
+ 21608 21613
= 21614 1
+ 6104 21611
+ 5 21616
+ 2141 21613
+ 17 21618
= 21619 25
= 21618 1
+ 6251 21476
+ 2141 21128
+ 2143 21623
= 21624 20751
refl 21622
law 21626
subst 21625 21476 21450 21477 21627
+ 2141 20751
+ 2143 15182
= 21629 21630
+ 1286 8
+ 5 6302
= 21632 21633
all 21634
spec 34 6104 2363
spec 21635 6251 21636
spec 21631 21033 21637
subst 21621 21622 21451 21628 21638
refl 21617
law 21640
subst 21620 21616 21451 21639 21641
+ 21608 1
+ 17 15182
= 21643 21644
spec 18773 6104 18774
spec 21645 21611 21646
subst 21615 21617 21452 21642 21647
* 51 15320
* 17 15320
+ 21649 21650
* 51 21608
* 117 21608
+ 21652 21653
= 21654 1
+ 15320 21650
+ 21608 21653
= 21657 21643
= 21653 1
+ 69 21164
* 117 2141
+ 353 21661
= 21662 1
+ 6251 21164
+ 2143 21661
= 21665 20751
= 21661 1
* 6251 117
spec 6255 117 6258
* 353 132
= 21670 6395
refl 21174
law 21672
subst 21671 69 6251 6263 21673
= 1 21670
spec 6270 117 6271
subst 21675 21174 21164 21676 21673
subst 21667 21174 21668 21674 21677
subst 21667 21668 21033 21669 21678
refl 21664
law 21680
subst 21666 21164 21033 21679 21681
+ 1 21661
= 21662 21683
refl 21660
law 21685
subst 21684 69 6251 6263 21686
subst 21663 21664 21611 21682 21687
* 117 25
+ 353 243
= 21689 21690
spec 6208 5 6209
spec 21691 6104 21692
subst 21659 21660 21611 21688 21693
refl 21656
law 21695
subst 21658 21650 21611 21694 21696
+ 1 21653
= 21654 21698
= 21652 1
+ 1007 20845
* 51 2141
+ 10728 21702
= 21703 1
+ 5 20845
+ 17 21702
= 21706 25
spec 56 6104 2363
refl 21705
law 21709
subst 21707 20845 6104 21708 21710
+ 1 21702
= 21703 21712
refl 21701
law 21714
subst 21713 1007 5 10761 21715
subst 21704 21705 15320 21711 21716
spec 20199 6104 20200
subst 21700 21701 15320 21717 21718
refl 21651
law 21720
subst 21699 21649 15320 21719 21721
subst 21655 21656 21612 21697 21722
spec 21589 15320 21590
subst 21610 21651 21612 21723 21724
subst 21610 21612 21452 21648 21725
* 10419 7999
* 10070 15107
= 21728 20273
refl 21727
law 21730
subst 21729 7999 15320 15367 21731
* 1 15107
= 21440 21733
refl 21434
law 21735
subst 21734 173 10419 12450 21736
subst 21442 21727 21607 21732 21737
subst 21442 21607 21452 21726 21738
subst 21442 21452 21443 21606 21739
subst 21442 21443 13502 21449 21740
subst 21441 21434 13502 21741 21736
* 17224 1
= 21743 21315
= 1 21437
= 21437 1
* 517 288
* 21747 13502
* 524 566
* 21749 17224
* 1 17224
= 21750 21751
= 2853 8135
spec 66 517 2363
spec 21753 288 21754
refl 21748
law 21756
subst 21752 21747 13502 21755 21757
= 1 21750
* 21749 1
* 524 576
= 21760 21761
* 5543 1
* 695 59
= 21763 21764
all 21765
spec 86 517 2363
spec 21766 288 21767
spec 21762 13502 21768
subst 21759 21748 21435 21769 21757
subst 21746 21748 21257 21758 21770
refl 21435
law 21772
subst 21745 21435 21257 21771 21773
refl 21258
law 21775
subst 21744 21257 21435 21774 21776
subst 21439 13502 21434 21742 21777
* 15107 1
* 14034 21779
* 21440 2853
= 21780 21781
* 14080 59
* 573 859
= 21783 21784
all 21785
* 14582 59
* 1151 70
= 21787 21788
all 21789
all 21790
spec 359 173 2363
spec 21791 517 21792
spec 21786 7999 21793
spec 21782 21298 21794
subst 21433 21436 21258 21778 21795
refl 21319
law 21797
subst 21432 21319 21258 21796 21798
refl 21313
law 21800
subst 21431 21258 21319 21799 21801
subst 21318 21321 21304 21429 21802
+ 21310 1
= 21311 21804
refl 21309
law 21806
subst 21805 21256 21259 2363 21807
subst 21312 21313 21304 21803 21808
+ 21291 1
* 17225 21810
+ 21310 21407
= 21811 21812
* 21280 8
+ 21281 21413
= 21814 21815
all 21816
spec 74 13503 2363
spec 21817 21299 21818
spec 21813 1 21819
subst 21307 21309 21304 21809 21820
mp 21305 21306 21821
intro 21822
mp 21297 21301 21823
intro 21824
mp 21289 2363 21825
intro 21826
gen 21827
mp 21262 21278 21828
intro 21829
dne 21830
mp 21255 2363 21831
intro 21832
gen 21833
mp 21232 21246 21834
intro 21835
dne 21836
mp 21229 2363 21837
intro 21838
gen 21839
mp 383 2363 21840
intro 21841
dne 21842
intro 21843
intro 21844
intro 21845
intro 21846
gen 21847
gen 21848
gen 21849
gen 21850
mp 406 21219 21851
intro 21852
* 726 69
= 21854 1
* 117 83
* 117 69
* 132 21857
= 21858 1
* 117 19738
* 151 153
= 1 21861
spec 21508 70 21509
refl 355
law 21864
subst 21862 355 21860 21863 21865
= 21858 1833
= 21857 1
* 17 153
= 1 21869
= 21869 1
= 21869 70
refl 19738
law 21873
subst 21872 70 6102 6151 21874
subst 21871 21162 21029 21183 21875
subst 21870 19738 21029 21876 21874
* 17 64
= 21478 1
* 1 69
= 21487 59
refl 21880
law 21882
subst 21881 69 6251 6263 21883
* 6102 5
spec 6175 5 6176
* 70 5
= 21499 6102
refl 21887
law 21889
subst 21888 70 6102 6151 21890
= 1 21499
spec 6187 5 6193
subst 21892 21887 21878 21893 21890
subst 21879 21887 21885 21891 21894
subst 21879 21885 21880 21886 21895
subst 21879 21880 21029 21884 21896
= 21857 243
refl 83
law 21899
subst 21898 59 64 20779 21900
subst 21868 21878 21029 21897 21901
subst 21868 21029 19738 21877 21902
refl 21856
law 21904
subst 21867 83 19738 21903 21905
subst 21859 21860 355 21866 21906
spec 20115 59 20116
subst 21855 21856 355 21907 21908
gen 21909
gen 21910
gen 21911
gen 21912
mp 360 21853 21913
intro 21914
* 17 861
s 21916
= 7982 21917
imp 21918 89
all 21919
imp 21920 89
s 59
* 6 21922
= 21923 346
spec 21919 21922 2363
s 64
* 198 21926
* 1 15769
s 21928
= 21927 21929
* 6 5
s 21931
* 13713 21932
= 21933 1
+ 15769 21928
+ 15769 21935
+ 15769 21936
+ 1 21937
+ 1 21938
+ 1 21939
+ 51 21940
+ 51 21941
* 198 198
* 198 21943
s 21944
* 6 6
* 6 21946
s 21947
= 1 21948
= 21948 1
+ 21941 51
+ 344 345
+ 344 21952
+ 344 21953
+ 5 21954
+ 5 21955
+ 5 21956
+ 51 21957
+ 21958 51
= 21959 1
+ 21940 51
+ 51 21961
+ 21957 51
+ 51 21963
= 21964 221
= 21963 1
+ 51 21939
+ 1 21967
spec 20229 21939 20231
+ 21939 51
+ 1 21970
+ 21956 51
+ 5 21972
= 21973 8
= 21972 1
+ 51 21938
+ 1 21976
spec 20229 21938 20231
+ 21938 51
+ 1 21979
+ 21955 51
+ 5 21981
= 21982 8
= 21981 1
+ 51 21937
+ 1 21985
spec 20229 21937 20231
+ 21937 51
+ 1 21988
+ 21954 51
+ 5 21990
= 21991 8
= 21990 1
+ 51 21936
+ 15769 21994
+ 344 221
+ 344 1
+ 51 21997
= 21996 21998
+ 861 8
+ 5 2268
= 22000 22001
all 22002
spec 34 15769 2363
spec 22003 51 22004
spec 21999 21936 22005
+ 21936 51
+ 15769 22007
+ 21953 51
+ 344 22009
= 22010 21997
= 22009 1
+ 51 21935
+ 15769 22013
spec 21999 21935 22005
+ 21935 51
+ 15769 22016
+ 21952 51
+ 344 22018
= 22019 21997
= 22018 1
+ 51 21928
+ 15769 22022
spec 21999 21928 22005
+ 21928 51
+ 15769 22025
+ 345 51
+ 344 22027
= 22028 21997
+ 345 1
+ 1 345
= 22030 22031
spec 15 21928 2363
spec 22032 51 22033
refl 22026
law 22035
subst 22029 22025 22022 22034 22036
+ 21952 1
+ 344 22030
= 22038 22039
+ 861 5
+ 22041 1
= 22042 22000
all 22043
spec 23 15769 2363
spec 22044 21928 22045
spec 22040 51 22046
subst 22021 22026 22023 22037 22047
subst 22021 22023 22013 22024 22048
refl 22017
law 22050
subst 22020 22016 22013 22049 22051
+ 21953 1
+ 344 22038
= 22053 22054
spec 22044 21935 22045
spec 22055 51 22056
subst 22012 22017 22014 22052 22057
subst 22012 22014 21994 22015 22058
refl 22008
law 22060
subst 22011 22007 21994 22059 22061
+ 21954 1
+ 344 22053
= 22063 22064
spec 22044 21936 22045
spec 22065 51 22066
subst 21993 22008 21995 22062 22067
subst 21993 21995 21985 22006 22068
refl 21989
law 22070
subst 21992 21988 21985 22069 22071
+ 21955 1
+ 5 22063
= 22073 22074
spec 22 21937 18809
spec 22075 51 22076
subst 21984 21989 21986 22072 22077
subst 21984 21986 21976 21987 22078
refl 21980
law 22080
subst 21983 21979 21976 22079 22081
+ 21956 1
+ 5 22073
= 22083 22084
spec 22 21938 18809
spec 22085 51 22086
subst 21975 21980 21977 22082 22087
subst 21975 21977 21967 21978 22088
refl 21971
law 22090
subst 21974 21970 21967 22089 22091
+ 21957 1
+ 5 22083
= 22093 22094
spec 22 21939 18809
spec 22095 51 22096
subst 21966 21971 21968 22092 22097
subst 21966 21968 21941 21969 22098
refl 21962
law 22100
subst 21965 21961 21941 22099 22101
+ 21958 1
+ 51 22093
= 22103 22104
spec 2600 21940 2601
spec 22105 51 22106
subst 21960 21962 21942 22102 22107
s 21941
= 1 21959
+ 21941 0
s 22111
+ 21958 0
s 22113
= 22114 198
add0 21941
law 22116
refl 22112
law 22118
subst 22115 22111 21941 22117 22119
addS 21941 0
law 22121
subst 21960 22112 22109 22120 22122
refl 21951
law 22124
subst 22110 21951 22109 22123 22125
= 21948 198
= 21947 1
+ 1 15769
+ 1 22129
+ 51 22130
* 221 22131
+ 5 344
+ 5 22133
+ 51 22134
* 2596 22135
= 22136 1
+ 1 21936
+ 22131 22138
+ 5 21953
+ 22135 22140
= 22141 1
+ 22130 22138
+ 51 22143
+ 22134 22140
+ 51 22145
= 22146 221
= 22145 1
+ 22129 22138
+ 1 22149
+ 22133 22140
+ 5 22151
= 22152 8
= 22151 1
+ 15769 22138
+ 1 22155
+ 344 22140
+ 5 22157
= 22158 8
+ 344 8
+ 5 21997
= 22160 22161
spec 22003 1 22004
spec 22162 21936 22163
refl 22156
law 22165
subst 22159 22155 21938 22164 22166
+ 22133 1
= 22168 22161
spec 22 15769 18809
spec 22169 22138 22170
subst 22154 22156 21939 22167 22171
refl 22150
law 22173
subst 22153 22149 21939 22172 22174
+ 22134 1
+ 5 22168
= 22176 22177
spec 22 22129 18809
spec 22178 22138 22179
subst 22148 22150 21940 22175 22180
refl 22144
law 22182
subst 22147 22143 21940 22181 22183
+ 22135 1
+ 51 22176
= 22185 22186
spec 2600 22130 2601
spec 22187 22138 22188
subst 22142 22144 21941 22184 22189
* 51 22131
* 1 22131
+ 22191 22192
* 51 22135
* 5 22135
+ 22194 22195
= 22196 1
+ 22131 22192
+ 22135 22195
= 22199 22185
= 22195 1
* 1 22130
+ 52 22202
* 5 22134
+ 18859 22204
= 22205 1
+ 1 22202
+ 5 22204
= 22208 8
= 22204 1
* 1 22129
+ 15769 22211
* 5 22133
+ 344 22213
= 22214 21997
* 5 8
+ 344 59
= 22216 22217
spec 73 1 18912
spec 22218 15769 22219
refl 22212
law 22221
subst 22215 22211 21935 22220 22222
spec 22218 22129 22219
subst 22210 22212 21936 22223 22224
refl 22207
law 22226
subst 22209 22202 21936 22225 22227
+ 1 22204
= 22205 22229
refl 22203
law 22231
subst 22230 52 1 18920 22232
subst 22206 22207 22138 22228 22233
spec 18927 22130 18928
subst 22201 22203 22138 22234 22235
refl 22198
law 22237
subst 22200 22192 22138 22236 22238
+ 1 22195
= 22196 22240
= 22194 1
* 51 22130
+ 2686 22243
* 51 22134
+ 2686 22245
= 22246 1
+ 51 22243
+ 51 22245
= 22249 221
= 22245 1
* 51 22129
+ 55 22252
* 51 22133
+ 1007 22254
= 22255 1
+ 1 22252
+ 5 22254
= 22258 8
= 22254 1
* 51 15769
+ 55 22261
* 51 344
+ 1007 22263
= 22264 1
+ 1 22261
+ 5 22263
= 22267 8
spec 56 15769 2363
refl 22266
law 22270
subst 22268 22261 15769 22269 22271
+ 1 22263
= 22264 22273
refl 22262
law 22275
subst 22274 55 1 10583 22276
subst 22265 22266 22129 22272 22277
spec 2707 1 2708
spec 2706 15769 22279
subst 22260 22262 22129 22278 22280
refl 22257
law 22282
subst 22259 22252 22129 22281 22283
+ 1 22254
= 22255 22285
refl 22253
law 22287
subst 22286 55 1 10583 22288
subst 22256 22257 22130 22284 22289
spec 2706 22129 22279
subst 22251 22253 22130 22290 22291
refl 22248
law 22293
subst 22250 22243 22130 22292 22294
+ 1 22245
= 22246 22296
refl 22244
law 22298
subst 22297 2686 51 2691 22299
subst 22247 22248 22131 22295 22300
spec 2703 22130 2709
subst 22242 22244 22131 22301 22302
refl 22193
law 22304
subst 22241 22191 22131 22303 22305
subst 22197 22198 22139 22239 22306
spec 2727 1 2728
spec 2726 22131 22308
subst 22137 22193 22139 22307 22309
subst 22137 22139 21941 22190 22310
* 221 21943
* 2596 21946
= 22313 2724
= 21946 1
* 221 221
* 2596 2596
= 22317 1
+ 221 22129
spec 2599 22129 10457
* 1 221
+ 2701 22321
* 51 2596
* 5 2596
+ 22323 22324
= 22325 1
+ 221 22321
+ 2596 22324
= 22328 2597
= 22324 1
+ 52 15769
+ 18859 344
+ 1 344
= 22332 22333
refl 22331
law 22335
subst 22334 52 1 18920 22336
spec 18927 1 18928
subst 22330 22331 22129 22337 22338
refl 22327
law 22340
subst 22329 22321 22129 22339 22341
+ 1 22324
= 22325 22343
= 22323 1
+ 2686 1007
= 22346 1
+ 51 55
+ 51 1007
= 22349 221
refl 22348
law 22351
subst 22350 55 1 10583 22352
+ 1 1007
= 22346 22354
refl 2702
law 22356
subst 22355 2686 51 2691 22357
subst 22347 22348 221 22353 22358
spec 2703 1 2709
subst 22345 2702 221 22359 22360
refl 22322
law 22362
subst 22344 2701 221 22361 22363
subst 22326 22327 22319 22342 22364
spec 2726 221 22308
subst 22318 22322 22319 22365 22366
subst 22318 22319 22131 22320 22367
* 221 198
* 2596 6
= 22370 2724
refl 22369
law 22372
subst 22371 198 221 10240 22373
* 1 6
= 21946 22375
refl 21943
law 22377
subst 22376 198 221 10240 22378
subst 22315 22369 22316 22374 22379
subst 22315 22316 22131 22368 22380
refl 22312
law 22382
subst 22314 21943 22131 22381 22383
* 1 21946
= 21947 22385
refl 21944
law 22387
subst 22386 198 221 10240 22388
subst 22128 22312 22132 22384 22389
subst 22128 22132 21941 22311 22390
refl 21945
law 22392
subst 22127 21944 21941 22391 22393
subst 21950 22109 21951 22126 22394
subst 21950 21951 21942 22108 22395
subst 21949 21945 21942 22396 22393
+ 51 22129
* 2594 22398
+ 51 2596
+ 51 22133
* 22400 22401
= 22402 1
+ 1 22138
+ 51 22404
+ 22398 22405
+ 5 22140
+ 51 22407
+ 22401 22408
= 22409 1
+ 22129 22405
+ 51 22411
+ 22133 22408
+ 51 22413
= 22414 221
= 22413 1
+ 15769 22405
+ 1 22417
+ 344 22408
+ 5 22419
= 22420 8
= 22419 1
+ 15769 22404
+ 51 22423
+ 344 22407
+ 51 22425
= 22426 221
= 22425 1
spec 22162 22138 22163
subst 22428 22156 21939 22167 22429
refl 22424
law 22431
subst 22427 22423 21939 22430 22432
spec 21999 22404 22005
subst 22422 22424 21967 22433 22434
refl 22418
law 22436
subst 22421 22417 21967 22435 22437
spec 22169 22405 22170
subst 22416 22418 21968 22438 22439
subst 22416 21968 21941 21969 22440
refl 22412
law 22442
subst 22415 22411 21941 22441 22443
+ 22401 1
+ 51 22168
= 22445 22446
spec 2600 22129 2601
spec 22447 22405 22448
subst 22410 22412 21942 22444 22449
* 51 22398
* 221 22398
+ 22451 22452
* 51 22401
* 2596 22401
+ 22454 22455
= 22456 1
+ 22398 22452
+ 22401 22455
= 22459 22445
= 22455 1
+ 1 21935
+ 22398 22462
+ 5 21952
+ 22401 22464
= 22465 1
+ 22129 22462
+ 51 22467
+ 22133 22464
+ 51 22469
= 22470 221
= 22469 1
+ 15769 22462
+ 1 22473
+ 344 22464
+ 5 22475
= 22476 8
spec 22162 21935 22163
refl 22474
law 22479
subst 22477 22473 22138 22478 22480
spec 22169 22462 22170
subst 22472 22474 22404 22481 22482
refl 22468
law 22484
subst 22471 22467 22404 22483 22485
spec 22447 22462 22448
subst 22466 22468 22405 22486 22487
* 1 22398
+ 22451 22489
* 5 22401
+ 22454 22491
= 22492 1
+ 22398 22489
+ 22401 22491
= 22495 22445
= 22491 1
+ 52 22211
+ 18859 22213
= 22499 1
+ 1 22211
+ 5 22213
= 22502 8
refl 22501
law 22504
subst 22503 22211 21935 22220 22505
+ 1 22213
= 22499 22507
refl 22498
law 22509
subst 22508 52 1 18920 22510
subst 22500 22501 22462 22506 22511
spec 18927 22129 18928
subst 22497 22498 22462 22512 22513
refl 22494
law 22515
subst 22496 22489 22462 22514 22516
+ 1 22491
= 22492 22518
= 22454 1
+ 2686 22252
+ 2686 22254
= 22522 1
+ 51 22252
+ 51 22254
= 22525 221
refl 22524
law 22527
subst 22526 22252 22129 22281 22528
= 22522 22285
refl 22521
law 22531
subst 22530 2686 51 2691 22532
subst 22523 22524 22398 22529 22533
spec 2703 22129 2709
subst 22520 22521 22398 22534 22535
refl 22490
law 22537
subst 22519 22451 22398 22536 22538
subst 22493 22494 22463 22517 22539
spec 2726 22398 22308
subst 22461 22490 22463 22540 22541
subst 22461 22463 22405 22488 22542
refl 22458
law 22544
subst 22460 22452 22405 22543 22545
+ 1 22455
= 22456 22547
refl 22453
law 22549
subst 22548 22451 22398 22536 22550
subst 22457 22458 22406 22546 22551
* 22400 1
+ 55 2724
= 22553 22554
spec 2727 221 2728
spec 22555 22398 22556
subst 22403 22453 22406 22552 22557
subst 22403 22406 21942 22450 22558
* 198 1
s 22560
* 2594 22561
* 22400 21932
= 22563 22553
= 21932 1
+ 22129 51
+ 22133 51
= 22567 1
+ 51 15769
+ 1 22569
spec 20229 15769 20231
+ 15769 51
+ 1 22572
+ 344 51
+ 5 22574
= 22575 8
= 21997 22333
spec 15 15769 2363
spec 22577 51 22578
refl 22573
law 22580
subst 22576 22572 22569 22579 22581
spec 22169 51 22170
subst 22568 22573 22570 22582 22583
subst 22568 22570 22398 22571 22584
s 22129
= 1 22567
+ 22129 0
s 22588
+ 22133 0
s 22590
= 22591 198
add0 22129
law 22593
refl 22589
law 22595
subst 22592 22588 22129 22594 22596
addS 22129 0
law 22598
subst 22568 22589 22586 22597 22599
refl 22566
law 22601
subst 22587 22566 22586 22600 22602
= 21932 198
= 21931 1
* 221 1
* 2596 5
= 22607 1
+ 55 15769
+ 1007 344
= 22610 22333
refl 22609
law 22612
subst 22611 55 1 10583 22613
spec 2726 1 22308
subst 22608 22609 22129 22614 22615
= 21931 64
refl 22560
law 22618
subst 22617 198 221 10240 22619
subst 22605 22606 22129 22616 22620
refl 22561
law 22622
subst 22604 22560 22129 22621 22623
subst 22565 22586 22566 22603 22624
subst 22565 22566 22398 22585 22625
refl 22562
law 22627
subst 22564 22561 22398 22626 22628
* 1 21932
= 21933 22630
s 198
= 13713 1
+ 221 51
+ 2596 51
= 22635 1
+ 51 10219
+ 51 10222
= 22638 221
refl 22637
law 22640
subst 22639 10219 221 10221 22641
spec 2599 51 10457
subst 22636 22637 2594 22642 22643
s 221
= 1 22635
+ 221 0
s 22647
+ 2596 0
s 22649
= 22650 198
add0 221
law 22652
refl 22648
law 22654
subst 22651 22647 221 22653 22655
addS 221 0
law 22657
subst 22636 22648 22645 22656 22658
refl 22634
law 22660
subst 22646 22634 22645 22659 22661
= 13713 198
refl 22632
law 22664
subst 22663 198 221 10240 22665
subst 22633 22645 22634 22662 22666
subst 22633 22634 2594 22644 22667
* 22632 22561
refl 22669
law 22670
subst 22631 22632 2594 22668 22671
subst 21934 22562 22399 22629 22672
subst 21934 22399 21942 22559 22673
subst 21934 21942 21945 22397 22674
subst 21930 198 5 7977 22675
mp 21924 21925 22676
intro 22677
mp 21921 2363 22678
intro 22679
gen 22680
mp 201 7970 22681
intro 22682
dne 22683
intro 22684
gen 22685
mp 352 21915 22686
intro 22687
spec 203 1 2363
mp 197 22689 5359
intro 22690
gen 22691
mp 343 22688 22692
intro 22693
imp 321 89
all 22695
= 17514 17
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 621 22701
imp 22702 89
imp 22703 89
all 22704
imp 22705 89
* 198 5
spec 305 22707 2363
spec 22706 17 22708
imp 629 89
all 22710
imp 22711 89
spec 22710 1 2363
imp 17521 629
* 386 1
+ 22715 5
= 22716 517
imp 22717 89
all 22718
imp 22719 89
imp 22720 89
imp 13217 22721
imp 22722 89
imp 22723 13226
all 22724
= 314 524
imp 22726 89
all 22727
imp 22728 89
imp 22729 89
imp 312 22730
imp 22731 89
= 524 323
imp 22733 89
all 22734
imp 22735 89
imp 22736 89
imp 312 22737
imp 22738 89
imp 22732 22739
all 22740
all 22741
spec 334 117 2363
spec 22742 17 22743
spec 22725 5 22744
spec 22714 1 22745
mp 321 22746 2363
mp 330 22713 22747
intro 22748
mp 22712 2363 22749
intro 22750
gen 22751
mp 22696 22709 22752
intro 22753
dne 22754
gen 22755
gen 22756
gen 22757
mp 341 22694 22758
intro 22759
mp 320 2363 17660
intro 22761
dne 22762
mp 312 2363 22763
mp 318 2363 2363
intro 22765
intro 22766
mp 320 2363 22767
intro 22768
dne 22769
spec 469 1 2363
= 1 17673
subst 22772 314 132 2363 17681
subst 3095 314 323 17682 22773
mp 324 22771 22774
intro 22775
mp 471 2363 22776
intro 22777
gen 22778
mp 317 22770 22779
intro 22780
dne 22781
mp 327 22764 22782
intro 22783
intro 22784
gen 22785
gen 22786
gen 22787
gen 22788
mp 335 22760 22789
intro 22790
= 294 173
imp 22792 89
all 22793
imp 22794 89
imp 22795 89
imp 292 22796
imp 22797 89
imp 22798 89
all 22799
imp 22800 89
imp 304 22801
all 22802
= 7983 0
imp 22804 89
all 22805
imp 22806 89
imp 22807 89
imp 7981 22808
imp 22809 89
imp 22810 89
all 22811
imp 22812 89
ind 304
+ 58 0
= 22815 0
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 225 22820
imp 22821 89
spec 22811 0 2363
mp 225 2363 21234
* 198 0
+ 22825 0
= 22826 0
spec 22817 0 2363
* 6 0
+ 22829 0
= 22830 1
mul0 198
law 22832
add0 22825
law 22834
subst 22831 22825 0 22833 22835
mp 22827 22828 22836
intro 22837
mp 22819 22824 22838
intro 22839
mp 22822 22823 22840
intro 22841
mp 22813 22814 22842
+ 576 5
= 22844 288
imp 22845 89
all 22846
imp 22847 89
imp 22848 89
imp 7998 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
mp 298 2363 2363
intro 22855
intro 22856
mp 300 2363 22857
intro 22858
dne 22859
+ 17711 5
= 22861 566
imp 22862 89
all 22863
imp 22864 89
imp 22865 89
imp 8014 22866
imp 22867 89
imp 22868 89
all 22869
imp 22870 89
= 6 288
imp 22872 89
= 13447 566
imp 22874 89
all 22875
imp 22876 89
+ 576 173
= 22878 288
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22877 22883
imp 22884 89
spec 22869 6 2363
imp 10434 89
= 1526 5
imp 22888 89
all 22889
imp 22890 89
imp 22887 22891
imp 8577 22892
spec 215 6 2363
spec 22893 288 22894
mp 16978 22895 2363
mp 22873 22896 2363
mp 22877 2363 22897
+ 293 6
= 22899 173
spec 22880 1 2363
+ 573 173
= 22902 1
s 294
s 17703
= 22905 198
refl 22904
law 22907
subst 22906 294 17 2363 22908
addS 293 5
law 22910
subst 22903 22904 173 22909 22911
mp 22900 22901 22912
intro 22913
mp 22882 22898 22914
intro 22915
mp 22885 22886 22916
intro 22917
mp 22871 2363 22918
intro 22919
+ 576 0
= 22921 288
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
imp 16221 22926
imp 22927 89
spec 22869 0 2363
spec 225 117 2363
mp 16221 2363 22930
* 288 198
+ 22932 0
= 22933 173
spec 22923 198 2363
+ 18119 0
= 22936 1
+ 293 288
= 17965 1
+ 64 1
+ 64 173
= 22940 22941
= 1 566
= 1 173
refl 6
law 22945
subst 22944 6 288 2363 22946
refl 288
law 22948
subst 22943 288 6 22947 22949
+ 58 6
refl 22951
law 22952
subst 22942 6 288 22950 22953
subst 22939 22899 173 22912 22954
mulS 288 1
law 22956
add0 22932
law 22958
subst 22937 22932 22938 22957 22959
subst 22937 22938 173 22955 22960
mp 22934 22935 22961
intro 22962
mp 22925 22931 22963
intro 22964
mp 22928 22929 22965
intro 22966
mp 22871 2363 22967
intro 22968
mp 22873 22920 22969
intro 22970
dne 22971
mp 22871 2363 22972
intro 22973
gen 22974
mp 297 22860 22975
intro 22976
dne 22977
intro 22978
mp 300 2363 17857
intro 22980
dne 22981
mp 292 22979 22982
mp 22854 2363 22983
intro 22984
gen 22985
mp 303 2363 22986
intro 22987
dne 22988
intro 22989
gen 22990
mp 22803 22843 22991
gen 22992
mp 306 22791 22993
intro 22994
= 8 288
imp 22996 89
all 22997
imp 22998 89
imp 22999 273
imp 234 23000
all 23001
imp 23002 277
imp 23003 89
imp 23004 89
imp 234 23005
imp 23006 89
imp 23007 89
all 23008
imp 23009 89
imp 285 23010
all 23011
imp 1773 273
imp 234 23013
all 23014
imp 23015 205
imp 23016 89
imp 23017 89
imp 234 23018
imp 23019 89
imp 23020 89
all 23021
imp 23022 89
ind 285
= 59 173
imp 23025 89
all 23026
imp 23027 89
imp 1773 23028
imp 234 23029
all 23030
imp 107 89
imp 23031 23032
imp 23033 89
imp 23034 89
imp 225 23035
imp 23036 89
spec 23021 198 2363
= 221 0
imp 23039 89
all 23040
imp 23041 89
spec 186 0 2363
spec 7931 1 7932
spec 7930 0 23044
mp 234 23045 2363
mp 1773 23046 2363
mp 23042 23043 23047
intro 23048
dne 23049
intro 23050
intro 23051
gen 23052
mp 23031 2363 23053
mp 107 23054 17496
intro 23055
mp 23034 22824 23056
intro 23057
mp 23037 23038 23058
intro 23059
mp 23023 23024 23060
= 8 566
imp 23062 89
all 23063
imp 23064 89
imp 23065 273
imp 234 23066
all 23067
imp 640 89
imp 23068 23069
imp 23070 89
imp 23071 89
imp 234 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
* 5 173
= 221 23078
imp 23079 89
all 23080
imp 23081 89
* 17 288
= 59 23083
imp 23084 89
all 23085
imp 23086 89
imp 22999 23087
imp 234 23088
all 23089
= 118 23078
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 23090 23095
imp 23096 89
imp 23097 89
imp 23082 23098
imp 23099 89
spec 23075 22375 2363
spec 240 6 14545
mp 234 23102 2363
spec 225 5 2363
mp 7926 23103 23104
mp 23082 2363 23105
imp 22944 89
= 70 117
imp 23108 89
all 23109
imp 23110 89
= 70 153
imp 23112 89
all 23113
imp 23114 89
imp 23111 23115
spec 254 1 2363
spec 253 5 23117
spec 23116 173 23118
imp 368 421
imp 234 23120
spec 23121 1 2363
mp 234 23122 2363
spec 256 17 20575
spec 214 173 18210
mp 22999 23125 2363
mp 23107 23126 2363
mp 292 23124 23127
mp 269 23123 23128
mp 273 23119 23129
mp 23087 2363 23130
intro 23131
= 64 23078
spec 23085 5 2363
= 6102 23083
subst 2289 1 173 2363 3093
* 1 288
= 293 23137
spec 66 173 2363
spec 23138 5 23139
subst 23135 173 1 23136 23140
mp 23133 23134 23141
intro 23142
mp 23087 2363 23143
intro 23144
mp 23107 23132 23145
intro 23146
dne 23147
intro 23148
intro 23149
gen 23150
mp 23090 2363 23151
= 8 23078
imp 23153 89
all 23154
imp 23155 89
spec 14468 1 14469
spec 8736 22375 23157
mp 126 23158 2363
spec 264 1 2363
spec 263 6 23160
mp 7926 23161 23104
mp 23156 23159 23162
mp 23094 23152 23163
intro 23164
mp 23097 23106 23165
intro 23166
mp 23100 23101 23167
intro 23168
intro 23169
mp 126 2363 2363
intro 23171
intro 23172
mp 278 2363 23173
intro 23174
dne 23175
mp 126 23170 23176
intro 23177
mp 276 2363 2363
intro 23179
intro 23180
mp 278 2363 23181
intro 23182
dne 23183
mp 276 23178 23184
intro 23185
mp 279 2363 2363
intro 23187
intro 23188
mp 281 2363 23189
intro 23190
dne 23191
mp 279 23186 23192
intro 23193
mp 281 2363 16944
intro 23195
dne 23196
mp 234 23194 23197
intro 23198
mp 282 23199 2363
mp 23077 2363 23200
intro 23201
gen 23202
mp 284 2363 23203
intro 23204
dne 23205
intro 23206
gen 23207
mp 23012 23061 23208
gen 23209
mp 287 22995 23210
intro 23211
+ 18862 1
= 23213 69
imp 23214 89
all 23215
imp 23216 89
= 25 18862
imp 23218 89
all 23219
imp 23220 89
= 118 19633
imp 23222 89
all 23223
imp 23224 89
+ 19633 1
= 23226 5
imp 23227 89
all 23228
imp 23229 89
imp 23230 126
imp 23225 23231
spec 8737 18859 8738
spec 23232 59 23233
= 5 18859
spec 18213 18859 18214
= 1 18862
refl 18859
law 23238
subst 23237 18859 5 12130 23239
mp 23235 23236 23240
mp 23221 23234 23241
= 23226 153
imp 23243 89
all 23244
imp 23245 89
imp 234 23246
imp 8791 23247
= 152 736
imp 23249 89
all 23250
imp 23251 89
imp 113 23252
imp 8795 23253
all 23254
= 7476 153
imp 23256 89
all 23257
imp 23258 89
imp 113 23259
imp 16263 23260
all 23261
all 23262
spec 162 5 2363
spec 23263 5 23264
spec 23255 51 23265
spec 23248 1 23266
mp 10805 23267 10927
mp 234 23268 2363
mp 23217 23242 23269
intro 23270
gen 23271
gen 23272
mp 265 23212 23273
intro 23274
+ 10436 1
= 23276 10222
imp 23277 89
all 23278
imp 23279 89
= 6784 18
imp 23281 89
all 23282
imp 23283 89
imp 23284 8734
all 23285
spec 171 5 2363
spec 23286 1 23287
spec 169 51 23288
= 174 10222
imp 23290 89
all 23291
imp 23292 89
= 23276 173
imp 23294 89
all 23295
imp 23296 89
+ 12436 1
= 23298 288
imp 23299 89
all 23300
imp 23301 89
= 23298 5
imp 23303 89
all 23304
imp 23305 89
imp 8577 23306
imp 23302 23307
+ 12465 1
= 23309 17
imp 23310 89
all 23311
imp 23312 89
= 23309 5
imp 23314 89
all 23315
imp 23316 89
imp 113 23317
imp 23313 23318
all 23319
spec 130 10222 2363
spec 23320 6 23321
spec 23308 10219 23322
= 10222 6
imp 10438 23306
spec 115 10222 2363
spec 23325 6 23326
subst 22944 6 2596 10450 22946
subst 10438 2596 6 23328 10435
mp 23324 23327 23329
mp 23297 23323 23330
= 7 10222
imp 23332 89
all 23333
imp 23334 89
imp 191 8577
imp 16279 23336
spec 8590 198 8591
spec 23337 10219 23338
mp 178 23339 2363
= 198 10219
imp 10218 191
spec 115 198 2363
spec 23342 10219 23343
subst 10223 10219 221 10221 10238
subst 10218 221 10219 23345 10240
mp 23341 23344 23346
mp 23335 23340 23347
mp 23293 23331 23348
mp 23280 23289 23349
intro 23350
gen 23351
gen 23352
mp 258 23275 23353
intro 23354
= 1833 353
imp 23356 89
all 23357
imp 23358 89
* 117 64
= 23360 69
spec 23357 64 2363
* 132 6251
= 23363 1
* 243 5
* 736 17
= 23366 6102
refl 23365
law 23368
subst 23367 243 17 2363 23369
= 1 23366
spec 6190 5 12372
subst 23371 23365 23360 23372 23369
subst 23364 23365 69 23370 23373
mp 23361 23362 23374
intro 23375
mp 23359 2363 23376
intro 23377
gen 23378
mp 246 2363 23379
intro 23380
dne 23381
intro 23382
gen 23383
gen 23384
gen 23385
mp 255 23355 23386
intro 23387
+ 2686 1
= 23389 69
imp 23390 89
all 23391
imp 23392 89
= 221 2686
imp 23394 89
all 23395
imp 23396 89
= 23389 5
imp 23398 89
all 23399
imp 23400 89
imp 23401 234
imp 23397 23402
spec 7931 2686 7932
spec 23403 59 23404
= 51 2686
= 51 1
imp 23407 234
spec 115 51 2363
spec 23408 2686 23409
= 1 2686
refl 2686
law 23412
subst 23411 2686 51 2691 23413
mp 23406 23410 23414
mp 23397 23405 23415
= 23389 153
imp 23417 89
all 23418
imp 23419 89
imp 234 23420
imp 498 23421
= 18410 736
imp 23423 89
all 23424
imp 23425 89
imp 113 23426
imp 364 23427
all 23428
spec 18425 5 18426
spec 23429 51 23430
spec 23422 1 23431
mp 230 23432 2363
mp 234 23433 2363
mp 23393 23416 23434
intro 23435
intro 23436
gen 23437
gen 23438
mp 242 23388 23439
intro 23440
gen 7938
mp 226 23441 23442
intro 23443
spec 8590 1 8591
spec 8644 5 23445
spec 13694 1 13695
mp 113 23447 2363
mp 192 23448 2363
mp 191 23446 23449
mp 209 23450 2363
mp 8669 8670 23451
intro 23452
dne 23453
intro 23454
intro 23455
gen 23456
gen 23457
mp 220 23444 23458
intro 23459
mp 197 22689 2363
spec 989 1 2363
+ 566 5
= 23463 1
= 1 138
refl 140
law 23466
subst 23465 140 17 2363 23467
subst 774 17 140 23468 7949
= 23463 133
+ 51 6826
+ 117 198
+ 132 6
= 1 23473
= 23473 1
+ 132 2596
= 23476 1
+ 51 6783
= 23478 221
spec 6217 1 6218
refl 12461
law 23481
subst 23479 118 6826 23480 23482
+ 132 221
= 23484 10081
spec 19244 51 19245
spec 23485 1 23486
subst 23477 12461 23471 23483 23487
= 23473 133
refl 23472
law 23490
subst 23489 198 221 10240 23491
subst 23475 12460 23471 23488 23492
subst 23474 23472 23471 23493 23491
+ 10070 1
+ 10023 5
= 23496 1
spec 10082 1 10083
subst 23497 12461 23471 23483 23498
= 23463 13
refl 670
law 23501
subst 23500 288 10070 15363 23502
subst 23464 23495 23471 23499 23503
subst 23464 23471 23472 23494 23504
subst 23470 198 5 7977 23505
subst 23464 140 17 23469 23506
mp 1687 23462 23507
intro 23508
mp 991 2363 23509
intro 23510
gen 23511
mp 201 23461 23512
intro 23513
dne 23514
mp 1690 2363 23515
intro 23516
= 117 118
subst 23518 0 1 5357 8930
subst 4158 25 5 2363 23519
mp 37 2363 23520
intro 23521
dne 23522
mp 1690 2363 23523
intro 23524
mp 197 23517 23525
intro 23526
dne 23527
mp 1690 2363 23528
intro 23529
gen 23530
mp 112 2363 23531
intro 23532
dne 23533
intro 23534
intro 23535
gen 23536
gen 23537
mp 216 23460 23538
intro 23539
imp 191 89
= 8 173
imp 23542 89
all 23543
imp 23544 89
imp 23541 23545
all 23546
imp 211 23547
all 23548
imp 102 89
imp 23550 1773
all 23551
ind 211
mp 102 2363 5251
intro 23554
dne 23555
intro 23556
gen 23557
mp 23552 23553 23558
= 25 288
imp 23560 89
all 23561
imp 23562 89
spec 180 1 2363
spec 179 17 23564
imp 23069 368
spec 23566 1 2363
imp 640 16243
spec 180 17 2363
spec 23568 1 23569
mp 126 23570 2363
subst 8587 198 5 7977 23571
mp 1690 2363 23572
intro 23573
mp 277 23567 23574
mp 269 23565 23575
subst 23065 198 5 7977 23576
mp 23563 2363 23577
intro 23578
gen 23579
mp 201 23461 23580
intro 23581
dne 23582
mp 23545 2363 23583
intro 23584
spec 102 6 2363
subst 22999 0 1 5357 23586
mp 23545 2363 23587
intro 23588
mp 197 23585 23589
intro 23590
dne 23591
intro 23592
gen 23593
intro 23594
gen 23595
mp 23549 23559 23596
mp 212 23540 23597
intro 23598
= 198 0
imp 23600 89
= 6 198
imp 23602 89
all 23603
imp 23604 89
imp 23601 23605
imp 203 23606
all 23607
imp 7892 89
= 0 198
imp 23610 89
all 23611
imp 23612 89
imp 23609 23613
ind 203
mp 7892 2363 5254
intro 23616
dne 23617
intro 23618
mp 23614 23615 23619
= 198 198
spec 23603 1 2363
refl 198
law 23623
mp 23621 23622 23624
intro 23625
intro 23626
intro 23627
gen 23628
mp 23608 23620 23629
mp 204 23599 23630
intro 23631
mp 191 23446 2363
spec 115 1 2363
spec 114 5 23634
mp 2289 23635 7300
mp 209 23633 23636
mp 8669 8670 23637
intro 23638
intro 23639
gen 23640
gen 23641
mp 195 23632 23642
intro 23643
nz 1
law 23645
+ 5 198
= 23647 9035
+ 1 6
= 23649 10225
= 6 0
imp 23650 23651
+ 1 173
= 23653 13
= 173 5
imp 23654 23655
all 23656
spec 46 198 2363
spec 23657 0 23658
spec 23652 5 23659
+ 17 6
= 23661 1
subst 10418 5 9035 9041 2363
+ 17 2596
= 23664 1
+ 17 221
= 23666 10428
spec 19094 51 19095
spec 23667 1 23668
subst 23665 2598 10415 10426 23669
= 23661 25
refl 23647
law 23672
subst 23671 198 221 10240 23673
subst 23662 20228 10415 23670 23674
subst 23662 10415 7 10455 23675
subst 23662 7 9035 23663 23676
mp 23648 23660 23677
mp 23600 23646 23678
mp 89 2363 23679
intro 23680
gen 23681
mp 184 2363 23682
intro 23683
dne 23684
intro 23685
gen 23686
mp 187 23644 23687
intro 23688
spec 16277 1 2363
+ 288 5
= 23691 198
subst 1642 5 25 8905 3245
= 23691 1
+ 51 42
s 25
s 140
= 1 23697
= 23697 1
+ 42 51
+ 1890 51
= 23701 1
+ 1 10419
spec 20229 17 20231
+ 1 10436
+ 5 12436
= 23706 8
refl 23705
law 23708
subst 23707 10436 10419 12435 23709
= 8671 19092
spec 22 17 18809
spec 23711 51 23712
subst 23702 23705 23703 23710 23713
subst 23702 23703 23695 23704 23714
s 42
= 1 23701
+ 42 0
s 23718
+ 1890 0
s 23720
= 23721 198
add0 42
law 23723
refl 23719
law 23725
subst 23722 23718 42 23724 23726
addS 42 0
law 23728
subst 23702 23719 23716 23727 23729
refl 23700
law 23731
subst 23717 23700 23716 23730 23732
= 23697 198
refl 23696
law 23735
subst 23734 25 42 8208 23736
subst 23699 23716 23700 23733 23737
subst 23699 23700 23695 23715 23738
subst 23698 23696 23695 23739 23736
+ 10070 5
= 23741 1
+ 51 140
= 23743 221
refl 10428
law 23745
subst 23744 25 42 8208 23746
= 23495 12461
spec 2600 17 2601
spec 23748 1 23749
subst 23742 10428 23695 23747 23750
= 23691 13
refl 174
law 23753
subst 23752 173 10419 12450 23754
subst 23694 10427 23695 23751 23755
subst 23694 23695 23696 23740 23756
subst 23692 25 5 23693 23757
mp 175 23690 23758
intro 23759
mp 16279 2363 23760
intro 23761
gen 23762
mp 112 2363 23763
intro 23764
dne 23765
intro 23766
gen 23767
gen 23768
mp 181 23689 23769
intro 23770
spec 135 1 2363
+ 118 5
= 23773 18
= 6784 118
= 6783 117
imp 23775 23776
= 8811 8
= 8810 5
imp 23778 23779
all 23780
spec 40 118 2363
spec 23781 17 23782
spec 23777 5 23783
+ 6783 17
= 23785 1
+ 1 1890
+ 138 5
= 1 23788
= 23788 1
+ 1806 5
= 23791 1
+ 5 6826
spec 32 117 19110
+ 17 6783
= 23795 25
refl 19092
law 23797
subst 23796 118 6826 23480 23798
+ 17 133
= 8680 23800
spec 18773 117 18774
spec 23801 1 23802
subst 23792 19092 23793 23799 23803
subst 23792 23793 23787 23794 23804
= 23788 13
refl 164
law 23807
subst 23806 140 1890 8496 23808
subst 23790 8671 23787 23805 23809
subst 23789 164 23787 23810 23808
+ 6826 5
+ 8547 17
= 23813 1
+ 1 140
+ 5 138
= 23816 8
refl 23815
law 23818
subst 23817 140 1890 8496 23819
+ 8547 1
= 23821 6767
spec 22 117 18809
spec 23822 5 23823
subst 23814 23815 23787 23820 23824
= 23785 42
refl 23773
law 23827
subst 23826 118 6826 23480 23828
subst 23786 23812 23787 23825 23829
subst 23786 23787 164 23811 23830
subst 23786 164 18 2363 23831
mp 23774 23784 23832
mp 119 23772 23833
intro 23834
mp 137 2363 23835
intro 23836
gen 23837
mp 167 2363 23838
intro 23839
dne 23840
intro 23841
gen 23842
gen 23843
gen 23844
mp 172 23771 23845
intro 23846
= 15265 151
imp 23848 89
all 23849
imp 23850 89
= 15277 1390
imp 23852 89
all 23853
imp 23854 89
+ 6104 1833
+ 1390 23856
= 23857 151
spec 23853 23856 2363
+ 2141 64
+ 5848 23860
= 23861 1178
= 1 8823
refl 480
law 23864
subst 23863 480 132 2363 23865
subst 5281 132 480 23866 16396
* 8823 5
+ 2141 23868
+ 5848 23869
* 8823 1
= 23870 23871
= 1 6783
refl 118
law 23874
subst 23873 118 17 2363 23875
subst 774 17 118 23876 7949
= 23870 1
+ 6104 1286
+ 6118 23879
+ 64 23880
* 480 118
* 8823 6783
= 1 23883
= 23883 1
* 8554 6826
+ 17 517
* 23887 8547
= 23888 1
+ 64 6104
+ 6118 1286
+ 23890 23891
+ 6251 2141
+ 1026 6055
+ 23893 23894
= 23895 1
+ 6104 23891
+ 64 23897
+ 2141 23894
+ 6251 23899
= 23900 19475
+ 2141 6201
+ 1026 15182
= 23902 23903
spec 21635 6118 21636
spec 23904 1286 23905
refl 23898
law 23907
subst 23901 23897 23880 23906 23908
+ 23893 1
+ 6251 15182
= 23910 23911
spec 19580 6104 19581
spec 23912 23891 23913
subst 23896 23898 23881 23909 23914
* 5 6826
* 369 6826
+ 23916 23917
* 17 8547
* 517 8547
+ 23919 23920
= 23921 1
+ 23890 23917
+ 23893 23920
= 23924 23910
= 23920 1
+ 1729 1390
+ 2033 5848
= 23928 1
+ 6118 1390
+ 1026 5848
= 23931 6201
spec 6112 117 6113
refl 23930
law 23934
subst 23932 1390 1286 23933 23935
+ 1 5848
= 23928 23937
refl 23927
law 23939
subst 23938 1729 6118 6129 23940
subst 23929 23930 23891 23936 23941
* 517 8
+ 2033 2035
= 23943 23944
spec 9737 1 9738
spec 23945 117 23946
subst 23926 23927 23891 23942 23947
refl 23923
law 23949
subst 23925 23917 23891 23948 23950
+ 1 23920
= 23921 23952
= 23919 1
+ 59 6104
+ 69 2141
= 23956 15183
refl 23955
law 23958
subst 23957 59 64 20779 23959
spec 18876 1 18877
spec 72 117 23961
subst 23954 23955 23890 23960 23962
refl 23918
law 23964
subst 23953 23916 23890 23963 23965
subst 23922 23923 23892 23951 23966
* 23887 1
+ 70 2035
= 23968 23969
* 140 1
+ 243 59
= 23971 23972
all 23973
spec 80 5 2363
spec 23974 369 23975
spec 23970 6826 23976
subst 23889 23918 23892 23967 23977
subst 23889 23892 23881 23915 23978
* 8554 118
* 23887 6783
= 23981 23968
refl 23980
law 23983
subst 23982 118 6826 23480 23984
* 1 6783
= 23883 23986
spec 8277 5 8278
refl 23882
law 23989
subst 23987 480 8554 23988 23990
subst 23885 23980 23886 23985 23991
subst 23885 23886 23881 23979 23992
subst 23884 23882 23881 23993 23990
+ 6118 6104
+ 64 23995
+ 1286 23996
+ 1026 2141
+ 6251 23998
+ 6055 23999
= 24000 1
+ 1286 23995
+ 64 24002
+ 6055 23998
+ 6251 24004
= 24005 19475
= 24004 1
+ 1286 6104
+ 6118 24008
+ 6055 2141
+ 1026 24010
= 24011 6201
+ 6055 1
+ 1 6055
= 24013 24014
spec 15 1286 2363
spec 24015 6104 24016
refl 24009
law 24018
subst 24012 24008 23879 24017 24019
+ 6055 6201
+ 1026 24013
= 24021 24022
+ 13187 8
+ 13187 1
+ 5 24025
= 24024 24026
all 24027
spec 34 1286 2363
spec 24028 6118 24029
spec 24023 6104 24030
subst 24007 24009 23880 24020 24031
refl 24003
law 24033
subst 24006 24002 23880 24032 24034
+ 6055 19475
+ 6251 24013
= 24036 24037
spec 24028 64 24029
spec 24038 23995 24039
subst 24001 24003 23881 24035 24040
* 480 1
+ 6104 24042
+ 1286 24043
+ 6055 23869
= 24045 24013
= 23869 1
+ 64 6118
+ 6104 24048
+ 6251 1026
+ 2141 24050
= 24051 1
+ 6104 6118
+ 64 24053
+ 2141 1026
+ 6251 24055
= 24056 19475
spec 15184 6118 15185
refl 24054
law 24059
subst 24057 24053 23995 24058 24060
+ 2141 19475
= 24062 23911
spec 21635 64 21636
spec 24063 6118 24064
subst 24052 24054 23996 24061 24065
= 23869 15182
= 23868 1
* 8554 1
* 23887 5
= 24070 1
+ 59 1729
+ 69 2033
= 24073 1
+ 64 1729
+ 6251 2033
= 24076 19475
refl 24075
law 24078
subst 24077 1729 6118 6129 24079
= 24073 6797
refl 24072
law 24082
subst 24081 59 64 20779 24083
subst 24074 24075 24048 24080 24084
spec 23970 1 23976
subst 24071 24072 24048 24085 24086
= 23868 64
refl 24042
law 24089
subst 24088 480 8554 23988 24090
subst 24068 24069 24048 24087 24091
refl 24043
law 24093
subst 24067 24042 24048 24092 24094
subst 24047 24049 23996 24066 24095
refl 24044
law 24097
subst 24046 24043 23996 24096 24098
+ 1 23869
= 23870 24100
+ 1390 24043
refl 24102
law 24103
subst 24101 1390 1286 23933 24104
subst 23878 24044 23997 24099 24105
subst 23878 23997 23881 24041 24106
subst 23878 23881 23882 23994 24107
subst 23872 118 17 23877 24108
subst 23862 480 132 23867 24109
mp 23858 23859 24110
intro 24111
mp 23855 2363 24112
intro 24113
gen 24114
mp 121 2363 24115
intro 24116
dne 24117
mp 23851 2363 24118
intro 24119
gen 24120
mp 136 2363 24121
intro 24122
dne 24123
intro 24124
intro 24125
gen 24126
gen 24127
gen 24128
gen 24129
mp 163 23847 24130
intro 24131
+ 2089 1
= 24133 138
imp 24134 89
all 24135
imp 24136 89
+ 1393 1
= 24138 2089
imp 24139 89
all 24140
imp 24141 89
+ 2089 8
= 24143 138
spec 24140 8 2363
+ 1393 18
= 24146 6826
= 24146 8824
= 24146 1
+ 5 6865
+ 1 24150
+ 480 118
+ 8823 6783
= 1 24153
= 24153 1
+ 8554 6826
+ 23887 8547
= 24157 1
+ 1 6865
+ 5 24159
spec 32 6865 19110
+ 369 6826
+ 5 24162
+ 517 8547
+ 17 24164
= 24165 25
= 24164 1
+ 1 2089
+ 5 1393
= 24169 8
spec 8277 117 8278
refl 24168
law 24172
subst 24170 2089 6865 24171 24173
spec 10163 1 10164
spec 8163 117 24175
subst 24167 24168 24159 24174 24176
refl 24163
law 24178
subst 24166 24162 24159 24177 24179
+ 23887 1
+ 17 2869
= 24181 24182
spec 18773 369 18774
spec 24183 6826 24184
subst 24158 24163 24160 24180 24185
subst 24158 24160 24151 24161 24186
+ 8554 118
+ 23887 6783
= 24189 24181
refl 24188
law 24191
subst 24190 118 6826 23480 24192
+ 1 6783
= 24153 24194
refl 24152
law 24196
subst 24195 480 8554 23988 24197
subst 24155 24188 24156 24193 24198
subst 24155 24156 24151 24187 24199
subst 24154 24152 24151 24200 24197
+ 6865 13
+ 9170 8642
= 24203 1
+ 1 8554
+ 117 24205
+ 5 23887
+ 132 24207
= 24208 1
+ 117 8554
+ 1 24210
+ 132 23887
+ 5 24212
= 24213 8
+ 132 25
= 24215 23800
spec 19244 5 19245
spec 24216 369 24217
refl 24211
law 24219
subst 24214 24210 24150 24218 24220
spec 6768 8554 19252
subst 24209 24211 24151 24221 24222
+ 369 13
+ 117 24224
+ 517 8642
+ 132 24226
= 24227 133
= 24226 1
+ 1 480
+ 5 8823
= 24231 8
refl 24230
law 24233
subst 24232 480 8554 23988 24234
spec 8163 5 24175
subst 24229 24230 24205 24235 24236
refl 24225
law 24238
subst 24228 24224 24205 24237 24239
+ 9170 1
+ 132 2869
= 24241 24242
= 9493 19241
all 24244
spec 23 117 2363
spec 24245 369 24246
spec 24243 13 24247
subst 24204 24225 24206 24240 24248
subst 24204 24206 24151 24223 24249
+ 6865 8
+ 9170 18
= 24252 24241
refl 24251
law 24254
subst 24253 8 13 9448 24255
+ 1 18
= 24146 24257
refl 24143
law 24259
subst 24258 2089 6865 24171 24260
subst 24149 24251 24202 24256 24261
subst 24149 24202 24151 24250 24262
subst 24149 24151 24152 24201 24263
subst 24148 118 17 23877 24264
subst 24147 480 132 23867 24265
mp 24144 24145 24266
intro 24267
mp 24142 2363 24268
intro 24269
gen 24270
mp 121 2363 24271
intro 24272
dne 24273
mp 24137 2363 24274
intro 24275
gen 24276
mp 136 2363 24277
intro 24278
dne 24279
intro 24280
intro 24281
gen 24282
gen 24283
gen 24284
gen 24285
mp 150 24132 24286
intro 24287
= 6766 17
spec 16261 8 2363
+ 369 18
= 24291 1
= 24291 13
= 1 8810
subst 24294 6783 117 2363 16606
refl 117
law 24296
subst 4086 117 6783 24295 24297
+ 1 8547
+ 8810 5
= 1 24300
= 24300 1
+ 8692 5
= 24303 1
+ 5 6216
spec 32 132 19110
+ 17 480
= 24307 25
spec 6289 1 6290
refl 6767
law 24310
subst 24308 133 6216 24309 24311
+ 17 1718
= 8693 24313
spec 18773 132 18774
spec 24314 1 24315
subst 24304 6767 24305 24312 24316
subst 24304 24305 24299 24306 24317
= 24300 13
spec 6289 5 6290
refl 6784
law 24321
subst 24319 6783 8547 24320 24322
subst 24302 23821 24299 24318 24323
subst 24301 6784 24299 24324 24322
+ 132 13
+ 369 8642
= 24327 1
+ 5 8810
= 24329 8
refl 24194
law 24331
subst 24330 6783 8547 24320 24332
spec 8164 1 8165
spec 19243 5 24334
subst 24328 24194 24299 24333 24335
= 24291 1718
refl 6766
law 24338
subst 24337 8 13 9448 24339
subst 24292 24326 24299 24336 24340
subst 24292 24299 6784 24325 24341
subst 24293 6783 117 24298 24342
subst 24292 118 17 23877 24343
mp 24289 24290 24344
intro 24345
mp 16263 2363 24346
intro 24347
gen 24348
mp 121 2363 24349
intro 24350
dne 24351
mp 8734 2363 24352
intro 24353
gen 24354
mp 121 2363 24355
intro 24356
dne 24357
intro 24358
intro 24359
gen 24360
gen 24361
gen 24362
mp 131 24288 24363
intro 24364
= 9035 1
spec 111 0 2363
= 7319 1
subst 24368 5 1 2363 9038
mp 24366 24367 24369
intro 24370
intro 24371
gen 24372
gen 24373
mp 116 24365 24374
intro 24375
= 10219 198
spec 105 51 2363
= 1 6
subst 24379 198 221 10240 23624
subst 10224 221 198 24380 10221
mp 24377 24378 24381
intro 24382
gen 24383
mp 108 24376 24384
intro 24385
spec 100 1 2363
mp 3 24387 7609
intro 24388
gen 24389
mp 103 24386 24390
intro 24391
= 10225 1
spec 95 0 2363
mp 24393 24394 10230
intro 24395
gen 24396
mp 98 24392 24397
intro 24398
* 1 0
= 24400 0
spec 90 0 2363
mul0 1
law 24403
mp 24401 24402 24404
intro 24405
gen 24406
mp 93 24399 24407
intro 24408
* 69 198
* 5 198
* 17 24411
= 24410 24412
imp 84 24413
all 24414
* 59 0
* 5 24400
= 24416 24417
ind 84
* 69 0
= 24420 1
= 7381 70
= 1 7389
refl 24400
law 24424
subst 24423 24400 0 24404 24425
refl 7389
law 24427
subst 24422 0 24400 24426 24428
= 1 7381
subst 24430 7389 0 10354 24428
subst 5245 7389 24417 24429 24431
mul0 59
law 24433
subst 24421 0 24417 24432 24434
mp 24418 24419 24435
* 353 6
= 24437 1
+ 82 69
* 353 5
+ 24440 353
= 24441 1
+ 83 69
+ 21857 353
= 24444 1
+ 59 5
* 17 24446
+ 69 17
* 117 24448
= 24449 243
* 17 6
= 1 24451
mulS 5 1
law 24453
refl 24411
law 24455
subst 24452 24411 24446 24454 24456
refl 24447
law 24458
subst 24450 24446 24411 24457 24459
= 1 24449
* 117 1677
+ 21857 243
= 24462 24463
spec 6208 59 6209
spec 24464 5 24465
subst 24461 24447 24443 24466 24459
subst 24445 24447 24412 24460 24467
= 24441 21058
refl 24439
law 24470
subst 24469 82 83 2363 24471
subst 24442 24443 24412 24468 24472
mulS 69 1
law 24474
subst 24438 24439 24412 24473 24475
intro 24476
gen 24477
mp 24415 24436 24478
gen 24479
gen 24480
mp 87 24409 24481
intro 24482
* 1863 5
= 24484 1
* 1 18
* 5 1863
= 24487 1
+ 6102 64
+ 6104 6251
= 24490 1
+ 70 64
+ 153 6251
= 24493 7404
spec 66 1 2363
spec 65 5 24495
refl 24492
law 24497
subst 24494 64 59 24496 24498
+ 1 6251
= 24490 24500
spec 65 17 24495
refl 24489
law 24503
subst 24501 6102 70 24502 24504
subst 24491 24492 77 24499 24505
* 5 118
+ 6104 59
= 24507 24508
spec 73 17 18912
spec 24509 5 24510
subst 24488 24489 77 24506 24511
* 1863 1
* 1 1863
= 24513 24514
spec 66 18 2363
spec 24515 1 24516
subst 24485 24486 77 24512 24517
gen 24518
gen 24519
gen 24520
mp 81 24483 24521
intro 24522
* 17 23647
* 17 198
+ 69 24525
= 24524 24526
imp 72 24527
all 24528
* 5 10225
+ 59 7389
= 24530 24531
ind 72
* 17 9035
= 24534 1
= 69 1
+ 59 0
+ 69 0
= 24538 1677
refl 24537
law 24540
subst 24539 0 7389 24431 24541
= 1 24538
add0 59
law 24544
subst 24543 24537 59 24545 24541
subst 24536 24537 24531 24542 24546
= 24534 70
refl 24530
law 24549
subst 24548 10225 1 10230 24550
subst 24535 59 24531 24547 24551
mp 24532 24533 24552
* 117 23661
= 24554 1
* 17 9
s 18
* 117 24557
= 24558 1
+ 68 17
* 117 18
+ 24561 117
= 24562 1
+ 71 17
+ 353 153
+ 24565 117
= 24566 1
+ 70 17
+ 69 24568
+ 153 117
+ 353 24570
= 24571 1942
* 117 6
= 1 24573
mulS 17 1
law 24575
refl 24525
law 24577
subst 24574 24525 24568 24576 24578
refl 24569
law 24580
subst 24572 24568 24525 24579 24581
+ 24565 1
+ 353 7404
= 24583 24584
+ 7662 1
+ 726 8
= 24586 24587
all 24588
spec 23 69 2363
spec 24589 70 24590
spec 24585 17 24591
subst 24567 24569 24526 24582 24592
= 24562 6826
refl 24560
law 24595
subst 24594 68 71 2363 24596
subst 24563 24564 24526 24593 24597
mulS 17 8
law 24599
subst 24559 24560 24526 24598 24600
= 24554 243
addS 5 1
law 24603
refl 24524
law 24605
subst 24602 23647 9 24604 24606
subst 24555 24556 24526 24601 24607
intro 24608
gen 24609
mp 24529 24553 24610
gen 24611
gen 24612
mp 75 24523 24613
intro 24614
= 24411 22707
imp 65 24616
all 24617
= 24400 48
ind 65
= 7389 1
= 1 2004
refl 48
law 24623
subst 24622 48 0 7323 24624
subst 24621 0 48 24625 24404
mp 24619 24620 24626
= 24451 1
= 24448 1
+ 64 5
* 6 17
= 1 24631
spec 62 1 2363
spec 61 5 24633
refl 22707
law 24635
subst 24632 22707 24630 24634 24636
= 24448 42
refl 24446
law 24639
subst 24638 59 64 2363 24640
subst 24629 24630 22707 24637 24641
subst 24628 24446 22707 24642 24454
intro 24643
gen 24644
mp 24618 24627 24645
gen 24646
mp 67 24615 24647
intro 24648
* 6 198
+ 24411 198
= 24650 24651
imp 61 24652
all 24653
+ 24400 0
= 22825 24655
ind 61
= 22829 1
+ 7389 0
= 1 24659
add0 24400
law 24661
refl 24655
law 24663
subst 24660 24655 24400 24662 24664
subst 5245 24400 24655 24665 24426
subst 24658 0 24655 24666 22833
mp 24656 24657 24667
* 173 6
= 24669 1
+ 16292 173
= 24671 1
+ 60 6
+ 69 5
+ 24674 173
= 24675 1
+ 60 5
s 24677
+ 24674 17
s 24679
= 24680 1
+ 24446 1
s 24682
+ 24448 5
s 24684
= 24685 1
+ 24446 198
+ 24448 6
= 24688 23649
refl 24687
law 24690
subst 24689 24446 24411 24457 24691
= 1 24688
addS 24446 1
law 24694
subst 24693 24687 24683 24695 24691
subst 24686 24687 24651 24692 24696
= 24680 198
+ 24674 1
+ 1677 5
= 24699 24700
+ 450 1
+ 1942 5
= 24702 24703
all 24704
spec 29 59 2363
spec 24705 1 24706
spec 24701 5 24707
refl 24678
law 24709
subst 24698 24677 24682 24708 24710
subst 24681 24683 24651 24697 24711
addS 60 5
law 24713
subst 24676 24678 24651 24712 24714
= 24671 23653
subst 24716 58 60 2363 22953
subst 24672 24673 24651 24715 24717
mulS 6 1
law 24719
subst 24670 22951 24651 24718 24720
intro 24721
gen 24722
mp 24654 24668 24723
gen 24724
mp 63 24649 24725
intro 24726
* 51 198
= 24728 198
imp 56 24729
all 24730
* 51 0
= 24732 0
ind 56
mul0 51
law 24735
mp 24733 24734 24736
* 51 6
= 24738 1
+ 55 51
+ 1007 51
= 24741 1
+ 55 0
s 24743
+ 1007 0
s 24745
= 24746 1
s 55
= 1008 198
refl 24748
law 24750
subst 24749 55 1 2363 24751
= 24746 198
add0 55
law 24754
refl 24744
law 24756
subst 24753 24743 55 24755 24757
subst 24747 24748 198 24752 24758
addS 55 0
law 24760
subst 24742 24744 198 24759 24761
mulS 51 1
law 24763
subst 24739 24740 198 24762 24764
intro 24765
gen 24766
mp 24731 24737 24767
mp 57 24727 24768
intro 24769
= 18859 1
+ 24400 1
+ 7389 5
= 24773 1
= 24773 13
refl 24772
law 24776
subst 24775 24400 0 24404 24777
subst 24774 2 1 7609 24778
mulS 1 0
law 24780
subst 24771 24772 1 24779 24781
gen 24782
mp 54 24770 24783
intro 24784
* 0 198
= 24786 0
imp 49 24787
all 24788
* 0 0
= 24790 0
ind 49
mul0 0
law 24793
mp 24791 24792 24794
* 0 6
= 24796 1
+ 48 0
+ 2004 0
= 24799 1
add0 48
law 24801
subst 24800 48 0 2363 24802
mulS 0 1
law 24804
subst 24797 24798 0 24803 24805
intro 24806
gen 24807
mp 24789 24795 24808
mp 50 24785 24809
intro 24810
= 118 25
imp 24812 7210
= 133 8
imp 24814 7677
all 24815
spec 40 17 2363
spec 24816 5 24817
spec 24813 1 24818
= 1890 1
spec 14 5 10220
subst 24820 13 8 24821 2363
subst 8912 42 8 24822 8208
mp 36 24819 24823
intro 24824
gen 24825
gen 24826
gen 24827
mp 47 24811 24828
intro 24829
+ 17 198
= 24831 23647
imp 24832 37
imp 38 24833
all 24834
= 9035 10225
imp 24836 109
ind 38
subst 24368 10225 1 10230 2363
subst 743 9035 1 24839 9041
intro 24840
mp 24837 24838 24841
= 23696 9
inj 25 8
law 24844
+ 117 6
= 24846 1
subst 24847 23647 9 24604 2363
= 1 24846
addS 17 1
law 24850
refl 24831
law 24852
subst 24849 24831 23696 24851 24853
subst 23699 24831 9 24848 24854
mp 24843 24845 24855
mp 36 2363 24856
intro 24857
intro 24858
gen 24859
mp 24835 24842 24860
gen 24861
gen 24862
mp 41 24830 24863
intro 24864
+ 117 18
= 24866 1
+ 1863 5
= 24868 1
+ 8642 1
= 1880 19502
spec 18773 17 18774
spec 24871 1 24872
= 24868 13
refl 19
law 24875
subst 24874 18 8642 8652 24876
subst 24869 24870 31 24873 24877
= 1 24868
+ 1863 1
= 24880 19501
spec 6786 5 6787
spec 24881 1 24882
subst 24879 19 20 24883 24876
subst 24867 19 31 24878 24884
gen 24885
gen 24886
gen 24887
mp 35 24865 24888
intro 24889
+ 17 13
+ 140 17
= 1 24892
spec 6786 1 6787
spec 18772 5 24894
refl 26
law 24896
subst 24893 26 24891 24895 24897
= 24866 118
refl 20
law 24900
subst 24899 8 13 9448 24901
subst 24867 24891 26 24898 24902
subst 24869 20 26 24903 24883
gen 24904
gen 24905
gen 24906
mp 30 24890 24907
intro 24908
+ 18 198
+ 17 23647
= 24910 24911
imp 21 24912
all 24913
+ 8 0
+ 5 10225
= 24915 24916
ind 21
+ 18 0
= 24919 1
= 18 25
= 1 9035
refl 10225
law 24923
subst 24922 10225 1 10230 24924
subst 24921 1 10225 24925 9043
add0 8
law 24927
subst 24920 8 24916 24926 24928
mp 24917 24918 24929
+ 1863 6
= 24931 1
s 19
s 24868
= 24934 1
s 20
s 24866
= 24937 1
+ 17 9
+ 117 24557
= 24940 118
= 1 23661
subst 24942 23647 9 24604 23673
refl 24939
law 24944
subst 24941 9 23647 24943 24945
= 1 24940
addS 17 8
law 24948
subst 24947 24939 24936 24949 24945
subst 24938 24939 24911 24946 24950
= 24934 198
refl 24933
law 24953
subst 24952 19 20 2363 24954
subst 24935 24936 24911 24951 24955
addS 18 1
law 24957
subst 24932 24933 24911 24956 24958
intro 24959
gen 24960
mp 24914 24930 24961
gen 24962
gen 24963
mp 24 24909 24964
intro 24965
= 23647 10390
imp 14 24967
all 24968
= 10225 2
ind 14
= 1 9483
refl 2
law 24973
subst 24972 2 1 7609 24974
subst 24366 1 2 24975 10230
mp 24970 24971 24976
= 24557 1
s 13
= 1 10393
spec 11 1 2363
spec 10 5 24981
subst 24980 10390 24979 24982 10461
= 24557 198
refl 9
law 24985
subst 24984 8 13 2363 24986
subst 24978 24979 10390 24983 24987
subst 23662 9 10390 24988 24604
intro 24989
gen 24990
mp 24969 24977 24991
gen 24992
mp 16 24966 24993
intro 24994
+ 6 198
s 23647
= 24996 24997
imp 10 24998
all 24999
+ 198 0
= 25001 10226
ind 10
+ 6 0
= 25004 1
subst 23602 1 10225 24925 23624
add0 198
law 25007
subst 25005 198 10226 25006 25008
mp 25002 25003 25009
+ 173 6
= 25011 1
s 7
s 10416
= 25014 1
s 9
s 24557
= 25017 198
refl 25016
law 25019
subst 25018 9 23647 24943 25020
= 25014 198
refl 25013
law 25023
subst 25022 7 9 2363 25024
subst 25015 25016 24997 25021 25025
addS 6 1
law 25027
subst 25012 25013 24997 25026 25028
intro 25029
gen 25030
mp 25000 25010 25031
gen 25032
mp 12 24995 25033
intro 25034
+ 0 198
= 25036 198
imp 3 25037
all 25038
+ 0 0
= 25040 0
ind 3
add0 0
law 25043
mp 25041 25042 25044
+ 0 6
= 25046 1
s 2
s 9483
= 25049 198
refl 25048
law 25051
subst 25050 2 1 2363 25052
addS 0 1
law 25054
subst 25047 25048 198 25053 25055
intro 25056
gen 25057
mp 25039 25045 25058
mp 4 25035 25059"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 8
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 8 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → (n8 = n9))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((Nat.succ n2) + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n2)) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0)) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n0))) → ((((∀ n6 : Nat, ((((n0 * n0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n1 = 0) → (n4 = n2)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((n1 * n6) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n5 = ((n0 * n0) + n3))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((n1 * n6) + n5) = ((n0 * n0) + n3)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → (n1 = n0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n4 = (n0 + n2))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n4) = (n0 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = (n1 + n2))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n5) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n3 = 0) → (n1 = n0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n4 = ((n0 * n0) + n2))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n4) = ((n0 * n0) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → (n5 = ((n1 * n1) + n2))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((n3 * n6) + n5) = ((n1 * n1) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n5)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n6) = n5)) → ((((∀ n10 : Nat, (((n5 + n10) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n6 = 0)) → False)) → False) → (((((n5 = 0) → (n7 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n5) → False)) → False) → (((∀ n10 : Nat, ((((n5 * n10) + n7) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (n11 * n11)) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n12) = (n11 * n11))) → ((((∀ n13 : Nat, ((((n11 * n11) + n13) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (n11 * n11)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((((((n5 = 0) → (n12 = ((n11 * n11) + n6))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n12) = ((n11 * n11) + n6)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)) → False)) → False) → False)) → False) → ((((n5 = 0) → (n9 = n8)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n5) → False)) → False) → (((∀ n10 : Nat, ((((n5 * n10) + n9) = n8) → False)) → False) → False)) → False)) → False)) → False)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, ((((n1 * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12)))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (n8 = n9))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (((Nat.succ n2) + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n2))) → (n3 = 0))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (n0 * n0))) → (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n0))) ∧ ((∃ n6 : Nat, (((n0 * n0) + n6) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n3 = 0))) → ((((n1 = 0) → (n4 = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) ∧ (∃ n6 : Nat, (((n1 * n6) + n4) = n2))))) → ((((n1 = 0) → (n5 = ((n0 * n0) + n3))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, (((n1 * n6) + n5) = ((n0 * n0) + n3)))))) → (n4 = n5))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n3 = 0) → (n1 = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n1) = n0))))) → ((((n3 = 0) → (n4 = (n0 + n2))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n4) = (n0 + n2)))))) → ((((n3 = 0) → (n5 = (n1 + n2))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n5) = (n1 + n2)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n3 = 0) → (n1 = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n1) = n0))))) → ((((n3 = 0) → (n4 = ((n0 * n0) + n2))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n4) = ((n0 * n0) + n2)))))) → ((((n3 = 0) → (n5 = ((n1 * n1) + n2))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (∃ n6 : Nat, (((n3 * n6) + n5) = ((n1 * n1) + n2)))))) → (n4 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → (((Nat.succ (Nat.succ 0)) + n6) = n5)) ∧ ((∃ n10 : Nat, ((n5 + n10) = (Nat.succ (Nat.succ 0)))) → (n6 = 0))) → ((((n5 = 0) → (n7 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n5)) ∧ (∃ n10 : Nat, (((n5 * n10) + n7) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → (((∃ n10 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n10) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ 0) * n3))) + n7)))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n10) * n1))) + n11)))) → (∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (n11 * n11))) → (((Nat.succ (Nat.succ 0)) + n12) = (n11 * n11))) ∧ ((∃ n13 : Nat, (((n11 * n11) + n13) = (Nat.succ (Nat.succ 0)))) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (n11 * n11))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n1))) + n12))))))))))) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ n10) * n3))) + n11)))) → (∃ n12 : Nat, ((((n5 = 0) → (n12 = ((n11 * n11) + n6))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n12) = ((n11 * n11) + n6)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n3))) + n12)))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n4) * n3))) + n9)))) → (((n5 = 0) → (n9 = n8)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n5)) ∧ (∃ n10 : Nat, (((n5 * n10) + n9) = n8)))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ n1)) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + (Nat.succ n1))))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n2) = n0))))) → ((((n1 = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (((n1 * n4) + n3) = n0))))) → (n2 = n3))))))))))))))))))) :=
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
