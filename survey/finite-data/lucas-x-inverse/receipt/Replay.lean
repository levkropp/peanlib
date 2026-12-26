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
  peanis_table% "v n6
z
= 0 1
v n3
v n5
= 3 4
imp 2 5
s 1
v n0
+ 7 8
v n7
= 9 10
bot
imp 11 12
all 13
imp 14 12
v n4
s 16
+ 17 8
= 18 10
imp 19 12
all 20
imp 21 12
* 10 8
+ 23 16
= 24 0
imp 25 12
all 26
imp 27 12
imp 28 12
imp 22 29
imp 30 12
imp 15 31
imp 32 12
imp 6 33
imp 34 12
v n2
= 36 16
imp 2 37
s 3
+ 39 8
= 40 10
imp 41 12
all 42
imp 43 12
+ 23 3
= 45 4
imp 46 12
all 47
imp 48 12
imp 49 12
imp 44 50
imp 51 12
imp 15 52
imp 53 12
imp 38 54
imp 55 12
v n1
+ 4 16
= 57 58
imp 2 59
s 36
+ 61 8
= 62 10
imp 63 12
all 64
imp 65 12
+ 23 36
+ 0 4
= 67 68
imp 69 12
all 70
imp 71 12
imp 72 12
imp 66 73
imp 74 12
imp 15 75
imp 76 12
imp 60 77
imp 78 12
+ 3 36
= 8 80
imp 2 81
s 57
+ 83 8
= 84 10
imp 85 12
all 86
imp 87 12
+ 23 57
+ 16 3
= 89 90
imp 91 12
all 92
imp 93 12
imp 94 12
imp 88 95
imp 96 12
imp 15 97
imp 98 12
imp 82 99
imp 100 12
= 57 8
imp 101 102
imp 79 103
imp 56 104
imp 35 105
all 106
all 107
all 108
all 109
all 110
all 111
all 112
* 4 16
= 57 114
imp 2 115
* 0 4
= 67 117
imp 118 12
all 119
imp 120 12
imp 121 12
imp 66 122
imp 123 12
imp 15 124
imp 125 12
imp 116 126
imp 127 12
* 3 36
= 8 129
imp 2 130
* 16 3
= 89 132
imp 133 12
all 134
imp 135 12
imp 136 12
imp 88 137
imp 138 12
imp 15 139
imp 140 12
imp 131 141
imp 142 12
imp 143 102
imp 128 144
imp 56 145
imp 35 146
all 147
all 148
all 149
all 150
all 151
all 152
all 153
= 57 1
= 8 36
imp 155 156
= 9 36
imp 158 12
all 159
imp 160 12
= 84 36
imp 162 12
all 163
imp 164 12
* 36 8
+ 166 57
= 167 3
imp 168 12
all 169
imp 170 12
imp 171 12
imp 165 172
imp 173 12
imp 161 174
imp 175 12
imp 157 176
imp 177 12
= 40 36
imp 179 12
all 180
imp 181 12
imp 182 156
imp 178 183
all 184
all 185
all 186
s 7
+ 188 8
= 189 16
imp 190 12
all 191
imp 192 12
= 9 16
imp 194 12
all 195
imp 196 12
+ 7 36
= 198 3
imp 197 199
+ 16 8
= 201 7
imp 202 12
all 203
imp 204 12
= 36 1
imp 205 206
imp 207 12
imp 200 208
imp 209 12
= 3 1
s 188
s 212
* 212 36
+ 213 214
= 57 215
imp 211 216
= 62 16
imp 218 12
all 219
imp 220 12
* 16 8
+ 222 36
* 212 3
+ 213 224
= 223 225
imp 226 12
all 227
imp 228 12
imp 229 12
imp 221 230
imp 231 12
imp 197 232
imp 233 12
imp 217 234
imp 235 12
* 188 36
+ 237 188
= 8 238
imp 211 239
= 84 16
imp 241 12
all 242
imp 243 12
+ 222 57
* 188 3
+ 246 188
= 245 247
imp 248 12
all 249
imp 250 12
imp 251 12
imp 244 252
imp 253 12
imp 197 254
imp 255 12
imp 240 256
imp 257 12
= 57 7
= 8 1
imp 260 12
imp 259 261
imp 262 12
imp 258 263
imp 236 264
imp 210 265
imp 193 266
all 267
all 268
all 269
all 270
imp 271 12
imp 187 272
imp 273 12
imp 274 12
imp 154 275
imp 276 12
imp 277 12
imp 113 278
imp 279 12"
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
= 221 5
imp 222 89
all 223
imp 224 89
= 25 69
imp 226 89
all 227
imp 228 89
imp 225 229
all 230
all 231
= 70 5
imp 233 89
all 234
imp 235 89
imp 197 113
imp 236 237
all 238
all 239
= 8 0
imp 241 89
all 242
imp 243 89
imp 244 196
all 245
* 117 1
= 247 17
imp 248 89
all 249
imp 250 89
= 247 18
imp 252 89
all 253
imp 254 89
= 247 5
imp 256 89
all 257
imp 258 89
imp 255 259
imp 251 260
all 261
all 262
all 263
imp 255 251
imp 259 265
all 266
all 267
all 268
+ 17 153
+ 0 247
= 270 271
imp 272 89
all 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 278 236
all 279
all 280
+ 17 132
v n5
* 283 5
+ 282 284
+ 17 117
* 283 1
+ 286 287
= 285 288
imp 289 89
all 290
imp 291 89
imp 292 89
all 293
imp 294 89
+ 132 284
+ 117 287
= 296 297
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 295 304
all 305
all 306
all 307
all 308
* 132 5
+ 117 310
* 132 1
+ 17 312
= 311 313
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
+ 17 310
+ 117 312
= 321 322
imp 323 89
all 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 320 329
all 330
all 331
all 332
imp 304 295
all 334
all 335
all 336
all 337
imp 236 278
all 339
all 340
+ 117 17
+ 342 312
= 311 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 259
imp 259 350
imp 352 89
imp 351 353
imp 354 89
all 355
all 356
all 357
+ 286 1
= 359 5
imp 360 89
all 361
imp 362 89
imp 191 363
imp 320 364
all 365
all 366
all 367
= 7 17
imp 369 89
all 370
imp 371 89
imp 205 372
all 373
all 374
+ 5 117
= 174 376
imp 377 89
all 378
imp 379 89
imp 380 113
imp 320 381
all 382
all 383
all 384
= 174 117
imp 386 89
all 387
imp 388 89
= 7 117
imp 390 89
all 391
imp 392 89
imp 393 109
imp 389 394
imp 320 395
all 396
all 397
all 398
+ 117 284
+ 17 287
= 400 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
= 296 401
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
imp 408 415
imp 304 416
all 417
all 418
all 419
all 420
imp 225 202
all 422
= 221 6
imp 424 89
all 425
imp 426 89
all 427
s 117
= 7 429
imp 430 89
all 431
imp 432 89
* 429 1
+ 434 5
= 435 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 433 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
+ 69 1
= 448 117
imp 449 89
imp 393 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 225 458
all 459
all 460
= 17 0
= 5 0
imp 462 463
= 221 117
imp 465 89
all 466
imp 467 89
= 7 132
imp 469 89
all 470
imp 471 89
* 117 17
+ 473 1
= 474 132
imp 475 89
imp 472 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 468 481
imp 482 89
imp 464 483
imp 484 89
imp 452 485
all 486
all 487
all 488
all 489
imp 463 196
= 221 17
imp 492 89
all 493
imp 494 89
imp 495 455
imp 496 89
imp 491 497
imp 498 89
imp 499 89
all 500
imp 501 89
all 502
all 503
s 132
+ 505 1
s 283
= 506 507
imp 508 89
all 509
imp 510 89
* 505 5
+ 512 117
= 513 283
* 505 1
+ 515 17
= 516 283
imp 517 209
imp 514 518
imp 511 519
all 520
all 521
all 522
all 523
all 524
all 525
+ 429 1
= 527 283
imp 528 89
all 529
imp 530 89
* 132 117
+ 532 17
= 533 283
imp 534 89
imp 531 535
imp 536 89
= 7 283
imp 538 89
all 539
imp 540 89
+ 310 1
= 542 283
imp 543 89
imp 541 544
imp 545 89
= 117 5
= 17 1
imp 548 89
imp 547 549
imp 550 89
imp 546 551
imp 537 552
all 553
all 554
all 555
all 556
all 557
all 558
= 1 117
imp 462 560
+ 247 5
= 562 132
imp 563 89
all 564
imp 565 89
imp 566 89
imp 393 567
imp 568 89
imp 468 569
imp 570 89
imp 561 571
imp 572 89
imp 573 452
imp 485 574
imp 468 575
all 576
all 577
all 578
all 579
imp 573 449
imp 485 581
all 582
all 583
all 584
all 585
= 1 17
imp 463 587
+ 70 5
= 589 117
imp 590 89
all 591
imp 592 89
imp 593 89
imp 372 594
imp 595 89
imp 495 596
imp 597 89
imp 588 598
imp 599 89
+ 132 247
= 270 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 600 608
all 609
all 610
all 611
+ 17 247
= 270 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
all 620
all 621
* 0 5
+ 117 623
+ 17 48
= 624 625
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 632 109
imp 109 632
imp 634 89
imp 633 635
imp 636 89
all 637
all 638
= 132 0
= 5 117
imp 640 641
= 221 283
imp 643 89
all 644
imp 645 89
= 174 283
imp 647 89
all 648
imp 649 89
+ 287 17
= 651 132
imp 652 89
all 653
imp 654 89
imp 655 89
imp 650 656
imp 657 89
imp 646 658
imp 659 89
imp 642 660
imp 661 89
imp 640 587
+ 287 5
= 664 117
imp 665 89
all 666
imp 667 89
imp 668 89
imp 541 669
imp 670 89
imp 646 671
imp 672 89
imp 663 673
imp 674 89
v n6
* 676 5
+ 283 677
* 676 1
+ 132 679
= 678 680
imp 681 89
all 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 109
imp 109 687
imp 689 89
imp 688 690
imp 691 89
imp 675 692
imp 662 693
all 694
all 695
all 696
all 697
all 698
+ 138 284
+ 342 287
= 700 701
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 304 708
all 709
all 710
all 711
all 712
+ 117 677
+ 17 679
= 714 715
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
+ 283 117
+ 723 677
+ 138 679
= 724 725
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 722 732
imp 687 733
all 734
all 735
all 736
all 737
all 738
= 676 0
= 117 283
imp 740 741
v n7
= 221 743
imp 744 89
all 745
imp 746 89
= 506 743
imp 748 89
all 749
imp 750 89
* 743 1
+ 752 132
= 753 676
imp 754 89
all 755
imp 756 89
imp 757 89
imp 751 758
imp 759 89
imp 747 760
imp 761 89
imp 742 762
imp 763 89
= 17 132
imp 740 765
= 527 743
imp 767 89
all 768
imp 769 89
+ 752 117
= 771 283
imp 772 89
all 773
imp 774 89
imp 775 89
imp 770 776
imp 777 89
imp 747 778
imp 779 89
imp 766 780
imp 781 89
+ 283 132
= 5 783
imp 740 784
= 174 743
imp 786 89
all 787
imp 788 89
+ 752 17
+ 676 283
= 790 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 747 798
imp 799 89
imp 785 800
imp 801 89
= 1 342
imp 740 803
= 7 743
imp 805 89
all 806
imp 807 89
+ 752 5
+ 132 117
= 809 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
imp 747 817
imp 818 89
imp 804 819
imp 820 89
imp 821 109
imp 802 822
imp 782 823
imp 764 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
+ 151 284
+ 473 287
= 833 834
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 304 841
all 842
all 843
all 844
all 845
* 17 132
+ 847 284
* 17 117
+ 849 287
= 848 850
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 304 857
all 858
all 859
all 860
all 861
* 283 117
+ 863 677
+ 151 679
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 722 872
imp 687 873
all 874
all 875
all 876
all 877
all 878
* 283 132
= 5 880
imp 740 881
* 676 283
= 790 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 789 888
imp 889 89
imp 747 890
imp 891 89
imp 882 892
imp 893 89
= 1 473
imp 740 895
= 809 532
imp 897 89
all 898
imp 899 89
imp 900 89
imp 808 901
imp 902 89
imp 747 903
imp 904 89
imp 896 905
imp 906 89
imp 907 109
imp 894 908
imp 782 909
imp 764 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
imp 462 641
+ 247 17
= 920 132
imp 921 89
all 922
imp 923 89
imp 924 89
imp 389 925
imp 926 89
imp 468 927
imp 928 89
imp 919 929
imp 930 89
imp 573 109
imp 931 932
all 933
all 934
all 935
all 936
imp 452 573
all 938
all 939
all 940
all 941
= 527 17
imp 943 89
all 944
imp 945 89
imp 946 587
imp 600 947
all 948
all 949
all 950
s 51
+ 952 1
= 953 132
imp 954 89
all 955
imp 956 89
= 221 132
imp 958 89
all 959
imp 960 89
+ 51 17
= 962 117
imp 961 963
= 133 51
imp 965 89
all 966
imp 967 89
imp 968 462
imp 969 89
imp 964 970
imp 971 89
= 117 0
s 952
s 974
* 974 17
+ 975 976
= 5 977
imp 973 978
= 174 132
imp 980 89
all 981
imp 982 89
+ 312 17
* 974 117
+ 975 985
= 984 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 983 991
imp 992 89
imp 961 993
imp 994 89
imp 979 995
imp 996 89
* 952 17
+ 998 952
= 1 999
imp 973 1000
+ 312 5
* 952 117
+ 1003 952
= 1002 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 472 1009
imp 1010 89
imp 961 1011
imp 1012 89
imp 1001 1013
imp 1014 89
= 5 51
imp 1016 197
imp 1017 89
imp 1015 1018
imp 997 1019
imp 972 1020
imp 957 1021
all 1022
all 1023
all 1024
all 1025
imp 1026 89
imp 951 1027
imp 1028 89
imp 1029 89
imp 918 1030
imp 1031 89
hyp
mp 832 1033 1033
mp 918 1033 1033
mp 951 1033 1033
mp 1026 1036 1033
intro 1037
mp 1029 1035 1038
intro 1039
mp 1032 1034 1040
intro 1041
intro 1042
= 51 977
imp 973 1044
+ 312 51
= 1046 986
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 957 1051
imp 1052 89
imp 961 1053
imp 1054 89
imp 1045 1055
imp 1056 89
= 17 986
imp 640 1058
+ 287 117
* 974 132
+ 975 1061
= 1060 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 531 1067
imp 1068 89
imp 646 1069
imp 1070 89
imp 1059 1071
imp 1072 89
= 1 986
imp 640 1074
= 664 1062
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 541 1080
imp 1081 89
imp 646 1082
imp 1083 89
imp 1075 1084
imp 1085 89
imp 1086 548
imp 1073 1087
= 283 0
= 5 1062
imp 1089 1090
= 221 676
imp 1092 89
all 1093
imp 1094 89
= 174 676
imp 1096 89
all 1097
imp 1098 89
+ 679 17
* 974 283
+ 975 1101
= 1100 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1099 1107
imp 1108 89
imp 1095 1109
imp 1110 89
imp 1091 1111
imp 1112 89
= 1 1062
imp 1089 1114
= 7 676
imp 1116 89
all 1117
imp 1118 89
+ 679 5
= 1120 1102
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1119 1125
imp 1126 89
imp 1095 1127
imp 1128 89
imp 1115 1129
imp 1130 89
imp 1131 109
imp 1113 1132
all 1133
= 5 1102
imp 462 1135
* 974 676
+ 975 1137
= 920 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 389 1143
imp 1144 89
imp 468 1145
imp 1146 89
imp 1136 1147
imp 1148 89
= 1 1102
imp 462 1150
= 562 1138
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 393 1156
imp 1157 89
imp 468 1158
imp 1159 89
imp 1151 1160
imp 1161 89
imp 1162 109
imp 1149 1163
all 1164
all 1165
spec 936 977 1033
spec 1166 117 1167
spec 1134 5 1168
spec 1088 51 1169
mp 997 1170 1033
* 117 974
+ 1172 51
= 1173 977
imp 1174 89
imp 957 1175
imp 1176 89
* 132 974
+ 1178 1
= 1179 986
imp 1180 89
imp 541 1181
imp 1182 89
imp 1183 1086
+ 284 1
= 1185 1062
imp 1186 89
imp 1119 1187
imp 1188 89
imp 1189 1131
all 1190
= 448 1102
imp 1192 89
imp 393 1193
imp 1194 89
imp 1195 1162
all 1196
all 1197
spec 941 977 1033
spec 1198 117 1199
spec 1191 974 1200
spec 1184 51 1201
mp 957 1033 1033
+ 1178 51
= 1204 1
* 974 962
+ 1206 51
+ 51 117
* 974 1208
+ 1209 51
= 1210 1
+ 17 17
+ 17 1212
+ 51 1213
+ 51 1214
+ 51 1215
+ 51 1216
= 986 1
+ 51 51
+ 51 1219
+ 51 1220
+ 1221 1213
+ 117 117
+ 117 1223
+ 1221 1224
= 1225 1
+ 1220 1213
+ 51 1227
+ 1220 1224
+ 51 1229
= 1230 221
= 1229 1
+ 1219 1213
+ 51 1233
+ 1219 1224
+ 51 1235
= 1236 221
+ 1219 1
+ 51 221
= 1238 1239
+ 51 5
+ 1241 1
+ 51 8
= 1242 1243
all 1244
spec 23 51 1033
spec 1245 51 1246
spec 1240 1213 1247
refl 1234
law 1249
subst 1237 1233 1215 1248 1250
+ 1220 1
+ 51 1238
= 1252 1253
spec 1245 1219 1246
spec 1254 1213 1255
subst 1232 1234 1216 1251 1256
refl 1228
law 1258
subst 1231 1227 1216 1257 1259
+ 1221 1
+ 51 1252
= 1261 1262
spec 1245 1220 1246
spec 1263 1213 1264
subst 1226 1228 1217 1260 1265
+ 1221 976
+ 1221 985
= 1268 1261
= 985 1
* 1220 17
* 1220 117
= 1272 1
* 51 17
* 1219 17
+ 1274 1275
* 51 117
* 1219 117
+ 1277 1278
= 1279 1
+ 17 1275
+ 117 1278
= 1282 118
= 1278 1
+ 1274 1274
+ 1277 1277
= 1286 1
+ 17 1274
+ 117 1277
= 1289 118
spec 56 17 1033
refl 1288
law 1292
subst 1290 1274 17 1291 1293
+ 1 1277
= 1286 1295
refl 1285
law 1297
subst 1296 1274 17 1291 1298
subst 1287 1288 1212 1294 1299
* 1219 1
+ 55 55
= 1301 1302
* 1241 1
+ 55 59
= 1304 1305
all 1306
spec 80 51 1033
spec 1307 51 1308
spec 1303 17 1309
subst 1284 1285 1212 1300 1310
refl 1281
law 1312
subst 1283 1275 1212 1311 1313
+ 1 1278
= 1279 1315
refl 1276
law 1317
subst 1316 1274 17 1291 1318
subst 1280 1281 1213 1314 1319
* 1220 1
+ 55 1301
= 1321 1322
spec 1307 1219 1308
spec 1323 17 1324
subst 1273 1276 1213 1320 1325
* 1 117
= 985 1327
= 974 1
+ 1219 51
spec 1240 51 1247
s 1219
= 1 1330
= 1330 1
+ 1219 0
s 1335
= 1336 198
add0 1219
law 1338
refl 1336
law 1340
subst 1337 1335 1219 1339 1341
addS 1219 0
law 1343
subst 1334 1336 1332 1342 1344
refl 1330
law 1346
subst 1333 1330 1332 1345 1347
= 974 198
= 1 1219
= 1219 1
+ 51 0
s 1352
= 1353 198
add0 51
law 1355
refl 1353
law 1357
subst 1354 1352 51 1356 1358
addS 51 0
law 1360
subst 1351 1353 952 1359 1361
refl 1219
law 1363
subst 1350 1219 952 1362 1364
refl 974
law 1366
subst 1349 952 1219 1365 1367
subst 1329 1332 1330 1348 1368
subst 1329 1330 1220 1331 1369
refl 976
law 1371
subst 1328 974 1220 1370 1372
subst 1270 1271 1213 1326 1373
refl 1267
law 1375
subst 1269 976 1213 1374 1376
+ 1 985
= 986 1378
= 975 1
+ 1220 51
= 1381 1
+ 51 1330
= 1383 221
refl 1383
law 1385
subst 1384 1330 1220 1331 1386
spec 1254 51 1255
subst 1382 1383 1221 1387 1388
s 1220
= 1 1381
+ 1220 0
s 1392
= 1393 198
add0 1220
law 1395
refl 1393
law 1397
subst 1394 1392 1220 1396 1398
addS 1220 0
law 1400
subst 1382 1393 1390 1399 1401
refl 1381
law 1403
subst 1391 1381 1390 1402 1404
= 975 198
refl 975
law 1407
subst 1406 974 1220 1370 1408
subst 1380 1390 1381 1405 1409
subst 1380 1381 1221 1389 1410
refl 977
law 1412
subst 1379 975 1221 1411 1413
subst 1218 1267 1222 1377 1414
subst 1218 1222 1217 1266 1415
subst 1074 977 1217 1416 1413
+ 1216 51
+ 51 1224
+ 51 1419
+ 51 1420
+ 1421 51
= 1422 1
+ 1215 51
+ 51 1424
+ 1420 51
+ 51 1426
= 1427 221
= 1426 1
+ 1214 51
+ 51 1430
+ 1419 51
+ 51 1432
= 1433 221
= 1432 1
+ 1213 51
+ 51 1436
+ 1224 51
+ 51 1438
= 1439 221
= 1438 1
+ 51 1212
+ 17 1442
+ 117 221
+ 51 118
= 1444 1445
+ 132 8
+ 5 133
= 1447 1448
all 1449
spec 34 17 1033
spec 1450 51 1451
spec 1446 1212 1452
+ 1212 51
+ 17 1454
+ 1223 51
+ 117 1456
= 1457 118
= 1456 1
+ 17 962
spec 1446 17 1452
+ 17 51
+ 17 1462
+ 117 51
+ 117 1464
= 1465 118
+ 1 117
= 118 1467
spec 15 17 1033
spec 1468 51 1469
refl 1463
law 1471
subst 1466 1462 962 1470 1472
+ 1223 1
+ 117 118
= 1474 1475
+ 132 5
+ 1477 1
= 1478 1447
all 1479
spec 23 17 1033
spec 1480 17 1481
spec 1476 51 1482
subst 1459 1463 1460 1473 1483
subst 1459 1460 1442 1461 1484
refl 1455
law 1486
subst 1458 1454 1442 1485 1487
+ 1224 1
+ 117 1474
= 1489 1490
spec 1480 1212 1481
spec 1491 51 1492
subst 1441 1455 1443 1488 1493
subst 1441 1443 1214 1453 1494
refl 1437
law 1496
subst 1440 1436 1214 1495 1497
+ 1419 1
+ 51 1489
= 1499 1500
spec 1245 1213 1246
spec 1501 51 1502
subst 1435 1437 1215 1498 1503
refl 1431
law 1505
subst 1434 1430 1215 1504 1506
+ 1420 1
+ 51 1499
= 1508 1509
spec 1245 1214 1246
spec 1510 51 1511
subst 1429 1431 1216 1507 1512
refl 1425
law 1514
subst 1428 1424 1216 1513 1515
+ 1421 1
+ 51 1508
= 1517 1518
spec 1245 1215 1246
spec 1519 51 1520
subst 1423 1425 1217 1516 1521
+ 1 51
= 1210 1523
= 1209 1
* 1220 962
* 1220 1208
= 1527 1
+ 51 1442
+ 962 1529
+ 51 1223
+ 51 1531
+ 1208 1532
= 1533 1
+ 17 1529
+ 51 1535
+ 117 1532
+ 51 1537
= 1538 221
= 1537 1
+ 51 1443
+ 117 1531
+ 51 1542
= 1543 221
refl 1541
law 1545
subst 1544 1443 1214 1453 1546
spec 1446 1442 1452
subst 1540 1541 1215 1547 1548
refl 1536
law 1550
subst 1539 1535 1215 1549 1551
+ 1208 1
= 1553 1445
spec 1245 17 1246
spec 1554 1529 1555
subst 1534 1536 1216 1552 1556
* 51 962
* 1219 962
+ 1558 1559
* 51 1208
* 1219 1208
+ 1561 1562
= 1563 1
+ 962 1559
+ 1208 1562
= 1566 1553
= 1562 1
+ 962 962
+ 1208 1208
= 1570 1
+ 51 1460
+ 117 1208
+ 51 1573
= 1574 221
refl 1572
law 1576
subst 1575 1460 1442 1461 1577
spec 1554 962 1555
subst 1571 1572 1529 1578 1579
+ 1558 1558
+ 1561 1561
= 1582 1
+ 962 1558
+ 1208 1561
= 1585 1553
= 1561 1
* 51 51
+ 1588 1274
+ 1588 1277
= 1590 1
+ 51 1274
+ 51 1277
= 1593 221
refl 1592
law 1595
subst 1594 1274 17 1291 1596
= 1590 1295
spec 56 51 1033
refl 1589
law 1600
subst 1598 1588 51 1599 1601
subst 1591 1592 962 1597 1602
* 51 221
+ 1588 55
= 1604 1605
* 51 8
* 51 5
+ 1608 55
= 1607 1609
all 1610
spec 74 51 1033
spec 1611 51 1612
spec 1606 17 1613
subst 1587 1589 962 1603 1614
refl 1584
law 1616
subst 1586 1558 962 1615 1617
+ 1 1561
= 1582 1619
refl 1581
law 1621
subst 1620 1558 962 1615 1622
subst 1583 1584 1569 1618 1623
spec 1303 962 1309
subst 1568 1581 1569 1624 1625
subst 1568 1569 1529 1580 1626
refl 1565
law 1628
subst 1567 1559 1529 1627 1629
+ 1 1562
= 1563 1631
refl 1560
law 1633
subst 1632 1558 962 1615 1634
subst 1564 1565 1530 1630 1635
spec 1323 962 1324
subst 1528 1560 1530 1636 1637
subst 1528 1530 1216 1557 1638
* 1 1208
= 1209 1640
refl 1206
law 1642
subst 1641 974 1220 1370 1643
subst 1525 1526 1216 1639 1644
refl 1207
law 1646
subst 1524 1206 1216 1645 1647
subst 1211 1418 1217 1522 1648
subst 1211 1217 977 1417 1649
* 1 974
+ 1651 51
= 1652 1210
= 1 132
= 1 1208
mp 964 1033 1033
intro 1656
intro 1657
mp 971 1033 1658
intro 1659
dne 1660
= 221 952
imp 1662 89
all 1663
imp 1664 89
= 953 5
imp 1666 89
all 1667
imp 1668 89
imp 1669 225
imp 1665 1670
imp 113 225
imp 495 1672
all 1673
spec 130 51 1033
spec 1674 952 1675
spec 1671 117 1676
spec 107 51 1033
mp 1665 1677 1678
mp 957 1679 1033
mp 961 1661 1680
refl 962
law 1682
subst 1655 962 117 1681 1683
refl 117
law 1685
subst 1654 117 962 1684 1686
* 1208 974
+ 1688 51
= 1689 1
= 1 1210
subst 1691 1207 1217 1649 1647
= 1689 1523
* 962 974
= 1688 1
* 962 1220
* 1208 1220
= 1697 1
* 51 1220
* 17 1220
+ 1699 1700
* 117 1220
+ 1699 1702
= 1703 1
+ 1220 1700
+ 1220 1702
= 1706 1252
= 1702 1
* 17 51
* 17 1219
+ 1709 1710
* 117 51
* 117 1219
+ 1712 1713
= 1714 1
+ 17 1710
+ 117 1713
= 1717 118
= 1713 1
+ 1709 1709
+ 1712 1712
= 1721 1
+ 17 1709
+ 117 1712
= 1724 118
spec 53 17 1033
refl 1723
law 1727
subst 1725 1709 17 1726 1728
+ 1 1712
= 1721 1730
refl 1720
law 1732
subst 1731 1709 17 1726 1733
subst 1722 1723 1212 1729 1734
* 117 221
+ 1712 247
= 1736 1737
* 132 8
+ 310 312
= 1739 1740
all 1741
spec 74 17 1033
spec 1742 51 1743
spec 1738 51 1744
subst 1719 1720 1212 1735 1745
refl 1716
law 1747
subst 1718 1710 1212 1746 1748
+ 1 1713
= 1714 1750
refl 1711
law 1752
subst 1751 1709 17 1726 1753
subst 1715 1716 1213 1749 1754
spec 1738 1219 1744
subst 1708 1711 1213 1755 1756
refl 1705
law 1758
subst 1707 1700 1213 1757 1759
+ 1 1702
= 1703 1761
= 1699 1
* 51 1219
+ 1588 1764
= 1765 1
+ 51 1764
= 1767 221
= 1764 1
+ 1588 1588
= 1770 1
+ 51 1588
= 1772 221
refl 1772
law 1774
subst 1773 1588 51 1599 1775
+ 1 1588
= 1770 1777
refl 1770
law 1779
subst 1778 1588 51 1599 1780
subst 1771 1772 1219 1776 1781
spec 1606 51 1613
subst 1769 1770 1219 1782 1783
refl 1767
law 1785
subst 1768 1764 1219 1784 1786
+ 1 1764
= 1765 1788
refl 1765
law 1790
subst 1789 1588 51 1599 1791
subst 1766 1767 1220 1787 1792
spec 1606 1219 1613
subst 1763 1765 1220 1793 1794
refl 1701
law 1796
subst 1762 1699 1220 1795 1797
subst 1704 1705 1227 1760 1798
* 1208 1
+ 55 247
= 1800 1801
spec 1307 17 1308
spec 1802 1220 1803
subst 1698 1701 1227 1799 1804
subst 1698 1227 1216 1257 1805
= 1688 1800
refl 1694
law 1808
subst 1807 974 1220 1370 1809
subst 1695 1696 1216 1806 1810
+ 1694 51
refl 1812
law 1813
subst 1693 1694 1216 1811 1814
subst 1690 1418 1217 1522 1815
subst 1690 1217 1207 1692 1816
subst 1653 962 117 1687 1817
subst 1205 1207 977 1650 1818
mp 1174 1203 1819
intro 1820
mp 1177 1202 1821
mp 1057 1171 1822
mp 1016 1033 1823
= 0 999
imp 973 1825
+ 312 0
= 1827 1004
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 961 1832
imp 1833 89
imp 961 1834
imp 1835 89
imp 1826 1836
imp 1837 89
= 5 1004
imp 640 1839
* 952 132
+ 1841 952
= 651 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 650 1847
imp 1848 89
imp 646 1849
imp 1850 89
imp 1840 1851
imp 1852 89
= 1 1004
imp 640 1854
= 664 1842
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 541 1860
imp 1861 89
imp 646 1862
imp 1863 89
imp 1855 1864
imp 1865 89
imp 1866 109
imp 1853 1867
= 5 1842
imp 1089 1869
* 952 283
+ 1871 952
= 1100 1872
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1099 1877
imp 1878 89
imp 1095 1879
imp 1880 89
imp 1870 1881
imp 1882 89
= 1 1842
imp 1089 1884
= 1120 1872
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1119 1890
imp 1891 89
imp 1095 1892
imp 1893 89
imp 1885 1894
imp 1895 89
imp 1896 109
imp 1883 1897
all 1898
= 5 1872
imp 462 1900
* 952 676
+ 1902 952
= 920 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 389 1908
imp 1909 89
imp 468 1910
imp 1911 89
imp 1901 1912
imp 1913 89
= 1 1872
imp 462 1915
= 562 1903
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 393 1921
imp 1922 89
imp 468 1923
imp 1924 89
imp 1916 1925
imp 1926 89
imp 1927 109
imp 1914 1928
all 1929
all 1930
spec 936 999 1033
spec 1931 117 1932
spec 1899 1 1933
spec 1868 0 1934
mp 1015 1935 1033
* 117 952
+ 1937 0
= 1938 999
imp 1939 89
imp 961 1940
imp 1941 89
* 132 952
+ 1943 1
= 1944 1004
imp 1945 89
imp 541 1946
imp 1947 89
imp 1948 1866
= 1185 1842
imp 1950 89
imp 1119 1951
imp 1952 89
imp 1953 1896
all 1954
= 448 1872
imp 1956 89
imp 393 1957
imp 1958 89
imp 1959 1927
all 1960
all 1961
spec 941 999 1033
spec 1962 117 1963
spec 1955 952 1964
spec 1949 0 1965
spec 427 51 1033
mp 1665 1677 1967
mp 957 1968 1033
mp 961 1033 1969
+ 1943 0
= 1971 1
= 1943 1
* 952 962
* 952 1208
= 1975 1
= 1004 1
+ 1212 1219
+ 1223 1219
= 1979 1
+ 51 962
+ 17 1981
+ 51 1208
+ 117 1983
= 1984 1
spec 1446 962 1452
subst 1985 1572 1529 1578 1986
+ 17 1219
+ 17 1988
+ 117 1219
+ 117 1990
= 1991 118
= 1990 1
+ 51 1462
+ 51 1464
= 1995 221
refl 1994
law 1997
subst 1996 1462 962 1470 1998
spec 1446 51 1452
subst 1993 1994 1981 1999 2000
refl 1989
law 2002
subst 1992 1988 1981 2001 2003
spec 1476 1219 1482
subst 1980 1989 1982 2004 2005
subst 1980 1982 1529 1987 2006
+ 1212 952
+ 1223 952
= 2009 1474
refl 2008
law 2011
subst 2010 952 1219 1365 2012
+ 1 952
= 1004 2014
= 1003 1
= 1003 1327
refl 998
law 2018
subst 2017 952 1219 1365 2019
subst 2016 1275 1212 1311 2020
refl 999
law 2022
subst 2015 998 1212 2021 2023
subst 1977 2008 1978 2013 2024
subst 1977 1978 1529 2007 2025
subst 1854 999 1529 2026 2023
= 1975 1640
refl 1974
law 2029
subst 2028 952 1219 1365 2030
subst 1976 1559 1529 1627 2031
subst 1976 1529 999 2027 2032
* 1 952
= 2034 1975
* 1208 952
= 2036 1
= 1 1975
subst 2038 1974 1529 2032 2030
* 962 1219
* 1208 1219
= 2041 1
+ 1219 1212
spec 1240 1212 1247
+ 1764 1710
+ 1764 1713
= 2046 1
+ 1219 1710
+ 1219 1713
= 2049 1238
refl 2048
law 2051
subst 2050 1710 1212 1746 2052
= 2046 1750
refl 2045
law 2055
subst 2054 1764 1219 1784 2056
subst 2047 2048 2043 2053 2057
spec 1802 1219 1803
subst 2042 2045 2043 2058 2059
subst 2042 2043 1529 2044 2060
= 2036 1800
* 962 952
refl 2063
law 2064
subst 2062 952 1219 1365 2065
subst 2037 2040 1529 2061 2066
subst 2037 1529 1974 2039 2067
subst 2035 962 117 1687 2068
subst 1973 1974 999 2033 2069
= 1 1943
* 132 1219
= 2072 1
* 132 51
+ 2074 2074
= 2075 1
+ 132 2074
= 2077 133
spec 53 117 1033
refl 1724
law 2080
subst 2078 1712 117 2079 2081
+ 1 2074
= 2075 2083
refl 1721
law 2085
subst 2084 1712 117 2079 2086
subst 2076 1724 1223 2082 2087
* 132 221
+ 2074 312
= 2089 2090
* 283 8
+ 284 287
= 2092 2093
all 2094
spec 74 117 1033
spec 2095 51 2096
spec 2091 51 2097
subst 2073 1721 1223 2088 2098
= 1943 312
refl 1937
law 2101
subst 2100 952 1219 1365 2102
subst 1973 1713 1223 2099 2103
subst 2071 1937 1223 2104 2102
+ 1223 0
add0 1223
law 2107
+ 1 0
= 1971 2109
refl 1938
law 2111
subst 2110 1937 1223 2104 2112
subst 1972 2106 1223 2108 2113
subst 1972 1223 1937 2105 2114
subst 1972 1937 999 2070 2115
mp 1939 1970 2116
intro 2117
mp 1942 1966 2118
mp 1838 1936 2119
mp 196 1824 2120
intro 2121
intro 2122
intro 2123
intro 2124
intro 2125
gen 2126
gen 2127
gen 2128
gen 2129
mp 1026 1043 2130
intro 2131
= 17 17
imp 463 2133
+ 70 117
= 2135 117
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 946 2140
imp 2141 89
imp 495 2142
imp 2143 89
imp 2134 2144
imp 2145 89
= 5 132
imp 973 2147
= 984 283
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 983 2153
imp 2154 89
imp 961 2155
imp 2156 89
imp 2148 2157
imp 2158 89
imp 973 1654
= 1002 283
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 472 2165
imp 2166 89
imp 961 2167
imp 2168 89
imp 2160 2169
imp 2170 89
imp 2171 109
imp 2159 2172
all 2173
= 5 283
imp 462 2175
= 920 676
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 389 2181
imp 2182 89
imp 468 2183
imp 2184 89
imp 2176 2185
imp 2186 89
= 1 283
imp 462 2188
= 562 676
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 393 2194
imp 2195 89
imp 468 2196
imp 2197 89
imp 2189 2198
imp 2199 89
imp 2200 109
imp 2187 2201
all 2202
all 2203
spec 936 17 1033
spec 2204 5 2205
spec 2174 1 2206
spec 933 17 2207
mp 600 2208 1033
* 5 0
+ 2210 17
= 2211 17
imp 2212 89
imp 946 2213
imp 2214 89
* 17 0
+ 2216 1
= 2217 117
imp 2218 89
imp 393 2219
imp 2220 89
imp 2221 573
+ 153 1
= 2223 132
imp 2224 89
imp 472 2225
imp 2226 89
imp 2227 2171
all 2228
= 448 283
imp 2230 89
imp 393 2231
imp 2232 89
imp 2233 2200
all 2234
all 2235
spec 941 17 1033
spec 2236 5 2237
spec 2229 0 2238
spec 2222 17 2239
mp 946 1033 1033
+ 2216 117
= 2242 1
+ 0 17
spec 3 17 1033
= 2242 1467
mul0 5
law 2247
refl 2211
law 2249
subst 2246 2210 0 2248 2250
subst 2243 2244 17 2245 2251
mp 2212 2241 2252
intro 2253
mp 2215 2240 2254
mp 2146 2209 2255
intro 2256
intro 2257
gen 2258
gen 2259
gen 2260
mp 951 2132 2261
intro 2262
= 0 17
= 0 1
imp 2265 89
imp 225 2266
spec 194 0 1033
spec 2267 17 2268
= 221 173
imp 2270 89
all 2271
imp 2272 89
imp 191 225
imp 2273 2274
spec 1674 198 1675
spec 2275 17 2276
imp 102 427
spec 180 0 1033
spec 2278 1 2279
spec 102 1 1033
mp 102 2280 2281
mp 427 2277 2282
mp 393 1033 1033
intro 2284
intro 2285
mp 451 1033 2286
intro 2287
dne 2288
mp 393 2283 2289
mp 468 2269 2290
refl 17
law 2292
subst 560 17 0 1033 2293
mp 2264 2291 2294
intro 2295
dne 2296
intro 2297
mp 561 1033 2298
mp 393 1033 2289
spec 564 5 1033
mp 449 1033 1033
intro 2302
intro 2303
mp 451 1033 2304
intro 2305
dne 2306
mp 449 2301 2307
intro 2308
mp 566 2300 2309
intro 2310
intro 2311
mp 570 2299 2312
intro 2313
intro 2314
gen 2315
gen 2316
gen 2317
gen 2318
mp 942 2263 2319
intro 2320
imp 462 89
= 527 132
imp 2323 89
all 2324
imp 2325 89
imp 2326 922
imp 2327 89
= 117 17
imp 531 2150
imp 2330 89
imp 2329 89
imp 109 2332
= 506 283
imp 2334 89
all 2335
imp 2336 89
+ 310 117
= 2338 283
imp 2339 89
imp 2337 2340
imp 2341 89
+ 507 1
= 2343 676
imp 2344 89
all 2345
imp 2346 89
* 283 17
+ 2348 132
= 2349 676
imp 2350 89
imp 2347 2351
imp 2352 89
= 1185 676
imp 2354 89
imp 1119 2355
imp 2356 89
= 132 1
imp 2358 89
imp 37 2359
imp 2360 89
imp 2357 2361
imp 2353 2362
s 676
+ 2364 1
= 2365 743
imp 2366 89
all 2367
imp 2368 89
* 676 117
+ 2370 283
= 2371 743
imp 2372 89
imp 2369 2373
imp 2374 89
+ 677 1
= 2376 743
imp 2377 89
imp 808 2378
imp 2379 89
= 283 1
imp 2381 89
imp 547 2382
imp 2383 89
imp 2380 2384
imp 2375 2385
all 2386
v n8
= 527 2388
imp 2389 89
all 2390
imp 2391 89
* 743 132
+ 2393 17
= 2394 2388
imp 2395 89
imp 2392 2396
imp 2397 89
= 7 2388
imp 2399 89
all 2400
imp 2401 89
* 743 5
+ 2403 1
= 2404 2388
imp 2405 89
imp 2402 2406
imp 2407 89
= 132 5
imp 2409 549
imp 2410 89
imp 2408 2411
imp 2398 2412
all 2413
all 2414
v n9
= 527 2416
imp 2417 89
all 2418
imp 2419 89
* 2388 117
+ 2421 17
= 2422 2416
imp 2423 89
imp 2420 2424
imp 2425 89
= 7 2416
imp 2427 89
all 2428
imp 2429 89
* 2388 5
+ 2431 1
= 2432 2416
imp 2433 89
imp 2430 2434
imp 2435 89
imp 2436 551
imp 2426 2437
all 2438
all 2439
all 2440
v n10
= 533 2442
imp 2443 89
imp 531 2444
imp 2445 89
= 542 2442
imp 2447 89
imp 541 2448
imp 2449 89
imp 2450 551
imp 2446 2451
all 2452
all 2453
all 2454
all 2455
spec 558 283 1033
spec 2456 132 2457
spec 2441 5 2458
spec 2415 117 2459
spec 2387 1 2460
spec 2363 17 2461
mp 2342 2462 1033
mp 2331 2463 1033
mp 2329 1033 1033
intro 2465
intro 2466
mp 2333 2464 2467
intro 2468
dne 2469
intro 2470
mp 531 1033 1033
mp 2149 2472 1033
intro 2473
mp 2331 2471 2474
mp 2329 1033 2475
intro 2476
gen 2477
mp 2151 1033 2478
intro 2479
dne 2480
intro 2481
mp 2152 1033 1033
intro 2483
intro 2484
mp 2154 1033 2485
intro 2486
dne 2487
mp 2152 2482 2488
intro 2489
mp 983 1033 1033
intro 2491
intro 2492
mp 2154 1033 2493
intro 2494
dne 2495
mp 983 2490 2496
intro 2497
mp 2156 1033 1033
intro 2499
intro 2500
mp 2158 1033 2501
intro 2502
dne 2503
= 0 117
imp 2505 89
= 2 132
imp 2507 89
all 2508
imp 2509 89
imp 2266 225
imp 102 2511
spec 215 0 1033
spec 2512 117 2513
spec 102 117 1033
mp 2510 2514 2515
refl 0
law 2517
subst 196 0 117 1033 2518
mp 973 1033 2519
intro 2520
mp 2506 2516 2521
mp 961 2504 2522
mp 2155 2498 2523
intro 2524
mp 2326 1033 1033
mp 921 2526 1033
intro 2527
mp 2328 2525 2528
mp 37 1033 2529
intro 2530
gen 2531
mp 923 1033 2532
intro 2533
dne 2534
intro 2535
mp 924 1033 1033
intro 2537
intro 2538
mp 926 1033 2539
intro 2540
dne 2541
mp 924 2536 2542
intro 2543
mp 389 1033 1033
intro 2545
intro 2546
mp 926 1033 2547
intro 2548
dne 2549
mp 389 2544 2550
intro 2551
mp 928 1033 1033
intro 2553
intro 2554
mp 930 1033 2555
intro 2556
dne 2557
imp 2264 89
= 2 117
imp 2560 89
all 2561
imp 2562 89
spec 2512 17 2513
spec 102 17 1033
mp 2563 2564 2565
subst 196 0 17 1033 2518
mp 462 1033 2567
intro 2568
mp 2559 2566 2569
mp 468 2558 2570
mp 927 2552 2571
mp 109 1033 2572
intro 2573
= 1 5
mp 561 1033 1033
intro 2576
intro 2577
mp 572 1033 2578
intro 2579
dne 2580
mp 462 2581 1033
refl 1
law 2583
subst 2575 1 117 2582 2584
mp 919 1033 1033
intro 2586
intro 2587
mp 930 1033 2588
intro 2589
dne 2590
mp 462 2591 1033
subst 548 117 1 2585 2592
mp 109 1033 2593
intro 2594
mp 2322 2574 2595
intro 2596
dne 2597
intro 2598
intro 2599
gen 2600
gen 2601
gen 2602
gen 2603
mp 937 2321 2604
intro 2605
+ 880 2431
* 743 676
* 2388 1
+ 2608 2609
= 2607 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 2575
imp 2575 2617
imp 2619 89
imp 2618 2620
= 743 0
= 5 532
imp 2622 2623
= 221 2388
imp 2625 89
all 2626
imp 2627 89
= 174 2388
imp 2629 89
all 2630
imp 2631 89
+ 2609 17
= 2633 880
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2632 2638
imp 2639 89
imp 2628 2640
imp 2641 89
imp 2624 2642
imp 2643 89
= 1 883
imp 2622 2645
+ 2609 5
= 2647 2608
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2402 2652
imp 2653 89
imp 2628 2654
imp 2655 89
imp 2646 2656
imp 2657 89
* 2416 5
+ 883 2659
* 2388 743
* 2416 1
+ 2661 2662
= 2660 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 109
imp 109 2670
imp 2672 89
imp 2671 2673
imp 2674 89
imp 2658 2675
imp 2644 2676
= 2388 0
imp 2678 881
= 221 2416
imp 2680 89
all 2681
imp 2682 89
= 174 2416
imp 2684 89
all 2685
imp 2686 89
+ 2662 17
= 2688 883
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 2683 2695
imp 2696 89
imp 2679 2697
imp 2698 89
= 1 2608
imp 2678 2700
+ 2662 5
= 2702 2661
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2430 2707
imp 2708 89
imp 2683 2709
imp 2710 89
imp 2701 2711
imp 2712 89
* 2442 5
+ 2608 2714
* 2416 2388
* 2442 1
+ 2716 2717
= 2715 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 109
imp 109 2725
imp 2727 89
imp 2726 2728
imp 2729 89
imp 2713 2730
imp 2699 2731
all 2732
= 2416 0
= 5 883
imp 2734 2735
= 221 2442
imp 2737 89
all 2738
imp 2739 89
= 174 2442
imp 2741 89
all 2742
imp 2743 89
+ 2717 17
= 2745 2608
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2744 2750
imp 2751 89
imp 2740 2752
imp 2753 89
imp 2736 2754
imp 2755 89
imp 2734 587
= 7 2442
imp 2758 89
all 2759
imp 2760 89
+ 2717 5
= 2762 117
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2740 2769
imp 2770 89
imp 2757 2771
imp 2772 89
v n11
* 2774 5
+ 2661 2775
* 2774 1
+ 132 2777
= 2776 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 109
imp 109 2785
imp 2787 89
imp 2786 2788
imp 2789 89
imp 2773 2790
imp 2756 2791
all 2792
all 2793
= 2442 0
imp 2795 641
= 221 2774
imp 2797 89
all 2798
imp 2799 89
= 174 2774
imp 2801 89
all 2802
imp 2803 89
+ 2777 17
= 2805 132
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
imp 2800 2812
imp 2813 89
imp 2796 2814
imp 2815 89
imp 2795 587
= 7 2774
imp 2818 89
all 2819
imp 2820 89
+ 2777 5
= 2822 117
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2800 2829
imp 2830 89
imp 2817 2831
imp 2832 89
v n12
* 2834 5
+ 283 2835
* 2834 1
+ 132 2837
= 2836 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 109
imp 109 2845
imp 2847 89
imp 2846 2848
imp 2849 89
imp 2833 2850
imp 2816 2851
all 2852
all 2853
all 2854
spec 698 676 1033
spec 2855 473 2856
spec 2794 880 2857
spec 2733 1 2858
spec 2677 5 2859
mp 907 2860 1033
mp 894 2861 1033
mp 2618 1033 1033
intro 2863
intro 2864
mp 2621 2862 2865
intro 2866
dne 2867
+ 132 2431
+ 676 2609
= 2869 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
+ 283 2431
+ 743 2609
= 2878 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
+ 676 2659
+ 2388 2662
= 2887 2888
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
+ 283 2659
+ 17 2662
= 2896 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
* 2388 17
+ 2905 2662
= 2660 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2904 2913
imp 2895 2914
+ 743 2714
+ 2416 2717
= 2916 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
+ 117 2714
+ 17 2717
= 2925 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
* 743 117
+ 2934 2714
* 2416 17
+ 2936 2717
= 2935 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2933 2944
imp 2924 2945
all 2946
+ 2388 2775
= 2948 2778
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
+ 117 2775
+ 17 2777
= 2956 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
+ 2421 2775
+ 151 2777
= 2965 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2964 2973
imp 2955 2974
all 2975
all 2976
+ 117 2835
+ 17 2837
= 2978 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
+ 863 2835
+ 151 2837
= 2987 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2986 2995
imp 2845 2996
all 2997
all 2998
all 2999
spec 878 676 1033
spec 3000 117 3001
spec 2977 283 3002
spec 2947 17 3003
spec 2915 132 3004
= 1 676
imp 2622 3006
= 2647 743
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 2402 3012
imp 3013 89
imp 2628 3014
imp 3015 89
imp 3007 3016
imp 3017 89
+ 17 2659
= 3019 2888
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3018 3026
= 1 743
imp 463 3028
= 589 2388
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 372 3034
imp 3035 89
imp 495 3036
imp 3037 89
imp 3029 3038
imp 3039 89
+ 2416 247
= 270 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3040 3048
all 3049
spec 611 283 1033
spec 3050 676 3051
spec 3027 117 3052
mp 764 3053 1033
mp 2886 3005 3054
imp 2622 2188
= 2647 676
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 2402 3061
imp 3062 89
imp 2628 3063
imp 3064 89
imp 3056 3065
imp 3066 89
+ 743 2662
= 3019 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3067 3075
imp 463 3006
= 589 743
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 372 3082
imp 3083 89
imp 495 3084
imp 3085 89
imp 3077 3086
imp 3087 89
+ 2388 247
= 270 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3088 3096
all 3097
spec 611 132 1033
spec 3098 676 3099
spec 3076 17 3100
mp 782 3101 1033
mp 2877 3055 3102
mp 2617 2868 3103
subst 2575 1 5 3104 2584
intro 3105
intro 3106
intro 3107
intro 3108
gen 3109
gen 3110
gen 3111
gen 3112
gen 3113
gen 3114
gen 3115
mp 918 2606 3116
intro 3117
+ 532 677
= 3119 865
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
+ 532 679
= 864 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
* 676 132
+ 3135 2403
+ 880 752
= 3136 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
+ 880 2403
+ 17 752
= 3145 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
= 3136 3146
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3153 3160
imp 3144 3161
* 743 283
+ 3163 2431
+ 117 2609
= 3164 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
+ 117 2431
+ 17 2609
= 3173 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 3164 3174
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3181 3188
imp 3172 3189
all 3190
+ 132 2659
+ 117 2662
= 3192 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
+ 117 2659
= 3201 2897
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
= 3192 2897
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3208 3215
imp 3200 3216
all 3217
all 3218
spec 420 132 1033
spec 3219 153 3220
spec 3191 69 3221
spec 3162 70 3222
+ 676 2403
+ 283 752
= 3224 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
* 676 17
+ 3233 2403
+ 2348 752
= 3234 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3232 3242
+ 743 2431
= 3244 3165
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
* 743 17
+ 3252 2431
+ 473 2609
= 3253 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3251 3261
all 3262
+ 151 2659
+ 473 2662
= 3264 3265
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3200 3272
all 3273
all 3274
spec 845 132 1033
spec 3275 117 3276
spec 3263 17 3277
spec 3243 5 3278
mp 687 3279 1033
mp 3134 3223 3280
+ 132 2403
+ 117 752
= 3282 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
+ 847 2403
+ 849 752
= 3291 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3290 3299
= 2878 3165
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
* 17 283
+ 3308 2431
+ 849 2609
= 3309 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3307 3317
all 3318
+ 847 2659
+ 849 2662
= 3320 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3200 3328
all 3329
all 3330
spec 861 132 1033
spec 3331 5 3332
spec 3319 1 3333
spec 3300 17 3334
mp 722 3335 1033
mp 3126 3281 3336
intro 3337
intro 3338
gen 3339
gen 3340
gen 3341
gen 3342
gen 3343
mp 879 3118 3344
intro 3345
* 117 283
+ 3347 677
* 117 132
+ 3349 679
= 3348 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
* 132 676
+ 3358 2403
* 132 283
+ 3360 752
= 3359 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
* 676 473
+ 3347 3369
= 3370 3350
imp 3371 89
all 3372
imp 3373 89
spec 3366 69 1033
* 283 69
+ 847 3376
* 283 70
+ 849 3378
= 3377 3379
spec 3372 70 1033
= 3370 1
* 17 296
+ 283 3233
* 117 3384
= 3385 1
* 17 297
+ 132 677
* 117 3388
= 3389 1
* 1 3308
+ 3391 849
* 676 153
+ 3349 3393
= 1 3394
= 3394 1
+ 849 3391
+ 3349 1
+ 1 3349
= 3398 3399
spec 15 849 1033
spec 3400 3391 3401
= 3394 3398
= 3393 1
* 1 17
* 283 3405
* 5 117
* 676 3407
= 3408 1
* 1 2348
* 5 2370
= 3411 59
* 1 676
= 679 3413
spec 66 283 1033
spec 3414 17 3415
refl 3410
law 3417
subst 3412 2348 3308 3416 3418
* 1 283
* 3420 17
* 5 676
* 3422 1
* 5 679
= 3423 3424
spec 86 1 1033
spec 85 283 3426
spec 3425 17 3427
* 287 17
* 677 117
= 3430 1327
spec 3414 1 3415
refl 3429
law 3433
subst 3431 287 3420 3432 3434
= 1 3430
* 677 1
* 676 59
= 3437 3438
* 2403 1
* 743 59
= 3440 3441
all 3442
spec 86 283 1033
spec 3443 1 3444
spec 3439 17 3445
subst 3436 3429 3406 3446 3434
subst 3409 3429 3421 3435 3447
subst 3409 3421 3410 3428 3448
subst 3409 3410 3391 3419 3449
= 3393 679
= 247 1327
spec 66 17 1033
spec 3452 1 3453
refl 3378
law 3455
subst 3451 70 3405 3454 3456
subst 3404 3406 3391 3450 3457
refl 3379
law 3459
subst 3403 3378 3391 3458 3460
subst 3396 3397 3392 3402 3461
subst 3395 3379 3392 3462 3460
+ 3420 117
* 17 3464
+ 3422 132
* 117 3466
= 3467 1
* 17 3420
+ 3469 849
* 117 3422
+ 3471 3349
= 3472 3399
= 3471 1
* 3405 283
* 3407 1
* 5 247
= 3476 3477
spec 85 17 3426
spec 3478 283 3479
* 70 283
* 153 676
= 3482 3413
refl 3481
law 3484
subst 3483 70 3405 3454 3485
= 1 3482
* 153 1
* 117 59
= 3488 3489
* 310 1
* 132 59
= 3491 3492
all 3493
spec 86 17 1033
spec 3494 1 3495
spec 3490 283 3496
subst 3487 3481 3469 3497 3485
subst 3474 3481 3475 3486 3498
subst 3474 3475 3391 3480 3499
refl 3470
law 3501
subst 3473 3469 3391 3500 3502
+ 3422 1
* 117 3504
+ 3471 247
= 3505 3506
spec 1742 3420 1743
spec 3507 117 3508
subst 3468 3470 3392 3503 3509
= 3389 247
= 3388 1
+ 117 3420
+ 1 132
= 133 3514
spec 15 117 1033
spec 3515 3420 3516
= 3388 133
refl 297
law 3519
subst 3518 287 3420 3432 3520
subst 3512 3513 3464 3517 3521
refl 3387
law 3523
subst 3511 297 3464 3522 3524
subst 3390 3465 3392 3510 3525
subst 3390 3392 3379 3463 3526
= 3385 247
refl 3383
law 3529
subst 3528 296 297 1033 3530
subst 3386 3387 3379 3527 3531
* 5 3308
+ 3533 847
= 1 3385
* 5 283
+ 3536 132
* 17 3537
* 17 676
+ 3539 283
* 117 3540
= 3541 1
* 17 3536
+ 3543 847
* 117 3539
+ 3545 3347
+ 1 3347
= 3546 3547
= 3545 1
* 5 17
* 3550 283
* 849 1
* 17 247
= 3552 3553
all 3490
spec 86 5 1033
spec 3555 17 3556
spec 3554 283 3557
* 69 283
* 473 676
= 3560 3413
spec 3452 5 3453
refl 3559
law 3563
subst 3561 69 3550 3562 3564
= 1 3560
* 473 1
* 117 70
= 3567 3568
spec 3494 5 3495
spec 3569 283 3570
subst 3566 3559 3543 3571 3564
subst 3549 3559 3551 3565 3572
subst 3549 3551 3533 3558 3573
refl 3544
law 3575
subst 3548 3543 3533 3574 3576
+ 3539 1
* 117 3578
+ 3545 247
= 3579 3580
spec 1742 3536 1743
spec 3581 132 3582
subst 3542 3544 3534 3577 3583
= 3384 1
+ 132 3536
+ 283 1
+ 1 283
= 3587 3588
spec 15 132 1033
spec 3589 3536 3590
= 3384 3587
spec 3414 5 3415
refl 296
law 3594
subst 3592 284 3536 3593 3595
subst 3585 3586 3537 3591 3596
subst 3528 296 3537 3597 3530
subst 3386 3538 3534 3584 3598
subst 3535 3383 3534 3599 3530
+ 847 3533
+ 3347 1
= 3602 3547
spec 15 847 1033
spec 3603 3533 3604
= 3370 3602
= 3369 1
* 283 3550
* 676 849
= 3609 1
* 5 2348
* 17 2370
= 3612 70
refl 3611
law 3614
subst 3613 2348 3308 3416 3615
* 3536 17
* 3539 1
* 17 679
= 3618 3619
spec 3555 283 3556
spec 3620 17 3621
* 284 17
* 3233 117
= 3624 1327
refl 3623
law 3626
subst 3625 284 3536 3593 3627
= 1 3624
* 3233 1
* 676 70
= 3630 3631
spec 3443 5 3444
spec 3632 17 3633
subst 3629 3623 3608 3634 3627
subst 3610 3623 3617 3628 3635
subst 3610 3617 3611 3622 3636
subst 3610 3611 3533 3616 3637
= 3369 679
refl 3376
law 3640
subst 3639 69 3550 3562 3641
subst 3607 3608 3533 3638 3642
refl 3377
law 3644
subst 3606 3376 3533 3643 3645
subst 3382 3601 3534 3605 3646
subst 3382 3534 3383 3600 3647
subst 3382 3383 3379 3532 3648
mp 3380 3381 3649
intro 3650
mp 3374 3375 3651
intro 3652
mp 3368 1033 3653
intro 3654
gen 3655
mp 300 1033 3656
intro 3657
dne 3658
mp 3357 1033 3659
intro 3660
gen 3661
mp 303 1033 3662
intro 3663
dne 3664
intro 3665
gen 3666
gen 3667
gen 3668
gen 3669
mp 862 3346 3670
intro 3671
+ 863 3369
= 3673 3127
imp 3674 89
all 3675
imp 3676 89
spec 3142 69 1033
+ 151 3376
+ 473 3378
= 3679 3680
spec 3675 70 1033
= 3673 1
* 296 17
* 3384 117
= 3685 1
* 297 17
* 3388 117
= 3688 1
+ 532 3393
= 1 3690
= 3690 1
+ 1 3393
= 3690 3693
* 1 132
= 312 3695
spec 66 117 1033
spec 3696 17 3697
refl 3680
law 3699
subst 3694 473 849 3698 3700
subst 3692 3379 3397 3461 3701
subst 3692 3397 3392 3402 3702
subst 3691 3680 3392 3703 3700
* 3464 17
* 3466 117
= 3706 1
+ 3421 473
* 3422 117
+ 3709 532
= 3710 1
+ 3391 473
* 117 676
* 5 3713
+ 3714 532
+ 3714 1
= 3715 3716
refl 3712
law 3718
subst 3717 473 849 3698 3719
+ 1 532
= 3710 3721
= 3709 1
subst 3723 3410 3391 3419 3428
refl 3708
law 3725
subst 3722 3421 3391 3724 3726
subst 3711 3712 3392 3720 3727
* 3466 1
+ 3423 312
= 3729 3730
* 17 743
+ 3732 5
* 3733 1
* 3732 1
+ 3735 59
= 3734 3736
all 3737
spec 80 3420 1033
spec 3738 117 3739
spec 3731 17 3740
subst 3707 3708 3392 3728 3741
= 3688 1327
refl 3687
law 3744
subst 3743 297 3464 3522 3745
subst 3689 3705 3392 3742 3746
subst 3689 3392 3680 3704 3747
= 3685 1327
refl 3684
law 3750
subst 3749 296 297 1033 3751
subst 3686 3687 3680 3748 3752
= 1 3685
* 3537 17
* 3540 117
= 3756 1
+ 3617 151
* 3539 117
+ 3759 863
= 3760 1
+ 3533 151
* 17 3713
+ 3763 863
+ 3763 1
= 3764 3765
= 287 3420
spec 66 132 1033
spec 3767 17 3768
refl 3762
law 3770
subst 3766 151 847 3769 3771
+ 1 863
= 3760 3773
= 3759 1
subst 3775 3611 3533 3616 3622
refl 3758
law 3777
subst 3774 3617 3533 3776 3778
subst 3761 3762 3534 3772 3779
* 3540 1
+ 3618 287
= 3781 3782
* 117 743
+ 3784 5
* 3785 1
* 3784 1
+ 3787 59
= 3786 3788
all 3789
spec 80 3536 1033
spec 3790 132 3791
spec 3783 17 3792
subst 3757 3758 3534 3780 3793
subst 3749 296 3537 3597 3751
subst 3686 3755 3534 3794 3795
subst 3754 3684 3534 3796 3751
+ 1 3369
= 3673 3798
refl 3679
law 3800
subst 3799 151 847 3769 3801
subst 3683 3377 3601 3646 3802
subst 3683 3601 3534 3605 3803
subst 3683 3534 3684 3797 3804
subst 3683 3684 3680 3753 3805
mp 3681 3682 3806
intro 3807
mp 3677 3678 3808
intro 3809
mp 3144 1033 3810
intro 3811
gen 3812
mp 300 1033 3813
intro 3814
dne 3815
mp 3134 1033 3816
intro 3817
gen 3818
mp 303 1033 3819
intro 3820
dne 3821
intro 3822
gen 3823
gen 3824
gen 3825
gen 3826
mp 846 3672 3827
intro 3828
+ 783 2431
+ 743 676
+ 3831 2609
= 3830 3832
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 2575
imp 2575 3839
imp 3841 89
imp 3840 3842
= 5 810
imp 2622 3844
= 2633 783
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 2632 3850
imp 3851 89
imp 2628 3852
imp 3853 89
imp 3845 3854
imp 3855 89
= 1 791
imp 2622 3857
= 2647 3831
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 2402 3863
imp 3864 89
imp 2628 3865
imp 3866 89
imp 3858 3867
imp 3868 89
+ 791 2659
+ 2388 743
+ 3871 2662
= 3870 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 109
imp 109 3879
imp 3881 89
imp 3880 3882
imp 3883 89
imp 3869 3884
imp 3856 3885
imp 2678 784
= 2688 791
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 2687 3892
imp 3893 89
imp 2683 3894
imp 3895 89
imp 3887 3896
imp 3897 89
= 1 3831
imp 2678 3899
= 2702 3871
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 2430 3905
imp 3906 89
imp 2683 3907
imp 3908 89
imp 3900 3909
imp 3910 89
+ 3831 2714
+ 2416 2388
+ 3913 2717
= 3912 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 109
imp 109 3921
imp 3923 89
imp 3922 3924
imp 3925 89
imp 3911 3926
imp 3898 3927
all 3928
= 5 791
imp 2734 3930
= 2745 3831
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 2744 3936
imp 3937 89
imp 2740 3938
imp 3939 89
imp 3931 3940
imp 3941 89
+ 3871 2775
= 3943 2778
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 109
imp 109 3950
imp 3952 89
imp 3951 3953
imp 3954 89
imp 2773 3955
imp 3942 3956
all 3957
all 3958
spec 2855 342 2856
spec 3959 783 3960
spec 3929 1 3961
spec 3886 5 3962
mp 821 3963 1033
mp 802 3964 1033
mp 3840 1033 1033
intro 3966
intro 3967
mp 3843 3965 3968
intro 3969
dne 3970
+ 2388 17
+ 3972 2662
= 3870 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 2904 3980
imp 2895 3981
+ 743 117
+ 3983 2714
+ 2416 17
+ 3985 2717
= 3984 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 2933 3993
imp 2924 3994
all 3995
+ 2388 117
+ 3997 2775
+ 138 2777
= 3998 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 2964 4006
imp 2955 4007
all 4008
all 4009
+ 723 2835
+ 138 2837
= 4011 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 2986 4019
imp 2845 4020
all 4021
all 4022
all 4023
spec 738 676 1033
spec 4024 117 4025
spec 4010 283 4026
spec 3996 17 4027
spec 3982 132 4028
mp 2886 4029 3054
mp 2877 4030 3102
mp 3839 3971 4031
subst 2575 1 5 4032 2584
intro 4033
intro 4034
intro 4035
intro 4036
gen 4037
gen 4038
gen 4039
gen 4040
gen 4041
gen 4042
gen 4043
mp 832 3829 4044
intro 4045
+ 810 677
= 4047 725
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
+ 810 679
= 724 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
+ 676 132
+ 4063 2403
+ 783 752
= 4064 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
+ 783 2403
= 4073 3146
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
= 4064 3146
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4080 4087
imp 4072 4088
+ 743 283
+ 4090 2431
= 4091 3165
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 4091 3174
imp 4099 89
all 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 3181 4105
imp 4098 4106
all 4107
spec 3219 140 3220
spec 4108 18 4109
spec 4089 25 4110
+ 676 17
+ 4112 2403
+ 283 17
+ 4114 752
= 4113 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 3232 4122
+ 743 17
+ 4124 2431
+ 342 2609
= 4125 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 3251 4133
all 4134
+ 138 2659
+ 342 2662
= 4136 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 3200 4144
all 4145
all 4146
spec 712 132 1033
spec 4147 117 4148
spec 4135 17 4149
spec 4123 5 4150
mp 687 4151 1033
mp 4062 4111 4152
+ 282 2403
+ 286 752
= 4154 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 3290 4162
+ 17 283
+ 4164 2431
+ 286 2609
= 4165 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3307 4173
all 4174
+ 282 2659
+ 286 2662
= 4176 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 3200 4184
all 4185
all 4186
spec 337 132 1033
spec 4187 5 4188
spec 4175 1 4189
spec 4163 17 4190
mp 722 4191 1033
mp 4054 4153 4192
intro 4193
intro 4194
gen 4195
gen 4196
gen 4197
gen 4198
gen 4199
mp 739 4046 4200
intro 4201
+ 723 3233
= 4203 4055
imp 4204 89
all 4205
imp 4206 89
spec 4070 5 1033
spec 4205 1 1033
= 4203 1
+ 296 17
+ 3384 117
= 4212 1
+ 297 17
+ 3388 117
= 4215 1
+ 3420 286
= 1 4047
= 4047 1
+ 286 3420
+ 117 132
+ 4221 3422
= 4222 1
+ 17 3464
+ 117 3504
+ 3422 118
= 4225 4226
spec 1450 3420 1451
spec 4227 117 4228
+ 17 3513
+ 132 3422
+ 117 4231
= 4232 118
refl 4230
law 4234
subst 4233 3513 3464 3517 4235
+ 4221 1
+ 117 133
= 4237 4238
spec 1480 117 1481
spec 4239 3420 4240
subst 4223 4230 4224 4236 4241
subst 4223 4224 4217 4229 4242
+ 4221 677
= 4244 4237
refl 288
law 4246
subst 4245 287 3420 3432 4247
+ 1 677
= 4047 4249
spec 3515 17 3516
refl 701
law 4252
subst 4250 342 286 4251 4253
subst 4219 288 4220 4248 4254
subst 4219 4220 4217 4243 4255
subst 4218 701 4217 4256 4253
+ 3464 17
+ 3466 117
= 4259 1
+ 3420 342
+ 3422 810
= 4262 3504
refl 4261
law 4264
subst 4263 342 286 4251 4265
+ 3466 1
+ 3422 133
= 4267 4268
+ 3733 1
+ 3732 8
= 4270 4271
all 4272
spec 23 3420 1033
spec 4273 117 4274
spec 4269 17 4275
subst 4260 4261 4217 4266 4276
= 4215 1467
refl 4214
law 4279
subst 4278 297 3464 3522 4280
subst 4216 4258 4217 4277 4281
subst 4216 4217 701 4257 4282
= 4212 1467
refl 4211
law 4285
subst 4284 296 297 1033 4286
subst 4213 4214 701 4283 4287
+ 3536 282
= 1 4212
+ 3537 17
+ 3540 117
= 4292 1
+ 3536 138
+ 3539 723
= 4295 3578
spec 3589 17 3590
refl 4294
law 4298
subst 4296 138 282 4297 4299
+ 3540 1
+ 3539 3587
= 4301 4302
+ 3785 1
+ 3784 8
= 4304 4305
all 4306
spec 23 3536 1033
spec 4307 132 4308
spec 4303 17 4309
subst 4293 4294 4289 4300 4310
subst 4284 296 3537 3597 4286
subst 4213 4291 4289 4311 4312
subst 4290 4211 4289 4313 4286
+ 282 3536
+ 117 283
+ 4316 3539
= 4317 1
+ 17 3537
+ 117 3578
+ 3539 118
= 4320 4321
spec 1450 3536 1451
spec 4322 132 4323
+ 17 3586
+ 283 3539
+ 117 4326
= 4327 118
refl 4325
law 4329
subst 4328 3586 3537 3591 4330
+ 4316 1
+ 117 3587
= 4332 4333
spec 1480 132 1481
spec 4334 3536 4335
subst 4318 4325 4319 4331 4336
subst 4318 4319 4289 4324 4337
+ 4316 3233
= 4339 4332
refl 285
law 4341
subst 4340 284 3536 3593 4342
+ 1 3233
= 4203 4344
refl 700
law 4346
subst 4345 138 282 4297 4347
subst 4210 285 4315 4343 4348
subst 4210 4315 4289 4338 4349
subst 4210 4289 4211 4314 4350
subst 4210 4211 701 4288 4351
mp 702 4209 4352
intro 4353
mp 4207 4208 4354
intro 4355
mp 4072 1033 4356
intro 4357
gen 4358
mp 300 1033 4359
intro 4360
dne 4361
mp 4062 1033 4362
intro 4363
gen 4364
mp 303 1033 4365
intro 4366
dne 4367
intro 4368
gen 4369
gen 4370
gen 4371
gen 4372
mp 713 4202 4373
intro 4374
imp 640 89
= 3282 3146
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
= 527 676
imp 4384 89
all 4385
imp 4386 89
imp 1119 548
imp 4387 4388
imp 4383 4389
imp 808 109
imp 789 4391
imp 3181 4392
all 4393
spec 398 132 1033
spec 4394 5 4395
spec 4390 1 4396
= 678 715
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
+ 283 679
= 714 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
+ 676 752
= 3282 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
= 3224 3146
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 4383
imp 4420 4428
= 2878 3174
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 3181 4436
imp 3307 4437
all 4438
spec 3219 5 3220
spec 4439 117 4440
spec 4429 1 4441
imp 1089 1654
= 1120 283
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 1119 4448
imp 4449 89
imp 1095 4450
imp 4451 89
imp 4443 4452
imp 4453 89
+ 17 2403
= 4455 4413
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4454 4462
imp 463 2188
= 589 676
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 372 4469
imp 4470 89
imp 495 4471
imp 4472 89
imp 4464 4473
imp 4474 89
+ 743 247
= 270 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4475 4483
all 4484
spec 611 117 1033
spec 4485 132 4486
spec 4463 5 4487
mp 662 4488 1033
mp 4412 4442 4489
= 3388 715
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
+ 283 2403
= 4498 3146
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 4505 4427
imp 3232 4506
= 3244 3174
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 3181 4514
imp 3251 4515
all 4516
spec 3219 117 3220
spec 4517 17 4518
spec 4507 1 4519
mp 687 4520 1033
+ 17 677
= 4522 680
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
+ 117 2403
= 4530 3146
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
= 4455 3283
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4537 4544
+ 17 2431
= 4546 3165
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 3181 4553
all 4554
spec 332 132 1033
spec 4555 1 4556
spec 4545 17 4557
imp 1089 560
= 1120 132
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 1119 4564
imp 4565 89
imp 1095 4566
imp 4567 89
imp 4559 4568
imp 4569 89
= 4455 3225
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4570 4577
imp 463 1654
= 589 283
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 372 4584
imp 4585 89
imp 495 4586
imp 4587 89
imp 4579 4588
imp 4589 89
+ 676 247
= 270 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4590 4598
all 4599
spec 611 17 1033
spec 4600 132 4601
spec 4578 1 4602
mp 675 4603 1033
mp 4529 4558 4604
mp 4497 4521 4605
mp 4404 4490 4606
mp 722 4397 4607
mp 659 1033 1033
intro 4609
intro 4610
mp 661 1033 4611
intro 4612
dne 4613
= 0 132
imp 4615 89
= 2 283
imp 4617 89
all 4618
imp 4619 89
spec 2512 132 2513
spec 102 132 1033
mp 4620 4621 4622
subst 196 0 132 1033 2518
mp 640 1033 4624
intro 4625
mp 4616 4623 4626
mp 646 4614 4627
mp 650 1033 1033
intro 4629
intro 4630
mp 657 4628 4631
intro 4632
dne 4633
mp 650 4608 4634
mp 672 1033 1033
intro 4636
intro 4637
mp 674 1033 4638
intro 4639
dne 4640
mp 646 4641 4627
mp 541 1033 1033
intro 4643
intro 4644
mp 670 4642 4645
intro 4646
dne 4647
mp 541 4635 4648
mp 109 1033 4649
intro 4650
mp 663 1033 1033
intro 4652
intro 4653
mp 674 1033 4654
intro 4655
dne 4656
mp 640 4657 1033
subst 2575 1 17 4658 2584
+ 283 623
+ 132 48
= 4660 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 2329
imp 2329 4668
imp 4670 89
imp 4669 4671
+ 676 623
= 4673 625
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 2358
imp 2358 4680
imp 4682 89
imp 4681 4683
imp 4684 89
spec 638 117 1033
spec 4685 17 4686
mp 4669 1033 1033
intro 4688
intro 4689
mp 4672 4687 4690
intro 4691
dne 4692
+ 676 69
+ 283 70
= 4694 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
subst 4702 132 0 1033 1033
mp 4668 4693 4703
subst 2358 17 1 4659 4704
mp 642 1033 1033
intro 4706
intro 4707
mp 661 1033 4708
intro 4709
dne 4710
mp 640 4711 1033
subst 548 117 1 4705 4712
mp 109 1033 4713
intro 4714
mp 4376 4651 4715
intro 4716
dne 4717
intro 4718
mp 688 1033 4719
= 714 680
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
+ 117 679
= 678 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
+ 132 752
= 3224 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4383 4427
imp 4743 4744
spec 4517 5 4518
spec 4745 17 4746
= 4455 4736
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4383 4754
spec 4555 5 4556
spec 4755 117 4756
mp 4412 4757 4489
mp 4735 4747 4758
refl 5
law 4760
subst 587 5 1 1033 4761
subst 4577 1 5 4762 4604
mp 4727 4759 4763
intro 4764
mp 689 4720 4765
intro 4766
intro 4767
intro 4768
gen 4769
gen 4770
gen 4771
gen 4772
gen 4773
mp 699 4375 4774
intro 4775
* 0 17
+ 132 4777
= 4778 1
= 624 1
+ 17 0
add0 17
law 4782
= 624 118
spec 49 1 1033
refl 625
law 4786
subst 4784 48 0 4785 4787
subst 4780 4781 17 4783 4788
subst 4779 625 17 4789 1033
= 1 4778
+ 117 0
add0 117
law 4793
= 4778 133
spec 49 5 1033
refl 624
law 4797
subst 4795 623 0 4796 4798
subst 4779 4792 117 4794 4799
subst 4791 624 117 4800 4798
subst 2358 624 17 4790 4801
mp 2329 1033 4802
intro 4803
gen 4804
mp 628 1033 4805
intro 4806
dne 4807
mp 37 1033 4808
intro 4809
gen 4810
mp 631 1033 4811
intro 4812
dne 4813
intro 4814
mp 633 1033 4815
+ 132 623
= 4817 625
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
+ 17 623
= 4825 625
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
spec 621 0 1033
spec 4832 5 4833
subst 4824 5 1 1033 4834
intro 4835
mp 634 4816 4836
intro 4837
gen 4838
gen 4839
mp 639 4776 4840
intro 4841
+ 5 2216
+ 5 70
= 4843 4844
imp 4845 89
all 4846
imp 4847 89
spec 618 0 1033
+ 1 2210
= 4850 4850
spec 4846 0 1033
refl 4850
law 4853
mp 4851 4852 4854
intro 4855
mp 4848 4849 4856
intro 4857
gen 4858
gen 4859
mp 622 4842 4860
intro 4861
imp 462 196
imp 2227 89
all 4864
imp 4865 89
imp 468 4866
imp 4867 89
imp 4863 4868
imp 4869 89
imp 4870 89
all 4871
imp 2233 89
all 4873
imp 4874 89
imp 495 4875
imp 4876 89
imp 491 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
spec 503 17 1033
spec 4882 5 4883
+ 283 312
= 311 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
spec 4890 1 1033
+ 117 2216
= 4844 4894
spec 603 0 1033
= 270 1
+ 153 17
= 4898 1
* 117 0
+ 132 4900
= 1 4901
= 4901 1
= 4901 133
mul0 17
law 4905
refl 4894
law 4907
subst 4904 2216 0 4906 4908
subst 4903 4792 117 4794 4909
subst 4902 4894 117 4910 4908
imp 973 463
= 152 283
imp 4913 89
imp 541 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 961 4919
imp 4920 89
imp 4912 4921
imp 4922 89
imp 2171 2224
imp 4923 4924
imp 640 463
+ 2348 1
= 4927 676
imp 4928 89
imp 1119 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 646 4934
imp 4935 89
imp 4926 4936
imp 4937 89
imp 640 2188
= 664 676
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
imp 541 4944
imp 4945 89
imp 646 4946
imp 4947 89
imp 4939 4948
imp 4949 89
imp 4950 543
imp 4938 4951
all 4952
= 474 743
imp 4954 89
imp 472 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 468 4960
imp 4961 89
imp 464 4962
imp 4963 89
imp 462 3006
= 562 743
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 393 4970
imp 4971 89
imp 468 4972
imp 4973 89
imp 4965 4974
imp 4975 89
= 448 676
imp 4976 4977
imp 4964 4978
all 4979
all 4980
spec 585 117 1033
spec 4981 17 4982
spec 4953 1 4983
spec 4925 5 4984
mp 4870 4985 1033
mp 931 4986 1033
subst 4899 117 4894 4911 4987
+ 3405 5
= 1 4898
= 4898 42
refl 589
law 4992
subst 4991 70 3405 3454 4993
subst 4990 589 4989 4994 4993
+ 5 3405
= 25 42
spec 15 5 1033
spec 4997 3405 4998
= 270 25
refl 4844
law 5001
subst 5000 70 3405 3454 5002
subst 4897 4996 4989 4999 5003
subst 4897 4989 589 4995 5004
subst 4897 589 4894 4988 5005
mp 4895 4896 5006
intro 5007
mp 605 4893 5008
intro 5009
mp 4892 1033 5010
intro 5011
gen 5012
mp 4872 4884 5013
intro 5014
dne 5015
intro 5016
gen 5017
gen 5018
gen 5019
mp 612 4862 5020
intro 5021
imp 973 462
+ 532 1
= 5024 283
imp 5025 89
imp 541 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 961 5031
imp 5032 89
imp 5023 5033
imp 5034 89
imp 2171 478
imp 5035 5036
imp 961 5037
imp 4950 546
imp 4938 5039
imp 646 5040
all 5041
imp 4977 89
imp 393 5043
imp 5044 89
imp 4976 5045
imp 4964 5046
imp 468 5047
all 5048
all 5049
spec 579 117 1033
spec 5050 17 5051
spec 5042 5 5052
spec 5038 1 5053
mp 468 5054 2570
mp 485 5055 1033
mp 573 5056 1033
mp 451 5057 2304
intro 5058
dne 5059
mp 449 1033 5060
intro 5061
+ 473 5
= 5063 1
spec 3 1 1033
= 5063 13
= 473 1
= 473 3405
refl 69
law 5069
subst 5068 17 0 1033 5070
subst 5067 623 0 4796 5071
refl 448
law 5073
subst 5066 69 0 5072 5074
subst 5064 2 1 5065 5075
subst 5064 1 117 2582 5076
mp 449 1033 5077
intro 5078
mp 2322 5062 5079
intro 5080
dne 5081
intro 5082
intro 5083
gen 5084
gen 5085
gen 5086
gen 5087
mp 586 5022 5088
intro 5089
mp 482 1033 1033
intro 5091
intro 5092
mp 484 1033 5093
intro 5094
dne 5095
mp 468 5096 1033
= 5063 132
imp 5098 89
imp 983 5099
imp 5100 89
+ 880 1
= 5102 676
imp 5103 89
imp 1119 5104
imp 5105 89
= 117 1
= 5 17
imp 5108 89
imp 5107 5109
+ 532 5
= 5111 283
imp 5112 89
imp 650 5113
imp 5114 89
+ 880 17
= 5116 676
imp 5117 89
imp 4387 5118
imp 5119 89
imp 2357 2411
imp 5120 5121
+ 883 117
= 5123 743
imp 5124 89
imp 751 5125
imp 5126 89
= 283 5
imp 5107 89
imp 5128 5129
imp 5130 89
imp 2380 5131
imp 5127 5132
all 5133
+ 2608 17
= 5135 2388
imp 5136 89
imp 2392 5137
imp 5138 89
= 676 5
imp 5140 549
imp 5141 89
imp 2408 5142
imp 5139 5143
all 5144
all 5145
spec 2441 117 2458
spec 5146 5 5147
spec 5134 1 5148
spec 5122 17 5149
mp 5115 5150 1033
mp 2331 5151 1033
mp 5108 1033 1033
intro 5153
intro 5154
mp 5110 5152 5155
intro 5156
dne 5157
subst 5106 5 17 5158 1033
intro 5159
mp 2331 5160 2474
mp 537 1033 5161
intro 5162
gen 5163
mp 2151 1033 5164
intro 5165
dne 5166
intro 5167
mp 2152 5168 2488
intro 5169
mp 983 5170 2496
intro 5171
mp 961 2504 1033
mp 2155 5172 5173
intro 5174
mp 475 1033 1033
intro 5176
intro 5177
mp 477 1033 5178
intro 5179
dne 5180
mp 475 5175 5181
intro 5182
mp 472 1033 1033
intro 5184
intro 5185
mp 477 1033 5186
intro 5187
dne 5188
mp 472 5183 5189
intro 5190
mp 478 5191 1033
mp 5101 1033 5192
intro 5193
gen 5194
mp 480 5097 5195
intro 5196
dne 5197
intro 5198
intro 5199
intro 5200
gen 5201
gen 5202
gen 5203
gen 5204
mp 580 5090 5205
intro 5206
= 283 198
imp 5208 89
all 5209
spec 422 132 1033
= 221 429
imp 5212 89
all 5213
imp 5214 89
= 221 505
imp 5216 89
all 5217
imp 5218 89
= 506 5
imp 5220 89
all 5221
imp 5222 89
imp 5223 225
imp 5219 5224
spec 1674 173 1675
spec 5225 132 5226
spec 2278 17 2279
mp 2563 5228 2565
mp 5215 5227 5229
intro 2472
intro 5231
mp 536 1033 5232
intro 5233
dne 5234
mp 531 5230 5235
mp 646 5211 5236
= 132 17
imp 547 89
imp 5238 5239
imp 5240 89
= 506 6
imp 5242 89
all 5243
imp 5244 89
* 198 132
+ 5246 117
= 5247 676
imp 5248 89
imp 5245 5249
imp 5250 89
* 198 17
+ 5252 5
= 5253 676
imp 5254 89
imp 178 5255
imp 5256 89
= 118 283
imp 5258 89
all 5259
imp 5260 89
= 3587 117
imp 5262 89
all 5263
imp 5264 89
+ 676 1
= 5266 5
imp 5267 89
all 5268
imp 5269 89
= 8 676
imp 5271 89
all 5272
imp 5273 89
imp 5274 2381
imp 5270 5275
spec 219 132 1033
spec 5276 17 5277
= 527 173
imp 5279 89
all 5280
imp 5281 89
* 6 117
+ 5283 17
= 5284 743
+ 58 132
= 5286 743
= 8 132
imp 5288 89
all 5289
imp 5290 89
imp 5287 5291
imp 5285 5292
imp 5282 5293
= 506 429
imp 5295 89
all 5296
imp 5297 89
* 173 5
+ 5299 117
= 5300 2388
* 173 1
+ 5302 283
= 5303 2388
imp 5304 209
imp 5301 5305
imp 5298 5306
all 5307
= 2343 505
imp 5309 89
all 5310
imp 5311 89
* 429 5
+ 5313 132
= 5314 2416
+ 434 17
= 5316 2416
imp 5317 209
imp 5315 5318
imp 5312 5319
all 5320
all 5321
= 513 2442
= 516 2442
imp 5324 209
imp 5323 5325
imp 511 5326
all 5327
all 5328
all 5329
= 513 2774
= 516 2774
imp 5332 209
imp 5331 5333
imp 511 5334
all 5335
all 5336
all 5337
all 5338
spec 525 676 1033
spec 5339 1 5340
spec 5330 5 5341
spec 5322 117 5342
spec 5308 17 5343
spec 5294 132 5344
mp 178 5345 1033
mp 5254 5346 1033
mp 5248 5347 1033
mp 5265 5278 5348
= 2343 173
imp 5350 89
all 5351
imp 5352 89
* 6 283
+ 5354 132
= 5355 743
+ 58 17
= 5357 743
imp 5358 5274
imp 5356 5359
imp 5353 5360
= 2365 429
imp 5362 89
all 5363
imp 5364 89
+ 5299 283
= 5366 2388
+ 5302 117
= 5368 2388
imp 5369 209
imp 5367 5370
imp 5365 5371
all 5372
s 743
+ 5374 1
= 5375 505
imp 5376 89
all 5377
imp 5378 89
+ 5313 676
= 5380 2416
imp 5381 5318
imp 5379 5382
all 5383
all 5384
spec 5330 117 5341
spec 5385 5 5386
spec 5373 132 5387
spec 5361 17 5388
mp 5245 5389 1033
mp 5248 5390 1033
mp 5254 5391 1033
mp 5261 5349 5392
mp 5238 1033 5393
+ 5246 5
= 5247 5395
= 3514 42
imp 5397 5238
= 3588 13
imp 5399 5128
all 5400
spec 46 117 1033
spec 5401 5 5402
spec 5398 5246 5403
= 5355 1
= 743 1
= 5284 5357
refl 132
law 5408
subst 2188 132 17 5393 5409
refl 5253
law 5411
subst 5407 17 132 5410 5412
= 1 5284
subst 5414 5253 676 1033 5412
subst 5406 5253 5395 5413 5415
subst 5405 676 5395 5416 1033
mp 5396 5404 5417
mp 547 5394 5418
intro 5419
intro 5420
mp 5254 1033 1033
intro 5422
intro 5423
mp 5256 1033 5424
intro 5425
dne 5426
mp 5254 5421 5427
intro 5428
mp 178 1033 1033
intro 5430
intro 5431
mp 5256 1033 5432
intro 5433
dne 5434
mp 178 5429 5435
intro 5436
= 527 5
imp 5438 89
all 5439
imp 5440 89
+ 1327 17
= 5442 743
imp 5443 89
imp 5441 5444
imp 5445 89
subst 5446 283 198 1033 1033
mp 5257 5437 5447
intro 5448
mp 5248 1033 1033
intro 5450
intro 5451
mp 5250 1033 5452
intro 5453
dne 5454
mp 5248 5449 5455
intro 5456
mp 5245 1033 1033
intro 5458
intro 5459
mp 5250 1033 5460
intro 5461
dne 5462
mp 5245 5457 5463
intro 5464
= 2343 5
imp 5466 89
all 5467
imp 5468 89
+ 3420 132
= 5470 743
imp 5471 89
imp 5469 5472
imp 5473 89
subst 5474 283 198 1033 1033
mp 5251 5465 5475
mp 5241 1033 5476
intro 5477
gen 5478
mp 5210 5237 5479
intro 5480
dne 5481
intro 5482
intro 5483
gen 5484
gen 5485
gen 5486
gen 5487
gen 5488
gen 5489
mp 559 5207 5490
intro 5491
* 507 17
+ 5493 132
s 5494
+ 5495 1
= 5496 5494
imp 5497 89
all 5498
imp 5499 89
spec 186 513 1033
* 507 5
+ 5502 117
+ 5503 1
= 5504 5494
imp 5505 89
all 5506
imp 5507 89
= 5496 5503
imp 5509 89
all 5510
imp 5511 89
* 2364 117
+ 5513 283
s 5514
+ 5515 1
* 2364 17
+ 5517 132
= 5516 5518
imp 5519 89
all 5520
imp 5521 89
+ 5518 1
= 5523 5
imp 5524 89
all 5525
imp 5526 89
= 5516 5
imp 5528 89
all 5529
imp 5530 89
imp 5527 5531
imp 5522 5532
* 5374 132
+ 5534 676
s 5535
+ 5536 1
= 5537 17
imp 5538 89
all 5539
imp 5540 89
= 5537 5
imp 5542 89
all 5543
imp 5544 89
imp 113 5545
imp 5541 5546
all 5547
s 513
spec 130 5549 1033
spec 5548 516 5550
spec 5533 513 5551
+ 5493 507
+ 5553 1
= 5554 5503
imp 5555 89
all 5556
imp 5557 89
= 5496 5553
imp 5559 89
all 5560
imp 5561 89
+ 5513 2364
= 5516 5563
imp 5564 89
all 5565
imp 5566 89
+ 5563 1
= 5568 5
imp 5569 89
all 5570
imp 5571 89
imp 5572 5531
imp 5567 5573
+ 512 505
spec 5548 5575 5550
spec 5574 516 5576
+ 5493 505
+ 5578 1
= 5579 5553
imp 5580 89
all 5581
imp 5582 89
= 5496 5578
imp 5584 89
all 5585
imp 5586 89
+ 5513 507
= 5516 5588
imp 5589 89
all 5590
imp 5591 89
+ 5588 1
= 5593 5
imp 5594 89
all 5595
imp 5596 89
imp 5597 5531
imp 5592 5598
+ 512 429
spec 5548 5600 5550
spec 5599 5575 5601
= 5549 5600
= 5495 1
imp 5604 5531
spec 115 5549 1033
spec 5605 5600 5606
= 1 5578
addS 512 117
law 5609
refl 5600
law 5611
subst 5608 5600 5549 5610 5612
mp 5603 5607 5613
mp 5587 5602 5614
+ 5493 1
= 5616 5493
imp 5617 89
all 5618
imp 5619 89
+ 5513 1
= 5621 5513
imp 5622 89
all 5623
imp 5624 89
+ 5513 5
= 5593 5626
imp 5627 89
all 5628
imp 5629 89
imp 5469 5630
imp 5625 5631
+ 5534 1
= 5633 5534
imp 5634 89
all 5635
imp 5636 89
+ 5534 17
+ 5638 1
+ 5534 5
= 5639 5640
imp 5641 89
all 5642
imp 5643 89
imp 113 5644
imp 5637 5645
all 5646
s 2388
* 5648 283
+ 5649 1
= 5650 117
imp 5651 89
all 5652
imp 5653 89
+ 5649 17
+ 5655 1
= 5656 140
imp 5657 89
all 5658
imp 5659 89
imp 113 5660
imp 5654 5661
all 5662
all 5663
spec 149 512 1033
spec 5664 512 5665
spec 5647 429 5666
spec 5632 505 5667
spec 97 512 1033
mp 5620 5668 5669
mp 511 5670 1033
mp 5583 5615 5671
mp 5562 5577 5672
+ 5502 1
= 5674 5503
imp 5675 89
all 5676
imp 5677 89
= 5554 5502
imp 5679 89
all 5680
imp 5681 89
= 5568 5517
imp 5683 89
all 5684
imp 5685 89
+ 5517 1
= 5687 5
imp 5688 89
all 5689
imp 5690 89
imp 5691 5572
imp 5686 5692
+ 5534 5374
+ 5694 1
= 5695 17
imp 5696 89
all 5697
imp 5698 89
= 5695 5
imp 5700 89
all 5701
imp 5702 89
imp 113 5703
imp 5699 5704
all 5705
spec 130 5575 1033
spec 5706 515 5707
spec 5693 516 5708
* 507 173
+ 5710 1
= 5711 5502
imp 5712 89
all 5713
imp 5714 89
= 5554 5710
imp 5716 89
all 5717
imp 5718 89
* 2364 429
= 5568 5720
imp 5721 89
all 5722
imp 5723 89
+ 5720 1
= 5725 5
imp 5726 89
all 5727
imp 5728 89
imp 5729 5572
imp 5724 5730
* 505 6
spec 5706 5732 5707
spec 5731 515 5733
= 5575 5732
= 5553 1
imp 5736 5572
spec 115 5575 1033
spec 5737 5732 5738
= 1 5710
mulS 505 5
law 5741
refl 5732
law 5743
subst 5740 5732 5575 5742 5744
mp 5735 5739 5745
mp 5719 5734 5746
= 2343 507
imp 5748 89
all 5749
imp 5750 89
= 2365 2364
imp 5752 89
all 5753
imp 5754 89
* 2364 5
= 5725 5756
imp 5757 89
all 5758
imp 5759 89
imp 5441 5760
imp 5755 5761
= 5375 5374
imp 5763 89
all 5764
imp 5765 89
* 5374 17
+ 5767 1
* 5374 5
= 5768 5769
imp 5770 89
all 5771
imp 5772 89
imp 113 5773
imp 5766 5774
all 5775
+ 5648 1
= 5777 117
imp 5778 89
all 5779
imp 5780 89
* 5648 17
+ 5782 1
= 5783 153
imp 5784 89
all 5785
imp 5786 89
imp 113 5787
imp 5781 5788
all 5789
all 5790
spec 162 505 1033
spec 5791 505 5792
spec 5776 6 5793
spec 5762 1 5794
spec 97 505 1033
mp 5751 5795 5796
mp 191 5797 1033
mp 5715 5747 5798
mp 5682 5709 5799
= 516 516
spec 5676 17 1033
refl 516
law 5803
mp 5801 5802 5804
intro 5805
mp 5678 5800 5806
mp 5558 5673 5807
mp 5512 5552 5808
= 516 513
= 5503 1
imp 5811 5527
spec 115 516 1033
spec 5812 513 5813
= 1 5494
refl 513
law 5816
subst 5815 513 283 1033 5817
subst 5811 283 513 5818 1033
mp 5810 5814 5819
mp 5508 5809 5820
mp 5500 5501 5821
intro 5822
imp 209 89
spec 374 1 1033
spec 373 5 5825
mp 5824 5826 1033
mp 191 5823 5827
intro 5828
dne 5829
intro 5830
intro 5831
intro 5832
gen 5833
gen 5834
gen 5835
gen 5836
gen 5837
gen 5838
mp 526 5492 5839
intro 5840
= 448 132
imp 5842 89
imp 393 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 225 5851
spec 460 5 1033
spec 5852 1 5853
spec 2512 1 2513
mp 102 5855 2281
subst 196 0 1 1033 2518
mp 196 1033 5857
intro 5858
mp 2266 5856 5859
mp 225 5854 5860
imp 4872 89
imp 973 196
imp 546 89
all 5864
imp 5865 89
imp 961 5866
imp 5867 89
imp 5863 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
spec 5871 5 1033
imp 478 5035
imp 546 4938
all 5876
imp 5045 4964
all 5878
all 5879
spec 489 117 1033
spec 5880 17 5881
spec 5877 5 5882
spec 5875 1 5883
mp 452 5884 1033
mp 485 5874 5885
intro 5886
mp 5873 1033 5887
intro 5888
gen 5889
mp 454 1033 5890
intro 5891
dne 5892
mp 5862 1033 5893
intro 5894
gen 5895
mp 457 5861 5896
intro 5897
dne 5898
mp 502 1033 5899
intro 5900
= 0 0
imp 196 5902
+ 2210 1
= 5904 17
imp 5905 89
imp 372 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 225 5911
imp 5912 89
imp 5903 5913
imp 5914 89
spec 500 0 1033
intro 2518
mp 5903 1033 5917
spec 2267 1 2268
mp 225 5919 1033
subst 2575 1 0 1033 2584
mp 2265 5920 5921
intro 5922
dne 5923
intro 5924
mp 5912 5918 5925
intro 5926
mp 5915 5916 5927
intro 5928
mp 502 1033 5929
intro 5930
mp 197 5901 5931
intro 5932
dne 5933
gen 5934
gen 5935
mp 504 5841 5936
intro 5937
mp 464 1033 2298
spec 479 1 1033
mp 452 5940 1033
intro 5941
intro 5942
mp 482 5939 5943
intro 5944
intro 5945
gen 5946
gen 5947
gen 5948
gen 5949
mp 490 5938 5950
intro 5951
spec 422 1 1033
mp 225 5953 1033
imp 4866 89
all 5955
imp 5956 89
imp 4875 89
all 5958
imp 5959 89
subst 587 5 198 1033 4761
= 7 173
imp 5962 89
all 5963
imp 5964 89
+ 5302 5
= 5966 132
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
imp 5973 89
all 5974
spec 446 1 1033
spec 445 17 5976
= 7 505
imp 5978 89
all 5979
imp 5980 89
+ 5313 1
= 5982 283
imp 5983 89
imp 5981 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
= 7 507
imp 5993 89
all 5994
imp 5995 89
+ 512 1
= 5997 676
imp 5998 89
imp 5996 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
spec 6005 1 1033
= 174 429
imp 6009 89
all 6010
imp 6011 89
imp 6012 5968
imp 6013 89
spec 5987 5 1033
mp 6012 1033 1033
mp 5967 6016 1033
intro 6017
mp 6014 6015 6018
intro 6019
mp 5989 6008 6020
intro 6021
mp 6007 1033 6022
intro 6023
gen 6024
mp 5969 1033 6025
intro 6026
dne 6027
intro 6028
mp 5970 1033 1033
intro 6030
intro 6031
mp 5972 1033 6032
intro 6033
dne 6034
mp 5970 6029 6035
intro 6036
mp 5965 1033 1033
intro 6038
intro 6039
mp 5972 1033 6040
intro 6041
dne 6042
mp 5965 6037 6043
intro 6044
mp 5973 6045 1033
mp 5992 1033 6046
intro 6047
gen 6048
mp 5975 5977 6049
intro 6050
dne 6051
subst 5960 198 5 5961 6052
mp 5957 1033 6053
intro 6054
gen 6055
mp 201 5954 6056
intro 6057
dne 6058
intro 6059
gen 6060
gen 6061
mp 461 5952 6062
intro 6063
= 435 173
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 433 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 445 6074
all 6075
= 5966 0
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 5965 6081
imp 6082 89
imp 6083 89
all 6084
imp 6085 89
ind 445
+ 58 0
= 6088 0
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 427 6093
imp 6094 89
spec 6084 0 1033
spec 427 1 1033
mp 427 1033 6097
* 198 0
+ 6099 0
= 6100 0
spec 6090 0 1033
* 6 0
+ 6103 0
= 6104 1
mul0 198
law 6106
add0 6099
law 6108
subst 6105 6099 0 6107 6109
mp 6101 6102 6110
intro 6111
mp 6092 6098 6112
intro 6113
mp 6095 6096 6114
intro 6115
mp 6086 6087 6116
+ 515 5
= 6118 429
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 5981 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
mp 439 1033 1033
intro 6129
intro 6130
mp 441 1033 6131
intro 6132
dne 6133
* 507 1
+ 6135 5
= 6136 505
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 5996 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
= 6 429
imp 6147 89
s 173
+ 6149 1
= 6150 505
imp 6151 89
all 6152
imp 6153 89
+ 515 173
= 6155 429
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
spec 6144 6 1033
= 174 505
imp 6164 89
all 6165
imp 6166 89
= 173 1
imp 6168 89
s 429
+ 6170 1
= 6171 5
imp 6172 89
all 6173
imp 6174 89
imp 6169 6175
imp 5441 6176
spec 215 6 1033
spec 6177 429 6178
mp 6167 6179 1033
mp 6148 6180 1033
mp 6154 1033 6181
+ 434 6
= 6183 173
spec 6157 1 1033
+ 512 173
= 6186 1
s 435
+ 512 17
s 6189
= 6190 198
refl 6188
law 6192
subst 6191 435 17 1033 6193
addS 434 5
law 6195
subst 6187 6188 173 6194 6196
mp 6184 6185 6197
intro 6198
mp 6159 6182 6199
intro 6200
mp 6162 6163 6201
intro 6202
mp 6146 1033 6203
intro 6204
+ 515 0
= 6206 429
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 5219 6211
imp 6212 89
spec 6144 0 1033
spec 427 117 1033
mp 5219 1033 6215
* 429 198
+ 6217 0
= 6218 173
spec 6208 198 1033
+ 5732 0
= 6221 1
+ 434 429
= 5575 1
+ 64 1
+ 64 173
= 6225 6226
= 1 505
= 1 173
refl 6
law 6230
subst 6229 6 429 1033 6231
refl 429
law 6233
subst 6228 429 6 6232 6234
+ 58 6
refl 6236
law 6237
subst 6227 6 429 6235 6238
subst 6224 6183 173 6197 6239
mulS 429 1
law 6241
add0 6217
law 6243
subst 6222 6217 6223 6242 6244
subst 6222 6223 173 6240 6245
mp 6219 6220 6246
intro 6247
mp 6210 6216 6248
intro 6249
mp 6213 6214 6250
intro 6251
mp 6146 1033 6252
intro 6253
mp 6148 6205 6254
intro 6255
dne 6256
mp 6146 1033 6257
intro 6258
gen 6259
mp 438 6134 6260
intro 6261
dne 6262
intro 6263
mp 433 1033 1033
intro 6265
intro 6266
mp 441 1033 6267
intro 6268
dne 6269
mp 433 6264 6270
mp 6128 1033 6271
intro 6272
gen 6273
mp 444 1033 6274
intro 6275
dne 6276
intro 6277
gen 6278
mp 6076 6117 6279
gen 6280
mp 447 6064 6281
intro 6282
gen 2282
mp 428 6283 6284
intro 6285
spec 203 1 1033
mp 197 6287 5923
intro 6288
gen 6289
mp 423 6286 6290
intro 6291
= 4498 4736
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
+ 283 2609
= 3244 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
+ 2388 2659
+ 676 2662
= 6307 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
* 2388 138
+ 743 6316
= 6317 6299
imp 6318 89
all 6319
imp 6320 89
spec 6313 140 1033
* 743 140
+ 676 6323
* 743 25
+ 132 6325
= 6324 6326
spec 6319 25 1033
= 6317 1
+ 676 2934
+ 6330 2403
* 2388 132
+ 743 6332
+ 6333 2905
= 6334 1
+ 283 3252
+ 6336 2403
+ 676 2421
+ 6338 2905
= 6339 1
+ 4498 3252
+ 676 2905
+ 6342 2421
= 6343 1
+ 4736 3252
+ 2878 2421
= 6346 1
* 1 743
+ 3732 132
+ 6348 6349
* 2388 140
+ 283 6351
= 1 6352
= 6352 1
+ 6348 3732
+ 132 6355
* 5 2388
* 117 2388
+ 6357 6358
+ 283 6359
= 6360 1
+ 132 3732
+ 6348 6362
+ 283 6358
+ 6357 6364
+ 6357 1
= 6365 6366
spec 3589 3732 3590
refl 6363
law 6369
subst 6367 6362 6349 6368 6370
+ 283 6366
+ 6357 3587
= 6372 6373
+ 676 8
+ 5 5266
= 6375 6376
all 6377
spec 34 132 1033
spec 6378 6348 6379
spec 6374 3732 6380
subst 6361 6363 6350 6371 6381
= 6352 3587
= 6351 1
* 743 42
* 2388 376
= 6386 1
+ 752 3252
+ 2431 2421
= 6389 1
+ 6348 3252
+ 6357 2421
= 6392 6366
* 1 2388
= 2609 6394
spec 66 743 1033
spec 6395 17 6396
refl 6391
law 6398
subst 6393 3252 3732 6397 6399
+ 1 2421
= 6389 6401
spec 6395 1 6396
refl 6388
law 6404
subst 6402 752 6348 6403 6405
subst 6390 6391 6355 6400 6406
* 2388 8
+ 2431 2609
= 6408 6409
* 2416 8
+ 2659 2662
= 6411 6412
all 6413
spec 74 743 1033
spec 6414 1 6415
spec 6410 17 6416
subst 6387 6388 6355 6407 6417
= 6351 2609
spec 1468 1 1469
refl 6325
law 6421
subst 6419 25 42 6420 6422
subst 6384 6385 6355 6418 6423
refl 6326
law 6425
subst 6383 6325 6355 6424 6426
subst 6354 6356 6350 6382 6427
subst 6353 6326 6350 6428 6426
+ 6348 132
+ 6430 3732
+ 6357 283
+ 6432 6358
= 6433 1
+ 6432 1
= 6435 6373
* 17 2416
+ 6437 5
+ 6438 1
+ 6437 8
= 6439 6440
all 6441
spec 23 6348 1033
spec 6442 132 6443
spec 6436 3732 6444
subst 6434 6363 6350 6371 6445
+ 6430 3252
+ 6432 2421
= 6448 6435
refl 6447
law 6450
subst 6449 3252 3732 6397 6451
= 6346 6401
= 2878 1
+ 132 6348
spec 3589 6348 3590
= 2878 3587
refl 4736
law 6458
subst 6457 752 6348 6403 6459
subst 6454 6455 6430 6456 6460
refl 6345
law 6462
subst 6453 4736 6430 6461 6463
subst 6347 6447 6431 6452 6464
subst 6347 6431 6350 6446 6465
subst 6347 6350 6326 6429 6466
= 6343 6401
refl 6341
law 6469
subst 6468 4498 4736 1033 6470
subst 6344 6345 6326 6467 6471
* 5 743
+ 3732 283
+ 6473 6474
= 1 6343
+ 6473 283
+ 6477 3732
* 17 2388
+ 6479 676
+ 6480 6358
= 6481 1
+ 283 3732
+ 6473 6483
+ 676 6358
+ 6479 6485
+ 6479 1
= 6486 6487
+ 1 676
= 5266 6489
spec 15 283 1033
spec 6490 3732 6491
refl 6484
law 6493
subst 6488 6483 6474 6492 6494
+ 6480 1
+ 6479 5266
= 6496 6497
* 117 2416
+ 6499 5
+ 6500 1
+ 6499 8
= 6501 6502
all 6503
spec 23 6473 1033
spec 6504 283 6505
spec 6498 3732 6506
subst 6482 6484 6475 6495 6507
+ 6477 3252
+ 6480 2421
= 6510 6496
refl 6509
law 6512
subst 6511 3252 3732 6397 6513
= 6342 1
+ 283 6473
spec 6490 6473 6491
= 6342 5266
spec 6395 5 6396
refl 4498
law 6520
subst 6518 2403 6473 6519 6521
subst 6515 6516 6477 6517 6522
subst 6468 4498 6477 6523 6470
subst 6344 6509 6478 6514 6524
subst 6344 6478 6475 6508 6525
subst 6476 6341 6475 6526 6470
+ 6474 6473
+ 6358 676
+ 6529 6479
= 6530 1
+ 3732 6477
+ 6358 6487
+ 6358 1
+ 6479 6534
= 6533 6535
* 132 2416
+ 6537 8
+ 6537 1
+ 5 6539
= 6538 6540
all 6541
spec 34 3732 1033
spec 6542 6473 6543
spec 6536 283 6544
+ 3732 6516
+ 676 6479
+ 6358 6547
= 6548 6534
refl 6546
law 6550
subst 6549 6516 6477 6517 6551
+ 6529 1
+ 6358 5266
= 6553 6554
+ 6537 5
+ 6556 1
= 6557 6538
all 6558
spec 23 3732 1033
spec 6559 283 6560
spec 6555 6473 6561
subst 6531 6546 6532 6552 6562
subst 6531 6532 6475 6545 6563
+ 6474 2403
+ 6529 2905
= 6566 6553
refl 6565
law 6568
subst 6567 2403 6473 6519 6569
+ 1 2905
= 6339 6571
= 6338 1
= 6338 5266
refl 6336
law 6575
subst 6574 3252 3732 6397 6576
subst 6573 6483 6474 6492 6577
refl 6337
law 6579
subst 6572 6336 6474 6578 6580
subst 6340 6565 6528 6570 6581
subst 6340 6528 6475 6564 6582
subst 6340 6475 6341 6527 6583
subst 6340 6341 6326 6472 6584
= 6334 6571
refl 6331
law 6587
subst 6586 6330 6336 1033 6588
subst 6335 6337 6326 6585 6589
+ 3784 676
+ 6473 6591
= 1 6334
+ 6591 6473
* 132 2388
+ 6595 743
+ 6596 6479
= 6597 1
+ 6473 676
+ 3784 6599
+ 6595 6487
+ 6595 1
+ 6479 6602
= 6601 6603
* 283 2416
+ 6605 8
+ 6605 1
+ 5 6607
= 6606 6608
all 6609
spec 34 3784 1033
spec 6610 6473 6611
spec 6604 676 6612
+ 676 6473
+ 3784 6614
+ 743 6479
+ 6595 6616
= 6617 6602
+ 743 1
+ 1 743
= 6619 6620
spec 15 676 1033
spec 6621 6473 6622
refl 6615
law 6624
subst 6618 6614 6599 6623 6625
+ 6596 1
+ 6595 6619
= 6627 6628
+ 6605 5
+ 6630 1
= 6631 6606
all 6632
spec 23 3784 1033
spec 6633 676 6634
spec 6629 6473 6635
subst 6598 6615 6600 6626 6636
subst 6598 6600 6592 6613 6637
+ 6591 2403
+ 6596 2905
= 6640 6627
refl 6639
law 6642
subst 6641 2403 6473 6519 6643
= 6333 1
+ 676 3784
spec 6621 3784 6622
= 6333 6619
spec 6395 117 6396
refl 6330
law 6650
subst 6648 2934 3784 6649 6651
subst 6645 6646 6591 6647 6652
subst 6586 6330 6591 6653 6588
subst 6335 6639 6594 6644 6654
subst 6335 6594 6592 6638 6655
subst 6593 6331 6592 6656 6588
+ 6473 3784
+ 676 6658
+ 6479 6595
+ 743 6660
= 6661 1
+ 6473 6646
+ 743 6595
+ 6479 6664
= 6665 6487
refl 6663
law 6667
subst 6666 6646 6591 6647 6668
+ 743 6487
+ 6479 6619
= 6670 6671
+ 2388 8
+ 2388 1
+ 5 6674
= 6673 6675
all 6676
spec 34 676 1033
spec 6677 6473 6678
spec 6672 3784 6679
subst 6662 6663 6592 6669 6680
= 6317 6619
= 6316 1
* 743 376
* 2388 282
= 6685 1
+ 2403 2934
+ 2905 6332
= 6688 1
+ 6473 2934
+ 6479 6332
= 6691 6487
refl 6690
law 6693
subst 6692 2934 3784 6649 6694
+ 1 6332
= 6688 6696
refl 6687
law 6698
subst 6697 2403 6473 6519 6699
subst 6689 6690 6658 6695 6700
* 2388 25
+ 2905 2609
= 6702 6703
spec 6414 5 6415
spec 6704 117 6705
subst 6686 6687 6658 6701 6706
= 6316 2609
spec 3515 5 3516
refl 6323
law 6710
subst 6708 140 376 6709 6711
subst 6683 6684 6658 6707 6712
refl 6324
law 6714
subst 6682 6323 6658 6713 6715
subst 6329 6659 6592 6681 6716
subst 6329 6592 6331 6657 6717
subst 6329 6331 6326 6590 6718
mp 6327 6328 6719
intro 6720
mp 6321 6322 6721
intro 6722
mp 6315 1033 6723
intro 6724
gen 6725
mp 6295 1033 6726
intro 6727
dne 6728
mp 6306 1033 6729
intro 6730
gen 6731
mp 6298 1033 6732
intro 6733
dne 6734
mp 4743 1033 6735
intro 6736
gen 6737
mp 300 1033 6738
intro 6739
dne 6740
mp 4735 1033 6741
intro 6742
gen 6743
mp 303 1033 6744
intro 6745
dne 6746
intro 6747
intro 6748
gen 6749
gen 6750
gen 6751
gen 6752
mp 421 6292 6753
intro 6754
= 8 117
imp 6756 89
all 6757
imp 6758 89
imp 6759 548
imp 126 6760
spec 219 5 1033
spec 6761 1 6762
+ 5 132
= 527 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 126
imp 415 6769
+ 5 283
= 174 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 113
imp 722 6776
all 6777
spec 384 17 1033
spec 6778 5 6779
spec 6770 1 6780
mp 320 6781 1033
= 118 376
imp 6783 89
all 6784
imp 6785 89
= 133 5
imp 6787 89
all 6788
imp 6789 89
imp 6790 5441
imp 2326 6791
= 506 17
imp 6793 89
all 6794
imp 6795 89
imp 113 5223
imp 6796 6797
all 6798
spec 130 6 1033
spec 6799 17 6800
spec 6792 42 6801
mp 389 6802 1033
spec 6784 1 1033
mp 4997 6804 6420
intro 6805
mp 6786 6803 6806
mp 380 6782 6807
mp 113 6763 6808
= 7 286
imp 6810 89
all 6811
imp 6812 89
= 174 6764
imp 6814 89
all 6815
imp 6816 89
imp 6817 113
imp 408 6818
spec 6778 1 6779
spec 6819 5 6820
+ 17 284
+ 132 287
= 6822 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 415 6830
= 4522 4728
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 722 6838
all 6839
spec 332 17 1033
spec 6840 5 6841
spec 6831 1 6842
mp 320 6843 1033
mp 329 6821 6844
= 118 286
imp 6846 89
all 6847
imp 6848 89
imp 6790 191
imp 983 6850
+ 5 17
imp 113 5441
imp 946 6853
all 6854
spec 130 198 1033
spec 6855 17 6856
spec 6851 6852 6857
mp 393 6858 1033
= 18 6852
spec 6847 5 1033
spec 1468 5 1469
mp 6860 6861 6862
intro 6863
mp 6849 6859 6864
mp 6813 6845 6865
mp 209 6809 6866
intro 6867
intro 6868
intro 6869
gen 6870
gen 6871
gen 6872
mp 399 6755 6873
intro 6874
= 174 17
imp 6876 89
all 6877
imp 6878 89
spec 186 5 1033
+ 376 1
= 6881 17
imp 6882 89
all 6883
imp 6884 89
= 527 282
imp 6886 89
all 6887
imp 6888 89
+ 282 1
= 6890 5
imp 6891 89
all 6892
imp 6893 89
imp 6894 5441
imp 6889 6895
spec 6799 42 6800
spec 6896 5 6897
mp 380 6898 1033
imp 191 6894
imp 408 6900
+ 4164 1
= 6902 5
imp 6903 89
all 6904
imp 6905 89
imp 191 6906
imp 722 6907
all 6908
spec 367 17 1033
spec 6909 1 6910
spec 6901 5 6911
mp 329 6912 6844
imp 126 89
imp 6914 393
spec 374 5 1033
spec 6915 1 6916
mp 205 6917 1033
mp 372 6913 6918
mp 6885 6899 6919
mp 6879 6880 6920
intro 6921
dne 6922
intro 6923
intro 6924
gen 6925
gen 6926
gen 6927
mp 385 6875 6928
intro 6929
imp 2575 89
spec 215 1 1033
spec 214 5 6932
imp 6914 6759
spec 211 5 1033
spec 6934 1 6935
mp 205 6936 1033
mp 209 6933 6937
imp 548 126
spec 115 5 1033
spec 6939 1 6940
subst 2575 1 5 1033 2584
mp 109 6941 6942
mp 113 1033 6943
intro 6944
mp 6931 6938 6945
intro 6946
gen 6947
gen 6948
mp 375 6930 6949
intro 6950
= 25 173
imp 6952 89
all 6953
imp 6954 89
= 118 429
imp 6956 89
all 6957
imp 6958 89
imp 5441 126
imp 6959 6960
= 133 17
imp 6962 89
all 6963
imp 6964 89
imp 113 6790
imp 6965 6966
all 6967
spec 130 5 1033
spec 6968 6 6969
spec 6961 1 6970
spec 107 5 1033
mp 6955 6971 6972
mp 191 6973 1033
= 4237 17
imp 6975 89
all 6976
imp 6977 89
= 164 17
imp 6979 89
all 6980
imp 6981 89
= 4237 140
imp 6983 89
all 6984
imp 6985 89
+ 132 283
+ 6987 1
= 6988 138
imp 6989 89
all 6990
imp 6991 89
= 139 5
imp 6993 89
all 6994
imp 6995 89
= 6988 5
imp 6997 89
all 6998
imp 6999 89
imp 6996 7000
imp 6992 7001
+ 283 676
+ 7003 1
= 7004 17
imp 7005 89
all 7006
imp 7007 89
= 7004 5
imp 7009 89
all 7010
imp 7011 89
imp 113 7012
imp 7008 7013
all 7014
spec 130 286 1033
spec 7015 25 7016
spec 7002 5 7017
= 118 117
imp 7019 89
all 7020
imp 7021 89
= 133 132
imp 7023 89
all 7024
imp 7025 89
= 3587 5
imp 7027 89
all 7028
imp 7029 89
= 6988 1477
imp 7031 89
all 7032
imp 7033 89
imp 7030 7034
imp 7026 7035
= 3587 283
imp 7037 89
all 7038
imp 7039 89
+ 4114 1
+ 283 5
= 7041 7042
imp 7043 89
all 7044
imp 7045 89
imp 113 7046
imp 7040 7047
all 7048
= 5266 117
imp 7050 89
all 7051
imp 7052 89
+ 4112 1
= 7054 140
imp 7055 89
all 7056
imp 7057 89
imp 113 7058
imp 7053 7059
all 7060
all 7061
spec 149 17 1033
spec 7062 17 7063
spec 7049 117 7064
spec 7036 1 7065
spec 97 17 1033
mp 7022 7066 7067
= 312 5
imp 7069 89
all 7070
imp 7071 89
= 287 5
imp 7073 89
all 7074
imp 7075 89
imp 197 7030
imp 7076 7077
spec 239 117 1033
spec 7078 1 7079
+ 138 287
= 296 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 7072
imp 7072 7088
imp 7090 89
imp 7089 7091
+ 4114 679
= 678 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 7076
imp 7076 7100
imp 7102 89
imp 7101 7103
imp 7104 89
+ 342 752
= 4530 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
= 679 5
imp 7114 89
all 7115
imp 7116 89
imp 7113 7117
imp 7117 7113
imp 7119 89
imp 7118 7120
imp 7121 89
all 7122
spec 357 117 1033
spec 7123 17 7124
spec 7105 1 7125
mp 7089 1033 1033
intro 7127
intro 7128
mp 7092 7126 7129
intro 7130
dne 7131
= 1 140
refl 25
law 7134
subst 7133 25 5 1033 7135
subst 4404 5 25 7136 1033
mp 7088 7132 7137
mp 7072 7080 7138
mp 197 7139 1033
mp 6790 7068 7140
mp 6986 7018 7141
= 140 1
imp 7143 6996
spec 115 25 1033
spec 7144 5 7145
mp 110 7146 1033
mp 6982 7142 7147
intro 7148
imp 5223 5129
spec 194 17 1033
spec 7150 5 7151
mp 946 7152 1033
= 4792 1
= 4792 118
refl 4781
law 7156
subst 7155 0 1 5921 7157
subst 7154 25 5 1033 7158
= 1 4792
subst 7160 4781 17 4783 7157
subst 5107 4781 5 7159 7161
mp 37 7153 7162
intro 7163
mp 197 7149 7164
mp 6978 1033 7165
intro 7166
gen 7167
mp 112 6974 7168
intro 7169
dne 7170
intro 7171
intro 7172
gen 7173
gen 7174
gen 7175
mp 368 6951 7176
intro 7177
+ 0 312
= 321 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
+ 0 287
= 6822 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 7072
spec 280 17 1033
spec 7195 1 7196
+ 342 310
+ 4792 312
= 7198 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
+ 286 284
+ 4781 287
= 7207 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
= 400 7187
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7215 7222
+ 282 677
+ 286 679
= 7224 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
= 3388 4728
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7232 7239
all 7240
imp 4162 3290
all 7242
all 7243
spec 308 17 1033
spec 7244 1 7245
spec 7241 0 7246
spec 7223 5 7247
+ 810 284
= 7249 401
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
+ 5 0
= 1 4781
add0 5
law 7259
refl 7257
law 7261
subst 7258 7257 5 7260 7262
refl 8
law 7264
spec 6831 8 6842
mp 350 7266 1033
subst 6830 8 8 7265 7267
subst 7256 5 7257 7263 7268
mp 7206 7248 7269
mp 7186 7197 7270
intro 7271
mp 351 1033 7272
= 7198 322
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
+ 810 287
= 6822 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7256 7288
spec 6840 8 6841
spec 7289 5 7290
+ 132 0
+ 7292 287
= 6822 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7222 7215
imp 7239 7232
all 7302
all 4163
all 7304
spec 337 17 1033
spec 7305 1 7306
spec 7303 0 7307
spec 7301 5 7308
imp 7072 7194
spec 340 17 1033
spec 7310 1 7311
mp 259 7312 1033
mp 7186 7309 7313
subst 7300 8 8 7265 7314
subst 7256 7257 5 7260 7315
mp 7280 7291 7316
intro 7317
mp 352 7273 7318
intro 7319
gen 7320
gen 7321
gen 7322
mp 358 7178 7323
intro 7324
= 311 7179
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
+ 17 4900
= 7333 271
imp 7334 89
all 7335
imp 7336 89
spec 7330 0 1033
+ 0 70
= 4843 7339
spec 7335 1 1033
= 7333 1
= 153 1
+ 0 153
= 1 7344
= 7344 1
+ 0 3405
spec 3 3405 1033
= 7344 2
refl 7339
law 7350
subst 7349 70 3405 3454 7351
subst 7346 7347 3405 7348 7352
subst 7345 7339 3405 7353 7351
subst 7343 3405 7339 7354 3454
= 1 153
refl 70
law 7357
subst 7356 70 5 1033 7358
subst 548 70 7339 7355 7359
= 7333 25
refl 4843
law 7362
subst 7361 2216 0 4906 7363
subst 7342 7257 5 7260 7364
subst 7342 5 7339 7360 7365
mp 7340 7341 7366
intro 7367
mp 7337 7338 7368
intro 7369
mp 7332 1033 7370
intro 7371
gen 7372
mp 235 1033 7373
intro 7374
dne 7375
intro 7376
gen 7377
gen 7378
mp 341 7325 7379
intro 7380
+ 4316 677
+ 4221 679
= 7382 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
+ 132 676
+ 7391 2403
+ 6987 752
= 7392 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
= 4339 7383
imp 7401 89
all 7402
imp 7403 89
spec 7398 5 1033
spec 7402 1 1033
= 4339 1
+ 17 296
+ 117 3384
= 7409 1
+ 17 297
+ 117 3388
= 7412 1
= 1 4244
= 4244 1
subst 7415 4220 4217 4243 4248
subst 7414 288 4217 7416 4247
= 7412 118
refl 7411
law 7419
subst 7418 297 3464 3522 7420
subst 7413 4224 4217 4229 7421
subst 7413 4217 288 7417 7422
= 7409 118
refl 7408
law 7425
subst 7424 296 297 1033 7426
subst 7410 7411 288 7423 7427
= 1 7409
subst 7424 296 3537 3597 7426
subst 7410 4319 4289 4324 7430
subst 7429 7408 4289 7431 7426
subst 7407 4315 4289 4338 4343
subst 7407 4289 7408 7432 7433
subst 7407 7408 288 7428 7434
mp 289 7406 7435
intro 7436
mp 7404 7405 7437
intro 7438
mp 7400 1033 7439
intro 7440
gen 7441
mp 300 1033 7442
intro 7443
dne 7444
mp 7390 1033 7445
intro 7446
gen 7447
mp 303 1033 7448
intro 7449
dne 7450
intro 7451
gen 7452
gen 7453
gen 7454
gen 7455
mp 338 7381 7456
intro 7457
= 400 6823
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
= 3388 4405
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
spec 7470 1 1033
= 313 311
spec 7460 5 1033
+ 132 2348
= 1 7476
refl 311
law 7478
subst 7477 311 313 1033 7479
mp 7474 7475 7480
intro 7481
mp 7462 7473 7482
intro 7483
mp 7472 1033 7484
intro 7485
gen 7486
mp 316 1033 7487
intro 7488
dne 7489
mp 7465 1033 7490
intro 7491
gen 7492
mp 319 1033 7493
intro 7494
dne 7495
intro 7496
gen 7497
gen 7498
gen 7499
mp 333 7458 7500
intro 7501
= 3384 680
imp 7503 89
all 7504
imp 7505 89
spec 3230 5 1033
spec 7504 1 1033
= 7408 7411
+ 1 3384
+ 1 3388
= 7510 7511
= 3384 3388
imp 7512 7513
+ 1 6330
= 7515 13
= 6330 5
imp 7516 7517
all 7518
spec 46 296 1033
spec 7519 297 7520
spec 7514 17 7521
= 1 7412
subst 7523 7411 4217 7422 7420
subst 7415 4217 7411 7524 7416
subst 7407 288 7411 7525 1033
= 1 4339
subst 7527 285 4289 7433 4342
subst 7410 4289 285 7528 7431
subst 7410 285 7411 7526 7529
mp 7509 7522 7530
mp 298 7508 7531
intro 7532
mp 7506 7507 7533
intro 7534
mp 3232 1033 7535
intro 7536
gen 7537
mp 291 1033 7538
intro 7539
dne 7540
mp 687 1033 7541
intro 7542
gen 7543
mp 294 1033 7544
intro 7545
dne 7546
intro 7547
gen 7548
gen 7549
gen 7550
gen 7551
mp 309 7502 7552
intro 7553
= 312 117
imp 7555 89
all 7556
imp 7557 89
+ 117 151
= 312 7559
imp 7560 89
all 7561
imp 7562 89
= 312 151
imp 7564 89
all 7565
imp 7566 89
= 287 1477
imp 7568 89
all 7569
imp 7570 89
= 287 132
imp 7572 89
all 7573
imp 7574 89
imp 7571 7575
imp 7076 7576
= 679 18
imp 7578 89
all 7579
imp 7580 89
= 679 17
imp 7582 89
all 7583
imp 7584 89
imp 7581 7585
imp 7117 7586
all 7587
spec 268 117 1033
spec 7588 17 7589
spec 7577 153 7590
= 153 153
spec 7565 5 1033
refl 153
law 7594
mp 7592 7593 7595
intro 7596
mp 7567 7591 7597
= 247 270
spec 7561 1 1033
= 310 1
= 1 7559
refl 270
law 7603
subst 7602 270 271 1033 7604
+ 0 310
= 1 7606
= 7606 1
+ 0 1327
spec 3 1327 1033
= 7606 2
spec 3696 1 3697
refl 271
law 7613
subst 7611 247 1327 7612 7614
subst 7608 7609 1327 7610 7615
subst 7607 271 1327 7616 7614
subst 7601 1327 271 7617 7612
subst 7601 271 270 7605 7618
mp 7599 7600 7619
intro 7620
mp 7563 7598 7621
mp 7558 1033 7622
intro 7623
gen 7624
mp 274 1033 7625
intro 7626
dne 7627
mp 251 1033 7628
intro 7629
gen 7630
mp 277 1033 7631
intro 7632
dne 7633
intro 7634
gen 7635
gen 7636
mp 281 7554 7637
intro 7638
= 247 6852
imp 7640 89
all 7641
imp 7642 89
= 312 17
imp 7644 89
all 7645
imp 7646 89
= 312 18
imp 7648 89
all 7649
imp 7650 89
imp 7651 7072
imp 7647 7652
= 287 17
imp 7654 89
all 7655
imp 7656 89
= 287 18
imp 7658 89
all 7659
imp 7660 89
imp 7661 7076
imp 7657 7662
all 7663
spec 263 17 1033
spec 7664 1 7665
spec 7653 5 7666
mp 259 7667 1033
spec 4997 1 4998
subst 7072 8 13 7669 1033
mp 7643 7668 7670
intro 7671
intro 7672
gen 7673
gen 7674
gen 7675
mp 269 7639 7676
intro 7677
= 312 342
imp 7679 89
all 7680
= 287 117
imp 7682 89
all 7683
imp 7684 89
+ 810 1
= 7686 132
imp 7687 89
all 7688
imp 7689 89
spec 92 132 1033
subst 7117 0 17 2294 7691
intro 7692
= 118 0
imp 7694 89
all 7695
imp 7696 89
spec 245 17 1033
+ 0 132
= 4237 7699
imp 7700 89
all 7701
imp 7702 89
+ 0 5
= 1478 7704
imp 7705 89
all 7706
imp 7707 89
= 133 0
imp 7709 89
all 7710
imp 7711 89
imp 7708 7712
+ 7042 1
= 7714 18
imp 7715 89
all 7716
imp 7717 89
= 3587 17
imp 7719 89
all 7720
imp 7721 89
imp 7718 7722
all 7723
spec 171 17 1033
spec 7724 0 7725
spec 7713 117 7726
= 7686 7699
imp 7728 89
all 7729
imp 7730 89
= 4237 810
imp 7732 89
all 7733
imp 7734 89
= 6988 783
imp 7736 89
all 7737
imp 7738 89
+ 783 1
= 7740 5
imp 7741 89
all 7742
imp 7743 89
imp 7744 7000
imp 7739 7745
+ 0 117
spec 7015 342 7016
spec 7746 7747 7748
= 286 342
= 4221 1
imp 7751 7000
spec 115 286 1033
spec 7752 342 7753
= 1 810
refl 342
law 7756
subst 7755 342 286 4251 7757
mp 7750 7754 7758
mp 7735 7749 7759
= 133 7699
imp 7761 89
all 7762
imp 7763 89
= 7740 283
imp 7765 89
all 7766
imp 7767 89
imp 7030 7744
imp 7768 7769
+ 791 1
= 7771 17
imp 7772 89
all 7773
imp 7774 89
= 7771 5
imp 7776 89
all 7777
imp 7778 89
imp 113 7779
imp 7775 7780
all 7781
spec 130 342 1033
spec 7782 117 7783
spec 7770 7747 7784
mp 7690 7785 1033
= 117 7747
imp 2358 7030
spec 115 117 1033
spec 7788 7747 7789
= 1 7699
spec 3 117 1033
refl 7747
law 7793
subst 7791 7747 117 7792 7794
mp 7787 7790 7795
mp 7764 7786 7796
mp 7731 7760 7797
mp 7703 7727 7798
mp 7697 7698 7799
mp 462 7693 7800
intro 7801
= 1185 132
imp 7803 89
all 7804
imp 7805 89
= 7686 284
imp 7807 89
all 7808
imp 7809 89
= 7740 3233
imp 7811 89
all 7812
imp 7813 89
+ 3233 1
= 7815 5
imp 7816 89
all 7817
imp 7818 89
imp 7819 7744
imp 7814 7820
spec 7782 312 7783
spec 7821 117 7822
= 342 312
= 810 1
imp 7825 7744
spec 115 342 1033
spec 7826 312 7827
= 1 284
refl 312
law 7830
subst 7829 312 342 1033 7831
mp 7824 7828 7832
mp 7810 7823 7833
= 4927 132
imp 7835 89
all 7836
imp 7837 89
= 1185 2348
imp 7839 89
all 7840
imp 7841 89
= 7815 2370
imp 7843 89
all 7844
imp 7845 89
+ 2370 1
= 7847 5
imp 7848 89
all 7849
imp 7850 89
imp 7851 7819
imp 7846 7852
+ 2934 1
= 7854 17
imp 7855 89
all 7856
imp 7857 89
= 7854 5
imp 7859 89
all 7860
imp 7861 89
imp 113 7862
imp 7858 7863
all 7864
spec 130 312 1033
spec 7865 310 7866
spec 7853 117 7867
= 5266 676
imp 7869 89
all 7870
imp 7871 89
= 7815 677
imp 7873 89
all 7874
imp 7875 89
imp 113 7876
imp 7872 7877
= 6619 743
imp 7879 89
all 7880
imp 7881 89
+ 3252 1
= 7883 2403
imp 7884 89
all 7885
imp 7886 89
imp 113 7887
imp 7882 7888
all 7889
= 6674 117
imp 7891 89
all 7892
imp 7893 89
+ 2905 1
= 7895 153
imp 7896 89
all 7897
imp 7898 89
imp 113 7899
imp 7894 7900
all 7901
all 7902
spec 162 132 1033
spec 7903 132 7904
spec 7890 1 7905
spec 7878 5 7906
spec 97 132 1033
mp 7040 7907 7908
mp 209 7909 6937
mp 7842 7868 7910
= 310 117
= 2348 1
imp 7913 7851
spec 115 310 1033
spec 7914 117 7915
mp 7912 7916 1033
mp 7838 7911 7917
mp 7806 7834 7918
mp 7690 7802 7919
mp 7685 1033 7920
intro 7921
= 679 132
imp 7923 89
all 7924
imp 7925 89
spec 7924 1 1033
= 6823 810
= 4249 3514
= 677 132
imp 7929 7930
+ 1 3252
= 7932 13
= 3252 5
imp 7933 7934
all 7935
spec 46 287 1033
spec 7936 117 7937
spec 7931 132 7938
= 678 1
+ 2348 287
+ 2370 677
= 7942 1
* 283 25
* 676 140
= 7945 1
= 7945 679
refl 7944
law 7948
subst 7947 25 5 1033 7949
subst 7946 284 810 1033 7950
= 1 7945
* 676 118
+ 2370 679
= 7953 7954
* 743 8
+ 2403 752
= 7956 7957
all 7958
spec 74 283 1033
spec 7959 17 7960
spec 7955 1 7961
subst 7952 7944 7941 7962 7949
subst 7943 7944 810 7951 7963
= 678 4249
= 1 2370
refl 2348
law 7967
subst 7966 2348 132 1033 7968
refl 6823
law 7970
subst 7965 132 2348 7969 7971
subst 7940 7941 810 7964 7972
mp 7928 7939 7973
mp 7682 7927 7974
intro 7975
mp 7926 1033 7976
intro 7977
gen 7978
mp 112 1033 7979
intro 7980
dne 7981
mp 7685 1033 7982
intro 7983
mp 205 7922 7984
intro 7985
dne 7986
mp 7685 1033 7987
intro 7988
gen 7989
mp 7681 1033 7990
intro 7991
dne 7992
mp 7647 1033 7993
intro 7994
gen 7995
mp 250 1033 7996
intro 7997
dne 7998
intro 7999
intro 8000
gen 8001
gen 8002
gen 8003
mp 264 7678 8004
intro 8005
spec 219 1 1033
spec 218 0 8007
mp 244 8008 1033
mp 102 8009 2281
intro 8010
gen 8011
mp 246 8006 8012
intro 8013
= 2223 17
imp 8015 89
all 8016
imp 8017 89
= 118 153
imp 8019 89
all 8020
imp 8021 89
= 133 151
imp 8023 89
all 8024
imp 8025 89
= 152 5
imp 8027 89
all 8028
imp 8029 89
imp 8030 6790
imp 8026 8031
imp 113 7030
imp 7722 8033
all 8034
spec 130 17 1033
spec 8035 70 8036
spec 8032 5 8037
= 133 310
imp 8039 89
all 8040
imp 8041 89
imp 225 8042
spec 231 17 1033
spec 8043 1 8044
mp 225 8045 5860
mp 8022 8038 8046
imp 7343 8030
spec 115 70 1033
spec 8048 5 8049
mp 233 8050 1033
mp 8018 8047 8051
intro 8052
= 153 247
subst 8054 1 0 1033 7358
subst 7343 2216 0 4906 8055
subst 548 70 0 8056 7359
mp 463 1033 8057
intro 8058
mp 197 8053 8059
mp 122 1033 8060
intro 8061
gen 8062
mp 235 1033 8063
intro 8064
dne 8065
intro 8066
intro 8067
gen 8068
gen 8069
mp 240 8014 8070
intro 8071
+ 1709 1
= 8073 69
imp 8074 89
all 8075
imp 8076 89
= 25 1709
imp 8078 89
all 8079
imp 8080 89
= 118 1712
imp 8082 89
all 8083
imp 8084 89
+ 1712 1
= 8086 5
imp 8087 89
all 8088
imp 8089 89
imp 8090 126
imp 8085 8091
* 5 51
spec 6968 8093 6969
spec 8092 59 8094
= 5 8093
spec 6939 8093 6940
= 1 1709
spec 53 5 1033
refl 8093
law 8100
subst 8098 8093 5 8099 8101
mp 8096 8097 8102
mp 8081 8095 8103
= 25 17
imp 8105 89
all 8106
imp 8107 89
= 8086 153
imp 8109 89
all 8110
imp 8111 89
imp 225 8112
imp 7022 8113
= 152 310
imp 8115 89
all 8116
imp 8117 89
imp 113 8118
imp 7026 8119
all 8120
= 4927 153
imp 8122 89
all 8123
imp 8124 89
imp 113 8125
imp 5265 8126
all 8127
all 8128
spec 162 5 1033
spec 8129 5 8130
spec 8121 51 8131
spec 8114 1 8132
spec 97 5 1033
mp 8108 8133 8134
mp 225 8135 1033
mp 8077 8104 8136
intro 8137
gen 8138
gen 8139
mp 232 8072 8140
intro 8141
spec 6799 1 6800
spec 6854 5 8143
imp 549 5441
imp 126 8145
spec 215 5 1033
spec 8146 1 8147
mp 113 8148 1033
mp 192 8149 1033
mp 191 8144 8150
mp 209 8151 1033
mp 6879 6880 8152
intro 8153
dne 8154
intro 8155
intro 8156
gen 8157
gen 8158
mp 220 8142 8159
intro 8160
mp 197 6287 1033
= 506 117
imp 8163 89
all 8164
imp 8165 89
spec 8164 1 1033
+ 505 5
= 8168 1
= 1 138
refl 140
law 8171
subst 8170 140 17 1033 8172
subst 560 17 140 8173 2293
= 8168 133
+ 51 1467
+ 117 198
+ 132 6
= 1 8178
= 8178 1
+ 132 1241
= 8181 1
+ 51 1477
= 8183 221
spec 3515 1 3516
refl 1445
law 8186
subst 8184 118 1467 8185 8187
+ 132 221
+ 51 133
= 8189 8190
+ 283 8
+ 5 3587
= 8192 8193
all 8194
spec 34 117 1033
spec 8195 51 8196
spec 8191 1 8197
subst 8182 1445 8176 8188 8198
= 8178 133
= 6 1
spec 15 1 1033
spec 14 51 8202
+ 5 51
= 1 8204
= 8204 1
s 2109
s 7257
= 8208 198
add0 1
law 8210
refl 8207
law 8212
subst 8209 2109 1 8211 8213
addS 1 0
law 8215
subst 8206 8207 198 8214 8216
refl 1523
law 8218
subst 8205 1523 198 8217 8219
subst 8201 1523 221 8203 8220
refl 8177
law 8222
subst 8200 198 221 8221 8223
subst 8180 1444 8176 8199 8224
subst 8179 8177 8176 8225 8223
+ 51 132
+ 8227 5
= 8228 1
+ 8227 1
= 8230 8190
spec 1245 117 1246
spec 8231 1 8232
subst 8229 1445 8176 8188 8233
= 8168 13
= 505 1
spec 3515 51 3516
+ 132 51
= 1 8238
= 8238 1
s 4792
s 7292
= 8242 198
refl 8241
law 8244
subst 8243 4792 117 4794 8245
addS 117 0
law 8247
subst 8240 8241 429 8246 8248
refl 1464
law 8250
subst 8239 1464 429 8249 8251
subst 8236 1464 1208 8237 8252
refl 527
law 8254
subst 8235 429 1208 8253 8255
subst 8169 1553 8176 8234 8256
subst 8169 8176 8177 8226 8257
subst 8175 198 5 5961 8258
subst 8169 140 17 8174 8259
mp 943 8167 8260
intro 8261
mp 8166 1033 8262
intro 8263
gen 8264
mp 201 8162 8265
intro 8266
dne 8267
mp 946 1033 8268
intro 8269
= 117 118
subst 8271 0 1 5921 7161
subst 5107 25 5 1033 8272
mp 37 1033 8273
intro 8274
dne 8275
mp 946 1033 8276
intro 8277
mp 197 8270 8278
intro 8279
dne 8280
mp 946 1033 8281
intro 8282
gen 8283
mp 112 1033 8284
intro 8285
dne 8286
intro 8287
intro 8288
gen 8289
gen 8290
mp 216 8161 8291
intro 8292
imp 191 89
= 8 173
imp 8295 89
all 8296
imp 8297 89
imp 8294 8298
all 8299
imp 211 8300
all 8301
imp 102 89
imp 8303 244
all 8304
ind 211
mp 102 1033 2281
intro 8307
dne 8308
intro 8309
gen 8310
mp 8305 8306 8311
= 25 429
imp 8313 89
all 8314
imp 8315 89
= 8 505
imp 8317 89
all 8318
imp 8319 89
spec 180 1 1033
spec 179 17 8321
imp 6790 89
imp 8323 5291
spec 8324 1 1033
imp 6790 5245
spec 180 17 1033
spec 8326 1 8327
mp 126 8328 1033
subst 5223 198 5 5961 8329
mp 946 1033 8330
intro 8331
mp 6914 8325 8332
mp 6759 8322 8333
subst 8320 198 5 5961 8334
mp 8316 1033 8335
intro 8336
gen 8337
mp 201 8162 8338
intro 8339
dne 8340
mp 8298 1033 8341
intro 8342
= 8 429
imp 8344 89
all 8345
imp 8346 89
spec 102 6 1033
subst 8347 0 1 5921 8348
mp 8298 1033 8349
intro 8350
mp 197 8343 8351
intro 8352
dne 8353
intro 8354
gen 8355
intro 8356
gen 8357
mp 8302 8312 8358
mp 212 8293 8359
intro 8360
= 198 0
imp 8362 89
= 6 198
imp 8364 89
all 8365
imp 8366 89
imp 8363 8367
imp 203 8368
all 8369
imp 5902 89
= 0 198
imp 8372 89
all 8373
imp 8374 89
imp 8371 8375
ind 203
mp 5902 1033 2518
intro 8378
dne 8379
intro 8380
mp 8376 8377 8381
= 198 198
spec 8365 1 1033
refl 198
law 8385
mp 8383 8384 8386
intro 8387
intro 8388
intro 8389
gen 8390
mp 8370 8382 8391
mp 204 8361 8392
intro 8393
mp 191 8144 1033
spec 115 1 1033
spec 114 5 8396
mp 2575 8397 4762
mp 209 8395 8398
mp 6879 6880 8399
intro 8400
intro 8401
gen 8402
gen 8403
mp 195 8394 8404
intro 8405
nz 1
law 8407
+ 5 198
= 8409 7257
+ 1 6
= 8411 2109
= 6 0
imp 8412 8413
+ 1 173
= 8415 13
= 173 5
imp 8416 8417
all 8418
spec 46 198 1033
spec 8419 0 8420
spec 8414 5 8421
+ 17 6
= 8423 1
+ 173 5
= 8425 1
subst 8426 5 7257 7263 1033
+ 51 13
= 1 8425
+ 962 5
= 8430 1
+ 51 18
= 8432 221
refl 1243
law 8434
subst 8433 8 13 7669 8435
+ 962 1
+ 51 25
= 8437 8438
spec 1245 5 1246
spec 8439 1 8440
subst 8431 1243 8428 8436 8441
= 8425 13
spec 4997 51 4998
= 1 1462
= 1462 1
s 4781
= 8447 198
refl 8208
law 8449
subst 8448 7257 5 7260 8450
addS 5 0
law 8452
subst 8446 8208 6 8451 8453
refl 8204
law 8455
subst 8445 8204 6 8454 8456
subst 6168 8204 1241 8444 8457
refl 7
law 8459
subst 8443 6 1241 8458 8460
subst 8426 1242 8428 8442 8461
subst 8429 7 8428 8462 8460
+ 5 221
+ 17 1241
= 8465 1
+ 17 221
= 8467 8438
+ 117 8
+ 5 118
= 8469 8470
all 8471
spec 34 5 1033
spec 8472 51 8473
spec 8468 1 8474
subst 8466 1243 8428 8436 8475
= 8423 25
refl 8409
law 8478
subst 8477 198 221 8221 8479
subst 8424 8464 8428 8476 8480
subst 8424 8428 7 8463 8481
subst 8424 7 7257 8427 8482
mp 8410 8422 8483
mp 8362 8408 8484
mp 89 1033 8485
intro 8486
gen 8487
mp 184 1033 8488
intro 8489
dne 8490
intro 8491
gen 8492
mp 187 8406 8493
intro 8494
spec 5280 1 1033
+ 429 5
= 8497 198
subst 587 5 25 7136 4761
= 8497 1
+ 51 42
s 25
s 140
= 1 8503
= 8503 1
+ 42 51
+ 376 51
= 8507 1
+ 1 962
= 8464 1243
spec 34 1 1033
spec 33 51 8511
spec 8510 17 8512
+ 1 1462
+ 5 1464
= 8515 8
refl 8514
law 8517
subst 8516 1462 962 1470 8518
= 6881 8470
spec 23 1 1033
spec 22 17 8521
spec 8520 51 8522
subst 8508 8514 8509 8519 8523
subst 8508 8509 8501 8513 8524
s 42
= 1 8507
+ 42 0
s 8528
+ 376 0
s 8530
= 8531 198
add0 42
law 8533
refl 8529
law 8535
subst 8532 8528 42 8534 8536
addS 42 0
law 8538
subst 8508 8529 8526 8537 8539
refl 8506
law 8541
subst 8527 8506 8526 8540 8542
= 8503 198
refl 8502
law 8545
subst 8544 25 42 6420 8546
subst 8505 8526 8506 8543 8547
subst 8505 8506 8501 8525 8548
subst 8504 8502 8501 8549 8546
+ 1208 5
= 8551 1
+ 51 140
= 8553 221
refl 8438
law 8555
subst 8554 25 42 6420 8556
spec 1554 1 1555
subst 8552 8438 8501 8557 8558
= 8497 13
= 429 1
= 1 1464
= 1464 1
= 8241 198
refl 8447
law 8565
subst 8564 4781 17 4783 8566
addS 17 0
law 8568
subst 8563 8447 173 8567 8569
refl 1462
law 8571
subst 8562 1462 173 8570 8572
subst 8561 1462 962 1470 8573
refl 174
law 8575
subst 8560 173 962 8574 8576
subst 8500 8437 8501 8559 8577
subst 8500 8501 8502 8550 8578
subst 8498 25 5 8499 8579
mp 175 8496 8580
intro 8581
mp 5282 1033 8582
intro 8583
gen 8584
mp 112 1033 8585
intro 8586
dne 8587
intro 8588
gen 8589
gen 8590
mp 181 8495 8591
intro 8592
spec 135 1 1033
+ 118 5
= 8595 18
= 1478 118
= 1477 117
imp 8597 8598
= 7041 8
= 4114 5
imp 8600 8601
all 8602
spec 40 118 1033
spec 8603 17 8604
spec 8599 5 8605
+ 1477 17
= 8607 1
+ 1 376
+ 138 5
= 1 8610
= 8610 1
+ 282 5
= 8613 1
+ 5 1467
spec 8472 1 8473
spec 32 117 8616
+ 17 1477
= 8618 25
refl 8470
law 8620
subst 8619 118 1467 8185 8621
+ 17 133
= 6890 8623
= 164 8469
all 8625
spec 23 5 1033
spec 8626 117 8627
spec 8624 1 8628
subst 8614 8470 8615 8622 8629
subst 8614 8615 8609 8617 8630
= 8610 13
refl 164
law 8633
subst 8632 140 376 6709 8634
subst 8612 6881 8609 8631 8635
subst 8611 164 8609 8636 8634
+ 1467 5
+ 6764 17
= 8639 1
+ 1 140
+ 5 138
= 8642 8
refl 8641
law 8644
subst 8643 140 376 6709 8645
+ 6764 1
= 8647 1448
spec 22 117 8521
spec 8648 5 8649
subst 8640 8641 8609 8646 8650
= 8607 42
refl 8595
law 8653
subst 8652 118 1467 8185 8654
subst 8608 8638 8609 8651 8655
subst 8608 8609 164 8637 8656
subst 8608 164 18 1033 8657
mp 8596 8606 8658
mp 119 8594 8659
intro 8660
mp 137 1033 8661
intro 8662
gen 8663
mp 167 1033 8664
intro 8665
dne 8666
intro 8667
gen 8668
gen 8669
gen 8670
mp 172 8593 8671
intro 8672
+ 863 1
= 8674 151
imp 8675 89
all 8676
imp 8677 89
+ 3135 1
= 8679 863
imp 8680 89
all 8681
imp 8682 89
+ 3407 312
+ 863 8684
= 8685 151
spec 8681 8684 1033
+ 847 64
+ 3135 8688
= 8689 1327
= 1 4112
refl 7042
law 8692
subst 8691 7042 132 1033 8693
subst 2188 132 7042 8694 5409
* 4112 5
+ 847 8696
+ 3135 8697
* 4112 1
= 8698 8699
= 1 1477
refl 118
law 8702
subst 8701 118 17 1033 8703
subst 560 17 118 8704 2293
= 8698 1
+ 3407 3347
+ 3420 8707
+ 64 8708
* 7042 118
* 4112 1477
= 1 8711
= 8711 1
* 6771 1467
+ 17 676
* 8715 6764
= 8716 1
+ 64 3407
+ 3420 3347
+ 8718 8719
+ 3550 847
+ 3422 3358
+ 8721 8722
= 8723 1
+ 3407 8719
+ 64 8725
+ 847 8722
+ 3550 8727
+ 3550 1
= 8728 8729
+ 847 3504
+ 847 1
+ 3422 8732
= 8731 8733
+ 3347 8
+ 5 3602
= 8735 8736
all 8737
spec 34 3407 1033
spec 8738 3420 8739
spec 8734 3347 8740
refl 8726
law 8742
subst 8730 8725 8708 8741 8743
+ 8721 1
+ 3550 8732
= 8745 8746
+ 849 5
+ 8748 1
+ 849 8
= 8749 8750
all 8751
spec 23 64 1033
spec 8752 3407 8753
spec 8747 8719 8754
subst 8724 8726 8709 8744 8755
* 5 1467
* 283 1467
+ 8757 8758
* 17 6764
* 676 6764
+ 8760 8761
= 8762 1
+ 8718 8758
+ 8721 8761
= 8765 8745
= 8761 1
+ 287 863
+ 677 3135
= 8769 1
+ 3420 863
+ 3422 3135
= 8772 3504
spec 3414 117 3415
refl 8771
law 8775
subst 8773 863 3347 8774 8776
+ 1 3135
= 8769 8778
refl 8768
law 8780
subst 8779 287 3420 3432 8781
subst 8770 8771 8719 8777 8782
* 676 8
+ 677 679
= 8784 8785
spec 7959 1 7960
spec 8786 117 8787
subst 8767 8768 8719 8783 8788
refl 8764
law 8790
subst 8766 8758 8719 8789 8791
+ 1 8761
= 8762 8793
= 8760 1
+ 59 3407
+ 69 847
+ 1 847
= 8797 8798
= 70 3405
spec 66 5 1033
spec 8800 1 8801
refl 8796
law 8803
subst 8799 59 64 8802 8804
* 117 8
+ 153 247
= 8806 8807
all 8808
spec 74 5 1033
spec 8809 1 8810
spec 72 117 8811
subst 8795 8796 8718 8805 8812
refl 8759
law 8814
subst 8794 8757 8718 8813 8815
subst 8763 8764 8720 8792 8816
* 8715 1
+ 70 679
= 8818 8819
* 140 1
+ 247 59
= 8821 8822
all 8823
spec 80 5 1033
spec 8824 283 8825
spec 8820 1467 8826
subst 8717 8759 8720 8817 8827
subst 8717 8720 8709 8756 8828
* 6771 118
* 8715 1477
= 8831 8818
refl 8830
law 8833
subst 8832 118 1467 8185 8834
* 1 1477
= 8711 8836
spec 6490 5 6491
refl 8710
law 8839
subst 8837 7042 6771 8838 8840
subst 8713 8830 8714 8835 8841
subst 8713 8714 8709 8829 8842
subst 8712 8710 8709 8843 8840
+ 3420 3407
+ 64 8845
+ 3347 8846
+ 3422 847
+ 3550 8848
+ 3358 8849
= 8850 1
+ 3347 8845
+ 64 8852
+ 3358 8848
+ 3550 8854
= 8855 8729
= 8854 1
+ 3347 3407
+ 3420 8858
+ 3358 847
+ 3422 8860
= 8861 3504
+ 3358 1
+ 1 3358
= 8863 8864
spec 15 3347 1033
spec 8865 3407 8866
refl 8859
law 8868
subst 8862 8858 8707 8867 8869
+ 3358 3504
+ 3422 8863
= 8871 8872
* 283 743
+ 8874 8
+ 8874 1
+ 5 8876
= 8875 8877
all 8878
spec 34 3347 1033
spec 8879 3420 8880
spec 8873 3407 8881
subst 8857 8859 8708 8870 8882
refl 8853
law 8884
subst 8856 8852 8708 8883 8885
+ 3358 8729
+ 3550 8863
= 8887 8888
spec 8879 64 8880
spec 8889 8845 8890
subst 8851 8853 8709 8886 8891
* 7042 1
+ 3407 8893
+ 3347 8894
+ 3358 8697
= 8896 8863
= 8697 1
+ 64 3420
+ 3407 8899
+ 3550 3422
+ 847 8901
= 8902 1
+ 3407 3420
+ 64 8904
+ 847 3422
+ 3550 8906
= 8907 8729
= 8732 8798
spec 15 3407 1033
spec 8909 3420 8910
refl 8905
law 8912
subst 8908 8904 8845 8911 8913
+ 847 8729
= 8915 8746
spec 8738 64 8739
spec 8916 3420 8917
subst 8903 8905 8846 8914 8918
= 8697 8732
= 8696 1
* 6771 1
* 8715 5
= 8923 1
+ 59 287
+ 69 677
= 8926 1
+ 64 287
+ 3550 677
= 8929 8729
refl 8928
law 8931
subst 8930 287 3420 3432 8932
= 8926 4249
refl 8925
law 8935
subst 8934 59 64 8802 8936
subst 8927 8928 8899 8933 8937
spec 8820 1 8826
subst 8924 8925 8899 8938 8939
= 8696 64
refl 8893
law 8942
subst 8941 7042 6771 8838 8943
subst 8921 8922 8899 8940 8944
refl 8894
law 8946
subst 8920 8893 8899 8945 8947
subst 8898 8900 8846 8919 8948
refl 8895
law 8950
subst 8897 8894 8846 8949 8951
+ 1 8697
= 8698 8953
+ 863 8894
refl 8955
law 8956
subst 8954 863 3347 8774 8957
subst 8706 8895 8847 8952 8958
subst 8706 8847 8709 8892 8959
subst 8706 8709 8710 8844 8960
subst 8700 118 17 8705 8961
subst 8690 7042 132 8695 8962
mp 8686 8687 8963
intro 8964
mp 8683 1033 8965
intro 8966
gen 8967
mp 121 1033 8968
intro 8969
dne 8970
mp 8678 1033 8971
intro 8972
gen 8973
mp 136 1033 8974
intro 8975
dne 8976
intro 8977
intro 8978
gen 8979
gen 8980
gen 8981
gen 8982
mp 163 8673 8983
intro 8984
+ 723 1
= 8986 138
imp 8987 89
all 8988
imp 8989 89
+ 4063 1
= 8991 723
imp 8992 89
all 8993
imp 8994 89
+ 723 8
= 8996 138
spec 8993 8 1033
+ 4063 18
= 8999 1467
= 8999 7054
= 8999 1
+ 5 4316
+ 1 9003
+ 7042 118
+ 4112 1477
= 1 9006
= 9006 1
+ 6771 1467
+ 8715 6764
= 9010 1
+ 1 4316
+ 5 9012
spec 32 4316 8616
+ 283 1467
+ 5 9015
+ 676 6764
+ 17 9017
= 9018 25
= 9017 1
+ 1 723
+ 5 4063
= 9022 8
spec 6490 117 6491
refl 9021
law 9025
subst 9023 723 4316 9024 9026
+ 743 8
+ 5 6619
= 9028 9029
all 9030
spec 34 283 1033
spec 9031 1 9032
spec 6377 117 9033
subst 9020 9021 9012 9027 9034
refl 9016
law 9036
subst 9019 9015 9012 9035 9037
+ 8715 1
+ 17 5266
= 9039 9040
spec 8626 283 8627
spec 9041 1467 9042
subst 9011 9016 9013 9038 9043
subst 9011 9013 9004 9014 9044
+ 6771 118
+ 8715 1477
= 9047 9039
refl 9046
law 9049
subst 9048 118 1467 8185 9050
+ 1 1477
= 9006 9052
refl 9005
law 9054
subst 9053 7042 6771 8838 9055
subst 9008 9046 9009 9051 9056
subst 9008 9009 9004 9045 9057
subst 9007 9005 9004 9058 9055
+ 4316 13
+ 7391 6852
= 9061 1
+ 1 6771
+ 117 9063
+ 5 8715
+ 132 9065
= 9066 1
+ 117 6771
+ 1 9068
+ 132 8715
+ 5 9070
= 9071 8
+ 132 25
= 9073 8623
spec 8195 5 8196
spec 9074 283 9075
refl 9069
law 9077
subst 9072 9068 9003 9076 9078
spec 8195 1 8196
spec 1449 6771 9080
subst 9067 9069 9004 9079 9081
+ 283 13
+ 117 9083
+ 676 6852
+ 132 9085
= 9086 133
= 9085 1
+ 1 7042
+ 5 4112
= 9090 8
refl 9089
law 9092
subst 9091 7042 6771 8838 9093
spec 6377 5 9033
subst 9088 9089 9063 9094 9095
refl 9084
law 9097
subst 9087 9083 9063 9096 9098
+ 7391 1
+ 132 5266
= 9100 9101
= 7714 8192
all 9103
spec 23 117 1033
spec 9104 283 9105
spec 9102 13 9106
subst 9062 9084 9064 9099 9107
subst 9062 9064 9004 9082 9108
+ 4316 8
+ 7391 18
= 9111 9100
refl 9110
law 9113
subst 9112 8 13 7669 9114
+ 1 18
= 8999 9116
refl 8996
law 9118
subst 9117 723 4316 9024 9119
subst 9002 9110 9060 9115 9120
subst 9002 9060 9004 9109 9121
subst 9002 9004 9005 9059 9122
subst 9001 118 17 8705 9123
subst 9000 7042 132 8695 9124
mp 8997 8998 9125
intro 9126
mp 8995 1033 9127
intro 9128
gen 9129
mp 121 1033 9130
intro 9131
dne 9132
mp 8990 1033 9133
intro 9134
gen 9135
mp 136 1033 9136
intro 9137
dne 9138
intro 9139
intro 9140
gen 9141
gen 9142
gen 9143
gen 9144
mp 150 8985 9145
intro 9146
= 1447 17
spec 5263 8 1033
+ 283 18
= 9150 1
= 9150 13
= 1 4114
refl 1477
law 9154
subst 9153 1477 117 1033 9155
subst 1654 117 1477 9156 1686
+ 1 6764
+ 4114 5
= 1 9159
= 9159 1
+ 4164 5
= 9162 1
+ 5 3514
spec 32 132 8616
+ 17 7042
= 9166 25
spec 3589 1 3590
refl 1448
law 9169
subst 9167 133 3514 9168 9170
+ 17 3587
= 6902 9172
spec 8626 132 8627
spec 9173 1 9174
subst 9163 1448 9164 9171 9175
subst 9163 9164 9158 9165 9176
= 9159 13
spec 3589 5 3590
refl 1478
law 9180
subst 9178 1477 6764 9179 9181
subst 9161 8647 9158 9177 9182
subst 9160 1478 9158 9183 9181
+ 132 13
+ 283 6852
= 9186 1
+ 5 4114
= 9188 8
refl 9052
law 9190
subst 9189 1477 6764 9179 9191
spec 6378 1 6379
spec 8194 5 9193
subst 9187 9052 9158 9192 9194
= 9150 3587
refl 1447
law 9197
subst 9196 8 13 7669 9198
subst 9151 9185 9158 9195 9199
subst 9151 9158 1478 9184 9200
subst 9152 1477 117 9157 9201
subst 9151 118 17 8705 9202
mp 9148 9149 9203
intro 9204
mp 5265 1033 9205
intro 9206
gen 9207
mp 121 1033 9208
intro 9209
dne 9210
mp 6965 1033 9211
intro 9212
gen 9213
mp 121 1033 9214
intro 9215
dne 9216
intro 9217
intro 9218
gen 9219
gen 9220
gen 9221
mp 131 9147 9222
intro 9223
= 7257 1
spec 111 0 1033
= 4781 1
subst 9227 5 1 1033 7260
mp 9225 9226 9228
intro 9229
intro 9230
gen 9231
gen 9232
mp 116 9224 9233
intro 9234
= 1523 198
spec 105 51 1033
= 1 6
subst 9238 198 221 8221 8386
subst 8206 221 198 9239 8203
mp 9236 9237 9240
intro 9241
gen 9242
mp 108 9235 9243
intro 9244
spec 100 1 1033
mp 3 9246 5065
intro 9247
gen 9248
mp 103 9245 9249
intro 9250
= 2109 1
spec 95 0 1033
mp 9252 9253 8211
intro 9254
gen 9255
mp 98 9251 9256
intro 9257
* 1 0
= 9259 0
spec 90 0 1033
mul0 1
law 9262
mp 9260 9261 9263
intro 9264
gen 9265
mp 93 9258 9266
intro 9267
* 69 198
* 5 198
* 17 9270
= 9269 9271
imp 84 9272
all 9273
* 59 0
* 5 9259
= 9275 9276
ind 84
* 69 0
= 9279 1
= 2216 70
= 1 2210
refl 9259
law 9283
subst 9282 9259 0 9263 9284
refl 2210
law 9286
subst 9281 0 9259 9285 9287
= 1 2216
subst 9289 2210 0 2248 9287
subst 2265 2210 9276 9288 9290
mul0 59
law 9292
subst 9280 0 9276 9291 9293
mp 9277 9278 9294
* 473 6
= 9296 1
+ 82 69
* 473 5
+ 9299 473
= 9300 1
+ 83 69
* 117 69
+ 9303 473
= 9304 1
+ 59 5
* 17 9306
+ 69 17
* 117 9308
= 9309 247
* 17 6
= 1 9311
mulS 5 1
law 9313
refl 9270
law 9315
subst 9312 9270 9306 9314 9316
refl 9307
law 9318
subst 9310 9306 9270 9317 9319
= 1 9309
* 117 448
+ 9303 247
= 9322 9323
spec 1742 59 1743
spec 9324 5 9325
subst 9321 9307 9302 9326 9319
subst 9305 9307 9271 9320 9327
+ 1 473
= 9300 9329
refl 9298
law 9331
subst 9330 82 83 1033 9332
subst 9301 9302 9271 9328 9333
mulS 69 1
law 9335
subst 9297 9298 9271 9334 9336
intro 9337
gen 9338
mp 9274 9295 9339
gen 9340
gen 9341
mp 87 9268 9342
intro 9343
* 342 5
= 9345 1
* 1 18
* 5 342
= 9348 1
+ 3405 64
+ 3407 3550
= 9351 1
+ 70 64
+ 153 3550
= 9354 2223
spec 66 1 1033
spec 65 5 9356
refl 9353
law 9358
subst 9355 64 59 9357 9359
+ 1 3550
= 9351 9361
spec 65 17 9356
refl 9350
law 9364
subst 9362 3405 70 9363 9365
subst 9352 9353 77 9360 9366
* 5 118
+ 3407 59
= 9368 9369
spec 74 1 1033
spec 73 17 9371
spec 9370 5 9372
subst 9349 9350 77 9367 9373
* 342 1
* 1 342
= 9375 9376
spec 66 18 1033
spec 9377 1 9378
subst 9346 9347 77 9374 9379
gen 9380
gen 9381
gen 9382
mp 81 9344 9383
intro 9384
* 17 8409
* 17 198
+ 69 9387
= 9386 9388
imp 72 9389
all 9390
* 5 2109
+ 59 2210
= 9392 9393
ind 72
* 17 7257
= 9396 1
= 69 1
+ 59 0
+ 69 0
= 9400 448
refl 9399
law 9402
subst 9401 0 2210 9290 9403
= 1 9400
add0 59
law 9406
subst 9405 9399 59 9407 9403
subst 9398 9399 9393 9404 9408
= 9396 70
refl 9392
law 9411
subst 9410 2109 1 8211 9412
subst 9397 59 9393 9409 9413
mp 9394 9395 9414
* 117 8423
= 9416 1
* 17 9
s 18
* 117 9419
= 9420 1
+ 68 17
* 117 18
+ 9423 117
= 9424 1
+ 71 17
+ 473 153
+ 9427 117
= 9428 1
+ 70 17
+ 69 9430
+ 153 117
+ 473 9432
= 9433 474
* 117 6
= 1 9435
mulS 17 1
law 9437
refl 9387
law 9439
subst 9436 9387 9430 9438 9440
refl 9431
law 9442
subst 9434 9430 9387 9441 9443
+ 9427 1
+ 473 2223
= 9445 9446
+ 5111 1
+ 532 8
= 9448 9449
all 9450
spec 23 69 1033
spec 9451 70 9452
spec 9447 17 9453
subst 9429 9431 9388 9444 9454
= 9424 1467
refl 9422
law 9457
subst 9456 68 71 1033 9458
subst 9425 9426 9388 9455 9459
mulS 17 8
law 9461
subst 9421 9422 9388 9460 9462
= 9416 247
addS 5 1
law 9465
refl 9386
law 9467
subst 9464 8409 9 9466 9468
subst 9417 9418 9388 9463 9469
intro 9470
gen 9471
mp 9391 9415 9472
gen 9473
gen 9474
mp 75 9385 9475
intro 9476
* 198 5
= 9270 9478
imp 65 9479
all 9480
= 9259 48
ind 65
= 2210 1
= 1 623
refl 48
law 9486
subst 9485 48 0 4785 9487
subst 9484 0 48 9488 9263
mp 9482 9483 9489
= 9311 1
= 9308 1
+ 64 5
* 6 17
= 1 9494
spec 62 1 1033
spec 61 5 9496
refl 9478
law 9498
subst 9495 9478 9493 9497 9499
= 9308 42
refl 9306
law 9502
subst 9501 59 64 1033 9503
subst 9492 9493 9478 9500 9504
subst 9491 9306 9478 9505 9314
intro 9506
gen 9507
mp 9481 9490 9508
gen 9509
mp 67 9477 9510
intro 9511
* 6 198
+ 9270 198
= 9513 9514
imp 61 9515
all 9516
+ 9259 0
= 6099 9518
ind 61
= 6103 1
+ 2210 0
= 1 9522
add0 9259
law 9524
refl 9518
law 9526
subst 9523 9518 9259 9525 9527
subst 2265 9259 9518 9528 9285
subst 9521 0 9518 9529 6107
mp 9519 9520 9530
* 173 6
= 9532 1
+ 5299 173
= 9534 1
+ 60 6
+ 69 5
+ 9537 173
= 9538 1
+ 60 5
s 9540
+ 9537 17
s 9542
= 9543 1
+ 9306 1
s 9545
+ 9308 5
s 9547
= 9548 1
+ 9306 198
+ 9308 6
= 9551 8411
refl 9550
law 9553
subst 9552 9306 9270 9317 9554
= 1 9551
addS 9306 1
law 9557
subst 9556 9550 9546 9558 9554
subst 9549 9550 9514 9555 9559
= 9543 198
+ 9537 1
+ 448 5
= 9562 9563
+ 5063 1
+ 474 5
= 9565 9566
all 9567
spec 29 59 1033
spec 9568 1 9569
spec 9564 5 9570
refl 9541
law 9572
subst 9561 9540 9545 9571 9573
subst 9544 9546 9514 9560 9574
addS 60 5
law 9576
subst 9539 9541 9514 9575 9577
= 9534 8415
subst 9579 58 60 1033 6238
subst 9535 9536 9514 9578 9580
mulS 6 1
law 9582
subst 9533 6236 9514 9581 9583
intro 9584
gen 9585
mp 9517 9531 9586
gen 9587
mp 63 9512 9588
intro 9589
* 51 198
= 9591 198
imp 56 9592
all 9593
* 51 0
= 9595 0
ind 56
mul0 51
law 9598
mp 9596 9597 9599
* 51 6
= 9601 1
+ 55 51
+ 1608 51
= 9604 1
+ 55 0
s 9606
+ 1608 0
s 9608
= 9609 1
s 55
s 1608
= 9612 198
refl 9611
law 9614
subst 9613 55 1 1033 9615
= 9609 198
add0 55
law 9618
refl 9607
law 9620
subst 9617 9606 55 9619 9621
subst 9610 9611 198 9616 9622
addS 55 0
law 9624
subst 9605 9607 198 9623 9625
mulS 51 1
law 9627
subst 9602 9603 198 9626 9628
intro 9629
gen 9630
mp 9594 9600 9631
mp 57 9590 9632
intro 9633
= 8093 1
+ 9259 1
+ 2210 5
= 9637 1
= 9637 13
refl 9636
law 9640
subst 9639 9259 0 9263 9641
subst 9638 2 1 5065 9642
mulS 1 0
law 9644
subst 9635 9636 1 9643 9645
gen 9646
mp 54 9634 9647
intro 9648
* 0 198
= 9650 0
imp 49 9651
all 9652
* 0 0
= 9654 0
ind 49
mul0 0
law 9657
mp 9655 9656 9658
* 0 6
= 9660 1
+ 48 0
+ 623 0
= 9663 1
add0 48
law 9665
subst 9664 48 0 1033 9666
mulS 0 1
law 9668
subst 9661 9662 0 9667 9669
intro 9670
gen 9671
mp 9653 9659 9672
mp 50 9649 9673
intro 9674
= 118 25
imp 9676 2329
= 133 8
imp 9678 2409
all 9679
spec 40 17 1033
spec 9680 5 9681
spec 9677 1 9682
= 376 1
spec 14 5 8202
subst 9684 13 8 9685 1033
subst 7143 42 8 9686 6420
mp 36 9683 9687
intro 9688
gen 9689
gen 9690
gen 9691
mp 47 9675 9692
intro 9693
+ 17 198
= 9695 8409
imp 9696 37
imp 38 9697
all 9698
= 7257 2109
imp 9700 109
ind 38
subst 9227 2109 1 8211 1033
subst 548 7257 1 9703 7263
intro 9704
mp 9701 9702 9705
= 8502 9
inj 25 8
law 9708
+ 117 6
= 9710 1
subst 9711 8409 9 9466 1033
= 1 9710
addS 17 1
law 9714
refl 9695
law 9716
subst 9713 9695 8502 9715 9717
subst 8505 9695 9 9712 9718
mp 9707 9709 9719
mp 36 1033 9720
intro 9721
intro 9722
gen 9723
mp 9699 9706 9724
gen 9725
gen 9726
mp 41 9694 9727
intro 9728
+ 117 18
= 9730 1
+ 342 5
= 9732 1
+ 6852 1
+ 17 118
= 359 9735
spec 8626 17 8627
spec 9736 1 9737
= 9732 13
refl 19
law 9740
subst 9739 18 6852 6862 9741
subst 9733 9734 31 9738 9742
= 1 9732
+ 342 1
+ 117 25
= 9745 9746
spec 1480 5 1481
spec 9747 1 9748
subst 9744 19 20 9749 9741
subst 9731 19 31 9743 9750
gen 9751
gen 9752
gen 9753
mp 35 9729 9754
intro 9755
+ 17 13
+ 140 17
= 1 9758
spec 1480 1 1481
spec 8625 5 9760
refl 26
law 9762
subst 9759 26 9757 9761 9763
= 9730 118
refl 20
law 9766
subst 9765 8 13 7669 9767
subst 9731 9757 26 9764 9768
subst 9733 20 26 9769 9749
gen 9770
gen 9771
gen 9772
mp 30 9756 9773
intro 9774
+ 18 198
+ 17 8409
= 9776 9777
imp 21 9778
all 9779
+ 8 0
+ 5 2109
= 9781 9782
ind 21
+ 18 0
= 9785 1
= 18 25
= 1 7257
refl 2109
law 9789
subst 9788 2109 1 8211 9790
subst 9787 1 2109 9791 7265
add0 8
law 9793
subst 9786 8 9782 9792 9794
mp 9783 9784 9795
+ 342 6
= 9797 1
s 19
s 9732
= 9800 1
s 20
s 9730
= 9803 1
+ 17 9
+ 117 9419
= 9806 118
= 1 8423
subst 9808 8409 9 9466 8479
refl 9805
law 9810
subst 9807 9 8409 9809 9811
= 1 9806
addS 17 8
law 9814
subst 9813 9805 9802 9815 9811
subst 9804 9805 9777 9812 9816
= 9800 198
refl 9799
law 9819
subst 9818 19 20 1033 9820
subst 9801 9802 9777 9817 9821
addS 18 1
law 9823
subst 9798 9799 9777 9822 9824
intro 9825
gen 9826
mp 9780 9796 9827
gen 9828
gen 9829
mp 24 9775 9830
intro 9831
+ 198 5
= 8409 9833
imp 14 9834
all 9835
= 2109 2
ind 14
= 1 7704
refl 2
law 9840
subst 9839 2 1 5065 9841
subst 9225 1 2 9842 8211
mp 9837 9838 9843
= 9419 1
s 13
+ 6 17
= 1 9847
spec 11 1 1033
spec 10 5 9849
refl 9833
law 9851
subst 9848 9833 9846 9850 9852
= 9419 198
refl 9
law 9855
subst 9854 8 13 1033 9856
subst 9845 9846 9833 9853 9857
subst 8424 9 9833 9858 9466
intro 9859
gen 9860
mp 9836 9844 9861
gen 9862
mp 16 9832 9863
intro 9864
+ 6 198
s 8409
= 9866 9867
imp 10 9868
all 9869
+ 198 0
= 9871 8207
ind 10
+ 6 0
= 9874 1
subst 8364 1 2109 9791 8386
add0 198
law 9877
subst 9875 198 8207 9876 9878
mp 9872 9873 9879
+ 173 6
= 9881 1
s 7
s 8425
= 9884 1
s 9
s 9419
= 9887 198
refl 9886
law 9889
subst 9888 9 8409 9809 9890
= 9884 198
refl 9883
law 9893
subst 9892 7 9 1033 9894
subst 9885 9886 9867 9891 9895
addS 6 1
law 9897
subst 9882 9883 9867 9896 9898
intro 9899
gen 9900
mp 9870 9880 9901
gen 9902
mp 12 9865 9903
intro 9904
+ 0 198
= 9906 198
imp 3 9907
all 9908
+ 0 0
= 9910 0
ind 3
add0 0
law 9913
mp 9911 9912 9914
+ 0 6
= 9916 1
s 2
s 7704
= 9919 198
refl 9918
law 9921
subst 9920 2 1 1033 9922
addS 0 1
law 9924
subst 9917 9918 198 9923 9925
intro 9926
gen 9927
mp 9909 9915 9928
mp 4 9905 9929"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 1 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n1 + n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n3 + n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n3 + n4)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (n1 * n2))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n5) = (n1 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n3 * n4))) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → (((∀ n7 : Nat, ((((n0 * n7) + n6) = (n3 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n6)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((n1 * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → (((((n0 = 0) → (n2 = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n2) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ (Nat.succ 0))))) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((n0 * n4) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (((n2 = (Nat.succ 0)) → ((n3 = 0) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 + n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 + n2)))))) → ((((n0 = 0) → (n6 = (n3 + n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 + n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n0 = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n3) = n1))))) → ((((n0 = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n4) = n2))))) → ((((n0 = 0) → (n5 = (n1 * n2))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n5) = (n1 * n2)))))) → ((((n0 = 0) → (n6 = (n3 * n4))) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (∃ n7 : Nat, (((n0 * n7) + n6) = (n3 * n4)))))) → (n5 = n6)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) ∧ (∃ n3 : Nat, (((n1 * n3) + n2) = n0))))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n1 = 0))) → ((((n0 = 0) → (n2 = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n2) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))))))) → ((((n0 = 0) → (n3 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ (Nat.succ 0))))) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (∃ n4 : Nat, (((n0 * n4) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ (Nat.succ 0)))))))) → ((n2 = (Nat.succ 0)) ∧ (n3 = 0))))))))))))) :=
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
