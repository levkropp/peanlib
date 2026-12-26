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
* 84 6
* 84 2
= 85 86
= 6 2
imp 87 88
all 89
all 90
+ 85 83
+ 86 83
= 92 93
imp 94 88
all 95
all 96
= 85 93
imp 98 10
all 99
all 100
+ 5 2
v n5
* 83 103
s 104
= 102 105
imp 106 10
all 107
imp 108 10
* 2 105
+ 110 4
= 26 111
imp 112 10
all 113
imp 114 10
imp 115 10
imp 109 116
imp 117 10
* 84 103
s 119
= 3 120
imp 121 10
all 122
imp 123 10
* 2 120
+ 125 0
= 26 126
imp 127 10
all 128
imp 129 10
imp 130 10
imp 124 131
imp 132 10
= 25 105
imp 134 10
all 135
imp 136 10
+ 110 14
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 137 143
imp 144 10
= 32 120
imp 146 10
all 147
imp 148 10
+ 125 6
= 26 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 149 155
imp 156 10
= 0 6
= 14 2
imp 159 10
imp 158 160
imp 161 10
imp 157 162
imp 145 163
imp 133 164
imp 118 165
all 166
all 167
all 168
all 169
all 170
all 171
imp 172 10
imp 101 173
imp 174 10
imp 175 10
imp 97 176
imp 177 10
imp 178 10
imp 91 179
imp 180 10
imp 181 10
imp 81 182
imp 183 10"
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
s 51
* 750 5
* 750 1
= 751 752
imp 753 104
all 754
all 755
+ 751 51
+ 752 51
= 757 758
imp 759 104
all 760
all 761
= 751 758
imp 763 89
all 764
all 765
* 51 364
s 767
= 562 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 127
= 512 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
* 750 364
s 782
= 665 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 112
= 512 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
= 169 768
imp 797 89
all 798
imp 799 89
+ 773 17
= 512 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 800 806
imp 807 89
= 7 783
imp 809 89
all 810
imp 811 89
+ 788 5
= 512 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 812 818
imp 819 89
imp 820 741
imp 808 821
imp 796 822
imp 781 823
all 824
all 825
all 826
all 827
all 828
all 829
imp 830 89
imp 766 831
imp 832 89
imp 833 89
imp 762 834
imp 835 89
imp 836 89
imp 756 837
imp 838 89
hyp
mp 716 840 840
mp 756 840 840
mp 762 840 840
mp 766 840 840
mp 830 844 840
intro 845
mp 833 843 846
intro 847
mp 836 842 848
intro 849
mp 839 841 850
intro 851
intro 852
+ 563 1
* 51 512
s 855
= 854 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 364
= 519 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
= 7 856
imp 870 89
all 871
imp 872 89
+ 861 5
= 519 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 873 879
imp 880 89
= 127 1
imp 881 882
imp 869 883
* 51 519
s 885
= 169 886
imp 887 89
all 888
imp 889 89
* 1 886
+ 891 17
= 690 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 890 897
imp 898 89
= 7 886
imp 900 89
all 901
imp 902 89
+ 891 5
= 690 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 903 909
imp 910 89
imp 911 104
imp 899 912
all 913
* 283 690
s 915
= 169 916
imp 917 89
all 918
imp 919 89
v n9
* 1 916
+ 922 17
= 921 923
imp 924 89
all 925
imp 926 89
imp 927 89
imp 920 928
imp 929 89
= 7 916
imp 931 89
all 932
imp 933 89
+ 922 5
= 921 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 934 940
imp 941 89
imp 942 104
imp 930 943
all 944
all 945
v n10
= 947 462
imp 948 89
all 949
imp 950 89
imp 951 89
imp 460 952
imp 953 89
= 947 617
imp 955 89
all 956
imp 957 89
imp 958 89
imp 616 959
imp 960 89
imp 961 104
imp 954 962
all 963
all 964
all 965
spec 630 364 840
spec 966 127 967
spec 946 0 968
spec 914 112 969
spec 884 5 970
mp 781 971 840
mp 808 972 840
mp 737 840 973
* 750 512
s 975
= 562 976
imp 977 89
all 978
imp 979 89
* 1 976
+ 981 127
= 519 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 980 987
imp 988 89
= 7 976
imp 990 89
all 991
imp 992 89
+ 981 5
= 519 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
= 112 1
imp 1001 1002
imp 989 1003
* 750 519
s 1005
= 169 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 17
= 690 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
= 7 1006
imp 1020 89
all 1021
imp 1022 89
+ 1011 5
= 690 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1023 1029
imp 1030 89
imp 1031 104
imp 1019 1032
all 1033
spec 946 51 968
spec 1034 17 1035
spec 1004 1 1036
mp 796 1037 840
mp 820 1038 840
mp 738 974 1039
intro 1040
intro 1041
intro 1042
intro 1043
intro 1044
gen 1045
gen 1046
gen 1047
gen 1048
gen 1049
gen 1050
mp 830 853 1051
intro 1052
= 0 51
= 216 51
imp 1055 89
all 1056
imp 1057 89
= 0 1
imp 1059 89
imp 229 1060
spec 189 0 840
spec 1061 51 1062
spec 220 0 840
mp 1058 1063 1064
imp 1054 89
imp 104 1066
+ 750 1
= 1068 750
imp 1069 89
all 1070
imp 1071 89
= 758 751
imp 1073 89
imp 1072 1074
imp 1075 89
= 216 750
imp 1077 89
all 1078
imp 1079 89
+ 751 0
= 1081 751
imp 1082 89
imp 1080 1083
imp 1084 89
* 750 17
+ 1086 0
= 1087 1086
imp 1088 89
imp 1080 1089
imp 1090 89
= 7 750
imp 1092 89
all 1093
imp 1094 89
+ 751 1
= 1096 1086
imp 1097 89
imp 1095 1098
imp 1099 89
imp 37 1060
imp 1101 89
imp 1100 1102
imp 1091 1103
* 750 112
+ 1105 0
= 1106 1105
imp 1107 89
imp 1080 1108
imp 1109 89
= 1096 1105
imp 1111 89
imp 1095 1112
imp 1113 89
imp 737 1060
imp 1115 89
imp 1114 1116
imp 1110 1117
all 1118
= 665 750
imp 1120 89
all 1121
imp 1122 89
* 750 127
+ 1124 17
= 1125 1124
imp 1126 89
imp 1123 1127
imp 1128 89
= 1096 1124
imp 1130 89
imp 1095 1131
imp 1132 89
= 127 5
imp 1134 739
imp 1135 89
imp 1133 1136
imp 1129 1137
all 1138
all 1139
+ 1105 17
= 1141 782
imp 1142 89
imp 1123 1143
imp 1144 89
= 1096 782
imp 1146 89
imp 1095 1147
imp 1148 89
imp 1149 741
imp 1145 1150
all 1151
all 1152
all 1153
= 722 975
imp 1155 89
imp 720 1156
imp 1157 89
= 732 975
imp 1159 89
imp 730 1160
imp 1161 89
imp 1162 741
imp 1158 1163
all 1164
all 1165
all 1166
all 1167
spec 748 751 840
spec 1168 750 1169
spec 1154 5 1170
spec 1140 0 1171
spec 1119 1 1172
spec 1104 51 1173
spec 220 51 840
mp 1080 840 1175
= 1087 1
+ 5 5
= 1 1086
= 1086 1
+ 51 51
* 1181 5
* 1181 17
= 1183 1
* 51 5
+ 1185 1185
* 51 17
+ 1187 1187
= 1188 1
+ 5 1185
+ 17 1187
= 1191 25
spec 56 5 840
refl 1190
law 1194
subst 1192 1185 5 1193 1195
+ 1 1187
= 1188 1197
refl 1186
law 1199
subst 1198 1185 5 1193 1200
subst 1189 1190 1178 1196 1201
* 1181 1
+ 55 55
= 1203 1204
+ 51 5
* 1206 1
+ 55 59
= 1207 1208
all 1209
spec 80 51 840
spec 1210 51 1211
spec 1205 5 1212
subst 1184 1186 1178 1202 1213
* 1 17
= 1086 1215
= 1 1181
= 1181 1
+ 51 0
s 1219
= 1220 193
add0 51
law 1222
refl 1220
law 1224
subst 1221 1219 51 1223 1225
addS 51 0
law 1227
subst 1218 1220 750 1226 1228
refl 1181
law 1230
subst 1217 1181 750 1229 1231
refl 751
law 1233
subst 1216 750 1181 1232 1234
subst 1180 1182 1178 1214 1235
subst 1179 751 1178 1236 1234
+ 1178 0
add0 1178
law 1239
+ 1 0
= 1087 1241
refl 1081
law 1243
subst 1242 751 1178 1236 1244
subst 1177 1238 1178 1240 1245
subst 1177 1178 751 1237 1246
mp 1082 1176 1247
intro 1248
mp 1085 1174 1249
= 757 1
imp 1251 89
imp 1072 1252
imp 1253 89
subst 1179 751 758 840 1234
= 758 758
spec 92 750 840
mp 1072 840 1257
refl 758
law 1259
mp 1256 1258 1260
intro 1261
subst 1254 758 751 1255 1262
mp 1076 1250 1263
mp 1054 840 840
intro 1265
intro 1266
mp 1067 1264 1267
intro 1268
dne 1269
mp 1054 1065 1270
intro 1271
gen 1272
gen 1273
mp 766 1053 1274
intro 1275
= 51 51
imp 1277 89
imp 104 1278
= 758 757
imp 1280 89
imp 1072 1281
imp 1282 89
= 757 757
imp 1284 89
imp 1072 1285
imp 1286 89
+ 1086 51
= 1288 1288
imp 1289 89
imp 1072 1290
imp 1291 89
= 1096 1288
imp 1293 89
imp 1095 1294
imp 1295 89
= 51 1
imp 1297 89
imp 37 1298
imp 1299 89
imp 1296 1300
imp 1292 1301
+ 1105 51
= 1303 1303
imp 1304 89
imp 1072 1305
imp 1306 89
= 1096 1303
imp 1308 89
imp 1095 1309
imp 1310 89
imp 737 1298
imp 1312 89
imp 1311 1313
imp 1307 1314
all 1315
+ 1124 51
= 1125 1317
imp 1318 89
imp 1123 1319
imp 1320 89
= 1096 1317
imp 1322 89
imp 1095 1323
imp 1324 89
imp 1325 1136
imp 1321 1326
all 1327
all 1328
+ 782 51
= 1141 1330
imp 1331 89
imp 1123 1332
imp 1333 89
= 1096 1330
imp 1335 89
imp 1095 1336
imp 1337 89
imp 1338 741
imp 1334 1339
all 1340
all 1341
all 1342
+ 975 51
= 722 1344
imp 1345 89
imp 720 1346
imp 1347 89
= 732 1344
imp 1349 89
imp 730 1350
imp 1351 89
imp 1352 741
imp 1348 1353
all 1354
all 1355
all 1356
all 1357
spec 748 757 840
spec 1358 750 1359
spec 1343 5 1360
spec 1329 51 1361
spec 1316 1 1362
spec 1302 51 1363
refl 757
law 1365
mp 1284 1258 1366
intro 1367
mp 1287 1364 1368
= 1 1288
subst 1370 757 758 840 1366
subst 1254 758 757 1371 1262
mp 1283 1369 1372
mp 104 840 840
intro 1374
intro 1375
mp 1279 1373 1376
intro 1377
dne 1378
intro 1379
gen 1380
gen 1381
mp 762 1276 1382
intro 1383
= 0 0
imp 1385 89
imp 104 1386
+ 752 0
= 1388 751
imp 1389 89
imp 1080 1390
imp 1391 89
spec 1104 0 1173
mp 1085 1393 1249
= 1081 1
imp 1395 89
imp 1080 1396
imp 1397 89
subst 1179 751 752 840 1234
= 1388 752
+ 1 1
= 1 751
= 751 1
= 1182 1
= 1186 1
+ 1 55
= 1190 8
spec 56 1 840
refl 1406
law 1409
subst 1407 55 1 1408 1410
+ 1 1185
= 1186 1412
refl 1204
law 1414
subst 1413 55 1 1408 1415
subst 1405 1406 1401 1411 1416
spec 1205 1 1212
subst 1404 1204 1401 1417 1418
= 751 64
refl 752
law 1421
subst 1420 750 1181 1232 1422
subst 1403 1203 1401 1419 1423
subst 1402 752 1401 1424 1422
+ 1401 0
add0 1401
law 1427
= 1081 1241
refl 1388
law 1430
subst 1429 752 1401 1424 1431
subst 1395 1426 1401 1428 1432
subst 1395 1401 752 1425 1433
mp 1400 1176 1434
intro 1435
subst 1398 752 751 1399 1436
mp 1392 1394 1437
mp 1387 1438 1376
intro 1439
dne 1440
intro 1441
gen 1442
gen 1443
mp 756 1384 1444
intro 1445
= 364 193
imp 1447 89
all 1448
= 216 364
imp 1450 89
all 1451
imp 1452 89
spec 337 127 840
= 216 283
imp 1455 89
all 1456
imp 1457 89
= 216 561
imp 1459 89
all 1460
imp 1461 89
= 562 5
imp 1463 89
all 1464
imp 1465 89
imp 1466 229
imp 1462 1467
imp 108 229
imp 225 1469
all 1470
spec 125 51 840
spec 1471 168 1472
spec 1468 127 1473
= 2 112
imp 1475 89
all 1476
imp 1477 89
imp 97 220
spec 175 0 840
spec 1479 17 1480
spec 97 17 840
mp 1478 1481 1482
mp 1458 1474 1483
mp 720 840 840
intro 1485
intro 1486
mp 725 840 1487
intro 1488
dne 1489
mp 720 1484 1490
mp 1453 1454 1491
= 127 17
imp 737 89
imp 1493 1494
imp 1495 89
= 562 6
imp 1497 89
all 1498
imp 1499 89
* 193 127
+ 1501 112
= 1502 512
imp 1503 89
imp 1500 1504
imp 1505 89
* 193 17
+ 1507 5
= 1508 512
imp 1509 89
imp 173 1510
imp 1511 89
= 113 364
imp 1513 89
all 1514
imp 1515 89
+ 364 1
= 1517 112
imp 1518 89
all 1519
imp 1520 89
+ 512 1
= 1522 5
imp 1523 89
all 1524
imp 1525 89
= 8 512
imp 1527 89
all 1528
imp 1529 89
= 364 1
imp 1530 1531
imp 1526 1532
spec 214 127 840
spec 1533 17 1534
= 665 168
imp 1536 89
all 1537
imp 1538 89
* 6 112
+ 1540 17
= 1541 519
+ 58 127
= 1543 519
imp 1544 363
imp 1542 1545
imp 1539 1546
= 562 283
imp 1548 89
all 1549
imp 1550 89
* 168 5
+ 1552 112
= 1553 690
* 168 1
+ 1555 364
= 1556 690
imp 1557 204
imp 1554 1558
imp 1551 1559
all 1560
= 854 561
imp 1562 89
all 1563
imp 1564 89
* 283 5
+ 1566 127
= 1567 921
= 587 921
imp 1569 204
imp 1568 1570
imp 1565 1571
all 1572
all 1573
= 569 947
= 572 947
imp 1576 204
imp 1575 1577
imp 567 1578
all 1579
all 1580
all 1581
v n11
= 569 1583
= 572 1583
imp 1585 204
imp 1584 1586
imp 567 1587
all 1588
all 1589
all 1590
all 1591
spec 581 512 840
spec 1592 1 1593
spec 1582 5 1594
spec 1574 112 1595
spec 1561 17 1596
spec 1547 127 1597
mp 173 1598 840
mp 1509 1599 840
mp 1503 1600 840
mp 1521 1535 1601
= 854 168
imp 1603 89
all 1604
imp 1605 89
* 6 364
+ 1607 127
= 1608 519
+ 58 17
= 1610 519
imp 1611 1530
imp 1609 1612
imp 1606 1613
s 512
+ 1615 1
= 1616 283
imp 1617 89
all 1618
imp 1619 89
+ 1552 364
= 1621 690
+ 1555 112
= 1623 690
imp 1624 204
imp 1622 1625
imp 1620 1626
all 1627
s 519
+ 1629 1
= 1630 561
imp 1631 89
all 1632
imp 1633 89
+ 1566 512
= 1635 921
imp 1636 1570
imp 1634 1637
all 1638
all 1639
spec 1582 112 1594
spec 1640 5 1641
spec 1628 127 1642
spec 1614 17 1643
mp 1500 1644 840
mp 1503 1645 840
mp 1509 1646 840
mp 1516 1602 1647
mp 1493 840 1648
+ 1501 5
= 1502 1650
+ 1 127
= 1652 42
imp 1653 1493
+ 1 364
= 1655 13
= 364 5
imp 1656 1657
all 1658
spec 46 112 840
spec 1659 5 1660
spec 1654 1501 1661
= 1608 1
= 519 1
= 1541 1610
= 1 364
refl 127
law 1667
subst 1666 127 17 1648 1668
refl 1508
law 1670
subst 1665 17 127 1669 1671
= 1 1541
subst 1673 1508 512 840 1671
subst 1664 1508 1650 1672 1674
subst 1663 512 1650 1675 840
mp 1651 1662 1676
mp 737 1649 1677
intro 1678
intro 1679
mp 1509 840 840
intro 1681
intro 1682
mp 1511 840 1683
intro 1684
dne 1685
mp 1509 1680 1686
intro 1687
mp 173 840 840
intro 1689
intro 1690
mp 1511 840 1691
intro 1692
dne 1693
mp 173 1688 1694
intro 1695
= 665 5
imp 1697 89
all 1698
imp 1699 89
* 1 112
+ 1701 17
= 1702 519
imp 1703 89
imp 1700 1704
imp 1705 89
subst 1706 364 193 840 840
mp 1512 1696 1707
intro 1708
mp 1503 840 840
intro 1710
intro 1711
mp 1505 840 1712
intro 1713
dne 1714
mp 1503 1709 1715
intro 1716
mp 1500 840 840
intro 1718
intro 1719
mp 1505 840 1720
intro 1721
dne 1722
mp 1500 1717 1723
intro 1724
= 854 5
imp 1726 89
all 1727
imp 1728 89
* 1 364
+ 1730 127
= 1731 519
imp 1732 89
imp 1729 1733
imp 1734 89
subst 1735 364 193 840 840
mp 1506 1725 1736
mp 1496 840 1737
intro 1738
gen 1739
mp 1449 1492 1740
intro 1741
dne 1742
intro 1743
intro 1744
gen 1745
gen 1746
gen 1747
gen 1748
gen 1749
gen 1750
mp 749 1446 1751
intro 1752
imp 363 268
imp 229 1754
all 1755
+ 364 17
+ 1757 1
= 1758 5
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1765 89
imp 229 1766
imp 1767 89
imp 1768 89
all 1769
+ 512 112
+ 1771 1
= 1772 5
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 271 1777
imp 1778 89
imp 1779 89
imp 229 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
spec 281 113 840
spec 1785 5 1786
* 563 5
s 1788
= 562 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 127
= 17 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
= 169 519
imp 1803 89
all 1804
imp 1805 89
* 168 690
s 1807
= 7 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 5
= 921 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 325
imp 1806 1822
all 1823
all 1824
imp 1825 89
imp 1802 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 699 650
imp 683 1835
all 1836
all 1837
imp 1838 89
all 1839
= 1517 5
imp 1841 89
all 1842
imp 1843 89
= 8 364
imp 1845 89
all 1846
imp 1847 89
imp 1848 268
imp 229 1849
all 1850
imp 1821 650
imp 1806 1852
all 1853
all 1854
imp 1855 89
all 1856
imp 1857 89
imp 1526 1858
imp 1851 1859
imp 229 1860
+ 519 1
= 1862 5
imp 1863 89
all 1864
imp 1865 89
* 168 921
s 1867
= 7 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 5
= 947 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
imp 1881 650
imp 511 1882
all 1883
all 1884
imp 1885 89
all 1886
imp 1887 89
imp 1866 1888
imp 271 1889
imp 229 1890
all 1891
+ 690 1
= 1893 5
imp 1894 89
all 1895
imp 1896 89
= 1583 521
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 518 1902
imp 1903 89
imp 1904 650
imp 511 1905
all 1906
all 1907
imp 1908 89
all 1909
imp 1910 89
imp 1897 1911
imp 271 1912
imp 229 1913
all 1914
all 1915
spec 663 127 840
spec 1916 112 1917
spec 1892 17 1918
spec 1861 1 1919
mp 229 1920 840
mp 1756 1921 840
= 1517 1757
imp 1923 89
all 1924
imp 1925 89
= 1522 1771
imp 1927 89
all 1928
imp 1929 89
imp 1776 1526
imp 1930 1931
= 1862 17
imp 1933 89
all 1934
imp 1935 89
imp 108 1866
imp 1936 1937
all 1938
+ 127 5
spec 125 127 840
spec 1939 1940 1941
spec 1932 1 1942
= 1940 1940
spec 1924 5 840
refl 1940
law 1946
mp 1944 1945 1947
intro 1948
mp 1926 1943 1949
mp 1762 1950 840
mp 1844 1922 1951
* 1615 5
s 1953
= 854 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 364
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
= 169 690
imp 1968 89
all 1969
imp 1970 89
imp 1881 325
imp 1971 1972
all 1973
all 1974
imp 1975 89
imp 1967 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
* 563 112
s 1985
= 562 1986
imp 1987 89
all 1988
imp 1989 89
* 1 1986
+ 1991 127
= 5 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1990 1997
imp 1998 89
= 7 381
imp 2000 89
all 2001
imp 2002 89
* 1 381
+ 2004 5
= 127 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
= 112 2005
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2003 2017
imp 2018 89
imp 2012 2019
imp 1806 2020
all 2021
all 2022
imp 2023 89
imp 1999 2024
imp 2025 89
imp 2026 89
all 2027
imp 1848 416
imp 229 2029
all 2030
imp 1530 497
imp 229 2032
all 2033
* 1615 127
s 2035
= 169 2036
imp 2037 89
all 2038
imp 2039 89
* 1 2036
+ 2041 17
= 5 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2040 2047
imp 2048 89
= 364 521
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 518 2054
imp 2055 89
imp 2056 535
imp 1971 2057
all 2058
all 2059
imp 2060 89
imp 2049 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 264 2066
imp 2034 2067
imp 493 2068
imp 264 368
imp 229 2070
all 2071
= 169 384
imp 2073 89
all 2074
imp 2075 89
* 1 384
+ 2077 17
= 5 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2076 2083
imp 2084 89
= 512 692
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 689 2090
imp 2091 89
= 112 692
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 689 2097
imp 2098 89
imp 2092 2099
imp 511 2100
all 2101
all 2102
imp 2103 89
imp 2085 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 363 2109
imp 2072 2110
imp 359 2111
all 2112
spec 551 1 840
spec 550 5 2114
spec 2113 112 2115
spec 2069 17 2116
mp 225 2117 840
mp 2031 2118 840
= 1772 17
imp 2120 89
all 2121
imp 2122 89
= 113 1771
imp 2124 89
all 2125
imp 2126 89
+ 519 127
= 128 2128
imp 2129 89
all 2130
imp 2131 89
+ 2128 1
= 2133 5
imp 2134 89
all 2135
imp 2136 89
imp 2137 635
imp 2132 2138
= 1517 17
imp 2140 89
all 2141
imp 2142 89
imp 108 1844
imp 2143 2144
all 2145
spec 125 17 840
spec 2146 1757 2147
spec 2139 5 2148
+ 17 364
= 2150 1757
spec 2125 364 840
+ 1 112
= 113 2153
spec 15 17 840
spec 2154 364 2155
mp 2151 2152 2156
intro 2157
mp 2127 2149 2158
mp 2123 2159 840
mp 117 2119 2160
* 1629 5
s 2162
= 1616 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 512
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
= 169 921
imp 2177 89
all 2178
imp 2179 89
* 168 947
s 2181
= 7 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 5
= 1583 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 325
imp 2180 2196
all 2197
all 2198
imp 2199 89
imp 2176 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
spec 2206 1 840
imp 1821 2019
imp 1806 2210
all 2211
all 2212
imp 2213 89
imp 1999 2214
imp 2215 89
spec 1979 17 840
mp 1999 840 840
= 665 690
imp 2219 89
all 2220
imp 2221 89
* 283 512
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 364 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
= 127 2230
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2228 2242
imp 2243 89
imp 2237 2244
imp 2222 2245
= 364 692
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 689 2251
imp 2252 89
imp 2092 2253
imp 2180 2254
all 2255
spec 2256 5 840
spec 2246 1 2257
mp 1806 2258 840
* 283 921
s 2260
= 7 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 5
= 947 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
imp 2274 2237
imp 2222 2275
imp 2195 2092
imp 2180 2277
all 2278
spec 2279 5 840
spec 2276 1 2280
mp 1806 2281 840
mp 1821 2282 840
mp 2012 2259 2283
intro 2284
intro 2285
gen 2286
gen 2287
mp 2213 2218 2288
intro 2289
mp 2216 2217 2290
intro 2291
mp 1981 2209 2292
intro 2293
intro 2294
mp 2023 840 840
intro 2296
intro 2297
mp 2025 840 2298
intro 2299
dne 2300
mp 2023 2295 2301
intro 2302
intro 2218
intro 2304
mp 2025 840 2305
intro 2306
dne 2307
mp 1999 2303 2308
intro 2309
mp 2026 2310 840
mp 2208 840 2311
intro 2312
gen 2313
mp 2028 2161 2314
intro 2315
dne 2316
mp 1984 840 2317
intro 2318
gen 2319
mp 1840 1952 2320
intro 2321
dne 2322
intro 2323
mp 1762 840 840
intro 2325
intro 2326
mp 1764 840 2327
intro 2328
dne 2329
mp 1762 2324 2330
intro 2331
mp 1756 840 840
intro 2333
intro 2334
mp 1764 840 2335
intro 2336
dne 2337
mp 1756 2332 2338
intro 2339
mp 1765 840 840
intro 2341
intro 2342
mp 1767 840 2343
intro 2344
dne 2345
mp 1765 2340 2346
intro 2347
mp 229 840 840
intro 2349
intro 2350
mp 1767 840 2351
intro 2352
dne 2353
mp 229 2348 2354
intro 2355
mp 1768 2356 840
mp 1834 840 2357
intro 2358
gen 2359
mp 1770 1787 2360
intro 2361
dne 2362
gen 2363
gen 2364
gen 2365
gen 2366
mp 716 1753 2367
intro 2368
= 169 127
imp 2370 89
all 2371
imp 2372 89
imp 699 2019
imp 2373 2374
all 2375
all 2376
imp 2377 89
all 2378
imp 2379 89
imp 264 2380
all 2381
= 25 17
imp 2383 89
all 2384
imp 2385 89
spec 2381 5 840
spec 92 5 840
mp 2386 2387 2388
intro 2389
= 169 561
imp 2391 89
all 2392
imp 2393 89
imp 2394 2374
all 2395
all 2396
imp 2397 89
all 2398
imp 2399 89
imp 423 2400
imp 2381 2401
all 2402
= 2 17
imp 2404 89
all 2405
imp 2406 89
= 169 0
imp 2408 89
all 2409
imp 2410 89
imp 2411 651
all 2412
all 2413
imp 2414 89
all 2415
imp 2416 89
imp 2407 2417
ind 2381
= 512 2005
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2003 2424
imp 2425 89
= 0 318
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 307 2431
imp 2432 89
imp 2426 2433
imp 2411 2434
all 2435
all 2436
spec 2415 0 840
= 169 17
imp 2439 89
all 2440
imp 2441 89
spec 181 5 840
= 665 0
imp 2444 89
all 2445
imp 2446 89
imp 97 1700
imp 2447 2448
= 562 17
imp 2450 89
all 2451
imp 2452 89
imp 108 1466
imp 2453 2454
all 2455
spec 125 6 840
spec 2456 0 2457
spec 2449 5 2458
mp 2411 2459 840
spec 97 5 840
mp 2407 2460 2461
mp 2442 2443 2462
intro 2463
dne 2464
intro 2465
intro 2466
gen 2467
gen 2468
mp 2437 2438 2469
intro 2470
intro 2471
mp 2418 2419 2472
mp 264 840 840
= 169 563
imp 2475 89
all 2476
imp 2477 89
imp 1821 535
imp 2478 2479
all 2480
all 2481
imp 2482 89
all 2483
imp 2484 89
= 519 2230
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2228 2490
imp 2491 89
imp 2492 89
all 2493
imp 699 89
all 2495
imp 2496 89
= 921 318
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 307 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
all 2507
spec 335 364 840
spec 2508 127 2509
spec 2497 5 2510
= 169 1615
imp 2512 89
all 2513
imp 2514 89
imp 1881 2099
imp 2515 2516
all 2517
all 2518
imp 2519 89
all 2520
imp 2521 89
* 561 364
s 2523
= 169 2524
imp 2525 89
all 2526
imp 2527 89
* 1 2524
+ 2529 17
= 5 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2528 2535
imp 2536 89
imp 2253 2099
imp 683 2538
all 2539
all 2540
imp 2541 89
imp 2537 2542
imp 2543 89
imp 2544 89
all 2545
= 59 512
imp 2547 89
all 2548
imp 2549 89
imp 1848 2550
imp 229 2551
all 2552
* 563 512
s 2554
= 169 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 17
= 5 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
= 512 1814
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 1812 2573
imp 2574 89
= 112 1814
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 1812 2580
imp 2581 89
imp 2575 2582
imp 1806 2583
all 2584
all 2585
imp 2586 89
imp 2568 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 1848 2592
imp 2553 2593
imp 1453 2594
= 216 512
imp 2596 89
all 2597
imp 2598 89
= 59 519
imp 2600 89
all 2601
imp 2602 89
imp 264 2603
imp 229 2604
all 2605
* 283 519
s 2607
= 169 2608
imp 2609 89
all 2610
imp 2611 89
* 1 2608
+ 2613 17
= 5 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2612 2619
imp 2620 89
= 519 1874
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
imp 1872 2626
imp 2627 89
= 112 1874
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 1872 2633
imp 2634 89
imp 2628 2635
imp 511 2636
all 2637
all 2638
imp 2639 89
imp 2621 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 1530 2645
imp 2606 2646
imp 2599 2647
all 2648
= 690 521
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 518 2654
imp 2655 89
imp 2656 535
imp 511 2657
all 2658
all 2659
imp 2660 89
imp 507 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 264 2666
imp 500 2667
imp 493 2668
all 2669
all 2670
spec 551 5 840
spec 2671 112 2672
spec 2649 17 2673
spec 2595 1 2674
mp 359 2675 840
= 8 519
imp 2677 89
all 2678
imp 2679 89
imp 2680 2550
imp 229 2681
spec 2682 1 840
mp 229 2683 840
= 128 512
imp 2685 89
all 2686
imp 2687 89
= 25 364
imp 2689 89
all 2690
imp 2691 89
imp 1844 108
imp 2692 2693
spec 125 1 840
spec 124 112 2695
spec 2694 364 2696
mp 363 2697 840
mp 2688 2698 840
mp 1530 2684 2699
intro 2700
intro 2701
gen 2702
mp 371 2676 2703
= 1862 127
imp 2705 89
all 2706
imp 2707 89
= 25 690
imp 2709 89
all 2710
imp 2711 89
imp 1897 108
imp 2712 2713
spec 124 512 2695
spec 2714 112 2715
* 561 519
s 2717
= 7 2718
imp 2719 89
all 2720
imp 2721 89
* 1 2718
+ 2723 5
= 690 2724
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2722 2729
imp 2730 89
= 8 690
imp 2732 89
all 2733
imp 2734 89
imp 2731 2735
= 8 921
imp 2737 89
all 2738
imp 2739 89
imp 1821 2740
all 2741
= 947 318
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 307 2747
imp 2748 89
= 8 947
imp 2750 89
all 2751
imp 2752 89
imp 2749 2753
all 2754
all 2755
spec 556 512 840
spec 2756 364 2757
spec 2742 17 2758
spec 2736 1 2759
mp 2492 2760 840
mp 2680 2716 2761
mp 2708 2762 840
mp 363 2704 2763
= 169 1629
imp 2765 89
all 2766
imp 2767 89
imp 2195 2582
imp 2768 2769
all 2770
all 2771
imp 2772 89
all 2773
imp 2774 89
spec 2773 1 840
= 5 364
imp 2777 89
= 665 519
imp 2779 89
all 2780
imp 2781 89
= 512 935
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 934 2787
imp 2788 89
= 127 935
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 934 2794
imp 2795 89
imp 2789 2796
imp 2782 2797
= 364 1874
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 1872 2803
imp 2804 89
imp 2628 2805
imp 1971 2806
all 2807
spec 2808 5 840
spec 2798 1 2809
mp 683 2810 840
* 283 947
s 2812
= 7 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 5
= 1583 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 2789
imp 2782 2827
* 168 1583
s 2829
= 7 2830
imp 2831 89
all 2832
imp 2833 89
v n12
* 1 2830
+ 2836 5
= 2835 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2834 2842
imp 2843 89
imp 2844 2628
imp 1971 2845
all 2846
spec 2847 5 840
spec 2828 1 2848
mp 683 2849 840
mp 1881 2850 840
mp 2253 2811 2851
intro 2852
= 25 512
imp 2854 89
all 2855
imp 2856 89
imp 739 1700
imp 121 2858
spec 210 5 840
spec 2859 364 2860
= 665 6
imp 2862 89
all 2863
imp 2864 89
imp 2865 121
spec 252 5 840
spec 2866 364 2867
mp 2515 2868 840
mp 2857 2861 2869
mp 2778 2870 840
mp 683 2853 2871
mp 2099 840 2872
intro 2873
* 6 690
s 2875
= 169 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 17
= 127 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
= 1 17
refl 5
law 2891
subst 2890 5 364 840 2892
* 1615 921
s 2894
= 7 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 5
= 947 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
* 1629 690
s 2909
= 7 2910
imp 2911 89
all 2912
imp 2913 89
* 1 2910
+ 2915 5
= 127 2916
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 2914 2921
imp 2922 89
= 562 2895
imp 2924 89
all 2925
imp 2926 89
+ 2900 127
= 947 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2927 2933
imp 2934 89
* 1629 947
s 2936
= 854 2937
imp 2938 89
all 2939
imp 2940 89
* 1 2937
+ 2942 364
= 1583 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2941 2948
imp 2949 89
= 7 2937
imp 2951 89
all 2952
imp 2953 89
+ 2942 5
= 1583 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 882
imp 2950 2963
s 690
* 2965 1583
s 2966
= 169 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 17
= 2835 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
= 7 2967
imp 2981 89
all 2982
imp 2983 89
+ 2972 5
= 2835 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 104
imp 2980 2993
all 2994
* 283 2835
s 2996
= 169 2997
imp 2998 89
all 2999
imp 3000 89
v n13
* 1 2997
+ 3003 17
= 3002 3004
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 3001 3009
imp 3010 89
= 7 2997
imp 3012 89
all 3013
imp 3014 89
+ 3003 5
= 3002 3016
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
imp 3015 3021
imp 3022 89
imp 3023 104
imp 3011 3024
all 3025
all 3026
v n14
= 3028 462
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 460 3033
imp 3034 89
= 3028 617
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 616 3040
imp 3041 89
imp 3042 104
imp 3035 3043
all 3044
all 3045
all 3046
spec 630 921 840
spec 3047 690 3048
spec 3027 364 3049
spec 2995 112 3050
spec 2964 1 3051
mp 2935 3052 840
mp 2908 3053 840
subst 2923 112 1 3054 840
intro 3055
* 6 947
s 3057
= 169 3058
imp 3059 89
all 3060
imp 3061 89
* 1 3058
+ 3063 17
= 1583 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 3062 3069
imp 3070 89
= 1 512
refl 364
law 3073
subst 3072 364 5 2893 3074
subst 3071 5 364 3075 840
mp 2908 3056 3076
subst 2889 364 5 2893 3077
mp 2099 840 3078
intro 3079
mp 2778 2874 3080
intro 3081
dne 3082
intro 3083
intro 3084
gen 3085
gen 3086
mp 2519 2776 3087
intro 3088
intro 3089
mp 2541 840 840
intro 3091
intro 3092
mp 2543 840 3093
intro 3094
dne 3095
mp 2541 3090 3096
intro 3097
mp 2537 840 840
intro 3099
intro 3100
mp 2543 840 3101
intro 3102
dne 3103
mp 2537 3098 3104
intro 3105
mp 2544 3106 840
mp 2775 840 3107
intro 3108
gen 3109
mp 2546 2764 3110
intro 3111
dne 3112
mp 2522 840 3113
intro 3114
gen 3115
mp 2494 2511 3116
intro 3117
dne 3118
mp 2485 840 3119
intro 3120
gen 3121
mp 2379 2474 3122
intro 3123
dne 3124
intro 3125
= 25 168
imp 3127 89
all 3128
imp 3129 89
imp 186 108
imp 3130 3131
spec 124 193 2695
spec 3132 17 3133
spec 102 1 840
mp 102 3134 3135
mp 423 3136 840
mp 264 3126 3137
intro 3138
intro 3139
gen 3140
mp 2403 2473 3141
mp 2382 2390 3142
intro 3143
intro 3144
intro 3145
gen 3146
gen 3147
gen 3148
gen 3149
mp 664 2369 3150
intro 3151
+ 470 5
= 3153 364
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 616 3158
imp 3159 89
+ 470 17
= 3161 364
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 460 3166
imp 3167 89
= 665 2524
imp 3169 89
all 3170
imp 3171 89
* 2524 1
+ 3173 112
= 3174 512
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
= 7 2524
imp 3182 89
all 3183
imp 3184 89
+ 3173 5
= 3186 512
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3185 3191
imp 3192 89
imp 3193 738
imp 3181 3194
* 2555 1
+ 3196 17
= 3197 519
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 2559 3202
imp 3203 89
= 7 2555
imp 3205 89
all 3206
imp 3207 89
+ 3196 5
= 3209 519
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 3216 104
imp 3204 3217
all 3218
= 587 690
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 586 3224
imp 3225 89
= 289 690
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 287 3231
imp 3232 89
imp 3233 104
imp 3226 3234
all 3235
all 3236
spec 606 127 840
spec 3237 302 3238
spec 3219 5 3239
spec 3195 1 3240
+ 2529 5
= 512 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3185 3247
imp 3248 89
imp 3249 3193
* 514 1
+ 3251 5
= 3252 519
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 518 3257
imp 3258 89
imp 528 3259
all 3260
= 690 318
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 307 3266
imp 3267 89
= 309 690
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 307 3273
imp 3274 89
imp 3268 3275
all 3276
all 3277
spec 611 127 840
spec 3278 112 3279
spec 3261 17 3280
spec 3250 5 3281
mp 469 3282 840
mp 3168 3241 3283
spec 3250 1 3281
mp 624 3285 840
mp 3160 3284 3286
intro 3287
intro 3288
gen 3289
gen 3290
gen 3291
gen 3292
gen 3293
mp 631 3152 3294
intro 3295
mp 307 840 840
intro 3297
intro 3298
mp 324 840 3299
intro 3300
dne 3301
mp 307 840 3302
mp 322 840 840
intro 3304
intro 3305
mp 324 840 3306
intro 3307
dne 3308
spec 3163 1 840
* 428 5
+ 3311 17
= 3312 1
subst 1666 127 318 840 1668
= 3312 42
= 470 461
spec 66 303 840
spec 3316 1 3317
refl 309
law 3319
subst 3315 308 317 3318 3320
subst 3313 318 127 3314 3321
mp 310 3310 3322
intro 3323
mp 3165 840 3324
intro 3325
gen 3326
mp 321 3309 3327
intro 3328
dne 3329
mp 313 3303 3330
intro 3331
intro 3332
gen 3333
gen 3334
gen 3335
gen 3336
mp 612 3296 3337
intro 3338
imp 573 89
all 3340
= 112 17
+ 568 17
= 569 3343
= 1652 2153
= 127 112
imp 3345 3346
spec 1659 17 1660
spec 3347 568 3348
* 563 17
+ 3350 127
= 3351 1
= 512 1
* 563 1
+ 3354 112
+ 3350 112
= 3355 3356
= 1 5
imp 264 738
imp 121 3359
spec 214 5 840
spec 3360 1 3361
= 665 563
imp 3363 89
all 3364
imp 3365 89
= 562 1615
imp 3367 89
all 3368
imp 3369 89
+ 1788 112
= 3371 512
+ 3354 127
= 3373 512
imp 3374 204
imp 3372 3375
imp 3370 3376
= 854 1629
imp 3378 89
all 3379
imp 3380 89
+ 1953 127
= 3382 519
* 1615 1
+ 3384 364
= 3385 519
imp 3386 204
imp 3383 3387
imp 3381 3388
all 3389
= 1616 2965
imp 3391 89
all 3392
imp 3393 89
+ 2162 364
= 3395 690
* 1629 1
+ 3397 17
= 3398 690
imp 3399 204
imp 3396 3400
imp 3394 3401
all 3402
all 3403
s 921
= 562 3405
imp 3406 89
all 3407
imp 3408 89
* 2965 5
+ 3410 112
= 3411 921
* 2965 1
+ 3413 17
= 3414 921
imp 3415 204
imp 3412 3416
imp 3409 3417
all 3418
all 3419
all 3420
all 1582
spec 581 364 840
spec 3422 127 3423
spec 3421 17 3424
spec 3404 112 3425
spec 3390 1 3426
spec 3377 5 3427
mp 3366 3428 840
mp 573 3429 840
mp 570 3430 840
mp 108 3362 3431
= 854 1615
imp 3433 89
all 3434
imp 3435 89
= 3351 512
= 3355 512
imp 3438 264
imp 3437 3439
imp 3436 3440
= 1616 1629
imp 3442 89
all 3443
imp 3444 89
+ 1953 364
= 3446 519
+ 3384 127
= 3448 519
imp 3449 204
imp 3447 3450
imp 3445 3451
all 3452
= 1630 2965
imp 3454 89
all 3455
imp 3456 89
+ 2162 512
= 3458 690
imp 3459 3400
imp 3457 3460
all 3461
all 3462
spec 3421 112 3424
spec 3463 17 3464
spec 3453 5 3465
spec 3441 1 3466
mp 567 3467 840
mp 570 3468 840
mp 573 3469 840
mp 204 3432 3470
subst 2890 5 1 3471 2892
refl 1
law 3473
subst 3358 1 5 3472 3474
refl 3343
law 3476
subst 3357 5 1 3475 3477
= 1 3371
refl 572
law 3480
subst 3479 572 364 840 3481
subst 3353 572 3343 3478 3482
subst 3352 364 3343 3483 840
mp 3344 3349 3484
mp 3342 840 3485
intro 3486
gen 3487
mp 3341 840 3488
intro 3489
dne 3490
mp 37 840 3491
intro 3492
gen 3493
mp 590 840 3494
intro 3495
dne 3496
intro 3497
mp 598 840 840
intro 3499
intro 3500
mp 600 840 3501
intro 3502
dne 3503
mp 598 3498 3504
intro 3505
mp 287 840 840
intro 3507
intro 3508
mp 600 840 3509
intro 3510
dne 3511
mp 287 3506 3512
intro 3513
mp 601 3514 840
intro 3515
mp 591 840 840
intro 3517
intro 3518
mp 593 840 3519
intro 3520
dne 3521
mp 591 3516 3522
intro 3523
mp 586 840 840
intro 3525
intro 3526
mp 593 840 3527
intro 3528
dne 3529
mp 586 3524 3530
intro 3531
mp 594 3532 840
intro 3533
intro 3534
gen 3535
gen 3536
gen 3537
gen 3538
mp 607 3339 3539
intro 3540
s 3351
+ 3542 1
= 3543 3351
imp 3544 89
all 3545
imp 3546 89
spec 181 569 840
+ 3371 1
= 3549 3351
imp 3550 89
all 3551
imp 3552 89
= 3543 3371
imp 3554 89
all 3555
imp 3556 89
* 1615 112
+ 3558 364
s 3559
+ 3560 1
* 1615 17
+ 3562 127
= 3561 3563
imp 3564 89
all 3565
imp 3566 89
+ 3563 1
= 3568 5
imp 3569 89
all 3570
imp 3571 89
= 3561 5
imp 3573 89
all 3574
imp 3575 89
imp 3572 3576
imp 3567 3577
* 1629 127
+ 3579 512
s 3580
+ 3581 1
= 3582 17
imp 3583 89
all 3584
imp 3585 89
= 3582 5
imp 3587 89
all 3588
imp 3589 89
imp 108 3590
imp 3586 3591
all 3592
s 569
spec 125 3594 840
spec 3593 572 3595
spec 3578 569 3596
+ 3350 563
+ 3598 1
= 3599 3371
imp 3600 89
all 3601
imp 3602 89
= 3543 3598
imp 3604 89
all 3605
imp 3606 89
+ 3558 1615
= 3561 3608
imp 3609 89
all 3610
imp 3611 89
+ 3608 1
= 3613 5
imp 3614 89
all 3615
imp 3616 89
imp 3617 3576
imp 3612 3618
+ 568 561
spec 3593 3620 3595
spec 3619 572 3621
+ 3350 561
+ 3623 1
= 3624 3598
imp 3625 89
all 3626
imp 3627 89
= 3543 3623
imp 3629 89
all 3630
imp 3631 89
+ 3558 563
= 3561 3633
imp 3634 89
all 3635
imp 3636 89
+ 3633 1
= 3638 5
imp 3639 89
all 3640
imp 3641 89
imp 3642 3576
imp 3637 3643
+ 568 283
spec 3593 3645 3595
spec 3644 3620 3646
= 3594 3645
= 3542 1
imp 3649 3576
spec 110 3594 840
spec 3650 3645 3651
= 1 3623
addS 568 112
law 3654
refl 3645
law 3656
subst 3653 3645 3594 3655 3657
mp 3648 3652 3658
mp 3632 3647 3659
+ 3350 1
= 3661 3350
imp 3662 89
all 3663
imp 3664 89
+ 3558 1
= 3666 3558
imp 3667 89
all 3668
imp 3669 89
+ 3558 5
= 3638 3671
imp 3672 89
all 3673
imp 3674 89
imp 1729 3675
imp 3670 3676
+ 3579 1
= 3678 3579
imp 3679 89
all 3680
imp 3681 89
+ 3579 17
+ 3683 1
+ 3579 5
= 3684 3685
imp 3686 89
all 3687
imp 3688 89
imp 108 3689
imp 3682 3690
all 3691
* 2965 364
+ 3693 1
= 3694 112
imp 3695 89
all 3696
imp 3697 89
+ 3693 17
+ 3699 1
= 3700 135
imp 3701 89
all 3702
imp 3703 89
imp 108 3704
imp 3698 3705
all 3706
all 3707
spec 144 568 840
spec 3708 568 3709
spec 3692 283 3710
spec 3677 561 3711
spec 92 568 840
mp 3665 3712 3713
mp 567 3714 840
mp 3628 3660 3715
mp 3607 3622 3716
+ 1788 1
= 3718 3371
imp 3719 89
all 3720
imp 3721 89
= 3599 1788
imp 3723 89
all 3724
imp 3725 89
= 3613 3562
imp 3727 89
all 3728
imp 3729 89
+ 3562 1
= 3731 5
imp 3732 89
all 3733
imp 3734 89
imp 3735 3617
imp 3730 3736
+ 3579 1629
+ 3738 1
= 3739 17
imp 3740 89
all 3741
imp 3742 89
= 3739 5
imp 3744 89
all 3745
imp 3746 89
imp 108 3747
imp 3743 3748
all 3749
spec 125 3620 840
spec 3750 571 3751
spec 3737 572 3752
* 563 168
+ 3754 1
= 3755 1788
imp 3756 89
all 3757
imp 3758 89
= 3599 3754
imp 3760 89
all 3761
imp 3762 89
* 1615 283
= 3613 3764
imp 3765 89
all 3766
imp 3767 89
+ 3764 1
= 3769 5
imp 3770 89
all 3771
imp 3772 89
imp 3773 3617
imp 3768 3774
* 561 6
spec 3750 3776 3751
spec 3775 571 3777
= 3620 3776
= 3598 1
imp 3780 3617
spec 110 3620 840
spec 3781 3776 3782
= 1 3754
mulS 561 5
law 3785
refl 3776
law 3787
subst 3784 3776 3620 3786 3788
mp 3779 3783 3789
mp 3763 3778 3790
= 854 563
imp 3792 89
all 3793
imp 3794 89
= 1616 1615
imp 3796 89
all 3797
imp 3798 89
= 3769 1953
imp 3800 89
all 3801
imp 3802 89
imp 1700 3803
imp 3799 3804
= 1630 1629
imp 3806 89
all 3807
imp 3808 89
* 1629 17
+ 3810 1
= 3811 2162
imp 3812 89
all 3813
imp 3814 89
imp 108 3815
imp 3809 3816
all 3817
+ 2965 1
= 3819 112
imp 3820 89
all 3821
imp 3822 89
* 2965 17
+ 3824 1
= 3825 148
imp 3826 89
all 3827
imp 3828 89
imp 108 3829
imp 3823 3830
all 3831
all 3832
spec 157 561 840
spec 3833 561 3834
spec 3818 6 3835
spec 3805 1 3836
spec 92 561 840
mp 3795 3837 3838
mp 186 3839 840
mp 3759 3791 3840
mp 3726 3753 3841
= 572 572
spec 3720 17 840
mp 3843 3844 3481
intro 3845
mp 3722 3842 3846
mp 3603 3717 3847
mp 3557 3597 3848
= 572 569
= 3371 1
imp 3851 3572
spec 110 572 840
spec 3852 569 3853
= 1 3351
refl 569
law 3856
subst 3855 569 364 840 3857
subst 3851 364 569 3858 840
mp 3850 3854 3859
mp 3553 3849 3860
mp 3547 3548 3861
intro 3862
imp 204 89
spec 559 1 840
spec 558 5 3865
mp 3864 3866 840
mp 186 3863 3867
intro 3868
dne 3869
intro 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
gen 3877
gen 3878
mp 582 3541 3879
intro 3880
imp 3358 89
spec 210 1 840
spec 209 5 3883
imp 272 264
spec 206 5 840
spec 3885 1 3886
mp 200 3887 840
mp 204 3884 3888
imp 738 121
spec 110 5 840
spec 3890 1 3891
subst 3358 1 5 840 3474
mp 104 3892 3893
mp 108 840 3894
intro 3895
mp 3882 3889 3896
intro 3897
gen 3898
gen 3899
mp 560 3881 3900
intro 3901
+ 5 317
= 3903 127
spec 2690 317 840
* 5 428
+ 17 3906
= 3907 1
= 25 42
spec 15 5 840
spec 3909 317 3910
subst 3908 318 127 3314 3911
mp 3904 3905 3912
intro 3913
mp 2692 840 3914
intro 3915
gen 3916
mp 321 3309 3917
intro 3918
dne 3919
intro 3920
gen 3921
gen 3922
gen 3923
gen 3924
mp 557 3902 3925
intro 3926
= 7 127
imp 3928 89
all 3929
imp 3930 89
s 1607
* 3932 1
* 2524 17
s 3934
= 3933 3935
imp 3936 89
all 3937
imp 3938 89
imp 3931 3939
all 3940
imp 3941 89
all 3942
imp 204 368
imp 229 3944
all 3945
* 6 512
s 3947
* 3948 1
* 2224 17
s 3950
= 3949 3951
imp 3952 89
all 3953
imp 3954 89
imp 423 3955
all 3956
imp 3957 89
all 3958
imp 3959 89
imp 3946 3960
imp 359 3961
spec 442 17 840
spec 3962 5 3963
mp 493 3964 840
mp 500 3965 840
+ 2529 112
= 5 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3172 3972
imp 3973 89
imp 699 2099
imp 683 3975
all 3976
all 3977
imp 3978 89
imp 3974 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
s 3311
* 427 364
+ 3986 17
* 3985 3987
+ 364 3988
= 3989 462
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 460 3994
imp 3995 89
* 2555 112
s 3997
* 2554 519
+ 3999 127
* 3998 4000
+ 519 4001
= 4002 521
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 518 4007
imp 4008 89
imp 528 4009
imp 511 4010
all 4011
all 4012
imp 4013 89
imp 3996 4014
imp 4015 89
s 308
* 302 127
+ 4018 5
* 4017 4019
+ 127 4020
spec 3982 4021 840
= 25 427
imp 4023 89
all 4024
imp 4025 89
imp 121 2865
spec 175 5 840
spec 4027 302 4028
= 128 427
imp 4030 89
all 4031
imp 4032 89
= 25 127
imp 4034 89
all 4035
imp 4036 89
imp 1844 121
imp 1516 4038
= 128 17
imp 4040 89
all 4041
imp 4042 89
imp 108 635
imp 4043 4044
all 4045
spec 125 5 840
spec 4046 112 4047
spec 4039 302 4048
mp 4037 4049 840
* 51 127
+ 4051 1
= 4052 427
imp 4053 89
all 4054
imp 4055 89
= 128 4051
imp 4057 89
all 4058
imp 4059 89
= 1517 767
imp 4061 89
all 4062
imp 4063 89
+ 767 1
= 4065 5
imp 4066 89
all 4067
imp 4068 89
imp 4069 1844
imp 4064 4070
= 1522 17
imp 4072 89
all 4073
imp 4074 89
imp 108 1526
imp 4075 4076
all 4077
* 51 112
spec 125 112 840
spec 4078 4079 4080
spec 4071 302 4081
= 112 4079
imp 882 1844
spec 110 112 840
spec 4084 4079 4085
= 1 4051
spec 56 112 840
refl 4079
law 4089
subst 4087 4079 112 4088 4090
mp 4083 4086 4091
mp 4060 4082 4092
= 128 127
imp 4094 89
all 4095
imp 4096 89
= 4065 568
imp 4098 89
all 4099
imp 4100 89
imp 1844 4101
imp 1462 4102
= 216 563
imp 4104 89
all 4105
imp 4106 89
+ 1187 1
= 4108 1788
imp 4109 89
all 4110
imp 4111 89
imp 108 4112
imp 4107 4113
all 4114
= 4108 148
imp 4116 89
all 4117
imp 4118 89
imp 108 4119
imp 493 4120
all 4121
all 4122
spec 157 51 840
spec 4123 168 4124
spec 4115 112 4125
spec 4103 112 4126
spec 220 17 840
mp 1458 4127 4128
spec 92 112 840
mp 4097 4129 4130
mp 4056 4093 4131
mp 4033 4050 4132
mp 4026 4029 4133
mp 460 840 4134
* 1 4019
+ 4136 127
* 4137 303
+ 4138 5
= 4021 4139
spec 3991 4137 840
s 470
* 4142 3987
+ 364 4143
* 1 3987
+ 4145 364
* 4146 428
+ 4147 17
= 4144 4148
s 3173
* 2523 512
+ 4151 5
* 4150 4152
+ 512 4153
* 1 4152
+ 4155 512
* 4156 2524
+ 4157 5
= 4154 4158
all 4159
s 3196
* 2554 17
+ 4162 5
* 4161 4163
+ 17 4164
* 1 4163
+ 4166 17
* 4167 2555
+ 4168 5
= 4165 4169
all 4170
all 4171
spec 455 302 840
spec 4172 127 4173
spec 4160 5 4174
spec 4149 1 4175
mp 4140 4141 4176
intro 4177
mp 3993 4135 4178
intro 4179
mp 3996 840 4180
= 3251 4001
imp 4182 89
all 4183
imp 4184 89
= 690 2614
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 2612 4190
imp 4191 89
* 2608 1
= 4193 5
imp 4194 89
all 4195
imp 4196 89
+ 690 5
= 4198 2614
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 2612 4203
imp 4204 89
imp 4197 4205
imp 4192 4206
+ 4151 112
* 3935 4208
* 561 690
s 4210
= 169 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 17
= 921 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
* 4211 1
= 4225 5
imp 4226 89
all 4227
imp 4228 89
+ 921 5
= 4230 4217
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4215 4235
imp 4236 89
imp 4229 4237
imp 4224 4238
all 4239
= 169 2261
imp 4241 89
all 4242
imp 4243 89
+ 2266 17
= 947 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
* 2261 1
= 4253 5
imp 4254 89
all 4255
imp 4256 89
+ 947 5
= 4258 4245
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 4244 4263
imp 4264 89
imp 4257 4265
imp 4252 4266
all 4267
all 4268
= 1583 462
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 460 4274
imp 4275 89
+ 1583 5
= 4277 462
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 460 4282
imp 4283 89
imp 474 4284
imp 4276 4285
all 4286
all 4287
all 4288
spec 488 512 840
spec 4289 364 4290
spec 4269 5 4291
spec 4240 1 4292
spec 4207 4209 4293
mp 528 4294 840
= 3251 3998
imp 4296 89
all 4297
imp 4298 89
* 1615 519
s 4300
* 4301 127
s 4302
= 4193 4303
imp 4304 89
all 4305
imp 4306 89
* 4303 5
= 4193 4308
imp 4309 89
all 4310
imp 4311 89
imp 4307 4312
= 4225 17
imp 4314 89
all 4315
imp 4316 89
= 4225 69
imp 4318 89
all 4319
imp 4320 89
imp 4317 4321
all 4322
spec 249 3932 840
spec 4323 3935 4324
spec 4313 4208 4325
= 7 512
imp 4327 89
all 4328
imp 4329 89
* 6 519
s 4331
* 4332 1
= 4333 4303
imp 4334 89
all 4335
imp 4336 89
imp 4330 4337
spec 4338 5 840
mp 511 4339 840
mp 4299 4326 4340
mp 4185 4295 4341
intro 4342
intro 4343
gen 4344
gen 4345
mp 4013 4181 4346
intro 4347
mp 4016 4022 4348
intro 4349
mp 3984 840 4350
intro 4351
gen 4352
mp 3943 3966 4353
intro 4354
dne 4355
intro 4356
intro 4357
intro 4358
gen 4359
gen 4360
gen 4361
gen 4362
mp 552 3927 4363
intro 4364
mp 460 840 840
intro 4366
intro 4367
mp 468 840 4368
intro 4369
dne 4370
mp 460 840 4371
mp 466 840 840
intro 4373
intro 4374
mp 468 840 4375
intro 4376
dne 4377
+ 512 17
= 4379 3967
imp 4380 89
all 4381
imp 4382 89
= 3173 17
imp 4384 89
all 4385
+ 519 112
+ 2560 127
= 4387 4388
imp 4389 89
all 4390
imp 4391 89
* 8 2524
+ 4393 112
= 4379 4394
spec 4390 8 840
* 18 2555
+ 4397 127
= 2153 4398
* 5 2524
+ 4400 112
= 1 519
refl 512
law 4403
subst 4402 512 4401 840 4404
* 17 2555
+ 4406 127
+ 4407 1
= 4408 4398
= 1 112
* 2555 5
= 1 4411
refl 3173
law 4413
subst 4412 3173 17 840 4414
refl 17
law 4416
subst 4410 17 3173 4415 4417
+ 4407 4411
= 4419 1
* 127 364
* 1 4421
* 5 4421
* 5 364
+ 4424 112
+ 4423 4425
+ 5 4426
+ 1730 4427
+ 4422 4428
+ 1 4429
= 1 4398
= 4398 1
+ 4423 4424
+ 5 4433
+ 1730 4434
+ 4422 4435
+ 1 4436
+ 4437 112
* 364 512
* 5 4439
* 5 512
* 17 4439
* 17 512
+ 4442 4443
+ 17 4444
+ 4441 4445
+ 4440 4446
+ 5 4447
+ 4448 127
= 4449 1
+ 4436 112
+ 1 4451
+ 4447 127
+ 5 4453
= 4454 8
= 4453 1
+ 4435 112
+ 4422 4457
+ 4446 127
+ 4440 4459
+ 4440 1
= 4460 4461
= 4459 1
+ 4434 112
+ 1730 4464
+ 4445 127
+ 4441 4466
+ 4441 1
= 4467 4468
= 4466 1
+ 4433 112
+ 5 4471
+ 4444 127
+ 17 4473
= 4474 25
+ 4444 1
+ 4443 1
+ 4442 4477
= 4476 4478
* 512 519
* 112 4480
+ 4481 5
+ 4482 1
+ 4481 8
= 4483 4484
all 4485
spec 23 4423 840
spec 4486 4424 4487
spec 4479 112 4488
refl 4472
law 4490
subst 4475 4471 4426 4489 4491
+ 4445 1
+ 17 4476
= 4493 4494
+ 112 8
= 159 4496
all 4497
spec 23 5 840
spec 4498 4433 4499
spec 4495 112 4500
subst 4470 4472 4427 4492 4501
refl 4465
law 4503
subst 4469 4464 4427 4502 4504
+ 4446 1
+ 4441 4493
= 4506 4507
* 17 519
+ 4509 5
+ 4510 1
+ 4509 8
= 4511 4512
all 4513
spec 23 1730 840
spec 4514 4434 4515
spec 4508 112 4516
subst 4463 4465 4428 4505 4517
refl 4458
law 4519
subst 4462 4457 4428 4518 4520
+ 4447 1
+ 4440 4506
= 4522 4523
* 17 4480
+ 4525 5
+ 4526 1
+ 4525 8
= 4527 4528
all 4529
spec 23 4422 840
spec 4530 4435 4531
spec 4524 112 4532
subst 4456 4458 4429 4521 4533
refl 4452
law 4535
subst 4455 4451 4429 4534 4536
+ 4448 1
+ 5 4522
= 4538 4539
spec 23 1 840
spec 22 4436 4541
spec 4540 112 4542
subst 4450 4452 4430 4537 4543
= 4398 1652
= 4397 1
+ 4421 364
+ 51 4547
* 13 4548
+ 5 17
+ 4439 512
+ 51 4551
* 4550 4552
= 4553 1
+ 4422 1730
+ 1 4555
+ 4556 4434
+ 4440 4441
+ 5 4558
+ 4559 4445
= 4560 1
+ 4555 4434
+ 1 4562
+ 4558 4445
+ 5 4564
= 4565 8
+ 4558 1
+ 4440 4468
= 4567 4568
spec 4530 1730 4531
spec 4569 4434 4570
refl 4563
law 4572
subst 4566 4562 4436 4571 4573
+ 4559 1
+ 5 4567
= 4575 4576
spec 22 4555 4541
spec 4577 4434 4578
subst 4561 4563 4437 4574 4579
* 1 4548
* 5 4548
+ 4581 4582
* 5 4552
* 17 4552
+ 4584 4585
= 4586 1
+ 4556 4582
+ 4559 4585
= 4589 4575
= 4585 1
* 5 51
* 5 4547
+ 4592 4593
* 17 51
* 17 4551
+ 4595 4596
= 4597 1
+ 5 4593
+ 17 4596
= 4600 25
+ 4439 1
* 17 4602
+ 4442 70
= 4603 4604
* 112 8
+ 148 238
= 4606 4607
all 4608
spec 74 5 840
spec 4609 4421 4610
spec 4605 364 4611
refl 4599
law 4613
subst 4601 4593 4433 4612 4614
+ 1 4596
= 4597 4616
spec 53 5 840
refl 4594
law 4619
subst 4617 4592 5 4618 4620
subst 4598 4599 4434 4615 4621
* 17 216
+ 4595 70
= 4623 4624
spec 4609 51 4610
spec 4625 4547 4626
subst 4591 4594 4434 4622 4627
refl 4588
law 4629
subst 4590 4582 4434 4628 4630
+ 1 4585
= 4586 4632
= 4584 1
* 1 4547
+ 52 4635
* 5 4551
+ 4592 4637
= 4638 1
+ 1 4635
+ 5 4637
= 4641 8
* 5 4602
+ 4440 59
= 4643 4644
spec 74 1 840
spec 73 4421 4646
spec 4645 364 4647
refl 4640
law 4649
subst 4642 4635 4555 4648 4650
+ 1 4637
= 4638 4652
spec 53 1 840
refl 4636
law 4655
subst 4653 52 1 4654 4656
subst 4639 4640 4556 4651 4657
* 5 216
+ 4592 59
= 4659 4660
spec 73 51 4646
spec 4661 4547 4662
subst 4634 4636 4556 4658 4663
refl 4583
law 4665
subst 4633 4581 4556 4664 4666
subst 4587 4588 4557 4631 4667
* 4550 1
+ 59 70
= 4669 4670
spec 80 1 840
spec 79 5 4672
spec 4671 4548 4673
subst 4554 4583 4557 4668 4674
subst 4554 4557 4437 4580 4675
* 13 2524
* 4550 2555
= 4678 4669
= 2555 1
+ 4547 51
+ 4551 51
= 4682 1
+ 51 364
+ 4421 4684
+ 4439 216
+ 51 4602
= 4686 4687
+ 4480 8
+ 4480 1
+ 5 4690
= 4689 4691
all 4692
spec 34 4421 840
spec 4693 51 4694
spec 4688 364 4695
+ 364 51
+ 4421 4697
+ 512 51
+ 4439 4699
= 4700 4602
+ 1 512
= 1522 4702
spec 15 364 840
spec 4703 51 4704
refl 4698
law 4706
subst 4701 4697 4684 4705 4707
+ 4551 1
+ 4439 1522
= 4709 4710
+ 4480 5
+ 4712 1
= 4713 4689
all 4714
spec 23 4421 840
spec 4715 364 4716
spec 4711 51 4717
subst 4683 4698 4685 4708 4718
subst 4683 4685 4548 4696 4719
s 4547
= 1 4682
+ 4547 0
s 4723
+ 4551 0
s 4725
= 4726 193
add0 4547
law 4728
refl 4724
law 4730
subst 4727 4723 4547 4729 4731
addS 4547 0
law 4733
subst 4683 4724 4721 4732 4734
refl 4681
law 4736
subst 4722 4681 4721 4735 4737
= 2555 193
= 2554 1
+ 51 127
* 4741 364
* 4684 512
= 4743 1
+ 364 4421
spec 4703 4421 4704
+ 767 4421
+ 855 4439
+ 1 4439
= 4748 4749
spec 56 364 840
refl 4747
law 4752
subst 4750 767 364 4751 4753
* 4684 1
* 364 1
+ 55 4756
= 4755 4757
spec 1210 127 1211
spec 4758 364 4759
subst 4744 4747 4745 4754 4760
subst 4744 4745 4547 4746 4761
* 1 512
= 2554 4763
= 563 1
+ 127 51
= 1517 1655
spec 15 127 840
spec 4767 51 4768
= 1 4697
= 4697 1
+ 127 0
s 4772
+ 364 0
s 4774
= 4775 193
add0 127
law 4777
refl 4773
law 4779
subst 4776 4772 127 4778 4780
addS 127 0
law 4782
subst 4771 4773 561 4781 4783
refl 4766
law 4785
subst 4770 4766 561 4784 4786
subst 4765 4766 4741 4769 4787
refl 2523
law 4789
subst 4764 561 4741 4788 4790
subst 4740 4742 4547 4762 4791
refl 2524
law 4793
subst 4739 2523 4547 4792 4794
subst 4680 4721 4681 4738 4795
subst 4680 4681 4548 4720 4796
refl 4677
law 4798
subst 4679 2524 4548 4797 4799
= 4397 2560
spec 3909 1 3910
refl 4393
law 4803
subst 4801 8 13 4802 4804
subst 4546 4677 4549 4800 4805
subst 4546 4549 4437 4676 4806
refl 4394
law 4808
subst 4545 4393 4437 4807 4809
subst 4432 4438 4430 4544 4810
subst 4431 4394 4430 4811 4809
+ 4427 4556
+ 4443 127
+ 4442 4814
+ 17 4815
+ 4816 4559
= 4817 1
+ 1730 4426
+ 4422 4819
+ 1 4820
+ 5 4821
+ 4441 4815
+ 4440 4823
+ 5 4824
+ 17 4825
= 4826 1
+ 5 4820
+ 1 4828
+ 17 4824
+ 5 4830
= 4831 8
= 4830 1
+ 5 4819
+ 4422 4834
+ 17 4823
+ 4440 4836
= 4837 4461
+ 17 4468
+ 4441 25
= 4839 4840
+ 5 113
= 4496 4842
all 4843
spec 34 5 840
spec 4844 1730 4845
spec 4841 4426 4846
refl 4835
law 4848
subst 4838 4834 4428 4847 4849
+ 17 4461
+ 4440 25
= 4851 4852
spec 4844 4422 4845
spec 4853 4819 4854
subst 4833 4835 4429 4850 4855
refl 4829
law 4857
subst 4832 4828 4429 4856 4858
spec 4844 1 4845
spec 32 4820 4860
subst 4827 4829 4430 4859 4861
+ 4426 4556
+ 5 4863
+ 4815 4559
+ 17 4865
= 4866 25
= 4865 1
+ 1730 4425
+ 4422 4869
+ 1 4870
+ 4423 4871
+ 4441 4814
+ 4440 4873
+ 5 4874
+ 4442 4875
= 4876 1
+ 4423 4870
+ 1 4878
+ 4442 4874
+ 5 4880
= 4881 8
= 4880 1
+ 4423 4869
+ 4422 4884
+ 4442 4873
+ 4440 4886
= 4887 4461
+ 4442 4468
+ 4442 1
+ 4441 4890
= 4889 4891
+ 4481 1
+ 5 4893
= 4484 4894
all 4895
spec 34 4423 840
spec 4896 1730 4897
spec 4892 4425 4898
refl 4885
law 4900
subst 4888 4884 4819 4899 4901
+ 4442 4461
+ 4440 4890
= 4903 4904
spec 4896 4422 4897
spec 4905 4869 4906
subst 4883 4885 4820 4902 4907
refl 4879
law 4909
subst 4882 4878 4820 4908 4910
+ 4442 8
+ 5 4890
= 4912 4913
spec 4896 1 4897
spec 4914 4870 4915
subst 4877 4879 4821 4911 4916
+ 4425 4556
+ 4423 4918
+ 4814 4559
+ 4442 4920
= 4921 4890
= 4920 1
+ 1730 112
+ 4422 4924
+ 1 4925
+ 4424 4926
+ 4441 127
+ 4440 4928
+ 5 4929
+ 4443 4930
= 4931 1
+ 4424 4925
+ 1 4933
+ 4443 4929
+ 5 4935
= 4936 8
= 4935 1
+ 4424 4924
+ 4422 4939
+ 4443 4928
+ 4440 4941
= 4942 4461
+ 4443 4468
+ 4441 4477
= 4944 4945
* 112 519
+ 4947 8
+ 4947 1
+ 5 4949
= 4948 4950
all 4951
spec 34 4424 840
spec 4952 1730 4953
spec 4946 112 4954
refl 4940
law 4956
subst 4943 4939 4869 4955 4957
+ 4443 4461
+ 4440 4477
= 4959 4960
spec 4952 4422 4953
spec 4961 4924 4962
subst 4938 4940 4870 4958 4963
refl 4934
law 4965
subst 4937 4933 4870 4964 4966
+ 4443 8
+ 5 4477
= 4968 4969
spec 4952 1 4953
spec 4970 4925 4971
subst 4932 4934 4871 4967 4972
+ 112 4556
+ 4424 4974
+ 127 4559
+ 4443 4976
= 4977 4477
= 4976 1
+ 112 4555
+ 1 4980
+ 127 4558
+ 5 4982
= 4983 8
= 4982 1
+ 112 1730
+ 4422 4986
+ 127 4441
+ 4440 4988
= 4989 4461
= 128 1652
spec 15 112 840
spec 4991 1730 4992
refl 4987
law 4994
subst 4990 4986 4924 4993 4995
+ 127 4461
+ 4440 128
= 4997 4998
+ 364 8
+ 5 1517
= 5000 5001
all 5002
spec 34 112 840
spec 5003 4422 5004
spec 4999 1730 5005
subst 4985 4987 4925 4996 5006
refl 4981
law 5008
subst 4984 4980 4925 5007 5009
+ 127 8
+ 5 128
= 5011 5012
spec 5003 1 5004
spec 5013 4555 5014
subst 4979 4981 4926 5010 5015
refl 4975
law 5017
subst 4978 4974 4926 5016 5018
+ 4814 1
+ 4443 128
= 5020 5021
+ 4947 5
+ 5023 1
= 5024 4948
all 5025
spec 23 4424 840
spec 5026 112 5027
spec 5022 4556 5028
subst 4923 4975 4927 5019 5029
subst 4923 4927 4871 4973 5030
refl 4919
law 5032
subst 4922 4918 4871 5031 5033
+ 4815 1
+ 4442 5020
= 5035 5036
spec 4486 4425 4487
spec 5037 4556 5038
subst 4868 4919 4872 5034 5039
subst 4868 4872 4821 4917 5040
refl 4864
law 5042
subst 4867 4863 4821 5041 5043
+ 4816 1
+ 17 5035
= 5045 5046
spec 4498 4426 4499
spec 5047 4556 5048
subst 4818 4864 4822 5044 5049
subst 4818 4822 4430 4862 5050
+ 4427 3173
+ 4816 4411
= 5053 5045
= 4411 1
* 4548 1
* 4552 5
= 5057 1
* 4547 1
+ 55 5059
* 4551 5
+ 1185 5061
= 5062 1
+ 1 5059
+ 5 5061
= 5065 8
= 5061 1
* 4421 1
+ 5068 4756
* 4439 5
* 512 5
+ 5070 5071
= 5072 1
+ 4422 4756
+ 4440 5071
= 5075 4461
* 512 1
= 5077 4763
spec 66 364 840
spec 5078 1 5079
refl 5074
law 5081
subst 5076 4756 1730 5080 5082
+ 1 5071
= 5072 5084
= 5070 1
* 127 1730
* 364 4441
= 5088 1
* 1 127
* 5090 364
* 4424 1
* 5 4756
= 5092 5093
spec 86 1 840
spec 85 127 5095
spec 5094 364 5096
* 127 1
* 5098 364
* 364 5
* 5100 512
= 5101 4763
= 4756 1730
spec 66 127 840
spec 5103 1 5104
refl 5099
law 5106
subst 5102 5098 5090 5105 5107
= 1 5101
* 5100 1
* 364 59
= 5110 5111
* 5071 1
* 512 59
= 5113 5114
all 5115
spec 86 127 840
spec 5116 1 5117
spec 5112 364 5118
subst 5109 5099 5087 5119 5107
subst 5089 5099 5091 5108 5120
subst 5089 5091 4422 5097 5121
* 127 4756
* 364 5071
= 5124 4756
refl 5123
law 5126
subst 5125 4756 1730 5080 5127
* 4439 1
* 364 5077
= 5129 5130
spec 5116 364 5117
spec 5131 1 5132
subst 5086 5123 5087 5128 5133
subst 5086 5087 4422 5122 5134
refl 5069
law 5136
subst 5085 5068 4422 5135 5137
subst 5073 5074 4555 5083 5138
* 4551 1
+ 5129 5077
= 5140 5141
* 4712 1
* 4480 1
+ 5144 59
= 5143 5145
all 5146
spec 80 4421 840
spec 5147 364 5148
spec 5142 1 5149
subst 5067 5069 4555 5139 5150
refl 5064
law 5152
subst 5066 5059 4555 5151 5153
+ 1 5061
= 5062 5155
refl 5060
law 5157
subst 5156 55 1 1408 5158
subst 5063 5064 4556 5154 5159
* 4552 1
+ 55 5140
= 5161 5162
spec 1210 4547 1211
spec 5163 1 5164
subst 5058 5060 4556 5160 5165
= 4411 64
subst 5167 2524 4548 4797 4414
subst 5055 5056 4556 5166 5168
refl 5052
law 5170
subst 5054 3173 4556 5169 5171
+ 1 4411
= 4419 5173
= 4407 1
= 4407 1652
= 4406 1
= 4406 70
refl 4400
law 5179
subst 5178 2524 4548 4797 5180
subst 5177 4582 4434 4628 5181
refl 4401
law 5183
subst 5176 4400 4434 5182 5184
subst 5175 4464 4427 4502 5185
+ 4401 3173
refl 5187
law 5188
subst 5174 4401 4427 5186 5189
subst 4420 5052 4813 5172 5190
subst 4420 4813 4430 5051 5191
subst 4420 4430 4394 4812 5192
subst 4409 3173 17 4418 5193
subst 4399 4401 512 4405 5194
mp 4395 4396 5195
intro 5196
mp 4392 840 5197
intro 5198
gen 5199
mp 4386 840 5200
intro 5201
dne 5202
mp 4383 840 5203
intro 5204
gen 5205
mp 465 4378 5206
intro 5207
dne 5208
mp 479 4372 5209
intro 5210
intro 5211
intro 5212
gen 5213
gen 5214
gen 5215
gen 5216
gen 5217
mp 489 4365 5218
intro 5219
* 666 722
+ 112 5221
= 5222 1
* 5 112
* 1 5224
* 17 112
* 1 5226
* 112 112
* 17 5228
* 1 5229
+ 17 5226
+ 5 5231
+ 5230 5232
+ 5227 5233
+ 5225 5234
+ 64 5235
* 5 722
+ 5237 112
* 5238 561
+ 5239 17
= 1 5240
= 5240 1
+ 5230 5231
+ 5227 5243
+ 5225 5244
+ 64 5245
+ 5246 5
* 5 17
* 17 127
* 5 5249
* 112 127
* 5 5251
* 127 127
* 112 5253
* 5 5254
+ 112 5251
+ 5255 5256
+ 5252 5257
+ 5250 5258
+ 5248 5259
+ 5260 17
= 5261 1
+ 5245 5
+ 64 5263
+ 5259 17
+ 5248 5265
+ 5248 1
= 5266 5267
= 5265 1
+ 5244 5
+ 5225 5270
+ 5258 17
+ 5250 5272
+ 5250 1
= 5273 5274
= 5272 1
+ 5243 5
+ 5227 5277
+ 5257 17
+ 5252 5279
+ 5252 1
= 5280 5281
= 5279 1
+ 5231 5
+ 5230 5284
+ 5256 17
+ 5255 5286
+ 5255 1
= 5287 5288
= 5286 1
+ 5 5226
+ 17 5291
+ 112 25
+ 17 113
= 5293 5294
all 5013
spec 34 17 840
spec 5296 5 5297
spec 5295 5226 5298
+ 5226 5
+ 17 5300
+ 5251 17
+ 112 5302
= 5303 113
+ 5251 1
+ 1 5251
= 5305 5306
spec 15 5226 840
spec 5307 5 5308
refl 5301
law 5310
subst 5304 5300 5291 5309 5311
+ 5256 1
+ 112 5305
= 5313 5314
+ 1940 1
= 5316 5011
all 5317
spec 23 17 840
spec 5318 5226 5319
spec 5315 5 5320
subst 5290 5301 5292 5312 5321
subst 5290 5292 5232 5299 5322
refl 5285
law 5324
subst 5289 5284 5232 5323 5325
+ 5257 1
+ 5255 5313
= 5327 5328
* 364 364
* 127 5330
* 17 5331
+ 5332 5
+ 5333 1
+ 5332 8
= 5334 5335
all 5336
spec 23 5230 840
spec 5337 5231 5338
spec 5329 5 5339
subst 5283 5285 5233 5326 5340
refl 5278
law 5342
subst 5282 5277 5233 5341 5343
+ 5258 1
+ 5252 5327
= 5345 5346
* 17 4421
+ 5348 5
+ 5349 1
+ 5348 8
= 5350 5351
all 5352
spec 23 5227 840
spec 5353 5243 5354
spec 5347 5 5355
subst 5276 5278 5234 5344 5356
refl 5271
law 5358
subst 5275 5270 5234 5357 5359
+ 5259 1
+ 5250 5345
= 5361 5362
* 112 364
* 17 5364
+ 5365 5
+ 5366 1
+ 5365 8
= 5367 5368
all 5369
spec 23 5225 840
spec 5370 5244 5371
spec 5363 5 5372
subst 5269 5271 5235 5360 5373
refl 5264
law 5375
subst 5268 5263 5235 5374 5376
+ 5260 1
+ 5248 5361
= 5378 5379
+ 5300 1
+ 5226 8
= 5381 5382
all 5383
spec 23 64 840
spec 5384 5245 5385
spec 5380 5 5386
subst 5262 5264 5236 5377 5387
= 5240 42
= 5239 1
+ 5227 17
+ 64 5391
+ 51 112
* 5392 5393
+ 5252 112
+ 5248 5395
* 5396 4741
= 5397 1
+ 64 5225
+ 5399 5244
+ 5248 5250
+ 5401 1
+ 5248 5274
= 5402 5403
spec 5384 5225 5385
spec 5404 5244 5405
* 64 5393
* 5391 5393
+ 5407 5408
* 5248 4741
* 5395 4741
+ 5410 5411
= 5412 1
+ 5399 5408
+ 5401 5411
= 5415 5402
= 5411 1
+ 5227 5230
+ 5418 5231
+ 5252 5255
+ 5420 1
+ 5252 5288
= 5421 5422
spec 5353 5230 5354
spec 5423 5231 5424
* 5227 5393
* 17 5393
+ 5426 5427
* 5252 4741
* 112 4741
+ 5429 5430
= 5431 1
+ 5418 5427
+ 5420 5430
= 5434 5421
= 5430 1
+ 4595 5226
* 112 51
+ 5438 5251
= 5439 5306
spec 53 17 840
refl 5437
law 5442
subst 5440 4595 17 5441 5443
* 112 216
+ 5438 238
= 5445 5446
* 127 8
+ 731 5098
= 5448 5449
all 5450
spec 74 17 840
spec 5451 51 5452
spec 5447 112 5453
subst 5436 5437 5231 5444 5454
refl 5433
law 5456
subst 5435 5427 5231 5455 5457
+ 1 5430
= 5431 5459
= 5429 1
* 5227 51
* 5227 112
+ 5462 5463
* 5252 51
* 5252 127
+ 5465 5466
= 5467 1
+ 5227 5463
+ 5252 5466
= 5470 5281
= 5466 1
* 5226 112
* 1 5473
* 5251 127
* 5 5475
= 5476 59
* 5251 1
* 112 5098
= 5478 5479
* 731 1
* 127 59
= 5481 5482
all 5483
spec 86 17 840
spec 5484 112 5485
spec 5480 112 5486
refl 5474
law 5488
subst 5477 5473 5229 5487 5489
* 5252 1
* 5 5478
= 5491 5492
spec 85 5226 5095
spec 5493 112 5494
subst 5472 5474 5230 5490 5495
refl 5469
law 5497
subst 5471 5463 5230 5496 5498
+ 1 5466
= 5467 5500
spec 53 5227 840
refl 5464
law 5503
subst 5501 5462 5227 5502 5504
subst 5468 5469 5418 5499 5505
* 5252 216
+ 5465 5491
= 5507 5508
* 5348 8
* 5348 5
* 5348 1
+ 5511 5512
= 5510 5513
all 5514
spec 74 5227 840
spec 5515 51 5516
spec 5509 112 5517
subst 5461 5464 5418 5506 5518
refl 5428
law 5520
subst 5460 5426 5418 5519 5521
subst 5432 5433 5419 5458 5522
* 5395 1
+ 5491 238
= 5524 5525
* 5349 1
+ 5512 59
= 5527 5528
all 5529
spec 80 5227 840
spec 5530 17 5531
spec 5526 5393 5532
subst 5417 5428 5419 5523 5533
subst 5417 5419 5244 5425 5534
refl 5414
law 5536
subst 5416 5408 5244 5535 5537
+ 1 5411
= 5412 5539
= 5410 1
* 64 51
* 64 112
+ 5542 5543
* 5248 51
* 5248 127
+ 5545 5546
= 5547 1
+ 64 5543
+ 5248 5546
= 5550 5267
* 5248 1
* 5 70
= 5552 5553
spec 85 5 5095
spec 5554 112 5555
refl 5549
law 5557
subst 5551 5543 5225 5556 5558
+ 1 5546
= 5547 5560
spec 53 64 840
refl 5544
law 5563
subst 5561 5542 64 5562 5564
subst 5548 5549 5399 5559 5565
* 5248 216
+ 5545 5552
= 5567 5568
* 5226 8
* 5226 5
* 5226 1
+ 5571 5572
= 5570 5573
all 5574
spec 74 64 840
spec 5575 51 5576
spec 5569 112 5577
subst 5541 5544 5399 5566 5578
refl 5409
law 5580
subst 5540 5407 5399 5579 5581
subst 5413 5414 5400 5538 5582
* 5396 1
+ 5552 5524
= 5584 5585
* 5300 1
+ 5572 59
= 5587 5588
all 5589
spec 80 64 840
spec 5590 5391 5591
spec 5586 5393 5592
subst 5398 5409 5400 5583 5593
subst 5398 5400 5246 5406 5594
* 5392 283
* 5396 561
= 5597 5584
= 561 1
+ 112 51
spec 4991 51 4992
= 1 4766
= 4766 1
+ 112 0
s 5604
= 4773 193
add0 112
law 5607
refl 5605
law 5609
subst 5606 5604 112 5608 5610
addS 112 0
law 5612
subst 5603 5605 283 5611 5613
refl 5600
law 5615
subst 5602 5600 283 5614 5616
subst 5599 5600 5393 5601 5617
refl 5596
law 5619
subst 5598 283 5393 5618 5620
* 1 561
= 5239 5622
= 5238 1
+ 64 5227
+ 5625 17
+ 5248 5252
+ 5627 1
+ 5248 5281
= 5628 5629
spec 5384 5227 5385
spec 5630 17 5631
= 5238 2153
= 5237 1
* 1 5291
* 5 25
+ 5248 59
= 5636 5637
spec 73 5 4646
spec 5638 5226 5639
= 5237 59
= 722 1
= 722 42
= 5098 5090
spec 66 112 840
spec 5644 17 5645
refl 445
law 5647
subst 5643 348 5226 5646 5648
subst 5642 5300 5291 5309 5649
refl 448
law 5651
subst 5641 445 5291 5650 5652
subst 5634 5635 5625 5640 5653
refl 449
law 5655
subst 5633 448 5625 5654 5656
subst 5624 5626 5392 5632 5657
refl 450
law 5659
subst 5623 449 5392 5658 5660
subst 5390 5596 5394 5621 5661
subst 5390 5394 5246 5595 5662
refl 451
law 5664
subst 5389 450 5246 5663 5665
subst 5242 5247 5236 5388 5666
subst 5241 451 5236 5667 5665
+ 5230 5291
+ 5227 5669
+ 5225 5670
+ 64 5671
+ 17 5672
+ 17 5251
+ 5255 5674
+ 5252 5675
+ 5250 5676
+ 5248 5677
+ 112 5678
= 5679 1
+ 17 5671
+ 64 5681
+ 112 5677
+ 5248 5683
= 5684 5267
= 5683 1
+ 17 5670
+ 5225 5687
+ 112 5676
+ 5250 5689
= 5690 5274
= 5689 1
+ 17 5669
+ 5227 5693
+ 112 5675
+ 5252 5695
= 5696 5281
= 5695 1
+ 5230 5292
+ 112 5674
+ 5255 5700
= 5701 5288
refl 5699
law 5703
subst 5702 5292 5232 5299 5704
+ 112 5288
+ 5255 113
= 5706 5707
spec 5296 5230 5297
spec 5708 5291 5709
subst 5698 5699 5233 5705 5710
refl 5694
law 5712
subst 5697 5693 5233 5711 5713
+ 112 5281
+ 5252 113
= 5715 5716
spec 5296 5227 5297
spec 5717 5669 5718
subst 5692 5694 5234 5714 5719
refl 5688
law 5721
subst 5691 5687 5234 5720 5722
+ 112 5274
+ 5250 113
= 5724 5725
spec 5296 5225 5297
spec 5726 5670 5727
subst 5686 5688 5235 5723 5728
refl 5682
law 5730
subst 5685 5681 5235 5729 5731
+ 112 5267
+ 5248 113
= 5733 5734
spec 5296 64 5297
spec 5735 5671 5736
subst 5680 5682 5236 5732 5737
= 5222 113
= 5221 1
+ 1 1701
+ 51 5741
* 5742 5291
* 5 127
+ 5 5744
+ 51 5745
* 5746 5674
= 5747 1
+ 5225 5418
+ 64 5749
+ 5291 5750
+ 5250 5420
+ 5248 5752
+ 5674 5753
= 5754 1
+ 5230 5226
+ 5227 5756
+ 5225 5757
+ 64 5758
+ 5 5759
+ 5255 5251
+ 5252 5761
+ 5250 5762
+ 5248 5763
+ 17 5764
= 5765 1
+ 5 5758
+ 64 5767
+ 17 5763
+ 5248 5769
= 5770 5267
= 5769 1
+ 5 5757
+ 5225 5773
+ 17 5762
+ 5250 5775
= 5776 5274
= 5775 1
+ 5 5756
+ 5227 5779
+ 17 5761
+ 5252 5781
= 5782 5281
+ 17 5288
+ 5255 25
= 5784 5785
spec 4844 5230 4845
spec 5786 5226 5787
refl 5780
law 5789
subst 5783 5779 5669 5788 5790
+ 17 5281
+ 5252 25
= 5792 5793
spec 4844 5227 4845
spec 5794 5756 5795
subst 5778 5780 5670 5791 5796
refl 5774
law 5798
subst 5777 5773 5670 5797 5799
+ 17 5274
+ 5250 25
= 5801 5802
spec 4844 5225 4845
spec 5803 5757 5804
subst 5772 5774 5671 5800 5805
refl 5768
law 5807
subst 5771 5767 5671 5806 5808
+ 17 5267
+ 5248 25
= 5810 5811
spec 4844 64 4845
spec 5812 5758 5813
subst 5766 5768 5672 5809 5814
+ 5226 5750
+ 5 5816
+ 5251 5753
+ 17 5818
= 5819 25
= 5818 1
+ 5226 5749
+ 64 5822
+ 5251 5752
+ 5248 5824
= 5825 5267
= 5824 1
+ 5226 5418
+ 5225 5828
+ 5251 5420
+ 5250 5830
= 5831 5274
= 5830 1
+ 5226 5230
+ 5227 5834
+ 5251 5255
+ 5252 5836
= 5837 5281
spec 5307 5230 5308
refl 5835
law 5840
subst 5838 5834 5756 5839 5841
+ 5251 5281
+ 5252 5305
= 5843 5844
+ 4421 8
+ 4421 1
+ 5 5847
= 5846 5848
all 5849
spec 34 5226 840
spec 5850 5227 5851
spec 5845 5230 5852
subst 5833 5835 5757 5842 5853
refl 5829
law 5855
subst 5832 5828 5757 5854 5856
+ 5251 5274
+ 5250 5305
= 5858 5859
spec 5850 5225 5851
spec 5860 5418 5861
subst 5827 5829 5758 5857 5862
refl 5823
law 5864
subst 5826 5822 5758 5863 5865
+ 5251 5267
+ 5248 5305
= 5867 5868
spec 5850 64 5851
spec 5869 5749 5870
subst 5821 5823 5759 5866 5871
refl 5817
law 5873
subst 5820 5816 5759 5872 5874
+ 5674 1
+ 17 5305
= 5876 5877
spec 4498 5226 4499
spec 5878 5750 5879
subst 5755 5817 5760 5875 5880
subst 5755 5760 5672 5815 5881
* 51 5291
* 5741 5291
+ 5883 5884
* 51 5674
* 5745 5674
+ 5886 5887
= 5888 1
+ 5291 5884
+ 5674 5887
= 5891 5876
= 5887 1
+ 5225 5230
+ 5625 5894
+ 5250 5255
+ 5627 5896
= 5897 1
+ 5227 5894
+ 64 5899
+ 5252 5896
+ 5248 5901
= 5902 5267
+ 5252 5274
+ 5250 5281
= 5904 5905
+ 5348 1
+ 5 5907
= 5351 5908
all 5909
spec 34 5227 840
spec 5910 5225 5911
spec 5906 5230 5912
refl 5900
law 5914
subst 5903 5899 5749 5913 5915
spec 5630 5894 5631
subst 5898 5900 5750 5916 5917
* 1701 5291
+ 5635 5919
* 5 5674
* 5744 5674
+ 5921 5922
= 5923 1
+ 5625 5919
+ 5627 5922
= 5926 5628
= 5922 1
* 1701 5
* 1701 5226
+ 5929 5930
* 5744 17
* 5744 5251
+ 5932 5933
= 5934 1
+ 5225 5930
+ 5250 5933
= 5937 5274
= 5933 1
* 112 5226
* 1 5940
* 127 5251
* 5 5942
= 5943 59
= 5942 1
* 348 112
* 721 127
= 5947 5090
refl 5946
law 5949
subst 5948 348 5226 5646 5950
= 1 5947
* 721 1
* 127 238
= 5953 5954
all 5112
spec 86 112 840
spec 5956 17 5957
spec 5955 112 5958
subst 5952 5946 5940 5959 5950
subst 5945 5946 5473 5951 5960
subst 5945 5473 5229 5487 5961
refl 5941
law 5963
subst 5944 5940 5229 5962 5964
* 5744 1
* 5 5098
= 5966 5967
spec 85 112 5095
spec 5968 5226 5969
subst 5939 5941 5230 5965 5970
refl 5936
law 5972
subst 5938 5930 5230 5971 5973
+ 1 5933
= 5934 5975
= 5932 1
* 1 148
* 5 146
= 5979 59
spec 5644 5 5645
refl 5978
law 5982
subst 5980 148 5224 5981 5983
spec 5968 5 5969
subst 5977 5978 5225 5984 5985
refl 5931
law 5987
subst 5976 5929 5225 5986 5988
subst 5935 5936 5894 5974 5989
* 5744 25
+ 5932 5966
= 5991 5992
* 17 364
* 5994 8
* 5994 5
* 5994 1
+ 5996 5997
= 5995 5998
all 5999
spec 74 1701 840
spec 6000 5 6001
spec 5993 5226 6002
subst 5928 5931 5894 5990 6003
refl 5925
law 6005
subst 5927 5919 5894 6004 6006
+ 1 5922
= 5923 6008
refl 5920
law 6010
subst 6009 5635 5625 5640 6011
subst 5924 5925 5895 6007 6012
* 5745 1
+ 59 5966
= 6014 6015
spec 79 1701 4672
spec 6016 5291 6017
subst 5893 5920 5895 6013 6018
subst 5893 5895 5750 5918 6019
refl 5890
law 6021
subst 5892 5884 5750 6020 6022
+ 1 5887
= 5888 6024
= 5886 1
* 51 5226
+ 1185 6027
* 51 5251
+ 1187 6029
= 6030 1
+ 5 6027
+ 17 6029
= 6033 25
spec 56 5226 840
refl 6032
law 6036
subst 6034 6027 5226 6035 6037
+ 1 6029
= 6030 6039
refl 6028
law 6041
subst 6040 1185 5 1193 6042
subst 6031 6032 5291 6038 6043
* 51 25
+ 1187 55
= 6045 6046
* 51 8
+ 1185 55
= 6048 6049
all 6050
spec 74 51 840
spec 6051 5 6052
spec 6047 5226 6053
subst 6026 6028 5291 6044 6054
refl 5885
law 6056
subst 6025 5883 5291 6055 6057
subst 5889 5890 5751 6023 6058
* 5746 1
+ 55 6014
= 6060 6061
spec 1210 5741 1211
spec 6062 5291 6063
subst 5748 5885 5751 6059 6064
subst 5748 5751 5672 5882 6065
* 5742 445
* 5746 722
= 6068 6060
refl 6067
law 6070
subst 6069 445 5291 5650 6071
* 1 722
= 5221 6073
= 666 1
+ 5741 51
+ 5745 51
= 6077 1
+ 51 1701
+ 1 6079
+ 5 216
+ 51 8
= 6081 6082
spec 34 1 840
spec 33 51 6084
spec 6083 1701 6085
+ 1701 51
+ 1 6087
+ 5744 51
+ 5 6089
= 6090 8
+ 5744 1
+ 1 5744
= 6092 6093
spec 15 1701 840
spec 6094 51 6095
refl 6088
law 6097
subst 6091 6087 6079 6096 6098
+ 5745 1
+ 5 6092
= 6100 6101
spec 22 1701 4541
spec 6102 51 6103
subst 6078 6088 6080 6099 6104
subst 6078 6080 5742 6086 6105
s 5741
= 1 6077
+ 5741 0
s 6109
+ 5745 0
s 6111
= 6112 193
add0 5741
law 6114
refl 6110
law 6116
subst 6113 6109 5741 6115 6117
addS 5741 0
law 6119
subst 6078 6110 6107 6118 6120
refl 6076
law 6122
subst 6108 6076 6107 6121 6123
= 666 193
= 568 1
* 5393 1
* 4741 5
= 6128 1
+ 55 238
+ 1185 731
= 6131 1
+ 1 238
+ 5 731
= 6134 8
spec 5644 1 5645
refl 6133
law 6137
subst 6135 238 1701 6136 6138
+ 1 731
= 6131 6140
refl 6130
law 6142
subst 6141 55 1 1408 6143
subst 6132 6133 5741 6139 6144
* 4741 1
+ 55 5098
= 6146 6147
spec 1210 112 1211
spec 6148 1 6149
subst 6129 6130 5741 6145 6150
= 568 64
refl 288
law 6153
subst 6152 283 5393 5618 6154
subst 6126 6127 5741 6151 6155
refl 444
law 6157
subst 6125 288 5741 6156 6158
subst 6075 6107 6076 6124 6159
subst 6075 6076 5742 6106 6160
refl 446
law 6162
subst 6074 444 5742 6161 6163
subst 5740 6067 5743 6072 6164
subst 5740 5743 5672 6066 6165
refl 447
law 6167
subst 5739 446 5672 6166 6168
subst 5223 5673 5236 5738 6169
subst 5223 5236 451 5668 6170
gen 6171
gen 6172
gen 6173
gen 6174
mp 456 5220 6175
intro 6176
imp 423 3939
all 6178
imp 6179 89
all 6180
imp 6181 89
imp 204 6182
all 6183
spec 6183 1 840
spec 92 1 840
mp 92 6185 6186
intro 6187
imp 287 3939
all 6189
imp 6190 89
all 6191
imp 6192 89
imp 379 6193
imp 6183 6194
all 6195
= 7 0
imp 6197 89
all 6198
imp 6199 89
imp 6200 434
all 6201
imp 6202 89
all 6203
imp 6204 89
imp 97 6205
ind 6183
s 1540
* 6208 1
* 303 0
s 6210
= 6209 6211
imp 6212 89
all 6213
imp 6214 89
imp 6200 6215
all 6216
spec 6203 0 840
spec 181 1 840
imp 97 186
imp 2411 6220
= 665 17
imp 6222 89
all 6223
imp 6224 89
imp 108 1700
imp 6225 6226
all 6227
spec 125 193 840
spec 6228 0 6229
spec 6221 1 6230
mp 6200 6231 840
spec 97 1 840
mp 97 6232 6233
mp 180 6219 6234
intro 6235
dne 6236
intro 6237
gen 6238
mp 6217 6218 6239
intro 6240
intro 6241
mp 6206 6207 6242
spec 3132 5 3133
mp 102 6244 3135
mp 379 6245 840
mp 204 840 6246
= 7 561
imp 6248 89
all 6249
imp 6250 89
* 2555 17
s 6252
= 3949 6253
imp 6254 89
all 6255
imp 6256 89
imp 6251 6257
all 6258
imp 6259 89
all 6260
imp 6261 89
* 384 5
= 6263 4150
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
= 169 112
imp 6270 89
all 6271
imp 6272 89
= 113 112
imp 6274 89
all 6275
imp 6276 89
* 514 5
= 6278 4161
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 3931 6285
imp 4097 6286
imp 2553 6287
imp 1453 6288
imp 1530 2603
imp 229 6290
all 6291
* 685 5
s 4193
= 6293 6294
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 379 6301
imp 2692 6302
imp 6292 6303
imp 2599 6304
all 6305
= 216 519
imp 6307 89
all 6308
imp 6309 89
= 59 690
imp 6311 89
all 6312
imp 6313 89
imp 363 6314
imp 229 6315
all 6316
* 1808 5
* 916 1
s 6319
= 6318 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 379 6327
imp 375 6328
imp 6317 6329
imp 6310 6330
all 6331
all 6332
spec 400 112 840
spec 6333 17 6334
spec 6306 17 6335
spec 6289 5 6336
mp 359 6337 840
mp 371 6338 840
spec 92 17 840
mp 6277 6339 6340
mp 6273 6341 840
= 7 563
imp 6343 89
all 6344
imp 6345 89
* 4301 17
s 6347
= 4333 6348
imp 6349 89
all 6350
imp 6351 89
imp 6346 6352
all 6353
imp 6354 89
all 6355
imp 6356 89
= 7 1615
imp 6358 89
all 6359
imp 6360 89
* 2876 1
* 2910 17
s 6363
= 6362 6364
imp 6365 89
all 6366
imp 6367 89
imp 6361 6368
all 6369
imp 6370 89
all 6371
imp 6372 89
* 127 6348
+ 6374 17
* 4301 6375
s 6376
= 4333 6377
imp 6378 89
all 6379
imp 6380 89
imp 6346 6381
all 6382
* 17 4150
+ 6384 1
spec 6371 6385 840
* 1808 1
= 6387 5
imp 6388 89
all 6389
imp 6390 89
s 4411
* 3998 6392
* 112 6392
+ 6394 5
* 2555 6395
s 6396
= 1 6377
* 4301 1
s 6399
* 127 6400
+ 6401 1
* 4301 6402
s 6403
* 4303 6400
= 6404 6405
* 2910 1
s 6407
* 5 6408
+ 6409 1
* 2910 6410
s 6411
* 2910 5
s 6413
* 6414 6408
= 6412 6415
all 6416
spec 411 2555 840
spec 6417 112 6418
spec 6406 5 6419
refl 6397
law 6421
subst 6398 6397 6393 6420 6422
= 1 127
imp 6424 89
* 4303 6348
= 4333 6426
imp 6427 89
all 6428
imp 6429 89
* 2910 364
s 6431
= 6387 6432
imp 6433 89
all 6434
imp 6435 89
* 6432 5
= 6387 6437
imp 6438 89
all 6439
imp 6440 89
imp 6436 6441
= 4253 17
imp 6443 89
all 6444
imp 6445 89
= 4253 69
imp 6447 89
all 6448
imp 6449 89
imp 6446 6450
all 6451
* 193 512
s 6453
spec 249 6454 840
spec 6452 3998 6455
spec 6442 6392 6456
= 6362 6432
imp 6458 89
all 6459
imp 6460 89
imp 4330 6461
spec 6462 1 840
spec 209 127 3883
spec 252 1 840
spec 251 127 6465
mp 6346 6466 840
mp 1848 6464 6467
mp 6425 6468 840
mp 730 6463 6469
mp 4337 6457 6470
mp 6430 840 6471
intro 6472
* 2910 112
s 6474
* 6432 6475
= 6362 6476
imp 6477 89
all 6478
imp 6479 89
subst 3358 1 127 840 3474
* 1615 690
s 6482
* 6483 1
= 6484 5
imp 6485 89
all 6486
imp 6487 89
* 6392 3998
= 1 6426
* 4303 1
* 1 4303
= 6491 6492
spec 66 3998 840
spec 6493 6392 6494
refl 6393
law 6496
subst 6490 6393 6489 6495 6497
* 563 519
s 6499
* 6500 1
= 6501 6348
imp 6502 89
all 6503
imp 6504 89
= 6484 6475
imp 6506 89
all 6507
imp 6508 89
* 6475 5
= 6484 6510
imp 6511 89
all 6512
imp 6513 89
imp 6509 6514
* 1629 921
s 6516
* 6517 1
= 6518 17
imp 6519 89
all 6520
imp 6521 89
= 6518 69
imp 6523 89
all 6524
imp 6525 89
imp 6522 6526
all 6527
* 561 512
s 6529
spec 249 6530 840
spec 6528 6392 6531
spec 6515 3998 6532
* 6530 17
= 6534 6392
spec 6503 17 840
mp 6535 6536 840
intro 6537
mp 6505 6533 6538
subst 6488 6489 6393 6498 6539
subst 6480 127 1 6481 6540
mp 6430 840 6541
intro 6542
mp 6425 6473 6543
intro 6544
dne 6545
subst 6391 6393 6397 6423 6546
intro 6547
gen 6548
mp 6383 6386 6549
intro 6550
mp 6373 840 6551
intro 6552
gen 6553
mp 6266 840 6554
intro 6555
dne 6556
mp 6357 840 6557
intro 6558
gen 6559
mp 6269 6342 6560
intro 6561
dne 6562
mp 6262 840 6563
intro 6564
gen 6565
mp 6181 6247 6566
intro 6567
dne 6568
intro 6569
intro 6570
gen 6571
mp 6196 6243 6572
mp 6184 6188 6573
intro 6574
intro 6575
gen 6576
gen 6577
mp 443 6177 6578
intro 6579
s 148
* 17 6581
+ 6582 5
* 112 6583
s 6584
= 6585 1
* 17 17
* 5 6587
* 1 6588
+ 1215 5248
+ 6589 6590
+ 51 6591
s 348
* 6593 6581
= 1 6594
= 6594 1
+ 51 5248
+ 51 1215
* 6597 6598
+ 51 5226
+ 51 5224
* 6600 6601
= 6602 1
+ 6589 5248
+ 6598 6604
* 5 5229
+ 6606 5226
+ 6601 6607
= 6608 1
+ 1215 6604
+ 51 6610
+ 5224 6607
+ 51 6612
= 6613 216
+ 6606 1
+ 5224 6615
+ 5224 1
+ 6606 6617
= 6616 6618
+ 5249 8
+ 5249 1
+ 5 6621
= 6620 6622
all 6623
spec 34 1215 840
spec 6624 6589 6625
spec 6619 5248 6626
refl 6611
law 6628
subst 6614 6610 6591 6627 6629
+ 6601 1
+ 51 6617
= 6631 6632
+ 1206 1
= 6634 6082
all 6635
spec 23 51 840
spec 6636 1215 6637
spec 6633 6604 6638
subst 6609 6611 6592 6630 6639
* 51 6598
* 5248 6598
+ 6641 6642
* 51 6601
* 5226 6601
+ 6644 6645
= 6646 1
+ 6598 6642
+ 6601 6645
= 6649 6631
= 6645 1
+ 5248 6589
+ 5226 1
+ 1 5226
= 6653 6654
spec 15 5248 840
spec 6655 6589 6656
* 5248 1215
+ 5545 6658
* 5226 51
* 5226 5224
+ 6660 6661
= 6662 1
+ 5248 6658
+ 5226 6661
= 6665 6653
= 6661 1
* 1 6587
* 5 6668
* 5 5228
* 17 6670
= 6671 1
* 64 6587
spec 5554 6587 5555
* 59 6587
* 69 5228
* 1 5228
= 6676 6677
= 70 1215
spec 66 5 840
spec 6679 1 6680
refl 6675
law 6682
subst 6678 59 64 6681 6683
= 1 6676
* 148 1
* 112 59
= 6686 6687
all 6688
spec 86 5 840
spec 6689 1 6690
spec 84 6587 6691
subst 6685 6675 6669 6692 6683
subst 6672 6675 6673 6684 6693
subst 6672 6673 6589 6674 6694
* 17 1215
* 5 6696
* 112 5224
* 17 6698
= 6699 70
= 6698 1
* 1215 17
* 5224 1
* 5 238
= 6703 6704
spec 85 17 5095
spec 6705 17 6706
* 70 17
* 148 112
= 6709 1701
= 238 1701
spec 66 17 840
spec 6711 1 6712
refl 6708
law 6714
subst 6710 70 1215 6713 6715
= 1 6709
spec 5484 1 5485
spec 6688 17 6718
subst 6717 6708 6696 6719 6715
subst 6701 6708 6702 6716 6720
subst 6701 6702 6668 6707 6721
refl 6697
law 6723
subst 6700 6696 6668 6722 6724
* 17 238
= 5572 6726
spec 6689 17 6690
spec 6727 1215 6728
subst 6667 6697 6669 6725 6729
subst 6667 6669 6589 6695 6730
refl 6664
law 6732
subst 6666 6658 6589 6731 6733
+ 1 6661
= 6662 6735
spec 53 5248 840
refl 6659
law 6738
subst 6736 5545 5248 6737 6739
subst 6663 6664 6652 6734 6740
* 5226 216
+ 6660 5572
= 6742 6743
* 5251 8
* 5251 5
+ 6746 5478
= 6745 6747
all 6748
spec 74 5248 840
spec 6749 51 6750
spec 6744 1215 6751
subst 6651 6659 6652 6741 6752
subst 6651 6652 6604 6657 6753
refl 6648
law 6755
subst 6650 6642 6604 6754 6756
+ 1 6645
= 6646 6758
= 6644 1
* 51 51
* 51 1215
+ 6761 6762
* 51 5224
+ 6761 6764
= 6765 1
+ 51 6762
+ 51 6764
= 6768 216
spec 56 1215 840
refl 6767
law 6771
subst 6769 6762 1215 6770 6772
+ 1 6764
= 6765 6774
spec 56 51 840
refl 6763
law 6777
subst 6775 6761 51 6776 6778
subst 6766 6767 6598 6773 6779
* 51 216
+ 6761 55
= 6781 6782
spec 6051 51 6052
spec 6783 1215 6784
subst 6760 6763 6598 6780 6785
refl 6643
law 6787
subst 6759 6641 6598 6786 6788
subst 6647 6648 6605 6757 6789
* 6600 1
+ 55 5572
= 6791 6792
spec 1210 5248 1211
spec 6793 6598 6794
subst 6603 6643 6605 6790 6795
subst 6603 6605 6592 6640 6796
* 6597 402
* 6600 6581
= 6799 6791
= 6581 1
+ 1215 51
+ 1 5224
= 6617 6803
spec 15 1215 840
spec 6804 51 6805
s 1215
+ 5224 51
= 1 6808
= 6808 1
+ 1215 0
s 6811
+ 5224 0
s 6813
= 6814 193
add0 1215
law 6816
refl 6812
law 6818
subst 6815 6811 1215 6817 6819
addS 1215 0
law 6821
subst 6810 6812 6807 6820 6822
refl 6802
law 6824
subst 6809 6802 6807 6823 6825
= 6581 193
refl 402
law 6828
subst 6827 70 1215 6713 6829
subst 6801 6807 6802 6826 6830
subst 6801 6802 6598 6806 6831
refl 6798
law 6833
subst 6800 402 6598 6832 6834
* 1 6581
= 6594 6836
= 6593 1
+ 5248 51
spec 6655 51 6656
s 5248
+ 5226 51
= 1 6842
= 6842 1
+ 5248 0
s 6845
+ 5226 0
s 6847
= 6848 193
add0 5248
law 6850
refl 6846
law 6852
subst 6849 6845 5248 6851 6853
addS 5248 0
law 6855
subst 6844 6846 6841 6854 6856
refl 6839
law 6858
subst 6843 6839 6841 6857 6859
= 6593 193
spec 6711 5 6712
refl 407
law 6863
subst 6861 69 5248 6862 6864
subst 6838 6841 6839 6860 6865
subst 6838 6839 6597 6840 6866
refl 408
law 6868
subst 6837 407 6597 6867 6869
subst 6596 6798 6599 6835 6870
subst 6596 6599 6592 6797 6871
subst 6595 408 6592 6872 6869
+ 6591 51
+ 5224 5226
+ 6606 6875
+ 6876 51
= 6877 1
+ 51 6590
+ 6589 6879
+ 6606 216
+ 51 6615
= 6881 6882
* 17 5254
+ 6884 8
+ 6884 1
+ 5 6886
= 6885 6887
all 6888
spec 34 6589 840
spec 6889 51 6890
spec 6883 6590 6891
+ 6590 51
+ 6589 6893
+ 6875 51
+ 6606 6895
= 6896 6615
= 6895 1
+ 1215 6597
+ 5224 216
= 6900 6632
spec 6624 51 6625
spec 6901 5248 6902
+ 1215 6839
+ 5224 6842
= 6905 6617
refl 6904
law 6907
subst 6906 6839 6597 6840 6908
+ 6875 1
+ 5224 6653
= 6910 6911
+ 5249 5
+ 6913 1
= 6914 6620
all 6915
spec 23 1215 840
spec 6916 5248 6917
spec 6912 51 6918
subst 6898 6904 6899 6909 6919
subst 6898 6899 6879 6903 6920
refl 6894
law 6922
subst 6897 6893 6879 6921 6923
+ 6876 1
+ 6606 6910
= 6925 6926
+ 6884 5
+ 6928 1
= 6929 6885
all 6930
spec 23 6589 840
spec 6931 6590 6932
spec 6927 51 6933
subst 6878 6894 6880 6924 6934
subst 6878 6880 6592 6892 6935
s 6591
= 1 6877
+ 6591 0
s 6939
+ 6876 0
s 6941
= 6942 193
add0 6591
law 6944
refl 6940
law 6946
subst 6943 6939 6591 6945 6947
addS 6591 0
law 6949
subst 6878 6940 6937 6948 6950
refl 6874
law 6952
subst 6938 6874 6937 6951 6953
= 6585 193
= 6584 1
* 1 5248
+ 6957 5
+ 1 6958
* 17 6959
* 5 5226
+ 6961 17
+ 5 6962
* 112 6963
= 6964 1
* 17 6958
+ 70 6966
* 112 6962
+ 148 6968
= 6969 1
+ 1215 6966
+ 5224 6968
= 6972 6617
= 6968 1
* 17 6957
+ 6975 69
* 112 6961
+ 6977 348
= 6978 1
+ 6589 69
+ 6606 348
= 6981 6615
refl 6980
law 6983
subst 6982 69 5248 6862 6984
+ 1 348
= 6978 6986
= 6977 1
* 17 5248
* 1 6989
* 5 5940
= 6991 59
= 5940 1
* 5248 17
spec 6727 17 6728
* 69 17
= 5946 1701
refl 6996
law 6998
subst 6997 69 5248 6862 6999
= 1 5946
* 348 1
* 112 70
= 7002 7003
spec 5484 5 5485
spec 7004 17 7005
subst 7001 6996 6989 7006 6999
subst 6993 6996 6994 7000 7007
subst 6993 6994 6588 6995 7008
refl 6990
law 7010
subst 6992 6989 6588 7009 7011
* 1215 5248
spec 6705 5248 6706
* 70 5248
* 148 5226
= 7016 5227
refl 7015
law 7018
subst 7017 70 1215 6713 7019
= 1 7016
spec 6688 5248 6718
subst 7021 7015 6975 7022 7019
subst 6988 7015 7013 7020 7023
subst 6988 7013 6990 7014 7024
subst 6988 6990 6589 7012 7025
refl 6976
law 7027
subst 6987 6975 6589 7026 7028
subst 6979 6980 6604 6985 7029
+ 6961 1
* 112 7031
+ 6977 238
= 7032 7033
spec 5451 6957 5452
spec 7034 5 7035
subst 6974 6976 6604 7030 7036
refl 6971
law 7038
subst 6973 6966 6604 7037 7039
+ 1 6968
= 6969 7041
refl 6967
law 7043
subst 7042 70 1215 6713 7044
subst 6970 6971 6610 7040 7045
spec 5451 1 5452
spec 4608 6958 7047
subst 6965 6967 6610 7046 7048
subst 6965 6610 6591 6627 7049
= 6584 238
= 6583 1
+ 6958 1
+ 6962 5
= 7054 1
+ 6957 13
+ 6961 8
+ 5 7031
= 7057 7058
* 17 5251
+ 7060 8
+ 7060 1
+ 5 7062
= 7061 7063
all 7064
spec 34 6957 840
spec 7065 1 7066
spec 7059 5 7067
+ 6957 8
+ 6961 18
= 7070 7031
refl 7069
law 7072
subst 7071 8 13 4802 7073
+ 6962 1
+ 6961 25
= 7075 7076
+ 7060 5
+ 7078 1
= 7079 7061
all 7080
spec 23 6957 840
spec 7081 5 7082
spec 7077 1 7083
subst 7055 7069 7056 7074 7084
subst 7055 7056 6959 7068 7085
= 6583 13
= 6582 1
* 5 6598
* 17 6601
= 7090 1
+ 5 6957
spec 3909 6957 3910
* 5 1215
+ 4592 7094
* 17 5224
+ 4595 7096
= 7097 1
+ 5 7094
+ 17 7096
= 7100 25
= 7096 1
* 64 17
spec 5554 17 5555
* 59 17
* 69 112
= 7106 1701
refl 7105
law 7108
subst 7107 59 64 6681 7109
= 1 7106
spec 84 17 6691
subst 7111 7105 7094 7112 7109
subst 7102 7105 7103 7110 7113
subst 7102 7103 6957 7104 7114
refl 7099
law 7116
subst 7101 7094 6957 7115 7117
+ 1 7096
= 7097 7119
refl 7095
law 7121
subst 7120 4592 5 4618 7122
subst 7098 7099 7092 7118 7123
spec 4625 1215 4626
subst 7091 7095 7092 7124 7125
subst 7091 7092 6958 7093 7126
= 6582 70
refl 403
law 7129
subst 7128 402 6598 6832 7130
subst 7088 7089 6958 7127 7131
refl 404
law 7133
subst 7087 403 6958 7132 7134
subst 7052 7053 6959 7086 7135
refl 405
law 7137
subst 7051 404 6959 7136 7138
subst 6956 6960 6591 7050 7139
refl 406
law 7141
subst 6955 405 6591 7140 7142
subst 6586 6937 6874 6954 7143
subst 6586 6874 6592 6936 7144
subst 6586 6592 408 6873 7145
gen 7146
gen 7147
gen 7148
mp 412 6580 7149
intro 7150
* 2224 5
* 6530 1
s 7153
= 7152 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
= 58 364
imp 7162 89
all 7163
spec 2552 193 840
spec 220 1 840
mp 220 7165 7166
= 113 127
imp 7168 89
all 7169
imp 7170 89
imp 635 186
imp 2373 7172
spec 6228 17 6229
spec 7173 112 7174
+ 193 5
= 7176 17
spec 421 5 840
+ 6 17
= 7179 1
+ 51 13
+ 168 5
= 1 7182
= 7182 1
+ 51 17
+ 7185 5
= 7186 1
+ 51 18
= 7188 216
refl 6082
law 7190
subst 7189 8 13 4802 7191
+ 7185 1
+ 51 25
= 7193 7194
spec 6636 5 6637
spec 7195 1 7196
subst 7187 6082 7181 7192 7197
= 7182 13
= 168 1
+ 5 51
spec 3909 51 3910
+ 17 51
= 1 7203
= 7203 1
+ 5 0
s 7206
+ 17 0
s 7208
= 7209 193
add0 5
law 7211
refl 7207
law 7213
subst 7210 7206 5 7212 7214
addS 5 0
law 7216
subst 7205 7207 6 7215 7217
refl 7201
law 7219
subst 7204 7201 6 7218 7220
subst 7200 7201 1206 7202 7221
refl 7
law 7223
subst 7199 6 1206 7222 7224
subst 7184 6634 7181 7198 7225
subst 7183 7 7181 7226 7224
+ 216 5
spec 6636 1 6637
spec 6635 5 7229
= 7179 42
= 6 1
+ 1 51
spec 15 1 840
spec 14 51 7234
= 1 7201
= 7201 1
s 1241
= 7207 193
add0 1
law 7240
refl 7238
law 7242
subst 7239 1241 1 7241 7243
addS 1 0
law 7245
subst 7237 7238 193 7244 7246
refl 7233
law 7248
subst 7236 7233 193 7247 7249
subst 7232 7233 216 7235 7250
refl 7176
law 7252
subst 7231 193 216 7251 7253
subst 7180 7228 7181 7230 7254
subst 7180 7181 7 7227 7255
subst 7180 7 17 840 7256
mp 7177 7178 7257
intro 7258
mp 423 7175 7259
mp 7171 7260 840
mp 3931 7167 7261
* 2718 5
s 6501
= 7263 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
* 2224 1
* 2223 2223
* 2223 7273
s 7274
= 7272 7275
imp 7276 89
all 7277
= 216 2223
imp 7279 89
all 7280
imp 7281 89
spec 346 380 840
= 216 568
imp 7284 89
all 7285
imp 7286 89
imp 229 7287
imp 1462 7288
spec 236 168 840
spec 7289 364 7290
mp 1458 7291 4128
mp 2599 7292 840
mp 7282 7283 7293
* 563 690
s 7295
* 7296 5
s 6484
= 7297 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
* 561 17
* 561 2717
* 7306 7307
+ 7308 5
* 2718 7309
= 7310 7264
imp 7311 89
all 7312
imp 7313 89
* 283 2223
* 1566 7315
+ 7316 1
spec 7303 7317 840
* 2224 7317
* 6530 7316
s 7320
= 7319 7321
spec 7312 7316 840
= 7310 1
* 2224 7316
+ 7325 7272
* 2718 7308
+ 7327 7263
= 7328 1
+ 7325 7275
* 2717 2717
* 2717 7331
s 7332
+ 7327 7333
= 7334 1
* 513 7316
s 7336
+ 7325 7337
* 2607 7308
s 7339
+ 7327 7340
= 7341 1
+ 2224 513
* 7343 7316
s 7344
+ 2718 2607
* 7346 7308
s 7347
* 1 7308
s 7349
= 7348 7350
= 1 6500
= 6500 1
+ 283 168
* 7354 512
s 7355
+ 561 283
* 7357 519
s 7358
= 7359 1
+ 2223 513
s 7361
= 1 7346
+ 2718 1
+ 2717 1
s 7365
= 7364 7366
spec 11 2223 840
spec 7367 513 7368
refl 7343
law 7370
subst 7363 7343 7362 7369 7371
= 7359 193
* 7357 1
+ 571 288
= 7374 7375
+ 563 5
* 7377 1
+ 3354 59
= 7378 7379
all 7380
spec 80 283 840
spec 7381 168 7382
spec 7376 512 7383
refl 7356
law 7385
subst 7373 7355 7361 7384 7386
subst 7360 7362 7343 7372 7387
* 1 519
s 7389
= 6500 7390
+ 283 17
s 7392
= 1 7357
addS 283 17
law 7395
refl 7354
law 7397
subst 7394 7354 7393 7396 7398
= 563 193
+ 561 112
= 1 7401
refl 7392
law 7403
subst 7402 7392 127 840 7404
refl 561
law 7406
subst 7400 127 7392 7405 7407
subst 4765 7393 7354 7399 7408
refl 6530
law 7410
subst 7391 561 7354 7409 7411
subst 7353 7356 7343 7388 7412
subst 7352 6530 7343 7413 7411
refl 7345
law 7415
subst 7351 7343 6530 7414 7416
+ 7325 7336
s 7418
+ 7327 7339
s 7420
= 7421 193
= 1 7347
* 7346 1
* 2718 1
* 2607 1
+ 7425 7426
= 7424 7427
+ 7296 5
* 7429 1
* 7296 1
+ 7431 59
= 7430 7432
all 7433
spec 80 2224 840
spec 7434 513 7435
spec 7428 7316 7436
refl 7344
law 7438
subst 7423 7344 7418 7437 7439
refl 7419
law 7441
subst 7422 7418 7344 7440 7442
addS 7325 7336
law 7444
subst 7342 7419 7345 7443 7445
subst 7342 7345 7321 7417 7446
+ 7327 193
= 7334 7448
= 1 7339
= 7339 1
* 168 1566
* 512 7315
* 7452 7453
* 519 7307
* 1 7455
= 7456 7332
* 283 7306
= 1 7458
= 7458 1
* 283 1552
* 283 17
* 561 7462
= 7463 571
refl 7461
law 7465
subst 7464 1552 512 840 7466
+ 6961 5224
+ 5248 7468
+ 5 7469
= 1 7463
= 7463 1
+ 5 5248
* 5393 7473
* 4741 5231
= 7475 1
+ 7473 7468
+ 5231 1
+ 17 6653
= 7478 7479
spec 4498 5248 4499
spec 7480 7468 7481
* 51 7473
* 112 7473
+ 7483 7484
* 51 5231
* 127 5231
+ 7486 7487
= 7488 1
+ 7473 7484
+ 5231 7487
= 7491 7478
= 7487 1
+ 5224 6961
+ 1 5249
= 6621 7495
spec 15 5224 840
spec 7496 6961 7497
* 112 5248
+ 148 7499
* 127 5226
+ 146 7501
= 7502 1
+ 5224 7499
+ 5249 7501
= 7505 6621
= 7501 1
* 5 348
* 17 721
= 7509 70
refl 7508
law 7511
subst 7510 348 5226 5646 7512
* 5224 17
* 5249 1
* 17 5098
= 7515 7516
spec 6689 112 6690
spec 7517 17 7518
* 148 17
* 146 112
= 7521 1701
refl 7520
law 7523
subst 7522 148 5224 5981 7524
= 1 7521
* 146 1
* 127 70
= 7527 7528
spec 5956 5 5957
spec 7529 17 7530
subst 7526 7520 7499 7531 7524
subst 7507 7520 7514 7525 7532
subst 7507 7514 7508 7519 7533
subst 7507 7508 6961 7513 7534
refl 7504
law 7536
subst 7506 7499 6961 7535 7537
+ 1 7501
= 7502 7539
refl 7500
law 7541
subst 7540 148 5224 5981 7542
subst 7503 7504 7494 7538 7543
* 127 25
+ 146 5098
= 7545 7546
* 364 8
+ 5100 4756
= 7548 7549
all 7550
spec 74 112 840
spec 7551 5 7552
spec 7547 5248 7553
subst 7493 7500 7494 7544 7554
subst 7493 7494 7468 7498 7555
refl 7490
law 7557
subst 7492 7484 7468 7556 7558
+ 1 7487
= 7488 7560
= 7486 1
* 51 5248
+ 1185 7563
+ 1187 6027
= 7565 1
+ 5 7563
+ 17 6027
= 7568 25
spec 56 5248 840
refl 7567
law 7571
subst 7569 7563 5248 7570 7572
+ 1 6027
= 7565 7574
refl 7564
law 7576
subst 7575 1185 5 1193 7577
subst 7566 7567 7473 7573 7578
spec 6047 5248 6053
subst 7562 7564 7473 7579 7580
refl 7485
law 7582
subst 7561 7483 7473 7581 7583
subst 7489 7490 7477 7559 7584
spec 6148 7473 6149
subst 7476 7485 7477 7585 7586
subst 7476 7477 7470 7482 7587
* 5393 1552
* 4741 7462
= 7590 6146
= 7462 1
* 7185 5
* 5393 17
= 7594 1
+ 1185 69
+ 1187 348
= 7597 1
+ 5 69
+ 17 348
= 7600 25
refl 7599
law 7602
subst 7601 69 5248 6862 7603
= 7597 6986
refl 7596
law 7606
subst 7605 1185 5 1193 7607
subst 7598 7599 7473 7604 7608
= 6127 6130
spec 1210 17 1211
spec 7610 5 7611
subst 7595 7596 7473 7609 7612
= 7462 1215
= 283 1
spec 2154 51 2155
= 1 5600
= 5600 1
= 5605 193
add0 17
law 7620
refl 7209
law 7622
subst 7619 7208 17 7621 7623
addS 17 0
law 7625
subst 7618 7209 168 7624 7626
refl 7203
law 7628
subst 7617 7203 168 7627 7629
subst 7615 7203 7185 7616 7630
refl 1552
law 7632
subst 7614 168 7185 7631 7633
subst 7592 7593 7473 7613 7634
refl 7589
law 7636
subst 7591 1552 7473 7635 7637
* 1 7462
= 7463 7639
subst 7640 283 5393 5618 7466
subst 7472 7589 7474 7638 7641
subst 7472 7474 7470 7588 7642
subst 7471 7461 7470 7643 7466
+ 5 5224
* 7185 7645
+ 17 5249
* 5393 7647
= 7648 1
+ 5248 6961
+ 7645 7650
+ 5226 7060
+ 7647 7652
= 7653 1
+ 5224 7650
+ 5 7655
+ 5249 7652
+ 17 7657
= 7658 25
= 7657 1
+ 5248 7494
+ 5249 7060
+ 5226 7662
= 7663 6653
refl 7661
law 7665
subst 7664 7494 7468 7498 7666
+ 5249 6653
+ 5226 6621
= 7668 7669
+ 5364 8
+ 5364 1
+ 5 7672
= 7671 7673
all 7674
spec 34 5224 840
spec 7675 5248 7676
spec 7670 6961 7677
subst 7660 7661 7469 7667 7678
refl 7656
law 7680
subst 7659 7655 7469 7679 7681
+ 7647 1
+ 17 6621
= 7683 7684
spec 4498 5224 4499
spec 7685 7650 7686
subst 7654 7656 7470 7682 7687
* 51 7645
* 17 7645
+ 7689 7690
* 51 7647
* 112 7647
+ 7692 7693
= 7694 1
+ 7645 7690
+ 7647 7693
= 7697 7683
= 7693 1
+ 69 7096
* 112 5249
+ 348 7701
= 7702 1
+ 5248 7096
+ 5226 7701
= 7705 6653
= 7701 1
* 5248 112
spec 6727 112 6728
* 348 127
= 7710 5090
refl 7106
law 7712
subst 7711 69 5248 6862 7713
= 1 7710
spec 7004 112 7005
subst 7715 7106 7096 7716 7713
subst 7707 7106 7708 7714 7717
subst 7707 7708 6961 7709 7718
refl 7704
law 7720
subst 7706 7096 6961 7719 7721
+ 1 7701
= 7702 7723
refl 7700
law 7725
subst 7724 69 5248 6862 7726
subst 7703 7704 7650 7722 7727
* 112 25
+ 348 238
= 7729 7730
spec 5451 5 5452
spec 7731 5224 7732
subst 7699 7700 7650 7728 7733
refl 7696
law 7735
subst 7698 7690 7650 7734 7736
+ 1 7693
= 7694 7738
= 7692 1
+ 1185 6764
* 51 5249
+ 1187 7742
= 7743 1
+ 5 6764
+ 17 7742
= 7746 25
spec 56 5224 840
refl 7745
law 7749
subst 7747 6764 5224 7748 7750
+ 1 7742
= 7743 7752
refl 7741
law 7754
subst 7753 1185 5 1193 7755
subst 7744 7745 7645 7751 7756
spec 6047 5224 6053
subst 7740 7741 7645 7757 7758
refl 7691
law 7760
subst 7739 7689 7645 7759 7761
subst 7695 7696 7651 7737 7762
spec 7610 7645 7611
subst 7649 7691 7651 7763 7764
subst 7649 7651 7470 7688 7765
* 7185 1566
* 5393 7306
= 7768 6127
= 7306 1
* 5393 5
* 4741 17
= 7772 1
+ 1185 148
+ 1187 146
= 7775 1
+ 5 148
+ 17 146
= 7778 25
refl 7777
law 7780
subst 7779 148 5224 5981 7781
+ 1 146
= 7775 7783
refl 7774
law 7785
subst 7784 1185 5 1193 7786
subst 7776 7777 7645 7782 7787
spec 6148 5 6149
subst 7773 7774 7645 7788 7789
= 7306 1215
refl 1566
law 7792
subst 7791 283 5393 5618 7793
subst 7770 7771 7645 7790 7794
refl 7767
law 7796
subst 7769 1566 7645 7795 7797
* 1 7306
= 7458 7799
refl 7452
law 7801
subst 7800 168 7185 7631 7802
subst 7460 7767 7646 7798 7803
subst 7460 7646 7470 7766 7804
subst 7460 7470 7461 7644 7805
subst 7460 7461 2223 7467 7806
subst 7459 7452 2223 7807 7802
* 2717 1
= 7809 7332
= 1 7455
= 7455 1
* 512 283
* 7813 2223
* 519 561
* 7815 2717
* 1 2717
= 7816 7817
* 519 1
= 7819 7389
spec 66 512 840
spec 7820 283 7821
refl 7814
law 7823
subst 7818 7813 2223 7822 7824
= 1 7816
* 7815 1
* 519 571
= 7827 7828
* 690 5
* 7830 1
* 690 59
= 7831 7832
all 7833
spec 86 512 840
spec 7834 283 7835
spec 7829 2223 7836
subst 7826 7814 7453 7837 7824
subst 7812 7814 7273 7825 7838
refl 7453
law 7840
subst 7811 7453 7273 7839 7841
refl 7274
law 7843
subst 7810 7273 7453 7842 7844
subst 7457 2223 7452 7808 7845
* 7306 1
* 2607 7847
* 7458 7819
= 7848 7849
* 4210 59
* 690 1
* 568 7852
= 7851 7853
all 7854
* 3350 59
* 1788 70
= 7856 7857
all 7858
all 7859
spec 354 168 840
spec 7860 512 7861
spec 7855 1566 7862
spec 7850 7315 7863
subst 7451 7454 7274 7846 7864
refl 7336
law 7866
subst 7450 7336 7274 7865 7867
refl 7330
law 7869
subst 7449 7274 7336 7868 7870
subst 7335 7338 7321 7447 7871
+ 7327 1
= 7328 7873
refl 7326
law 7875
subst 7874 7272 7275 840 7876
subst 7329 7330 7321 7872 7877
+ 7308 1
* 2718 7879
+ 7327 7425
= 7880 7881
* 7296 8
+ 7297 7431
= 7883 7884
all 7885
spec 74 2224 840
spec 7886 7316 7887
spec 7882 1 7888
subst 7324 7326 7321 7878 7889
mp 7322 7323 7890
intro 7891
mp 7314 7318 7892
intro 7893
mp 7305 840 7894
intro 7895
gen 7896
mp 7278 7294 7897
intro 7898
dne 7899
mp 7271 840 7900
intro 7901
gen 7902
mp 7164 7262 7903
intro 7904
dne 7905
mp 7161 840 7906
intro 7907
gen 7908
mp 378 840 7909
intro 7910
dne 7911
intro 7912
intro 7913
intro 7914
intro 7915
gen 7916
gen 7917
gen 7918
gen 7919
mp 401 7151 7920
intro 7921
* 721 69
= 7923 1
* 112 83
* 112 69
* 127 7926
= 7927 1
* 112 5553
* 146 148
= 1 7930
spec 7529 70 7530
refl 350
law 7933
subst 7931 350 7929 7932 7934
= 7927 5098
= 7926 1
* 17 148
= 1 7938
= 7938 1
= 7938 70
refl 5553
law 7942
subst 7941 70 1215 6713 7943
subst 7940 7094 6957 7115 7944
subst 7939 5553 6957 7945 7943
* 17 64
= 7499 1
* 1 69
= 7508 59
refl 7949
law 7951
subst 7950 69 5248 6862 7952
* 1215 5
spec 6705 5 6706
* 70 5
= 7520 1215
refl 7956
law 7958
subst 7957 70 1215 6713 7959
= 1 7520
spec 6688 5 6718
subst 7961 7956 7947 7962 7959
subst 7948 7956 7954 7960 7963
subst 7948 7954 7949 7955 7964
subst 7948 7949 6957 7953 7965
= 7926 238
refl 83
law 7968
subst 7967 59 64 6681 7969
subst 7937 7947 6957 7966 7970
subst 7937 6957 5553 7946 7971
refl 7925
law 7973
subst 7936 83 5553 7972 7974
subst 7928 7929 350 7935 7975
spec 5955 59 5958
subst 7924 7925 350 7976 7977
gen 7978
gen 7979
gen 7980
gen 7981
mp 355 7922 7982
intro 7983
spec 337 1 840
mp 229 7985 840
* 17 6587
s 7987
= 1555 7988
imp 7989 89
all 7990
imp 7991 89
s 59
* 6 7993
= 7994 341
spec 7990 7993 840
s 64
* 193 7997
* 1 1
* 1 7999
s 8000
= 7998 8001
subst 2890 5 193 840 2892
s 6
* 6 5
s 8005
* 8004 8006
= 8007 1
+ 7999 8000
+ 7999 8009
+ 7999 8010
+ 1 8011
+ 1 8012
+ 1 8013
+ 51 8014
+ 51 8015
* 193 193
* 193 8017
s 8018
* 6 6
* 6 8020
s 8021
= 1 8022
= 8022 1
+ 8015 51
+ 339 340
+ 339 8026
+ 339 8027
+ 5 8028
+ 5 8029
+ 5 8030
+ 51 8031
+ 8032 51
= 8033 1
+ 8014 51
+ 51 8035
+ 8031 51
+ 51 8037
= 8038 216
= 8037 1
+ 51 8013
+ 1 8041
spec 6083 8013 6085
+ 8013 51
+ 1 8044
+ 8030 51
+ 5 8046
= 8047 8
= 8046 1
+ 51 8012
+ 1 8050
spec 6083 8012 6085
+ 8012 51
+ 1 8053
+ 8029 51
+ 5 8055
= 8056 8
= 8055 1
+ 51 8011
+ 1 8059
spec 6083 8011 6085
+ 8011 51
+ 1 8062
+ 8028 51
+ 5 8064
= 8065 8
= 8064 1
+ 51 8010
+ 7999 8068
+ 339 216
+ 339 1
+ 51 8071
= 8070 8072
+ 6587 8
+ 6587 1
+ 5 8075
= 8074 8076
all 8077
spec 34 7999 840
spec 8078 51 8079
spec 8073 8010 8080
+ 8010 51
+ 7999 8082
+ 8027 51
+ 339 8084
= 8085 8071
= 8084 1
+ 51 8009
+ 7999 8088
spec 8073 8009 8080
+ 8009 51
+ 7999 8091
+ 8026 51
+ 339 8093
= 8094 8071
= 8093 1
+ 51 8000
+ 7999 8097
spec 8073 8000 8080
+ 8000 51
+ 7999 8100
+ 340 51
+ 339 8102
= 8103 8071
+ 340 1
+ 1 340
= 8105 8106
spec 15 8000 840
spec 8107 51 8108
refl 8101
law 8110
subst 8104 8100 8097 8109 8111
+ 8026 1
+ 339 8105
= 8113 8114
+ 6587 5
+ 8116 1
= 8117 8074
all 8118
spec 23 7999 840
spec 8119 8000 8120
spec 8115 51 8121
subst 8096 8101 8098 8112 8122
subst 8096 8098 8088 8099 8123
refl 8092
law 8125
subst 8095 8091 8088 8124 8126
+ 8027 1
+ 339 8113
= 8128 8129
spec 8119 8009 8120
spec 8130 51 8131
subst 8087 8092 8089 8127 8132
subst 8087 8089 8068 8090 8133
refl 8083
law 8135
subst 8086 8082 8068 8134 8136
+ 8028 1
+ 339 8128
= 8138 8139
spec 8119 8010 8120
spec 8140 51 8141
subst 8067 8083 8069 8137 8142
subst 8067 8069 8059 8081 8143
refl 8063
law 8145
subst 8066 8062 8059 8144 8146
+ 8029 1
+ 5 8138
= 8148 8149
spec 22 8011 4541
spec 8150 51 8151
subst 8058 8063 8060 8147 8152
subst 8058 8060 8050 8061 8153
refl 8054
law 8155
subst 8057 8053 8050 8154 8156
+ 8030 1
+ 5 8148
= 8158 8159
spec 22 8012 4541
spec 8160 51 8161
subst 8049 8054 8051 8157 8162
subst 8049 8051 8041 8052 8163
refl 8045
law 8165
subst 8048 8044 8041 8164 8166
+ 8031 1
+ 5 8158
= 8168 8169
spec 22 8013 4541
spec 8170 51 8171
subst 8040 8045 8042 8167 8172
subst 8040 8042 8015 8043 8173
refl 8036
law 8175
subst 8039 8035 8015 8174 8176
+ 8032 1
+ 51 8168
= 8178 8179
spec 6636 8014 6637
spec 8180 51 8181
subst 8034 8036 8016 8177 8182
s 8015
= 1 8033
+ 8015 0
s 8186
+ 8032 0
s 8188
= 8189 193
add0 8015
law 8191
refl 8187
law 8193
subst 8190 8186 8015 8192 8194
addS 8015 0
law 8196
subst 8034 8187 8184 8195 8197
refl 8025
law 8199
subst 8185 8025 8184 8198 8200
= 8022 193
= 8021 1
+ 1 7999
+ 1 8204
+ 51 8205
* 216 8206
+ 5 339
+ 5 8208
+ 51 8209
* 1206 8210
= 8211 1
+ 1 8010
+ 8206 8213
+ 5 8027
+ 8210 8215
= 8216 1
+ 8205 8213
+ 51 8218
+ 8209 8215
+ 51 8220
= 8221 216
= 8220 1
+ 8204 8213
+ 1 8224
+ 8208 8215
+ 5 8226
= 8227 8
= 8226 1
+ 7999 8213
+ 1 8230
+ 339 8215
+ 5 8232
= 8233 8
+ 339 8
+ 5 8071
= 8235 8236
spec 8078 1 8079
spec 8237 8010 8238
refl 8231
law 8240
subst 8234 8230 8012 8239 8241
+ 8208 1
= 8243 8236
spec 22 7999 4541
spec 8244 8213 8245
subst 8229 8231 8013 8242 8246
refl 8225
law 8248
subst 8228 8224 8013 8247 8249
+ 8209 1
+ 5 8243
= 8251 8252
spec 22 8204 4541
spec 8253 8213 8254
subst 8223 8225 8014 8250 8255
refl 8219
law 8257
subst 8222 8218 8014 8256 8258
+ 8210 1
+ 51 8251
= 8260 8261
spec 6636 8205 6637
spec 8262 8213 8263
subst 8217 8219 8015 8259 8264
* 51 8206
* 1 8206
+ 8266 8267
* 51 8210
* 5 8210
+ 8269 8270
= 8271 1
+ 8206 8267
+ 8210 8270
= 8274 8260
= 8270 1
* 1 8205
+ 52 8277
* 5 8209
+ 4592 8279
= 8280 1
+ 1 8277
+ 5 8279
= 8283 8
= 8279 1
* 1 8204
+ 7999 8286
* 5 8208
+ 339 8288
= 8289 8071
* 5 8
+ 339 59
= 8291 8292
spec 73 1 4646
spec 8293 7999 8294
refl 8287
law 8296
subst 8290 8286 8009 8295 8297
spec 8293 8204 8294
subst 8285 8287 8010 8298 8299
refl 8282
law 8301
subst 8284 8277 8010 8300 8302
+ 1 8279
= 8280 8304
refl 8278
law 8306
subst 8305 52 1 4654 8307
subst 8281 8282 8213 8303 8308
spec 4661 8205 4662
subst 8276 8278 8213 8309 8310
refl 8273
law 8312
subst 8275 8267 8213 8311 8313
+ 1 8270
= 8271 8315
= 8269 1
* 51 8205
+ 6761 8318
* 51 8209
+ 6761 8320
= 8321 1
+ 51 8318
+ 51 8320
= 8324 216
= 8320 1
* 51 8204
+ 55 8327
* 51 8208
+ 1185 8329
= 8330 1
+ 1 8327
+ 5 8329
= 8333 8
= 8329 1
* 51 7999
+ 55 8336
* 51 339
+ 1185 8338
= 8339 1
+ 1 8336
+ 5 8338
= 8342 8
spec 56 7999 840
refl 8341
law 8345
subst 8343 8336 7999 8344 8346
+ 1 8338
= 8339 8348
refl 8337
law 8350
subst 8349 55 1 1408 8351
subst 8340 8341 8204 8347 8352
spec 6051 1 6052
spec 6050 7999 8354
subst 8335 8337 8204 8353 8355
refl 8332
law 8357
subst 8334 8327 8204 8356 8358
+ 1 8329
= 8330 8360
refl 8328
law 8362
subst 8361 55 1 1408 8363
subst 8331 8332 8205 8359 8364
spec 6050 8204 8354
subst 8326 8328 8205 8365 8366
refl 8323
law 8368
subst 8325 8318 8205 8367 8369
+ 1 8320
= 8321 8371
refl 8319
law 8373
subst 8372 6761 51 6776 8374
subst 8322 8323 8206 8370 8375
spec 6783 8205 6784
subst 8317 8319 8206 8376 8377
refl 8268
law 8379
subst 8316 8266 8206 8378 8380
subst 8272 8273 8214 8314 8381
spec 1210 1 1211
spec 1209 8206 8383
subst 8212 8268 8214 8382 8384
subst 8212 8214 8015 8265 8385
* 216 8017
* 1206 8020
= 8388 1207
= 8020 1
* 216 216
* 1206 1206
= 8392 1
+ 216 8204
spec 6635 8204 7229
* 1 216
+ 6781 8396
* 51 1206
* 5 1206
+ 8398 8399
= 8400 1
+ 216 8396
+ 1206 8399
= 8403 6634
= 8399 1
+ 52 7999
+ 4592 339
+ 1 339
= 8407 8408
refl 8406
law 8410
subst 8409 52 1 4654 8411
spec 4661 1 4662
subst 8405 8406 8204 8412 8413
refl 8402
law 8415
subst 8404 8396 8204 8414 8416
+ 1 8399
= 8400 8418
= 8398 1
+ 6761 1185
= 8421 1
+ 51 55
+ 51 1185
= 8424 216
refl 8423
law 8426
subst 8425 55 1 1408 8427
= 8421 1412
refl 6782
law 8430
subst 8429 6761 51 6776 8431
subst 8422 8423 216 8428 8432
spec 6783 1 6784
subst 8420 6782 216 8433 8434
refl 8397
law 8436
subst 8419 6781 216 8435 8437
subst 8401 8402 8394 8417 8438
spec 1209 216 8383
subst 8393 8397 8394 8439 8440
subst 8393 8394 8206 8395 8441
* 216 193
* 1206 6
= 8444 1207
refl 8443
law 8446
subst 8445 193 216 7251 8447
* 1 6
= 8020 8449
refl 8017
law 8451
subst 8450 193 216 7251 8452
subst 8390 8443 8391 8448 8453
subst 8390 8391 8206 8442 8454
refl 8387
law 8456
subst 8389 8017 8206 8455 8457
* 1 8020
= 8021 8459
refl 8018
law 8461
subst 8460 193 216 7251 8462
subst 8203 8387 8207 8458 8463
subst 8203 8207 8015 8386 8464
refl 8019
law 8466
subst 8202 8018 8015 8465 8467
subst 8024 8184 8025 8201 8468
subst 8024 8025 8016 8183 8469
subst 8023 8019 8016 8470 8467
+ 51 216
+ 51 8204
* 8472 8473
+ 51 1206
+ 51 8208
* 8475 8476
= 8477 1
+ 1 8213
+ 51 8479
+ 8473 8480
+ 5 8215
+ 51 8482
+ 8476 8483
= 8484 1
+ 8204 8480
+ 51 8486
+ 8208 8483
+ 51 8488
= 8489 216
= 8488 1
+ 7999 8480
+ 1 8492
+ 339 8483
+ 5 8494
= 8495 8
= 8494 1
+ 7999 8479
+ 51 8498
+ 339 8482
+ 51 8500
= 8501 216
= 8500 1
spec 8237 8213 8238
subst 8503 8231 8013 8242 8504
refl 8499
law 8506
subst 8502 8498 8013 8505 8507
spec 8073 8479 8080
subst 8497 8499 8041 8508 8509
refl 8493
law 8511
subst 8496 8492 8041 8510 8512
spec 8244 8480 8245
subst 8491 8493 8042 8513 8514
subst 8491 8042 8015 8043 8515
refl 8487
law 8517
subst 8490 8486 8015 8516 8518
+ 8476 1
+ 51 8243
= 8520 8521
spec 6636 8204 6637
spec 8522 8480 8523
subst 8485 8487 8016 8519 8524
* 51 8473
* 216 8473
+ 8526 8527
* 51 8476
* 1206 8476
+ 8529 8530
= 8531 1
+ 8473 8527
+ 8476 8530
= 8534 8520
= 8530 1
+ 1 8009
+ 8473 8537
+ 5 8026
+ 8476 8539
= 8540 1
+ 8204 8537
+ 51 8542
+ 8208 8539
+ 51 8544
= 8545 216
= 8544 1
+ 7999 8537
+ 1 8548
+ 339 8539
+ 5 8550
= 8551 8
spec 8237 8009 8238
refl 8549
law 8554
subst 8552 8548 8213 8553 8555
spec 8244 8537 8245
subst 8547 8549 8479 8556 8557
refl 8543
law 8559
subst 8546 8542 8479 8558 8560
spec 8522 8537 8523
subst 8541 8543 8480 8561 8562
* 1 8473
+ 8526 8564
* 5 8476
+ 8529 8566
= 8567 1
+ 8473 8564
+ 8476 8566
= 8570 8520
= 8566 1
+ 52 8286
+ 4592 8288
= 8574 1
+ 1 8286
+ 5 8288
= 8577 8
refl 8576
law 8579
subst 8578 8286 8009 8295 8580
+ 1 8288
= 8574 8582
refl 8573
law 8584
subst 8583 52 1 4654 8585
subst 8575 8576 8537 8581 8586
spec 4661 8204 4662
subst 8572 8573 8537 8587 8588
refl 8569
law 8590
subst 8571 8564 8537 8589 8591
+ 1 8566
= 8567 8593
= 8529 1
+ 6761 8327
+ 6761 8329
= 8597 1
+ 51 8327
+ 51 8329
= 8600 216
refl 8599
law 8602
subst 8601 8327 8204 8356 8603
= 8597 8360
refl 8596
law 8606
subst 8605 6761 51 6776 8607
subst 8598 8599 8473 8604 8608
spec 6783 8204 6784
subst 8595 8596 8473 8609 8610
refl 8565
law 8612
subst 8594 8526 8473 8611 8613
subst 8568 8569 8538 8592 8614
spec 1209 8473 8383
subst 8536 8565 8538 8615 8616
subst 8536 8538 8480 8563 8617
refl 8533
law 8619
subst 8535 8527 8480 8618 8620
+ 1 8530
= 8531 8622
refl 8528
law 8624
subst 8623 8526 8473 8611 8625
subst 8532 8533 8481 8621 8626
* 8475 1
+ 55 1207
= 8628 8629
spec 1210 216 1211
spec 8630 8473 8631
subst 8478 8528 8481 8627 8632
subst 8478 8481 8016 8525 8633
* 193 1
s 8635
* 8472 8636
* 8475 8006
= 8638 8628
= 8006 1
+ 8204 51
+ 8208 51
= 8642 1
+ 51 7999
+ 1 8644
spec 6083 7999 6085
+ 7999 51
+ 1 8647
+ 339 51
+ 5 8649
= 8650 8
= 8071 8408
spec 15 7999 840
spec 8652 51 8653
refl 8648
law 8655
subst 8651 8647 8644 8654 8656
spec 8244 51 8245
subst 8643 8648 8645 8657 8658
subst 8643 8645 8473 8646 8659
s 8204
= 1 8642
+ 8204 0
s 8663
+ 8208 0
s 8665
= 8666 193
add0 8204
law 8668
refl 8664
law 8670
subst 8667 8663 8204 8669 8671
addS 8204 0
law 8673
subst 8643 8664 8661 8672 8674
refl 8641
law 8676
subst 8662 8641 8661 8675 8677
= 8006 193
= 8005 1
* 216 1
* 1206 5
= 8682 1
+ 55 7999
+ 1185 339
= 8685 8408
refl 8684
law 8687
subst 8686 55 1 1408 8688
spec 1209 1 8383
subst 8683 8684 8204 8689 8690
= 8005 64
refl 8635
law 8693
subst 8692 193 216 7251 8694
subst 8680 8681 8204 8691 8695
refl 8636
law 8697
subst 8679 8635 8204 8696 8698
subst 8640 8661 8641 8678 8699
subst 8640 8641 8473 8660 8700
refl 8637
law 8702
subst 8639 8636 8473 8701 8703
* 1 8006
= 8007 8705
s 193
= 8004 1
+ 216 51
+ 1206 51
= 8710 1
+ 51 7233
+ 51 7201
= 8713 216
refl 8712
law 8715
subst 8714 7233 216 7235 8716
spec 6635 51 7229
subst 8711 8712 8472 8717 8718
s 216
= 1 8710
+ 216 0
s 8722
+ 1206 0
s 8724
= 8725 193
add0 216
law 8727
refl 8723
law 8729
subst 8726 8722 216 8728 8730
addS 216 0
law 8732
subst 8711 8723 8720 8731 8733
refl 8709
law 8735
subst 8721 8709 8720 8734 8736
= 8004 193
refl 8707
law 8739
subst 8738 193 216 7251 8740
subst 8708 8720 8709 8737 8741
subst 8708 8709 8472 8719 8742
* 8707 8636
refl 8744
law 8745
subst 8706 8707 8472 8743 8746
subst 8008 8637 8474 8704 8747
subst 8008 8474 8016 8634 8748
subst 8008 8016 8019 8471 8749
subst 8002 193 5 8003 8750
mp 7995 7996 8751
intro 8752
mp 7992 840 8753
intro 8754
gen 8755
mp 196 7986 8756
intro 8757
dne 8758
intro 8759
gen 8760
mp 347 7984 8761
intro 8762
spec 198 1 840
spec 1061 1 1062
mp 229 8765 840
subst 3358 1 0 840 3474
mp 1059 8766 8767
intro 8768
mp 192 8764 8769
intro 8770
gen 8771
mp 338 8763 8772
intro 8773
imp 316 89
all 8775
= 3153 17
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 616 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
* 193 5
spec 300 8787 840
spec 8786 17 8788
imp 624 89
all 8790
imp 8791 89
spec 8790 1 840
imp 3160 624
* 381 1
+ 8795 5
= 8796 512
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 2003 8801
imp 8802 89
imp 8803 2426
all 8804
= 309 519
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 307 8810
imp 8811 89
= 519 318
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 307 8817
imp 8818 89
imp 8812 8819
all 8820
all 8821
spec 329 112 840
spec 8822 17 8823
spec 8805 5 8824
spec 8794 1 8825
mp 316 8826 840
mp 325 8793 8827
intro 8828
mp 8792 840 8829
intro 8830
gen 8831
mp 8776 8789 8832
intro 8833
dne 8834
gen 8835
gen 8836
gen 8837
mp 336 8774 8838
intro 8839
mp 315 840 3299
intro 8841
dne 8842
mp 307 840 8843
mp 313 840 840
intro 8845
intro 8846
mp 315 840 8847
intro 8848
dne 8849
spec 464 1 840
= 1 3312
subst 8852 309 127 840 3320
subst 1531 309 318 3321 8853
mp 319 8851 8854
intro 8855
mp 466 840 8856
intro 8857
gen 8858
mp 312 8850 8859
intro 8860
dne 8861
mp 322 8844 8862
intro 8863
intro 8864
gen 8865
gen 8866
gen 8867
gen 8868
mp 330 8840 8869
intro 8870
= 289 168
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 287 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 299 8881
all 8882
= 7 168
imp 8884 89
all 8885
imp 8886 89
+ 1555 5
= 8888 0
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
ind 299
+ 58 0
= 8900 0
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 220 8905
imp 8906 89
spec 8896 0 840
mp 220 840 7166
* 193 0
+ 8910 0
= 8911 0
spec 8902 0 840
* 6 0
+ 8914 0
= 8915 1
mul0 193
law 8917
add0 8910
law 8919
subst 8916 8910 0 8918 8920
mp 8912 8913 8921
intro 8922
mp 8904 8909 8923
intro 8924
mp 8907 8908 8925
intro 8926
mp 8898 8899 8927
+ 571 5
= 8929 283
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 6251 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
mp 293 840 840
intro 8940
intro 8941
mp 295 840 8942
intro 8943
dne 8944
+ 3354 5
= 8946 561
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 6346 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
= 6 283
imp 8957 89
s 168
+ 8959 1
= 8960 561
imp 8961 89
all 8962
imp 8963 89
+ 571 168
= 8965 283
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
spec 8954 6 840
imp 7200 89
s 283
+ 8975 1
= 8976 5
imp 8977 89
all 8978
imp 8979 89
imp 8974 8980
imp 1700 8981
spec 210 6 840
spec 8982 283 8983
mp 2394 8984 840
mp 8958 8985 840
mp 8964 840 8986
+ 288 6
= 8988 168
spec 8967 1 840
+ 568 168
= 8991 1
s 289
s 3343
= 8994 193
refl 8993
law 8996
subst 8995 289 17 840 8997
addS 288 5
law 8999
subst 8992 8993 168 8998 9000
mp 8989 8990 9001
intro 9002
mp 8969 8987 9003
intro 9004
mp 8972 8973 9005
intro 9006
mp 8956 840 9007
intro 9008
+ 571 0
= 9010 283
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 1462 9015
imp 9016 89
spec 8954 0 840
spec 220 112 840
mp 1462 840 9019
* 283 193
+ 9021 0
= 9022 168
spec 9012 193 840
+ 3776 0
= 9025 1
+ 288 283
= 3620 1
+ 64 1
+ 64 168
= 9029 9030
= 1 561
= 1 168
refl 6
law 9034
subst 9033 6 283 840 9035
refl 283
law 9037
subst 9032 283 6 9036 9038
+ 58 6
refl 9040
law 9041
subst 9031 6 283 9039 9042
subst 9028 8988 168 9001 9043
mulS 283 1
law 9045
add0 9021
law 9047
subst 9026 9021 9027 9046 9048
subst 9026 9027 168 9044 9049
mp 9023 9024 9050
intro 9051
mp 9014 9020 9052
intro 9053
mp 9017 9018 9054
intro 9055
mp 8956 840 9056
intro 9057
mp 8958 9009 9058
intro 9059
dne 9060
mp 8956 840 9061
intro 9062
gen 9063
mp 292 8945 9064
intro 9065
dne 9066
intro 9067
mp 295 840 3509
intro 9069
dne 9070
mp 287 9068 9071
mp 8939 840 9072
intro 9073
gen 9074
mp 298 840 9075
intro 9076
dne 9077
intro 9078
gen 9079
mp 8883 8928 9080
gen 9081
mp 301 8871 9082
intro 9083
= 8 283
imp 9085 89
all 9086
imp 9087 89
imp 9088 268
imp 229 9089
all 9090
imp 9091 272
imp 9092 89
imp 9093 89
imp 229 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 280 9099
all 9100
= 8 0
imp 9102 89
all 9103
imp 9104 89
imp 9105 268
imp 229 9106
all 9107
imp 9108 200
imp 9109 89
imp 9110 89
imp 229 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
ind 280
= 59 168
imp 9118 89
all 9119
imp 9120 89
imp 9105 9121
imp 229 9122
all 9123
imp 102 89
imp 9124 9125
imp 9126 89
imp 9127 89
imp 220 9128
imp 9129 89
spec 9114 193 840
= 216 0
imp 9132 89
all 9133
imp 9134 89
spec 181 0 840
spec 1471 1 1472
spec 1470 0 9137
mp 229 9138 840
mp 9105 9139 840
mp 9135 9136 9140
intro 9141
dne 9142
intro 9143
intro 9144
gen 9145
mp 9124 840 9146
mp 102 9147 3135
intro 9148
mp 9127 8909 9149
intro 9150
mp 9130 9131 9151
intro 9152
mp 9116 9117 9153
= 8 561
imp 9155 89
all 9156
imp 9157 89
imp 9158 268
imp 229 9159
all 9160
imp 635 89
imp 9161 9162
imp 9163 89
imp 9164 89
imp 229 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
* 5 168
= 216 9171
imp 9172 89
all 9173
imp 9174 89
* 17 283
= 59 9176
imp 9177 89
all 9178
imp 9179 89
imp 9088 9180
imp 229 9181
all 9182
= 113 9171
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9183 9188
imp 9189 89
imp 9190 89
imp 9175 9191
imp 9192 89
spec 9168 8449 840
= 216 168
imp 9195 89
all 9196
imp 9197 89
spec 236 1 840
spec 235 6 9199
mp 229 9200 840
spec 220 5 840
mp 9198 9201 9202
mp 9175 840 9203
imp 9033 89
= 70 112
imp 9206 89
all 9207
imp 9208 89
= 70 148
imp 9210 89
all 9211
imp 9212 89
imp 9209 9213
spec 249 1 840
spec 248 5 9215
spec 9214 168 9216
imp 363 416
imp 229 9218
spec 9219 1 840
mp 229 9220 840
spec 251 17 6465
spec 209 168 3883
mp 9088 9223 840
mp 9205 9224 840
mp 287 9222 9225
mp 264 9221 9226
mp 268 9217 9227
mp 9180 840 9228
intro 9229
= 64 9171
spec 9178 5 840
= 1215 9176
subst 3358 1 168 840 3474
* 1 283
= 288 9235
spec 66 168 840
spec 9236 5 9237
subst 9233 168 1 9234 9238
mp 9231 9232 9239
intro 9240
mp 9180 840 9241
intro 9242
mp 9205 9230 9243
intro 9244
dne 9245
intro 9246
intro 9247
gen 9248
mp 9183 840 9249
= 8 9171
imp 9251 89
all 9252
imp 9253 89
spec 2146 1 2147
spec 4045 8449 9255
mp 121 9256 840
spec 259 1 840
spec 258 6 9258
mp 9198 9259 9202
mp 9254 9257 9260
mp 9187 9250 9261
intro 9262
mp 9190 9204 9263
intro 9264
mp 9193 9194 9265
intro 9266
intro 9267
mp 121 840 840
intro 9269
intro 9270
mp 273 840 9271
intro 9272
dne 9273
mp 121 9268 9274
intro 9275
mp 271 840 840
intro 9277
intro 9278
mp 273 840 9279
intro 9280
dne 9281
mp 271 9276 9282
intro 9283
mp 274 840 840
intro 9285
intro 9286
mp 276 840 9287
intro 9288
dne 9289
mp 274 9284 9290
intro 9291
mp 276 840 2351
intro 9293
dne 9294
mp 229 9292 9295
intro 9296
mp 277 9297 840
mp 9170 840 9298
intro 9299
gen 9300
mp 279 840 9301
intro 9302
dne 9303
intro 9304
gen 9305
mp 9101 9154 9306
gen 9307
mp 282 9084 9308
intro 9309
+ 4595 1
= 9311 69
imp 9312 89
all 9313
imp 9314 89
= 25 4595
imp 9316 89
all 9317
imp 9318 89
= 113 5438
imp 9320 89
all 9321
imp 9322 89
+ 5438 1
= 9324 5
imp 9325 89
all 9326
imp 9327 89
imp 9328 121
imp 9323 9329
spec 4046 4592 4047
spec 9330 59 9331
= 5 4592
spec 3890 4592 3891
= 1 4595
refl 4592
law 9336
subst 9335 4592 5 4618 9337
mp 9333 9334 9338
mp 9319 9332 9339
= 9324 148
imp 9341 89
all 9342
imp 9343 89
imp 229 9344
imp 6277 9345
= 147 731
imp 9347 89
all 9348
imp 9349 89
imp 108 9350
imp 4097 9351
all 9352
* 364 17
+ 9354 1
= 9355 148
imp 9356 89
all 9357
imp 9358 89
imp 108 9359
imp 1521 9360
all 9361
all 9362
spec 157 5 840
spec 9363 5 9364
spec 9353 51 9365
spec 9346 1 9366
mp 2386 9367 2388
mp 229 9368 840
mp 9315 9340 9369
intro 9370
gen 9371
gen 9372
mp 260 9310 9373
intro 9374
+ 7203 1
= 9376 7201
imp 9377 89
all 9378
imp 9379 89
= 5316 18
imp 9381 89
all 9382
imp 9383 89
imp 9384 4043
all 9385
spec 166 5 840
spec 9386 1 9387
spec 164 51 9388
= 169 7201
imp 9390 89
all 9391
imp 9392 89
= 9376 168
imp 9394 89
all 9395
imp 9396 89
+ 5600 1
= 9398 283
imp 9399 89
all 9400
imp 9401 89
= 9398 5
imp 9403 89
all 9404
imp 9405 89
imp 1700 9406
imp 9402 9407
+ 4766 1
= 9409 17
imp 9410 89
all 9411
imp 9412 89
= 9409 5
imp 9414 89
all 9415
imp 9416 89
imp 108 9417
imp 9413 9418
all 9419
spec 125 7201 840
spec 9420 6 9421
spec 9408 7233 9422
= 7201 6
imp 7205 9406
spec 110 7201 840
spec 9425 6 9426
subst 9033 6 1206 7222 9035
subst 7205 1206 6 9428 7202
mp 9424 9427 9429
mp 9397 9423 9430
= 7 7201
imp 9432 89
all 9433
imp 9434 89
imp 186 1700
imp 1539 9436
spec 2456 193 2457
spec 9437 7233 9438
mp 173 9439 840
= 193 7233
imp 7232 186
spec 110 193 840
spec 9442 7233 9443
subst 7236 7233 216 7235 7249
subst 7232 216 7233 9445 7251
mp 9441 9444 9446
mp 9435 9440 9447
mp 9393 9431 9448
mp 9380 9389 9449
intro 9450
gen 9451
gen 9452
mp 253 9375 9453
intro 9454
= 5098 348
imp 9456 89
all 9457
imp 9458 89
* 112 64
= 9460 69
spec 9457 64 840
* 127 5248
= 9463 1
* 238 5
* 731 17
= 9466 1215
refl 9465
law 9468
subst 9467 238 17 840 9469
= 1 9466
spec 5956 1 5957
spec 5483 5 9472
subst 9471 9465 9460 9473 9469
subst 9464 9465 69 9470 9474
mp 9461 9462 9475
intro 9476
mp 9459 840 9477
intro 9478
gen 9479
mp 241 840 9480
intro 9481
dne 9482
intro 9483
gen 9484
gen 9485
gen 9486
mp 250 9455 9487
intro 9488
+ 6761 1
= 9490 69
imp 9491 89
all 9492
imp 9493 89
= 216 6761
imp 9495 89
all 9496
imp 9497 89
= 9490 5
imp 9499 89
all 9500
imp 9501 89
imp 9502 229
imp 9498 9503
spec 1471 6761 1472
spec 9504 59 9505
= 51 6761
imp 1297 229
spec 110 51 840
spec 9508 6761 9509
= 1 6761
refl 6761
law 9512
subst 9511 6761 51 6776 9513
mp 9507 9510 9514
mp 9498 9506 9515
= 9490 148
imp 9517 89
all 9518
imp 9519 89
imp 229 9520
imp 493 9521
= 4108 731
imp 9523 89
all 9524
imp 9525 89
imp 108 9526
imp 359 9527
all 9528
spec 4123 5 4124
spec 9529 51 9530
spec 9522 1 9531
mp 225 9532 840
mp 229 9533 840
mp 9494 9516 9534
intro 9535
intro 9536
gen 9537
gen 9538
mp 237 9489 9539
intro 9540
spec 1479 1 1480
mp 97 9542 6233
gen 9543
mp 221 9541 9544
intro 9545
spec 2456 1 2457
spec 6227 5 9547
spec 2859 1 2860
mp 108 9549 840
mp 187 9550 840
mp 186 9548 9551
mp 204 9552 840
mp 2442 2443 9553
intro 9554
dne 9555
intro 9556
intro 9557
gen 9558
gen 9559
mp 215 9546 9560
intro 9561
mp 192 8764 840
= 562 112
imp 9564 89
all 9565
imp 9566 89
spec 9565 1 840
+ 561 5
= 9569 1
= 1 133
refl 135
law 9572
subst 9571 135 17 840 9573
subst 4410 17 135 9574 4417
= 9569 128
+ 51 2153
+ 112 193
+ 127 6
= 1 9579
= 9579 1
+ 112 216
+ 127 1206
= 9583 1
+ 51 113
+ 51 1940
= 9586 216
spec 4991 1 4992
refl 9585
law 9589
subst 9587 113 2153 9588 9590
+ 127 216
+ 51 128
= 9592 9593
spec 5003 51 5004
spec 9594 1 9595
subst 9584 9585 9577 9591 9596
= 9579 128
refl 9578
law 9599
subst 9598 193 216 7251 9600
subst 9581 9582 9577 9597 9601
subst 9580 9578 9577 9602 9600
+ 5393 1
+ 4741 5
= 9605 1
+ 4741 1
= 9607 9593
spec 6636 112 6637
spec 9608 1 9609
subst 9606 9585 9577 9591 9610
= 9569 13
refl 665
law 9613
subst 9612 283 5393 5618 9614
subst 9570 9604 9577 9611 9615
subst 9570 9577 9578 9603 9616
subst 9576 193 5 8003 9617
subst 9570 135 17 9575 9618
mp 6222 9568 9619
intro 9620
mp 9567 840 9621
intro 9622
gen 9623
mp 196 9563 9624
intro 9625
dne 9626
mp 6225 840 9627
intro 9628
= 112 113
= 1 5604
refl 7208
law 9632
subst 9631 7208 17 7621 9633
subst 9630 0 1 8767 9634
subst 1002 25 5 840 9635
mp 37 840 9636
intro 9637
dne 9638
mp 6225 840 9639
intro 9640
mp 192 9629 9641
intro 9642
dne 9643
mp 6225 840 9644
intro 9645
gen 9646
mp 107 840 9647
intro 9648
dne 9649
intro 9650
intro 9651
gen 9652
gen 9653
mp 211 9562 9654
intro 9655
imp 186 89
= 8 168
imp 9658 89
all 9659
imp 9660 89
imp 9657 9661
all 9662
imp 206 9663
all 9664
imp 97 89
imp 9666 9105
all 9667
ind 206
mp 97 840 6233
intro 9670
dne 9671
intro 9672
gen 9673
mp 9668 9669 9674
= 25 283
imp 9676 89
all 9677
imp 9678 89
spec 175 1 840
spec 174 17 9680
imp 9162 363
spec 9682 1 840
imp 635 1500
spec 175 17 840
spec 9684 1 9685
mp 121 9686 840
subst 1466 193 5 8003 9687
mp 6225 840 9688
intro 9689
mp 272 9683 9690
mp 264 9681 9691
subst 9158 193 5 8003 9692
mp 9679 840 9693
intro 9694
gen 9695
mp 196 9563 9696
intro 9697
dne 9698
mp 9661 840 9699
intro 9700
spec 97 6 840
subst 9088 0 1 8767 9702
mp 9661 840 9703
intro 9704
mp 192 9701 9705
intro 9706
dne 9707
intro 9708
gen 9709
intro 9710
gen 9711
mp 9665 9675 9712
mp 207 9656 9713
intro 9714
= 193 0
imp 9716 89
= 6 193
imp 9718 89
all 9719
imp 9720 89
imp 9717 9721
imp 198 9722
all 9723
= 0 193
imp 9725 89
all 9726
imp 9727 89
imp 1386 9728
ind 198
refl 0
law 9731
mp 1385 840 9732
intro 9733
dne 9734
intro 9735
mp 9729 9730 9736
= 193 193
spec 9719 1 840
refl 193
law 9740
mp 9738 9739 9741
intro 9742
intro 9743
intro 9744
gen 9745
mp 9724 9737 9746
mp 199 9715 9747
intro 9748
mp 186 9548 840
spec 110 1 840
spec 109 5 9751
subst 2890 5 1 840 2892
mp 3358 9752 9753
mp 204 9750 9754
mp 2442 2443 9755
intro 9756
intro 9757
gen 9758
gen 9759
mp 190 9749 9760
intro 9761
nz 1
law 9763
+ 5 193
= 9765 7206
+ 1 6
= 9767 1241
= 6 0
imp 9768 9769
+ 1 168
= 9771 13
= 168 5
imp 9772 9773
all 9774
spec 46 193 840
spec 9775 0 9776
spec 9770 5 9777
+ 17 6
= 9779 1
= 1 7208
refl 7206
law 9782
subst 9781 7206 5 7212 9783
subst 7184 5 7206 9784 840
+ 17 1206
= 9786 1
+ 17 216
= 9788 7194
spec 4844 51 4845
spec 9789 1 9790
subst 9787 6082 7181 7192 9791
= 9779 25
refl 9765
law 9794
subst 9793 193 216 7251 9795
subst 9780 6081 7181 9792 9796
subst 9780 7181 7 7227 9797
subst 9780 7 7206 9785 9798
mp 9766 9778 9799
mp 9716 9764 9800
mp 89 840 9801
intro 9802
gen 9803
mp 179 840 9804
intro 9805
dne 9806
intro 9807
gen 9808
mp 182 9762 9809
intro 9810
spec 1537 1 840
+ 283 5
= 9813 193
= 1 135
refl 25
law 9816
subst 9815 25 5 840 9817
subst 2890 5 25 9818 2892
= 9813 1
+ 51 42
s 25
s 135
= 1 9823
= 9823 1
+ 42 51
+ 5 112
+ 9827 51
= 9828 1
+ 1 7185
spec 6083 17 6085
+ 1 7203
+ 5 5600
= 9833 8
refl 9832
law 9835
subst 9834 7203 7185 7616 9836
+ 9827 1
= 9838 4842
spec 22 17 4541
spec 9839 51 9840
subst 9829 9832 9830 9837 9841
subst 9829 9830 9821 9831 9842
s 42
= 1 9828
+ 42 0
s 9846
+ 9827 0
s 9848
= 9849 193
add0 42
law 9851
refl 9847
law 9853
subst 9850 9846 42 9852 9854
addS 42 0
law 9856
subst 9829 9847 9844 9855 9857
refl 9826
law 9859
subst 9845 9826 9844 9858 9860
= 9823 193
spec 2154 1 2155
refl 9822
law 9864
subst 9862 25 42 9863 9865
subst 9825 9844 9826 9861 9866
subst 9825 9826 9821 9843 9867
subst 9824 9822 9821 9868 9865
+ 5393 5
= 9870 1
+ 51 135
= 9872 216
refl 7194
law 9874
subst 9873 25 42 9863 9875
= 9604 9585
spec 6636 17 6637
spec 9877 1 9878
subst 9871 7194 9821 9876 9879
= 9813 13
refl 169
law 9882
subst 9881 168 7185 7631 9883
subst 9820 7193 9821 9880 9884
subst 9820 9821 9822 9869 9885
subst 9814 25 5 9819 9886
mp 170 9812 9887
intro 9888
mp 1539 840 9889
intro 9890
gen 9891
mp 107 840 9892
intro 9893
dne 9894
intro 9895
gen 9896
gen 9897
mp 176 9811 9898
intro 9899
spec 130 1 840
+ 113 5
= 9902 18
= 5316 113
= 1940 112
imp 9904 9905
= 1758 8
= 1757 5
imp 9907 9908
all 9909
spec 40 113 840
spec 9910 17 9911
spec 9906 5 9912
+ 1940 17
= 9914 1
+ 1 9827
+ 133 5
= 1 9917
= 9917 1
+ 17 127
+ 9920 5
= 9921 1
+ 5 2153
spec 32 112 4860
+ 17 1940
= 9925 25
refl 4842
law 9927
subst 9926 113 2153 9588 9928
+ 9920 1
+ 17 128
= 9930 9931
spec 4498 112 4499
spec 9932 1 9933
subst 9922 4842 9923 9929 9934
subst 9922 9923 9916 9924 9935
= 9917 13
spec 4991 5 4992
refl 159
law 9939
subst 9937 135 9827 9938 9940
subst 9919 9838 9916 9936 9941
subst 9918 159 9916 9942 9940
+ 2153 5
+ 5 127
+ 9945 17
= 9946 1
+ 1 135
+ 5 133
= 9949 8
refl 9948
law 9951
subst 9950 135 9827 9938 9952
+ 9945 1
= 9954 5012
spec 22 112 4541
spec 9955 5 9956
subst 9947 9948 9916 9953 9957
= 9914 42
refl 9902
law 9960
subst 9959 113 2153 9588 9961
subst 9915 9944 9916 9958 9962
subst 9915 9916 159 9943 9963
subst 9915 159 18 840 9964
mp 9903 9913 9965
mp 114 9901 9966
intro 9967
mp 132 840 9968
intro 9969
gen 9970
mp 162 840 9971
intro 9972
dne 9973
intro 9974
gen 9975
gen 9976
gen 9977
mp 167 9900 9978
intro 9979
* 364 112
+ 9981 1
= 9982 146
imp 9983 89
all 9984
imp 9985 89
* 512 127
+ 9987 1
= 9988 9981
imp 9989 89
all 9990
imp 9991 89
+ 5224 5098
+ 9981 9993
= 9994 146
spec 9990 9993 840
+ 5249 64
+ 9987 9997
= 9998 1701
= 1 4379
refl 475
law 10001
subst 10000 475 127 840 10002
subst 1666 127 475 10003 1668
* 4379 5
+ 5249 10005
+ 9987 10006
* 4379 1
= 10007 10008
= 1 1940
refl 113
law 10011
subst 10010 113 17 840 10012
subst 4410 17 113 10013 4417
= 10007 1
+ 5224 5364
+ 1730 10016
+ 64 10017
* 475 113
* 4379 1940
= 1 10020
= 10020 1
+ 5 364
* 10023 2153
+ 17 512
* 10025 9945
= 10026 1
+ 64 5224
+ 1730 5364
+ 10028 10029
+ 5248 5249
* 127 512
+ 4441 10032
+ 10031 10033
= 10034 1
+ 5224 10029
+ 64 10036
+ 5249 10033
+ 5248 10038
= 10039 5267
+ 5249 4468
+ 4441 6621
= 10041 10042
spec 7675 1730 7676
spec 10043 5364 10044
refl 10037
law 10046
subst 10040 10036 10017 10045 10047
+ 10031 1
+ 5248 6621
= 10049 10050
spec 5384 5224 5385
spec 10051 10029 10052
subst 10035 10037 10018 10048 10053
* 5 2153
* 364 2153
+ 10055 10056
* 17 9945
* 512 9945
+ 10058 10059
= 10060 1
+ 10028 10056
+ 10031 10059
= 10063 10049
= 10059 1
+ 4756 9981
+ 5071 9987
= 10067 1
+ 1730 9981
+ 4441 9987
= 10070 4468
spec 5078 112 5079
refl 10069
law 10073
subst 10071 9981 5364 10072 10074
+ 1 9987
= 10067 10076
refl 10066
law 10078
subst 10077 4756 1730 5080 10079
subst 10068 10069 10029 10075 10080
* 512 8
+ 5071 5077
= 10082 10083
* 519 8
* 519 5
+ 10086 7819
= 10085 10087
all 10088
spec 74 364 840
spec 10089 1 10090
spec 10084 112 10091
subst 10065 10066 10029 10081 10092
refl 10062
law 10094
subst 10064 10056 10029 10093 10095
+ 1 10059
= 10060 10097
= 10058 1
+ 59 5224
+ 69 5249
= 10101 7495
refl 10100
law 10103
subst 10102 59 64 6681 10104
spec 4609 1 4610
spec 72 112 10106
subst 10099 10100 10028 10105 10107
refl 10057
law 10109
subst 10098 10055 10028 10108 10110
subst 10061 10062 10030 10096 10111
* 10025 1
+ 70 5077
= 10113 10114
* 135 1
+ 238 59
= 10116 10117
all 10118
spec 80 5 840
spec 10119 364 10120
spec 10115 2153 10121
subst 10027 10057 10030 10112 10122
subst 10027 10030 10018 10054 10123
* 10023 113
* 10025 1940
= 10126 10113
refl 10125
law 10128
subst 10127 113 2153 9588 10129
* 1 1940
= 10020 10131
spec 4703 5 4704
refl 10019
law 10134
subst 10132 475 10023 10133 10135
subst 10022 10125 10024 10130 10136
subst 10022 10024 10018 10124 10137
subst 10021 10019 10018 10138 10135
+ 1730 5224
+ 64 10140
+ 5364 10141
+ 4441 5249
+ 5248 10143
+ 10032 10144
= 10145 1
+ 5364 10140
+ 64 10147
+ 10032 10143
+ 5248 10149
= 10150 5267
= 10149 1
+ 5364 5224
+ 1730 10153
+ 10032 5249
+ 4441 10155
= 10156 4468
+ 10032 1
+ 1 10032
= 10158 10159
spec 15 5364 840
spec 10160 5224 10161
refl 10154
law 10163
subst 10157 10153 10016 10162 10164
+ 10032 4468
+ 4441 10158
= 10166 10167
* 364 519
+ 10169 8
+ 10169 1
+ 5 10171
= 10170 10172
all 10173
spec 34 5364 840
spec 10174 1730 10175
spec 10168 5224 10176
subst 10152 10154 10017 10165 10177
refl 10148
law 10179
subst 10151 10147 10017 10178 10180
+ 10032 5267
+ 5248 10158
= 10182 10183
spec 10174 64 10175
spec 10184 10140 10185
subst 10146 10148 10018 10181 10186
* 475 1
+ 5224 10188
+ 5364 10189
+ 10032 10006
= 10191 10158
= 10006 1
+ 64 1730
+ 5224 10194
+ 5248 4441
+ 5249 10196
= 10197 1
+ 5224 1730
+ 64 10199
+ 5249 4441
+ 5248 10201
= 10202 5267
spec 7496 1730 7497
refl 10200
law 10205
subst 10203 10199 10140 10204 10206
+ 5249 5267
= 10208 10050
spec 7675 64 7676
spec 10209 1730 10210
subst 10198 10200 10141 10207 10211
= 10006 6621
= 10005 1
* 10023 1
* 10025 5
= 10216 1
+ 59 4756
+ 69 5071
= 10219 1
+ 64 4756
+ 5248 5071
= 10222 5267
refl 10221
law 10224
subst 10223 4756 1730 5080 10225
= 10219 5084
refl 10218
law 10228
subst 10227 59 64 6681 10229
subst 10220 10221 10194 10226 10230
spec 10115 1 10121
subst 10217 10218 10194 10231 10232
= 10005 64
refl 10188
law 10235
subst 10234 475 10023 10133 10236
subst 10214 10215 10194 10233 10237
refl 10189
law 10239
subst 10213 10188 10194 10238 10240
subst 10193 10195 10141 10212 10241
refl 10190
law 10243
subst 10192 10189 10141 10242 10244
+ 1 10006
= 10007 10246
+ 9981 10189
refl 10248
law 10249
subst 10247 9981 5364 10072 10250
subst 10015 10190 10142 10245 10251
subst 10015 10142 10018 10187 10252
subst 10015 10018 10019 10139 10253
subst 10009 113 17 10014 10254
subst 9999 475 127 10004 10255
mp 9995 9996 10256
intro 10257
mp 9992 840 10258
intro 10259
gen 10260
mp 116 840 10261
intro 10262
dne 10263
mp 9986 840 10264
intro 10265
gen 10266
mp 131 840 10267
intro 10268
dne 10269
intro 10270
intro 10271
gen 10272
gen 10273
gen 10274
gen 10275
mp 158 9980 10276
intro 10277
+ 364 112
+ 10279 1
= 10280 133
imp 10281 89
all 10282
imp 10283 89
+ 512 127
+ 10285 1
= 10286 10279
imp 10287 89
all 10288
imp 10289 89
+ 10279 8
= 10291 133
spec 10288 8 840
+ 10285 18
= 10294 2153
+ 4379 1
= 10294 10296
= 10294 1
+ 112 364
+ 5 10299
+ 1 10300
+ 475 113
+ 4379 1940
= 1 10303
= 10303 1
+ 10023 2153
+ 10025 9945
= 10307 1
+ 1 10299
+ 5 10309
spec 32 10299 4860
+ 364 2153
+ 5 10312
+ 512 9945
+ 17 10314
= 10315 25
= 10314 1
+ 1 10279
+ 5 10285
= 10319 8
spec 4703 112 4704
refl 10318
law 10322
subst 10320 10279 10299 10321 10323
+ 512 8
+ 5 1522
= 10325 10326
+ 519 8
+ 5 1862
= 10328 10329
all 10330
spec 34 364 840
spec 10331 1 10332
spec 10327 112 10333
subst 10317 10318 10309 10324 10334
refl 10313
law 10336
subst 10316 10312 10309 10335 10337
+ 10025 1
+ 17 1522
= 10339 10340
spec 4498 364 4499
spec 10341 2153 10342
subst 10308 10313 10310 10338 10343
subst 10308 10310 10301 10311 10344
+ 10023 113
+ 10025 1940
= 10347 10339
refl 10346
law 10349
subst 10348 113 2153 9588 10350
+ 1 1940
= 10303 10352
refl 10302
law 10354
subst 10353 475 10023 10133 10355
subst 10305 10346 10306 10351 10356
subst 10305 10306 10301 10345 10357
subst 10304 10302 10301 10358 10355
+ 10299 13
+ 127 512
+ 10361 4550
= 10362 1
+ 1 10023
+ 112 10364
+ 5 10025
+ 127 10366
= 10367 1
+ 112 10023
+ 1 10369
+ 127 10025
+ 5 10371
= 10372 8
+ 127 25
= 10374 9931
spec 5003 5 5004
spec 10375 364 10376
refl 10370
law 10378
subst 10373 10369 10300 10377 10379
spec 5013 10023 5014
subst 10368 10370 10301 10380 10381
+ 364 13
+ 112 10383
+ 512 4550
+ 127 10385
= 10386 128
= 10385 1
+ 1 475
+ 5 4379
= 10390 8
refl 10389
law 10392
subst 10391 475 10023 10133 10393
spec 10327 5 10333
subst 10388 10389 10364 10394 10395
refl 10384
law 10397
subst 10387 10383 10364 10396 10398
+ 10361 1
+ 127 1522
= 10400 10401
+ 475 1
= 10403 5000
all 10404
spec 23 112 840
spec 10405 364 10406
spec 10402 13 10407
subst 10363 10384 10365 10399 10408
subst 10363 10365 10301 10382 10409
+ 10299 8
+ 10361 18
= 10412 10400
refl 10411
law 10414
subst 10413 8 13 4802 10415
+ 1 18
= 10294 10417
refl 10291
law 10419
subst 10418 10279 10299 10321 10420
subst 10298 10411 10360 10416 10421
subst 10298 10360 10301 10410 10422
subst 10298 10301 10302 10359 10423
subst 10297 113 17 10014 10424
subst 10295 475 127 10004 10425
mp 10292 10293 10426
intro 10427
mp 10290 840 10428
intro 10429
gen 10430
mp 116 840 10431
intro 10432
dne 10433
mp 10284 840 10434
intro 10435
gen 10436
mp 131 840 10437
intro 10438
dne 10439
intro 10440
intro 10441
gen 10442
gen 10443
gen 10444
gen 10445
mp 145 10278 10446
intro 10447
= 5011 17
spec 1519 8 840
+ 364 18
= 10451 1
= 10451 13
= 1 1757
subst 10454 1940 112 840 1947
refl 112
law 10456
subst 6424 112 1940 10455 10457
+ 1 9945
+ 1757 5
= 1 10460
= 10460 1
+ 2150 5
= 10463 1
+ 5 1652
spec 32 127 4860
+ 17 475
= 10467 25
spec 4767 1 4768
refl 5012
law 10470
subst 10468 128 1652 10469 10471
+ 2150 1
+ 17 1517
= 10473 10474
spec 4498 127 4499
spec 10475 1 10476
subst 10464 5012 10465 10472 10477
subst 10464 10465 10459 10466 10478
= 10460 13
spec 4767 5 4768
refl 5316
law 10482
subst 10480 1940 9945 10481 10483
subst 10462 9954 10459 10479 10484
subst 10461 5316 10459 10485 10483
+ 127 13
+ 364 4550
= 10488 1
+ 5 1757
= 10490 8
refl 10352
law 10492
subst 10491 1940 9945 10481 10493
all 10327
spec 34 127 840
spec 10495 1 10496
spec 5002 5 10497
subst 10489 10352 10459 10494 10498
= 10451 1517
refl 5011
law 10501
subst 10500 8 13 4802 10502
subst 10452 10487 10459 10499 10503
subst 10452 10459 5316 10486 10504
subst 10453 1940 112 10458 10505
subst 10452 113 17 10014 10506
mp 10449 10450 10507
intro 10508
mp 1521 840 10509
intro 10510
gen 10511
mp 116 840 10512
intro 10513
dne 10514
mp 4043 840 10515
intro 10516
gen 10517
mp 116 840 10518
intro 10519
dne 10520
intro 10521
intro 10522
gen 10523
gen 10524
gen 10525
mp 126 10448 10526
intro 10527
= 7206 1
spec 106 0 840
= 7208 1
subst 10531 5 1 840 7212
mp 10529 10530 10532
intro 10533
intro 10534
gen 10535
gen 10536
mp 111 10528 10537
intro 10538
= 7233 193
spec 100 51 840
= 1 6
subst 10542 193 216 7251 9741
subst 7237 216 193 10543 7235
mp 10540 10541 10544
intro 10545
gen 10546
mp 103 10539 10547
intro 10548
spec 95 1 840
spec 3 1 840
mp 3 10550 10551
intro 10552
gen 10553
mp 98 10549 10554
intro 10555
= 1241 1
spec 90 0 840
mp 10557 10558 7241
intro 10559
gen 10560
mp 93 10556 10561
intro 10562
* 69 193
* 5 193
* 17 10565
= 10564 10566
imp 84 10567
all 10568
* 59 0
* 1 0
* 5 10571
= 10570 10572
ind 84
* 69 0
= 10575 1
* 5 0
* 17 0
= 10578 70
= 1 10577
mul0 1
law 10581
refl 10571
law 10583
subst 10580 10571 0 10582 10584
refl 10577
law 10586
subst 10579 0 10571 10585 10587
= 1 10578
mul0 5
law 10590
subst 10589 10577 0 10591 10587
subst 1059 10577 10572 10588 10592
mul0 59
law 10594
subst 10576 0 10572 10593 10595
mp 10573 10574 10596
* 348 6
= 10598 1
+ 82 69
* 348 5
+ 10601 348
= 10602 1
+ 83 69
+ 7926 348
= 10605 1
+ 59 5
* 17 10607
+ 69 17
* 112 10609
= 10610 238
* 17 6
= 1 10612
mulS 5 1
law 10614
refl 10565
law 10616
subst 10613 10565 10607 10615 10617
refl 10608
law 10619
subst 10611 10607 10565 10618 10620
= 1 10610
+ 69 1
* 112 10623
+ 7926 238
= 10624 10625
spec 5451 59 5452
spec 10626 5 10627
subst 10622 10608 10604 10628 10620
subst 10606 10608 10566 10621 10629
= 10602 6986
refl 10600
law 10632
subst 10631 82 83 840 10633
subst 10603 10604 10566 10630 10634
mulS 69 1
law 10636
subst 10599 10600 10566 10635 10637
intro 10638
gen 10639
mp 10569 10597 10640
gen 10641
gen 10642
mp 87 10563 10643
intro 10644
+ 112 17
* 10646 5
= 10647 1
* 1 18
* 5 10646
= 10650 1
+ 1215 64
+ 5224 5248
= 10653 1
+ 70 64
+ 148 5248
+ 148 1
= 10656 10657
spec 66 1 840
spec 65 5 10659
refl 10655
law 10661
subst 10658 64 59 10660 10662
+ 1 5248
= 10653 10664
spec 65 17 10659
refl 10652
law 10667
subst 10665 1215 70 10666 10668
subst 10654 10655 77 10663 10669
* 5 113
+ 5224 59
= 10671 10672
spec 73 17 4646
spec 10673 5 10674
subst 10651 10652 77 10670 10675
* 10646 1
* 1 10646
= 10677 10678
spec 66 18 840
spec 10679 1 10680
subst 10648 10649 77 10676 10681
gen 10682
gen 10683
gen 10684
mp 81 10645 10685
intro 10686
* 17 9765
* 17 193
+ 69 10689
= 10688 10690
imp 72 10691
all 10692
* 5 1241
+ 59 10577
= 10694 10695
ind 72
* 17 7206
= 10698 1
= 69 1
+ 59 0
+ 69 0
= 10702 10623
refl 10701
law 10704
subst 10703 0 10577 10592 10705
= 1 10702
add0 59
law 10708
subst 10707 10701 59 10709 10705
subst 10700 10701 10695 10706 10710
= 10698 70
refl 10694
law 10713
subst 10712 1241 1 7241 10714
subst 10699 59 10695 10711 10715
mp 10696 10697 10716
* 112 9779
= 10718 1
* 17 9
s 18
* 112 10721
= 10722 1
+ 68 17
* 112 18
+ 10725 112
= 10726 1
+ 71 17
+ 348 148
+ 10729 112
= 10730 1
+ 70 17
+ 69 10732
+ 148 112
+ 348 10734
+ 348 1
= 10735 10736
* 112 6
= 1 10738
mulS 17 1
law 10740
refl 10689
law 10742
subst 10739 10689 10732 10741 10743
refl 10733
law 10745
subst 10737 10732 10689 10744 10746
+ 10729 1
+ 348 10657
= 10748 10749
+ 721 5
+ 10751 1
+ 721 8
= 10752 10753
all 10754
spec 23 69 840
spec 10755 70 10756
spec 10750 17 10757
subst 10731 10733 10690 10747 10758
= 10726 2153
refl 10724
law 10761
subst 10760 68 71 840 10762
subst 10727 10728 10690 10759 10763
mulS 17 8
law 10765
subst 10723 10724 10690 10764 10766
= 10718 238
addS 5 1
law 10769
refl 10688
law 10771
subst 10768 9765 9 10770 10772
subst 10719 10720 10690 10767 10773
intro 10774
gen 10775
mp 10693 10717 10776
gen 10777
gen 10778
mp 75 10687 10779
intro 10780
= 10565 8787
imp 65 10782
all 10783
= 10571 48
ind 65
= 10577 1
* 0 5
= 1 10788
spec 49 1 840
refl 48
law 10791
subst 10789 48 0 10790 10792
subst 10787 0 48 10793 10582
mp 10785 10786 10794
= 10612 1
= 10609 1
+ 64 5
* 6 17
= 1 10799
spec 62 1 840
spec 61 5 10801
refl 8787
law 10803
subst 10800 8787 10798 10802 10804
= 10609 42
refl 10607
law 10807
subst 10806 59 64 840 10808
subst 10797 10798 8787 10805 10809
subst 10796 10607 8787 10810 10615
intro 10811
gen 10812
mp 10784 10795 10813
gen 10814
mp 67 10781 10815
intro 10816
* 6 193
+ 10565 193
= 10818 10819
imp 61 10820
all 10821
+ 10571 0
= 8910 10823
ind 61
= 8914 1
+ 10577 0
= 1 10827
add0 10571
law 10829
refl 10823
law 10831
subst 10828 10823 10571 10830 10832
subst 1059 10571 10823 10833 10585
subst 10826 0 10823 10834 8918
mp 10824 10825 10835
* 168 6
= 10837 1
+ 1552 168
= 10839 1
+ 60 6
+ 69 5
+ 10842 168
= 10843 1
+ 60 5
s 10845
+ 10842 17
s 10847
= 10848 1
+ 10607 1
s 10850
+ 10609 5
s 10852
= 10853 1
+ 10607 193
+ 10609 6
= 10856 9767
refl 10855
law 10858
subst 10857 10607 10565 10618 10859
= 1 10856
addS 10607 1
law 10862
subst 10861 10855 10851 10863 10859
subst 10854 10855 10819 10860 10864
= 10848 193
+ 10842 1
+ 10623 5
= 10867 10868
+ 445 1
+ 10736 5
= 10870 10871
all 10872
spec 29 59 840
spec 10873 1 10874
spec 10869 5 10875
refl 10846
law 10877
subst 10866 10845 10850 10876 10878
subst 10849 10851 10819 10865 10879
addS 60 5
law 10881
subst 10844 10846 10819 10880 10882
= 10839 9771
subst 10884 58 60 840 9042
subst 10840 10841 10819 10883 10885
mulS 6 1
law 10887
subst 10838 9040 10819 10886 10888
intro 10889
gen 10890
mp 10822 10836 10891
gen 10892
mp 63 10817 10893
intro 10894
* 51 193
= 10896 193
imp 56 10897
all 10898
* 51 0
= 10900 0
ind 56
mul0 51
law 10903
mp 10901 10902 10904
* 51 6
= 10906 1
+ 55 51
+ 1185 51
= 10909 1
+ 55 0
s 10911
+ 1185 0
s 10913
= 10914 1
s 55
s 1185
= 10917 193
refl 10916
law 10919
subst 10918 55 1 840 10920
= 10914 193
add0 55
law 10923
refl 10912
law 10925
subst 10922 10911 55 10924 10926
subst 10915 10916 193 10921 10927
addS 55 0
law 10929
subst 10910 10912 193 10928 10930
mulS 51 1
law 10932
subst 10907 10908 193 10931 10933
intro 10934
gen 10935
mp 10899 10905 10936
mp 57 10895 10937
intro 10938
= 4592 1
+ 10571 1
+ 10577 5
= 10942 1
= 10942 13
refl 10941
law 10945
subst 10944 10571 0 10582 10946
subst 10943 2 1 10551 10947
mulS 1 0
law 10949
subst 10940 10941 1 10948 10950
gen 10951
mp 54 10939 10952
intro 10953
* 0 193
= 10955 0
imp 49 10956
all 10957
* 0 0
= 10959 0
ind 49
mul0 0
law 10962
mp 10960 10961 10963
* 0 6
= 10965 1
+ 48 0
+ 10788 0
= 10968 1
add0 48
law 10970
subst 10969 48 0 840 10971
mulS 0 1
law 10973
subst 10966 10967 0 10972 10974
intro 10975
gen 10976
mp 10958 10964 10977
mp 50 10954 10978
intro 10979
= 113 25
imp 10981 3342
= 128 8
imp 10983 1134
all 10984
spec 40 17 840
spec 10985 5 10986
spec 10982 1 10987
= 135 1
= 9827 1
spec 14 5 7234
subst 10990 13 8 10991 840
subst 10989 42 8 10992 9863
mp 36 10988 10993
intro 10994
gen 10995
gen 10996
gen 10997
mp 47 10980 10998
intro 10999
+ 17 193
= 11001 9765
imp 11002 37
imp 38 11003
all 11004
= 7206 1241
imp 11006 104
ind 38
subst 10531 1241 1 7241 840
subst 738 7206 1 11009 9784
intro 11010
mp 11007 11008 11011
= 9822 9
inj 25 8
law 11014
+ 112 6
= 11016 1
subst 11017 9765 9 10770 840
= 1 11016
addS 17 1
law 11020
refl 11001
law 11022
subst 11019 11001 9822 11021 11023
subst 9825 11001 9 11018 11024
mp 11013 11015 11025
mp 36 840 11026
intro 11027
intro 11028
gen 11029
mp 11005 11012 11030
gen 11031
gen 11032
mp 41 11000 11033
intro 11034
+ 112 18
= 11036 1
+ 10646 5
= 11038 1
+ 4550 1
+ 17 112
+ 11041 1
= 11042 5294
spec 4498 17 4499
spec 11043 1 11044
= 11038 13
spec 2154 5 2155
refl 19
law 11048
subst 11046 18 4550 11047 11049
subst 11039 11040 31 11045 11050
= 1 11038
+ 10646 1
= 11053 5293
spec 5318 5 5319
spec 11054 1 11055
subst 11052 19 20 11056 11049
subst 11037 19 31 11051 11057
gen 11058
gen 11059
gen 11060
mp 35 11035 11061
intro 11062
+ 17 13
+ 135 17
= 1 11065
spec 5318 1 5319
spec 4497 5 11067
refl 26
law 11069
subst 11066 26 11064 11068 11070
= 11036 113
refl 20
law 11073
subst 11072 8 13 4802 11074
subst 11037 11064 26 11071 11075
subst 11039 20 26 11076 11056
gen 11077
gen 11078
gen 11079
mp 30 11063 11080
intro 11081
+ 18 193
+ 17 9765
= 11083 11084
imp 21 11085
all 11086
+ 8 0
+ 5 1241
= 11088 11089
ind 21
+ 18 0
= 11092 1
= 18 25
= 1 7206
refl 1241
law 11096
subst 11095 1241 1 7241 11097
refl 8
law 11099
subst 11094 1 1241 11098 11100
add0 8
law 11102
subst 11093 8 11089 11101 11103
mp 11090 11091 11104
+ 10646 6
= 11106 1
s 19
s 11038
= 11109 1
s 20
s 11036
= 11112 1
+ 17 9
+ 112 10721
= 11115 113
= 1 9779
subst 11117 9765 9 10770 9795
refl 11114
law 11119
subst 11116 9 9765 11118 11120
= 1 11115
addS 17 8
law 11123
subst 11122 11114 11111 11124 11120
subst 11113 11114 11084 11121 11125
= 11109 193
refl 11108
law 11128
subst 11127 19 20 840 11129
subst 11110 11111 11084 11126 11130
addS 18 1
law 11132
subst 11107 11108 11084 11131 11133
intro 11134
gen 11135
mp 11087 11105 11136
gen 11137
gen 11138
mp 24 11082 11139
intro 11140
= 9765 7176
imp 14 11142
all 11143
= 1241 2
ind 14
+ 0 5
= 1 11147
refl 2
law 11149
subst 11148 2 1 10551 11150
subst 10529 1 2 11151 7241
mp 11145 11146 11152
= 10721 1
s 13
= 1 7179
spec 11 1 840
spec 10 5 11157
subst 11156 7176 11155 11158 7253
= 10721 193
refl 9
law 11161
subst 11160 8 13 840 11162
subst 11154 11155 7176 11159 11163
subst 9780 9 7176 11164 10770
intro 11165
gen 11166
mp 11144 11153 11167
gen 11168
mp 16 11141 11169
intro 11170
+ 6 193
s 9765
= 11172 11173
imp 10 11174
all 11175
+ 193 0
= 11177 7238
ind 10
+ 6 0
= 11180 1
subst 9718 1 1241 11098 9741
add0 193
law 11183
subst 11181 193 7238 11182 11184
mp 11178 11179 11185
+ 168 6
= 11187 1
s 7
s 7182
= 11190 1
s 9
s 10721
= 11193 193
refl 11192
law 11195
subst 11194 9 9765 11118 11196
= 11190 193
refl 11189
law 11199
subst 11198 7 9 840 11200
subst 11191 11192 11173 11197 11201
addS 6 1
law 11203
subst 11188 11189 11173 11202 11204
intro 11205
gen 11206
mp 11176 11186 11207
gen 11208
mp 12 11171 11209
intro 11210
+ 0 193
= 11212 193
imp 3 11213
all 11214
+ 0 0
= 11216 0
ind 3
add0 0
law 11219
mp 11217 11218 11220
+ 0 6
= 11222 1
s 2
s 11147
= 11225 193
refl 11224
law 11227
subst 11226 2 1 840 11228
addS 0 1
law 11230
subst 11223 11224 193 11229 11231
intro 11232
gen 11233
mp 11215 11221 11234
mp 4 11211 11235"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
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
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) = ((Nat.succ (Nat.succ 0)) * n1)) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)) → False)) → False) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) = ((Nat.succ (Nat.succ 0)) * n1)) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n0) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n5)))) → ((n2 = n4) ∧ (n3 = n5)))))))))))))))) :=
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
