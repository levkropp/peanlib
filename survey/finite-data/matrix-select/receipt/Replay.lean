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
  peanis_table% "v n5
v n4
= 0 1
v n1
v n3
= 3 4
imp 2 5
bot
imp 2 7
v n2
= 3 9
imp 8 10
imp 11 7
imp 6 12
imp 13 7
v n0
= 15 4
imp 2 16
= 15 9
imp 8 18
imp 19 7
imp 17 20
imp 21 7
= 3 15
imp 22 23
imp 14 24
all 25
all 26
all 27
all 28
all 29
all 30
v n7
v n6
= 32 33
= 15 3
imp 34 35
imp 34 7
imp 37 18
imp 38 7
imp 36 39
imp 40 7
+ 32 0
* 42 42
+ 43 32
+ 33 1
* 45 45
+ 46 33
= 44 47
imp 48 16
imp 48 7
imp 50 18
imp 51 7
imp 49 52
imp 53 7
imp 41 54
imp 14 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62
all 63
+ 4 3
* 65 65
+ 66 4
+ 9 15
* 68 68
+ 69 9
= 67 70
= 4 9
imp 23 7
imp 72 73
imp 74 7
imp 71 75
imp 75 71
imp 77 7
imp 76 78
imp 79 7
all 80
all 81
all 82
all 83
imp 84 7
imp 64 85
imp 86 7
imp 87 7
imp 31 88
imp 89 7"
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
= 25 18
imp 99 89
all 100
imp 101 89
all 102
all 103
= 5 1
= 25 5
imp 106 89
all 107
imp 108 89
imp 105 109
all 110
all 111
v n3
+ 113 1
= 114 17
imp 115 89
all 116
imp 117 89
= 114 5
imp 119 89
all 120
imp 121 89
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 1
= 129 113
imp 130 89
all 131
imp 132 89
+ 128 17
+ 134 1
+ 113 5
= 135 136
imp 137 89
all 138
imp 139 89
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 17
+ 147 1
* 113 5
= 148 149
imp 150 89
all 151
imp 152 89
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 89
all 163
imp 164 89
imp 109 165
all 166
all 167
= 7 5
imp 169 89
all 170
imp 171 89
imp 172 89
all 173
= 161 5
imp 175 89
all 176
imp 177 89
imp 105 89
imp 178 179
all 180
all 181
= 1 0
imp 183 89
s 1
= 5 185
imp 186 89
all 187
imp 188 89
imp 184 189
all 190
imp 109 89
= 8 17
imp 193 89
all 194
imp 195 89
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
+ 128 113
s 204
+ 205 1
= 206 18
imp 207 89
all 208
imp 209 89
* 204 204
+ 211 128
s 212
+ 213 1
* 18 18
+ 215 17
= 214 216
imp 217 89
all 218
imp 219 89
imp 210 220
all 221
all 222
all 223
all 224
+ 113 17
* 226 226
+ 227 113
* 8 8
+ 229 5
= 228 230
= 226 8
imp 231 232
all 233
all 234
all 235
all 236
= 113 5
= 17 1
imp 239 89
imp 238 240
imp 241 89
imp 231 242
all 243
all 244
all 245
all 246
v n5
= 248 128
= 5 113
imp 249 250
imp 249 89
= 5 17
imp 252 253
imp 254 89
imp 251 255
imp 256 89
= 1 113
imp 249 258
= 1 17
imp 252 260
imp 261 89
imp 259 262
imp 263 89
imp 264 105
imp 257 265
all 266
all 267
all 268
all 269
all 270
all 271
v n7
v n6
= 273 274
= 1 5
imp 275 276
imp 275 89
imp 278 260
imp 279 89
imp 277 280
imp 281 89
+ 273 248
* 283 283
+ 284 273
+ 274 128
* 286 286
+ 287 274
= 285 288
imp 289 258
imp 289 89
imp 291 260
imp 292 89
imp 290 293
imp 294 89
imp 282 295
imp 257 296
all 297
all 298
all 299
all 300
all 301
all 302
all 303
all 304
* 136 136
+ 306 113
* 25 25
+ 308 17
= 307 309
= 113 17
imp 311 179
imp 312 89
imp 310 313
imp 313 310
imp 315 89
imp 314 316
imp 317 89
all 318
all 319
all 320
all 321
imp 322 89
imp 305 323
imp 324 89
hyp
mp 272 326 326
mp 305 326 326
mp 322 328 326
intro 329
mp 325 327 330
intro 331
intro 332
* 134 134
+ 334 128
* 114 114
+ 336 113
= 335 337
= 128 113
imp 339 240
imp 340 89
imp 338 341
+ 248 113
* 343 343
+ 344 248
= 345 230
= 248 5
= 113 1
imp 348 89
imp 347 349
imp 350 89
imp 346 351
all 352
+ 274 17
* 354 354
+ 355 274
= 356 230
= 274 5
imp 358 240
imp 359 89
imp 357 360
all 361
all 362
spec 246 113 326
spec 363 5 364
spec 353 17 365
spec 342 1 366
mp 314 326 367
* 42 42
+ 369 1
= 370 307
= 1 128
mp 311 326 326
intro 373
intro 374
mp 312 326 375
intro 376
dne 377
refl 113
law 379
subst 372 113 17 378 380
= 337 307
mp 105 326 326
intro 383
intro 384
mp 312 326 385
intro 386
dne 387
refl 5
law 389
subst 260 5 1 388 390
refl 309
law 392
subst 382 1 5 391 393
subst 371 17 113 381 394
intro 395
mp 315 368 396
intro 397
gen 398
gen 399
gen 400
gen 401
mp 322 333 402
intro 403
mp 251 326 326
intro 405
intro 406
mp 256 326 407
intro 408
dne 409
imp 275 252
v n8
+ 412 274
* 413 413
+ 414 412
+ 273 1
* 416 416
+ 417 273
= 415 418
= 412 273
= 274 1
imp 421 89
imp 420 422
imp 423 89
imp 419 424
v n9
+ 426 273
* 427 427
+ 428 426
= 429 230
= 426 5
= 273 1
imp 432 89
imp 431 433
imp 434 89
imp 430 435
all 436
v n10
+ 438 17
* 439 439
+ 440 438
= 441 230
= 438 5
imp 443 240
imp 444 89
imp 442 445
all 446
all 447
spec 246 273 326
spec 448 248 449
spec 437 274 450
spec 425 128 451
mp 289 452 326
mp 249 326 326
intro 454
intro 455
mp 411 453 456
intro 457
dne 458
mp 249 410 459
mp 277 326 326
intro 461
intro 462
mp 281 326 463
intro 464
dne 465
mp 275 326 326
intro 467
intro 468
mp 411 453 469
intro 470
dne 471
mp 275 466 472
subst 105 5 113 460 473
intro 474
mp 290 326 475
mp 279 326 326
intro 477
intro 478
mp 281 326 479
intro 480
dne 481
mp 278 482 326
mp 260 326 483
intro 484
mp 254 326 326
intro 486
intro 487
mp 256 326 488
intro 489
dne 490
+ 412 1
* 492 492
+ 493 412
= 494 285
= 1 274
refl 248
law 497
subst 496 248 128 326 498
+ 1 248
* 500 500
+ 501 1
= 502 285
= 1 412
refl 273
law 505
subst 504 273 274 326 506
refl 288
law 508
subst 503 274 273 507 509
subst 495 128 248 499 510
mp 289 326 511
intro 512
mp 252 491 513
mp 275 466 326
subst 105 5 17 514 515
mp 260 326 516
intro 517
mp 278 485 518
intro 519
dne 520
intro 521
mp 292 476 522
intro 523
intro 524
intro 525
gen 526
gen 527
gen 528
gen 529
gen 530
gen 531
gen 532
gen 533
mp 305 404 534
intro 535
mp 261 326 326
intro 537
intro 538
mp 263 326 539
intro 540
dne 541
mp 252 542 326
refl 1
law 544
subst 276 1 17 543 545
mp 252 491 326
subst 239 17 1 546 547
mp 105 326 548
intro 549
mp 259 326 326
intro 551
intro 552
mp 263 326 553
intro 554
dne 555
mp 249 556 326
subst 276 1 113 557 545
mp 249 410 326
subst 239 113 1 558 559
mp 105 326 560
intro 561
mp 252 550 562
intro 563
dne 564
intro 565
intro 566
gen 567
gen 568
gen 569
gen 570
gen 571
gen 572
mp 272 536 573
intro 574
mp 238 326 326
= 226 114
+ 1 113
= 578 13
imp 579 238
+ 1 128
= 581 13
= 128 5
imp 582 583
all 584
spec 46 17 326
spec 585 1 586
spec 580 113 587
= 204 1
+ 128 5
= 13 590
subst 372 113 5 326 380
subst 260 5 113 592 390
refl 114
law 594
subst 591 113 5 593 595
subst 589 8 114 596 326
mp 577 588 597
mp 239 576 598
intro 599
intro 600
+ 227 5
= 228 602
= 581 42
= 128 17
imp 604 605
= 500 13
imp 607 347
all 608
spec 46 113 326
spec 609 5 610
spec 606 227 611
= 212 1
* 1 1
+ 614 17
+ 211 17
= 615 616
= 1 18
= 1 204
refl 226
law 620
subst 619 226 8 326 621
refl 8
law 623
subst 618 8 226 622 624
refl 602
law 626
subst 617 226 8 625 627
subst 613 230 602 628 326
mp 603 612 629
mp 238 601 630
intro 631
= 212 309
= 204 25
imp 633 634
+ 248 128
* 636 636
+ 637 248
= 638 230
= 636 8
imp 639 640
all 641
= 354 8
imp 357 643
all 644
all 645
spec 236 113 326
spec 646 17 647
spec 642 5 648
spec 635 1 649
mp 231 650 326
mp 232 632 651
intro 652
gen 653
gen 654
gen 655
gen 656
mp 247 575 657
intro 658
+ 204 1
= 660 18
imp 661 89
all 662
imp 663 89
imp 664 89
= 230 228
s 216
+ 667 1
= 668 212
imp 669 89
all 670
imp 671 89
s 228
+ 673 1
= 674 5
imp 675 89
all 676
imp 677 89
= 216 1
imp 679 89
imp 678 680
spec 181 230 326
spec 681 228 682
s 18
+ 684 1
= 685 204
imp 686 89
all 687
imp 688 89
s 226
+ 690 1
+ 248 5
= 691 692
imp 693 89
all 694
imp 695 89
* 692 692
+ 697 248
= 674 698
imp 699 89
all 700
imp 701 89
imp 696 702
s 343
+ 704 1
= 705 18
imp 706 89
all 707
imp 708 89
s 345
+ 710 1
= 711 216
imp 712 89
all 713
imp 714 89
imp 709 715
all 716
all 717
spec 224 5 326
spec 718 1 719
spec 222 113 720
spec 703 17 721
= 8 226
imp 723 89
= 19 204
imp 725 89
all 726
imp 727 89
+ 226 1
= 729 5
imp 730 89
all 731
imp 732 89
= 18 1
imp 734 89
= 691 5
imp 736 89
all 737
imp 738 89
imp 735 739
imp 733 740
spec 202 8 326
spec 741 226 742
+ 636 1
= 744 5
imp 745 89
all 746
imp 747 89
imp 748 89
= 8 636
imp 750 89
all 751
imp 752 89
imp 749 753
spec 198 226 326
spec 754 8 755
mp 665 756 326
mp 728 743 757
subst 618 8 226 326 624
mp 232 326 759
intro 760
mp 724 758 761
mp 689 722 762
mp 672 683 763
= 1 212
refl 228
law 766
subst 765 228 230 326 767
mp 666 764 768
mp 89 326 769
intro 770
s 638
+ 772 1
= 773 5
imp 774 89
all 775
imp 776 89
imp 613 89
imp 777 778
spec 181 228 326
spec 779 230 780
s 636
+ 782 1
= 783 136
imp 784 89
all 785
imp 786 89
= 773 307
imp 788 89
all 789
imp 790 89
imp 787 791
+ 274 248
s 793
+ 794 1
= 795 18
imp 796 89
all 797
imp 798 89
* 793 793
+ 800 274
s 801
+ 802 1
= 803 216
imp 804 89
all 805
imp 806 89
imp 799 807
all 808
+ 273 113
s 810
+ 811 1
= 812 18
imp 813 89
all 814
imp 815 89
* 810 810
+ 817 273
s 818
+ 819 1
= 820 216
imp 821 89
all 822
imp 823 89
imp 816 824
all 825
all 826
spec 224 113 326
spec 827 17 828
spec 809 5 829
spec 792 1 830
imp 232 89
imp 589 89
= 783 5
imp 834 89
all 835
imp 836 89
imp 833 837
imp 748 838
spec 202 226 326
spec 839 8 840
mp 664 841 326
mp 832 842 326
mp 210 831 843
mp 220 781 844
mp 231 845 326
mp 89 326 846
intro 847
mp 665 771 848
intro 849
dne 850
intro 851
dne 852
intro 853
gen 854
gen 855
gen 856
gen 857
mp 237 659 858
intro 859
+ 211 204
s 861
+ 862 1
= 863 216
imp 864 89
all 865
imp 866 89
= 214 862
imp 868 89
all 869
imp 870 89
+ 637 636
s 872
= 773 873
imp 874 89
all 875
imp 876 89
+ 873 1
= 878 5
imp 879 89
all 880
imp 881 89
imp 882 777
imp 877 883
= 803 17
imp 885 89
all 886
imp 887 89
= 803 5
imp 889 89
all 890
imp 891 89
imp 109 892
imp 888 893
all 894
+ 227 226
s 896
spec 126 673 326
spec 895 897 898
spec 884 230 899
+ 212 1
= 901 861
imp 902 89
all 903
imp 904 89
+ 638 1
= 906 5
imp 907 89
all 908
imp 909 89
= 773 6
imp 911 89
all 912
imp 913 89
imp 910 914
spec 167 228 326
spec 915 896 916
= 129 204
imp 918 89
all 919
imp 920 89
+ 211 1
= 922 211
imp 923 89
all 924
imp 925 89
+ 637 1
= 927 637
imp 928 89
all 929
imp 930 89
+ 248 1
= 932 5
imp 933 89
all 934
imp 935 89
+ 637 5
= 906 937
imp 938 89
all 939
imp 940 89
imp 936 941
imp 931 942
+ 800 1
= 944 800
imp 945 89
all 946
imp 947 89
+ 800 17
+ 949 1
+ 800 5
= 950 951
imp 952 89
all 953
imp 954 89
imp 109 955
imp 948 956
all 957
+ 273 274
* 959 959
+ 960 1
= 961 113
imp 962 89
all 963
imp 964 89
+ 960 17
+ 966 1
= 967 136
imp 968 89
all 969
imp 970 89
imp 109 971
imp 965 972
all 973
all 974
spec 145 227 326
spec 975 227 976
spec 958 113 977
spec 943 226 978
spec 92 227 326
mp 926 979 980
= 932 692
imp 982 89
all 983
imp 984 89
spec 103 113 326
spec 985 17 986
mp 921 981 987
mp 905 917 988
mp 871 900 989
* 205 205
+ 991 1
= 992 216
imp 993 89
all 994
imp 995 89
= 863 991
imp 997 89
all 998
imp 999 89
* 782 782
= 878 1001
imp 1002 89
all 1003
imp 1004 89
+ 1001 1
= 1006 5
imp 1007 89
all 1008
imp 1009 89
imp 1010 882
imp 1005 1011
+ 800 793
s 1013
+ 1014 1
= 1015 17
imp 1016 89
all 1017
imp 1018 89
= 1015 5
imp 1020 89
all 1021
imp 1022 89
imp 109 1023
imp 1019 1024
all 1025
* 690 690
spec 126 897 326
spec 1026 1027 1028
spec 1012 230 1029
+ 897 226
= 1031 1027
spec 998 226 326
+ 862 204
= 1034 1
* 17 17
* 17 113
* 113 113
+ 113 1038
+ 113 1039
+ 1037 1040
+ 1037 1041
+ 1036 1042
+ 17 1043
+ 17 1044
+ 51 1045
= 1 991
= 991 1
+ 17 113
+ 51 1049
* 1050 1050
+ 113 128
+ 51 1052
* 1053 1053
= 1054 1
+ 1037 1039
+ 1037 1056
+ 1036 1057
+ 17 1058
+ 1050 1059
* 113 128
* 128 128
+ 128 1062
+ 1061 1063
+ 1061 1064
+ 1038 1065
+ 113 1066
+ 1053 1067
= 1068 1
+ 1049 1059
+ 51 1070
+ 1052 1067
+ 51 1072
+ 51 1
= 1073 1074
= 1072 1
+ 113 1059
+ 17 1077
+ 128 1067
+ 113 1079
= 1080 114
= 1079 1
+ 113 1058
+ 17 1083
+ 128 1066
+ 113 1085
= 1086 114
= 1085 1
+ 113 1057
+ 1036 1089
+ 128 1065
+ 1038 1091
+ 1038 1
= 1092 1093
= 1091 1
+ 113 1056
+ 1037 1096
+ 128 1064
+ 1061 1098
+ 1061 1
= 1099 1100
+ 128 1100
+ 1061 129
= 1102 1103
+ 248 8
+ 5 932
= 1105 1106
all 1107
spec 34 113 326
spec 1108 1037 1109
spec 1104 1039 1110
refl 1097
law 1112
subst 1101 1096 1041 1111 1113
spec 1104 1056 1110
subst 1095 1097 1042 1114 1115
refl 1090
law 1117
subst 1094 1089 1042 1116 1118
+ 128 1093
+ 1038 129
= 1120 1121
spec 1108 1036 1109
spec 1122 1057 1123
subst 1088 1090 1043 1119 1124
refl 1084
law 1126
subst 1087 1083 1043 1125 1127
+ 128 114
+ 113 129
= 1129 1130
spec 1108 17 1109
spec 1131 1058 1132
subst 1082 1084 1044 1128 1133
refl 1078
law 1135
subst 1081 1077 1044 1134 1136
+ 1052 1
= 1138 1130
+ 590 1
+ 128 8
= 1140 1141
all 1142
spec 23 17 326
spec 1143 113 1144
spec 1139 1059 1145
subst 1076 1078 1045 1137 1146
refl 1071
law 1148
subst 1075 1070 1045 1147 1149
+ 1053 1
+ 51 1138
= 1151 1152
+ 51 5
+ 1154 1
+ 51 8
= 1155 1156
all 1157
spec 23 51 326
spec 1158 1049 1159
spec 1153 1059 1160
subst 1069 1071 1046 1150 1161
* 51 1050
* 1049 1050
+ 1163 1164
* 51 1053
* 1052 1053
+ 1166 1167
= 1168 1
+ 1050 1164
+ 1053 1167
= 1171 1151
= 1167 1
+ 1036 1037
+ 17 1174
+ 1175 1056
+ 1038 1061
+ 113 1177
+ 1178 1064
= 1179 1
+ 1174 1056
+ 17 1181
+ 1177 1064
+ 113 1183
= 1184 114
+ 1177 1
+ 1038 1100
= 1186 1187
+ 1062 5
+ 1189 1
+ 1062 8
= 1190 1191
all 1192
spec 23 1036 326
spec 1193 1037 1194
spec 1188 1056 1195
refl 1182
law 1197
subst 1185 1181 1058 1196 1198
+ 1178 1
+ 113 1186
= 1200 1201
spec 1143 1174 1144
spec 1202 1056 1203
subst 1180 1182 1059 1199 1204
* 17 1050
* 113 1050
+ 1206 1207
* 113 1053
* 128 1053
+ 1209 1210
= 1211 1
+ 1175 1207
+ 1178 1210
= 1214 1200
= 1210 1
+ 1037 1038
+ 113 1217
spec 1104 1038 1110
* 113 51
* 113 1049
+ 1220 1221
* 128 51
* 128 1052
+ 1223 1224
= 1225 1
+ 113 1221
+ 128 1224
= 1228 129
= 1224 1
* 113 17
+ 1231 1038
* 128 113
+ 1233 1062
+ 1 1062
= 1234 1235
* 128 1
* 1 128
= 1237 1238
spec 66 113 326
spec 1239 17 1240
refl 1232
law 1242
subst 1236 1231 1037 1241 1243
* 128 114
+ 1233 1237
= 1245 1246
* 248 8
* 248 5
* 248 1
+ 1249 1250
= 1248 1251
all 1252
spec 74 113 326
spec 1253 17 1254
spec 1247 113 1255
subst 1230 1232 1217 1244 1256
refl 1227
law 1258
subst 1229 1221 1217 1257 1259
+ 1 1224
= 1225 1261
spec 53 113 326
refl 1222
law 1264
subst 1262 1220 113 1263 1265
subst 1226 1227 1218 1260 1266
* 128 1074
+ 1223 1237
= 1268 1269
spec 1253 51 1254
spec 1270 1049 1271
subst 1216 1222 1218 1267 1272
subst 1216 1218 1056 1219 1273
refl 1213
law 1275
subst 1215 1207 1056 1274 1276
+ 1 1210
= 1211 1278
= 1209 1
* 17 51
* 17 1049
+ 1281 1282
* 113 1052
+ 1220 1284
= 1285 1
+ 17 1282
+ 113 1284
= 1288 114
* 113 114
* 113 1
+ 1038 1291
= 1290 1292
* 128 8
* 128 5
+ 1295 1237
= 1294 1296
all 1297
spec 74 17 326
spec 1298 17 1299
spec 1293 113 1300
refl 1287
law 1302
subst 1289 1282 1174 1301 1303
+ 1 1284
= 1285 1305
spec 53 17 326
refl 1283
law 1308
subst 1306 1281 17 1307 1309
subst 1286 1287 1175 1304 1310
* 113 1074
+ 1220 1291
= 1312 1313
spec 1298 51 1299
spec 1314 1049 1315
subst 1280 1283 1175 1311 1316
refl 1208
law 1318
subst 1279 1206 1175 1317 1319
subst 1212 1213 1176 1277 1320
* 1052 1
+ 1291 1237
= 1322 1323
* 590 1
+ 1237 59
= 1325 1326
all 1327
spec 80 17 326
spec 1328 113 1329
spec 1324 1050 1330
subst 1173 1208 1176 1321 1331
subst 1173 1176 1059 1205 1332
refl 1170
law 1334
subst 1172 1164 1059 1333 1335
+ 1 1167
= 1168 1337
= 1166 1
* 51 51
* 51 1049
+ 1340 1341
* 51 1052
+ 1340 1343
= 1344 1
+ 51 1341
+ 51 1343
= 1347 1074
= 1343 1
* 51 17
* 51 113
+ 1350 1351
* 51 128
+ 1351 1353
= 1354 1
+ 17 1351
+ 113 1353
= 1357 114
spec 56 113 326
refl 1356
law 1360
subst 1358 1351 113 1359 1361
+ 1 1353
= 1354 1363
spec 56 17 326
refl 1352
law 1366
subst 1364 1350 17 1365 1367
subst 1355 1356 1049 1362 1368
* 51 114
+ 1351 55
= 1370 1371
* 51 8
* 51 5
+ 1374 55
= 1373 1375
all 1376
spec 74 51 326
spec 1377 17 1378
spec 1372 113 1379
subst 1349 1352 1049 1369 1380
refl 1346
law 1382
subst 1348 1341 1049 1381 1383
+ 1 1343
= 1344 1385
spec 56 51 326
refl 1342
law 1388
subst 1386 1340 51 1387 1389
subst 1345 1346 1050 1384 1390
* 51 1074
+ 1340 55
= 1392 1393
spec 1377 51 1378
spec 1394 1049 1395
subst 1339 1342 1050 1391 1396
refl 1165
law 1398
subst 1338 1163 1050 1397 1399
subst 1169 1170 1060 1336 1400
* 1053 1
+ 55 1322
= 1402 1403
* 1154 1
+ 55 59
= 1405 1406
all 1407
spec 80 51 326
spec 1408 1049 1409
spec 1404 1050 1410
subst 1055 1165 1060 1401 1411
subst 1055 1060 1046 1162 1412
* 1050 690
* 1053 205
= 1415 1402
= 205 1
+ 1049 51
+ 1052 51
= 1419 1
+ 51 113
+ 17 1421
+ 113 1074
+ 51 114
= 1423 1424
+ 5 129
= 1141 1426
all 1427
spec 34 17 326
spec 1428 51 1429
spec 1425 113 1430
+ 113 51
+ 17 1432
+ 128 51
+ 113 1434
= 1435 114
= 129 581
spec 15 113 326
spec 1437 51 1438
refl 1433
law 1440
subst 1436 1432 1421 1439 1441
spec 1139 51 1145
subst 1420 1433 1422 1442 1443
subst 1420 1422 1050 1431 1444
s 1049
= 1 1419
+ 1049 0
s 1448
+ 1052 0
s 1450
= 1451 185
add0 1049
law 1453
refl 1449
law 1455
subst 1452 1448 1049 1454 1456
addS 1049 0
law 1458
subst 1420 1449 1446 1457 1459
refl 1418
law 1461
subst 1447 1418 1446 1460 1462
= 205 185
spec 1437 17 1438
refl 690
law 1466
subst 1464 226 1049 1465 1467
subst 1417 1446 1418 1463 1468
subst 1417 1418 1050 1445 1469
refl 1414
law 1471
subst 1416 690 1050 1470 1472
* 1 205
= 991 1474
refl 1027
law 1476
subst 1475 690 1050 1470 1477
subst 1048 1414 1051 1473 1478
subst 1048 1051 1046 1413 1479
subst 1047 1027 1046 1480 1477
+ 51 1059
+ 1482 1049
+ 51 1067
+ 1484 1052
= 1485 1
+ 1059 1049
+ 51 1487
+ 1067 1052
+ 51 1489
= 1490 1074
= 1489 1
+ 1058 1049
+ 17 1493
+ 1066 1052
+ 113 1495
= 1496 114
= 1495 1
+ 17 1042
+ 1036 1499
+ 1038 114
+ 113 1093
= 1501 1502
+ 1062 1
+ 5 1504
= 1191 1505
all 1506
spec 34 1036 326
spec 1507 17 1508
spec 1503 1042 1509
+ 1057 1049
+ 1036 1511
+ 1065 1052
+ 1038 1513
= 1514 1093
= 1513 1
+ 17 1041
+ 1037 1517
+ 1061 114
+ 113 1100
= 1519 1520
* 128 248
+ 1522 8
+ 1522 1
+ 5 1524
= 1523 1525
all 1526
spec 34 1037 326
spec 1527 17 1528
spec 1521 1041 1529
+ 1056 1049
+ 1037 1531
+ 1064 1052
+ 1061 1533
= 1534 1100
= 1533 1
+ 17 1040
+ 1037 1537
spec 1521 1040 1529
+ 1039 1049
+ 1037 1540
+ 1063 1052
+ 1061 1542
= 1543 1100
= 1542 1
+ 17 1039
+ 113 1546
spec 1131 1039 1132
+ 1038 1049
+ 113 1549
+ 1062 1052
+ 128 1551
= 1552 129
= 1551 1
+ 1038 113
+ 17 1555
+ 1062 128
+ 113 1557
= 1558 114
= 1504 1235
spec 15 1038 326
spec 1560 113 1561
refl 1556
law 1563
subst 1559 1555 1039 1562 1564
+ 1062 114
+ 113 1504
= 1566 1567
* 248 248
+ 1569 8
+ 1569 1
+ 5 1571
= 1570 1572
all 1573
spec 34 1038 326
spec 1574 17 1575
spec 1568 113 1576
subst 1554 1556 1546 1565 1577
refl 1550
law 1579
subst 1553 1549 1546 1578 1580
+ 1063 1
+ 128 1504
= 1582 1583
+ 692 1
= 1585 1105
all 1586
spec 23 113 326
spec 1587 1038 1588
spec 1584 1049 1589
subst 1545 1550 1547 1581 1590
subst 1545 1547 1537 1548 1591
refl 1541
law 1593
subst 1544 1540 1537 1592 1594
+ 1064 1
+ 1061 1582
= 1596 1597
+ 1522 5
+ 1599 1
= 1600 1523
all 1601
spec 23 1037 326
spec 1602 1039 1603
spec 1598 1049 1604
subst 1536 1541 1538 1595 1605
subst 1536 1538 1517 1539 1606
refl 1532
law 1608
subst 1535 1531 1517 1607 1609
+ 1065 1
+ 1061 1596
= 1611 1612
spec 1602 1056 1603
spec 1613 1049 1614
subst 1516 1532 1518 1610 1615
subst 1516 1518 1499 1530 1616
refl 1512
law 1618
subst 1515 1511 1499 1617 1619
+ 1066 1
+ 1038 1611
= 1621 1622
spec 1193 1057 1194
spec 1623 1049 1624
subst 1498 1512 1500 1620 1625
subst 1498 1500 1044 1510 1626
refl 1494
law 1628
subst 1497 1493 1044 1627 1629
+ 1067 1
+ 113 1621
= 1631 1632
spec 1143 1058 1144
spec 1633 1049 1634
subst 1492 1494 1045 1630 1635
refl 1488
law 1637
subst 1491 1487 1045 1636 1638
+ 1484 1
+ 51 1631
= 1640 1641
spec 1158 1059 1159
spec 1642 1049 1643
subst 1486 1488 1046 1639 1644
+ 1482 226
+ 1484 204
= 1647 1640
refl 1646
law 1649
subst 1648 226 1049 1465 1650
+ 1 204
= 1034 1652
= 862 1
+ 1059 51
+ 1067 51
= 1656 1
+ 51 1058
+ 17 1658
spec 1425 1058 1430
+ 1058 51
+ 17 1661
+ 1066 51
+ 113 1663
= 1664 114
= 1663 1
+ 51 1057
+ 1036 1667
+ 1038 1074
+ 51 1093
= 1669 1670
spec 1507 51 1508
spec 1671 1057 1672
+ 1057 51
+ 1036 1674
+ 1065 51
+ 1038 1676
= 1677 1093
= 1676 1
+ 51 1056
+ 1037 1680
+ 1061 1074
+ 51 1100
= 1682 1683
spec 1527 51 1528
spec 1684 1056 1685
+ 1056 51
+ 1037 1687
+ 1064 51
+ 1061 1689
= 1690 1100
= 1689 1
+ 51 1039
+ 1037 1693
spec 1684 1039 1685
+ 1039 51
+ 1037 1696
+ 1063 51
+ 1061 1698
= 1699 1100
= 1698 1
+ 51 1038
+ 113 1702
+ 128 1074
+ 51 129
= 1704 1705
spec 1108 51 1109
spec 1706 1038 1707
+ 1038 51
+ 113 1709
+ 1062 51
+ 128 1711
= 1712 129
spec 1560 51 1561
refl 1710
law 1715
subst 1713 1709 1702 1714 1716
spec 1584 51 1589
subst 1701 1710 1703 1717 1718
subst 1701 1703 1693 1708 1719
refl 1697
law 1721
subst 1700 1696 1693 1720 1722
spec 1598 51 1604
subst 1692 1697 1694 1723 1724
subst 1692 1694 1680 1695 1725
refl 1688
law 1727
subst 1691 1687 1680 1726 1728
spec 1613 51 1614
subst 1679 1688 1681 1729 1730
subst 1679 1681 1667 1686 1731
refl 1675
law 1733
subst 1678 1674 1667 1732 1734
spec 1623 51 1624
subst 1666 1675 1668 1735 1736
subst 1666 1668 1658 1673 1737
refl 1662
law 1739
subst 1665 1661 1658 1738 1740
spec 1633 51 1634
subst 1657 1662 1659 1741 1742
subst 1657 1659 1482 1660 1743
s 1059
= 1 1656
+ 1059 0
s 1747
+ 1067 0
s 1749
= 1750 185
add0 1059
law 1752
refl 1748
law 1754
subst 1751 1747 1059 1753 1755
addS 1059 0
law 1757
subst 1657 1748 1745 1756 1758
refl 1655
law 1760
subst 1746 1655 1745 1759 1761
= 862 185
= 861 1
+ 1037 1217
+ 1036 1765
+ 1766 1049
+ 1061 1062
+ 1061 1768
+ 1038 1769
+ 1770 1052
= 1771 1
+ 17 1057
+ 1036 1773
spec 1503 1057 1509
+ 1765 1049
+ 1036 1776
+ 1769 1052
+ 1038 1778
= 1779 1093
= 1778 1
+ 17 1056
+ 1037 1782
spec 1521 1056 1529
+ 1217 1049
+ 1037 1785
+ 1768 1052
+ 1061 1787
= 1788 1100
= 1787 1
+ 1037 1546
spec 1521 1039 1529
+ 1037 1549
+ 1061 1551
= 1794 1100
refl 1793
law 1796
subst 1795 1549 1546 1578 1797
+ 1768 1
+ 1061 1504
= 1799 1800
spec 1602 1038 1603
spec 1801 1049 1802
subst 1790 1793 1791 1798 1803
subst 1790 1791 1782 1792 1804
refl 1786
law 1806
subst 1789 1785 1782 1805 1807
+ 1769 1
+ 1061 1799
= 1809 1810
spec 1602 1217 1603
spec 1811 1049 1812
subst 1781 1786 1783 1808 1813
subst 1781 1783 1773 1784 1814
refl 1777
law 1816
subst 1780 1776 1773 1815 1817
+ 1770 1
+ 1038 1809
= 1819 1820
spec 1193 1765 1194
spec 1821 1049 1822
subst 1772 1777 1774 1818 1823
subst 1772 1774 1059 1775 1824
+ 1766 226
+ 1770 204
= 1827 1819
refl 1826
law 1829
subst 1828 226 1049 1465 1830
= 861 1652
= 211 1
* 1049 1049
* 1052 1052
= 1835 1
+ 1174 1217
spec 1188 1217 1195
+ 1282 1221
+ 1284 1224
= 1840 1
+ 1174 1221
+ 1177 1224
= 1843 1186
refl 1842
law 1845
subst 1844 1221 1217 1257 1846
= 1840 1261
refl 1839
law 1849
subst 1848 1282 1174 1301 1850
subst 1841 1842 1837 1847 1851
spec 1324 1049 1330
subst 1836 1839 1837 1852 1853
subst 1836 1837 1766 1838 1854
* 1049 226
* 1052 204
= 1857 1322
refl 1856
law 1859
subst 1858 226 1049 1465 1860
* 1 204
= 211 1862
refl 227
law 1864
subst 1863 226 1049 1465 1865
subst 1833 1856 1834 1861 1866
subst 1833 1834 1766 1855 1867
refl 896
law 1869
subst 1832 227 1766 1868 1870
subst 1764 1826 1767 1831 1871
subst 1764 1767 1059 1825 1872
refl 897
law 1874
subst 1763 896 1059 1873 1875
subst 1654 1745 1655 1762 1876
subst 1654 1655 1482 1744 1877
refl 1031
law 1879
subst 1653 897 1482 1878 1880
subst 1035 1646 1483 1651 1881
subst 1035 1483 1046 1645 1882
subst 1035 1046 1027 1481 1883
mp 1032 1033 1884
intro 1885
mp 1000 1030 1886
+ 215 1
= 1888 216
imp 1889 89
all 1890
imp 1891 89
= 992 215
imp 1893 89
all 1894
imp 1895 89
= 1006 227
imp 1897 89
all 1898
imp 1899 89
+ 227 1
= 1901 5
imp 1902 89
all 1903
imp 1904 89
imp 1905 1010
imp 1900 1906
* 794 794
+ 1908 1
= 1909 17
imp 1910 89
all 1911
imp 1912 89
= 1909 5
imp 1914 89
all 1915
imp 1916 89
imp 109 1917
imp 1913 1918
all 1919
spec 126 1027 326
spec 1920 229 1921
spec 1907 230 1922
= 783 226
imp 1924 89
all 1925
imp 1926 89
* 226 5
= 1006 1928
imp 1929 89
all 1930
imp 1931 89
imp 837 1932
imp 1927 1933
= 795 204
imp 1935 89
all 1936
imp 1937 89
* 794 17
+ 1939 1
* 204 5
= 1940 1941
imp 1942 89
all 1943
imp 1944 89
imp 109 1945
imp 1938 1946
all 1947
s 959
+ 1949 1
= 1950 113
imp 1951 89
all 1952
imp 1953 89
* 1949 17
+ 1955 1
= 1956 149
imp 1957 89
all 1958
imp 1959 89
imp 109 1960
imp 1954 1961
all 1962
all 1963
spec 158 690 326
spec 1964 8 1965
spec 1948 690 1966
spec 1934 8 1967
mp 210 1968 326
mp 210 1969 326
mp 1896 1923 1970
= 1901 602
imp 1972 89
all 1973
imp 1974 89
spec 103 229 326
spec 1975 5 1976
mp 1892 1971 1977
mp 996 1887 1978
mp 867 990 1979
intro 1980
gen 1981
gen 1982
gen 1983
gen 1984
mp 225 860 1985
intro 1986
s 113
+ 1988 1
= 1989 17
imp 1990 89
all 1991
imp 1992 89
spec 190 1 326
mp 184 1994 326
s 128
+ 1996 1
= 1997 113
imp 1998 89
all 1999
imp 2000 89
spec 1999 1 326
+ 1996 5
= 2003 1
= 1 134
refl 136
law 2006
subst 2005 136 17 326 2007
refl 17
law 2009
subst 258 17 136 2008 2010
= 2003 129
subst 260 5 185 326 390
+ 51 578
+ 113 185
+ 128 6
= 1 2016
= 2016 1
+ 128 1154
= 2019 1
+ 51 590
= 2021 1074
spec 1437 1 1438
refl 1424
law 2024
subst 2022 114 578 2023 2025
spec 1706 1 1707
subst 2020 1424 2014 2026 2027
= 2016 129
= 6 1
+ 1 51
spec 15 1 326
spec 14 51 2032
+ 5 51
= 1 2034
= 2034 1
+ 1 0
s 2037
+ 5 0
s 2039
= 2040 185
add0 1
law 2042
refl 2038
law 2044
subst 2041 2037 1 2043 2045
addS 1 0
law 2047
subst 2036 2038 185 2046 2048
refl 2031
law 2050
subst 2035 2031 185 2049 2051
subst 2030 2031 1074 2033 2052
refl 2015
law 2054
subst 2029 185 1074 2053 2055
subst 2018 1423 2014 2028 2056
subst 2017 2015 2014 2057 2055
+ 1421 1
+ 51 128
+ 2060 5
= 2061 1
+ 2060 1
= 2063 1705
spec 1158 113 1159
spec 2064 1 2065
subst 2062 1424 2014 2026 2066
= 2003 13
= 1996 1
= 1 1434
= 1434 1
+ 113 0
s 2072
+ 128 0
s 2074
= 2075 185
add0 113
law 2077
refl 2073
law 2079
subst 2076 2072 113 2078 2080
addS 113 0
law 2082
subst 2071 2073 1988 2081 2083
refl 1432
law 2085
subst 2070 1432 1988 2084 2086
subst 2069 1432 1421 1439 2087
refl 1989
law 2089
subst 2068 1988 1421 2088 2090
subst 2004 2059 2014 2067 2091
subst 2004 2014 2015 2058 2092
subst 2012 185 5 2013 2093
subst 2004 136 17 2011 2094
mp 1990 2002 2095
intro 2096
mp 2001 326 2097
intro 2098
gen 2099
mp 188 1995 2100
intro 2101
dne 2102
mp 1993 326 2103
intro 2104
= 113 114
subst 276 1 0 326 545
= 1 2072
+ 17 0
add0 17
law 2110
refl 2109
law 2112
subst 2108 2109 17 2111 2113
subst 2106 0 1 2107 2114
subst 348 25 5 326 2115
mp 37 326 2116
intro 2117
dne 2118
mp 1993 326 2119
intro 2120
mp 184 2105 2121
intro 2122
dne 2123
mp 1993 326 2124
intro 2125
gen 2126
mp 108 326 2127
intro 2128
dne 2129
intro 2130
intro 2131
gen 2132
gen 2133
mp 203 1987 2134
intro 2135
imp 178 89
= 8 160
imp 2138 89
all 2139
imp 2140 89
imp 2137 2141
all 2142
imp 198 2143
all 2144
imp 97 89
= 8 0
imp 2147 89
all 2148
imp 2149 89
imp 2146 2150
all 2151
ind 198
spec 97 1 326
mp 97 326 2154
intro 2155
dne 2156
intro 2157
gen 2158
mp 2152 2153 2159
= 25 1988
imp 2161 89
all 2162
imp 2163 89
= 8 1996
imp 2165 89
all 2166
imp 2167 89
= 8 113
imp 2169 89
all 2170
imp 2171 89
spec 167 1 326
spec 166 17 2173
imp 122 89
= 129 5
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
= 8 128
imp 2181 89
all 2182
imp 2183 89
imp 2180 2184
spec 2185 1 326
= 1997 5
imp 2187 89
all 2188
imp 2189 89
= 1997 6
imp 2191 89
all 2192
imp 2193 89
imp 2179 2194
spec 167 17 326
spec 2195 1 2196
mp 122 2197 326
subst 2190 185 5 2013 2198
mp 1993 326 2199
intro 2200
mp 2175 2186 2201
mp 2172 2174 2202
subst 2168 185 5 2013 2203
mp 2164 326 2204
intro 2205
gen 2206
mp 188 1995 2207
intro 2208
dne 2209
mp 2141 326 2210
intro 2211
= 8 1988
imp 2213 89
all 2214
imp 2215 89
spec 97 6 326
subst 2216 0 1 2107 2217
mp 2141 326 2218
intro 2219
mp 184 2212 2220
intro 2221
dne 2222
intro 2223
gen 2224
intro 2225
gen 2226
mp 2145 2160 2227
mp 199 2136 2228
intro 2229
= 185 0
imp 2231 89
= 6 185
imp 2233 89
all 2234
imp 2235 89
imp 2232 2236
imp 190 2237
all 2238
= 0 0
imp 2240 89
= 0 185
imp 2242 89
all 2243
imp 2244 89
imp 2241 2245
ind 190
refl 0
law 2248
mp 2240 326 2249
intro 2250
dne 2251
intro 2252
mp 2246 2247 2253
= 185 185
spec 2234 1 326
refl 185
law 2257
mp 2255 2256 2258
intro 2259
intro 2260
intro 2261
gen 2262
mp 2239 2254 2263
mp 191 2230 2264
intro 2265
= 161 17
imp 2267 89
all 2268
imp 2269 89
spec 173 5 326
= 1989 5
imp 2272 89
all 2273
imp 2274 89
imp 109 2275
imp 1993 2276
= 1997 17
imp 2278 89
all 2279
imp 2280 89
imp 109 2190
imp 2281 2282
all 2283
spec 126 6 326
spec 2284 1 2285
spec 2277 5 2286
mp 178 2287 326
spec 111 1 326
spec 110 5 2289
subst 260 5 1 326 390
mp 276 2290 2291
mp 196 2288 2292
mp 2270 2271 2293
intro 2294
intro 2295
gen 2296
gen 2297
mp 182 2266 2298
intro 2299
nz 1
law 2301
+ 5 185
= 2303 2039
+ 1 6
= 2305 2037
= 6 0
imp 2306 2307
+ 1 160
= 2309 13
= 160 5
imp 2310 2311
all 2312
spec 46 185 326
spec 2313 0 2314
spec 2308 5 2315
+ 17 6
= 2317 1
+ 160 5
= 2319 1
= 1 2109
add0 5
law 2322
refl 2039
law 2324
subst 2321 2039 5 2323 2325
subst 2320 5 2039 2326 326
+ 51 13
= 1 2319
+ 51 17
+ 2330 5
= 2331 1
+ 51 18
= 2333 1074
= 25 42
spec 15 5 326
spec 2335 1 2336
refl 1156
law 2338
subst 2334 8 13 2337 2339
+ 2330 1
+ 51 25
= 2341 2342
spec 1158 5 1159
spec 2343 1 2344
subst 2332 1156 2328 2340 2345
= 2319 13
= 160 1
spec 2335 51 2336
+ 17 51
= 1 2350
= 2350 1
s 2109
= 2353 185
refl 2040
law 2355
subst 2354 2039 5 2323 2356
addS 5 0
law 2358
subst 2352 2040 6 2357 2359
refl 2034
law 2361
subst 2351 2034 6 2360 2362
subst 2348 2034 1154 2349 2363
refl 7
law 2365
subst 2347 6 1154 2364 2366
subst 2320 1155 2328 2346 2367
subst 2329 7 2328 2368 2366
+ 5 1074
+ 17 1154
= 2371 1
+ 17 1074
= 2373 2342
+ 113 8
+ 5 114
= 2375 2376
all 2377
spec 34 5 326
spec 2378 51 2379
spec 2374 1 2380
subst 2372 1156 2328 2340 2381
= 2317 25
refl 2303
law 2384
subst 2383 185 1074 2053 2385
subst 2318 2370 2328 2382 2386
subst 2318 2328 7 2369 2387
subst 2318 7 2039 2327 2388
mp 2304 2316 2389
mp 2231 2302 2390
mp 89 326 2391
intro 2392
gen 2393
mp 171 326 2394
intro 2395
dne 2396
intro 2397
gen 2398
mp 174 2300 2399
intro 2400
= 1989 160
imp 2402 89
all 2403
imp 2404 89
spec 2403 1 326
+ 1988 5
= 2407 185
= 1 136
refl 25
law 2410
subst 2409 25 5 326 2411
subst 260 5 25 2412 390
= 2407 1
+ 51 42
s 25
s 136
= 1 2417
= 2417 1
+ 42 51
+ 5 113
+ 2421 51
= 2422 1
+ 1 2330
= 2370 1156
spec 34 1 326
spec 33 51 2426
spec 2425 17 2427
+ 1 2350
+ 5 1432
= 2430 8
= 114 578
spec 15 17 326
spec 2432 51 2433
refl 2429
law 2435
subst 2431 2350 2330 2434 2436
+ 2421 1
= 2438 2376
spec 23 1 326
spec 22 17 2440
spec 2439 51 2441
subst 2423 2429 2424 2437 2442
subst 2423 2424 2415 2428 2443
s 42
= 1 2422
+ 42 0
s 2447
+ 2421 0
s 2449
= 2450 185
add0 42
law 2452
refl 2448
law 2454
subst 2451 2447 42 2453 2455
addS 42 0
law 2457
subst 2423 2448 2445 2456 2458
refl 2420
law 2460
subst 2446 2420 2445 2459 2461
= 2417 185
spec 2432 1 2433
refl 2416
law 2465
subst 2463 25 42 2464 2466
subst 2419 2445 2420 2462 2467
subst 2419 2420 2415 2444 2468
subst 2418 2416 2415 2469 2466
+ 1421 5
= 2471 1
+ 51 136
= 2473 1074
refl 2342
law 2475
subst 2474 25 42 2464 2476
= 2059 1424
spec 1158 17 1159
spec 2478 1 2479
subst 2472 2342 2415 2477 2480
= 2407 13
= 1988 1
= 1 1432
= 1432 1
= 2073 185
refl 2353
law 2487
subst 2486 2109 17 2111 2488
addS 17 0
law 2490
subst 2485 2353 160 2489 2491
refl 2350
law 2493
subst 2484 2350 160 2492 2494
subst 2483 2350 2330 2434 2495
refl 161
law 2497
subst 2482 160 2330 2496 2498
subst 2414 2341 2415 2481 2499
subst 2414 2415 2416 2470 2500
subst 2408 25 5 2413 2501
mp 162 2406 2502
intro 2503
mp 2405 326 2504
intro 2505
gen 2506
mp 108 326 2507
intro 2508
dne 2509
intro 2510
gen 2511
gen 2512
mp 168 2401 2513
intro 2514
* 248 113
+ 2516 1
= 2517 147
imp 2518 89
all 2519
imp 2520 89
* 274 128
+ 2522 1
= 2523 2516
imp 2524 89
all 2525
imp 2526 89
* 5 113
+ 2528 1237
+ 2516 2529
= 2530 147
spec 2525 2529 326
* 17 128
+ 2533 64
+ 2522 2534
* 1 113
= 2535 2536
= 1 248
= 1 354
refl 692
law 2540
subst 2539 692 128 326 2541
refl 128
law 2543
subst 2538 128 692 2542 2544
* 354 5
+ 2533 2546
+ 2522 2547
* 354 1
= 2548 2549
= 1 590
subst 2551 114 17 326 595
subst 258 17 114 2552 2010
= 2548 1
* 1 248
* 113 248
+ 2528 2556
+ 2555 2557
+ 64 2558
* 692 114
* 354 590
= 1 2561
= 2561 1
+ 5 248
* 2564 578
+ 17 274
+ 5 128
* 2566 2567
= 2568 1
+ 64 2528
+ 2555 2556
+ 2570 2571
* 5 17
+ 2573 2533
* 5 274
* 128 274
+ 2575 2576
+ 2574 2577
= 2578 1
+ 2528 2571
+ 64 2580
+ 2533 2577
+ 2573 2582
+ 2573 1
= 2583 2584
+ 2575 1
+ 2533 2586
+ 2533 1
+ 2575 2588
= 2587 2589
+ 2556 8
+ 2556 1
+ 5 2592
= 2591 2593
all 2594
spec 34 2528 326
spec 2595 2555 2596
spec 2590 2556 2597
refl 2581
law 2599
subst 2585 2580 2558 2598 2600
+ 2574 1
+ 2573 2588
= 2602 2603
+ 1037 5
+ 2605 1
+ 1037 8
= 2606 2607
all 2608
spec 23 64 326
spec 2609 2528 2610
spec 2604 2571 2611
subst 2579 2581 2559 2601 2612
* 5 578
* 248 578
+ 2614 2615
* 17 2567
* 274 2567
+ 2617 2618
= 2619 1
+ 2570 2615
+ 2574 2618
= 2622 2602
= 2618 1
+ 1250 2516
* 274 5
+ 2626 2522
= 2627 1
+ 2555 2516
+ 2575 2522
= 2630 2586
* 274 1
* 1 274
= 2632 2633
spec 66 248 326
spec 2634 113 2635
refl 2629
law 2637
subst 2631 2516 2556 2636 2638
+ 1 2522
= 2627 2640
spec 2634 1 2635
refl 2625
law 2643
subst 2641 1250 2555 2642 2644
subst 2628 2629 2571 2639 2645
* 274 8
+ 2626 2632
= 2647 2648
* 273 8
* 273 5
* 273 1
+ 2651 2652
= 2650 2653
all 2654
spec 74 248 326
spec 2655 1 2656
spec 2649 113 2657
subst 2624 2625 2571 2646 2658
refl 2621
law 2660
subst 2623 2615 2571 2659 2661
+ 1 2618
= 2619 2663
= 2617 1
+ 59 2528
+ 69 2533
+ 1 2533
= 2667 2668
* 1 17
= 70 2670
spec 66 5 326
spec 2671 1 2672
refl 2666
law 2674
subst 2669 59 64 2673 2675
* 113 8
+ 149 1291
= 2677 2678
all 2679
spec 74 5 326
spec 2680 1 2681
spec 72 113 2682
subst 2665 2666 2570 2676 2683
refl 2616
law 2685
subst 2664 2614 2570 2684 2686
subst 2620 2621 2572 2662 2687
* 2566 1
+ 70 2632
= 2689 2690
* 136 1
+ 1291 59
= 2692 2693
all 2694
spec 80 5 326
spec 2695 248 2696
spec 2691 578 2697
subst 2569 2616 2572 2688 2698
subst 2569 2572 2559 2613 2699
* 2564 114
* 2566 590
= 2702 2689
refl 2701
law 2704
subst 2703 114 578 2023 2705
* 1 590
= 2561 2707
+ 274 1
+ 1 274
= 2709 2710
spec 15 248 326
spec 2711 5 2712
refl 2560
law 2714
subst 2708 692 2564 2713 2715
subst 2563 2701 2565 2706 2716
subst 2563 2565 2559 2700 2717
subst 2562 2560 2559 2718 2715
+ 2555 2528
+ 64 2720
+ 2556 2721
+ 2575 2533
+ 2573 2723
+ 2576 2724
= 2725 1
+ 2556 2720
+ 64 2727
+ 2576 2723
+ 2573 2729
= 2730 2584
= 2729 1
+ 2556 2528
+ 2555 2733
+ 2576 2533
+ 2575 2735
= 2736 2586
+ 2576 1
+ 1 2576
= 2738 2739
spec 15 2556 326
spec 2740 2528 2741
refl 2734
law 2743
subst 2737 2733 2557 2742 2744
+ 2576 2586
+ 2575 2738
= 2746 2747
* 248 273
+ 2749 8
+ 2749 1
+ 5 2751
= 2750 2752
all 2753
spec 34 2556 326
spec 2754 2555 2755
spec 2748 2528 2756
subst 2732 2734 2558 2745 2757
refl 2728
law 2759
subst 2731 2727 2558 2758 2760
+ 2576 2584
+ 2573 2738
= 2762 2763
spec 2754 64 2755
spec 2764 2720 2765
subst 2726 2728 2559 2761 2766
* 692 1
+ 2528 2768
+ 2556 2769
+ 2576 2547
= 2771 2738
= 2547 1
+ 64 2555
+ 2528 2774
+ 2573 2575
+ 2533 2776
= 2777 1
+ 2528 2555
+ 64 2779
+ 2533 2575
+ 2573 2781
= 2782 2584
= 2588 2668
spec 15 2528 326
spec 2784 2555 2785
refl 2780
law 2787
subst 2783 2779 2720 2786 2788
+ 2533 2584
= 2790 2603
spec 2595 64 2596
spec 2791 2555 2792
subst 2778 2780 2721 2789 2793
= 2547 2588
= 2546 1
* 2564 1
* 2566 5
= 2798 1
+ 59 1250
+ 69 2626
= 2801 1
+ 64 1250
+ 2573 2626
= 2804 2584
refl 2803
law 2806
subst 2805 1250 2555 2642 2807
+ 1 2626
= 2801 2809
refl 2800
law 2811
subst 2810 59 64 2673 2812
subst 2802 2803 2774 2808 2813
spec 2691 1 2697
subst 2799 2800 2774 2814 2815
= 2546 64
refl 2768
law 2818
subst 2817 692 2564 2713 2819
subst 2796 2797 2774 2816 2820
refl 2769
law 2822
subst 2795 2768 2774 2821 2823
subst 2773 2775 2721 2794 2824
refl 2770
law 2826
subst 2772 2769 2721 2825 2827
+ 1 2547
= 2548 2829
+ 2516 2769
refl 2831
law 2832
subst 2830 2516 2556 2636 2833
subst 2554 2770 2722 2828 2834
subst 2554 2722 2559 2767 2835
subst 2554 2559 2560 2719 2836
subst 2550 114 17 2553 2837
subst 2537 692 128 2545 2838
mp 2531 2532 2839
intro 2840
mp 2527 326 2841
intro 2842
gen 2843
mp 117 326 2844
intro 2845
dne 2846
mp 2521 326 2847
intro 2848
gen 2849
mp 132 326 2850
intro 2851
dne 2852
intro 2853
intro 2854
gen 2855
gen 2856
gen 2857
gen 2858
mp 159 2515 2859
intro 2860
+ 343 1
= 2862 134
imp 2863 89
all 2864
imp 2865 89
+ 286 1
= 2867 343
imp 2868 89
all 2869
imp 2870 89
+ 343 8
= 2872 134
spec 2869 8 326
+ 286 18
= 2875 578
+ 354 1
= 2875 2877
= 2875 1
+ 113 248
+ 5 2880
+ 1 2881
+ 692 114
+ 354 590
= 1 2884
= 2884 1
+ 2564 578
+ 2566 2567
= 2888 1
+ 1 2880
+ 5 2890
spec 2378 1 2379
spec 32 2880 2892
+ 248 578
+ 5 2894
+ 274 2567
+ 17 2896
= 2897 25
= 2896 1
+ 1 343
+ 5 286
= 2901 8
spec 2711 113 2712
refl 2900
law 2904
subst 2902 343 2880 2903 2905
+ 274 8
+ 5 2709
= 2907 2908
+ 273 8
+ 5 416
= 2910 2911
all 2912
spec 34 248 326
spec 2913 1 2914
spec 2909 113 2915
subst 2899 2900 2890 2906 2916
refl 2895
law 2918
subst 2898 2894 2890 2917 2919
+ 2566 1
+ 17 2709
= 2921 2922
+ 136 1
= 2924 2375
all 2925
spec 23 5 326
spec 2926 248 2927
spec 2923 578 2928
subst 2889 2895 2891 2920 2929
subst 2889 2891 2882 2893 2930
+ 2564 114
+ 2566 590
= 2933 2921
refl 2932
law 2935
subst 2934 114 578 2023 2936
+ 1 590
= 2884 2938
refl 2883
law 2940
subst 2939 692 2564 2713 2941
subst 2886 2932 2887 2937 2942
subst 2886 2887 2882 2931 2943
subst 2885 2883 2882 2944 2941
+ 2880 13
+ 128 274
+ 5 17
+ 2947 2948
= 2949 1
+ 1 2564
+ 113 2951
+ 5 2566
+ 128 2953
= 2954 1
+ 113 2564
+ 1 2956
+ 128 2566
+ 5 2958
= 2959 8
+ 128 25
+ 17 129
= 2961 2962
spec 1108 5 1109
spec 2963 248 2964
refl 2957
law 2966
subst 2960 2956 2881 2965 2967
spec 1108 1 1109
spec 1427 2564 2969
subst 2955 2957 2882 2968 2970
+ 248 13
+ 113 2972
+ 274 2948
+ 128 2974
= 2975 129
= 2974 1
+ 1 692
+ 5 354
= 2979 8
refl 2978
law 2981
subst 2980 692 2564 2713 2982
spec 2909 5 2915
subst 2977 2978 2951 2983 2984
refl 2973
law 2986
subst 2976 2972 2951 2985 2987
+ 2947 1
+ 128 2709
= 2989 2990
spec 1587 248 1588
spec 2991 13 2992
subst 2950 2973 2952 2988 2993
subst 2950 2952 2882 2971 2994
+ 2880 8
+ 2947 18
= 2997 2989
refl 2996
law 2999
subst 2998 8 13 2337 3000
+ 1 18
= 2875 3002
refl 2872
law 3004
subst 3003 343 2880 2903 3005
subst 2879 2996 2946 3001 3006
subst 2879 2946 2882 2995 3007
subst 2879 2882 2883 2945 3008
subst 2878 114 17 2553 3009
subst 2876 692 128 2545 3010
mp 2873 2874 3011
intro 3012
mp 2871 326 3013
intro 3014
gen 3015
mp 117 326 3016
intro 3017
dne 3018
mp 2866 326 3019
intro 3020
gen 3021
mp 132 326 3022
intro 3023
dne 3024
intro 3025
intro 3026
gen 3027
gen 3028
gen 3029
gen 3030
mp 146 2861 3031
intro 3032
= 129 17
imp 3034 89
all 3035
imp 3036 89
= 932 113
imp 3038 89
all 3039
imp 3040 89
= 1141 17
spec 3039 8 326
+ 248 18
= 3044 1
= 3044 13
+ 248 17
= 1 3047
refl 590
law 3049
subst 3048 590 113 326 3050
subst 372 113 590 3051 380
+ 1 2567
+ 3047 5
= 1 3054
= 3054 1
+ 2567 1
+ 17 248
+ 3058 5
= 3059 1
+ 5 581
spec 32 128 2892
+ 17 692
= 3063 25
= 932 500
spec 15 128 326
spec 3065 1 3066
refl 1426
law 3068
subst 3064 129 581 3067 3069
+ 3058 1
+ 17 932
= 3071 3072
spec 2926 128 2927
spec 3073 1 3074
subst 3060 1426 3061 3070 3075
subst 3060 3061 3053 3062 3076
= 3054 13
spec 3065 5 3066
refl 1140
law 3080
subst 3078 590 2567 3079 3081
subst 3056 3057 3053 3077 3082
subst 3055 1140 3053 3083 3081
+ 128 13
+ 248 2948
= 3086 1
+ 5 3047
= 3088 8
refl 2938
law 3090
subst 3089 590 2567 3079 3091
all 2909
spec 34 128 326
spec 3093 1 3094
spec 1107 5 3095
subst 3087 2938 3053 3092 3096
= 3044 932
refl 1141
law 3099
subst 3098 8 13 2337 3100
subst 3045 3085 3053 3097 3101
subst 3045 3053 1140 3084 3102
subst 3046 590 113 3052 3103
subst 3045 114 17 2553 3104
mp 3042 3043 3105
intro 3106
mp 3041 326 3107
intro 3108
gen 3109
mp 117 326 3110
intro 3111
dne 3112
mp 3037 326 3113
intro 3114
gen 3115
mp 117 326 3116
intro 3117
dne 3118
intro 3119
intro 3120
gen 3121
gen 3122
gen 3123
mp 127 3033 3124
intro 3125
= 2039 1
spec 107 0 326
= 2109 1
subst 3129 5 1 326 2323
mp 3127 3128 3130
intro 3131
intro 3132
gen 3133
gen 3134
mp 112 3126 3135
intro 3136
= 8 8
spec 100 1 326
mp 3138 3139 624
intro 3140
gen 3141
gen 3142
mp 104 3137 3143
intro 3144
spec 95 1 326
spec 3 1 326
mp 3 3146 3147
intro 3148
gen 3149
mp 98 3145 3150
intro 3151
= 2037 1
spec 90 0 326
mp 3153 3154 2043
intro 3155
gen 3156
mp 93 3152 3157
intro 3158
* 69 185
* 5 185
* 17 3161
= 3160 3162
imp 84 3163
all 3164
* 59 0
* 1 0
* 5 3167
= 3166 3168
ind 84
* 69 0
= 3171 1
= 0 1
* 5 0
* 17 0
= 3175 70
= 1 3174
mul0 1
law 3178
refl 3167
law 3180
subst 3177 3167 0 3179 3181
refl 3174
law 3183
subst 3176 0 3167 3182 3184
= 1 3175
mul0 5
law 3187
subst 3186 3174 0 3188 3184
subst 3173 3174 3168 3185 3189
mul0 59
law 3191
subst 3172 0 3168 3190 3192
mp 3169 3170 3193
* 1231 6
= 3195 1
+ 82 69
* 1231 5
+ 3198 1231
= 3199 1
+ 83 69
* 113 69
+ 3202 1231
= 3203 1
+ 59 5
* 17 3205
+ 69 17
* 113 3207
= 3208 1291
* 17 6
= 1 3210
mulS 5 1
law 3212
refl 3161
law 3214
subst 3211 3161 3205 3213 3215
refl 3206
law 3217
subst 3209 3205 3161 3216 3218
= 1 3208
+ 69 1
* 113 3221
+ 3202 1291
= 3222 3223
spec 1298 59 1299
spec 3224 5 3225
subst 3220 3206 3201 3226 3218
subst 3204 3206 3162 3219 3227
+ 1 1231
= 3199 3229
refl 3197
law 3231
subst 3230 82 83 326 3232
subst 3200 3201 3162 3228 3233
mulS 69 1
law 3235
subst 3196 3197 3162 3234 3236
intro 3237
gen 3238
mp 3165 3194 3239
gen 3240
gen 3241
mp 87 3159 3242
intro 3243
= 1928 1
* 1 18
* 5 226
= 3247 1
+ 2670 64
+ 2528 2573
= 3250 1
+ 70 64
+ 149 2573
+ 149 1
= 3253 3254
spec 66 1 326
spec 65 5 3256
refl 3252
law 3258
subst 3255 64 59 3257 3259
+ 1 2573
= 3250 3261
spec 65 17 3256
refl 3249
law 3264
subst 3262 2670 70 3263 3265
subst 3251 3252 77 3260 3266
* 5 114
+ 2528 59
= 3268 3269
spec 74 1 326
spec 73 17 3271
spec 3270 5 3272
subst 3248 3249 77 3267 3273
* 226 1
* 1 226
= 3275 3276
spec 66 18 326
spec 3277 1 3278
subst 3245 3246 77 3274 3279
gen 3280
gen 3281
gen 3282
mp 81 3244 3283
intro 3284
* 17 2303
* 17 185
+ 69 3287
= 3286 3288
imp 72 3289
all 3290
* 5 2037
+ 59 3174
= 3292 3293
ind 72
* 17 2039
= 3296 1
= 69 1
+ 59 0
+ 69 0
= 3300 3221
refl 3299
law 3302
subst 3301 0 3174 3189 3303
= 1 3300
add0 59
law 3306
subst 3305 3299 59 3307 3303
subst 3298 3299 3293 3304 3308
= 3296 70
refl 3292
law 3311
subst 3310 2037 1 2043 3312
subst 3297 59 3293 3309 3313
mp 3294 3295 3314
* 113 2317
= 3316 1
* 17 9
* 113 684
= 3319 1
+ 68 17
* 113 18
+ 3322 113
= 3323 1
+ 71 17
+ 1231 149
+ 3326 113
= 3327 1
+ 70 17
+ 69 3329
+ 149 113
+ 1231 3331
+ 1231 1
= 3332 3333
* 113 6
= 1 3335
mulS 17 1
law 3337
refl 3287
law 3339
subst 3336 3287 3329 3338 3340
refl 3330
law 3342
subst 3334 3329 3287 3341 3343
+ 3326 1
+ 1231 3254
= 3345 3346
+ 1233 5
+ 3348 1
+ 1233 8
= 3349 3350
all 3351
spec 23 69 326
spec 3352 70 3353
spec 3347 17 3354
subst 3328 3330 3288 3344 3355
= 3323 578
refl 3321
law 3358
subst 3357 68 71 326 3359
subst 3324 3325 3288 3356 3360
mulS 17 8
law 3362
subst 3320 3321 3288 3361 3363
= 3316 1291
addS 5 1
law 3366
refl 3286
law 3368
subst 3365 2303 9 3367 3369
subst 3317 3318 3288 3364 3370
intro 3371
gen 3372
mp 3291 3315 3373
gen 3374
gen 3375
mp 75 3285 3376
intro 3377
* 185 5
= 3161 3379
imp 65 3380
all 3381
= 3167 48
ind 65
= 3174 1
* 0 5
= 1 3386
spec 49 1 326
refl 48
law 3389
subst 3387 48 0 3388 3390
subst 3385 0 48 3391 3179
mp 3383 3384 3392
= 3210 1
= 3207 1
+ 64 5
* 6 17
= 1 3397
spec 62 1 326
spec 61 5 3399
refl 3379
law 3401
subst 3398 3379 3396 3400 3402
= 3207 42
refl 3205
law 3405
subst 3404 59 64 326 3406
subst 3395 3396 3379 3403 3407
subst 3394 3205 3379 3408 3213
intro 3409
gen 3410
mp 3382 3393 3411
gen 3412
mp 67 3378 3413
intro 3414
* 6 185
+ 3161 185
= 3416 3417
imp 61 3418
all 3419
* 185 0
+ 3167 0
= 3421 3422
ind 61
* 6 0
= 3425 1
+ 3174 0
= 1 3427
add0 3167
law 3429
refl 3422
law 3431
subst 3428 3422 3167 3430 3432
subst 3173 3167 3422 3433 3182
mul0 185
law 3435
subst 3426 0 3422 3434 3436
mp 3423 3424 3437
* 160 6
= 3439 1
+ 58 6
* 160 5
+ 3442 160
= 3443 1
+ 60 6
+ 69 5
+ 3446 160
= 3447 1
+ 60 5
s 3449
+ 3446 17
s 3451
= 3452 1
+ 3205 1
s 3454
+ 3207 5
s 3456
= 3457 1
+ 3205 185
+ 3207 6
= 3460 2305
refl 3459
law 3462
subst 3461 3205 3161 3216 3463
= 1 3460
addS 3205 1
law 3466
subst 3465 3459 3455 3467 3463
subst 3458 3459 3417 3464 3468
= 3452 185
+ 3446 1
+ 3221 5
= 3471 3472
+ 1231 5
+ 3474 1
+ 3333 5
= 3475 3476
all 3477
spec 29 59 326
spec 3478 1 3479
spec 3473 5 3480
refl 3450
law 3482
subst 3470 3449 3454 3481 3483
subst 3453 3455 3417 3469 3484
addS 60 5
law 3486
subst 3448 3450 3417 3485 3487
= 3443 2309
refl 3441
law 3490
subst 3489 58 60 326 3491
subst 3444 3445 3417 3488 3492
mulS 6 1
law 3494
subst 3440 3441 3417 3493 3495
intro 3496
gen 3497
mp 3420 3438 3498
gen 3499
mp 63 3415 3500
intro 3501
* 51 185
= 3503 185
imp 56 3504
all 3505
* 51 0
= 3507 0
ind 56
mul0 51
law 3510
mp 3508 3509 3511
* 51 6
= 3513 1
+ 55 51
+ 1374 51
= 3516 1
+ 55 0
s 3518
+ 1374 0
s 3520
= 3521 1
s 55
s 1374
= 3524 185
refl 3523
law 3526
subst 3525 55 1 326 3527
= 3521 185
add0 55
law 3530
refl 3519
law 3532
subst 3529 3518 55 3531 3533
subst 3522 3523 185 3528 3534
addS 55 0
law 3536
subst 3517 3519 185 3535 3537
mulS 51 1
law 3539
subst 3514 3515 185 3538 3540
intro 3541
gen 3542
mp 3506 3512 3543
mp 57 3502 3544
intro 3545
* 5 51
= 3547 1
+ 3167 1
+ 3174 5
= 3550 1
= 3550 13
refl 3549
law 3553
subst 3552 3167 0 3179 3554
subst 3551 2 1 3147 3555
mulS 1 0
law 3557
subst 3548 3549 1 3556 3558
gen 3559
mp 54 3546 3560
intro 3561
* 0 185
= 3563 0
imp 49 3564
all 3565
* 0 0
= 3567 0
ind 49
mul0 0
law 3570
mp 3568 3569 3571
* 0 6
= 3573 1
+ 48 0
+ 3386 0
= 3576 1
add0 48
law 3578
subst 3577 48 0 326 3579
mulS 0 1
law 3581
subst 3574 3575 0 3580 3582
intro 3583
gen 3584
mp 3566 3572 3585
mp 50 3562 3586
intro 3587
= 114 25
imp 3589 311
= 129 8
imp 3591 583
all 3592
spec 40 17 326
spec 3593 5 3594
spec 3590 1 3595
= 136 1
= 2421 1
spec 14 5 2032
subst 3598 13 8 3599 326
subst 3597 42 8 3600 2464
mp 36 3596 3601
intro 3602
gen 3603
gen 3604
gen 3605
mp 47 3588 3606
intro 3607
+ 17 185
= 3609 2303
imp 3610 37
imp 38 3611
all 3612
= 2039 2037
imp 3614 105
ind 38
subst 3129 2037 1 2043 326
subst 239 2039 1 3617 2326
intro 3618
mp 3615 3616 3619
= 2416 9
inj 25 8
law 3622
+ 113 6
= 3624 1
subst 3625 2303 9 3367 326
= 1 3624
addS 17 1
law 3628
refl 3609
law 3630
subst 3627 3609 2416 3629 3631
subst 2419 3609 9 3626 3632
mp 3621 3623 3633
mp 36 326 3634
intro 3635
intro 3636
gen 3637
mp 3613 3620 3638
gen 3639
gen 3640
mp 41 3608 3641
intro 3642
+ 113 18
= 3644 1
+ 226 5
= 3646 1
+ 2948 1
+ 1049 1
+ 17 114
= 3649 3650
spec 2926 17 2927
spec 3651 1 3652
= 3646 13
spec 2432 5 2433
refl 19
law 3656
subst 3654 18 2948 3655 3657
subst 3647 3648 31 3653 3658
= 1 3646
+ 113 25
= 729 3661
spec 1143 5 1144
spec 3662 1 3663
subst 3660 19 20 3664 3657
subst 3645 19 31 3659 3665
gen 3666
gen 3667
gen 3668
mp 35 3643 3669
intro 3670
+ 17 13
+ 136 17
= 1 3673
spec 1143 1 1144
spec 2925 5 3675
refl 26
law 3677
subst 3674 26 3672 3676 3678
= 3644 114
refl 20
law 3681
subst 3680 8 13 2337 3682
subst 3645 3672 26 3679 3683
subst 3647 20 26 3684 3664
gen 3685
gen 3686
gen 3687
mp 30 3671 3688
intro 3689
+ 18 185
+ 17 2303
= 3691 3692
imp 21 3693
all 3694
+ 8 0
+ 5 2037
= 3696 3697
ind 21
+ 18 0
= 3700 1
= 18 25
= 1 2039
refl 2037
law 3704
subst 3703 2037 1 2043 3705
subst 3702 1 2037 3706 624
add0 8
law 3708
subst 3701 8 3697 3707 3709
mp 3698 3699 3710
+ 226 6
= 3712 1
s 19
s 3646
= 3715 1
s 20
s 3644
= 3718 1
+ 17 9
+ 113 684
= 3721 114
= 1 2317
subst 3723 2303 9 3367 2385
refl 3720
law 3725
subst 3722 9 2303 3724 3726
= 1 3721
addS 17 8
law 3729
subst 3728 3720 3717 3730 3726
subst 3719 3720 3692 3727 3731
= 3715 185
refl 3714
law 3734
subst 3733 19 20 326 3735
subst 3716 3717 3692 3732 3736
addS 18 1
law 3738
subst 3713 3714 3692 3737 3739
intro 3740
gen 3741
mp 3695 3711 3742
gen 3743
gen 3744
mp 24 3690 3745
intro 3746
+ 185 5
= 2303 3748
imp 14 3749
all 3750
= 2037 2
ind 14
+ 0 5
= 1 3754
refl 2
law 3756
subst 3755 2 1 3147 3757
subst 3127 1 2 3758 2043
mp 3752 3753 3759
= 684 1
s 13
+ 6 17
= 1 3763
spec 11 1 326
spec 10 5 3765
refl 3748
law 3767
subst 3764 3748 3762 3766 3768
= 684 185
refl 9
law 3771
subst 3770 8 13 326 3772
subst 3761 3762 3748 3769 3773
subst 2318 9 3748 3774 3367
intro 3775
gen 3776
mp 3751 3760 3777
gen 3778
mp 16 3747 3779
intro 3780
+ 6 185
s 2303
= 3782 3783
imp 10 3784
all 3785
+ 185 0
= 3787 2038
ind 10
+ 6 0
= 3790 1
subst 2233 1 2037 3706 2258
add0 185
law 3793
subst 3791 185 2038 3792 3794
mp 3788 3789 3795
+ 160 6
= 3797 1
s 7
s 2319
= 3800 1
s 9
s 684
= 3803 185
refl 3802
law 3805
subst 3804 9 2303 3724 3806
= 3800 185
refl 3799
law 3809
subst 3808 7 9 326 3810
subst 3801 3802 3783 3807 3811
addS 6 1
law 3813
subst 3798 3799 3783 3812 3814
intro 3815
gen 3816
mp 3786 3796 3817
gen 3818
mp 12 3781 3819
intro 3820
+ 0 185
= 3822 185
imp 3 3823
all 3824
+ 0 0
= 3826 0
ind 3
add0 0
law 3829
mp 3827 3828 3830
+ 0 6
= 3832 1
s 2
s 3754
= 3835 185
refl 3834
law 3837
subst 3836 2 1 326 3838
addS 0 1
law 3840
subst 3833 3834 185 3839 3841
intro 3842
gen 3843
mp 3825 3831 3844
mp 4 3821 3845"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = n1) → (n4 = n2)) → ((((n0 = n1) → False) → (n4 = n3)) → False)) → False) → (((((n0 = n1) → (n5 = n2)) → ((((n0 = n1) → False) → (n5 = n3)) → False)) → False) → (n4 = n5))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n2 = n3) → (n6 = n4)) → ((((n2 = n3) → False) → (n6 = n5)) → False)) → False) → (((((n0 = n1) → (n7 = n6)) → ((((n0 = n1) → False) → (n7 = n5)) → False)) → False) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) → (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5)) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (((n0 = n1) → ((n2 = n3) → False)) → False)) → (((((n0 = n1) → ((n2 = n3) → False)) → False) → ((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1))) → False)) → False))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = n1) → (n4 = n2)) ∧ (((n0 = n1) → False) → (n4 = n3))) → ((((n0 = n1) → (n5 = n2)) ∧ (((n0 = n1) → False) → (n5 = n3))) → (n4 = n5))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n2 = n3) → (n6 = n4)) ∧ (((n2 = n3) → False) → (n6 = n5))) → ((((n0 = n1) → (n7 = n6)) ∧ (((n0 = n1) → False) → (n7 = n5))) → ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → (n7 = n4)) ∧ ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → False) → (n7 = n5))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)) → ((n0 = n1) ∧ (n2 = n3))) ∧ (((n0 = n1) ∧ (n2 = n3)) → ((((n0 + n2) * (n0 + n2)) + n0) = (((n1 + n3) * (n1 + n3)) + n1)))))))))) :=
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
