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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
= 18 12
imp 19 7
all 20
imp 21 7
v n3
= 11 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 22 28
imp 10 29
all 30
= 3 1
imp 32 7
= 3 5
imp 33 34
imp 16 35
all 36
imp 37 7
imp 10 38
imp 39 7
imp 31 40
imp 16 41
imp 10 42
all 43
all 44
* 2 3
= 46 5
imp 47 7
all 48
imp 49 7
imp 50 7
s 2
= 18 52
imp 53 7
all 54
imp 55 7
imp 16 7
imp 56 57
imp 10 58
all 59
imp 51 60
all 61
v n4
= 18 63
imp 64 7
all 65
imp 66 7
imp 67 28
imp 10 68
all 69
imp 67 57
imp 10 71
all 72
imp 70 73
imp 16 74
all 75
all 76
all 77
+ 52 3
= 79 5
imp 80 7
all 81
imp 82 7
+ 46 1
= 5 84
imp 85 7
all 86
imp 87 7
+ 12 2
= 18 89
imp 90 7
all 91
imp 92 7
imp 93 28
imp 10 94
all 95
imp 57 96
imp 31 97
imp 88 98
imp 83 99
all 100
all 101
= 4 23
imp 103 7
all 104
imp 105 7
= 11 63
imp 107 7
all 108
imp 109 7
= 3 23
imp 33 111
imp 110 112
all 113
imp 114 7
imp 106 115
imp 116 7
* 12 5
= 118 23
* 23 3
= 120 12
imp 121 7
all 122
imp 123 7
imp 124 7
* 5 5
* 126 3
= 127 63
imp 128 7
all 129
imp 130 7
= 127 12
imp 132 7
all 133
imp 134 7
imp 131 135
imp 125 136
imp 119 137
imp 40 138
imp 117 139
all 140
all 141
all 142
all 143
= 5 0
imp 145 7
s 12
+ 147 3
= 148 126
imp 149 7
all 150
imp 151 7
= 127 23
imp 153 7
all 154
imp 155 7
imp 156 7
imp 40 157
all 158
imp 31 159
imp 152 160
imp 146 161
all 162
all 163
imp 158 7
imp 165 7
all 166
imp 167 7
imp 135 168
imp 33 169
all 170
all 171
= 12 0
= 3 0
imp 173 174
+ 1 3
= 176 23
imp 177 7
all 178
imp 179 7
* 23 5
+ 181 3
= 182 12
imp 183 7
imp 67 184
imp 185 7
imp 186 7
all 187
imp 188 7
imp 180 189
imp 190 7
imp 175 191
imp 192 7
* 12 3
= 194 5
imp 193 195
imp 124 196
all 197
all 198
all 199
= 4 2
imp 201 7
all 202
imp 203 7
= 11 2
imp 205 7
all 206
imp 207 7
= 3 2
imp 33 209
imp 208 210
all 211
imp 212 7
imp 204 213
imp 214 7
= 4 12
imp 216 7
all 217
imp 218 7
= 3 12
imp 33 220
imp 27 221
all 222
imp 223 7
imp 219 224
imp 225 7
imp 195 7
all 227
imp 228 7
= 5 3
imp 229 230
imp 230 229
imp 232 7
imp 231 233
imp 234 7
imp 40 235
imp 226 236
all 237
all 238
imp 239 7
imp 215 240
imp 241 7
imp 242 7
imp 200 243
imp 244 7
imp 245 7
imp 172 246
imp 247 7
imp 248 7
imp 164 249
imp 250 7
imp 251 7
imp 144 252
imp 253 7
imp 254 7
imp 102 255
imp 256 7
imp 257 7
imp 78 258
imp 259 7
imp 260 7
imp 62 261
imp 262 7
imp 263 7
imp 45 264
imp 265 7"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 48 5
imp 246 89
all 247
imp 248 89
imp 249 206
all 250
+ 51 1
= 252 5
imp 253 89
all 254
imp 255 89
= 25 69
imp 257 89
all 258
imp 259 89
imp 256 260
all 261
all 262
= 70 5
imp 264 89
all 265
imp 266 89
imp 207 123
imp 267 268
all 269
all 270
* 127 1
= 272 17
imp 273 89
all 274
imp 275 89
= 272 5
imp 277 89
all 278
imp 279 89
imp 267 280
imp 276 281
all 282
all 283
all 284
s 51
+ 286 1
= 287 5
imp 288 89
all 289
imp 290 89
= 59 17
imp 292 89
all 293
imp 294 89
= 7 17
imp 296 89
all 297
imp 298 89
= 59 127
imp 300 89
all 301
imp 302 89
imp 303 89
imp 299 304
imp 291 305
all 306
= 1 51
imp 308 89
= 1 5
imp 309 310
imp 295 311
all 312
imp 313 89
imp 291 314
imp 315 89
imp 307 316
imp 295 317
imp 291 318
all 319
all 320
imp 188 123
all 322
all 323
* 286 1
= 325 5
imp 326 89
all 327
imp 328 89
imp 329 89
s 286
= 7 331
imp 332 89
all 333
imp 334 89
imp 295 89
imp 335 336
imp 291 337
all 338
imp 330 339
all 340
= 7 142
imp 342 89
all 343
imp 344 89
imp 345 304
imp 291 346
all 347
imp 345 336
imp 291 349
all 350
imp 348 351
imp 295 352
all 353
all 354
all 355
imp 215 299
all 357
all 358
imp 201 89
imp 360 219
all 361
all 362
+ 331 1
= 364 5
imp 365 89
all 366
imp 367 89
+ 325 51
= 5 369
imp 370 89
all 371
imp 372 89
+ 17 286
= 7 374
imp 375 89
all 376
imp 377 89
imp 378 304
imp 291 379
all 380
imp 336 381
imp 307 382
imp 373 383
imp 368 384
all 385
all 386
imp 231 89
all 388
imp 389 89
imp 390 206
all 391
imp 295 295
imp 102 393
all 394
imp 395 89
imp 92 396
imp 397 89
imp 398 89
imp 102 399
imp 400 89
all 401
imp 256 212
all 403
= 252 6
imp 405 89
all 406
imp 407 89
all 408
s 127
= 7 410
imp 411 89
all 412
imp 413 89
* 410 1
+ 415 5
= 416 17
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
all 424
imp 425 89
all 426
all 427
= 7 127
imp 429 89
all 430
imp 431 89
+ 69 1
= 433 127
imp 434 89
imp 432 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 256 443
all 444
all 445
= 17 0
= 1 127
imp 447 448
= 252 127
imp 450 89
all 451
imp 452 89
+ 272 5
= 454 142
imp 455 89
all 456
imp 457 89
imp 458 89
imp 432 459
imp 460 89
imp 453 461
imp 462 89
imp 449 463
imp 464 89
imp 437 465
all 466
all 467
all 468
all 469
= 5 0
= 1 17
imp 471 472
= 252 17
imp 474 89
all 475
imp 476 89
+ 70 5
= 478 127
imp 479 89
all 480
imp 481 89
imp 482 89
imp 299 483
imp 484 89
imp 477 485
imp 486 89
imp 473 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 59 142
imp 495 89
all 496
imp 497 89
imp 303 295
imp 498 499
all 500
imp 501 89
imp 295 502
imp 503 89
imp 504 89
imp 303 505
imp 506 89
imp 498 295
imp 303 508
all 509
imp 510 89
imp 303 511
imp 512 89
imp 513 89
imp 295 514
imp 515 89
imp 507 516
all 517
all 518
all 519
= 272 18
imp 521 89
all 522
imp 523 89
imp 524 280
imp 276 525
all 526
all 527
all 528
imp 524 276
imp 280 530
all 531
all 532
all 533
+ 17 163
+ 0 272
= 535 536
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 267
all 544
all 545
v n5
* 547 5
+ 142 548
* 547 1
+ 127 550
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
+ 127 548
+ 17 550
= 559 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
= 549 560
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 567 574
imp 558 575
all 576
all 577
all 578
all 579
* 142 5
+ 127 581
* 142 1
+ 17 583
= 582 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
+ 17 581
+ 127 583
= 592 593
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 591 600
all 601
all 602
all 603
= 583 127
imp 605 89
all 606
imp 607 89
imp 591 567
imp 608 609
all 610
all 611
all 612
all 613
imp 267 543
all 615
all 616
= 59 547
imp 618 89
all 619
imp 620 89
imp 621 295
imp 498 622
all 623
imp 624 89
imp 498 625
imp 626 89
imp 627 89
imp 303 628
imp 629 89
imp 303 622
all 631
imp 632 89
imp 498 633
imp 634 89
imp 635 89
imp 295 636
imp 637 89
imp 630 638
imp 558 639
all 640
all 641
all 642
all 643
imp 447 471
* 127 17
+ 646 1
= 647 142
imp 648 89
imp 345 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 453 654
imp 655 89
imp 645 656
imp 657 89
imp 437 658
all 659
all 660
all 661
all 662
imp 471 206
imp 477 440
imp 665 89
imp 664 666
imp 667 89
imp 668 89
all 669
imp 670 89
all 671
all 672
s 142
+ 674 1
s 547
= 675 676
imp 677 89
all 678
imp 679 89
* 674 5
+ 681 127
= 682 547
* 674 1
+ 684 17
= 685 547
imp 686 219
imp 683 687
imp 680 688
all 689
all 690
all 691
all 692
all 693
all 694
+ 410 1
= 696 547
imp 697 89
all 698
imp 699 89
* 142 127
+ 701 17
= 702 547
imp 703 89
imp 700 704
imp 705 89
= 7 547
imp 707 89
all 708
imp 709 89
+ 581 1
= 711 547
imp 712 89
imp 710 713
imp 714 89
= 127 5
= 17 1
imp 717 89
imp 716 718
imp 719 89
imp 715 720
imp 706 721
all 722
all 723
all 724
all 725
all 726
all 727
imp 465 437
imp 658 729
imp 453 730
all 731
all 732
all 733
all 734
imp 465 434
imp 658 736
all 737
all 738
all 739
all 740
+ 142 272
= 535 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 489 749
all 750
all 751
all 752
= 127 0
= 5 17
imp 754 755
= 252 142
imp 757 89
all 758
imp 759 89
= 184 142
imp 761 89
all 762
imp 763 89
+ 583 17
= 765 127
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 760 772
imp 773 89
imp 756 774
imp 775 89
imp 621 508
all 777
imp 778 89
imp 303 779
imp 780 89
imp 781 89
imp 498 782
imp 783 89
imp 638 784
imp 776 785
all 786
all 787
all 788
all 789
= 25 127
imp 791 89
all 792
imp 793 89
imp 507 89
all 795
imp 796 89
imp 794 797
all 798
all 799
all 800
all 797
all 802
* 646 1
= 804 163
imp 805 89
all 806
imp 807 89
imp 267 808
all 809
all 810
all 811
imp 447 89
imp 808 267
imp 813 814
all 815
all 816
all 817
= 272 547
imp 819 89
all 820
imp 821 89
= 272 142
imp 823 89
all 824
imp 825 89
v n6
= 59 827
imp 828 89
all 829
imp 830 89
imp 621 498
imp 831 832
all 833
imp 834 89
imp 826 835
imp 836 89
imp 837 89
imp 822 838
imp 839 89
* 17 547
= 59 841
imp 842 89
all 843
imp 844 89
* 17 142
= 59 846
imp 847 89
all 848
imp 849 89
* 17 127
= 59 851
imp 852 89
all 853
imp 854 89
imp 850 855
imp 845 856
imp 840 857
all 858
all 859
all 860
all 861
all 862
imp 119 267
all 864
all 865
imp 295 308
imp 303 867
all 868
= 55 17
imp 870 89
all 871
imp 872 89
= 59 51
imp 874 89
all 875
imp 876 89
imp 295 877
imp 303 878
all 879
imp 880 89
imp 97 881
imp 882 89
imp 883 89
imp 873 884
imp 885 89
imp 869 886
all 887
all 888
= 272 69
imp 890 89
all 891
imp 892 89
imp 276 893
all 894
all 895
all 896
imp 303 308
imp 295 898
all 899
= 59 646
imp 901 89
all 902
imp 903 89
imp 904 303
imp 303 904
imp 906 89
imp 905 907
imp 908 89
imp 900 909
all 910
all 911
all 912
imp 498 867
all 914
imp 869 915
imp 276 916
all 917
all 918
all 919
imp 498 308
imp 295 921
all 922
imp 904 295
imp 295 904
imp 925 89
imp 924 926
imp 927 89
imp 923 928
all 929
all 930
all 931
imp 869 900
all 933
all 934
= 59 701
imp 936 89
all 937
imp 938 89
imp 939 867
all 940
imp 869 89
imp 915 942
imp 943 89
imp 941 944
imp 944 941
imp 946 89
imp 945 947
imp 948 89
all 949
all 950
all 951
= 287 17
imp 953 89
all 954
imp 955 89
imp 309 472
imp 303 957
all 958
imp 959 89
imp 956 960
imp 961 89
imp 267 89
imp 869 963
imp 963 869
imp 965 89
imp 964 966
imp 967 89
imp 962 968
all 969
all 970
imp 267 119
imp 864 89
imp 972 973
imp 974 89
imp 316 975
imp 962 976
all 977
all 978
= 287 127
imp 980 89
all 981
imp 982 89
imp 309 448
imp 498 984
all 985
imp 986 89
imp 983 987
imp 988 89
= 69 127
imp 276 89
* 5 5
* 992 1
= 993 142
imp 994 89
all 995
imp 996 89
= 993 17
imp 998 89
all 999
imp 1000 89
imp 997 1001
imp 991 1002
imp 990 1003
imp 316 1004
imp 989 1005
all 1006
all 1007
all 1008
all 1009
imp 316 291
all 1011
imp 471 89
= 184 992
imp 1014 89
all 1015
imp 1016 89
= 993 127
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 316 1022
all 1023
imp 307 1024
imp 1017 1025
imp 1013 1026
all 1027
all 1028
imp 316 89
imp 310 89
imp 1031 89
imp 309 1032
imp 1033 89
imp 1034 89
imp 295 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1030 1040
imp 291 1041
all 1042
imp 207 1013
imp 267 1044
all 1045
all 1046
imp 299 89
imp 291 1048
imp 1049 89
imp 1050 89
imp 295 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1030 1056
imp 291 1057
all 1058
* 0 0
+ 1060 1
= 1061 0
imp 1062 89
all 1063
imp 1064 89
* 51 51
= 252 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
s 992
+ 1074 1
* 6 6
= 1075 1076
imp 1077 89
all 1078
imp 1079 89
all 1080
+ 992 1
= 1082 992
imp 1083 89
all 1084
imp 1085 89
imp 1080 89
imp 1086 1087
imp 1088 89
all 1089
= 1082 17
imp 1091 89
all 1092
imp 1093 89
= 184 1076
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1094 1099
imp 1100 89
= 1082 410
imp 1102 89
all 1103
imp 1104 89
s 410
+ 1106 1
= 1107 1076
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1101 1117
all 1118
all 1119
imp 1101 89
all 1121
imp 1122 89
all 1123
= 5 51
imp 1125 89
imp 202 1030
imp 1126 1127
imp 267 1128
all 1129
all 1130
imp 201 1030
imp 956 1132
imp 267 1133
all 1134
all 1135
= 675 127
imp 1137 89
all 1138
imp 1139 89
s 161
+ 1141 1
= 1142 163
imp 1143 89
all 1144
imp 1145 89
imp 123 1146
imp 477 1147
imp 1140 1148
all 1149
all 1150
all 1151
all 1152
= 7 992
imp 1154 89
all 1155
imp 1156 89
imp 291 1157
all 1158
imp 1101 299
imp 956 1160
all 1161
all 1162
all 1160
imp 291 1164
all 1165
* 17 17
+ 1167 1
= 1168 127
imp 1169 89
all 1170
imp 1171 89
= 1082 127
imp 1173 89
all 1174
imp 1175 89
= 696 1076
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1176 1181
imp 1182 89
imp 1183 123
imp 1172 1184
all 1185
all 1186
all 1187
all 1184
imp 1189 336
imp 291 1190
all 1191
imp 1192 89
imp 291 1193
imp 1194 89
imp 316 1195
imp 1195 316
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
imp 219 304
imp 291 1202
all 1203
imp 1204 962
imp 1098 1205
imp 956 1206
all 1207
all 1208
= 287 286
imp 1210 89
all 1211
imp 1212 89
= 59 286
imp 1214 89
all 1215
imp 1216 89
= 1 286
imp 309 1218
imp 1217 1219
all 1220
imp 1221 89
imp 1213 1222
imp 1223 89
imp 316 336
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 309 1229
all 1230
imp 295 119
imp 267 1232
all 1233
all 1234
imp 877 308
all 1236
imp 877 89
imp 316 1238
all 1239
imp 1229 309
imp 1241 89
imp 1230 1242
imp 1243 89
all 1244
imp 1023 89
imp 1246 89
all 1247
imp 1248 89
imp 1001 1249
imp 309 1250
all 1251
all 1252
imp 447 206
+ 163 1
= 1255 142
imp 1256 89
imp 345 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 453 1262
imp 1263 89
imp 1254 1264
imp 1265 89
imp 1266 119
imp 658 1267
all 1268
all 1269
all 1270
all 1271
= 1255 17
imp 1273 89
imp 345 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 453 1279
imp 1280 89
imp 1254 1281
imp 1282 89
imp 1283 264
imp 276 1284
all 1285
all 1286
all 1287
imp 979 89
imp 1224 1289
imp 1290 89
imp 1291 89
imp 1288 1292
imp 1293 89
imp 1294 89
imp 1253 1295
imp 1296 89
imp 1297 89
imp 1029 1298
imp 1299 89
imp 1300 89
imp 1010 1301
imp 1302 89
imp 1303 89
imp 387 1304
imp 1305 89
imp 1306 89
imp 356 1307
imp 1308 89
imp 1309 89
imp 341 1310
imp 1311 89
hyp
mp 321 1313 1313
mp 341 1313 1313
mp 356 1313 1313
mp 387 1313 1313
mp 1010 1313 1313
mp 1029 1313 1313
mp 1253 1313 1313
mp 1288 1313 1313
mp 1224 1313 1313
mp 979 1322 1313
intro 1323
mp 1291 1321 1324
intro 1325
mp 1294 1320 1326
intro 1327
mp 1297 1319 1328
intro 1329
mp 1300 1318 1330
intro 1331
mp 1303 1317 1332
intro 1333
mp 1306 1316 1334
intro 1335
mp 1309 1315 1336
intro 1337
mp 1312 1314 1338
intro 1339
intro 1340
= 163 17
imp 754 89
= 161 1
= 161 583
imp 754 206
= 711 127
imp 1347 89
imp 710 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 760 1353
imp 1354 89
imp 1346 1355
imp 1356 89
imp 754 471
= 162 127
imp 1359 89
imp 710 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 760 1365
imp 1366 89
imp 1358 1367
imp 1368 89
= 142 0
imp 1370 447
= 252 547
imp 1372 89
all 1373
imp 1374 89
= 7 827
imp 1376 89
all 1377
imp 1378 89
* 547 127
+ 1380 1
= 1381 142
imp 1382 89
imp 1379 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1375 1388
imp 1389 89
imp 1371 1390
imp 1391 89
imp 1370 206
+ 548 1
= 1394 142
imp 1395 89
imp 1379 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1375 1401
imp 1402 89
imp 1393 1403
imp 1404 89
imp 1405 717
imp 1392 1406
= 547 0
imp 1408 471
= 252 827
imp 1410 89
all 1411
imp 1412 89
v n7
= 7 1414
imp 1415 89
all 1416
imp 1417 89
* 827 17
+ 1419 1
= 1420 547
imp 1421 89
imp 1418 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1413 1427
imp 1428 89
imp 1409 1429
imp 1430 89
imp 1408 206
* 827 5
+ 1433 1
= 1434 547
imp 1435 89
imp 1418 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1413 1441
imp 1442 89
imp 1432 1443
imp 1444 89
imp 1445 119
imp 1431 1446
all 1447
= 647 827
imp 1449 89
imp 345 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 453 1455
imp 1456 89
imp 645 1457
imp 1458 89
= 1255 827
imp 1460 89
imp 345 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 453 1466
imp 1467 89
imp 1254 1468
imp 1469 89
imp 1470 119
imp 1459 1471
all 1472
all 1473
spec 1271 17 1313
spec 1474 127 1475
spec 1448 5 1476
spec 1407 1 1477
mp 1369 1478 1313
+ 272 0
= 1480 17
imp 1481 89
imp 760 1482
imp 1483 89
imp 1370 471
* 547 17
+ 1486 1
= 1487 142
imp 1488 89
imp 1379 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1375 1494
imp 1495 89
imp 1485 1496
imp 1497 89
imp 1350 1498
imp 1398 1431
all 1500
= 433 547
imp 1502 89
imp 432 1503
imp 1504 89
imp 1505 1459
all 1506
all 1507
spec 662 17 1313
spec 1508 127 1509
spec 1501 1 1510
spec 1499 0 1511
= 0 127
imp 1513 89
= 2 142
imp 1515 89
all 1516
imp 1517 89
= 0 1
imp 1519 89
imp 1520 256
imp 112 1521
spec 225 0 1313
spec 1522 127 1523
spec 112 127 1313
mp 1518 1524 1525
refl 0
law 1527
subst 206 0 127 1313 1528
mp 754 1313 1529
intro 1530
mp 1514 1526 1531
mp 760 1313 1532
+ 581 0
= 1534 1
* 1 127
= 1 581
* 1 142
= 583 1538
spec 66 127 1313
spec 1539 1 1540
refl 272
law 1542
subst 1537 272 1536 1541 1543
+ 1536 0
add0 1536
law 1546
+ 1 0
= 1534 1548
refl 1480
law 1550
subst 1549 272 1536 1541 1551
subst 1535 1545 1536 1547 1552
subst 1535 1536 272 1544 1553
subst 1535 272 17 1313 1554
mp 1481 1533 1555
intro 1556
mp 1484 1512 1557
mp 1357 1479 1558
refl 163
law 1560
subst 1345 5 1 1559 1561
subst 1344 272 17 1313 1562
mp 1342 1313 1563
intro 1564
* 0 5
* 0 17
= 1567 1
= 1566 1
= 1566 64
= 1 142
refl 127
law 1572
subst 1571 127 0 1313 1573
refl 48
law 1575
subst 1570 0 127 1574 1576
subst 1569 272 17 1313 1577
= 1 1566
spec 49 1 1313
subst 1579 48 0 1580 1576
spec 49 5 1313
subst 1568 0 48 1581 1582
subst 1568 48 17 1578 1583
* 1 17
= 161 1585
subst 1586 127 0 1313 1561
subst 1344 1566 17 1584 1587
mp 1342 1313 1588
intro 1589
mp 1343 1565 1590
intro 1591
dne 1592
mp 1342 1313 1593
intro 1594
gen 1595
mp 275 1313 1596
intro 1597
dne 1598
intro 1599
intro 1600
gen 1601
gen 1602
gen 1603
mp 1288 1341 1604
intro 1605
mp 655 1313 1313
intro 1607
intro 1608
mp 657 1313 1609
intro 1610
dne 1611
= 0 17
imp 1613 89
= 2 127
imp 1615 89
all 1616
imp 1617 89
spec 1522 17 1523
spec 112 17 1313
mp 1618 1619 1620
subst 206 0 17 1313 1528
mp 447 1313 1622
intro 1623
mp 1614 1621 1624
mp 453 1612 1625
= 162 547
imp 1627 89
imp 710 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 760 1633
imp 1634 89
imp 1358 1635
mp 1634 1313 1313
intro 1637
intro 1638
mp 1636 1313 1639
intro 1640
dne 1641
mp 760 1642 1532
= 127 17
imp 1644 202
= 184 547
imp 1646 89
all 1647
imp 1648 89
+ 701 5
= 1650 547
imp 1651 89
imp 1649 1652
imp 1653 89
= 696 827
imp 1655 89
all 1656
imp 1657 89
* 547 142
+ 1659 17
= 1660 827
imp 1661 89
imp 1658 1662
imp 1663 89
= 1381 827
imp 1665 89
imp 1379 1666
imp 1667 89
= 142 127
imp 1669 718
imp 1670 89
imp 1668 1671
imp 1664 1672
= 675 1414
imp 1674 89
all 1675
imp 1676 89
* 827 547
+ 1678 127
= 1679 1414
imp 1680 89
imp 1677 1681
imp 1682 89
= 1434 1414
imp 1684 89
imp 1418 1685
imp 1686 89
= 547 5
= 127 1
imp 1689 89
imp 1688 1690
imp 1691 89
imp 1687 1692
imp 1683 1693
all 1694
v n8
= 696 1696
imp 1697 89
all 1698
imp 1699 89
* 1414 827
+ 1701 17
= 1702 1696
imp 1703 89
imp 1700 1704
imp 1705 89
= 7 1696
imp 1707 89
all 1708
imp 1709 89
* 1414 5
+ 1711 1
= 1712 1696
imp 1713 89
imp 1710 1714
imp 1715 89
= 827 5
imp 1717 718
imp 1718 89
imp 1716 1719
imp 1706 1720
all 1721
all 1722
v n9
= 696 1724
imp 1725 89
all 1726
imp 1727 89
* 1696 127
+ 1729 17
= 1730 1724
imp 1731 89
imp 1728 1732
imp 1733 89
= 7 1724
imp 1735 89
all 1736
imp 1737 89
* 1696 5
+ 1739 1
= 1740 1724
imp 1741 89
imp 1738 1742
imp 1743 89
imp 1744 720
imp 1734 1745
all 1746
all 1747
all 1748
v n10
= 702 1750
imp 1751 89
imp 700 1752
imp 1753 89
= 711 1750
imp 1755 89
imp 710 1756
imp 1757 89
imp 1758 720
imp 1754 1759
all 1760
all 1761
all 1762
all 1763
spec 727 547 1313
spec 1764 142 1765
spec 1749 127 1766
spec 1723 5 1767
spec 1695 17 1768
spec 1673 1 1769
mp 1654 1770 1313
mp 1630 1771 1313
mp 1644 1313 1313
intro 1773
intro 1774
mp 1645 1772 1775
intro 1776
dne 1777
intro 1778
mp 1627 1313 1313
intro 1780
intro 1781
mp 1629 1313 1782
intro 1783
dne 1784
mp 1627 1779 1785
intro 1786
mp 710 1313 1313
intro 1788
intro 1789
mp 1629 1313 1790
intro 1791
dne 1792
mp 710 1787 1793
intro 1794
mp 1630 1795 1313
mp 1644 1313 1796
intro 1797
gen 1798
mp 1632 1643 1799
intro 1800
dne 1801
intro 1802
mp 648 1313 1313
intro 1804
intro 1805
mp 650 1313 1806
intro 1807
dne 1808
mp 648 1803 1809
intro 1810
mp 345 1313 1313
intro 1812
intro 1813
mp 650 1313 1814
intro 1815
dne 1816
mp 345 1811 1817
intro 1818
mp 651 1819 1313
mp 37 1313 1820
intro 1821
gen 1822
mp 653 1626 1823
intro 1824
dne 1825
mp 119 1313 1826
intro 1827
mp 1254 1313 1313
intro 1829
intro 1830
mp 1265 1313 1831
intro 1832
dne 1833
mp 447 1834 1313
refl 1
law 1836
subst 310 1 0 1835 1837
mp 645 1313 1313
intro 1839
intro 1840
mp 657 1313 1841
intro 1842
dne 1843
mp 447 1844 1313
subst 717 0 1 1838 1845
mp 119 1313 1846
intro 1847
mp 813 1828 1848
intro 1849
dne 1850
intro 1851
intro 1852
gen 1853
gen 1854
gen 1855
gen 1856
mp 1272 1606 1857
intro 1858
spec 1244 1 1313
mp 1230 1313 1313
intro 1861
intro 1862
mp 1243 1860 1863
intro 1864
dne 1865
mp 309 1866 1313
imp 997 89
imp 316 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
= 993 547
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 316 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
* 1167 1
= 1884 142
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 962 1889
imp 1890 89
spec 1881 5 1313
mp 962 1313 1313
* 127 127
* 1894 1
= 1895 142
imp 1896 89
all 1897
imp 1898 89
= 1884 1894
imp 1900 89
all 1901
imp 1902 89
* 142 142
= 1895 1904
imp 1905 89
all 1906
imp 1907 89
* 1904 1
= 1909 5
imp 1910 89
all 1911
imp 1912 89
= 1895 5
imp 1914 89
all 1915
imp 1916 89
imp 1913 1917
imp 1908 1918
= 1909 17
imp 1920 89
all 1921
imp 1922 89
imp 267 1913
imp 1923 1924
all 1925
spec 284 992 1313
spec 1926 1167 1927
spec 1919 127 1928
* 1 1
* 992 1930
= 1931 1167
spec 1901 1930 1313
* 1167 992
= 1934 1930
= 1 69
refl 59
law 1937
subst 1936 59 17 1313 1938
refl 17
law 1940
subst 448 17 59 1939 1941
= 1934 1
* 1 992
* 1 1944
* 59 59
* 69 69
= 1 1947
= 1947 1
* 64 64
* 5 17
* 1951 1951
= 1952 1
* 5 64
* 1 1954
* 17 1951
* 5 1956
= 1957 59
= 1956 1
* 64 5
* 1951 1
* 5 70
= 1961 1962
spec 86 1 1313
spec 85 5 1964
spec 1963 5 1965
* 59 5
* 69 17
= 1968 1585
= 70 1585
spec 66 5 1313
spec 1970 1 1971
refl 1967
law 1973
subst 1969 59 64 1972 1974
= 1 1968
* 163 1
* 127 59
= 1977 1978
all 1979
spec 86 5 1313
spec 1980 1 1981
spec 84 5 1982
subst 1976 1967 1954 1983 1974
subst 1959 1967 1960 1975 1984
subst 1959 1960 1944 1966 1985
refl 1955
law 1987
subst 1958 1954 1944 1986 1988
spec 1963 64 1965
subst 1953 1955 1945 1989 1990
* 64 59
* 1951 69
= 1993 1961
refl 1992
law 1995
subst 1994 59 64 1972 1996
* 1 69
= 1947 1998
refl 1946
law 2000
subst 1999 59 64 1972 2001
subst 1949 1992 1950 1997 2002
subst 1949 1950 1945 1991 2003
subst 1948 1946 1945 2004 2001
* 1 64
* 5 2006
* 5 1951
* 17 2008
= 2009 1
* 59 64
* 69 1951
* 1 1951
= 2012 2013
refl 2011
law 2015
subst 2014 59 64 1972 2016
= 1 2012
spec 84 64 1982
subst 2018 2011 2007 2019 2016
subst 2010 2011 1950 2017 2020
subst 2010 1950 1955 1990 2021
subst 2010 1955 1945 1989 2022
* 5 1930
* 5 2024
* 17 992
* 17 2026
= 2027 70
= 2026 1
* 1 59
* 5 69
= 2031 59
refl 2030
law 2033
subst 2032 59 64 1972 2034
* 64 1
spec 1963 1 1965
* 59 1
* 69 5
= 2039 64
refl 2038
law 2041
subst 2040 59 64 1972 2042
= 1 2039
spec 84 1 1982
subst 2044 2038 2024 2045 2042
subst 2029 2038 2036 2043 2046
subst 2029 2036 2030 2037 2047
subst 2029 2030 2006 2035 2048
refl 2025
law 2050
subst 2028 2024 2006 2049 2051
* 17 70
= 1884 2053
spec 1980 5 1981
spec 2054 1930 2055
subst 1943 2025 2007 2052 2056
subst 1943 2007 1945 2023 2057
subst 1943 1945 1946 2005 2058
subst 1935 59 17 1942 2059
mp 1932 1933 2060
intro 2061
mp 1903 1929 2062
mp 1899 2063 1313
mp 1888 1893 2064
intro 2065
mp 1891 1892 2066
intro 2067
mp 1883 1313 2068
intro 2069
gen 2070
mp 294 1313 2071
intro 2072
dne 2073
intro 2074
mp 295 1313 1313
intro 2076
intro 2077
mp 1225 1313 2078
intro 2079
dne 2080
mp 295 2075 2081
intro 2082
mp 316 1313 1313
intro 2084
intro 2085
mp 1225 1313 2086
intro 2087
dne 2088
mp 316 2083 2089
intro 2090
mp 1226 2091 1313
mp 1873 1313 2092
intro 2093
gen 2094
mp 1228 1867 2095
intro 2096
dne 2097
intro 2098
intro 2099
gen 2100
gen 2101
mp 1253 1859 2102
intro 2103
spec 1230 1 1313
mp 309 2105 1313
intro 2106
mp 1230 1313 2107
all 1225
imp 316 304
spec 2110 1 1313
mp 316 2111 1313
mp 295 2112 1313
intro 2113
mp 295 2114 2081
intro 2115
mp 316 2116 2089
intro 2117
mp 1226 2118 1313
mp 89 1313 2119
intro 2120
gen 2121
mp 1228 1313 2122
intro 2123
dne 2124
intro 2125
spec 1239 1 1313
mp 316 2127 1313
subst 267 5 51 1313 1313
mp 877 2128 2129
intro 2130
intro 2131
gen 2132
mp 2109 2126 2133
intro 2134
intro 2135
mp 1241 2108 2136
intro 2137
gen 2138
mp 1245 2104 2139
intro 2140
= 51 1
imp 2142 89
imp 291 2143
spec 204 51 1313
spec 2144 1 2145
mp 291 1313 1313
intro 2147
intro 2148
mp 315 1313 2149
intro 2150
dne 2151
mp 291 2146 2152
subst 310 1 51 1313 1837
mp 2142 2153 2154
intro 2155
spec 1236 1 1313
mp 877 2157 1313
mp 308 2156 2158
intro 2159
intro 2160
gen 2161
mp 1240 2141 2162
intro 2163
spec 1234 1 1313
spec 1233 51 2165
mp 877 2166 1313
spec 97 1 1313
mp 97 2167 2168
intro 2169
gen 2170
mp 1237 2164 2171
intro 2172
= 8 127
imp 2174 89
all 2175
imp 2176 89
imp 2177 717
imp 136 2178
spec 229 5 1313
spec 2179 1 2180
imp 207 136
imp 280 2182
spec 270 5 1313
spec 2183 1 2184
mp 267 2185 1313
mp 207 2186 1313
mp 123 2181 2187
spec 270 1 1313
spec 269 5 2189
mp 295 2190 1313
mp 1013 2191 1313
mp 219 2188 2192
mp 119 1313 2193
intro 2194
refl 5
law 2196
subst 472 5 0 1313 2197
subst 119 0 5 2198 1313
intro 2199
= 48 17
imp 2201 89
all 2202
imp 2203 89
spec 250 5 1313
subst 303 1 0 1313 1313
mp 2204 2205 2206
mp 471 2200 2207
subst 310 1 5 2208 1837
mp 119 1313 2209
intro 2210
mp 207 2195 2211
intro 2212
dne 2213
mp 119 1313 2214
intro 2215
subst 310 1 0 1313 1837
subst 717 0 1 2217 1313
intro 2218
spec 250 1 1313
subst 295 5 0 1313 1313
mp 249 2220 2221
mp 206 2219 2222
mp 119 1313 2223
intro 2224
mp 1013 2216 2225
intro 2226
dne 2227
intro 2228
intro 2229
gen 2230
gen 2231
mp 1235 2173 2232
intro 2233
imp 299 1230
all 2235
all 2236
= 7 6
imp 2238 89
all 2239
imp 2240 89
= 7 183
imp 2242 89
all 2243
imp 2244 89
imp 2245 1230
spec 2236 208 1313
spec 2246 1 2247
spec 107 208 1313
mp 2241 2248 2249
gen 2250
intro 2251
all 2246
imp 2236 2253
all 2254
= 7 0
imp 2256 89
all 2257
imp 2258 89
imp 2259 1230
all 2260
ind 2236
spec 196 1 1313
= 184 0
imp 2264 89
all 2265
imp 2266 89
imp 112 201
imp 2267 2268
= 696 17
imp 2270 89
all 2271
imp 2272 89
= 696 5
imp 2274 89
all 2275
imp 2276 89
imp 123 2277
imp 2273 2278
all 2279
spec 140 208 1313
spec 2280 0 2281
spec 2269 1 2282
mp 2259 2283 1313
spec 112 1 1313
mp 112 2284 2285
mp 195 2263 2286
intro 2287
dne 2288
intro 2289
gen 2290
mp 2261 2262 2291
spec 1058 1 1313
imp 2143 291
imp 256 2294
spec 225 51 1313
spec 2295 1 2296
spec 1522 1 1523
mp 112 2298 2285
subst 206 0 1 1313 1528
mp 206 1313 2300
intro 2301
mp 1520 2299 2302
mp 256 2297 2303
refl 51
law 2305
subst 308 51 1 1313 2306
mp 308 1313 2307
intro 2308
mp 2143 2304 2309
mp 291 2293 2310
mp 1030 2311 1313
imp 2110 89
imp 2313 89
all 2314
imp 2315 89
imp 432 1230
spec 2317 1 1313
mp 299 2318 1313
mp 291 2146 1313
mp 2142 2320 2154
intro 2321
mp 309 2319 2322
imp 498 89
imp 316 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
spec 2327 1 1313
= 70 127
imp 2331 89
all 2332
imp 2333 89
imp 280 267
imp 2334 2335
spec 284 1 1313
spec 283 5 2337
spec 2336 17 2338
mp 295 2339 1313
mp 2334 2340 1313
mp 303 2084 2341
intro 2342
mp 2313 2330 2343
intro 2344
intro 2345
mp 295 2346 2081
intro 2347
mp 316 2348 2089
intro 2349
mp 1226 2350 1313
mp 2329 1313 2351
intro 2352
gen 2353
mp 1228 2323 2354
intro 2355
dne 2356
intro 2357
mp 299 1313 1313
intro 2359
intro 2360
mp 1049 1313 2361
intro 2362
dne 2363
mp 299 2358 2364
intro 2365
mp 1049 1313 2149
intro 2367
dne 2368
mp 291 2366 2369
intro 2370
mp 1050 1313 1313
intro 2372
intro 2373
mp 1052 1313 2374
intro 2375
dne 2376
mp 1050 2371 2377
intro 2378
mp 1052 1313 2078
intro 2380
dne 2381
mp 295 2379 2382
intro 2383
mp 1053 2384 1313
mp 2316 1313 2385
intro 2386
gen 2387
mp 1055 2312 2388
intro 2389
dne 2390
mp 1229 1313 2391
intro 2392
imp 92 89
imp 316 2394
imp 2395 89
spec 1227 1 1313
spec 92 1 1313
mp 92 2084 2398
intro 2399
mp 2396 2397 2400
intro 2401
mp 1229 1313 2402
intro 2403
mp 1030 2393 2404
intro 2405
dne 2406
mp 1229 1313 2407
intro 2408
imp 1224 330
imp 2410 89
spec 1227 286 1313
spec 102 286 1313
subst 329 0 1 2217 2413
mp 329 1322 2414
intro 2415
mp 2411 2412 2416
intro 2417
mp 1229 1313 2418
intro 2419
mp 207 2409 2420
intro 2421
dne 2422
intro 2423
intro 2424
imp 345 1230
spec 2426 1 1313
= 184 127
imp 2428 89
all 2429
imp 2430 89
imp 136 201
imp 2431 2432
spec 2280 5 2281
spec 2433 17 2434
mp 299 2435 1313
= 184 410
imp 2437 89
all 2438
imp 2439 89
= 696 6
imp 2441 89
all 2442
imp 2443 89
imp 2444 136
spec 323 5 1313
spec 2445 17 2446
mp 2440 2447 1313
mp 794 2436 2448
mp 432 2427 2449
intro 2450
gen 2451
mp 2236 2425 2452
intro 2453
gen 2454
intro 2455
gen 2456
mp 2255 2292 2457
mp 2237 2252 2458
mp 1231 2234 2459
intro 2460
= 8 51
imp 2462 89
all 2463
imp 2464 89
imp 1217 89
imp 2465 2466
imp 291 2467
all 2468
* 286 286
= 364 2470
imp 2471 89
all 2472
imp 2473 89
= 364 1076
imp 2475 89
all 2476
imp 2477 89
imp 219 2466
imp 291 2479
all 2480
imp 2481 1224
imp 2478 2482
imp 1213 2483
spec 1208 286 1313
spec 2484 51 2485
+ 286 0
= 2487 286
spec 1211 0 1313
= 2487 1
+ 51 51
= 1 2491
= 2491 1
+ 51 0
s 2494
= 2495 208
add0 51
law 2497
refl 2495
law 2499
subst 2496 2494 51 2498 2500
addS 51 0
law 2502
subst 2493 2495 286 2501 2503
refl 2491
law 2505
subst 2492 2491 286 2504 2506
refl 286
law 2508
subst 1218 286 2491 2507 2509
+ 2491 0
add0 2491
law 2512
= 2487 1548
refl 2487
law 2515
subst 2514 286 2491 2507 2516
subst 2490 2511 2491 2513 2517
subst 2490 2491 286 2510 2518
mp 2488 2489 2519
intro 2520
mp 1213 2486 2521
+ 331 51
= 2523 2470
spec 2472 51 1313
= 2523 1
+ 51 2491
+ 51 2527
= 1 2470
= 2470 1
* 2491 2491
= 2531 1
+ 2491 2491
+ 2491 1
+ 51 252
= 2534 2535
+ 51 5
+ 2537 1
+ 51 8
= 2538 2539
all 2540
spec 23 51 1313
spec 2541 51 2542
spec 2536 2491 2543
* 51 2491
+ 2545 2545
= 2546 1
+ 2491 2545
= 2548 2534
= 2545 1
+ 1066 1066
= 2551 1
+ 51 1066
= 2553 252
spec 56 51 1313
refl 2553
law 2556
subst 2554 1066 51 2555 2557
+ 1 1066
= 2551 2559
refl 2551
law 2561
subst 2560 1066 51 2555 2562
subst 2552 2553 2491 2558 2563
* 51 252
+ 1066 55
= 2565 2566
* 51 8
* 51 5
+ 2569 55
= 2568 2570
all 2571
spec 74 51 1313
spec 2572 51 2573
spec 2567 51 2574
subst 2550 2551 2491 2564 2575
refl 2548
law 2577
subst 2549 2545 2491 2576 2578
+ 1 2545
= 2546 2580
refl 2546
law 2582
subst 2581 2545 2491 2576 2583
subst 2547 2548 2533 2579 2584
* 2491 1
+ 55 55
= 2586 2587
* 2537 1
+ 55 59
= 2589 2590
all 2591
spec 80 51 1313
spec 2592 51 2593
spec 2588 2491 2594
subst 2532 2546 2533 2585 2595
subst 2532 2533 2528 2544 2596
* 2491 286
= 2598 2586
refl 2598
law 2600
subst 2599 286 2491 2507 2601
* 1 286
= 2470 2603
refl 2470
law 2605
subst 2604 286 2491 2507 2606
subst 2530 2598 2531 2602 2607
subst 2530 2531 2528 2597 2608
subst 2529 2470 2528 2609 2606
+ 2527 51
= 2611 1
+ 2491 51
+ 51 2613
= 2614 252
spec 2536 51 2543
refl 2614
law 2617
subst 2615 2613 2527 2616 2618
+ 2527 1
+ 51 2534
= 2620 2621
spec 2541 2491 2542
spec 2622 51 2623
subst 2612 2614 2528 2619 2624
+ 1 51
= 2523 2626
= 331 1
s 2491
= 1 2613
= 2613 1
s 2511
= 2632 208
refl 2632
law 2634
subst 2633 2511 2491 2513 2635
addS 2491 0
law 2637
subst 2631 2632 2629 2636 2638
refl 2613
law 2640
subst 2630 2613 2629 2639 2641
= 331 208
refl 331
law 2644
subst 2643 286 2491 2507 2645
subst 2628 2629 2613 2642 2646
subst 2628 2613 2527 2616 2647
refl 2523
law 2649
subst 2627 331 2527 2648 2650
subst 2526 2611 2528 2625 2651
subst 2526 2528 2470 2610 2652
mp 2524 2525 2653
intro 2654
mp 2474 2522 2655
= 287 51
imp 2657 89
all 2658
imp 2659 89
spec 196 51 1313
imp 123 291
imp 956 2662
all 2663
spec 140 286 1313
spec 2664 1 2665
spec 2663 51 2666
mp 291 2667 1313
mp 2465 2668 1313
mp 2660 2661 2669
intro 2670
intro 2671
intro 2672
gen 2673
mp 2469 2656 2674
mp 1224 2461 2675
intro 2676
= 1082 142
imp 2678 89
all 2679
imp 2680 89
= 675 1076
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2681 2686
imp 2687 89
imp 2688 123
all 2689
imp 2690 304
imp 291 2691
all 2692
imp 2693 89
imp 956 2694
imp 2695 89
imp 962 2696
imp 2696 962
imp 2698 89
imp 2697 2699
spec 1200 5 1313
mp 2698 1313 1313
intro 2702
intro 2703
mp 2700 2701 2704
intro 2705
dne 2706
mp 956 1313 1313
imp 2177 2324
imp 291 2709
spec 2710 1 1313
mp 291 2711 1313
imp 2277 89
imp 2713 2177
spec 362 5 1313
spec 2714 1 2715
imp 2688 89
all 2717
spec 1123 17 1313
= 675 142
imp 2720 89
all 2721
imp 2722 89
spec 196 127 1313
* 410 410
+ 2725 1
= 2726 142
imp 2727 89
all 2728
imp 2729 89
= 675 2725
imp 2731 89
all 2732
imp 2733 89
+ 676 1
* 674 674
= 2735 2736
imp 2737 89
all 2738
imp 2739 89
+ 2736 1
= 2741 5
imp 2742 89
all 2743
imp 2744 89
= 2735 5
imp 2746 89
all 2747
imp 2748 89
imp 2745 2749
imp 2740 2750
s 827
+ 2752 1
= 2753 17
imp 2754 89
all 2755
imp 2756 89
= 2753 5
imp 2758 89
all 2759
imp 2760 89
imp 123 2761
imp 2757 2762
all 2763
* 183 183
spec 140 410 1313
spec 2764 2765 2766
spec 2751 127 2767
mp 2734 2768 1313
= 2726 992
imp 2770 89
all 2771
imp 2772 89
= 2741 1167
imp 2774 89
all 2775
imp 2776 89
= 1168 5
imp 2778 89
all 2779
imp 2780 89
imp 2781 2745
imp 2777 2782
* 676 676
+ 2784 1
= 2785 17
imp 2786 89
all 2787
imp 2788 89
= 2785 5
imp 2790 89
all 2791
imp 2792 89
imp 123 2793
imp 2789 2794
all 2795
spec 140 2765 1313
spec 2796 1930 2797
spec 2783 127 2798
= 675 17
imp 2800 89
all 2801
imp 2802 89
= 675 5
imp 2804 89
all 2805
imp 2806 89
= 2741 69
imp 2808 89
all 2809
imp 2810 89
imp 2807 2811
imp 2803 2812
= 2735 127
imp 2814 89
all 2815
imp 2816 89
* 676 17
+ 2818 1
= 2819 163
imp 2820 89
all 2821
imp 2822 89
imp 123 2823
imp 2817 2824
all 2825
= 2753 127
imp 2827 89
all 2828
imp 2829 89
* 2752 17
+ 2831 1
= 2832 163
imp 2833 89
all 2834
imp 2835 89
imp 123 2836
imp 2830 2837
all 2838
all 2839
spec 172 183 1313
spec 2840 1 2841
spec 2826 183 2842
spec 2813 1 2843
imp 136 2807
imp 1140 2845
= 2735 17
imp 2847 89
all 2848
imp 2849 89
imp 123 2749
imp 2850 2851
all 2852
spec 140 183 1313
spec 2853 5 2854
spec 2846 1 2855
mp 2273 2856 1313
= 1082 547
imp 2858 89
all 2859
imp 2860 89
= 2735 1076
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2861 2866
imp 2867 89
imp 2868 136
spec 2869 1 1313
mp 2688 2870 1313
mp 123 2857 2871
mp 2277 2844 2872
mp 2277 2873 2872
mp 2773 2799 2874
mp 2681 1313 1313
intro 2876
intro 2877
mp 2687 1313 2878
intro 2879
dne 2880
mp 2681 2875 2881
mp 2730 2769 2882
mp 2723 2724 2883
mp 89 1313 2884
intro 2885
gen 2886
mp 2718 2719 2887
intro 2888
dne 2889
intro 2890
mp 360 2716 2891
mp 219 2712 2892
mp 303 2893 1313
intro 2894
intro 2895
intro 2896
gen 2897
mp 2693 2708 2898
intro 2899
mp 2696 2707 2900
intro 2901
intro 2902
intro 2903
gen 2904
gen 2905
mp 1209 2677 2906
intro 2907
mp 291 1313 2152
imp 1183 89
all 2910
spec 1123 5 1313
imp 2277 1030
imp 983 2913
imp 280 2914
spec 1135 5 1313
spec 2915 17 2916
mp 2334 2917 1313
mp 956 2918 1313
= 696 183
imp 2920 89
all 2921
imp 2922 89
imp 201 2277
imp 2923 2924
imp 123 2807
imp 2803 2926
all 2927
spec 140 6 1313
spec 2928 208 2929
spec 2925 17 2930
imp 136 2444
spec 190 5 1313
spec 2932 1 2933
imp 2688 136
spec 2935 1 1313
mp 1183 2936 1313
mp 123 2934 2937
mp 188 2931 2938
imp 2688 345
spec 1165 17 1313
mp 983 1313 1313
intro 2942
intro 2943
mp 988 1313 2944
intro 2945
dne 2946
mp 983 2941 2947
spec 2940 1 2948
mp 1183 2949 1313
mp 432 2939 2950
mp 2431 2919 2951
mp 989 2952 1313
mp 89 1313 2953
intro 2954
gen 2955
mp 2911 2912 2956
intro 2957
dne 2958
intro 2959
intro 2960
intro 2961
gen 2962
mp 1192 2909 2963
intro 2964
intro 2965
mp 1196 1313 2966
mp 291 2293 1313
mp 1030 2968 1313
imp 2868 123
all 2970
imp 2971 2324
imp 291 2972
spec 2973 1 1313
spec 1046 1 1313
spec 1045 17 2975
= 64 17
spec 301 5 1313
= 1951 1
subst 1936 59 64 1972 1938
subst 2979 59 17 1313 2980
mp 2977 2978 2981
intro 2982
mp 303 2976 2983
imp 256 1520
spec 204 0 1313
spec 2985 17 2986
= 252 286
imp 2988 89
all 2989
imp 2990 89
imp 291 256
imp 2991 2992
imp 123 256
imp 477 2994
all 2995
spec 140 51 1313
spec 2996 286 2997
spec 2993 17 2998
spec 117 51 1313
mp 2991 2999 3000
mp 983 3001 1313
mp 453 2987 3002
subst 448 17 0 1313 1941
mp 1613 3003 3004
intro 3005
mp 813 2984 3006
mp 206 3007 2300
intro 3008
mp 1520 2299 3009
mp 256 2297 3010
imp 2277 718
spec 204 5 1313
spec 3012 17 3013
mp 2431 3014 1313
= 70 17
spec 53 5 1313
subst 3016 51 1 2154 3017
subst 1936 59 5 3018 1938
subst 717 59 17 1313 3019
mp 755 3015 3020
intro 3021
mp 308 3022 2307
intro 3023
mp 2143 3011 3024
mp 291 2974 3025
= 1168 142
imp 3027 89
all 3028
imp 3029 89
+ 1894 1
= 3031 547
imp 3032 89
all 3033
imp 3034 89
imp 3035 2869
= 1168 827
imp 3037 89
all 3038
imp 3039 89
= 1082 827
imp 3041 89
all 3042
imp 3043 89
= 2753 1076
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3044 3049
imp 3050 89
imp 3051 123
imp 3040 3052
all 3053
spec 1187 127 1313
spec 3054 5 3055
spec 3036 1 3056
all 649
imp 3058 89
= 1168 646
imp 3060 89
all 3061
imp 3062 89
= 3031 701
imp 3064 89
all 3065
imp 3066 89
+ 701 1
= 3068 5
imp 3069 89
all 3070
imp 3071 89
= 3031 5
imp 3073 89
all 3074
imp 3075 89
imp 3072 3076
imp 3067 3077
+ 1904 1
= 3079 17
imp 3080 89
all 3081
imp 3082 89
= 3079 5
imp 3084 89
all 3085
imp 3086 89
imp 123 3087
imp 3083 3088
all 3089
spec 140 992 1313
spec 3090 69 3091
spec 3078 127 3092
= 25 17
imp 3094 89
all 3095
imp 3096 89
= 128 142
imp 3098 89
all 3099
imp 3100 89
= 3031 581
imp 3102 89
all 3103
imp 3104 89
imp 136 3105
imp 3101 3106
= 143 547
imp 3108 89
all 3109
imp 3110 89
= 162 548
imp 3112 89
all 3113
imp 3114 89
imp 123 3115
imp 3111 3116
all 3117
+ 547 1
= 3119 127
imp 3120 89
all 3121
imp 3122 89
= 1487 163
imp 3124 89
all 3125
imp 3126 89
imp 123 3127
imp 3123 3128
all 3129
all 3130
spec 172 5 1313
spec 3131 17 3132
spec 3118 5 3133
spec 3107 5 3134
imp 132 89
= 143 5
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
= 8 142
imp 3142 89
all 3143
imp 3144 89
imp 3141 3145
spec 221 17 1313
spec 3146 5 3147
mp 3136 3148 1313
mp 794 3135 3149
spec 107 5 1313
mp 3097 3150 3151
mp 3063 3093 3152
= 646 1
imp 3154 3072
spec 125 69 1313
spec 3155 127 3156
mp 990 3157 1313
mp 3059 3153 3158
mp 3030 3057 3159
mp 2688 3160 1313
intro 3161
gen 3162
mp 2690 3026 3163
mp 303 3164 2983
mp 89 1313 3165
intro 3166
all 2935
spec 2973 5 1313
mp 956 3169 1313
= 3031 142
imp 3171 89
all 3172
imp 3173 89
= 3079 547
imp 3175 89
all 3176
imp 3177 89
imp 2868 3140
imp 3178 3179
spec 3054 17 3055
spec 3180 1 3181
= 3031 646
imp 3183 89
all 3184
imp 3185 89
= 3079 701
imp 3187 89
all 3188
imp 3189 89
imp 3072 3087
imp 3190 3191
* 547 547
+ 3193 1
= 3194 17
imp 3195 89
all 3196
imp 3197 89
= 3194 5
imp 3199 89
all 3200
imp 3201 89
imp 123 3202
imp 3198 3203
all 3204
spec 140 1167 1313
spec 3205 69 3206
spec 3192 127 3207
= 128 127
imp 3209 89
all 3210
imp 3211 89
= 143 142
imp 3213 89
all 3214
imp 3215 89
= 3079 581
imp 3217 89
all 3218
imp 3219 89
imp 3140 3220
imp 3216 3221
= 3119 547
imp 3223 89
all 3224
imp 3225 89
= 1487 548
imp 3227 89
all 3228
imp 3229 89
imp 123 3230
imp 3226 3231
all 3232
+ 827 1
= 3234 127
imp 3235 89
all 3236
imp 3237 89
= 1420 163
imp 3239 89
all 3240
imp 3241 89
imp 123 3242
imp 3238 3243
all 3244
all 3245
spec 172 17 1313
spec 3246 17 3247
spec 3233 17 3248
spec 3222 5 3249
spec 107 17 1313
mp 3212 3250 3251
mp 132 3252 1313
mp 3186 3208 3253
mp 3059 3254 3158
mp 3174 3182 3255
mp 2688 3256 1313
intro 3257
gen 3258
mp 3168 3170 3259
mp 2334 3260 1313
mp 89 1313 3261
intro 3262
mp 215 3167 3263
intro 3264
dne 3265
mp 89 1313 3266
intro 3267
gen 3268
mp 294 1313 3269
intro 3270
dne 3271
intro 3272
mp 299 3273 2364
intro 3274
mp 291 3275 2369
intro 3276
mp 1050 3277 2377
intro 3278
mp 295 3279 2382
intro 3280
mp 1053 3281 1313
mp 89 1313 3282
intro 3283
gen 3284
mp 1055 2969 3285
intro 3286
dne 3287
intro 3288
dne 3289
intro 3290
mp 1192 1313 1313
intro 3292
intro 3293
mp 1194 1313 3294
intro 3295
dne 3296
mp 1192 3291 3297
intro 3298
mp 1194 1313 2149
intro 3300
dne 3301
mp 291 3299 3302
intro 3303
mp 1195 3304 1313
intro 3305
mp 1197 2967 3306
intro 3307
gen 3308
mp 1201 2908 3309
intro 3310
spec 362 1 1313
spec 361 5 3312
= 696 127
imp 3314 89
all 3315
imp 3316 89
spec 196 17 1313
+ 1076 1
= 3319 127
imp 3320 89
all 3321
imp 3322 89
= 675 2765
imp 3324 89
all 3325
imp 3326 89
+ 2765 1
= 3328 5
imp 3329 89
all 3330
imp 3331 89
imp 3332 2807
imp 3327 3333
* 208 208
spec 2853 3335 2854
spec 3334 17 3336
mp 1180 1313 1313
intro 3338
intro 3339
mp 1182 1313 3340
intro 3341
dne 3342
mp 1180 3337 3343
= 3319 1167
imp 3345 89
all 3346
imp 3347 89
= 3328 1894
imp 3349 89
all 3350
imp 3351 89
imp 3076 3332
imp 3352 3353
= 2726 17
imp 3355 89
all 3356
imp 3357 89
= 2726 5
imp 3359 89
all 3360
imp 3361 89
imp 123 3362
imp 3358 3363
all 3364
spec 140 3335 1313
spec 3365 992 3366
spec 3354 17 3367
= 3328 163
imp 3369 89
all 3370
imp 3371 89
imp 201 3372
imp 2431 3373
= 696 142
imp 3375 89
all 3376
imp 3377 89
* 410 17
+ 3379 1
= 3380 581
imp 3381 89
all 3382
imp 3383 89
imp 123 3384
imp 3378 3385
all 3386
* 674 17
+ 3388 1
= 3389 163
imp 3390 89
all 3391
imp 3392 89
imp 123 3393
imp 1140 3394
all 3395
all 3396
spec 172 208 1313
spec 3397 5 3398
spec 3387 208 3399
spec 3374 5 3400
mp 299 3401 1313
mp 299 3402 1313
mp 3348 3368 3403
mp 1172 3404 1313
mp 3323 3344 3405
mp 3317 3318 3406
intro 3407
mp 1048 3313 3408
intro 3409
intro 3410
gen 3411
gen 3412
gen 3413
mp 1188 3311 3414
intro 3415
imp 1183 432
imp 983 3417
spec 1162 5 1313
spec 3418 1 3419
mp 956 3420 1313
mp 1101 3421 1313
intro 3422
gen 3423
intro 3424
gen 3425
mp 1166 3416 3426
intro 3427
imp 136 89
imp 3429 432
spec 358 5 1313
spec 3430 1 3431
= 184 17
imp 3433 89
all 3434
imp 3435 89
spec 196 5 1313
= 1168 17
imp 3438 89
all 3439
imp 3440 89
= 184 1167
imp 3442 89
all 3443
imp 3444 89
= 696 1894
imp 3446 89
all 3447
imp 3448 89
imp 3076 2277
imp 3449 3450
spec 2928 992 2929
spec 3451 5 3452
spec 1158 5 1313
mp 956 3454 1313
mp 3445 3453 3455
= 1168 992
imp 3457 89
all 3458
imp 3459 89
= 3031 1167
imp 3461 89
all 3462
imp 3463 89
imp 2781 3076
imp 3464 3465
spec 3090 1930 3091
spec 3466 5 3467
= 3031 69
imp 3469 89
all 3470
imp 3471 89
imp 136 3472
imp 132 3473
spec 3131 1 3132
spec 170 5 3475
spec 3474 1 3476
mp 123 3477 1313
mp 123 3478 1313
mp 3460 3468 3479
mp 1094 1313 1313
intro 3481
intro 3482
mp 1100 1313 3483
intro 3484
dne 3485
mp 1094 3480 3486
mp 3441 3456 3487
mp 3436 3437 3488
intro 3489
mp 215 3432 3490
intro 3491
intro 3492
gen 3493
gen 3494
mp 1163 3428 3495
intro 3496
s 2569
+ 3498 1
= 3499 992
imp 3500 89
all 3501
imp 3502 89
= 7 3498
imp 3504 89
all 3505
imp 3506 89
* 51 17
s 3508
= 184 3509
imp 3510 89
all 3511
imp 3512 89
+ 3509 1
= 3514 5
imp 3515 89
all 3516
imp 3517 89
imp 3518 201
imp 3513 3519
s 55
spec 2280 3521 2281
spec 3520 1930 3522
= 208 3521
= 6 1
imp 3525 201
spec 125 208 1313
spec 3526 3521 3527
= 1 3498
= 3498 1
spec 15 1 1313
spec 14 51 3531
+ 5 51
= 1 3533
= 3533 1
s 1548
+ 5 0
s 3537
= 3538 208
add0 1
law 3540
refl 3536
law 3542
subst 3539 1548 1 3541 3543
addS 1 0
law 3545
subst 3535 3536 208 3544 3546
refl 2626
law 3548
subst 3534 2626 208 3547 3549
= 3498 208
spec 56 1 1313
refl 3521
law 3553
subst 3551 55 1 3552 3554
subst 3530 208 2626 3550 3555
subst 3530 2626 252 3532 3556
subst 3529 3521 252 3557 3554
subst 3525 2626 252 3532 3550
subst 3525 252 3521 3558 3559
mp 3524 3528 3560
mp 3507 3523 3561
= 3514 1167
imp 3563 89
all 3564
imp 3565 89
imp 2781 3518
imp 3566 3567
* 51 127
s 3569
+ 3570 1
= 3571 17
imp 3572 89
all 3573
imp 3574 89
= 3571 5
imp 3576 89
all 3577
imp 3578 89
imp 123 3579
imp 3575 3580
all 3581
spec 140 3521 1313
spec 3582 1930 3583
spec 3568 1930 3584
= 3514 69
imp 3586 89
all 3587
imp 3588 89
imp 123 3589
imp 477 3590
imp 956 3591
= 3514 163
imp 3593 89
all 3594
imp 3595 89
imp 123 3596
imp 477 3597
imp 983 3598
all 3599
all 3600
spec 1152 51 1313
spec 3601 1 3602
spec 3600 1 3603
spec 3592 1 3604
mp 291 3605 1313
spec 2993 1 2998
mp 2991 3607 3000
mp 291 3608 1313
mp 256 3606 3609
spec 107 1 1313
mp 107 3610 3611
mp 3503 3585 3612
= 1930 1930
= 992 1
imp 3615 2781
spec 125 1930 1313
spec 3616 1930 3617
refl 1930
law 3619
mp 3614 3618 3620
mp 1086 3613 3621
mp 3503 3562 3622
intro 3623
gen 3624
mp 1159 3497 3625
intro 3626
= 1142 3388
imp 3628 89
all 3629
imp 3630 89
s 1380
+ 3632 1
* 676 127
= 3633 3634
imp 3635 89
all 3636
imp 3637 89
+ 3634 1
= 3639 5
imp 3640 89
all 3641
imp 3642 89
= 3633 5
imp 3644 89
all 3645
imp 3646 89
imp 3643 3647
imp 3638 3648
* 827 142
s 3650
+ 3651 1
= 3652 17
imp 3653 89
all 3654
imp 3655 89
= 3652 5
imp 3657 89
all 3658
imp 3659 89
imp 123 3660
imp 3656 3661
all 3662
* 410 5
s 163
spec 140 3665 1313
spec 3663 3664 3666
spec 3649 70 3667
+ 161 51
+ 3669 1
= 3670 3388
imp 3671 89
all 3672
imp 3673 89
= 1142 3669
imp 3675 89
all 3676
imp 3677 89
+ 1380 51
= 3633 3679
imp 3680 89
all 3681
imp 3682 89
+ 3679 1
= 3684 5
imp 3685 89
all 3686
imp 3687 89
imp 3688 3647
imp 3683 3689
+ 163 51
spec 3663 3691 3666
spec 3690 3664 3692
= 3665 3691
= 1141 1
imp 3695 3647
spec 125 3665 1313
spec 3696 3691 3697
* 5 127
+ 51 3699
= 1 3669
= 3669 1
+ 3699 51
+ 846 1
+ 1 846
= 3704 3705
spec 15 3699 1313
spec 3706 51 3707
= 3669 2626
spec 1539 5 1540
refl 3691
law 3711
subst 3709 163 3699 3710 3712
subst 3702 3703 3700 3708 3713
subst 3701 3691 3700 3714 3712
s 3699
+ 846 51
= 1 3717
= 3717 1
+ 3699 0
s 3720
+ 846 0
s 3722
= 3723 208
add0 3699
law 3725
refl 3721
law 3727
subst 3724 3720 3699 3726 3728
addS 3699 0
law 3730
subst 3719 3721 3716 3729 3731
refl 3703
law 3733
subst 3718 3703 3716 3732 3734
= 1141 208
refl 3665
law 3737
subst 3736 163 3699 3710 3738
subst 3695 3716 3703 3735 3739
subst 3695 3703 3700 3708 3740
subst 3695 3700 3691 3715 3741
mp 3694 3698 3742
mp 3678 3693 3743
+ 161 17
+ 3745 1
= 3746 3388
imp 3747 89
all 3748
imp 3749 89
= 3670 3745
imp 3751 89
all 3752
imp 3753 89
+ 1380 127
= 3684 3755
imp 3756 89
all 3757
imp 3758 89
+ 3755 1
= 3760 5
imp 3761 89
all 3762
imp 3763 89
imp 3764 3688
imp 3759 3765
+ 3650 51
+ 3767 1
= 3768 17
imp 3769 89
all 3770
imp 3771 89
= 3768 5
imp 3773 89
all 3774
imp 3775 89
imp 123 3776
imp 3772 3777
all 3778
+ 163 5
spec 140 3691 1313
spec 3779 3780 3781
spec 3766 3664 3782
= 162 161
imp 3784 89
all 3785
imp 3786 89
= 1381 1380
imp 3788 89
all 3789
imp 3790 89
+ 1380 5
= 3684 3792
imp 3793 89
all 3794
imp 3795 89
imp 256 3796
imp 3791 3797
+ 3650 1
= 3799 3650
imp 3800 89
all 3801
imp 3802 89
+ 3650 17
+ 3804 1
+ 3650 5
= 3805 3806
imp 3807 89
all 3808
imp 3809 89
imp 123 3810
imp 3803 3811
all 3812
* 1414 547
+ 3814 1
= 3815 127
imp 3816 89
all 3817
imp 3818 89
+ 3814 17
+ 3820 1
= 3821 150
imp 3822 89
all 3823
imp 3824 89
imp 123 3825
imp 3819 3826
all 3827
all 3828
spec 159 163 1313
spec 3829 163 3830
spec 3813 51 3831
spec 3798 5 3832
spec 107 163 1313
mp 3787 3833 3834
mp 477 3835 1313
mp 3754 3783 3836
= 3780 3664
= 3745 1
imp 3839 3764
spec 125 3780 1313
spec 3840 3664 3841
+ 5 3699
= 1 3388
= 3388 1
+ 51 127
* 3846 5
+ 51 142
* 3848 17
= 3849 1
+ 2569 163
+ 3508 161
= 3852 1
+ 5 163
+ 17 161
= 3855 25
refl 3854
law 3857
subst 3856 163 3699 3710 3858
+ 1 161
= 3852 3860
spec 56 5 1313
refl 3851
law 3863
subst 3861 2569 5 3862 3864
subst 3853 3854 3843 3859 3865
* 3848 1
+ 55 583
= 3867 3868
spec 2592 127 2593
spec 3869 5 3870
subst 3850 3851 3843 3866 3871
= 3388 1585
= 674 1
+ 127 51
+ 1 142
= 143 3876
spec 15 127 1313
spec 3877 51 3878
+ 142 51
= 1 3880
= 3880 1
+ 127 0
s 3883
+ 142 0
s 3885
= 3886 208
add0 127
law 3888
refl 3884
law 3890
subst 3887 3883 127 3889 3891
addS 127 0
law 3893
subst 3882 3884 410 3892 3894
refl 3875
law 3896
subst 3881 3875 410 3895 3897
subst 3874 3875 3846 3879 3898
refl 3664
law 3900
subst 3873 410 3846 3899 3901
subst 3845 3847 3843 3872 3902
subst 3844 3664 3843 3903 3901
+ 3699 5
spec 3706 5 3707
= 3745 42
refl 3780
law 3908
subst 3907 163 3699 3710 3909
subst 3839 3905 3843 3906 3910
subst 3839 3843 3664 3904 3911
mp 3838 3842 3912
mp 3750 3837 3913
mp 3674 3744 3914
mp 3631 3668 3915
= 2735 142
imp 3917 89
all 3918
imp 3919 89
= 3639 581
imp 3921 89
all 3922
imp 3923 89
imp 136 3924
imp 3920 3925
= 2753 547
imp 3927 89
all 3928
imp 3929 89
= 2832 548
imp 3931 89
all 3932
imp 3933 89
imp 123 3934
imp 3930 3935
all 3936
s 1414
+ 3938 1
= 3939 127
imp 3940 89
all 3941
imp 3942 89
* 3938 17
+ 3944 1
= 3945 163
imp 3946 89
all 3947
imp 3948 89
imp 123 3949
imp 3943 3950
all 3951
all 3952
spec 172 410 1313
spec 3953 17 3954
spec 3937 5 3955
spec 3926 1 3956
mp 1140 3957 1313
mp 123 3958 1313
mp 3393 3916 3959
intro 3960
intro 3961
intro 3962
gen 3963
gen 3964
gen 3965
gen 3966
mp 1153 3627 3967
intro 3968
= 17 51
imp 3970 89
imp 718 1030
imp 3971 3972
imp 280 3973
spec 1130 5 1313
spec 3974 1 3975
mp 267 3976 1313
= 51 5
spec 2144 5 2145
mp 956 3979 1313
subst 472 5 51 1313 2197
mp 3978 3980 3981
intro 3982
mp 1126 3977 3983
spec 3012 1 3013
mp 201 3985 1313
mp 202 3984 3986
intro 3987
intro 3988
intro 3989
gen 3990
gen 3991
mp 1136 3969 3992
intro 3993
mp 313 1313 1313
intro 3995
intro 3996
mp 315 1313 3997
intro 3998
dne 3999
spec 312 5 4000
mp 267 4001 1313
mp 1126 4002 1313
mp 119 1313 4003
intro 4004
intro 4005
intro 4006
intro 4007
gen 4008
gen 4009
mp 1131 3994 4010
intro 4011
= 1082 183
imp 4013 89
all 4014
imp 4015 89
s 183
+ 4017 1
= 4018 1076
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4016 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 1123 4028
all 4029
= 1082 0
imp 4031 89
all 4032
imp 4033 89
= 252 1076
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
imp 4034 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
ind 1123
spec 4042 0 1313
mp 1073 4046 1313
intro 4047
mp 4044 4045 4048
= 1082 674
imp 4050 89
all 4051
imp 4052 89
s 674
+ 4054 1
= 4055 1076
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 1183 4065
spec 1119 5 1313
spec 4066 1 4067
mp 1101 4068 1313
mp 1117 1313 4069
intro 4070
gen 4071
mp 1122 1313 4072
intro 4073
dne 4074
intro 4075
gen 4076
mp 4030 4049 4077
mp 1124 4012 4078
intro 4079
= 3319 183
imp 4081 89
all 4082
imp 4083 89
s 6
* 4085 4085
= 4018 4086
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
imp 4084 4091
imp 4092 89
spec 1115 208 1313
* 4017 4017
= 7 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 3332 4100
imp 4101 89
= 8 2765
imp 4103 89
all 4104
imp 4105 89
= 1076 1
imp 4106 4107
imp 3332 4108
spec 229 3335 1313
spec 4109 6 4110
= 1107 5
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
= 8 410
imp 4117 89
all 4118
imp 4119 89
imp 4116 4120
spec 362 6 1313
spec 4121 3335 4122
mp 4023 4123 1313
mp 4084 4111 4124
mp 1098 1313 1313
intro 4126
intro 4127
mp 1100 1313 4128
intro 4129
dne 4130
mp 1098 4125 4131
spec 1089 208 1313
subst 4102 3335 6 4132 4133
mp 4093 4094 4134
intro 4135
mp 1117 1313 4136
intro 4137
spec 1115 1 1313
= 25 183
imp 4140 89
all 4141
imp 4142 89
imp 136 2781
imp 1172 4144
= 3031 17
imp 4146 89
all 4147
imp 4148 89
imp 123 3076
imp 4149 4150
all 4151
spec 140 1930 1313
spec 4152 5 4153
spec 4145 6 4154
mp 1094 4155 3486
spec 117 5 1313
mp 4143 4156 4157
mp 4016 1313 4158
mp 4022 4159 1313
intro 4160
mp 4025 4139 4161
intro 4162
mp 1117 1313 4163
intro 4164
mp 4023 4138 4165
intro 4166
dne 4167
intro 4168
gen 4169
gen 4170
mp 1120 4080 4171
intro 4172
spec 107 1930 1313
mp 1086 1313 4174
spec 1080 1 1313
mp 1080 4175 4176
intro 4177
gen 4178
mp 1090 4173 4179
intro 4180
s 1930
+ 1 1
+ 4182 4183
= 4184 3335
spec 1078 4183 1313
+ 5 5
+ 1074 4187
= 4188 1
+ 1 1930
+ 1 4190
+ 51 4191
= 1 1076
* 252 252
* 2537 2537
= 4195 1
+ 252 4190
spec 2541 1 2542
spec 2540 4190 4198
* 1 252
+ 2565 4200
* 51 2537
* 5 2537
+ 4202 4203
= 4204 1
+ 252 4200
+ 2537 4203
= 4207 2538
= 4203 1
+ 52 1930
* 5 51
+ 4211 992
+ 1 992
= 4212 4213
spec 53 1 1313
refl 4210
law 4216
subst 4214 52 1 4215 4217
* 5 252
+ 4211 59
= 4219 4220
spec 74 1 1313
spec 73 51 4222
spec 4221 1 4223
subst 4209 4210 4190 4218 4224
refl 4206
law 4226
subst 4208 4200 4190 4225 4227
+ 1 4203
= 4204 4229
= 4202 1
+ 1066 2569
= 4232 1
+ 51 55
+ 51 2569
= 4235 252
refl 4234
law 4237
subst 4236 55 1 3552 4238
+ 1 2569
= 4232 4240
refl 2566
law 4242
subst 4241 1066 51 2555 4243
subst 4233 4234 252 4239 4244
spec 2567 1 2574
subst 4231 2566 252 4245 4246
refl 4201
law 4248
subst 4230 2565 252 4247 4249
subst 4205 4206 4197 4228 4250
spec 2592 1 2593
spec 2591 252 4252
subst 4196 4201 4197 4251 4253
subst 4196 4197 4192 4199 4254
* 252 208
* 2537 6
= 4257 2589
refl 4256
law 4259
subst 4258 208 252 3559 4260
* 1 6
= 1076 4262
refl 3335
law 4264
subst 4263 208 252 3559 4265
subst 4107 4256 4194 4261 4266
subst 4107 4194 4192 4255 4267
subst 4193 3335 4192 4268 4265
+ 51 1930
+ 4270 4183
+ 51 992
+ 4272 4187
= 4273 1
+ 1930 4183
+ 51 4275
+ 992 4187
+ 51 4277
= 4278 252
= 4277 1
+ 1930 1
+ 1 4281
+ 992 5
+ 5 4283
= 4284 8
= 1082 4213
spec 15 1930 1313
spec 4286 1 4287
refl 4282
law 4289
subst 4285 4281 4190 4288 4290
+ 992 8
+ 5 1082
= 4292 4293
+ 1167 8
+ 5 1168
= 4295 4296
all 4297
spec 34 1930 1313
spec 4298 1 4299
spec 4294 1 4300
subst 4280 4282 4191 4291 4301
refl 4276
law 4303
subst 4279 4275 4191 4302 4304
+ 4272 1
+ 51 1082
= 4306 4307
spec 2541 1930 2542
spec 4308 4183 4309
subst 4274 4276 4192 4305 4310
+ 1 4187
= 4188 4312
= 1074 1
+ 1930 51
spec 4286 51 4287
+ 992 51
= 1 4317
= 4317 1
+ 1930 0
s 4320
+ 992 0
s 4322
= 4323 208
add0 1930
law 4325
refl 4321
law 4327
subst 4324 4320 1930 4326 4328
addS 1930 0
law 4330
subst 4319 4321 4182 4329 4331
refl 4315
law 4333
subst 4318 4315 4182 4332 4334
subst 4314 4315 4270 4316 4335
refl 4184
law 4337
subst 4313 4182 4270 4336 4338
subst 4189 4271 4192 4311 4339
subst 4189 4192 3335 4269 4340
mp 4185 4186 4341
intro 4342
gen 4343
mp 1081 4181 4344
intro 4345
+ 1060 0
= 4347 0
spec 1063 0 1313
= 4347 1
+ 0 0
add0 0
law 4352
= 4347 1548
mul0 0
law 4355
refl 4347
law 4357
subst 4354 1060 0 4356 4358
subst 4350 4351 0 4353 4359
mp 4348 4349 4360
intro 4361
mp 1065 1313 4362
= 2494 1066
spec 1068 0 1313
= 2494 1
= 1 1066
refl 1066
law 4368
subst 4367 1066 51 2555 4369
subst 4366 51 1066 4370 2498
mp 4364 4365 4371
intro 4372
mp 1070 4363 4373
intro 4374
mp 1073 4346 4375
intro 4376
spec 1042 1 1313
mp 291 4378 1313
mp 1030 4379 1313
imp 432 89
imp 291 4381
imp 4382 89
imp 4383 89
imp 303 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
spec 4387 1 1313
spec 1045 5 2975
mp 295 4391 1313
= 0 5
spec 2985 5 2986
spec 2993 5 2998
mp 2991 4395 3000
mp 956 4396 1313
mp 477 4394 4397
mp 4393 4398 2198
intro 4399
mp 1013 4392 4400
mp 206 4401 2300
intro 4402
mp 1520 2299 4403
mp 256 2297 4404
mp 2143 4405 2309
mp 291 1313 4406
spec 225 1 1313
spec 224 5 4408
mp 1013 2191 4400
mp 219 4409 4410
mp 1031 4411 1313
mp 299 4407 4412
intro 4413
mp 1050 2076 4414
intro 4415
mp 1053 4390 4416
intro 4417
intro 4418
mp 1031 1313 1313
intro 4420
intro 4421
mp 1033 1313 4422
intro 4423
dne 4424
mp 1031 4419 4425
intro 4426
mp 309 1313 1313
intro 4428
intro 4429
mp 1033 1313 4430
intro 4431
dne 4432
mp 309 4427 4433
intro 4434
mp 1034 1313 1313
intro 4436
intro 4437
mp 1036 1313 4438
intro 4439
dne 4440
mp 1034 4435 4441
intro 4442
mp 1036 1313 2078
intro 4444
dne 4445
mp 295 4443 4446
intro 4447
mp 1037 4448 1313
mp 4389 1313 4449
intro 4450
gen 4451
mp 1039 4380 4452
intro 4453
dne 4454
intro 4455
intro 4456
gen 4457
mp 1059 4377 4458
intro 4459
mp 206 1313 2222
intro 4461
intro 4462
intro 4463
gen 4464
gen 4465
mp 1047 4460 4466
intro 4467
imp 472 89
imp 4469 89
imp 309 4470
imp 4471 89
imp 4472 89
imp 303 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
spec 4476 1 1313
mp 1031 4428 1313
intro 4480
mp 1034 2076 4481
intro 4482
mp 1037 4479 4483
intro 4484
mp 4478 1313 4485
intro 4486
dne 4487
intro 4488
intro 4489
gen 4490
mp 313 2147 4491
intro 4492
mp 316 1313 4493
intro 4494
dne 4495
intro 4496
intro 4497
gen 4498
mp 1043 4468 4499
intro 4500
= 696 1167
imp 4502 89
all 4503
imp 4504 89
= 675 1894
imp 4506 89
all 4507
imp 4508 89
imp 3076 2807
imp 4509 4510
spec 2853 992 2854
spec 4511 17 4512
mp 4505 4513 1313
spec 3466 17 3467
imp 432 2324
imp 291 4516
spec 4517 1 1313
spec 1011 1 1313
mp 316 4519 1313
mp 291 4518 4520
mp 299 4521 1313
= 59 992
imp 4523 89
all 4524
imp 4525 89
= 70 1167
imp 4527 89
all 4528
imp 4529 89
= 1884 5
imp 4531 89
all 4532
imp 4533 89
imp 4534 267
imp 4530 4535
spec 283 1930 2337
spec 4536 17 4537
spec 4524 1 1313
mp 3614 4539 3620
intro 4540
mp 4526 4538 4541
mp 1021 4542 1313
mp 303 4522 4543
intro 4544
mp 1048 3313 4545
mp 123 3477 4546
mp 123 4547 4546
mp 3460 4515 4548
imp 207 2781
imp 4534 4550
spec 270 1930 1313
spec 4551 17 4552
mp 1021 4553 1313
mp 813 4554 1313
mp 1176 4549 4555
mp 1172 4514 4556
mp 3317 3318 4557
intro 4558
intro 4559
gen 4560
intro 4561
intro 4562
intro 4563
gen 4564
gen 4565
mp 1029 4501 4566
intro 4567
intro 2152
gen 4569
mp 1012 4568 4570
intro 4571
= 993 851
imp 4573 89
all 4574
imp 4575 89
imp 4576 1001
imp 1001 4576
imp 4578 89
imp 4577 4579
= 59 1167
imp 4581 89
all 4582
imp 4583 89
imp 4584 921
all 4585
imp 621 308
imp 295 4587
all 4588
* 127 142
= 59 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 303
imp 303 4594
imp 4596 89
imp 4595 4597
imp 4598 89
imp 4589 4599
= 59 161
imp 4601 89
all 4602
imp 4603 89
imp 4604 498
imp 498 4604
imp 4606 89
imp 4605 4607
imp 4608 89
imp 900 4609
all 4610
spec 912 5 1313
spec 4611 17 4612
spec 4600 1930 4613
imp 923 89
imp 923 4615
imp 4616 89
imp 4586 4617
imp 4617 4586
imp 4619 89
imp 4618 4620
= 59 1894
imp 4622 89
all 4623
imp 4624 89
imp 4625 867
all 4626
imp 869 942
imp 4628 89
imp 4627 4629
imp 4629 4627
imp 4631 89
imp 4630 4632
imp 4633 89
spec 951 1 1313
spec 950 1 4635
spec 4634 17 4636
mp 4619 1313 1313
intro 4638
intro 4639
mp 4621 4637 4640
intro 4641
dne 4642
imp 923 304
imp 304 923
imp 4645 89
imp 4644 4646
spec 970 1 1313
spec 969 17 4648
mp 316 4649 1313
mp 4645 1313 1313
intro 4651
intro 4652
mp 4647 4650 4653
intro 4654
dne 4655
imp 303 472
imp 472 303
imp 4658 89
imp 4657 4659
spec 978 1 1313
spec 977 17 4661
mp 316 4662 1313
mp 989 4663 1313
mp 4657 1313 1313
intro 4665
intro 4666
mp 4660 4664 4667
intro 4668
dne 4669
mp 303 4670 1313
mp 472 1313 4671
intro 4672
mp 304 4656 4673
mp 923 1313 4674
mp 923 4675 4674
intro 4676
mp 4617 4643 4677
mp 4586 4614 4678
mp 4577 1313 1313
intro 4680
intro 4681
mp 4580 4679 4682
intro 4683
dne 4684
= 142 1
= 272 1536
spec 66 17 1313
spec 4687 5 4688
= 1 646
refl 69
law 4691
subst 4690 69 127 1313 4692
subst 4686 69 1951 4689 4693
subst 4534 127 1951 4694 1313
mp 4576 4685 4695
mp 1001 1313 4696
intro 4697
subst 1877 1 17 1313 1313
spec 606 1 1313
= 142 208
imp 4701 89
all 4702
spec 213 127 1313
spec 2985 127 2986
= 287 142
imp 4706 89
all 4707
imp 4708 89
spec 2993 127 2998
mp 2991 4710 3000
imp 309 1571
imp 621 4712
all 4713
imp 4714 89
imp 4709 4715
mp 4709 1313 1313
intro 4717
intro 4718
mp 4716 1313 4719
intro 4720
dne 4721
mp 4709 4711 4722
mp 760 4705 4723
mp 1513 4724 1574
intro 4725
mp 1343 4704 4726
= 581 127
* 581 208
* 127 208
= 4729 4730
* 1486 208
* 142 208
= 4732 4733
= 1486 142
imp 4734 4735
* 827 127
* 4737 208
= 4738 236
= 4737 5
imp 4739 4740
all 4741
spec 244 581 1313
spec 4742 127 4743
spec 4736 1 4744
* 1486 1
= 4746 583
* 1486 547
= 4748 1
* 1904 5
* 3193 17
= 4751 1
= 827 1
* 1 547
= 550 4754
spec 66 142 1313
spec 4755 127 4756
= 1 1659
refl 701
law 4759
subst 4758 701 547 1313 4760
subst 4753 701 4590 4757 4761
subst 4752 547 4590 4762 1313
* 5 1904
= 1 4751
* 5 142
* 142 4766
* 547 841
= 4768 1
* 4766 142
* 841 1
* 17 550
= 4771 4772
spec 1980 142 1981
spec 4773 142 4774
* 581 142
= 4748 4754
spec 4755 5 4756
refl 4776
law 4779
subst 4777 581 4766 4778 4780
= 1 4748
* 547 70
= 4746 4783
* 1433 1
* 827 59
= 4785 4786
all 4787
spec 86 142 1313
spec 4788 5 4789
spec 4784 142 4790
subst 4782 4776 4767 4791 4780
subst 4769 4776 4770 4781 4792
subst 4769 4770 4764 4775 4793
* 142 581
* 547 1486
= 4796 550
refl 4795
law 4798
subst 4797 581 4766 4778 4799
* 3193 1
* 547 550
= 4801 4802
spec 4788 142 4789
spec 4803 5 4804
subst 4752 4795 4767 4800 4805
subst 4752 4767 4764 4794 4806
refl 4750
law 4808
subst 4765 4750 4764 4807 4809
subst 4749 4770 4764 4775 4781
subst 4749 4764 4750 4810 4811
subst 4749 4750 4590 4763 4812
subst 4747 142 208 1313 4813
mp 4731 4745 4814
mp 4728 1313 4815
intro 4816
gen 4817
mp 4703 4727 4818
intro 4819
dne 4820
mp 273 4700 4821
intro 4822
mp 608 1313 4823
mp 89 1313 4824
intro 4825
gen 4826
mp 1898 4699 4827
intro 4828
dne 4829
intro 4830
dne 4831
mp 1001 1313 4832
intro 4833
mp 4469 4698 4834
intro 4835
dne 4836
intro 4837
intro 4838
intro 4839
intro 4840
intro 4841
gen 4842
gen 4843
gen 4844
gen 4845
mp 1010 4572 4846
intro 4847
intro 2708
intro 4849
mp 961 1313 4850
intro 4851
dne 4852
mp 956 3979 4853
mp 3978 4854 3981
intro 4855
mp 1126 4002 4856
intro 4857
mp 972 1313 4858
spec 92 5 1313
subst 280 5 1 1313 4860
intro 4861
mp 864 4859 4862
intro 4863
intro 4864
intro 4865
gen 4866
gen 4867
mp 979 4848 4868
intro 4869
imp 3016 89
all 4871
imp 4872 89
spec 868 5 1313
mp 4873 4874 4860
mp 267 4875 1313
mp 1125 4856 4876
intro 4877
intro 4878
mp 964 1313 4879
mp 986 1313 1313
intro 4881
intro 4882
mp 988 1313 4883
intro 4884
dne 4885
spec 985 1 4886
mp 303 4887 1313
mp 309 4888 1313
subst 303 1 17 4889 1313
mp 276 1313 4890
intro 4891
dne 4892
intro 4893
intro 4894
gen 4895
intro 4896
mp 965 4880 4897
intro 4898
intro 4899
gen 4900
gen 4901
mp 971 4870 4902
intro 4903
= 272 646
imp 4905 89
all 4906
imp 4907 89
= 583 701
imp 4909 89
all 4910
imp 4911 89
= 59 1659
imp 4913 89
all 4914
imp 4915 89
imp 4916 867
all 4917
imp 621 867
all 4919
imp 4918 4920
imp 4912 4921
= 550 17
imp 4923 89
all 4924
imp 4925 89
imp 831 867
all 4927
imp 869 4928
imp 4926 4929
all 4930
spec 919 17 1313
spec 4931 69 4932
spec 4922 1 4933
= 69 69
spec 4906 5 1313
mp 4935 4936 4692
intro 4937
mp 4908 4934 4938
mp 941 4939 1313
mp 915 1313 4940
= 70 646
imp 4942 89
all 4943
imp 4944 89
= 272 701
imp 4946 89
all 4947
imp 4948 89
imp 4918 915
imp 4949 4950
= 583 17
imp 4952 89
all 4953
imp 4954 89
imp 869 4920
imp 4955 4956
all 4957
spec 919 5 1313
spec 4958 69 4959
spec 4951 1 4960
= 1951 69
spec 4943 17 1313
subst 4690 69 1951 4689 4692
mp 4962 4963 4964
intro 4965
mp 4945 4961 4966
mp 941 4967 1313
mp 869 4941 4968
intro 4969
intro 4970
mp 945 1313 4971
imp 498 898
spec 4973 1 1313
imp 939 303
imp 303 939
imp 4976 89
imp 4975 4977
imp 831 308
imp 295 4979
all 4980
imp 4916 498
imp 498 4916
imp 4983 89
imp 4982 4984
imp 4985 89
imp 4981 4986
= 59 1414
imp 4988 89
all 4989
imp 4990 89
imp 4991 308
imp 295 4992
all 4993
= 59 1419
imp 4995 89
all 4996
imp 4997 89
imp 4998 295
imp 295 4998
imp 5000 89
imp 4999 5001
imp 5002 89
imp 4994 5003
all 5004
spec 931 127 1313
spec 5005 17 5006
spec 4987 1 5007
imp 303 4587
all 5009
imp 915 869
imp 2334 5011
spec 919 1 1313
spec 918 5 5013
spec 5012 127 5014
mp 295 5015 1313
imp 621 898
all 5017
imp 4928 4981
spec 934 127 1313
spec 5019 5 5020
mp 5018 5021 1313
mp 5010 5016 5022
mp 4589 5008 5023
mp 4975 1313 1313
intro 5025
intro 5026
mp 4978 5024 5027
intro 5028
dne 5029
mp 939 5030 1313
mp 303 4974 5031
mp 295 5032 1313
intro 5033
intro 5034
gen 5035
intro 5036
mp 869 1313 1313
intro 5038
intro 5039
mp 943 1313 5040
intro 5041
dne 5042
mp 869 5037 5043
intro 5044
mp 915 1313 1313
intro 5046
intro 5047
mp 943 1313 5048
intro 5049
dne 5050
mp 915 5045 5051
intro 5052
mp 944 5053 1313
intro 5054
mp 946 4972 5055
intro 5056
gen 5057
gen 5058
gen 5059
mp 952 4904 5060
intro 5061
mp 303 4974 1313
mp 295 5063 1313
intro 5064
intro 5065
gen 5066
intro 5067
gen 5068
gen 5069
mp 935 5062 5070
intro 5071
imp 855 295
imp 295 855
imp 5074 89
imp 5073 5075
spec 4600 1 4613
mp 923 5077 1313
mp 5073 1313 1313
intro 5079
intro 5080
mp 5076 5078 5081
intro 5082
dne 5083
subst 267 69 1951 4689 1313
mp 855 5084 5085
intro 5086
mp 924 1313 5087
= 70 163
imp 5089 89
all 5090
imp 5091 89
imp 2334 5092
spec 896 1 1313
spec 895 5 5094
spec 5093 17 5095
mp 295 5096 1313
subst 267 1951 69 4964 5097
intro 5098
mp 925 5088 5099
intro 5100
intro 5101
gen 5102
gen 5103
gen 5104
mp 932 5072 5105
intro 5106
= 70 547
imp 5108 89
all 5109
imp 5110 89
= 550 5
imp 5112 89
all 5113
imp 5114 89
imp 5115 267
imp 5111 5116
spec 283 127 2337
spec 5117 17 5118
mp 498 5119 1313
mp 608 5120 1313
mp 303 4974 5121
mp 295 5122 1313
intro 5123
intro 5124
gen 5125
intro 5126
intro 5127
gen 5128
gen 5129
gen 5130
mp 920 5107 5131
intro 5132
* 17 51
spec 53 17 1313
= 59 163
imp 5136 89
all 5137
imp 5138 89
imp 303 877
imp 295 5140
all 5141
imp 5142 89
imp 873 5143
imp 5144 89
imp 5145 89
imp 97 5146
imp 5147 89
= 55 127
imp 5149 89
all 5150
imp 5151 89
imp 498 877
imp 303 5153
all 5154
imp 5155 89
imp 5152 5156
imp 5157 89
imp 5158 89
imp 873 5159
imp 5160 89
* 142 51
= 59 5162
imp 5163 89
all 5164
imp 5165 89
imp 939 5166
imp 4604 5167
imp 5161 5168
= 55 142
imp 5170 89
all 5171
imp 5172 89
imp 621 877
imp 498 5174
all 5175
imp 5176 89
imp 5173 5177
imp 5178 89
imp 5179 89
imp 5152 5180
imp 5181 89
= 59 5134
imp 5183 89
all 5184
imp 5185 89
imp 850 5186
imp 855 5187
imp 5182 5188
all 5189
imp 831 498
imp 621 5191
all 5192
imp 5193 89
imp 822 5194
imp 5195 89
imp 5196 89
imp 826 5197
imp 5198 89
imp 845 855
imp 850 5200
imp 5199 5201
all 5202
all 5203
spec 862 1 1313
spec 861 5 5205
spec 5204 51 5206
spec 5190 17 5207
spec 5169 1 5208
spec 888 1 1313
spec 887 5 5210
mp 900 5211 1313
mp 5148 5209 5212
= 1585 70
spec 5137 17 1313
= 1 163
spec 4687 1 4688
refl 70
law 5218
subst 5216 70 1585 5217 5219
mp 5214 5215 5220
intro 5221
mp 5139 5213 5222
mp 904 5223 1313
subst 267 5134 17 5135 5224
intro 5225
mp 905 1313 5226
= 70 142
imp 5228 89
all 5229
imp 5230 89
= 70 581
imp 5232 89
all 5233
imp 5234 89
imp 5231 5235
spec 895 17 5094
spec 5236 5 5237
mp 303 5238 1313
intro 5239
mp 906 5227 5240
intro 5241
intro 5242
gen 5243
gen 5244
gen 5245
mp 913 5133 5246
intro 5247
= 583 646
imp 5249 89
all 5250
imp 5251 89
* 127 64
= 5253 69
spec 5250 64 1313
* 142 1951
= 5256 1
* 272 5
* 581 17
= 5259 1585
refl 5258
law 5261
subst 5260 272 17 1313 5262
= 1 5259
* 581 1
* 142 59
= 5265 5266
* 548 1
* 547 59
= 5268 5269
all 5270
spec 86 127 1313
spec 5271 1 5272
spec 5267 5 5273
subst 5264 5258 5253 5274 5262
subst 5257 5258 69 5263 5275
mp 5254 5255 5276
intro 5277
mp 5252 1313 5278
intro 5279
gen 5280
mp 275 1313 5281
intro 5282
dne 5283
intro 5284
gen 5285
gen 5286
gen 5287
mp 897 5248 5288
intro 5289
spec 97 5 1313
mp 873 1313 5291
mp 97 1313 2168
spec 865 1 1313
spec 864 51 5294
mp 308 5295 5064
intro 5296
intro 5297
gen 5298
mp 880 5293 5299
intro 5300
mp 883 5292 5301
intro 5302
intro 5303
gen 5304
gen 5305
mp 889 5290 5306
intro 5307
gen 4862
gen 5309
mp 866 5308 5310
intro 5311
* 127 827
= 59 5313
imp 5314 89
all 5315
imp 5316 89
* 127 547
= 59 5318
imp 5319 89
all 5320
imp 5321 89
* 142 1414
= 59 5323
imp 5324 89
all 5325
imp 5326 89
* 142 827
= 59 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 295
imp 5327 5333
all 5334
imp 5335 89
imp 5322 5336
imp 5337 89
imp 5338 89
imp 5317 5339
imp 5340 89
imp 5341 89
all 5342
* 547 1696
= 59 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 499
all 5349
imp 5350 89
imp 295 5351
imp 5352 89
imp 5353 89
imp 5327 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
spec 802 4766 1313
spec 5359 3699 5360
= 70 4590
imp 5362 89
all 5363
imp 5364 89
= 272 5318
imp 5366 89
all 5367
imp 5368 89
= 272 5313
imp 5370 89
all 5371
imp 5372 89
mp 5338 1313 1313
intro 5374
intro 5375
mp 5340 1313 5376
intro 5377
dne 5378
mp 5335 1313 1313
intro 5380
intro 5381
mp 5337 5379 5382
intro 5383
dne 5384
spec 5334 17 5385
= 841 841
spec 5371 547 1313
refl 841
law 5389
mp 5387 5388 5390
intro 5391
mp 5373 5386 5392
= 846 846
spec 5367 142 1313
refl 846
law 5396
mp 5394 5395 5397
intro 5398
mp 5369 5393 5399
* 142 547
= 272 5401
imp 5402 89
all 5403
imp 5404 89
= 70 5401
imp 5406 89
all 5407
imp 5408 89
= 583 5
imp 5410 89
all 5411
imp 5412 89
imp 280 5413
imp 608 5414
imp 267 5115
imp 4926 5416
all 5417
spec 284 17 1313
spec 5418 5 5419
spec 5415 4590 5420
= 272 5328
imp 5422 89
all 5423
imp 5424 89
= 272 5323
imp 5426 89
all 5427
imp 5428 89
* 547 1414
= 59 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 303
imp 5348 5435
= 70 5328
imp 5437 89
all 5438
imp 5439 89
all 5436
imp 5441 89
imp 5440 5442
= 70 5323
imp 5444 89
all 5445
imp 5446 89
imp 5443 89
imp 5448 89
imp 5447 5449
mp 5448 1313 1313
intro 5451
intro 5452
mp 5450 1313 5453
intro 5454
dne 5455
mp 5441 1313 1313
intro 5457
intro 5458
mp 5443 5456 5459
intro 5460
dne 5461
spec 5436 17 5462
mp 5429 5463 1313
mp 5425 5464 1313
mp 276 5421 5465
* 547 827
= 59 5467
imp 5468 89
all 5469
imp 5470 89
= 4746 548
imp 5472 89
all 5473
imp 5474 89
imp 267 5475
* 1419 1
= 5477 1433
imp 5478 89
all 5479
imp 5480 89
imp 267 5481
all 5482
spec 811 127 1313
spec 5483 1 5484
spec 5476 142 5485
= 59 1696
imp 5487 89
all 5488
imp 5489 89
imp 4991 831
imp 5490 5491
= 550 827
imp 5493 89
all 5494
imp 5495 89
all 5492
imp 5497 89
imp 5496 5498
= 550 1414
imp 5500 89
all 5501
imp 5502 89
imp 5499 89
imp 5504 89
imp 5503 5505
mp 5504 1313 1313
intro 5507
intro 5508
mp 5506 1313 5509
intro 5510
dne 5511
mp 5497 1313 1313
intro 5513
intro 5514
mp 5499 5512 5515
intro 5516
dne 5517
spec 5492 1 5518
= 5265 5323
imp 5520 89
all 5521
imp 5522 89
imp 1370 89
imp 5475 267
imp 5524 5525
imp 1408 89
imp 5481 267
imp 5527 5528
all 5529
spec 817 127 1313
spec 5530 1 5531
spec 5526 827 5532
mp 1343 5533 1313
subst 1537 272 5 1313 1543
mp 5447 1313 1313
intro 5536
intro 5537
mp 5450 1313 5538
intro 5539
dne 5540
subst 5348 5 272 5535 5541
mp 5523 5534 5542
mp 4991 5519 5543
= 5265 5328
imp 5545 89
all 5546
imp 5547 89
spec 5526 547 5532
mp 1343 5549 1313
mp 5440 1313 1313
intro 5551
intro 5552
mp 5443 5456 5553
intro 5554
dne 5555
subst 5434 5 272 5535 5556
mp 5548 5550 5557
mp 831 5544 5558
mp 621 5486 5559
subst 5471 272 5 1313 5560
mp 5409 5466 5561
mp 5405 1313 5562
intro 5563
gen 5564
mp 279 5400 5565
intro 5566
dne 5567
mp 5365 1313 5568
intro 5569
gen 5570
mp 5343 5361 5571
intro 5572
dne 5573
mp 855 1313 5574
intro 5575
= 1 851
= 1536 0
spec 49 17 1313
subst 5578 0 5 2198 5579
refl 1951
law 5581
subst 5577 1951 0 5580 5582
spec 102 1 1313
subst 267 0 1951 5583 5584
mp 855 1313 5585
intro 5586
mp 1013 5576 5587
intro 5588
dne 5589
intro 5590
intro 5591
intro 5592
gen 5593
gen 5594
gen 5595
gen 5596
gen 5597
mp 863 5312 5598
intro 5599
spec 274 1 1313
mp 1343 4704 1313
* 163 208
= 5603 235
* 161 208
= 5605 4730
= 161 127
imp 5606 5607
* 1380 208
= 5609 236
= 1380 5
imp 5610 5611
all 5612
spec 244 163 1313
spec 5613 17 5614
spec 5608 1 5615
* 161 1
= 5617 272
* 161 547
= 5619 1
* 701 5
* 1659 17
= 5622 1
spec 4755 17 4756
subst 5623 161 846 5624 1313
* 5 4590
= 1 5622
* 4590 5
* 5401 17
= 5629 1
* 127 4766
* 142 841
= 5632 1
* 3699 142
* 846 1
* 17 583
= 5635 5636
spec 1980 127 1981
spec 5637 142 5638
* 163 142
= 5619 4754
refl 5640
law 5642
subst 5641 163 3699 3710 5643
= 1 5619
* 142 70
= 5617 5646
spec 5271 5 5272
spec 5647 142 5648
subst 5645 5640 5631 5649 5643
subst 5633 5640 5634 5644 5650
subst 5633 5634 5626 5639 5651
* 127 581
* 142 1486
= 5654 583
refl 5653
law 5656
subst 5655 581 4766 4778 5657
* 5401 1
* 142 550
= 5659 5660
spec 5271 142 5272
spec 5661 5 5662
subst 5630 5653 5631 5658 5663
subst 5630 5631 5626 5652 5664
= 5622 1585
refl 5621
law 5667
subst 5666 701 4590 4757 5668
subst 5623 5628 5626 5665 5669
subst 5627 5621 5626 5670 5668
subst 5620 5634 5626 5639 5644
subst 5620 5626 5621 5671 5672
subst 5620 5621 846 5625 5673
subst 5618 142 208 1313 5674
mp 5604 5616 5675
mp 1342 1313 5676
intro 5677
gen 5678
mp 4703 5602 5679
intro 5680
dne 5681
mp 264 5601 5682
intro 5683
mp 276 1313 5684
intro 5685
gen 5686
mp 807 1313 5687
intro 5688
dne 5689
intro 5690
intro 5691
gen 5692
gen 5693
gen 5694
mp 818 5600 5695
intro 5696
* 701 1
= 5698 161
imp 5699 89
all 5700
imp 5701 89
spec 5700 1 1313
= 5621 1
* 127 70
* 142 163
= 5706 583
refl 5705
law 5708
subst 5707 70 5 1313 5709
* 1 851
= 1 5706
= 5706 1
* 127 1585
* 142 3699
= 5715 1
* 1 646
* 5 701
= 5718 59
spec 1539 17 1540
refl 5717
law 5721
subst 5719 646 851 5720 5722
* 1536 17
* 4766 1
* 5 583
= 5725 5726
spec 85 127 1964
spec 5727 17 5728
* 272 17
* 581 127
= 5731 1536
refl 5730
law 5733
subst 5732 272 1536 1541 5734
= 1 5731
spec 5267 17 5273
subst 5736 5730 5714 5737 5734
subst 5716 5730 5724 5735 5738
subst 5716 5724 5717 5729 5739
subst 5716 5717 5711 5723 5740
subst 5707 70 1585 5217 5709
subst 5713 5714 5711 5741 5742
subst 5712 5705 5711 5743 5709
* 851 1
= 5628 1
* 17 1536
= 5631 1
* 1585 127
* 3699 1
* 5 272
= 5750 5751
spec 85 17 1964
spec 5752 127 5753
* 70 127
= 5640 1538
refl 5755
law 5757
subst 5756 70 1585 5217 5758
= 1 5640
all 5267
spec 86 17 1313
spec 5761 1 5762
spec 1979 127 5763
subst 5760 5755 5747 5764 5758
subst 5748 5755 5749 5759 5765
subst 5748 5749 5711 5754 5766
* 17 272
= 5653 272
refl 5768
law 5770
subst 5769 272 1536 1541 5771
* 4590 1
* 127 583
= 5773 5774
spec 5761 127 5762
spec 5775 1 5776
subst 5746 5768 5747 5772 5777
subst 5746 5747 5711 5767 5778
= 5621 64
refl 804
law 5781
subst 5780 646 851 5720 5782
subst 5704 5745 5711 5779 5783
subst 5704 5711 5705 5744 5784
subst 5704 5705 163 5710 5785
mp 805 5703 5786
intro 5787
mp 5702 1313 5788
intro 5789
gen 5790
mp 266 1313 5791
intro 5792
dne 5793
intro 5794
gen 5795
gen 5796
gen 5797
mp 812 5697 5798
intro 5799
imp 621 499
all 5801
imp 5802 89
imp 295 5803
imp 5804 89
imp 5805 89
imp 498 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 3212 5811
= 25 142
imp 5813 89
all 5814
imp 5815 89
imp 5816 797
all 5817
spec 800 5 1313
spec 5818 5 5819
spec 5812 1 5820
mp 3097 5821 3151
gen 5822
gen 5823
mp 803 5800 5824
intro 5825
= 25 410
imp 5827 89
all 5828
imp 5829 89
imp 5830 797
all 5831
all 5832
imp 800 5833
all 5834
= 25 0
imp 5836 89
all 5837
imp 5838 89
imp 5839 797
all 5840
all 5841
ind 800
imp 303 393
all 5844
imp 5845 89
imp 92 5846
imp 5847 89
imp 5848 89
imp 295 5849
imp 5850 89
spec 795 1 1313
imp 303 303
imp 295 5853
all 5854
imp 5855 89
imp 4873 5856
imp 5857 89
imp 5858 89
imp 267 5859
imp 5860 89
spec 391 5 1313
mp 5839 5862 1313
subst 472 5 0 5863 2197
spec 401 1 1313
subst 5861 0 5 5864 5865
mp 5851 5852 5866
intro 5867
intro 5868
gen 5869
gen 5870
mp 5842 5843 5871
imp 447 310
= 454 17
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 432 5878
imp 5879 89
imp 453 5880
imp 5881 89
imp 5873 5882
imp 5883 89
imp 5884 89
all 5885
spec 493 1 1313
spec 492 5 5887
imp 784 89
all 5889
imp 5890 89
imp 638 89
all 5892
= 25 547
imp 5894 89
all 5895
imp 5896 89
imp 5897 797
= 25 827
imp 5899 89
all 5900
imp 5901 89
imp 5902 797
all 5903
spec 5904 1 1313
spec 5898 17 5905
= 7 674
imp 5907 89
all 5908
imp 5909 89
spec 323 1 1313
spec 322 127 5911
= 128 674
imp 5913 89
all 5914
imp 5915 89
imp 3140 201
imp 764 5917
spec 2280 17 2281
spec 5918 410 5919
mp 5881 1313 1313
intro 5921
intro 5922
mp 5883 1313 5923
intro 5924
dne 5925
mp 453 5926 1625
mp 432 1313 1313
intro 5928
intro 5929
mp 5879 5927 5930
intro 5931
dne 5932
mp 432 5920 5933
mp 5916 5934 1313
mp 5910 5912 5935
mp 3145 5906 5936
imp 831 622
all 5938
imp 5939 89
imp 498 5940
imp 5941 89
imp 5942 89
imp 621 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
spec 5946 1 1313
= 17 127
imp 1370 5950
+ 550 127
= 5952 142
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 700 5957
imp 5958 89
imp 1375 5959
imp 5960 89
imp 5951 5961
imp 5962 89
imp 831 295
imp 498 5964
all 5965
imp 5966 89
imp 621 5967
imp 5968 89
imp 5969 89
imp 303 5970
imp 5971 89
imp 5972 5945
imp 5963 5973
= 5 142
imp 1408 5975
= 184 827
imp 5977 89
all 5978
imp 5979 89
* 827 1
+ 5981 17
= 5982 547
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
imp 1413 5989
imp 5990 89
imp 5976 5991
imp 5992 89
imp 4991 295
imp 303 5994
all 5995
imp 5996 89
imp 831 5997
imp 5998 89
imp 5999 89
imp 295 6000
imp 6001 89
imp 4991 5964
all 6003
imp 6004 89
imp 621 6005
imp 6006 89
imp 6007 89
imp 831 6008
imp 6009 89
imp 6002 6010
imp 5993 6011
all 6012
= 827 0
imp 6014 755
= 252 1414
imp 6016 89
all 6017
imp 6018 89
= 184 1414
imp 6020 89
all 6021
imp 6022 89
* 1414 1
+ 6024 17
= 6025 127
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
imp 6019 6032
imp 6033 89
imp 6015 6034
imp 6035 89
imp 5490 295
imp 303 6037
all 6038
imp 6039 89
imp 4991 6040
imp 6041 89
imp 6042 89
imp 295 6043
imp 6044 89
imp 5490 508
all 6046
imp 6047 89
imp 303 6048
imp 6049 89
imp 6050 89
imp 4991 6051
imp 6052 89
imp 6045 6053
imp 6036 6054
all 6055
all 6056
spec 789 127 1313
spec 6057 17 6058
spec 6013 5 6059
spec 5974 1 6060
mp 776 6061 1313
mp 638 6062 1313
mp 784 5949 6063
intro 6064
mp 5948 1313 6065
intro 6066
gen 6067
mp 5893 5937 6068
intro 6069
dne 6070
mp 5891 1313 6071
intro 6072
gen 6073
mp 5886 5888 6074
intro 6075
dne 6076
mp 797 1313 6077
intro 6078
subst 5861 0 5 2198 5865
mp 5851 5852 6080
intro 6081
mp 797 1313 6082
intro 6083
mp 1013 6079 6084
intro 6085
dne 6086
intro 6087
gen 6088
gen 6089
intro 6090
gen 6091
mp 5835 5872 6092
mp 801 5826 6093
intro 6094
imp 621 5964
all 6096
imp 6097 89
imp 621 6098
imp 6099 89
imp 6100 89
imp 498 6101
imp 6102 89
imp 6103 5945
imp 831 499
all 6105
imp 6106 89
imp 295 6107
imp 6108 89
imp 6109 89
imp 621 6110
imp 6111 89
imp 303 5964
all 6113
imp 6114 89
imp 621 6115
imp 6116 89
imp 6117 89
imp 295 6118
imp 6119 89
imp 6112 6120
all 6121
spec 519 17 1313
spec 6122 127 6123
spec 6104 1 6124
+ 142 550
= 559 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
+ 142 1433
+ 547 5981
= 6134 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 5972 6103
imp 6142 6143
+ 547 1711
+ 127 6024
= 6145 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 621 5994
all 6154
imp 6155 89
imp 831 6156
imp 6157 89
imp 6158 89
imp 498 6159
imp 6160 89
imp 6161 6002
imp 6153 6162
all 6163
+ 142 1739
* 1696 1
+ 127 6166
= 6165 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 498 6037
all 6175
imp 6176 89
imp 4991 6177
imp 6178 89
imp 6179 89
imp 303 6180
imp 6181 89
imp 6182 6045
imp 6174 6183
all 6184
all 6185
spec 643 127 1313
spec 6186 5 6187
spec 6164 17 6188
spec 6144 1 6189
imp 1370 448
+ 550 5
= 6192 142
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 710 6197
imp 6198 89
imp 1375 6199
imp 6200 89
imp 6191 6201
imp 6202 89
+ 17 1433
= 6204 6135
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6203 6211
imp 471 1571
= 478 547
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 299 6218
imp 6219 89
imp 477 6220
imp 6221 89
imp 6213 6222
imp 6223 89
+ 827 272
= 535 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6224 6232
all 6233
spec 752 17 1313
spec 6234 127 6235
spec 6212 5 6236
mp 776 6237 1313
mp 6133 6190 6238
mp 638 6239 1313
mp 630 6125 6240
intro 6241
intro 6242
gen 6243
gen 6244
gen 6245
gen 6246
mp 790 6095 6247
intro 6248
imp 1266 89
all 6250
imp 1505 89
all 6252
imp 6253 89
imp 477 6254
imp 6255 89
imp 664 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
spec 672 17 1313
spec 6261 5 6262
+ 547 583
= 582 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
spec 6269 1 1313
+ 5 70
* 17 0
+ 127 6274
= 6273 6275
spec 744 0 1313
= 535 1
+ 163 17
= 6279 1
* 127 0
+ 142 6281
= 1 6282
= 6282 1
= 6282 143
mul0 17
law 6286
refl 6275
law 6288
subst 6285 6274 0 6287 6289
subst 6284 3883 127 3889 6290
subst 6283 6275 127 6291 6289
= 5 127
imp 447 6293
+ 272 17
= 6295 142
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 2431 6300
imp 6301 89
imp 453 6302
imp 6303 89
imp 6294 6304
imp 6305 89
imp 1636 89
imp 754 1571
+ 583 5
= 6309 547
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 345 6314
imp 6315 89
imp 760 6316
imp 6317 89
imp 6308 6318
imp 6319 89
imp 6320 1256
imp 6307 6321
= 1487 827
imp 6323 89
imp 1379 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 1375 6329
imp 6330 89
imp 1485 6331
imp 6332 89
= 1 547
imp 1370 6334
= 6192 827
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 710 6340
imp 6341 89
imp 1375 6342
imp 6343 89
imp 6335 6344
imp 6345 89
imp 6346 712
imp 6333 6347
all 6348
= 647 1414
imp 6350 89
imp 345 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 453 6356
imp 6357 89
imp 645 6358
imp 6359 89
= 1 827
imp 447 6361
= 454 1414
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 432 6367
imp 6368 89
imp 453 6369
imp 6370 89
imp 6362 6371
imp 6372 89
= 433 827
imp 6373 6374
imp 6360 6375
all 6376
all 6377
spec 740 127 1313
spec 6378 17 6379
spec 6349 1 6380
spec 6322 5 6381
mp 1266 6382 1313
mp 6306 6383 1313
subst 6280 127 6275 6292 6384
+ 1585 5
= 1 6279
= 6279 42
refl 478
law 6389
subst 6388 70 1585 5217 6390
subst 6387 478 6386 6391 6390
+ 5 1585
= 25 42
spec 15 5 1313
spec 6394 1585 6395
= 535 25
refl 6273
law 6398
subst 6397 70 1585 5217 6399
subst 6278 6393 6386 6396 6400
subst 6278 6386 478 6392 6401
subst 6278 478 6275 6385 6402
mp 6276 6277 6403
intro 6404
mp 746 6272 6405
intro 6406
mp 6271 1313 6407
intro 6408
gen 6409
mp 6251 6263 6410
intro 6411
dne 6412
intro 6413
gen 6414
gen 6415
gen 6416
mp 753 6249 6417
intro 6418
imp 754 447
= 3068 547
imp 6421 89
imp 710 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 760 6427
imp 6428 89
imp 6420 6429
imp 6430 89
imp 6320 651
imp 6431 6432
imp 760 6433
imp 6346 715
imp 6333 6435
imp 1375 6436
all 6437
imp 6374 89
imp 432 6439
imp 6440 89
imp 6373 6441
imp 6360 6442
imp 453 6443
all 6444
all 6445
spec 734 127 1313
spec 6446 17 6447
spec 6438 5 6448
spec 6434 1 6449
mp 453 6450 1625
mp 658 6451 1313
mp 465 6452 1313
mp 434 1313 1313
intro 6454
intro 6455
mp 436 6453 6456
intro 6457
dne 6458
mp 434 1313 6459
intro 6460
+ 646 5
= 6462 1
mp 449 1313 1313
intro 6464
intro 6465
mp 464 1313 6466
intro 6467
dne 6468
mp 447 6469 1313
spec 3 1 1313
= 6462 13
= 646 1585
subst 6473 17 0 1313 4692
subst 3154 1566 0 1582 6474
refl 433
law 6476
subst 6472 69 0 6475 6477
subst 6463 2 1 6471 6478
subst 6463 1 127 6470 6479
mp 434 1313 6480
intro 6481
mp 813 6461 6482
intro 6483
dne 6484
intro 6485
intro 6486
gen 6487
gen 6488
gen 6489
gen 6490
mp 741 6419 6491
intro 6492
mp 453 1612 1313
= 6462 142
imp 6495 89
imp 764 6496
imp 6497 89
= 765 547
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 764 6503
imp 6504 89
imp 700 6500
imp 6506 89
+ 1659 1
= 6508 827
imp 6509 89
imp 1379 6510
imp 6511 89
imp 755 89
imp 1689 6513
= 1394 827
imp 6515 89
imp 1379 6516
imp 6517 89
= 142 5
imp 6519 718
imp 6520 89
imp 6518 6521
imp 1664 6522
spec 1695 1 1768
spec 6523 17 6524
mp 1654 6525 1313
mp 6507 6526 1313
mp 755 1313 1313
intro 6528
intro 6529
mp 6514 6527 6530
intro 6531
dne 6532
subst 6512 5 17 6533 1313
intro 6534
mp 700 1313 1313
mp 6499 6536 1313
intro 6537
mp 6507 6535 6538
mp 706 1313 6539
intro 6540
gen 6541
mp 6501 1313 6542
intro 6543
dne 6544
intro 6545
mp 6502 1313 1313
intro 6547
intro 6548
mp 6504 1313 6549
intro 6550
dne 6551
mp 6502 6546 6552
intro 6553
mp 764 1313 1313
intro 6555
intro 6556
mp 6504 1313 6557
intro 6558
dne 6559
mp 764 6554 6560
intro 6561
imp 754 5975
imp 760 6505
imp 6564 89
imp 6563 6565
mp 6564 1313 1313
intro 6567
intro 6568
mp 6566 1313 6569
intro 6570
dne 6571
mp 760 6572 1313
mp 6505 6562 6573
intro 6574
mp 648 6575 1809
intro 6576
mp 345 6577 1817
intro 6578
mp 651 6579 1313
mp 6498 1313 6580
intro 6581
gen 6582
mp 653 6494 6583
intro 6584
dne 6585
intro 6586
intro 6587
intro 6588
gen 6589
gen 6590
gen 6591
gen 6592
mp 735 6493 6593
intro 6594
= 547 208
imp 6596 89
all 6597
spec 403 142 1313
= 252 410
imp 6600 89
all 6601
imp 6602 89
= 252 674
imp 6604 89
all 6605
imp 6606 89
imp 2807 256
imp 6607 6608
spec 2996 183 2997
spec 6609 142 6610
imp 112 408
spec 190 0 1313
spec 6612 17 6613
mp 1618 6614 1620
mp 6603 6611 6615
intro 6536
intro 6617
mp 705 1313 6618
intro 6619
dne 6620
mp 700 6616 6621
mp 1375 6599 6622
= 142 17
imp 716 89
imp 6624 6625
imp 6626 89
= 675 6
imp 6628 89
all 6629
imp 6630 89
* 208 142
+ 6632 127
= 6633 827
imp 6634 89
imp 6631 6635
imp 6636 89
* 208 17
+ 6638 5
= 6639 827
imp 6640 89
imp 188 6641
imp 6642 89
= 128 547
imp 6644 89
all 6645
imp 6646 89
= 3234 5
imp 6648 89
all 6649
imp 6650 89
= 8 827
imp 6652 89
all 6653
imp 6654 89
= 547 1
imp 6655 6656
imp 6651 6657
spec 229 142 1313
spec 6658 17 6659
* 6 127
+ 6661 17
= 6662 1414
+ 58 142
= 6664 1414
imp 6665 3145
imp 6663 6666
imp 2923 6667
= 675 410
imp 6669 89
all 6670
imp 6671 89
* 183 5
+ 6673 127
= 6674 1696
* 183 1
+ 6676 547
= 6677 1696
imp 6678 219
imp 6675 6679
imp 6672 6680
all 6681
= 2735 674
imp 6683 89
all 6684
imp 6685 89
+ 3664 142
= 6687 1724
+ 415 17
= 6689 1724
imp 6690 219
imp 6688 6691
imp 6686 6692
all 6693
all 6694
= 682 1750
= 685 1750
imp 6697 219
imp 6696 6698
imp 680 6699
all 6700
all 6701
all 6702
v n11
= 682 6704
= 685 6704
imp 6706 219
imp 6705 6707
imp 680 6708
all 6709
all 6710
all 6711
all 6712
spec 694 827 1313
spec 6713 1 6714
spec 6703 5 6715
spec 6695 127 6716
spec 6682 17 6717
spec 6668 142 6718
mp 188 6719 1313
mp 6640 6720 1313
mp 6634 6721 1313
mp 3123 6660 6722
= 2735 183
imp 6724 89
all 6725
imp 6726 89
* 6 547
+ 6728 142
= 6729 1414
+ 58 17
= 6731 1414
imp 6732 6655
imp 6730 6733
imp 6727 6734
= 2753 410
imp 6736 89
all 6737
imp 6738 89
+ 6673 547
= 6740 1696
+ 6676 127
= 6742 1696
imp 6743 219
imp 6741 6744
imp 6739 6745
all 6746
= 3939 674
imp 6748 89
all 6749
imp 6750 89
+ 3664 827
= 6752 1724
imp 6753 6691
imp 6751 6754
all 6755
all 6756
spec 6703 127 6715
spec 6757 5 6758
spec 6747 142 6759
spec 6735 17 6760
mp 6631 6761 1313
mp 6634 6762 1313
mp 6640 6763 1313
mp 6647 6723 6764
mp 6624 1313 6765
+ 6632 5
= 6633 6767
= 3876 42
imp 6769 6624
+ 1 547
= 6771 13
imp 6772 1688
all 6773
spec 46 127 1313
spec 6774 5 6775
spec 6770 6632 6776
= 6729 1
= 1414 1
= 6662 6731
refl 142
law 6781
subst 6334 142 17 6765 6782
refl 6639
law 6784
subst 6780 17 142 6783 6785
= 1 6662
subst 6787 6639 827 1313 6785
subst 6779 6639 6767 6786 6788
subst 6778 827 6767 6789 1313
mp 6768 6777 6790
mp 716 6766 6791
intro 6792
intro 6793
mp 6640 1313 1313
intro 6795
intro 6796
mp 6642 1313 6797
intro 6798
dne 6799
mp 6640 6794 6800
intro 6801
mp 188 1313 1313
intro 6803
intro 6804
mp 6642 1313 6805
intro 6806
dne 6807
mp 188 6802 6808
intro 6809
+ 1536 17
= 6811 1414
imp 6812 89
imp 2277 6813
imp 6814 89
subst 6815 547 208 1313 1313
mp 6643 6810 6816
intro 6817
mp 6634 1313 1313
intro 6819
intro 6820
mp 6636 1313 6821
intro 6822
dne 6823
mp 6634 6818 6824
intro 6825
mp 6631 1313 1313
intro 6827
intro 6828
mp 6636 1313 6829
intro 6830
dne 6831
mp 6631 6826 6832
intro 6833
+ 4754 142
= 6835 1414
imp 6836 89
imp 2749 6837
imp 6838 89
subst 6839 547 208 1313 1313
mp 6637 6834 6840
mp 6627 1313 6841
intro 6842
gen 6843
mp 6598 6623 6844
intro 6845
dne 6846
intro 6847
intro 6848
gen 6849
gen 6850
gen 6851
gen 6852
gen 6853
gen 6854
mp 728 6595 6855
intro 6856
+ 2818 142
s 6858
+ 6859 1
= 6860 6858
imp 6861 89
all 6862
imp 6863 89
spec 196 682 1313
* 676 5
+ 6866 127
+ 6867 1
= 6868 6858
imp 6869 89
all 6870
imp 6871 89
= 6860 6867
imp 6873 89
all 6874
imp 6875 89
* 2752 127
+ 6877 547
s 6878
+ 6879 1
+ 2831 142
= 6880 6881
imp 6882 89
all 6883
imp 6884 89
+ 6881 1
= 6886 5
imp 6887 89
all 6888
imp 6889 89
= 6880 5
imp 6891 89
all 6892
imp 6893 89
imp 6890 6894
imp 6885 6895
* 3938 142
+ 6897 827
s 6898
+ 6899 1
= 6900 17
imp 6901 89
all 6902
imp 6903 89
= 6900 5
imp 6905 89
all 6906
imp 6907 89
imp 123 6908
imp 6904 6909
all 6910
s 682
spec 140 6912 1313
spec 6911 685 6913
spec 6896 682 6914
+ 2818 676
+ 6916 1
= 6917 6867
imp 6918 89
all 6919
imp 6920 89
= 6860 6916
imp 6922 89
all 6923
imp 6924 89
+ 6877 2752
= 6880 6926
imp 6927 89
all 6928
imp 6929 89
+ 6926 1
= 6931 5
imp 6932 89
all 6933
imp 6934 89
imp 6935 6894
imp 6930 6936
+ 681 674
spec 6911 6938 6913
spec 6937 685 6939
+ 2818 674
+ 6941 1
= 6942 6916
imp 6943 89
all 6944
imp 6945 89
= 6860 6941
imp 6947 89
all 6948
imp 6949 89
+ 6877 676
= 6880 6951
imp 6952 89
all 6953
imp 6954 89
+ 6951 1
= 6956 5
imp 6957 89
all 6958
imp 6959 89
imp 6960 6894
imp 6955 6961
+ 681 410
spec 6911 6963 6913
spec 6962 6938 6964
= 6912 6963
= 6859 1
imp 6967 6894
spec 125 6912 1313
spec 6968 6963 6969
= 1 6941
addS 681 127
law 6972
refl 6963
law 6974
subst 6971 6963 6912 6973 6975
mp 6966 6970 6976
mp 6950 6965 6977
= 2819 2818
imp 6979 89
all 6980
imp 6981 89
+ 6877 1
= 6983 6877
imp 6984 89
all 6985
imp 6986 89
+ 6877 5
= 6956 6988
imp 6989 89
all 6990
imp 6991 89
imp 2749 6992
imp 6987 6993
+ 6897 1
= 6995 6897
imp 6996 89
all 6997
imp 6998 89
+ 6897 17
+ 7000 1
+ 6897 5
= 7001 7002
imp 7003 89
all 7004
imp 7005 89
imp 123 7006
imp 6999 7007
all 7008
s 1696
* 7010 547
+ 7011 1
= 7012 127
imp 7013 89
all 7014
imp 7015 89
+ 7011 17
+ 7017 1
= 7018 150
imp 7019 89
all 7020
imp 7021 89
imp 123 7022
imp 7016 7023
all 7024
all 7025
spec 159 681 1313
spec 7026 681 7027
spec 7009 410 7028
spec 6994 674 7029
spec 107 681 1313
mp 6982 7030 7031
mp 680 7032 1313
mp 6946 6978 7033
mp 6925 6940 7034
+ 6866 1
= 7036 6867
imp 7037 89
all 7038
imp 7039 89
= 6917 6866
imp 7041 89
all 7042
imp 7043 89
= 6931 2831
imp 7045 89
all 7046
imp 7047 89
= 2832 5
imp 7049 89
all 7050
imp 7051 89
imp 7052 6935
imp 7048 7053
+ 6897 3938
+ 7055 1
= 7056 17
imp 7057 89
all 7058
imp 7059 89
= 7056 5
imp 7061 89
all 7062
imp 7063 89
imp 123 7064
imp 7060 7065
all 7066
spec 140 6938 1313
spec 7067 684 7068
spec 7054 685 7069
* 676 183
+ 7071 1
= 7072 6866
imp 7073 89
all 7074
imp 7075 89
= 6917 7071
imp 7077 89
all 7078
imp 7079 89
* 2752 410
= 6931 7081
imp 7082 89
all 7083
imp 7084 89
+ 7081 1
= 7086 5
imp 7087 89
all 7088
imp 7089 89
imp 7090 6935
imp 7085 7091
* 674 6
spec 7067 7093 7068
spec 7092 684 7094
= 6938 7093
= 6916 1
imp 7097 6935
spec 125 6938 1313
spec 7098 7093 7099
= 1 7071
mulS 674 5
law 7102
refl 7093
law 7104
subst 7101 7093 6938 7103 7105
mp 7096 7100 7106
mp 7080 7095 7107
= 2735 676
imp 7109 89
all 7110
imp 7111 89
= 2753 2752
imp 7113 89
all 7114
imp 7115 89
* 2752 5
= 7086 7117
imp 7118 89
all 7119
imp 7120 89
imp 2277 7121
imp 7116 7122
= 3939 3938
imp 7124 89
all 7125
imp 7126 89
* 3938 5
= 3945 7128
imp 7129 89
all 7130
imp 7131 89
imp 123 7132
imp 7127 7133
all 7134
+ 7010 1
= 7136 127
imp 7137 89
all 7138
imp 7139 89
* 7010 17
+ 7141 1
= 7142 163
imp 7143 89
all 7144
imp 7145 89
imp 123 7146
imp 7140 7147
all 7148
all 7149
spec 172 674 1313
spec 7150 674 7151
spec 7135 6 7152
spec 7123 1 7153
spec 107 674 1313
mp 7112 7154 7155
mp 201 7156 1313
mp 7076 7108 7157
mp 7044 7070 7158
= 685 685
spec 7038 17 1313
refl 685
law 7162
mp 7160 7161 7163
intro 7164
mp 7040 7159 7165
mp 6921 7035 7166
mp 6876 6915 7167
= 685 682
= 6867 1
imp 7170 6890
spec 125 685 1313
spec 7171 682 7172
= 1 6858
refl 682
law 7175
subst 7174 682 547 1313 7176
subst 7170 547 682 7177 1313
mp 7169 7173 7178
mp 6872 7168 7179
mp 6864 6865 7180
intro 7181
imp 219 89
spec 358 1 1313
spec 357 5 7184
mp 7183 7185 1313
mp 201 7182 7186
intro 7187
dne 7188
intro 7189
intro 7190
intro 7191
gen 7192
gen 7193
gen 7194
gen 7195
gen 7196
gen 7197
mp 695 6857 7198
intro 7199
= 433 142
imp 7201 89
imp 432 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 256 7210
spec 445 5 1313
spec 7211 1 7212
mp 256 7213 2303
imp 6251 89
imp 715 89
all 7216
imp 7217 89
imp 760 7218
imp 7219 89
imp 1346 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
spec 7223 5 1313
imp 651 6431
imp 715 6333
all 7228
imp 6441 6360
all 7230
all 7231
spec 662 127 1313
spec 7232 17 7233
spec 7229 5 7234
spec 7227 1 7235
mp 437 7236 1313
mp 658 7226 7237
intro 7238
mp 7225 1313 7239
intro 7240
gen 7241
mp 439 1313 7242
intro 7243
dne 7244
mp 7215 1313 7245
intro 7246
gen 7247
mp 442 7214 7248
intro 7249
dne 7250
mp 671 1313 7251
intro 7252
= 0 0
imp 206 7254
* 5 0
+ 7256 1
= 7257 17
imp 7258 89
imp 299 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 256 7264
imp 7265 89
imp 7255 7266
imp 7267 89
spec 669 0 1313
intro 1528
mp 7255 1313 7270
spec 2985 1 2986
mp 256 7272 1313
mp 1519 7273 2217
intro 7274
dne 7275
intro 7276
mp 7265 7271 7277
intro 7278
mp 7268 7269 7279
intro 7280
mp 671 1313 7281
intro 7282
mp 207 7253 7283
intro 7284
dne 7285
gen 7286
gen 7287
mp 673 7200 7288
intro 7289
= 252 183
imp 7291 89
all 7292
imp 7293 89
imp 201 256
imp 7294 7295
spec 2996 208 2997
spec 7296 17 7297
spec 6612 1 6613
mp 112 7299 2285
mp 408 7298 7300
mp 436 1313 5930
intro 7302
dne 7303
mp 432 7301 7304
mp 453 2987 7305
mp 1613 7306 3004
intro 7307
dne 7308
intro 7309
mp 645 1313 7310
spec 652 1 1313
mp 437 7312 1313
intro 7313
intro 7314
mp 655 7311 7315
intro 7316
intro 7317
gen 7318
gen 7319
gen 7320
gen 7321
mp 663 7290 7322
intro 7323
+ 127 69
+ 0 70
= 7325 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
spec 545 1 1313
spec 544 5 7334
+ 142 69
= 7336 7326
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
+ 142 70
= 7325 7344
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
+ 142 163
+ 547 272
= 7352 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
+ 547 163
+ 17 272
= 7361 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
= 7352 7362
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7369 7376
imp 7360 7377
+ 547 581
= 7379 593
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
= 7379 584
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 591 7393
imp 7386 7394
all 7395
spec 579 1 1313
spec 578 5 7397
spec 7396 17 7398
spec 7378 0 7399
+ 127 70
= 7336 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
= 535 7353
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7369 7415
spec 603 1 1313
spec 602 17 7417
spec 7416 5 7418
+ 547 1433
+ 17 5981
= 7420 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 7369
imp 5111 7429
= 272 827
imp 7431 89
all 7432
imp 7433 89
+ 127 1711
+ 17 6024
= 7435 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 591
imp 7434 7444
all 7445
spec 613 1 1313
spec 612 127 7447
spec 7446 17 7448
spec 7430 5 7449
mp 627 1313 1313
intro 7451
intro 7452
mp 629 1313 7453
intro 7454
dne 7455
mp 498 1313 1313
intro 7457
intro 7458
mp 626 7456 7459
intro 7460
dne 7461
mp 498 7450 7462
mp 558 7463 1313
mp 7408 7419 7464
mp 7351 7400 7465
spec 616 1 1313
spec 615 17 7467
mp 303 1313 1313
intro 7469
intro 7470
mp 629 1313 7471
intro 7472
dne 7473
mp 303 7468 7474
mp 7343 7466 7475
mp 7333 7335 7476
mp 295 1313 7477
mp 498 1313 7462
imp 831 303
imp 621 7480
all 7481
imp 7482 89
imp 5111 7483
imp 7484 89
imp 7485 89
imp 5231 7486
mp 7485 1313 1313
intro 7488
intro 7489
mp 7487 1313 7490
intro 7491
dne 7492
mp 7482 1313 1313
intro 7494
intro 7495
mp 7484 7493 7496
intro 7497
dne 7498
spec 7481 1 7499
+ 547 69
= 7501 7326
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
spec 544 127 7334
= 7501 7344
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
+ 827 163
= 7517 7353
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
= 7517 7362
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7369 7531
imp 7524 7532
+ 1414 581
= 7534 593
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
= 7534 584
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 591 7548
imp 7541 7549
all 7550
spec 578 127 7397
spec 7551 17 7552
spec 7533 0 7553
+ 547 70
= 7336 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
spec 7416 127 7418
= 70 827
imp 7564 89
all 7565
imp 7566 89
= 6145 7436
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 7369
imp 7567 7575
= 272 1414
imp 7577 89
all 7578
imp 7579 89
+ 127 1739
+ 17 6166
= 7581 7582
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 591
imp 7580 7590
all 7591
spec 612 142 7447
spec 7592 17 7593
spec 7576 127 7594
mp 621 7595 1313
+ 142 5981
= 7420 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
+ 827 1711
= 7605 7436
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
+ 17 1711
+ 827 6024
= 7613 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7612 7621
+ 17 1739
= 7623 6167
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7589 7630
all 7631
spec 603 142 1313
spec 7632 127 7633
spec 7622 17 7634
mp 7604 7635 1313
mp 6142 7596 7636
mp 7562 7563 7637
mp 7516 7554 7638
mp 303 7468 1313
mp 7343 7639 7640
mp 7508 7509 7641
mp 498 7500 7642
mp 621 7643 1313
intro 7644
intro 7645
gen 7646
mp 632 7479 7647
intro 7648
mp 635 7478 7649
intro 7650
intro 7651
intro 7652
gen 7653
gen 7654
gen 7655
gen 7656
mp 644 7324 7657
intro 7658
+ 0 583
= 582 7660
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
+ 17 6281
= 7668 536
imp 7669 89
all 7670
imp 7671 89
spec 7665 0 1313
+ 5 6274
= 7674 7326
spec 7670 1 1313
= 7668 1
= 163 1
+ 0 163
= 1 7679
= 7679 1
+ 0 1585
spec 3 1585 1313
= 7679 2
refl 7326
law 7685
subst 7684 70 1585 5217 7686
subst 7681 7682 1585 7683 7687
subst 7680 7326 1585 7688 7686
subst 7678 1585 7326 7689 5217
subst 5216 70 5 1313 5219
subst 717 70 7326 7690 7691
add0 5
law 7693
= 7668 25
refl 7674
law 7696
subst 7695 6274 0 6287 7697
subst 7677 3537 5 7694 7698
subst 7677 5 7326 7692 7699
mp 7675 7676 7700
intro 7701
mp 7672 7673 7702
intro 7703
mp 7667 1313 7704
intro 7705
gen 7706
mp 266 1313 7707
intro 7708
dne 7709
intro 7710
gen 7711
gen 7712
mp 617 7659 7713
intro 7714
+ 127 5981
= 6134 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
+ 142 6024
= 6145 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
+ 827 1739
+ 547 6166
= 7732 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
* 1414 646
+ 547 7741
= 7742 7724
imp 7743 89
all 7744
imp 7745 89
spec 7738 69 1313
* 827 69
+ 142 7748
* 827 70
+ 127 7750
= 7749 7751
spec 7744 70 1313
= 7742 1
* 1419 5
+ 142 7755
* 1414 127
* 7757 17
+ 547 7758
= 7759 1
+ 547 1419
= 7761 1
= 6134 1
+ 127 5477
* 7757 5
+ 142 7765
= 7766 1
* 17 827
* 1 7768
+ 7769 127
* 1414 163
+ 142 7771
= 1 7772
= 7772 1
+ 127 7769
spec 3877 7769 3878
= 7772 143
= 7771 1
* 827 1585
* 1414 3699
= 7780 1
* 1 1419
* 5 7757
= 7783 59
* 1 1414
= 6024 7785
spec 66 827 1313
spec 7786 17 7787
refl 7782
law 7789
subst 7784 1419 7768 7788 7790
* 1 827
* 7792 17
* 5 1414
* 7794 1
* 5 6024
= 7795 7796
spec 85 827 1964
spec 7797 17 7798
* 5981 17
* 1711 127
= 7801 1536
spec 7786 1 7787
refl 7800
law 7804
subst 7802 5981 7792 7803 7805
= 1 7801
* 1711 1
* 1414 59
= 7808 7809
* 1739 1
* 1696 59
= 7811 7812
all 7813
spec 86 827 1313
spec 7814 1 7815
spec 7810 17 7816
subst 7807 7800 7779 7817 7805
subst 7781 7800 7793 7806 7818
subst 7781 7793 7782 7799 7819
subst 7781 7782 7769 7791 7820
= 7771 6024
refl 7750
law 7823
subst 7822 70 1585 5217 7824
subst 7778 7779 7769 7821 7825
refl 7751
law 7827
subst 7777 7750 7769 7826 7828
subst 7774 7775 7770 7776 7829
subst 7773 7751 7770 7830 7828
= 7766 143
= 7765 1
* 7768 1
* 127 1414
* 7835 5
= 7836 1
* 17 7792
* 127 7794
= 7839 1
* 1585 827
spec 5752 827 5753
* 70 827
* 163 1414
= 7844 7785
refl 7843
law 7846
subst 7845 70 1585 5217 7847
= 1 7844
spec 1979 827 5763
subst 7849 7843 7838 7850 7847
subst 7840 7843 7841 7848 7851
subst 7840 7841 7769 7842 7852
* 17 5981
* 127 1711
= 7855 272
refl 7854
law 7857
subst 7856 5981 7792 7803 7858
* 7835 1
* 127 6024
= 7860 7861
spec 5761 827 5762
spec 7862 1 7863
subst 7837 7854 7838 7859 7864
subst 7837 7838 7769 7853 7865
= 7765 64
refl 5477
law 7868
subst 7867 1419 7768 7788 7869
subst 7833 7834 7769 7866 7870
refl 7764
law 7872
subst 7832 5477 7769 7871 7873
subst 7767 7775 7770 7776 7874
subst 7767 7770 7751 7831 7875
+ 142 64
= 6134 7877
= 1 7757
refl 1419
law 7880
subst 7879 1419 547 1313 7881
refl 551
law 7883
subst 7878 547 1419 7882 7884
subst 7763 7764 7751 7876 7885
subst 7762 551 7751 7886 1313
+ 547 1585
= 7759 7888
refl 7756
law 7890
subst 7889 1419 547 1313 7891
subst 7760 549 7751 7887 7892
* 5 7768
+ 7894 142
= 1 7759
+ 142 7894
= 3119 6771
spec 15 142 1313
spec 7898 7894 7899
= 7759 3119
= 7758 1
* 7768 5
* 7835 17
= 7904 1
* 5 827
* 17 7906
* 17 1414
* 127 7908
= 7909 1
* 1951 827
= 5745 5768
spec 1980 17 1981
spec 7912 827 7913
* 69 827
* 646 1414
= 7916 7785
refl 7915
law 7918
subst 7917 69 1951 4689 7919
= 1 7916
= 804 5705
spec 5761 5 5762
spec 7922 827 7923
subst 7921 7915 7907 7924 7919
subst 7910 7915 7911 7920 7925
subst 7910 7911 7894 7914 7926
* 17 1433
* 1414 17
* 127 7929
= 7930 272
spec 7786 5 7787
refl 7928
law 7933
subst 7931 1433 7906 7932 7934
spec 7862 5 7863
subst 7905 7928 7907 7935 7936
subst 7905 7907 7894 7927 7937
= 7758 1585
refl 7755
law 7940
subst 7939 1419 7768 7788 7941
subst 7902 7903 7894 7938 7942
subst 7901 7755 7894 7943 7891
subst 7760 7897 7895 7900 7944
subst 7896 7756 7895 7945 7891
= 7742 3119
= 7741 1
* 827 1951
* 1414 851
= 7950 1
* 5 1419
* 17 7757
= 7953 70
refl 7952
law 7955
subst 7954 1419 7768 7788 7956
* 7906 17
* 7908 1
* 17 6024
= 7959 7960
spec 1980 827 1981
spec 7961 17 7962
* 1433 17
* 7929 127
= 7965 1536
refl 7964
law 7967
subst 7966 1433 7906 7932 7968
= 1 7965
* 7929 1
* 1414 70
= 7971 7972
spec 7814 5 7815
spec 7973 17 7974
subst 7970 7964 7949 7975 7968
subst 7951 7964 7958 7969 7976
subst 7951 7958 7952 7963 7977
subst 7951 7952 7894 7957 7978
= 7741 6024
refl 7748
law 7981
subst 7980 69 1951 4689 7982
subst 7948 7949 7894 7979 7983
refl 7749
law 7985
subst 7947 7748 7894 7984 7986
subst 7754 7897 7895 7900 7987
subst 7754 7895 7756 7946 7988
subst 7754 7756 7751 7893 7989
mp 7752 7753 7990
intro 7991
mp 7746 7747 7992
intro 7993
mp 7740 1313 7994
intro 7995
gen 7996
mp 554 1313 7997
intro 7998
dne 7999
mp 7731 1313 8000
intro 8001
gen 8002
mp 557 1313 8003
intro 8004
dne 8005
mp 7723 1313 8006
intro 8007
gen 8008
mp 607 1313 8009
intro 8010
dne 8011
intro 8012
intro 8013
gen 8014
gen 8015
gen 8016
gen 8017
mp 614 7715 8018
intro 8019
spec 6140 1 1313
= 584 582
spec 6128 5 1313
+ 142 1486
= 1 8024
refl 582
law 8026
subst 8025 582 584 1313 8027
mp 8022 8023 8028
intro 8029
mp 6130 8021 8030
intro 8031
mp 6142 1313 8032
intro 8033
gen 8034
mp 587 1313 8035
intro 8036
dne 8037
mp 6133 1313 8038
intro 8039
gen 8040
mp 590 1313 8041
intro 8042
dne 8043
intro 8044
gen 8045
gen 8046
gen 8047
mp 604 8020 8048
intro 8049
= 7420 7716
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
= 7605 7724
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
+ 1414 1739
= 8065 7733
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
* 1724 5
+ 1696 8073
* 1724 1
+ 827 8075
= 8074 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
* 1696 148
+ 1414 8084
= 8085 7733
imp 8086 89
all 8087
imp 8088 89
spec 8081 150 1313
* 1414 150
+ 827 8091
* 1414 25
+ 142 8093
= 8092 8094
spec 8087 25 1313
= 8085 1
+ 827 7757
+ 8098 1711
* 1696 142
+ 1414 8100
* 1696 17
+ 8101 8102
= 8103 1
+ 547 7929
+ 8105 1711
+ 827 1729
+ 8107 8102
= 8108 1
+ 6145 7929
+ 827 8102
+ 8111 1729
= 8112 1
+ 7724 7929
+ 547 1739
+ 8115 1729
= 8116 1
+ 7908 142
+ 7785 8118
* 1696 150
+ 547 8120
= 1 8121
= 8121 1
+ 7785 7908
+ 142 8124
* 5 1696
* 127 1696
+ 8126 8127
+ 547 8128
= 8129 1
+ 142 7908
+ 7785 8131
+ 547 8127
+ 8126 8133
+ 8126 1
= 8134 8135
spec 7898 7908 7899
refl 8132
law 8138
subst 8136 8131 8118 8137 8139
+ 547 8135
+ 8126 3119
= 8141 8142
+ 827 8
+ 5 3234
= 8144 8145
all 8146
spec 34 142 1313
spec 8147 7785 8148
spec 8143 7908 8149
subst 8130 8132 8119 8140 8150
= 8121 3119
= 8120 1
* 1414 42
+ 5 127
* 1696 8155
= 8156 1
+ 6024 7929
+ 1739 1729
= 8159 1
+ 7785 7929
+ 8126 1729
= 8162 8135
* 1 1696
= 6166 8164
spec 66 1414 1313
spec 8165 17 8166
refl 8161
law 8168
subst 8163 7929 7908 8167 8169
+ 1 1729
= 8159 8171
spec 8165 1 8166
refl 8158
law 8174
subst 8172 6024 7785 8173 8175
subst 8160 8161 8124 8170 8176
* 1696 8
+ 1739 6166
= 8178 8179
* 1724 8
+ 8073 8075
= 8181 8182
all 8183
spec 74 1414 1313
spec 8184 1 8185
spec 8180 17 8186
subst 8157 8158 8124 8177 8187
= 8120 6166
+ 1 127
= 128 8190
spec 15 17 1313
spec 8191 1 8192
refl 8093
law 8194
subst 8189 25 42 8193 8195
subst 8153 8154 8124 8188 8196
refl 8094
law 8198
subst 8152 8093 8124 8197 8199
subst 8123 8125 8119 8151 8200
subst 8122 8094 8119 8201 8199
+ 7785 142
+ 8203 7908
+ 8126 547
+ 8205 8127
= 8206 1
+ 8205 1
= 8208 8142
* 17 1724
+ 8210 5
+ 8211 1
+ 8210 8
= 8212 8213
all 8214
spec 23 7785 1313
spec 8215 142 8216
spec 8209 7908 8217
subst 8207 8132 8119 8140 8218
+ 8203 7929
+ 8205 1729
= 8221 8208
refl 8220
law 8223
subst 8222 7929 7908 8167 8224
= 8116 8171
= 8115 1
+ 142 7785
spec 7898 7785 7899
= 8115 3119
refl 7724
law 8231
subst 8230 6024 7785 8173 8232
subst 8227 8228 8203 8229 8233
refl 8114
law 8235
subst 8226 7724 8203 8234 8236
subst 8117 8220 8204 8225 8237
subst 8117 8204 8119 8219 8238
subst 8117 8119 8094 8202 8239
= 8112 8171
refl 8110
law 8242
subst 8241 6145 7724 1313 8243
subst 8113 8114 8094 8240 8244
+ 7908 547
+ 7794 8246
= 1 8112
+ 7794 547
+ 8249 7908
* 17 1696
+ 8251 827
+ 8252 8127
= 8253 1
+ 547 7908
+ 7794 8255
+ 827 8127
+ 8251 8257
+ 8251 1
= 8258 8259
+ 1 827
= 3234 8261
spec 15 547 1313
spec 8262 7908 8263
refl 8256
law 8265
subst 8260 8255 8246 8264 8266
+ 8252 1
+ 8251 3234
= 8268 8269
* 127 1724
+ 8271 5
+ 8272 1
+ 8271 8
= 8273 8274
all 8275
spec 23 7794 1313
spec 8276 547 8277
spec 8270 7908 8278
subst 8254 8256 8247 8267 8279
+ 8249 7929
+ 8252 1729
= 8282 8268
refl 8281
law 8284
subst 8283 7929 7908 8167 8285
= 8111 1
+ 547 7794
spec 8262 7794 8263
= 8111 3234
spec 8165 5 8166
refl 6145
law 8292
subst 8290 1711 7794 8291 8293
subst 8287 8288 8249 8289 8294
subst 8241 6145 8249 8295 8243
subst 8113 8281 8250 8286 8296
subst 8113 8250 8247 8280 8297
subst 8248 8110 8247 8298 8243
+ 8246 7794
+ 8127 827
+ 8301 8251
= 8302 1
+ 7908 8249
+ 8127 8259
+ 8127 1
+ 8251 8306
= 8305 8307
* 142 1724
+ 8309 8
+ 8309 1
+ 5 8311
= 8310 8312
all 8313
spec 34 7908 1313
spec 8314 7794 8315
spec 8308 547 8316
+ 7908 8288
+ 827 8251
+ 8127 8319
= 8320 8306
refl 8318
law 8322
subst 8321 8288 8249 8289 8323
+ 8301 1
+ 8127 3234
= 8325 8326
+ 8309 5
+ 8328 1
= 8329 8310
all 8330
spec 23 7908 1313
spec 8331 547 8332
spec 8327 7794 8333
subst 8303 8318 8304 8324 8334
subst 8303 8304 8247 8317 8335
+ 8246 1711
+ 8301 8102
= 8338 8325
refl 8337
law 8340
subst 8339 1711 7794 8291 8341
+ 1 8102
= 8108 8343
= 8107 1
= 8107 3234
refl 8105
law 8347
subst 8346 7929 7908 8167 8348
subst 8345 8255 8246 8264 8349
refl 8106
law 8351
subst 8344 8105 8246 8350 8352
subst 8109 8337 8300 8342 8353
subst 8109 8300 8247 8336 8354
subst 8109 8247 8110 8299 8355
subst 8109 8110 8094 8245 8356
= 8103 8343
refl 8099
law 8359
subst 8358 8098 8105 1313 8360
subst 8104 8106 8094 8357 8361
+ 7835 827
+ 7794 8363
= 1 8103
+ 8363 7794
* 142 1696
+ 8367 1414
+ 8368 8251
= 8369 1
+ 7794 827
+ 7835 8371
+ 8367 8259
+ 8367 1
+ 8251 8374
= 8373 8375
* 547 1724
+ 8377 8
+ 8377 1
+ 5 8379
= 8378 8380
all 8381
spec 34 7835 1313
spec 8382 7794 8383
spec 8376 827 8384
+ 827 7794
+ 7835 8386
+ 1414 8251
+ 8367 8388
= 8389 8374
+ 1414 1
+ 1 1414
= 8391 8392
spec 15 827 1313
spec 8393 7794 8394
refl 8387
law 8396
subst 8390 8386 8371 8395 8397
+ 8368 1
+ 8367 8391
= 8399 8400
+ 8377 5
+ 8402 1
= 8403 8378
all 8404
spec 23 7835 1313
spec 8405 827 8406
spec 8401 7794 8407
subst 8370 8387 8372 8398 8408
subst 8370 8372 8364 8385 8409
+ 8363 1711
+ 8368 8102
= 8412 8399
refl 8411
law 8414
subst 8413 1711 7794 8291 8415
= 8101 1
+ 827 7835
spec 8393 7835 8394
= 8101 8391
spec 8165 127 8166
refl 8098
law 8422
subst 8420 7757 7835 8421 8423
subst 8417 8418 8363 8419 8424
subst 8358 8098 8363 8425 8360
subst 8104 8411 8366 8416 8426
subst 8104 8366 8364 8410 8427
subst 8365 8099 8364 8428 8360
+ 7794 7835
+ 827 8430
+ 8251 8367
+ 1414 8432
= 8433 1
+ 7794 8418
+ 1414 8367
+ 8251 8436
= 8437 8259
refl 8435
law 8439
subst 8438 8418 8363 8419 8440
+ 1414 8259
+ 8251 8391
= 8442 8443
+ 1696 8
+ 1696 1
+ 5 8446
= 8445 8447
all 8448
spec 34 827 1313
spec 8449 7794 8450
spec 8444 7835 8451
subst 8434 8435 8364 8441 8452
= 8085 8391
= 8084 1
* 1414 8155
+ 17 142
* 1696 8457
= 8458 1
+ 1711 7757
+ 8102 8100
= 8461 1
+ 7794 7757
+ 8251 8100
= 8464 8259
refl 8463
law 8466
subst 8465 7757 7835 8421 8467
+ 1 8100
= 8461 8469
refl 8460
law 8471
subst 8470 1711 7794 8291 8472
subst 8462 8463 8430 8468 8473
* 1696 25
+ 8102 6166
= 8475 8476
spec 8184 5 8185
spec 8477 127 8478
subst 8459 8460 8430 8474 8479
= 8084 6166
spec 3877 5 3878
refl 8091
law 8483
subst 8481 150 8155 8482 8484
subst 8455 8456 8430 8480 8485
refl 8092
law 8487
subst 8454 8091 8430 8486 8488
subst 8097 8431 8364 8453 8489
subst 8097 8364 8099 8429 8490
subst 8097 8099 8094 8362 8491
mp 8095 8096 8492
intro 8493
mp 8089 8090 8494
intro 8495
mp 8083 1313 8496
intro 8497
gen 8498
mp 7727 1313 8499
intro 8500
dne 8501
mp 8072 1313 8502
intro 8503
gen 8504
mp 7730 1313 8505
intro 8506
dne 8507
mp 8064 1313 8508
intro 8509
gen 8510
mp 554 1313 8511
intro 8512
dne 8513
mp 8057 1313 8514
intro 8515
gen 8516
mp 557 1313 8517
intro 8518
dne 8519
intro 8520
intro 8521
gen 8522
gen 8523
gen 8524
gen 8525
mp 580 8050 8526
intro 8527
+ 127 161
= 583 8529
imp 8530 89
all 8531
imp 8532 89
= 583 161
imp 8534 89
all 8535
imp 8536 89
+ 142 5
= 550 8538
imp 8539 89
all 8540
imp 8541 89
= 550 142
imp 8543 89
all 8544
imp 8545 89
imp 8542 8546
imp 5115 8547
= 5981 5
imp 8549 89
all 8550
imp 8551 89
= 5981 18
imp 8553 89
all 8554
imp 8555 89
= 5981 17
imp 8557 89
all 8558
imp 8559 89
imp 8556 8560
imp 8552 8561
all 8562
spec 533 127 1313
spec 8563 17 8564
spec 8548 163 8565
= 163 163
spec 8535 5 1313
mp 8567 8568 1561
intro 8569
mp 8537 8566 8570
= 272 535
spec 8531 1 1313
= 581 1
= 1 8529
refl 535
law 8576
subst 8575 535 536 1313 8577
+ 0 581
= 1 8579
= 8579 1
+ 0 1536
spec 3 1536 1313
= 8579 2
refl 536
law 8585
subst 8584 272 1536 1541 8586
subst 8581 8582 1536 8583 8587
subst 8580 536 1536 8588 8586
subst 8574 1536 536 8589 1541
subst 8574 536 535 8578 8590
mp 8572 8573 8591
intro 8592
mp 8533 8571 8593
mp 608 1313 8594
intro 8595
gen 8596
mp 539 1313 8597
intro 8598
dne 8599
mp 276 1313 8600
intro 8601
gen 8602
mp 542 1313 8603
intro 8604
dne 8605
intro 8606
gen 8607
gen 8608
mp 546 8528 8609
intro 8610
+ 5 17
= 272 8612
imp 8613 89
all 8614
imp 8615 89
= 583 18
imp 8617 89
all 8618
imp 8619 89
imp 8620 5413
imp 4955 8621
= 550 18
imp 8623 89
all 8624
imp 8625 89
imp 8626 5115
imp 4926 8627
all 8628
spec 528 17 1313
spec 8629 1 8630
spec 8622 5 8631
mp 280 8632 1313
spec 6394 1 6395
subst 5413 8 13 8634 1313
mp 8616 8633 8635
intro 8636
intro 8637
gen 8638
gen 8639
gen 8640
mp 534 8611 8641
intro 8642
+ 127 17
= 583 8644
imp 8645 89
all 8646
= 550 127
imp 8648 89
all 8649
imp 8650 89
+ 142 127
+ 8652 1
= 8653 142
imp 8654 89
all 8655
imp 8656 89
spec 102 142 1313
subst 8552 0 17 3004 8658
intro 8659
= 128 0
imp 8661 89
all 8662
imp 8663 89
spec 391 17 1313
+ 127 142
+ 8666 1
+ 0 142
= 8667 8668
imp 8669 89
all 8670
imp 8671 89
+ 8538 1
+ 0 5
= 8673 8674
imp 8675 89
all 8676
imp 8677 89
= 143 0
imp 8679 89
all 8680
imp 8681 89
imp 8678 8682
+ 547 5
+ 8684 1
= 8685 18
imp 8686 89
all 8687
imp 8688 89
= 3119 17
imp 8690 89
all 8691
imp 8692 89
imp 8689 8693
all 8694
spec 181 17 1313
spec 8695 0 8696
spec 8683 127 8697
= 8653 8668
imp 8699 89
all 8700
imp 8701 89
= 8667 8652
imp 8703 89
all 8704
imp 8705 89
+ 142 547
+ 8707 1
+ 547 142
= 8708 8709
imp 8710 89
all 8711
imp 8712 89
+ 8709 1
= 8714 5
imp 8715 89
all 8716
imp 8717 89
= 8708 5
imp 8719 89
all 8720
imp 8721 89
imp 8718 8722
imp 8713 8723
+ 0 127
+ 547 827
+ 8726 1
= 8727 17
imp 8728 89
all 8729
imp 8730 89
= 8727 5
imp 8732 89
all 8733
imp 8734 89
imp 123 8735
imp 8731 8736
all 8737
+ 17 127
spec 140 8739 1313
spec 8738 8644 8740
spec 8724 8725 8741
= 8739 8644
= 8666 1
imp 8744 8722
spec 125 8739 1313
spec 8745 8644 8746
= 1 8652
spec 3877 17 3878
refl 8644
law 8750
subst 8748 8644 8739 8749 8751
mp 8743 8747 8752
mp 8706 8742 8753
= 143 8668
imp 8755 89
all 8756
imp 8757 89
= 8714 547
imp 8759 89
all 8760
imp 8761 89
= 3119 5
imp 8763 89
all 8764
imp 8765 89
imp 8766 8718
imp 8762 8767
+ 827 547
+ 8769 1
= 8770 17
imp 8771 89
all 8772
imp 8773 89
= 8770 5
imp 8775 89
all 8776
imp 8777 89
imp 123 8778
imp 8774 8779
all 8780
spec 140 8644 1313
spec 8781 127 8782
spec 8768 8725 8783
mp 8657 8784 1313
= 127 8725
imp 4686 8766
spec 125 127 1313
spec 8787 8725 8788
= 1 8668
spec 3 127 1313
refl 8725
law 8792
subst 8790 8725 127 8791 8793
mp 8786 8789 8794
mp 8758 8785 8795
mp 8702 8754 8796
mp 8672 8698 8797
mp 8664 8665 8798
mp 447 8660 8799
intro 8800
all 1396
imp 8802 89
= 8653 548
imp 8804 89
all 8805
imp 8806 89
= 8714 1419
imp 8808 89
all 8809
imp 8810 89
= 1420 5
imp 8812 89
all 8813
imp 8814 89
imp 8815 8718
imp 8811 8816
spec 8781 583 8782
spec 8817 127 8818
= 8644 583
= 8652 1
imp 8821 8718
spec 125 8644 1313
spec 8822 583 8823
= 1 548
refl 583
law 8826
subst 8825 583 8644 1313 8827
mp 8820 8824 8828
mp 8807 8819 8829
all 1489
imp 8831 89
= 1394 1486
imp 8833 89
all 8834
imp 8835 89
= 1420 4737
imp 8837 89
all 8838
imp 8839 89
+ 4737 1
= 8841 5
imp 8842 89
all 8843
imp 8844 89
imp 8845 8815
imp 8840 8846
+ 7757 1
= 8848 17
imp 8849 89
all 8850
imp 8851 89
= 8848 5
imp 8853 89
all 8854
imp 8855 89
imp 123 8856
imp 8852 8857
all 8858
spec 140 583 1313
spec 8859 581 8860
spec 8847 127 8861
= 3234 827
imp 8863 89
all 8864
imp 8865 89
= 1420 1433
imp 8867 89
all 8868
imp 8869 89
imp 123 8870
imp 8866 8871
= 8391 1414
imp 8873 89
all 8874
imp 8875 89
+ 7929 1
= 8877 1711
imp 8878 89
all 8879
imp 8880 89
imp 123 8881
imp 8876 8882
all 8883
= 8446 127
imp 8885 89
all 8886
imp 8887 89
+ 8102 1
= 8889 163
imp 8890 89
all 8891
imp 8892 89
imp 123 8893
imp 8888 8894
all 8895
all 8896
spec 172 142 1313
spec 8897 142 8898
spec 8884 1 8899
spec 8872 5 8900
spec 107 142 1313
mp 3226 8901 8902
imp 3429 2177
spec 221 5 1313
spec 8904 1 8905
mp 215 8906 1313
mp 219 8903 8907
mp 8836 8862 8908
= 1486 1
imp 8910 8845
spec 125 581 1313
spec 8911 127 8912
mp 4728 8913 1313
mp 8832 8909 8914
mp 8803 8830 8915
mp 8657 8801 8916
mp 8651 1313 8917
intro 8918
= 5981 142
imp 8920 89
all 8921
imp 8922 89
spec 8921 1 1313
= 6126 8652
+ 1 1433
= 8926 3876
= 1433 142
imp 8927 8928
+ 1 7929
= 8930 13
= 7929 5
imp 8931 8932
all 8933
spec 46 550 1313
spec 8934 127 8935
spec 8929 142 8936
= 7420 1
+ 1486 550
+ 4737 1433
= 8940 1
* 547 25
* 827 150
= 8943 1
= 8943 5981
refl 8942
law 8946
subst 8945 25 5 1313 8947
subst 8944 548 8652 1313 8948
= 1 8943
* 827 128
+ 4737 5981
= 8951 8952
* 1414 8
+ 1711 6024
= 8954 8955
all 8956
spec 74 547 1313
spec 8957 17 8958
spec 8953 1 8959
subst 8950 8942 8939 8960 8947
subst 8941 8942 8652 8949 8961
= 7420 8926
= 1 4737
refl 1486
law 8965
subst 8964 1486 142 1313 8966
refl 6126
law 8968
subst 8963 142 1486 8967 8969
subst 8938 8939 8652 8962 8970
mp 8925 8937 8971
mp 8648 8924 8972
intro 8973
mp 8923 1313 8974
intro 8975
gen 8976
mp 122 1313 8977
intro 8978
dne 8979
mp 8651 1313 8980
intro 8981
mp 215 8919 8982
intro 8983
dne 8984
mp 8651 1313 8985
intro 8986
gen 8987
mp 8647 1313 8988
intro 8989
dne 8990
mp 4955 1313 8991
intro 8992
gen 8993
mp 275 1313 8994
intro 8995
dne 8996
intro 8997
intro 8998
gen 8999
gen 9000
gen 9001
mp 529 8643 9002
intro 9003
mp 504 1313 1313
intro 9005
intro 9006
mp 506 1313 9007
intro 9008
dne 9009
mp 503 9010 2078
intro 9011
dne 9012
mp 295 1313 9013
mp 506 1313 7471
intro 9015
dne 9016
mp 303 1313 9017
imp 498 303
imp 621 9019
all 9020
imp 9021 89
imp 2334 9022
imp 9023 89
imp 9024 89
imp 5231 9025
mp 9024 1313 1313
intro 9027
intro 9028
mp 9026 1313 9029
intro 9030
dne 9031
mp 9021 1313 1313
intro 9033
intro 9034
mp 9023 9032 9035
intro 9036
dne 9037
spec 9020 1 9038
mp 498 9039 1313
mp 303 9040 1313
intro 9041
intro 9042
gen 9043
mp 510 9018 9044
intro 9045
mp 513 9014 9046
intro 9047
intro 9048
gen 9049
gen 9050
gen 9051
mp 520 9004 9052
intro 9053
imp 465 89
all 9055
imp 9056 89
imp 6320 89
all 9058
imp 9059 89
spec 9058 1 1313
imp 651 6320
imp 715 6346
all 9063
imp 6441 6373
all 9065
all 9066
spec 469 127 1313
spec 9067 17 9068
spec 9064 5 9069
spec 9062 1 9070
mp 437 9071 1313
mp 465 9061 9072
intro 9073
mp 9060 1313 9074
intro 9075
gen 9076
mp 439 1313 9077
intro 9078
dne 9079
mp 9057 1313 9080
intro 9081
gen 9082
mp 442 7214 9083
intro 9084
dne 9085
mp 492 1313 9086
intro 9087
= 5 5
imp 206 9089
+ 59 17
= 9091 17
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 201 9096
imp 9097 89
imp 256 9098
imp 9099 89
imp 9090 9100
imp 9101 89
spec 490 5 1313
intro 2197
mp 9090 1313 9104
mp 9099 9105 7277
intro 9106
mp 9102 9103 9107
intro 9108
mp 492 1313 9109
intro 9110
mp 207 9088 9111
intro 9112
dne 9113
gen 9114
gen 9115
mp 494 9054 9116
intro 9117
mp 449 1313 7310
mp 432 1313 7304
spec 456 5 1313
mp 436 1313 6456
intro 9122
dne 9123
mp 434 9121 9124
intro 9125
mp 458 9120 9126
intro 9127
intro 9128
mp 462 9119 9129
intro 9130
intro 9131
gen 9132
gen 9133
gen 9134
gen 9135
mp 470 9118 9136
intro 9137
spec 403 1 1313
mp 256 9139 1313
imp 1262 89
all 9141
imp 9142 89
imp 6254 89
all 9144
imp 9145 89
subst 472 5 208 1313 2197
+ 6676 5
= 9148 142
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 2245 9153
imp 9154 89
imp 9155 89
all 9156
spec 427 1 1313
spec 426 17 9158
+ 3664 1
= 9160 547
imp 9161 89
imp 5910 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
= 7 676
imp 9171 89
all 9172
imp 9173 89
+ 681 1
= 9175 827
imp 9176 89
imp 9174 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
spec 9183 1 1313
imp 2440 9150
imp 9187 89
spec 9165 5 1313
mp 2440 1313 1313
mp 9149 9190 1313
intro 9191
mp 9188 9189 9192
intro 9193
mp 9167 9186 9194
intro 9195
mp 9185 1313 9196
intro 9197
gen 9198
mp 9151 1313 9199
intro 9200
dne 9201
intro 9202
mp 9152 1313 1313
intro 9204
intro 9205
mp 9154 1313 9206
intro 9207
dne 9208
mp 9152 9203 9209
intro 9210
mp 2245 1313 1313
intro 9212
intro 9213
mp 9154 1313 9214
intro 9215
dne 9216
mp 2245 9211 9217
intro 9218
mp 9155 9219 1313
mp 9170 1313 9220
intro 9221
gen 9222
mp 9157 9159 9223
intro 9224
dne 9225
subst 9146 208 5 9147 9226
mp 9143 1313 9227
intro 9228
gen 9229
mp 211 9140 9230
intro 9231
dne 9232
intro 9233
gen 9234
gen 9235
mp 446 9138 9236
intro 9237
= 416 183
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 414 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 426 9248
all 9249
= 9148 0
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 2245 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
ind 426
+ 58 0
= 9262 0
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 408 9267
imp 9268 89
spec 9258 0 1313
spec 408 1 1313
mp 408 1313 9271
* 208 0
+ 9273 0
= 9274 0
spec 9264 0 1313
* 6 0
+ 9277 0
= 9278 1
mul0 208
law 9280
add0 9273
law 9282
subst 9279 9273 0 9281 9283
mp 9275 9276 9284
intro 9285
mp 9266 9272 9286
intro 9287
mp 9269 9270 9288
intro 9289
mp 9260 9261 9290
+ 684 5
= 9292 410
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
imp 5910 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
mp 420 1313 1313
intro 9303
intro 9304
mp 422 1313 9305
intro 9306
dne 9307
* 676 1
+ 9309 5
= 9310 674
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9174 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
= 6 410
imp 9321 89
= 4018 674
imp 9323 89
all 9324
imp 9325 89
+ 684 183
= 9327 410
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9326 9332
imp 9333 89
spec 9318 6 1313
= 184 674
imp 9336 89
all 9337
imp 9338 89
= 183 1
imp 9340 89
imp 9341 4115
imp 2277 9342
spec 225 6 1313
spec 9343 410 9344
mp 9339 9345 1313
mp 9322 9346 1313
mp 9326 1313 9347
+ 415 6
= 9349 183
spec 9329 1 1313
+ 681 183
= 9352 1
s 416
+ 681 17
s 9355
= 9356 208
refl 9354
law 9358
subst 9357 416 17 1313 9359
addS 415 5
law 9361
subst 9353 9354 183 9360 9362
mp 9350 9351 9363
intro 9364
mp 9331 9348 9365
intro 9366
mp 9334 9335 9367
intro 9368
mp 9320 1313 9369
intro 9370
+ 684 0
= 9372 410
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 6607 9377
imp 9378 89
spec 9318 0 1313
spec 408 127 1313
mp 6607 1313 9381
* 410 208
+ 9383 0
= 9384 183
spec 9374 208 1313
+ 7093 0
= 9387 1
+ 415 410
= 6938 1
+ 64 1
+ 64 183
= 9391 9392
= 1 674
= 1 183
refl 6
law 9396
subst 9395 6 410 1313 9397
refl 410
law 9399
subst 9394 410 6 9398 9400
+ 58 6
refl 9402
law 9403
subst 9393 6 410 9401 9404
subst 9390 9349 183 9363 9405
mulS 410 1
law 9407
add0 9383
law 9409
subst 9388 9383 9389 9408 9410
subst 9388 9389 183 9406 9411
mp 9385 9386 9412
intro 9413
mp 9376 9382 9414
intro 9415
mp 9379 9380 9416
intro 9417
mp 9320 1313 9418
intro 9419
mp 9322 9371 9420
intro 9421
dne 9422
mp 9320 1313 9423
intro 9424
gen 9425
mp 419 9308 9426
intro 9427
dne 9428
intro 9429
mp 414 1313 1313
intro 9431
intro 9432
mp 422 1313 9433
intro 9434
dne 9435
mp 414 9430 9436
mp 9302 1313 9437
intro 9438
gen 9439
mp 425 1313 9440
intro 9441
dne 9442
intro 9443
gen 9444
mp 9250 9291 9445
gen 9446
mp 428 9238 9447
intro 9448
gen 7300
mp 409 9449 9450
intro 9451
spec 213 1 1313
mp 207 9453 7275
intro 9454
gen 9455
mp 404 9452 9456
intro 9457
mp 102 1313 5584
mp 92 1313 2398
intro 1313
intro 9461
gen 9462
mp 395 9460 9463
intro 9464
mp 398 9459 9465
intro 9466
gen 9467
mp 402 9458 9468
intro 9469
spec 229 1 1313
spec 228 0 9471
mp 390 9472 1313
mp 112 9473 2285
intro 9474
gen 9475
mp 392 9470 9476
intro 9477
= 325 127
imp 9479 89
all 9480
imp 9481 89
= 364 17
imp 9483 89
all 9484
imp 9485 89
spec 4517 286 1313
spec 107 286 1313
mp 1213 9487 9488
mp 9486 9489 1313
= 325 17
imp 9491 89
all 9492
imp 9493 89
imp 267 329
imp 9494 9495
all 9496
spec 284 286 1313
spec 9497 1 9498
spec 9496 17 9499
= 17 369
imp 9501 89
all 9502
* 286 208
= 9504 5
spec 9492 208 1313
* 286 6
= 9507 1
+ 17 51
= 3875 1
spec 2179 183 2180
= 184 1106
imp 9512 89
all 9513
imp 9514 89
spec 2445 183 2446
+ 127 286
= 9517 1
+ 51 17
+ 51 9519
= 1 1106
= 1106 1
+ 9519 51
+ 3846 51
= 9524 1
+ 51 9509
+ 51 3875
= 9527 252
spec 8191 51 8192
refl 9526
law 9530
subst 9528 9509 9519 9529 9531
+ 3846 1
+ 51 128
= 9533 9534
spec 2541 17 2542
spec 9535 51 9536
subst 9525 9526 9520 9532 9537
s 9519
= 1 9524
+ 9519 0
s 9541
+ 3846 0
s 9543
= 9544 208
add0 9519
law 9546
refl 9542
law 9548
subst 9545 9541 9519 9547 9549
addS 9519 0
law 9551
subst 9525 9542 9539 9550 9552
refl 9523
law 9554
subst 9540 9523 9539 9553 9555
= 1106 208
= 410 1
= 1 3875
+ 17 0
s 9560
= 3884 208
add0 17
law 9563
refl 9561
law 9565
subst 9562 9560 17 9564 9566
addS 17 0
law 9568
subst 9510 9561 183 9567 9569
refl 9509
law 9571
subst 9559 9509 183 9570 9572
subst 9558 9509 9519 9529 9573
refl 4017
law 9575
subst 9557 183 9519 9574 9576
subst 9522 9539 9523 9556 9577
subst 9522 9523 9520 9538 9578
subst 9521 4017 9520 9579 9576
+ 17 2491
+ 127 2491
= 9582 1
+ 127 252
= 9584 9534
+ 142 8
+ 5 143
= 9586 9587
all 9588
spec 34 17 1313
spec 9589 51 9590
spec 9585 51 9591
subst 9583 9526 9520 9532 9592
= 9517 128
refl 374
law 9595
subst 9594 286 2491 2507 9596
subst 9518 9581 9520 9593 9597
subst 9518 9520 4017 9580 9598
subst 2277 374 4017 9599 1313
mp 9515 9516 9600
mp 5830 9511 9601
imp 37 89
imp 1690 2807
imp 3140 9604
spec 225 17 1313
spec 9605 5 9606
imp 2431 89
spec 2714 17 2715
mp 9608 9609 1313
mp 132 9607 9610
subst 448 17 5 1313 1941
mp 755 1313 9612
intro 9613
mp 9603 9611 9614
mp 2273 9602 9615
subst 472 5 183 9616 2197
= 1 410
refl 183
law 9619
subst 9618 183 9519 9574 9620
subst 9510 9519 183 9621 9529
subst 9510 183 5 9617 9622
= 9507 2626
subst 448 17 369 1313 1941
+ 51 4183
+ 51 9626
+ 369 51
* 286 5
+ 9629 51
+ 9630 51
= 1 9631
= 9631 1
+ 9626 51
+ 51 4187
+ 9635 51
= 9636 1
+ 4183 51
+ 51 9638
+ 4187 51
+ 51 9640
= 9641 252
= 9640 1
+ 1 252
+ 5 252
= 9645 2539
spec 34 1 1313
spec 33 51 9647
spec 9646 1 9648
+ 1 2626
+ 5 3533
= 9651 8
refl 9650
law 9653
subst 9652 2626 252 3532 9654
+ 4187 1
+ 5 8
= 9656 9657
spec 23 1 1313
spec 22 1 9659
spec 9658 51 9660
subst 9643 9650 9644 9655 9661
subst 9643 9644 9626 9649 9662
refl 9639
law 9664
subst 9642 9638 9626 9663 9665
+ 9635 1
+ 51 9656
= 9667 9668
spec 2541 4183 2542
spec 9669 51 9670
subst 9637 9639 9627 9666 9671
= 9631 2626
= 9630 1
= 9630 2626
= 9629 1
* 2491 5
= 9677 1
+ 2569 2569
= 9679 1
+ 1 55
+ 5 2569
= 9682 8
refl 9681
law 9684
subst 9683 55 1 3552 9685
= 9679 4240
refl 2587
law 9688
subst 9687 55 1 3552 9689
subst 9680 9681 4183 9686 9690
spec 2588 1 2594
subst 9678 2587 4183 9691 9692
= 9629 64
refl 325
law 9695
subst 9694 286 2491 2507 9696
subst 9676 2586 4183 9693 9697
refl 369
law 9699
subst 9675 325 4183 9698 9700
subst 9674 9638 9626 9663 9701
refl 9628
law 9703
subst 9673 369 9626 9702 9704
subst 9633 9634 9627 9672 9705
subst 9632 9628 9627 9706 9704
* 2491 252
* 2491 2537
= 9709 1
+ 252 252
+ 2537 2537
= 9712 1
+ 51 9644
+ 5 2537
+ 51 9715
= 9716 252
refl 9714
law 9718
subst 9717 9644 9626 9649 9719
spec 2540 252 4198
subst 9713 9714 9627 9720 9721
+ 2565 2565
+ 4202 4202
= 9724 1
+ 252 2565
+ 2537 4202
= 9727 2538
refl 9726
law 9729
subst 9728 2565 252 4247 9730
+ 1 4202
= 9724 9732
refl 9723
law 9734
subst 9733 2565 252 4247 9735
subst 9725 9726 9711 9731 9736
spec 2588 252 2594
subst 9710 9723 9711 9737 9738
subst 9710 9711 9627 9722 9739
* 2491 208
* 2491 6
= 9742 2586
refl 9741
law 9744
subst 9743 208 252 3559 9745
= 9507 4262
refl 9504
law 9748
subst 9747 286 2491 2507 9749
subst 9508 9741 9708 9746 9750
subst 9508 9708 9627 9740 9751
subst 9508 9627 9628 9707 9752
subst 9624 369 17 9625 9753
subst 9508 9509 5 9623 9754
mp 9505 9506 9755
intro 9756
mp 9494 1313 9757
intro 9758
gen 9759
mp 9503 1313 9760
intro 9761
dne 9762
mp 329 9500 9763
mp 303 9764 1313
mp 9482 9490 9765
mp 89 1313 9766
intro 9767
subst 498 1 5 1313 1313
mp 2334 1313 9769
mp 89 1313 9770
intro 9771
mp 1031 9768 9772
intro 9773
dne 9774
mp 89 1313 9775
intro 9776
mp 291 4518 1313
mp 299 9778 1313
mp 303 9779 1313
mp 89 1313 9780
intro 9781
mp 1048 9777 9782
intro 9783
dne 9784
intro 9785
intro 9786
intro 9787
gen 9788
intro 9789
intro 9790
intro 9791
intro 9792
gen 9793
gen 9794
mp 387 9478 9795
intro 9796
mp 201 1313 7186
intro 9798
dne 9799
intro 9800
gen 9801
gen 9802
mp 363 9797 9803
intro 9804
mp 219 4409 8907
imp 717 136
spec 125 5 1313
spec 9807 1 9808
subst 310 1 5 1313 1837
mp 119 9809 9810
mp 123 1313 9811
intro 9812
mp 1031 9806 9813
intro 9814
gen 9815
gen 9816
mp 359 9805 9817
intro 9818
imp 710 2324
imp 291 9820
spec 9821 1 1313
mp 291 9822 1313
mp 345 9823 1313
mp 303 9824 2341
intro 9825
intro 9826
intro 9827
gen 9828
intro 9829
intro 9830
gen 9831
gen 9832
gen 9833
mp 356 9819 9834
intro 9835
= 8 286
imp 9837 89
all 9838
imp 9839 89
spec 228 286 9471
spec 322 286 5911
mp 335 9842 1313
mp 9840 9841 9843
mp 291 9844 1313
subst 303 1 286 9845 1313
mp 9494 1313 9846
intro 9847
intro 9848
intro 9849
gen 9850
intro 9851
gen 9852
mp 341 9836 9853
intro 9854
+ 9509 1
= 9856 3533
imp 9857 89
all 9858
imp 9859 89
= 8673 18
imp 9861 89
all 9862
imp 9863 89
= 143 17
imp 9865 89
all 9866
imp 9867 89
imp 9864 9868
all 9869
spec 181 5 1313
spec 9870 1 9871
spec 179 51 9872
= 184 3533
imp 9874 89
all 9875
imp 9876 89
= 9856 183
imp 9878 89
all 9879
imp 9880 89
+ 3875 1
= 9882 410
imp 9883 89
all 9884
imp 9885 89
= 9882 5
imp 9887 89
all 9888
imp 9889 89
imp 2277 9890
imp 9886 9891
+ 3880 1
= 9893 17
imp 9894 89
all 9895
imp 9896 89
= 9893 5
imp 9898 89
all 9899
imp 9900 89
imp 123 9901
imp 9897 9902
all 9903
spec 140 3533 1313
spec 9904 6 9905
spec 9892 2626 9906
= 3533 6
= 9509 1
imp 9909 9890
spec 125 3533 1313
spec 9910 6 9911
spec 6394 51 6395
= 1 9509
= 9561 208
refl 3538
law 9916
subst 9915 3537 5 7694 9917
addS 5 0
law 9919
subst 9909 3538 6 9918 9920
refl 3533
law 9922
subst 9914 3533 6 9921 9923
subst 9340 3533 2537 9913 9924
subst 9395 6 2537 9925 9397
subst 9909 2537 6 9926 9913
mp 9908 9912 9927
mp 9881 9907 9928
= 7 3533
imp 9930 89
all 9931
imp 9932 89
spec 2925 2626 2930
mp 188 9934 1313
= 208 2626
spec 3526 2626 3527
subst 3534 2626 252 3532 3549
subst 3525 252 2626 9938 3559
mp 9936 9937 9939
mp 9933 9935 9940
mp 9877 9929 9941
mp 9860 9873 9942
intro 9943
gen 9944
gen 9945
mp 324 9855 9946
intro 9947
mp 471 4400 2207
intro 9949
mp 206 9950 2300
intro 9951
mp 1520 2299 9952
mp 256 2297 9953
mp 2143 9954 2309
mp 291 4518 9955
mp 299 9956 4412
mp 303 9957 2341
intro 9958
dne 9959
intro 9960
intro 9961
gen 9962
mp 313 2147 9963
intro 9964
intro 9965
intro 9966
intro 9967
gen 9968
gen 9969
mp 321 9948 9970
intro 9971
= 5266 17
spec 8649 59 1313
* 547 69
= 9975 1
* 1486 5
= 9977 1
= 9977 64
refl 5265
law 9980
subst 9979 581 127 1313 9981
subst 9978 272 17 1313 9982
= 1 9977
spec 4784 1 4790
subst 9984 5265 5266 9985 9981
subst 9976 5265 17 9983 9986
mp 9973 9974 9987
intro 9988
mp 8651 1313 9989
intro 9990
gen 9991
mp 275 1313 9992
intro 9993
dne 9994
mp 4955 1313 9995
intro 9996
gen 9997
mp 275 1313 9998
intro 9999
dne 10000
intro 10001
intro 10002
gen 10003
gen 10004
gen 10005
mp 285 9972 10006
intro 10007
all 1274
imp 10009 89
= 128 163
imp 10011 89
all 10012
imp 10013 89
= 143 161
imp 10015 89
all 10016
imp 10017 89
= 162 5
imp 10019 89
all 10020
imp 10021 89
imp 10022 3140
imp 10018 10023
imp 123 8766
imp 8693 10025
all 10026
spec 140 17 1313
spec 10027 70 10028
spec 10024 5 10029
= 143 581
imp 10031 89
all 10032
imp 10033 89
imp 256 10034
spec 262 17 1313
spec 10035 1 10036
mp 256 10037 2303
mp 10014 10030 10038
imp 7678 10022
spec 125 70 1313
spec 10040 5 10041
mp 264 10042 1313
mp 10010 10039 10043
intro 10044
= 163 272
subst 10046 1 0 1313 5219
subst 7678 6274 0 6287 10047
subst 717 70 0 10048 7691
mp 471 1313 10049
intro 10050
mp 207 10045 10051
mp 132 1313 10052
intro 10053
gen 10054
mp 266 1313 10055
intro 10056
dne 10057
intro 10058
intro 10059
gen 10060
gen 10061
mp 271 10008 10062
intro 10063
+ 5134 1
= 10065 69
imp 10066 89
all 10067
imp 10068 89
= 25 5134
imp 10070 89
all 10071
imp 10072 89
* 127 51
= 128 10074
imp 10075 89
all 10076
imp 10077 89
+ 10074 1
= 10079 5
imp 10080 89
all 10081
imp 10082 89
imp 10083 136
imp 10078 10084
imp 123 3140
imp 9868 10086
all 10087
spec 140 5 1313
spec 10088 4211 10089
spec 10085 59 10090
= 5 4211
spec 9807 4211 9808
= 1 5134
refl 4211
law 10095
subst 10094 4211 5 3017 10096
mp 10092 10093 10097
mp 10073 10091 10098
= 10079 163
imp 10100 89
all 10101
imp 10102 89
imp 256 10103
imp 3212 10104
= 162 581
imp 10106 89
all 10107
imp 10108 89
imp 123 10109
imp 3216 10110
all 10111
spec 3131 5 3132
spec 10112 51 10113
spec 10105 1 10114
mp 3097 10115 3151
mp 256 10116 1313
mp 10069 10099 10117
intro 10118
gen 10119
gen 10120
mp 263 10064 10121
intro 10122
subst 1579 48 5 1313 1576
subst 717 48 0 1580 10124
mp 471 1313 10125
intro 10126
gen 10127
mp 248 1313 10128
intro 10129
dne 10130
intro 10131
gen 10132
mp 251 10123 10133
intro 10134
= 236 235
= 235 4730
imp 10137 5950
imp 3101 10138
= 4730 236
imp 10140 716
imp 9868 10141
all 10142
spec 241 5 1313
spec 10143 17 10144
spec 10139 1 10145
mp 794 10146 3149
* 127 6
= 1 10148
refl 235
law 10150
subst 10149 235 236 1313 10151
mp 10136 10147 10152
subst 472 5 17 10153 2197
mp 37 1313 10154
intro 10155
= 4730 235
imp 10157 1644
imp 147 10158
= 4733 236
imp 10160 6519
imp 8693 10161
all 10162
spec 241 17 1313
spec 10163 5 10164
spec 10159 1 10165
mp 132 10166 1313
mp 237 10167 1313
mp 37 1313 10168
intro 10169
mp 3136 10156 10170
intro 10171
dne 10172
intro 10173
gen 10174
gen 10175
gen 10176
mp 245 10135 10177
intro 10178
= 4262 0
= 142 143
= 1 3885
refl 3883
law 10183
subst 10182 3883 127 3889 10184
subst 10181 0 1 2217 10185
subst 4686 128 17 1313 10186
intro 10187
= 9391 0
+ 1951 1
= 10190 0
imp 10191 206
spec 233 64 1313
spec 10192 1 10193
+ 1951 5
= 10195 1
* 5 183
= 1 10197
mulS 1 5
law 10199
refl 4262
law 10201
subst 10198 4262 9391 10200 10202
subst 10196 4262 0 1313 10203
mp 10189 10194 10204
mp 206 10188 10205
intro 10206
+ 10148 4262
+ 10148 0
= 10208 10209
+ 1 10197
= 10211 1548
= 10197 0
imp 10212 10213
* 17 410
+ 1 10215
= 10216 13
= 10215 5
imp 10217 10218
all 10219
spec 46 4262 1313
spec 10220 0 10221
spec 10214 10148 10222
* 142 183
+ 10224 10197
= 10225 1
* 128 6
* 8538 183
= 10228 1
* 17 6
* 127 183
= 10231 1
+ 10224 0
= 1 10233
add0 10148
law 10235
refl 10209
law 10237
subst 10234 10209 10148 10236 10238
= 1 10224
refl 10148
law 10241
subst 10240 10148 10230 1313 10242
subst 10232 10148 10209 10239 10243
* 1 183
= 10228 10245
refl 10227
law 10247
subst 10246 128 17 1313 10248
subst 10229 10230 10209 10244 10249
+ 3699 127
+ 64 10251
+ 1 10252
= 1 10228
* 8190 2537
+ 5 142
* 10256 9519
= 10257 1
+ 1 64
+ 10259 10251
+ 5 1951
+ 10261 1
+ 5 10190
= 10262 10263
spec 22 64 9659
spec 10264 10251 10265
* 1 2537
* 127 2537
+ 10267 10268
* 5 9519
* 142 9519
+ 10270 10271
= 10272 1
+ 10259 10268
+ 10261 10271
= 10275 10262
= 10271 1
+ 127 3699
spec 3877 3699 3878
+ 10074 163
+ 5162 161
= 10281 1
+ 127 163
+ 142 161
= 10284 143
refl 10283
law 10286
subst 10285 163 3699 3710 10287
= 10281 3860
spec 53 127 1313
refl 10280
law 10291
subst 10289 10074 127 10290 10292
subst 10282 10283 10278 10288 10293
* 142 252
+ 5162 583
= 10295 10296
* 547 8
+ 548 550
= 10298 10299
all 10300
spec 74 127 1313
spec 10301 51 10302
spec 10297 5 10303
subst 10277 10280 10278 10294 10304
subst 10277 10278 10251 10279 10305
refl 10274
law 10307
subst 10276 10268 10251 10306 10308
+ 1 10271
= 10272 10310
= 10270 1
+ 52 64
+ 4211 1951
+ 1 1951
= 10314 10315
refl 10313
law 10317
subst 10316 52 1 4215 10318
spec 4221 5 4223
subst 10312 10313 10259 10319 10320
refl 10269
law 10322
subst 10311 10267 10259 10321 10323
subst 10273 10274 10260 10309 10324
* 10256 1
+ 59 583
= 10326 10327
spec 80 1 1313
spec 79 127 10329
spec 10328 2537 10330
subst 10258 10269 10260 10325 10331
subst 10258 10260 10253 10266 10332
* 8190 6
* 10256 183
= 10335 10326
refl 10334
law 10337
subst 10336 6 2537 9925 10338
spec 3877 1 3878
subst 10246 128 8190 10340 10248
subst 10229 10334 10255 10339 10341
subst 10229 10255 10253 10333 10342
subst 10254 10227 10253 10343 10248
+ 10251 10259
+ 846 142
+ 10346 10261
= 10347 1
+ 64 127
+ 1 10349
+ 3699 10350
+ 1951 142
+ 5 10352
+ 846 10353
= 10354 1
+ 3699 10349
+ 1 10356
+ 846 10352
+ 5 10358
= 10359 8
+ 846 10190
+ 1951 3704
= 10361 10362
+ 5318 8
+ 5318 1
+ 5 10365
= 10364 10366
all 10367
spec 34 3699 1313
spec 10368 64 10369
spec 10363 127 10370
refl 10357
law 10372
subst 10360 10356 10252 10371 10373
+ 846 8
+ 5 3704
= 10375 10376
spec 10368 1 10369
spec 10377 10349 10378
subst 10355 10357 10253 10374 10379
+ 127 10259
+ 3699 10381
+ 142 10261
+ 846 10383
= 10384 3704
= 10383 1
+ 127 64
+ 1 10387
+ 142 1951
+ 5 10389
= 10390 8
spec 3877 64 3878
refl 10388
law 10393
subst 10391 10387 10349 10392 10394
+ 547 8
+ 5 3119
= 10396 10397
all 10398
spec 34 127 1313
spec 10399 1 10400
spec 9588 64 10401
subst 10386 10388 10350 10395 10402
refl 10382
law 10404
subst 10385 10381 10350 10403 10405
+ 10346 1
+ 846 143
= 10407 10408
+ 5318 5
+ 10410 1
= 10411 10364
all 10412
spec 23 3699 1313
spec 10413 127 10414
spec 10409 10259 10415
subst 10348 10382 10351 10406 10416
subst 10348 10351 10253 10380 10417
+ 10251 4262
+ 10346 10197
= 10420 10407
= 10197 1
= 10197 59
subst 10423 6 2537 9925 10202
subst 10422 10267 10259 10321 10424
refl 10419
law 10426
subst 10421 4262 10259 10425 10427
= 10225 10211
= 10224 1
= 10224 583
subst 10431 6 2537 9925 10242
subst 10430 10268 10251 10306 10432
refl 10208
law 10434
subst 10429 10148 10251 10433 10435
subst 10226 10419 10345 10428 10436
subst 10226 10345 10253 10418 10437
subst 10226 10253 10227 10344 10438
subst 10226 10227 10209 10250 10439
mp 10210 10223 10440
mp 10180 10207 10441
mp 1644 1313 10442
intro 10443
gen 10444
mp 131 1313 10445
intro 10446
dne 10447
intro 10448
intro 10449
gen 10450
gen 10451
gen 10452
mp 242 10179 10453
intro 10454
+ 5 208
= 10456 0
= 208 0
imp 10457 10458
imp 232 10459
all 10460
= 1548 0
imp 10462 7254
ind 232
mp 10463 10464 7270
= 9 0
nz 8
law 10467
s 18
= 10469 1
+ 17 6
= 1 10471
addS 5 1
law 10473
refl 10456
law 10475
subst 10472 10456 9 10474 10476
subst 10470 10456 0 1313 10477
mp 10466 10468 10478
intro 10479
dne 10480
intro 10481
intro 10482
gen 10483
mp 10461 10465 10484
gen 10485
mp 234 10455 10486
intro 10487
spec 2928 1 2929
spec 2279 5 10489
imp 718 2277
imp 136 10491
spec 225 5 1313
spec 10492 1 10493
mp 123 10494 1313
mp 202 10495 1313
mp 201 10490 10496
mp 219 10497 1313
mp 3436 3437 10498
intro 10499
dne 10500
intro 10501
intro 10502
gen 10503
gen 10504
mp 230 10488 10505
intro 10506
mp 207 9453 1313
spec 1138 1 1313
+ 674 5
= 10510 1
= 1 148
refl 150
law 10513
subst 10512 150 17 1313 10514
subst 448 17 150 10515 1941
= 10510 143
+ 51 8190
+ 127 208
+ 142 6
= 1 10520
= 10520 1
+ 142 2537
= 10523 1
+ 51 8538
= 10525 252
refl 9534
law 10527
subst 10526 128 8190 10340 10528
+ 142 252
+ 51 143
= 10530 10531
spec 10399 51 10400
spec 10532 1 10533
subst 10524 9534 10518 10529 10534
= 10520 143
refl 10519
law 10537
subst 10536 208 252 3559 10538
subst 10522 9584 10518 10535 10539
subst 10521 10519 10518 10540 10538
+ 3848 5
= 10542 1
+ 3848 1
= 10544 10531
spec 2541 127 2542
spec 10545 1 10546
subst 10543 9534 10518 10529 10547
= 10510 13
refl 696
law 10550
subst 10549 410 3846 3899 10551
subst 10511 9533 10518 10548 10552
subst 10511 10518 10519 10541 10553
subst 10517 208 5 9147 10554
subst 10511 150 17 10516 10555
mp 2270 10509 10556
intro 10557
mp 1140 1313 10558
intro 10559
gen 10560
mp 211 10508 10561
intro 10562
dne 10563
mp 2273 1313 10564
intro 10565
= 127 128
= 1 3883
refl 9560
law 10569
subst 10568 9560 17 9564 10570
subst 10567 0 1 2217 10571
subst 1689 25 5 1313 10572
mp 37 1313 10573
intro 10574
dne 10575
mp 2273 1313 10576
intro 10577
mp 207 10566 10578
intro 10579
dne 10580
mp 2273 1313 10581
intro 10582
gen 10583
mp 122 1313 10584
intro 10585
dne 10586
intro 10587
intro 10588
gen 10589
gen 10590
mp 226 10507 10591
intro 10592
= 8 183
imp 10594 89
all 10595
imp 10596 89
imp 360 10597
all 10598
imp 221 10599
all 10600
imp 112 89
imp 10602 390
all 10603
ind 221
mp 112 1313 2285
intro 10606
dne 10607
intro 10608
gen 10609
mp 10604 10605 10610
= 8 674
imp 10612 89
all 10613
imp 10614 89
spec 190 1 1313
spec 189 17 10616
spec 3146 1 1313
imp 3140 6631
spec 190 17 1313
spec 10619 1 10620
mp 136 10621 1313
subst 2807 208 5 9147 10622
mp 2273 1313 10623
intro 10624
mp 3429 10618 10625
mp 2177 10617 10626
subst 10615 208 5 9147 10627
mp 5830 1313 10628
intro 10629
gen 10630
mp 211 10508 10631
intro 10632
dne 10633
mp 10597 1313 10634
intro 10635
spec 112 6 1313
subst 4120 0 1 2217 10637
mp 10597 1313 10638
intro 10639
mp 207 10636 10640
intro 10641
dne 10642
intro 10643
gen 10644
intro 10645
gen 10646
mp 10601 10611 10647
mp 222 10593 10648
intro 10649
imp 10458 89
= 6 208
imp 10652 89
all 10653
imp 10654 89
imp 10651 10655
imp 213 10656
all 10657
imp 7254 89
= 0 208
imp 10660 89
all 10661
imp 10662 89
imp 10659 10663
ind 213
mp 7254 1313 1528
intro 10666
dne 10667
intro 10668
mp 10664 10665 10669
= 208 208
spec 10653 1 1313
refl 208
law 10673
mp 10671 10672 10674
intro 10675
intro 10676
intro 10677
gen 10678
mp 10658 10670 10679
mp 214 10650 10680
intro 10681
mp 201 10490 1313
spec 125 1 1313
spec 124 5 10684
subst 472 5 1 1313 2197
mp 310 10685 10686
mp 219 10683 10687
mp 3436 3437 10688
intro 10689
intro 10690
gen 10691
gen 10692
mp 205 10682 10693
intro 10694
nz 1
law 10696
= 10456 3537
+ 1 6
= 10699 1548
= 6 0
imp 10700 10701
+ 1 183
= 10703 13
= 183 5
imp 10704 10705
all 10706
spec 46 208 1313
spec 10707 0 10708
spec 10702 5 10709
= 10471 1
+ 183 5
= 10712 1
= 1 9560
refl 3537
law 10715
subst 10714 3537 5 7694 10716
subst 10713 5 3537 10717 1313
+ 51 13
= 1 10712
+ 9519 5
= 10721 1
+ 51 18
= 10723 252
refl 2539
law 10725
subst 10724 8 13 8634 10726
+ 9519 1
+ 51 25
= 10728 10729
spec 2541 5 2542
spec 10730 1 10731
subst 10722 2539 10719 10727 10732
= 10712 13
refl 7
law 10735
subst 10734 6 2537 9925 10736
subst 10713 2538 10719 10733 10737
subst 10720 7 10719 10738 10736
+ 17 2537
= 10740 1
+ 17 252
= 10742 10729
+ 127 8
+ 5 128
= 10744 10745
all 10746
spec 34 5 1313
spec 10747 51 10748
spec 10743 1 10749
subst 10741 2539 10719 10727 10750
= 10471 25
subst 10752 208 252 3559 10476
subst 10711 9645 10719 10751 10753
subst 10711 10719 7 10739 10754
subst 10711 7 3537 10718 10755
mp 10698 10710 10756
mp 10458 10697 10757
mp 89 1313 10758
intro 10759
gen 10760
mp 194 1313 10761
intro 10762
dne 10763
intro 10764
gen 10765
mp 197 10695 10766
intro 10767
spec 2921 1 1313
+ 410 5
= 10770 208
= 1 150
refl 25
law 10773
subst 10772 25 5 1313 10774
subst 472 5 25 10775 2197
= 10770 1
+ 51 42
s 25
s 150
= 1 10780
= 10780 1
+ 42 51
+ 8155 51
= 10784 1
+ 1 9519
spec 9646 17 9648
+ 1 9509
+ 5 3875
= 10789 8
refl 10788
law 10791
subst 10790 9509 9519 9529 10792
+ 8155 1
= 10794 10745
spec 22 17 9659
spec 10795 51 10796
subst 10785 10788 10786 10793 10797
subst 10785 10786 10778 10787 10798
s 42
= 1 10784
+ 42 0
s 10802
+ 8155 0
s 10804
= 10805 208
add0 42
law 10807
refl 10803
law 10809
subst 10806 10802 42 10808 10810
addS 42 0
law 10812
subst 10785 10803 10800 10811 10813
refl 10783
law 10815
subst 10801 10783 10800 10814 10816
= 10780 208
refl 10779
law 10819
subst 10818 25 42 8193 10820
subst 10782 10800 10783 10817 10821
subst 10782 10783 10778 10799 10822
subst 10781 10779 10778 10823 10820
+ 3846 5
= 10825 1
+ 51 150
= 10827 252
refl 10729
law 10829
subst 10828 25 42 8193 10830
spec 9535 1 9536
subst 10826 10729 10778 10831 10832
= 10770 13
refl 184
law 10835
subst 10834 183 9519 9574 10836
subst 10777 10728 10778 10833 10837
subst 10777 10778 10779 10824 10838
subst 10771 25 5 10776 10839
mp 185 10769 10840
intro 10841
mp 2923 1313 10842
intro 10843
gen 10844
mp 122 1313 10845
intro 10846
dne 10847
intro 10848
gen 10849
gen 10850
mp 191 10768 10851
intro 10852
spec 145 1 1313
+ 128 5
= 10855 18
= 8673 128
= 8538 127
imp 10857 10858
+ 547 17
+ 10860 1
= 10861 8
= 10860 5
imp 10862 10863
all 10864
spec 40 128 1313
spec 10865 17 10866
spec 10859 5 10867
+ 8538 17
= 10869 1
+ 1 8155
+ 148 5
= 1 10872
= 10872 1
+ 8457 5
= 10875 1
+ 5 8190
spec 10747 1 10748
spec 32 127 10878
+ 17 8538
= 10880 25
refl 10745
law 10882
subst 10881 128 8190 10340 10883
+ 8457 1
+ 17 143
= 10885 10886
= 174 10744
all 10888
spec 23 5 1313
spec 10889 127 10890
spec 10887 1 10891
subst 10876 10745 10877 10884 10892
subst 10876 10877 10871 10879 10893
= 10872 13
refl 174
law 10896
subst 10895 150 8155 8482 10897
subst 10874 10794 10871 10894 10898
subst 10873 174 10871 10899 10897
+ 8190 5
+ 10256 17
= 10902 1
+ 1 150
+ 5 148
= 10905 8
refl 10904
law 10907
subst 10906 150 8155 8482 10908
+ 10256 1
= 10910 9587
spec 22 127 9659
spec 10911 5 10912
subst 10903 10904 10871 10909 10913
= 10869 42
refl 10855
law 10916
subst 10915 128 8190 10340 10917
subst 10870 10901 10871 10914 10918
subst 10870 10871 174 10900 10919
subst 10870 174 18 1313 10920
mp 10856 10868 10921
mp 129 10854 10922
intro 10923
mp 147 1313 10924
intro 10925
gen 10926
mp 177 1313 10927
intro 10928
dne 10929
intro 10930
gen 10931
gen 10932
gen 10933
mp 182 10853 10934
intro 10935
= 1381 161
imp 10937 89
all 10938
imp 10939 89
= 3799 1380
imp 10941 89
all 10942
imp 10943 89
+ 3699 583
+ 1380 10945
= 10946 161
spec 10942 10945 1313
+ 846 64
+ 3650 10949
= 10950 1536
+ 827 17
= 1 10952
refl 8684
law 10954
subst 10953 8684 142 1313 10955
subst 6334 142 8684 10956 6782
* 10952 5
+ 846 10958
+ 3650 10959
* 10952 1
= 10960 10961
= 1 8538
refl 128
law 10964
subst 10963 128 17 1313 10965
subst 448 17 128 10966 1941
= 10960 1
+ 3699 5318
+ 4754 10969
+ 64 10970
* 8684 128
* 10952 8538
= 1 10973
= 10973 1
+ 5 547
* 10976 8190
+ 17 827
* 10978 10256
= 10979 1
+ 64 3699
+ 4754 5318
+ 10981 10982
+ 1951 846
+ 7906 5328
+ 10984 10985
= 10986 1
+ 3699 10982
+ 64 10988
+ 846 10985
+ 1951 10990
= 10991 10190
+ 7906 1
+ 846 10993
+ 7906 3704
= 10994 10995
spec 10368 4754 10369
spec 10996 5318 10997
refl 10989
law 10999
subst 10992 10988 10970 10998 11000
+ 10984 1
= 11002 10362
+ 851 5
+ 11004 1
+ 851 8
= 11005 11006
all 11007
spec 23 64 1313
spec 11008 3699 11009
spec 11003 10982 11010
subst 10987 10989 10971 11001 11011
* 5 8190
* 547 8190
+ 11013 11014
* 17 10256
* 827 10256
+ 11016 11017
= 11018 1
+ 10981 11014
+ 10984 11017
= 11021 11002
= 11017 1
+ 550 1380
+ 1433 3650
= 11025 1
+ 4754 1380
+ 7906 3650
= 11028 10993
= 5981 7792
spec 66 547 1313
spec 11030 127 11031
refl 11027
law 11033
subst 11029 1380 5318 11032 11034
+ 1 3650
= 11025 11036
spec 11030 1 11031
refl 11024
law 11039
subst 11037 550 4754 11038 11040
subst 11026 11027 10982 11035 11041
* 827 8
+ 1433 5981
= 11043 11044
spec 8957 1 8958
spec 11045 127 11046
subst 11023 11024 10982 11042 11047
refl 11020
law 11049
subst 11022 11014 10982 11048 11050
+ 1 11017
= 11018 11052
= 11016 1
+ 59 3699
+ 69 846
= 11056 3705
refl 11055
law 11058
subst 11057 59 64 1972 11059
* 127 8
+ 163 272
= 11061 11062
all 11063
spec 74 5 1313
spec 11064 1 11065
spec 72 127 11066
subst 11054 11055 10981 11060 11067
refl 11015
law 11069
subst 11053 11013 10981 11068 11070
subst 11019 11020 10983 11051 11071
* 10978 1
+ 70 5981
= 11073 11074
* 150 1
+ 272 59
= 11076 11077
all 11078
spec 80 5 1313
spec 11079 547 11080
spec 11075 8190 11081
subst 10980 11015 10983 11072 11082
subst 10980 10983 10971 11012 11083
* 10976 128
* 10978 8538
= 11086 11073
refl 11085
law 11088
subst 11087 128 8190 10340 11089
* 1 8538
= 10973 11091
spec 8262 5 8263
refl 10972
law 11094
subst 11092 8684 10976 11093 11095
subst 10975 11085 10977 11090 11096
subst 10975 10977 10971 11084 11097
subst 10974 10972 10971 11098 11095
+ 4754 3699
+ 64 11100
+ 5318 11101
+ 7906 846
+ 1951 11103
+ 5328 11104
= 11105 1
+ 5318 11100
+ 64 11107
+ 5328 11103
+ 1951 11109
= 11110 10190
= 11109 1
+ 5318 3699
+ 4754 11113
+ 5328 846
+ 7906 11115
= 11116 10993
+ 5328 1
+ 1 5328
= 11118 11119
spec 15 5318 1313
spec 11120 3699 11121
refl 11114
law 11123
subst 11117 11113 10969 11122 11124
+ 5328 10993
+ 7906 11118
= 11126 11127
+ 5430 8
+ 5430 1
+ 5 11130
= 11129 11131
all 11132
spec 34 5318 1313
spec 11133 4754 11134
spec 11128 3699 11135
subst 11112 11114 10970 11125 11136
refl 11108
law 11138
subst 11111 11107 10970 11137 11139
+ 5328 10190
+ 1951 11118
= 11141 11142
spec 11133 64 11134
spec 11143 11100 11144
subst 11106 11108 10971 11140 11145
* 8684 1
+ 3699 11147
+ 5318 11148
+ 5328 10959
= 11150 11118
= 10959 1
+ 64 4754
+ 3699 11153
+ 1951 7906
+ 846 11155
= 11156 1
+ 3699 4754
+ 64 11158
+ 846 7906
+ 1951 11160
= 11161 10190
spec 3706 4754 3707
refl 11159
law 11164
subst 11162 11158 11100 11163 11165
spec 10363 4754 10370
subst 11157 11159 11101 11166 11167
= 10959 3704
= 10958 1
* 10976 1
* 10978 5
= 11172 1
+ 59 550
+ 69 1433
= 11175 1
+ 64 550
+ 1951 1433
= 11178 10190
refl 11177
law 11180
subst 11179 550 4754 11038 11181
= 11175 8926
refl 11174
law 11184
subst 11183 59 64 1972 11185
subst 11176 11177 11153 11182 11186
spec 11075 1 11081
subst 11173 11174 11153 11187 11188
= 10958 64
refl 11147
law 11191
subst 11190 8684 10976 11093 11192
subst 11170 11171 11153 11189 11193
refl 11148
law 11195
subst 11169 11147 11153 11194 11196
subst 11152 11154 11101 11168 11197
refl 11149
law 11199
subst 11151 11148 11101 11198 11200
+ 1 10959
= 10960 11202
+ 1380 11148
refl 11204
law 11205
subst 11203 1380 5318 11032 11206
subst 10968 11149 11102 11201 11207
subst 10968 11102 10971 11146 11208
subst 10968 10971 10972 11099 11209
subst 10962 128 17 10967 11210
subst 10951 8684 142 10957 11211
mp 10947 10948 11212
intro 11213
mp 10944 1313 11214
intro 11215
gen 11216
mp 131 1313 11217
intro 11218
dne 11219
mp 10940 1313 11220
intro 11221
gen 11222
mp 146 1313 11223
intro 11224
dne 11225
intro 11226
intro 11227
gen 11228
gen 11229
gen 11230
gen 11231
mp 173 10936 11232
intro 11233
+ 547 127
+ 11235 1
= 11236 148
imp 11237 89
all 11238
imp 11239 89
+ 827 142
+ 11241 1
= 11242 11235
imp 11243 89
all 11244
imp 11245 89
+ 11235 8
= 11247 148
spec 11244 8 1313
+ 11241 18
= 11250 8190
+ 10952 1
= 11250 11252
= 11250 1
+ 127 547
+ 5 11255
+ 1 11256
+ 8684 128
+ 10952 8538
= 1 11259
= 11259 1
+ 10976 8190
+ 10978 10256
= 11263 1
+ 1 11255
+ 5 11265
spec 32 11255 10878
+ 547 8190
+ 5 11268
+ 827 10256
+ 17 11270
= 11271 25
= 11270 1
+ 1 11235
+ 5 11241
= 11275 8
spec 8262 127 8263
refl 11274
law 11278
subst 11276 11235 11255 11277 11279
+ 1414 8
+ 5 8391
= 11281 11282
all 11283
spec 34 547 1313
spec 11284 1 11285
spec 8146 127 11286
subst 11273 11274 11265 11280 11287
refl 11269
law 11289
subst 11272 11268 11265 11288 11290
+ 10978 1
+ 17 3234
= 11292 11293
spec 10889 547 10890
spec 11294 8190 11295
subst 11264 11269 11266 11291 11296
subst 11264 11266 11257 11267 11297
+ 10976 128
+ 10978 8538
= 11300 11292
refl 11299
law 11302
subst 11301 128 8190 10340 11303
+ 1 8538
= 11259 11305
refl 11258
law 11307
subst 11306 8684 10976 11093 11308
subst 11261 11299 11262 11304 11309
subst 11261 11262 11257 11298 11310
subst 11260 11258 11257 11311 11308
+ 11255 13
+ 142 827
+ 11314 8612
= 11315 1
+ 1 10976
+ 127 11317
+ 5 10978
+ 142 11319
= 11320 1
+ 127 10976
+ 1 11322
+ 142 10978
+ 5 11324
= 11325 8
+ 142 25
= 11327 10886
spec 10399 5 10400
spec 11328 547 11329
refl 11323
law 11331
subst 11326 11322 11256 11330 11332
spec 9588 10976 10401
subst 11321 11323 11257 11333 11334
+ 547 13
+ 127 11336
+ 827 8612
+ 142 11338
= 11339 143
= 11338 1
+ 1 8684
+ 5 10952
= 11343 8
refl 11342
law 11345
subst 11344 8684 10976 11093 11346
spec 8146 5 11286
subst 11341 11342 11317 11347 11348
refl 11337
law 11350
subst 11340 11336 11317 11349 11351
+ 11314 1
+ 142 3234
= 11353 11354
= 8685 10396
all 11356
spec 23 127 1313
spec 11357 547 11358
spec 11355 13 11359
subst 11316 11337 11318 11352 11360
subst 11316 11318 11257 11335 11361
+ 11255 8
+ 11314 18
= 11364 11353
refl 11363
law 11366
subst 11365 8 13 8634 11367
+ 1 18
= 11250 11369
refl 11247
law 11371
subst 11370 11235 11255 11277 11372
subst 11254 11363 11313 11368 11373
subst 11254 11313 11257 11362 11374
subst 11254 11257 11258 11312 11375
subst 11253 128 17 10967 11376
subst 11251 8684 142 10957 11377
mp 11248 11249 11378
intro 11379
mp 11246 1313 11380
intro 11381
gen 11382
mp 131 1313 11383
intro 11384
dne 11385
mp 11240 1313 11386
intro 11387
gen 11388
mp 146 1313 11389
intro 11390
dne 11391
intro 11392
intro 11393
gen 11394
gen 11395
gen 11396
gen 11397
mp 160 11234 11398
intro 11399
= 9586 17
spec 3121 8 1313
+ 547 18
= 11403 1
= 11403 13
= 1 10860
refl 8538
law 11407
subst 11406 8538 127 1313 11408
subst 1571 127 8538 11409 1573
+ 1 10256
+ 10860 5
= 1 11412
= 11412 1
+ 17 547
+ 11415 5
= 11416 1
+ 5 3876
spec 32 142 10878
+ 17 8684
= 11420 25
spec 7898 1 7899
refl 9587
law 11423
subst 11421 143 3876 11422 11424
+ 11415 1
+ 17 3119
= 11426 11427
spec 10889 142 10890
spec 11428 1 11429
subst 11417 9587 11418 11425 11430
subst 11417 11418 11411 11419 11431
= 11412 13
spec 7898 5 7899
refl 8673
law 11435
subst 11433 8538 10256 11434 11436
subst 11414 10910 11411 11432 11437
subst 11413 8673 11411 11438 11436
+ 142 13
+ 547 8612
= 11441 1
+ 5 10860
= 11443 8
refl 11305
law 11445
subst 11444 8538 10256 11434 11446
spec 8147 1 8148
spec 10398 5 11448
subst 11442 11305 11411 11447 11449
= 11403 3119
refl 9586
law 11452
subst 11451 8 13 8634 11453
subst 11404 11440 11411 11450 11454
subst 11404 11411 8673 11439 11455
subst 11405 8538 127 11410 11456
subst 11404 128 17 10967 11457
mp 11401 11402 11458
intro 11459
mp 3123 1313 11460
intro 11461
gen 11462
mp 131 1313 11463
intro 11464
dne 11465
mp 9868 1313 11466
intro 11467
gen 11468
mp 131 1313 11469
intro 11470
dne 11471
intro 11472
intro 11473
gen 11474
gen 11475
gen 11476
mp 141 11400 11477
intro 11478
= 3537 1
spec 121 0 1313
= 9560 1
subst 11482 5 1 1313 7694
mp 11480 11481 11483
intro 11484
intro 11485
gen 11486
gen 11487
mp 126 11479 11488
intro 11489
= 2626 208
spec 115 51 1313
= 1 6
subst 11493 208 252 3559 10674
subst 3535 252 208 11494 3532
mp 11491 11492 11495
intro 11496
gen 11497
mp 118 11490 11498
intro 11499
spec 110 1 1313
mp 3 11501 6471
intro 11502
gen 11503
mp 113 11500 11504
intro 11505
= 1548 1
spec 105 0 1313
mp 11507 11508 3541
intro 11509
gen 11510
mp 108 11506 11511
intro 11512
* 1 0
= 11514 0
spec 100 0 1313
mul0 1
law 11517
mp 11515 11516 11518
intro 11519
gen 11520
mp 103 11513 11521
intro 11522
spec 95 1 1313
mp 56 11524 3552
intro 11525
gen 11526
mp 98 11523 11527
intro 11528
spec 90 51 1313
mp 53 11530 4215
intro 11531
gen 11532
mp 93 11529 11533
intro 11534
* 69 208
* 17 236
= 11536 11537
imp 84 11538
all 11539
* 59 0
* 5 11514
= 11541 11542
ind 84
* 69 0
= 11545 1
= 6274 70
= 1 7256
refl 11514
law 11549
subst 11548 11514 0 11518 11550
refl 7256
law 11552
subst 11547 0 11514 11551 11553
= 1 6274
mul0 5
law 11556
subst 11555 7256 0 11557 11553
subst 1519 7256 11542 11554 11558
mul0 59
law 11560
subst 11546 0 11542 11559 11561
mp 11543 11544 11562
* 646 6
= 11564 1
+ 82 69
* 646 5
+ 11567 646
= 11568 1
+ 83 69
* 127 69
+ 11571 646
= 11572 1
+ 59 5
* 17 11574
+ 69 17
* 127 11576
= 11577 272
= 1 10230
mulS 5 1
law 11580
refl 236
law 11582
subst 11579 236 11574 11581 11583
refl 11575
law 11585
subst 11578 11574 236 11584 11586
= 1 11577
* 127 433
+ 11571 272
= 11589 11590
* 142 8
+ 581 583
= 11592 11593
all 11594
spec 74 17 1313
spec 11595 59 11596
spec 11591 5 11597
subst 11588 11575 11570 11598 11586
subst 11573 11575 11537 11587 11599
+ 1 646
= 11568 11601
refl 11566
law 11603
subst 11602 82 83 1313 11604
subst 11569 11570 11537 11600 11605
mulS 69 1
law 11607
subst 11565 11566 11537 11606 11608
intro 11609
gen 11610
mp 11540 11563 11611
gen 11612
gen 11613
mp 87 11535 11614
intro 11615
* 8644 5
= 11617 1
* 1 18
* 5 8644
= 11620 1
+ 1585 64
+ 3699 1951
= 11623 1
+ 70 64
+ 163 1951
= 11626 1255
spec 66 1 1313
spec 65 5 11628
refl 11625
law 11630
subst 11627 64 59 11629 11631
= 11623 10315
spec 65 17 11628
refl 11622
law 11635
subst 11633 1585 70 11634 11636
subst 11624 11625 77 11632 11637
* 5 128
+ 3699 59
= 11639 11640
spec 73 17 4222
spec 11641 5 11642
subst 11621 11622 77 11638 11643
* 8644 1
* 1 8644
= 11645 11646
spec 66 18 1313
spec 11647 1 11648
subst 11618 11619 77 11644 11649
gen 11650
gen 11651
gen 11652
mp 81 11616 11653
intro 11654
* 17 10456
+ 69 235
= 11656 11657
imp 72 11658
all 11659
* 5 1548
+ 59 7256
= 11661 11662
ind 72
* 17 3537
= 11665 1
= 69 1
+ 59 0
+ 69 0
= 11669 433
refl 11668
law 11671
subst 11670 0 7256 11558 11672
= 1 11669
add0 59
law 11675
subst 11674 11668 59 11676 11672
subst 11667 11668 11662 11673 11677
= 11665 70
refl 11661
law 11680
subst 11679 1548 1 3541 11681
subst 11666 59 11662 11678 11682
mp 11663 11664 11683
* 127 10471
= 11685 1
* 17 9
* 127 10469
= 11688 1
+ 68 17
* 127 18
+ 11691 127
= 11692 1
+ 71 17
+ 646 163
+ 11695 127
= 11696 1
+ 70 17
+ 69 11698
+ 163 127
+ 646 11700
= 11701 647
mulS 17 1
law 11703
subst 10149 235 11698 11704 10151
refl 11699
law 11706
subst 11702 11698 235 11705 11707
+ 11695 1
+ 646 1255
= 11709 11710
+ 1650 1
+ 701 8
= 11712 11713
all 11714
spec 23 69 1313
spec 11715 70 11716
spec 11711 17 11717
subst 11697 11699 11657 11708 11718
= 11692 8190
refl 11690
law 11721
subst 11720 68 71 1313 11722
subst 11693 11694 11657 11719 11723
mulS 17 8
law 11725
subst 11689 11690 11657 11724 11726
= 11685 272
refl 11656
law 11729
subst 11728 10456 9 10474 11730
subst 11686 11687 11657 11727 11731
intro 11732
gen 11733
mp 11660 11684 11734
gen 11735
gen 11736
mp 75 11655 11737
intro 11738
* 208 5
= 236 11740
imp 65 11741
all 11742
= 11514 48
ind 65
= 7256 1
subst 11746 0 48 1581 11518
mp 11744 11745 11747
= 10230 1
= 11576 1
+ 64 5
* 6 17
= 1 11752
spec 62 1 1313
spec 61 5 11754
refl 11740
law 11756
subst 11753 11740 11751 11755 11757
= 11576 42
refl 11574
law 11760
subst 11759 59 64 1313 11761
subst 11750 11751 11740 11758 11762
subst 11749 11574 11740 11763 11581
intro 11764
gen 11765
mp 11743 11748 11766
gen 11767
mp 67 11739 11768
intro 11769
* 6 208
+ 236 208
= 11771 11772
imp 61 11773
all 11774
+ 11514 0
= 9273 11776
ind 61
= 9277 1
+ 7256 0
= 1 11780
add0 11514
law 11782
refl 11776
law 11784
subst 11781 11776 11514 11783 11785
subst 1519 11514 11776 11786 11551
subst 11779 0 11776 11787 9281
mp 11777 11778 11788
* 183 6
= 11790 1
+ 6673 183
= 11792 1
+ 60 6
+ 69 5
+ 11795 183
= 11796 1
+ 60 5
s 11798
+ 11795 17
s 11800
= 11801 1
+ 11574 1
s 11803
+ 11576 5
s 11805
= 11806 1
+ 11574 208
+ 11576 6
= 11809 10699
refl 11808
law 11811
subst 11810 11574 236 11584 11812
= 1 11809
addS 11574 1
law 11815
subst 11814 11808 11804 11816 11812
subst 11807 11808 11772 11813 11817
= 11801 208
+ 11795 1
+ 433 5
= 11820 11821
+ 6462 1
+ 647 5
= 11823 11824
all 11825
spec 29 59 1313
spec 11826 1 11827
spec 11822 5 11828
refl 11799
law 11830
subst 11819 11798 11803 11829 11831
subst 11802 11804 11772 11818 11832
addS 60 5
law 11834
subst 11797 11799 11772 11833 11835
= 11792 10703
subst 11837 58 60 1313 9404
subst 11793 11794 11772 11836 11838
mulS 6 1
law 11840
subst 11791 9402 11772 11839 11841
intro 11842
gen 11843
mp 11775 11789 11844
gen 11845
mp 63 11770 11846
intro 11847
* 51 208
= 11849 208
imp 56 11850
all 11851
* 51 0
= 11853 0
ind 56
mul0 51
law 11856
mp 11854 11855 11857
* 51 6
= 11859 1
+ 55 51
+ 2569 51
= 11862 1
+ 55 0
s 11864
+ 2569 0
s 11866
= 11867 1
subst 3551 55 1 1313 3554
= 11867 208
add0 55
law 11871
refl 11865
law 11873
subst 11870 11864 55 11872 11874
subst 11868 3521 208 11869 11875
addS 55 0
law 11877
subst 11863 11865 208 11876 11878
mulS 51 1
law 11880
subst 11860 11861 208 11879 11881
intro 11882
gen 11883
mp 11852 11858 11884
mp 57 11848 11885
intro 11886
= 4211 1
+ 11514 1
+ 7256 5
= 11890 1
= 11890 13
refl 11889
law 11893
subst 11892 11514 0 11518 11894
subst 11891 2 1 6471 11895
mulS 1 0
law 11897
subst 11888 11889 1 11896 11898
gen 11899
mp 54 11887 11900
intro 11901
* 0 208
= 11903 0
imp 49 11904
all 11905
= 1060 0
ind 49
mp 11907 11908 4356
* 0 6
= 11910 1
+ 48 0
+ 1566 0
= 11913 1
add0 48
law 11915
subst 11914 48 0 1313 11916
mulS 0 1
law 11918
subst 11911 11912 0 11917 11919
intro 11920
gen 11921
mp 11906 11909 11922
mp 50 11902 11923
intro 11924
= 128 25
imp 11926 1644
= 143 8
imp 11928 6519
all 11929
spec 40 17 1313
spec 11930 5 11931
spec 11927 1 11932
= 150 1
= 8155 1
spec 14 5 3531
subst 11935 13 8 11936 1313
subst 11934 42 8 11937 8193
mp 36 11933 11938
intro 11939
gen 11940
gen 11941
gen 11942
mp 47 11925 11943
intro 11944
+ 17 208
= 11946 10456
imp 11947 37
imp 38 11948
all 11949
= 3537 1548
imp 11951 119
ind 38
subst 11482 1548 1 3541 1313
subst 717 3537 1 11954 10717
intro 11955
mp 11952 11953 11956
= 10779 9
inj 25 8
law 11959
+ 127 6
= 11961 1
subst 11962 10456 9 10474 1313
= 1 11961
addS 17 1
law 11965
refl 11946
law 11967
subst 11964 11946 10779 11966 11968
subst 10782 11946 9 11963 11969
mp 11958 11960 11970
mp 36 1313 11971
intro 11972
intro 11973
gen 11974
mp 11950 11957 11975
gen 11976
gen 11977
mp 41 11945 11978
intro 11979
+ 127 18
= 11981 1
+ 8644 5
= 11983 1
+ 8612 1
+ 8739 1
+ 17 128
= 11986 11987
spec 10889 17 10890
spec 11988 1 11989
= 11983 13
spec 8191 5 8192
refl 19
law 11993
subst 11991 18 8612 11992 11994
subst 11984 11985 31 11990 11995
= 1 11983
+ 8644 1
+ 127 25
= 11998 11999
= 8673 9586
all 12001
spec 23 17 1313
spec 12002 5 12003
spec 12000 1 12004
subst 11997 19 20 12005 11994
subst 11982 19 31 11996 12006
gen 12007
gen 12008
gen 12009
mp 35 11980 12010
intro 12011
+ 17 13
+ 150 17
= 1 12014
spec 12002 1 12003
spec 10888 5 12016
refl 26
law 12018
subst 12015 26 12013 12017 12019
= 11981 128
refl 20
law 12022
subst 12021 8 13 8634 12023
subst 11982 12013 26 12020 12024
subst 11984 20 26 12025 12005
gen 12026
gen 12027
gen 12028
mp 30 12012 12029
intro 12030
+ 18 208
+ 17 10456
= 12032 12033
imp 21 12034
all 12035
+ 8 0
+ 5 1548
= 12037 12038
ind 21
+ 18 0
= 12041 1
= 18 25
= 1 3537
refl 1548
law 12045
subst 12044 1548 1 3541 12046
refl 8
law 12048
subst 12043 1 1548 12047 12049
add0 8
law 12051
subst 12042 8 12038 12050 12052
mp 12039 12040 12053
+ 8644 6
= 12055 1
s 19
s 11983
= 12058 1
s 20
s 11981
= 12061 1
+ 17 9
+ 127 10469
= 12064 128
refl 12063
law 12066
subst 12065 9 10456 10477 12067
= 1 12064
addS 17 8
law 12070
subst 12069 12063 12060 12071 12067
subst 12062 12063 12033 12068 12072
= 12058 208
refl 12057
law 12075
subst 12074 19 20 1313 12076
subst 12059 12060 12033 12073 12077
addS 18 1
law 12079
subst 12056 12057 12033 12078 12080
intro 12081
gen 12082
mp 12036 12054 12083
gen 12084
gen 12085
mp 24 12031 12086
intro 12087
+ 208 5
= 10456 12089
imp 14 12090
all 12091
= 1548 2
ind 14
= 1 8674
refl 2
law 12096
subst 12095 2 1 6471 12097
subst 11480 1 2 12098 3541
mp 12093 12094 12099
s 13
+ 6 17
= 1 12102
spec 11 1 1313
spec 10 5 12104
refl 12089
law 12106
subst 12103 12089 12101 12105 12107
= 10469 208
refl 9
law 12110
subst 12109 8 13 1313 12111
subst 10470 12101 12089 12108 12112
subst 10711 9 12089 12113 10474
intro 12114
gen 12115
mp 12092 12100 12116
gen 12117
mp 16 12088 12118
intro 12119
+ 6 208
s 10456
= 12121 12122
imp 10 12123
all 12124
+ 208 0
= 12126 3536
ind 10
+ 6 0
= 12129 1
subst 10652 1 1548 12047 10674
add0 208
law 12132
subst 12130 208 3536 12131 12133
mp 12127 12128 12134
+ 183 6
= 12136 1
s 7
s 10712
= 12139 1
s 9
s 10469
= 12142 208
refl 12141
law 12144
subst 12143 9 10456 10477 12145
= 12139 208
refl 12138
law 12148
subst 12147 7 9 1313 12149
subst 12140 12141 12122 12146 12150
addS 6 1
law 12152
subst 12137 12138 12122 12151 12153
intro 12154
gen 12155
mp 12125 12135 12156
gen 12157
mp 12 12120 12158
intro 12159
+ 0 208
= 12161 208
imp 3 12162
all 12163
= 4351 0
ind 3
mp 12165 12166 4353
+ 0 6
= 12168 1
s 2
s 8674
= 12171 208
refl 12170
law 12173
subst 12172 2 1 1313 12174
addS 0 1
law 12176
subst 12169 12170 208 12175 12177
intro 12178
gen 12179
mp 12164 12167 12180
mp 4 12160 12181"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 11
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 14 result6
    (link Peanis.Theory.pa target part6.rest 11 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n1 * n2) = n0) → ((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → (((n1 * n2) = n0) → (((∃ n4 : Nat, ((n1 * n4) = n2)) → False) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → (∃ n4 : Nat, (((n3 * n3) * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, (((n2 * n2) * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1))))))))))))))))) :=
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
