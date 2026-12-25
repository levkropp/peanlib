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
+ 84 2
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
+ 83 2
v n10
* 83 141
s 142
= 140 143
imp 144 10
all 145
imp 146 10
v n11
* 2 143
+ 149 82
= 148 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 147 155
imp 156 10
* 83 40
s 158
= 85 159
imp 160 10
all 161
imp 162 10
v n9
* 2 159
+ 165 83
= 164 166
imp 167 10
all 168
imp 169 10
imp 170 10
imp 163 171
imp 172 10
* 83 26
s 174
= 85 175
imp 176 10
all 177
imp 178 10
* 2 175
+ 180 83
= 33 181
imp 182 10
all 183
imp 184 10
imp 185 10
imp 179 186
imp 187 10
+ 5 2
v n5
s 190
* 191 141
s 192
= 189 193
imp 194 10
all 195
imp 196 10
* 2 193
+ 198 4
= 148 199
imp 200 10
all 201
imp 202 10
imp 203 10
imp 197 204
imp 205 10
* 191 40
s 207
= 3 208
imp 209 10
all 210
imp 211 10
* 2 208
+ 213 0
= 164 214
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
* 191 26
s 222
= 25 223
imp 224 10
all 225
imp 226 10
* 2 223
+ 228 14
= 33 229
imp 230 10
all 231
imp 232 10
imp 233 10
imp 227 234
imp 235 10
= 25 40
imp 237 10
all 238
imp 239 10
imp 240 120
all 241
all 242
s 26
* 244 6
s 245
= 3 246
imp 247 10
all 248
imp 249 10
* 2 246
+ 251 0
= 14 252
imp 253 10
all 254
imp 255 10
imp 256 10
imp 250 257
imp 258 10
imp 259 10
imp 243 260
imp 261 10
imp 262 10
imp 100 263
imp 264 10
imp 265 10
all 266
imp 267 10
imp 268 10
all 269
imp 270 10
s 33
+ 272 2
v n12
= 273 274
imp 275 10
all 276
imp 277 10
+ 244 2
v n19
* 272 280
s 281
= 279 282
imp 283 10
all 284
imp 285 10
v n20
* 2 282
+ 288 26
= 287 289
imp 290 10
all 291
imp 292 10
imp 293 10
imp 286 294
imp 295 10
+ 191 2
v n17
* 272 298
s 299
= 297 300
imp 301 10
all 302
imp 303 10
v n18
* 2 300
+ 306 190
= 305 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 304 312
imp 313 10
v n15
* 272 315
s 316
= 189 317
imp 318 10
all 319
imp 320 10
v n16
* 2 317
+ 323 4
= 322 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 321 329
imp 330 10
v n13
* 272 332
s 333
= 3 334
imp 335 10
all 336
imp 337 10
v n14
* 2 334
+ 340 0
= 339 341
imp 342 10
all 343
imp 344 10
imp 345 10
imp 338 346
imp 347 10
= 25 141
imp 349 10
all 350
imp 351 10
imp 352 120
all 353
all 354
s 40
* 356 6
s 357
= 189 358
imp 359 10
all 360
imp 361 10
* 2 358
+ 363 4
= 14 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 362 369
imp 370 10
imp 371 10
imp 355 372
imp 373 10
imp 374 10
imp 100 375
imp 376 10
imp 377 10
all 378
imp 379 10
imp 380 10
all 381
imp 382 10
+ 190 26
s 384
+ 385 2
= 386 26
imp 387 10
all 388
imp 389 10
= 2 82
imp 390 391
+ 26 2
= 393 384
imp 394 10
all 395
imp 396 10
+ 164 0
+ 40 164
= 398 399
+ 332 339
= 25 401
imp 402 10
all 403
imp 404 10
imp 405 120
all 406
all 407
+ 148 274
s 409
* 410 6
s 411
= 297 412
imp 413 10
all 414
imp 415 10
* 2 412
+ 417 190
= 14 418
imp 419 10
all 420
imp 421 10
imp 422 10
imp 416 423
imp 424 10
imp 425 10
imp 408 426
imp 427 10
imp 428 10
imp 100 429
imp 430 10
imp 431 10
all 432
imp 433 10
imp 434 10
all 435
imp 436 10
= 25 339
imp 438 10
all 439
imp 440 10
imp 441 120
all 442
all 443
s 274
* 445 6
s 446
= 189 447
imp 448 10
all 449
imp 450 10
* 2 447
+ 452 4
= 14 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
imp 460 10
imp 444 461
imp 462 10
imp 463 10
imp 100 464
imp 465 10
imp 466 10
all 467
imp 468 10
imp 469 10
all 470
imp 471 10
* 6 2
* 473 4
= 474 14
imp 475 10
imp 271 476
imp 477 10
imp 478 10
imp 472 479
imp 480 10
imp 481 10
imp 437 482
imp 483 10
imp 484 10
imp 400 485
imp 486 10
imp 487 10
all 488
imp 489 10
imp 490 10
all 491
imp 492 10
imp 493 10
all 494
imp 495 10
imp 496 10
all 497
imp 498 10
imp 397 499
imp 500 10
imp 392 501
imp 502 10
s 272
* 504 298
s 505
= 386 506
imp 507 10
all 508
imp 509 10
* 2 506
+ 511 384
= 305 512
imp 513 10
all 514
imp 515 10
imp 516 10
imp 510 517
imp 518 10
* 14 4
s 520
+ 521 2
* 504 315
s 523
= 522 524
imp 525 10
all 526
imp 527 10
* 2 524
+ 529 520
= 322 530
imp 531 10
all 532
imp 533 10
imp 534 10
imp 528 535
imp 536 10
* 6 0
s 538
+ 539 2
* 504 332
s 541
= 540 542
imp 543 10
all 544
imp 545 10
* 2 542
+ 547 538
= 339 548
imp 549 10
all 550
imp 551 10
imp 552 10
imp 546 553
imp 554 10
imp 555 10
imp 537 556
imp 557 10
imp 558 10
imp 519 559
imp 560 10
imp 503 561
imp 383 562
imp 348 563
imp 331 564
imp 314 565
imp 296 566
imp 278 567
all 568
all 569
all 570
all 571
all 572
all 573
all 574
* 14 6
= 576 2
imp 575 577
imp 271 578
imp 236 579
imp 221 580
imp 206 581
imp 188 582
imp 173 583
imp 157 584
all 585
all 586
all 587
all 588
all 589
all 590
all 591
all 592
all 593
all 594
all 595
all 596
all 597
= 3 14
imp 599 10
all 600
imp 601 10
imp 602 391
+ 14 2
= 604 0
imp 605 10
all 606
imp 607 10
+ 190 0
= 609 26
= 25 148
imp 611 10
all 612
imp 613 10
imp 614 120
all 615
all 616
s 164
* 618 6
s 619
= 297 620
imp 621 10
all 622
imp 623 10
* 2 620
+ 625 190
= 14 626
imp 627 10
all 628
imp 629 10
imp 630 10
imp 624 631
imp 632 10
imp 633 10
imp 617 634
imp 635 10
imp 636 10
imp 100 637
imp 638 10
imp 639 10
all 640
imp 641 10
imp 642 10
all 643
imp 644 10
imp 383 479
imp 646 10
imp 647 10
imp 645 648
imp 649 10
imp 650 10
imp 610 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 656 10
all 657
imp 658 10
imp 659 10
all 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 608 665
imp 666 10
imp 603 667
imp 668 10
imp 669 10
all 670
imp 671 10
all 672
all 673
+ 26 190
s 675
+ 676 2
= 677 190
imp 678 10
all 679
imp 680 10
= 0 82
imp 681 682
+ 190 2
= 684 675
imp 685 10
all 686
imp 687 10
+ 40 0
+ 164 40
= 689 690
+ 339 332
= 25 692
imp 693 10
all 694
imp 695 10
imp 696 120
all 697
all 698
+ 274 148
s 700
* 701 6
s 702
= 297 703
imp 704 10
all 705
imp 706 10
* 2 703
+ 708 190
= 14 709
imp 710 10
all 711
imp 712 10
imp 713 10
imp 707 714
imp 715 10
imp 716 10
imp 699 717
imp 718 10
imp 719 10
imp 100 720
imp 721 10
imp 722 10
all 723
imp 724 10
imp 725 10
all 726
imp 727 10
= 25 332
imp 729 10
all 730
imp 731 10
imp 732 120
all 733
all 734
s 148
* 736 6
s 737
= 189 738
imp 739 10
all 740
imp 741 10
* 2 738
+ 743 4
= 14 744
imp 745 10
all 746
imp 747 10
imp 748 10
imp 742 749
imp 750 10
imp 751 10
imp 735 752
imp 753 10
imp 754 10
imp 100 755
imp 756 10
imp 757 10
all 758
imp 759 10
imp 760 10
all 761
imp 762 10
* 473 33
= 764 14
imp 765 10
imp 271 766
imp 767 10
imp 768 10
imp 763 769
imp 770 10
imp 771 10
imp 728 772
imp 773 10
imp 774 10
imp 691 775
imp 776 10
imp 777 10
all 778
imp 779 10
imp 780 10
all 781
imp 782 10
imp 783 10
all 784
imp 785 10
imp 786 10
all 787
imp 788 10
imp 688 789
imp 790 10
imp 683 791
imp 792 10
= 297 358
imp 794 10
all 795
imp 796 10
+ 363 190
= 14 798
imp 799 10
all 800
imp 801 10
imp 802 10
imp 797 803
imp 804 10
imp 805 10
imp 355 806
imp 807 10
imp 808 10
imp 100 809
imp 810 10
imp 811 10
all 812
imp 813 10
imp 814 10
all 815
imp 816 10
= 25 164
imp 818 10
all 819
imp 820 10
imp 821 120
all 822
all 823
* 272 6
s 825
= 189 826
imp 827 10
all 828
imp 829 10
* 2 826
+ 831 4
= 14 832
imp 833 10
all 834
imp 835 10
imp 836 10
imp 830 837
imp 838 10
imp 839 10
imp 824 840
imp 841 10
imp 842 10
imp 100 843
imp 844 10
imp 845 10
all 846
imp 847 10
imp 848 10
all 849
imp 850 10
+ 141 164
= 25 852
imp 853 10
all 854
imp 855 10
imp 856 120
all 857
all 858
+ 40 33
s 860
* 861 6
s 862
= 3 863
imp 864 10
all 865
imp 866 10
* 2 863
+ 868 0
= 14 869
imp 870 10
all 871
imp 872 10
imp 873 10
imp 867 874
imp 875 10
imp 876 10
imp 859 877
imp 878 10
imp 879 10
imp 100 880
imp 881 10
imp 882 10
all 883
imp 884 10
imp 885 10
all 886
imp 887 10
* 0 14
* 889 6
= 890 2
imp 888 891
imp 851 892
imp 817 893
imp 793 894
all 895
all 896
all 897
all 898
all 899
all 900
+ 6 2
= 902 14
imp 903 10
all 904
imp 905 10
+ 356 2
= 907 33
imp 908 10
all 909
imp 910 10
= 190 82
imp 911 912
+ 33 2
= 914 40
imp 915 10
all 916
imp 917 10
+ 141 0
= 919 148
= 25 322
imp 921 10
all 922
imp 923 10
imp 924 120
all 925
all 926
s 339
* 928 6
s 929
= 297 930
imp 931 10
all 932
imp 933 10
* 2 930
+ 935 190
= 14 936
imp 937 10
all 938
imp 939 10
imp 940 10
imp 934 941
imp 942 10
imp 943 10
imp 927 944
imp 945 10
imp 946 10
imp 100 947
imp 948 10
imp 949 10
all 950
imp 951 10
imp 952 10
all 953
imp 954 10
= 25 315
imp 956 10
all 957
imp 958 10
imp 959 120
all 960
all 961
s 332
* 963 6
s 964
= 189 965
imp 966 10
all 967
imp 968 10
* 2 965
+ 970 4
= 14 971
imp 972 10
all 973
imp 974 10
imp 975 10
imp 969 976
imp 977 10
imp 978 10
imp 962 979
imp 980 10
imp 981 10
imp 100 982
imp 983 10
imp 984 10
all 985
imp 986 10
imp 987 10
all 988
imp 989 10
* 473 164
= 991 14
imp 992 10
imp 271 993
imp 994 10
imp 995 10
imp 990 996
imp 997 10
imp 998 10
imp 955 999
imp 1000 10
imp 1001 10
imp 920 1002
imp 1003 10
imp 1004 10
all 1005
imp 1006 10
imp 1007 10
all 1008
imp 1009 10
imp 1010 10
all 1011
imp 1012 10
imp 1013 10
all 1014
imp 1015 10
imp 918 1016
imp 1017 10
imp 913 1018
imp 1019 10
= 25 274
imp 1021 10
all 1022
imp 1023 10
imp 1024 120
all 1025
all 1026
s 141
* 1028 6
s 1029
= 273 1030
imp 1031 10
all 1032
imp 1033 10
* 2 1030
+ 1035 33
= 14 1036
imp 1037 10
all 1038
imp 1039 10
imp 1040 10
imp 1034 1041
imp 1042 10
imp 1043 10
imp 1027 1044
imp 1045 10
imp 1046 10
imp 100 1047
imp 1048 10
imp 1049 10
all 1050
imp 1051 10
imp 1052 10
all 1053
imp 1054 10
= 279 620
imp 1056 10
all 1057
imp 1058 10
+ 625 26
= 14 1060
imp 1061 10
all 1062
imp 1063 10
imp 1064 10
imp 1059 1065
imp 1066 10
imp 1067 10
imp 617 1068
imp 1069 10
imp 1070 10
imp 100 1071
imp 1072 10
imp 1073 10
all 1074
imp 1075 10
imp 1076 10
all 1077
imp 1078 10
+ 26 14
= 1080 33
imp 918 1081
+ 40 2
= 1083 33
imp 1084 10
all 1085
imp 1086 10
= 14 82
imp 1087 1088
imp 1089 10
imp 1082 1090
imp 1091 10
= 25 33
imp 1093 10
all 1094
imp 1095 10
imp 1096 120
all 1097
all 1098
* 191 6
s 1100
= 189 1101
imp 1102 10
all 1103
imp 1104 10
* 2 1101
+ 1106 4
= 14 1107
imp 1108 10
all 1109
imp 1110 10
imp 1111 10
imp 1105 1112
imp 1113 10
imp 1114 10
imp 1099 1115
imp 1116 10
imp 1117 10
imp 100 1118
imp 1119 10
imp 1120 10
all 1121
imp 1122 10
imp 1123 10
all 1124
imp 1125 10
* 0 6
= 1127 82
imp 1128 391
* 4 14
= 140 1130
imp 1131 10
all 1132
imp 1133 10
* 190 0
= 32 1135
imp 1136 10
all 1137
imp 1138 10
* 1130 6
+ 1140 2
= 1141 190
imp 1142 10
imp 1139 1143
imp 1144 10
imp 1145 10
all 1146
imp 1147 10
imp 1134 1148
imp 1149 10
imp 1129 1150
imp 1151 10
= 190 2
imp 1152 1153
imp 1126 1154
imp 1092 1155
imp 1079 1156
imp 1055 1157
imp 1020 1158
all 1159
all 1160
all 1161
all 1162
all 1163
all 1164
imp 906 1165
all 1166
all 1167
imp 1168 10
imp 901 1169
imp 1170 10
imp 1171 10
imp 674 1172
imp 1173 10
imp 1174 10
imp 598 1175
imp 1176 10
imp 1177 10
imp 139 1178
imp 1179 10
imp 1180 10
imp 81 1181
imp 1182 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 168 5
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
* 168 705
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 543
imp 526 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 379 658
imp 812 89
all 813
imp 814 89
imp 815 89
imp 656 816
imp 817 89
imp 818 543
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 698 772
all 829
all 830
imp 694 89
imp 831 832
imp 833 89
imp 834 89
imp 748 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 527
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 772
all 849
all 850
* 576 112
s 852
+ 853 1
s 576
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 748 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 680 735
imp 890 89
all 891
imp 892 89
+ 740 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 775 902
imp 903 89
imp 904 89
imp 748 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 0 0
imp 186 917
+ 127 112
= 919 379
v n10
= 169 921
imp 922 89
all 923
imp 924 89
imp 925 772
all 926
all 927
+ 578 1
s 705
* 930 5
s 931
= 929 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 379
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
imp 945 89
imp 928 946
imp 947 89
imp 948 89
imp 748 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 954 89
all 955
imp 956 89
= 169 794
imp 958 89
all 959
imp 960 89
imp 961 772
all 962
all 963
s 534
* 965 5
s 966
= 577 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 127
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 964 981
imp 982 89
imp 983 89
imp 748 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 705
imp 993 89
all 994
imp 995 89
imp 996 772
all 997
all 998
* 844 5
s 1000
= 680 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
imp 1014 89
imp 999 1015
imp 1016 89
imp 1017 89
imp 748 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
* 59 0
= 1027 17
imp 1028 89
imp 1026 1029
imp 1030 89
imp 1031 89
imp 992 1032
imp 1033 89
imp 1034 89
imp 957 1035
imp 1036 89
imp 1037 89
imp 920 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 204 1052
imp 1053 89
imp 918 1054
imp 1055 89
imp 186 1056
all 1057
all 1058
+ 379 112
= 1060 527
v n11
= 169 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 772
all 1067
all 1068
s 794
* 1070 5
s 1071
= 929 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 379
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1085 89
imp 1069 1086
imp 1087 89
imp 1088 89
imp 748 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
= 577 932
imp 1098 89
all 1099
imp 1100 89
+ 937 127
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 928 1110
imp 1111 89
imp 1112 89
imp 748 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
* 59 127
= 1122 17
+ 965 1
= 1124 527
imp 1125 89
all 1126
imp 1127 89
= 127 0
imp 1128 1129
+ 527 1
= 1131 534
imp 1132 89
all 1133
imp 1134 89
+ 794 112
= 1136 921
v n15
= 169 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 772
all 1143
all 1144
v n13
s 1146
* 1147 5
s 1148
= 929 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 379
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1145 1163
imp 1164 89
imp 1165 89
imp 748 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
v n14
= 169 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 772
all 1180
all 1181
v n12
s 1183
* 1184 5
s 1185
= 577 1186
imp 1187 89
all 1188
imp 1189 89
* 1 1186
+ 1191 127
= 17 1192
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1190 1197
imp 1198 89
imp 1199 89
imp 1182 1200
imp 1201 89
imp 1202 89
imp 748 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
* 59 705
= 1212 17
imp 1213 89
imp 1026 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
imp 1219 89
imp 1174 1220
imp 1221 89
imp 1222 89
imp 1137 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1135 1237
imp 1238 89
imp 1130 1239
imp 1240 89
imp 1123 1241
imp 1026 1242
imp 1121 1243
imp 1097 1244
imp 1061 1245
all 1246
all 1247
all 1248
all 1249
all 1250
all 1251
all 1252
= 7 0
imp 1254 89
all 1255
imp 1256 89
= 51 0
imp 1257 1258
+ 0 112
= 1260 127
= 929 967
imp 1262 89
all 1263
imp 1264 89
+ 972 379
= 17 1266
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 1265 1271
imp 1272 89
imp 1273 89
imp 964 1274
imp 1275 89
imp 1276 89
imp 748 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
= 577 735
imp 1286 89
all 1287
imp 1288 89
+ 740 127
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 1297 89
imp 775 1298
imp 1299 89
imp 1300 89
imp 748 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
* 59 51
= 1310 17
imp 1311 89
imp 1026 1312
imp 1313 89
imp 1314 89
imp 1309 1315
imp 1316 89
imp 1317 89
imp 1285 1318
imp 1319 89
imp 1320 89
imp 1261 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 97 1335
imp 1336 89
imp 1259 1337
imp 1338 89
all 1339
imp 186 89
imp 1341 204
all 1342
all 1343
= 680 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 748 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 534
imp 1369 89
all 1370
imp 1371 89
imp 1372 772
all 1373
all 1374
* 578 5
s 1376
= 680 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 748 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 577 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 748 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 1026 1123
imp 1121 1443
imp 1097 1444
imp 1061 1445
imp 1241 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 298 17
= 1455 127
= 929 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 379
imp 1463 89
all 1464
imp 1465 89
+ 534 112
= 1467 705
= 169 1146
imp 1469 89
all 1470
imp 1471 89
imp 1472 772
all 1473
all 1474
s 1062
* 1476 5
s 1477
= 929 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 379
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 748 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1183
imp 1504 89
all 1505
imp 1506 89
imp 1507 772
all 1508
all 1509
s 921
* 1511 5
s 1512
= 577 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 748 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 379
= 1539 17
imp 1540 89
imp 1026 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 929 576
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 577 379
imp 1574 89
all 1575
imp 1576 89
+ 965 112
= 1578 705
= 169 1184
imp 1580 89
all 1581
imp 1582 89
imp 1583 772
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 577 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 748 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1123 89
imp 1026 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 578
+ 1643 1
= 1644 576
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 930
= 169 1147
imp 1651 89
all 1652
imp 1653 89
imp 1654 772
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 929 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 379
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 748 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 379 127
* 59 1686
= 1687 17
imp 1688 89
imp 1026 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 582 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 244
all 1725
all 1726
= 680 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1121 1618
imp 1733 89
imp 1734 89
imp 1097 1735
imp 1736 89
imp 1737 89
imp 1061 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 390 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 577 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 527 112
= 1771 534
= 929 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 379
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 748 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 577 1072
imp 1797 89
all 1798
imp 1799 89
+ 1077 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1069 1809
imp 1810 89
imp 1811 89
imp 748 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1258
= 919 127
imp 992 1315
imp 1878 89
imp 1879 89
imp 1285 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 577 298
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 680 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 534
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 772
all 1918
all 1919
s 1070
* 1921 5
s 1922
= 577 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 748 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 298
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 680 576
imp 1979 89
all 1980
imp 1981 89
= 1912 965
= 929 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 379
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 748 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
+ 527 379
s 2043
+ 2044 1
= 2045 379
imp 2046 89
all 2047
imp 2048 89
= 112 0
imp 2049 2050
+ 379 1
= 2052 2043
imp 2053 89
all 2054
imp 2055 89
+ 705 112
+ 794 705
= 2057 2058
+ 1175 1146
= 169 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 772
all 2065
all 2066
+ 1183 1062
s 2068
* 2069 5
s 2070
= 929 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 379
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
imp 2084 89
imp 2067 2085
imp 2086 89
imp 2087 89
imp 748 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
= 577 1478
imp 2097 89
all 2098
imp 2099 89
+ 1483 127
= 17 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 2108 89
imp 1475 2109
imp 2110 89
imp 2111 89
imp 748 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
* 59 534
= 2121 17
imp 2122 89
imp 1026 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 2128 89
imp 2096 2129
imp 2130 89
imp 2131 89
imp 2059 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2056 2146
imp 2147 89
imp 2051 2148
imp 2149 89
+ 921 794
= 169 2151
imp 2152 89
all 2153
imp 2154 89
imp 2155 772
all 2156
all 2157
+ 705 534
s 2159
* 2160 5
s 2161
= 680 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 112
= 17 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
imp 2175 89
imp 2158 2176
imp 2177 89
imp 2178 89
imp 748 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
* 363 5
= 2188 1
imp 2187 2189
imp 992 2190
imp 957 2191
imp 2150 2192
all 2193
all 2194
all 2195
all 2196
all 2197
all 2198
* 51 921
s 2200
= 231 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 0
= 1062 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
* 51 705
s 2215
= 733 2216
imp 2217 89
all 2218
imp 2219 89
* 1 2216
+ 2221 51
= 794 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2220 2227
imp 2228 89
* 51 527
s 2230
= 733 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 51
= 534 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
* 578 921
s 2245
= 577 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 127
= 1062 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
* 578 705
s 2260
= 680 2261
imp 2262 89
all 2263
imp 2264 89
* 1 2261
+ 2266 112
= 794 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2265 2272
imp 2273 89
* 578 527
s 2275
= 169 2276
imp 2277 89
all 2278
imp 2279 89
* 1 2276
+ 2281 17
= 534 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2280 2287
imp 2288 89
= 1124 1183
imp 2290 89
all 2291
imp 2292 89
+ 844 1
v n19
* 965 2295
s 2296
= 2294 2297
imp 2298 89
all 2299
imp 2300 89
v n20
* 1 2297
+ 2303 527
= 2302 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2301 2309
imp 2310 89
v n17
* 965 2312
s 2313
= 929 2314
imp 2315 89
all 2316
imp 2317 89
v n18
* 1 2314
+ 2320 379
= 2319 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2318 2326
imp 2327 89
* 965 1138
s 2329
= 577 2330
imp 2331 89
all 2332
imp 2333 89
v n16
* 1 2330
+ 2336 127
= 2335 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2334 2342
imp 2343 89
* 965 1146
s 2345
= 680 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 112
= 1175 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
+ 379 527
s 2360
+ 2361 1
= 2362 527
imp 2363 89
all 2364
imp 2365 89
imp 2366 191
= 1131 2360
imp 2368 89
all 2369
imp 2370 89
+ 705 794
= 1136 2372
+ 1146 1175
= 169 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 772
all 2379
all 2380
+ 1062 1183
s 2382
* 2383 5
s 2384
= 929 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 379
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2381 2399
imp 2400 89
imp 2401 89
imp 748 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 1211 1618
imp 2411 89
imp 2412 89
imp 2410 2413
imp 2414 89
imp 2415 89
imp 2373 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2371 2430
imp 2431 89
imp 2367 2432
imp 2433 89
s 965
* 2435 2312
s 2436
= 2362 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 2360
= 2319 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
* 17 127
s 2451
+ 2452 1
* 2435 1138
s 2454
= 2453 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 2451
= 2335 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
* 5 112
s 2469
+ 2470 1
* 2435 1146
s 2472
= 2471 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 2469
= 1175 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2486 89
imp 2468 2487
imp 2488 89
imp 2489 89
imp 2450 2490
imp 2491 89
imp 2434 2492
imp 1121 2493
imp 2359 2494
imp 2344 2495
imp 2328 2496
imp 2311 2497
imp 2293 2498
all 2499
all 2500
all 2501
all 2502
all 2503
all 2504
all 2505
= 69 1
imp 2506 2507
imp 1026 2508
imp 2289 2509
imp 2274 2510
imp 2259 2511
imp 2244 2512
imp 2229 2513
imp 2214 2514
all 2515
all 2516
all 2517
all 2518
all 2519
all 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
= 680 379
imp 2529 89
all 2530
imp 2531 89
* 127 112
+ 2533 17
= 2534 379
imp 2535 89
imp 2532 2536
imp 2537 89
= 7 379
imp 2539 89
all 2540
imp 2541 89
* 127 5
+ 2543 1
= 2544 379
imp 2545 89
imp 2542 2546
imp 2547 89
= 112 5
= 17 1
imp 2550 89
imp 2549 2551
imp 2552 89
imp 2548 2553
imp 2538 2554
all 2555
all 2556
all 2557
all 2558
all 2559
all 2560
= 17 0
imp 2562 1461
= 7 127
imp 2564 89
all 2565
imp 2566 89
+ 363 1
= 2568 127
imp 2569 89
imp 2567 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 508 2575
imp 2576 89
imp 2563 2577
imp 2578 89
imp 2562 191
+ 148 1
= 2581 127
imp 2582 89
imp 2567 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 508 2588
imp 2589 89
imp 2580 2590
imp 2591 89
imp 2592 104
imp 2579 2593
all 2594
all 2595
all 2596
all 2597
+ 69 1
= 2599 112
imp 2600 89
imp 438 2601
imp 2602 89
imp 2603 2579
all 2604
all 2605
all 2606
all 2607
= 231 2533
imp 2609 89
all 2610
imp 2611 89
= 2188 127
= 363 0
imp 2614 191
* 379 127
= 7 2616
imp 2617 89
all 2618
imp 2619 89
* 2533 5
+ 2621 1
= 2622 379
imp 2623 89
imp 2620 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2612 2629
imp 2630 89
imp 2615 2631
imp 2632 89
imp 2633 104
imp 2613 2634
imp 2612 2635
all 2636
all 2637
all 2638
all 2639
all 2640
+ 930 1
= 2642 534
imp 2643 89
all 2644
imp 2645 89
= 379 0
imp 2646 2647
+ 534 1
= 2649 705
imp 2650 89
all 2651
imp 2652 89
+ 921 112
= 2654 1062
= 169 2335
imp 2656 89
all 2657
imp 2658 89
imp 2659 772
all 2660
all 2661
s 1175
* 2663 5
s 2664
= 929 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 379
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 748 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
= 577 1149
imp 2691 89
all 2692
imp 2693 89
+ 1154 127
= 17 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2694 2700
imp 2701 89
imp 2702 89
imp 1145 2703
imp 2704 89
imp 2705 89
imp 748 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
* 59 794
= 2715 17
imp 2716 89
imp 1026 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
imp 2690 2723
imp 2724 89
imp 2725 89
imp 2655 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2653 2740
imp 2741 89
imp 2648 2742
imp 2743 89
= 1124 1513
imp 2745 89
all 2746
imp 2747 89
+ 1518 534
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
imp 2756 89
imp 1510 2757
imp 2758 89
imp 2759 89
imp 748 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
= 2294 1072
imp 2769 89
all 2770
imp 2771 89
+ 1077 527
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
imp 2780 89
imp 1069 2781
imp 2782 89
imp 2783 89
imp 748 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
+ 527 17
= 2793 534
imp 2653 2794
+ 705 1
= 2796 534
imp 2797 89
all 2798
imp 2799 89
imp 2800 2562
imp 2801 89
imp 2795 2802
imp 2803 89
= 148 0
imp 2805 191
= 231 146
imp 2807 89
all 2808
imp 2809 89
* 379 112
= 7 2811
imp 2812 89
all 2813
imp 2814 89
* 146 5
+ 2816 1
= 2817 379
imp 2818 89
imp 2815 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2810 2824
imp 2825 89
imp 2806 2826
imp 2827 89
= 379 1
imp 2828 2829
imp 1437 2830
imp 2804 2831
imp 2792 2832
imp 2768 2833
imp 2744 2834
all 2835
all 2836
all 2837
all 2838
all 2839
all 2840
imp 204 2841
all 2842
all 2843
imp 2844 89
imp 2199 2845
imp 2846 89
imp 2847 89
imp 2042 2848
imp 2849 89
imp 2850 89
imp 2528 2851
imp 2852 89
imp 2853 89
imp 889 2854
imp 2855 89
hyp
mp 731 2857 2857
mp 889 2857 2857
mp 2528 2857 2857
mp 2042 2857 2857
mp 2199 2857 2857
mp 2844 2862 2857
intro 2863
mp 2847 2861 2864
intro 2865
mp 2850 2860 2866
intro 2867
mp 2853 2859 2868
intro 2869
mp 2856 2858 2870
intro 2871
intro 2872
* 148 379
= 2874 127
= 231 2811
imp 2876 89
all 2877
imp 2878 89
* 146 527
= 2880 379
= 146 0
imp 2882 191
* 527 127
= 7 2884
imp 2885 89
all 2886
imp 2887 89
* 2811 5
+ 2889 1
= 2890 527
imp 2891 89
imp 2888 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2879 2897
imp 2898 89
imp 2883 2899
imp 2900 89
= 527 1
imp 2901 2902
imp 2881 2903
imp 2879 2904
= 231 2884
imp 2906 89
all 2907
imp 2908 89
= 2889 527
= 2811 0
imp 2911 191
* 534 379
= 7 2913
imp 2914 89
all 2915
imp 2916 89
* 2884 5
+ 2918 1
= 2919 534
imp 2920 89
imp 2917 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2909 2926
imp 2927 89
imp 2912 2928
imp 2929 89
imp 2930 104
imp 2910 2931
imp 2909 2932
all 2933
* 534 112
= 231 2935
imp 2936 89
all 2937
imp 2938 89
* 527 17
* 2940 5
= 2941 534
= 2940 0
imp 2943 191
* 705 127
= 7 2945
imp 2946 89
all 2947
imp 2948 89
* 2935 5
+ 2950 1
= 2951 705
imp 2952 89
imp 2949 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2939 2958
imp 2959 89
imp 2944 2960
imp 2961 89
imp 2962 104
imp 2942 2963
imp 2939 2964
all 2965
all 2966
= 2188 705
= 2622 794
imp 2969 89
imp 2620 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2612 2975
imp 2976 89
imp 2615 2977
imp 2978 89
imp 2979 104
imp 2968 2980
imp 2612 2981
all 2982
all 2983
all 2984
spec 2640 127 2857
spec 2985 112 2986
spec 2967 5 2987
spec 2934 379 2988
spec 2905 1 2989
= 231 379
imp 2991 89
all 2992
imp 2993 89
* 379 5
= 231 2995
imp 2996 89
all 2997
imp 2998 89
imp 244 2999
imp 2994 3000
spec 251 112 2857
spec 3001 5 3002
= 680 1513
imp 3004 89
all 3005
imp 3006 89
+ 1518 112
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 3015 89
imp 1510 3016
imp 3017 89
imp 3018 89
imp 748 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 244
spec 1726 527 2857
spec 3028 112 3029
mp 2792 3030 2857
mp 374 3003 3031
imp 1026 244
spec 1726 17 2857
spec 3033 5 3034
mp 1437 3035 2857
mp 240 3032 3036
mp 2810 2990 3037
+ 1070 1
= 3039 705
imp 3040 89
all 3041
imp 3042 89
= 527 0
imp 3043 3044
= 2796 794
imp 3046 89
all 3047
imp 3048 89
+ 1062 112
= 3050 1183
= 169 2312
imp 3052 89
all 3053
imp 3054 89
imp 3055 772
all 3056
all 3057
s 1138
* 3059 5
s 3060
= 929 3061
imp 3062 89
all 3063
imp 3064 89
* 1 3061
+ 3066 379
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3065 3072
imp 3073 89
imp 3074 89
imp 3058 3075
imp 3076 89
imp 3077 89
imp 748 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
= 577 2665
imp 3087 89
all 3088
imp 3089 89
+ 2670 127
= 17 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3090 3096
imp 3097 89
imp 3098 89
imp 2662 3099
imp 3100 89
imp 3101 89
imp 748 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
* 59 921
= 3111 17
imp 3112 89
imp 1026 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 3086 3119
imp 3120 89
imp 3121 89
imp 3051 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3049 3136
imp 3137 89
imp 3045 3138
imp 3139 89
= 2642 1478
imp 3141 89
all 3142
imp 3143 89
+ 1483 705
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 89
imp 1475 3153
imp 3154 89
imp 3155 89
imp 748 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
* 127 1
* 3165 527
= 3166 379
imp 1026 3167
imp 2768 3168
imp 3164 3169
imp 1468 3170
imp 3140 3171
+ 1511 1
= 3173 794
imp 3174 89
all 3175
imp 3176 89
= 534 0
imp 3177 3178
+ 794 1
= 3180 921
imp 3181 89
all 3182
imp 3183 89
+ 1183 112
= 3185 1146
= 169 2319
imp 3187 89
all 3188
imp 3189 89
imp 3190 772
all 3191
all 3192
s 2335
* 3194 5
s 3195
= 929 3196
imp 3197 89
all 3198
imp 3199 89
* 1 3196
+ 3201 379
= 17 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
imp 3200 3207
imp 3208 89
imp 3209 89
imp 3193 3210
imp 3211 89
imp 3212 89
imp 748 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
= 577 3061
imp 3222 89
all 3223
imp 3224 89
+ 3066 127
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 3233 89
imp 3058 3234
imp 3235 89
imp 3236 89
imp 748 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
* 59 1062
= 3246 17
imp 3247 89
imp 1026 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 89
imp 3221 3254
imp 3255 89
imp 3256 89
imp 3186 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3184 3271
imp 3272 89
imp 3179 3273
imp 3274 89
+ 705 127
= 3276 794
= 3039 1186
imp 3278 89
all 3279
imp 3280 89
+ 1191 794
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3281 3287
imp 3288 89
imp 3289 89
imp 1182 3290
imp 3291 89
imp 3292 89
imp 748 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
= 680 967
imp 3302 89
all 3303
imp 3304 89
+ 972 112
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 3313 89
imp 964 3314
imp 3315 89
imp 3316 89
imp 748 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
= 2121 527
imp 3325 3326
imp 2120 3327
imp 3301 3328
imp 3277 3329
imp 3275 3330
all 3331
+ 1476 1
= 3333 921
imp 3334 89
all 3335
imp 3336 89
= 705 0
imp 3337 3338
+ 921 1
= 3340 1062
imp 3341 89
all 3342
imp 3343 89
+ 1146 112
= 3345 1175
= 169 2295
imp 3347 89
all 3348
imp 3349 89
imp 3350 772
all 3351
all 3352
s 2312
* 3354 5
s 3355
= 929 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 379
= 17 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
imp 3369 89
imp 3353 3370
imp 3371 89
imp 3372 89
imp 748 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
= 577 3196
imp 3382 89
all 3383
imp 3384 89
+ 3201 127
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 3193 3394
imp 3395 89
imp 3396 89
imp 748 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
* 59 1183
= 3406 17
imp 3407 89
imp 1026 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
imp 3381 3414
imp 3415 89
imp 3416 89
imp 3346 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3344 3431
imp 3432 89
imp 3339 3433
imp 3434 89
+ 794 379
= 3436 921
= 680 932
imp 3438 89
all 3439
imp 3440 89
+ 937 112
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 928 3450
imp 3451 89
imp 3452 89
imp 748 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 1213
imp 1211 3462
imp 1174 3463
imp 3437 3464
imp 3435 3465
all 3466
all 3467
+ 1184 1
= 3469 1062
imp 3470 89
all 3471
imp 3472 89
= 794 0
imp 3473 3474
+ 1062 1
= 3476 1183
imp 3477 89
all 3478
imp 3479 89
+ 1175 112
= 3481 1138
= 169 2302
imp 3483 89
all 3484
imp 3485 89
imp 3486 772
all 3487
all 3488
s 2319
* 3490 5
s 3491
= 929 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 379
= 17 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 89
imp 3489 3506
imp 3507 89
imp 3508 89
imp 748 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
= 577 3356
imp 3518 89
all 3519
imp 3520 89
+ 3361 127
= 17 3522
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 3521 3527
imp 3528 89
imp 3529 89
imp 3353 3530
imp 3531 89
imp 3532 89
imp 748 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
* 59 1146
= 3542 17
imp 3543 89
imp 1026 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 89
imp 3517 3550
imp 3551 89
imp 3552 89
imp 3482 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3480 3567
imp 3568 89
imp 3475 3569
imp 3570 89
imp 1026 2716
imp 2714 3572
imp 2690 3573
imp 2655 3574
imp 3571 3575
all 3576
all 3577
all 3578
+ 1147 1
= 3580 1183
imp 3581 89
all 3582
imp 3583 89
imp 3584 1129
+ 1183 1
= 3586 1146
imp 3587 89
all 3588
imp 3589 89
+ 1138 112
= 3591 2335
v n21
= 169 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 772
all 3598
all 3599
s 2295
* 3601 5
s 3602
= 929 3603
imp 3604 89
all 3605
imp 3606 89
* 1 3603
+ 3608 379
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3607 3614
imp 3615 89
imp 3616 89
imp 3600 3617
imp 3618 89
imp 3619 89
imp 748 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
= 577 3492
imp 3629 89
all 3630
imp 3631 89
+ 3497 127
= 17 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3632 3638
imp 3639 89
imp 3640 89
imp 3489 3641
imp 3642 89
imp 3643 89
imp 748 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 1217
imp 3653 89
imp 3654 89
imp 3628 3655
imp 3656 89
imp 3657 89
imp 3592 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3590 3672
imp 3673 89
imp 3585 3674
imp 3675 89
imp 3110 1443
imp 3086 3677
imp 3051 3678
imp 3676 3679
all 3680
all 3681
all 3682
all 3683
+ 2663 1
= 3685 527
imp 3686 89
all 3687
imp 3688 89
imp 3689 1129
= 1131 1175
imp 3691 89
all 3692
imp 3693 89
= 1136 2312
v n22
= 169 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 772
all 3701
all 3702
s 2302
* 3704 5
s 3705
= 929 3706
imp 3707 89
all 3708
imp 3709 89
* 1 3706
+ 3711 379
= 17 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3710 3717
imp 3718 89
imp 3719 89
imp 3703 3720
imp 3721 89
imp 3722 89
imp 748 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 1220
imp 3732 89
imp 3733 89
imp 3695 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3694 3748
imp 3749 89
imp 3690 3750
imp 3751 89
= 1060 1146
imp 3221 1444
imp 3753 3754
imp 3752 3755
all 3756
all 3757
all 3758
all 3759
all 3760
spec 1453 534 2857
spec 3761 527 3762
spec 3684 379 3763
spec 3579 17 3764
spec 3468 127 3765
spec 3332 112 3766
spec 3172 5 3767
mp 2744 3768 2857
mp 2795 2857 2857
intro 3770
intro 3771
mp 2803 2857 3772
intro 3773
dne 3774
mp 2653 3775 2857
mp 2794 3769 3776
mp 2768 3777 2857
mp 2792 3778 2857
mp 1437 3779 2857
mp 2875 3038 3780
mp 2828 3781 2857
intro 3782
intro 3783
intro 3784
intro 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
gen 3791
gen 3792
gen 3793
intro 3794
gen 3795
gen 3796
mp 2844 2873 3797
intro 3798
imp 2614 1461
* 2533 17
+ 3801 1
= 3802 379
imp 3803 89
imp 2620 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 2612 3809
imp 3810 89
imp 3800 3811
imp 3812 89
= 2533 0
imp 3814 2562
= 231 2616
imp 3816 89
all 3817
imp 3818 89
* 527 379
= 7 3820
imp 3821 89
all 3822
imp 3823 89
* 2616 112
+ 3825 1
= 3826 527
imp 3827 89
imp 3824 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3819 3833
imp 3834 89
imp 3815 3835
imp 3836 89
imp 3814 191
* 2616 5
+ 3839 1
= 3840 527
imp 3841 89
imp 3824 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3819 3847
imp 3848 89
imp 3838 3849
imp 3850 89
imp 3851 2550
imp 3837 3852
= 2616 0
imp 3854 1461
= 231 3820
imp 3856 89
all 3857
imp 3858 89
* 534 527
= 7 3860
imp 3861 89
all 3862
imp 3863 89
* 3820 17
+ 3865 1
= 3866 534
imp 3867 89
imp 3864 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3859 3873
imp 3874 89
imp 3855 3875
imp 3876 89
imp 3854 191
* 3820 5
+ 3879 1
= 3880 534
imp 3881 89
imp 3864 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3859 3887
imp 3888 89
imp 3878 3889
imp 3890 89
imp 3891 104
imp 3877 3892
all 3893
= 2568 705
imp 3895 89
imp 2567 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 508 3901
imp 3902 89
imp 2563 3903
imp 3904 89
= 2581 705
imp 3906 89
imp 2567 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 508 3912
imp 3913 89
imp 2580 3914
imp 3915 89
imp 3916 104
imp 3905 3917
all 3918
all 3919
spec 2597 127 2857
spec 3920 363 3921
spec 3894 5 3922
spec 3853 1 3923
+ 2188 0
= 3925 127
imp 3926 89
imp 2612 3927
imp 3928 89
imp 3806 3837
imp 3844 3877
all 3931
= 2599 534
imp 3933 89
imp 438 3934
imp 3935 89
imp 3936 3905
all 3937
all 3938
spec 2607 127 2857
spec 3939 363 3940
spec 3932 5 3941
spec 3930 0 3942
mp 2612 2857 2857
+ 3801 0
= 3945 1
* 17 112
* 5 3947
= 1 3801
= 3801 1
* 3947 5
* 112 127
* 3952 17
= 3953 1
* 17 2469
* 112 2451
= 3956 1
* 5 17
* 3958 112
* 3947 1
* 17 253
= 3960 3961
* 148 1
* 112 59
= 3963 3964
all 3965
spec 86 5 2857
spec 3966 17 3967
spec 3962 112 3968
* 69 112
* 363 127
* 1 127
= 3971 3972
* 1 112
= 253 3974
spec 66 17 2857
spec 3975 5 3976
refl 3970
law 3978
subst 3973 69 3958 3977 3979
= 1 3971
* 363 1
* 112 70
= 3982 3983
* 2543 1
* 127 59
= 3985 3986
all 3987
spec 86 17 2857
spec 3988 5 3989
spec 3984 112 3990
subst 3981 3970 3955 3991 3979
subst 3957 3970 3959 3980 3992
subst 3957 3959 3948 3969 3993
* 17 148
* 112 146
= 3996 253
= 3165 3972
spec 66 112 2857
spec 3998 5 3999
refl 3995
law 4001
subst 3997 148 2469 4000 4002
* 3952 1
* 112 3165
= 4004 4005
spec 3988 112 3989
spec 4006 5 4007
subst 3954 3995 3955 4003 4008
subst 3954 3955 3948 3994 4009
* 1 17
= 3801 4011
spec 3998 17 3999
refl 2188
law 4014
subst 4012 363 3947 4013 4015
subst 3950 3951 3948 4010 4016
subst 3949 2188 3948 4017 4015
+ 3948 0
add0 3948
law 4020
+ 1 0
= 3945 4022
refl 3925
law 4024
subst 4023 2188 3948 4017 4025
subst 3946 4019 3948 4021 4026
subst 3946 3948 2188 4018 4027
subst 3946 2188 127 2857 4028
mp 3926 3944 4029
intro 4030
mp 3929 3943 4031
mp 3813 3924 4032
mp 2633 4033 2857
intro 4034
intro 4035
intro 4036
gen 4037
gen 4038
gen 4039
gen 4040
gen 4041
mp 2641 3799 4042
intro 4043
= 0 17
= 0 1
imp 4046 89
imp 244 4047
spec 189 0 2857
spec 4048 17 4049
= 231 168
imp 4051 89
all 4052
imp 4053 89
imp 186 244
imp 4054 4055
imp 108 244
imp 240 4057
all 4058
spec 125 51 2857
spec 4059 193 4060
spec 4056 17 4061
imp 97 235
spec 175 0 2857
spec 4063 1 4064
spec 97 1 2857
mp 97 4065 4066
mp 235 4062 4067
mp 438 2857 2857
intro 4069
intro 4070
mp 2602 2857 4071
intro 4072
dne 4073
mp 438 4068 4074
mp 508 4050 4075
= 1 112
refl 17
law 4078
subst 4077 17 0 2857 4079
mp 4045 4076 4080
intro 4081
dne 4082
intro 4083
mp 2563 2857 4084
spec 2573 1 2857
mp 2603 4086 2857
intro 4087
intro 4088
mp 2576 4085 4089
intro 4090
intro 4091
gen 4092
gen 4093
gen 4094
gen 4095
mp 2608 4044 4096
intro 4097
imp 2562 89
mp 2576 2857 2857
intro 4100
intro 4101
mp 2578 2857 4102
intro 4103
dne 4104
imp 4045 89
= 2 112
imp 4107 89
all 4108
imp 4109 89
imp 4047 244
imp 97 4111
spec 210 0 2857
spec 4112 17 4113
spec 97 17 2857
mp 4110 4114 4115
refl 0
law 4117
subst 191 0 17 2857 4118
mp 2562 2857 4119
intro 4120
mp 4106 4116 4121
mp 508 4105 4122
= 147 379
imp 4124 89
imp 2542 4125
imp 4126 89
imp 4127 89
all 4128
imp 2050 1461
imp 4129 89
imp 374 4131
imp 4132 89
imp 4130 4133
mp 4132 2857 2857
intro 4135
intro 4136
mp 4134 2857 4137
intro 4138
dne 4139
= 0 112
imp 4141 89
= 2 127
imp 4143 89
all 4144
imp 4145 89
spec 4112 112 4113
spec 97 112 2857
mp 4146 4147 4148
subst 191 0 112 2857 4118
mp 2050 2857 4150
intro 4151
mp 4142 4149 4152
mp 374 4140 4153
= 112 17
imp 4155 187
+ 2533 5
= 4157 379
imp 4158 89
imp 526 4159
imp 4160 89
= 680 527
imp 4162 89
all 4163
imp 4164 89
+ 2616 17
= 4166 527
imp 4167 89
imp 4165 4168
imp 4169 89
= 7 527
imp 4171 89
all 4172
imp 4173 89
+ 2811 1
= 4175 527
imp 4176 89
imp 4174 4177
imp 4178 89
= 127 112
imp 4180 2551
imp 4181 89
imp 4179 4182
imp 4170 4183
= 577 534
imp 4185 89
all 4186
imp 4187 89
+ 3820 112
= 4189 534
imp 4190 89
imp 4188 4191
imp 4192 89
= 7 534
imp 4194 89
all 4195
imp 4196 89
* 527 5
+ 4198 1
= 4199 534
imp 4200 89
imp 4197 4201
imp 4202 89
= 379 5
= 112 1
imp 4205 89
imp 4204 4206
imp 4207 89
imp 4203 4208
imp 4193 4209
all 4210
= 680 705
imp 4212 89
all 4213
imp 4214 89
+ 3860 17
= 4216 705
imp 4217 89
imp 4215 4218
imp 4219 89
= 7 705
imp 4221 89
all 4222
imp 4223 89
* 534 5
+ 4225 1
= 4226 705
imp 4227 89
imp 4224 4228
imp 4229 89
= 527 5
imp 4231 2551
imp 4232 89
imp 4230 4233
imp 4220 4234
all 4235
all 4236
= 680 794
imp 4238 89
all 4239
imp 4240 89
* 705 112
+ 4242 17
= 4243 794
imp 4244 89
imp 4241 4245
imp 4246 89
= 7 794
imp 4248 89
all 4249
imp 4250 89
* 705 5
+ 4252 1
= 4253 794
imp 4254 89
imp 4251 4255
imp 4256 89
imp 4257 2553
imp 4247 4258
all 4259
all 4260
all 4261
= 2534 921
imp 4263 89
imp 2532 4264
imp 4265 89
= 2544 921
imp 4267 89
imp 2542 4268
imp 4269 89
imp 4270 2553
imp 4266 4271
all 4272
all 4273
all 4274
all 4275
spec 2560 379 2857
spec 4276 127 4277
spec 4262 112 4278
spec 4237 5 4279
spec 4211 17 4280
spec 4184 1 4281
mp 4161 4282 2857
mp 4127 4283 2857
mp 4155 2857 2857
intro 4285
intro 4286
mp 4156 4284 4287
intro 4288
dne 4289
intro 4290
mp 4124 2857 2857
intro 4292
intro 4293
mp 4126 2857 4294
intro 4295
dne 4296
mp 4124 4291 4297
intro 4298
mp 2542 2857 2857
intro 4300
intro 4301
mp 4126 2857 4302
intro 4303
dne 4304
mp 2542 4299 4305
intro 4306
mp 4127 4307 2857
mp 4155 2857 4308
intro 4309
gen 4310
mp 4129 4154 4311
intro 4312
dne 4313
intro 4314
mp 2569 2857 2857
intro 4316
intro 4317
mp 2571 2857 4318
intro 4319
dne 4320
mp 2569 4315 4321
intro 4322
mp 2567 2857 2857
intro 4324
intro 4325
mp 2571 2857 4326
intro 4327
dne 4328
mp 2567 4323 4329
intro 4330
mp 2572 4331 2857
mp 37 2857 4332
intro 4333
gen 4334
mp 2574 4123 4335
intro 4336
dne 4337
mp 104 2857 4338
intro 4339
= 1 5
mp 2580 2857 2857
intro 4342
intro 4343
mp 2591 2857 4344
intro 4345
dne 4346
mp 2562 4347 2857
refl 1
law 4349
subst 4341 1 0 4348 4350
mp 2563 2857 2857
intro 4352
intro 4353
mp 2578 2857 4354
intro 4355
dne 4356
mp 2562 4357 2857
subst 2550 0 1 4351 4358
mp 104 2857 4359
intro 4360
mp 4099 4340 4361
intro 4362
dne 4363
intro 4364
intro 4365
gen 4366
gen 4367
gen 4368
gen 4369
mp 2598 4098 4370
intro 4371
= 379 193
imp 4373 89
all 4374
spec 352 127 2857
= 231 298
imp 4377 89
all 4378
imp 4379 89
= 231 576
imp 4381 89
all 4382
imp 4383 89
= 577 5
imp 4385 89
all 4386
imp 4387 89
imp 4388 244
imp 4384 4389
spec 4059 168 4060
spec 4390 127 4391
spec 4063 17 4064
mp 4110 4393 4115
mp 4380 4392 4394
mp 2532 2857 2857
intro 4396
intro 4397
mp 2537 2857 4398
intro 4399
dne 4400
mp 2532 4395 4401
mp 2994 4376 4402
= 127 17
imp 2549 89
imp 4404 4405
imp 4406 89
= 577 6
imp 4408 89
all 4409
imp 4410 89
* 193 127
+ 4412 112
= 4413 527
imp 4414 89
imp 4411 4415
imp 4416 89
* 193 17
+ 4418 5
= 4419 527
imp 4420 89
imp 173 4421
imp 4422 89
= 113 379
imp 4424 89
all 4425
imp 4426 89
= 2052 112
imp 4428 89
all 4429
imp 4430 89
= 1131 5
imp 4432 89
all 4433
imp 4434 89
= 8 527
imp 4436 89
all 4437
imp 4438 89
imp 4439 2829
imp 4435 4440
spec 214 127 2857
spec 4441 17 4442
= 680 168
imp 4444 89
all 4445
imp 4446 89
* 6 112
+ 4448 17
= 4449 534
+ 58 127
= 4451 534
imp 4452 378
imp 4450 4453
imp 4447 4454
+ 753 112
= 4456 705
+ 1403 379
= 4458 705
imp 4459 204
imp 4457 4460
imp 1906 4461
all 4462
* 298 5
+ 4464 127
= 4465 794
= 602 794
imp 4467 204
imp 4466 4468
imp 1572 4469
all 4470
all 4471
= 584 921
= 587 921
imp 4474 204
imp 4473 4475
imp 582 4476
all 4477
all 4478
all 4479
= 584 1062
= 587 1062
imp 4482 204
imp 4481 4483
imp 582 4484
all 4485
all 4486
all 4487
all 4488
spec 596 527 2857
spec 4489 1 4490
spec 4480 5 4491
spec 4472 112 4492
spec 4463 17 4493
spec 4455 127 4494
mp 173 4495 2857
mp 4420 4496 2857
mp 4414 4497 2857
mp 4431 4443 4498
= 929 168
imp 4500 89
all 4501
imp 4502 89
* 6 379
+ 4504 127
= 4505 534
+ 58 17
= 4507 534
imp 4508 4439
imp 4506 4509
imp 4503 4510
= 2294 298
imp 4512 89
all 4513
imp 4514 89
+ 753 379
= 4516 705
+ 1403 112
= 4518 705
imp 4519 204
imp 4517 4520
imp 4515 4521
all 4522
= 1124 576
imp 4524 89
all 4525
imp 4526 89
+ 4464 527
= 4528 794
imp 4529 4468
imp 4527 4530
all 4531
all 4532
spec 4480 112 4491
spec 4533 5 4534
spec 4523 127 4535
spec 4511 17 4536
mp 4411 4537 2857
mp 4414 4538 2857
mp 4420 4539 2857
mp 4427 4499 4540
mp 4404 2857 4541
+ 4412 5
= 4413 4543
+ 1 127
= 4545 42
imp 4546 4404
+ 1 379
= 4548 13
imp 4549 4204
all 4550
spec 46 112 2857
spec 4551 5 4552
spec 4547 4412 4553
= 4505 1
= 534 1
= 4449 4507
= 1 379
refl 127
law 4559
subst 4558 127 17 4541 4560
refl 4419
law 4562
subst 4557 17 127 4561 4563
= 1 4449
subst 4565 4419 527 2857 4563
subst 4556 4419 4543 4564 4566
subst 4555 527 4543 4567 2857
mp 4544 4554 4568
mp 2549 4542 4569
intro 4570
intro 4571
mp 4420 2857 2857
intro 4573
intro 4574
mp 4422 2857 4575
intro 4576
dne 4577
mp 4420 4572 4578
intro 4579
mp 173 2857 2857
intro 4581
intro 4582
mp 4422 2857 4583
intro 4584
dne 4585
mp 173 4580 4586
intro 4587
= 680 5
imp 4589 89
all 4590
imp 4591 89
+ 3974 17
= 4593 534
imp 4594 89
imp 4592 4595
imp 4596 89
subst 4597 379 193 2857 2857
mp 4423 4588 4598
intro 4599
mp 4414 2857 2857
intro 4601
intro 4602
mp 4416 2857 4603
intro 4604
dne 4605
mp 4414 4600 4606
intro 4607
mp 4411 2857 2857
intro 4609
intro 4610
mp 4416 2857 4611
intro 4612
dne 4613
mp 4411 4608 4614
intro 4615
= 929 5
imp 4617 89
all 4618
imp 4619 89
* 1 379
+ 4621 127
= 4622 534
imp 4623 89
imp 4620 4624
imp 4625 89
subst 4626 379 193 2857 2857
mp 4417 4616 4627
mp 4407 2857 4628
intro 4629
gen 4630
mp 4375 4403 4631
intro 4632
dne 4633
intro 4634
intro 4635
gen 4636
gen 4637
gen 4638
gen 4639
gen 4640
gen 4641
mp 2561 4372 4642
intro 4643
* 578 1138
s 4645
= 577 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 127
= 2335 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
* 578 1146
s 4660
= 680 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 112
= 1175 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
* 578 1062
s 4675
= 169 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 17
= 1183 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
imp 1026 2507
imp 4689 4690
imp 4674 4691
imp 4659 4692
all 4693
all 4694
all 4695
all 4696
imp 4439 4697
all 4698
* 844 1062
s 4700
= 929 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 379
= 1183 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
* 844 794
s 4715
= 577 4716
imp 4717 89
all 4718
imp 4719 89
* 1 4716
+ 4721 127
= 921 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4720 4727
imp 4728 89
* 844 534
s 4730
= 680 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 112
= 705 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
= 363 1
imp 3325 4745
imp 4744 4746
imp 4729 4747
imp 4714 4748
* 965 1183
s 4750
= 2294 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 527
= 1146 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
* 965 921
s 4765
= 929 4766
imp 4767 89
all 4768
imp 4769 89
* 1 4766
+ 4771 379
= 1062 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
* 965 705
s 4780
= 169 4781
imp 4782 89
all 4783
imp 4784 89
* 1 4781
+ 4786 17
= 794 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4785 4792
imp 4793 89
= 2543 1
imp 3461 4795
imp 4794 4796
imp 4779 4797
imp 4764 4798
all 4799
* 930 1146
s 4801
= 1124 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 534
= 1175 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
* 930 1062
s 4816
= 680 4817
imp 4818 89
all 4819
imp 4820 89
* 1 4817
+ 4822 112
= 1183 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4821 4828
imp 4829 89
* 930 794
s 4831
= 169 4832
imp 4833 89
all 4834
imp 4835 89
* 1 4832
+ 4837 17
= 921 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4836 4843
imp 4844 89
= 680 1072
imp 4846 89
all 4847
imp 4848 89
+ 1077 112
= 17 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4849 4855
imp 4856 89
imp 4857 89
imp 1069 4858
imp 4859 89
imp 4860 89
imp 748 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 2507
imp 4845 4870
imp 4830 4871
imp 4815 4872
all 4873
all 4874
* 1070 1175
s 4876
= 577 4877
imp 4878 89
all 4879
imp 4880 89
* 1 4877
+ 4882 127
= 1138 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
* 1070 1183
s 4891
= 680 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 112
= 1146 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
* 1070 921
s 4906
= 169 4907
imp 4908 89
all 4909
imp 4910 89
* 1 4907
+ 4912 17
= 1062 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4911 4918
imp 4919 89
imp 4920 4690
imp 4905 4921
imp 4890 4922
all 4923
all 4924
all 4925
= 2052 379
imp 4927 89
all 4928
imp 4929 89
spec 4698 127 2857
spec 92 127 2857
mp 4930 4931 4932
spec 4926 112 4933
spec 4875 17 4934
spec 4800 5 4935
spec 4749 1 4936
mp 2259 4937 2857
mp 2274 4938 2857
mp 2289 4939 2857
mp 1026 4940 2857
intro 4941
* 1643 1138
s 4943
= 577 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 127
= 2335 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
* 1643 1146
s 4958
= 680 4959
imp 4960 89
all 4961
imp 4962 89
* 1 4959
+ 4964 112
= 1175 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4963 4970
imp 4971 89
* 1643 1062
s 4973
= 169 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 17
= 1183 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
imp 4987 4690
imp 4972 4988
imp 4957 4989
all 4990
all 4991
all 4992
all 4993
imp 4174 4994
imp 4698 4995
all 4996
= 2 379
imp 4998 89
all 4999
imp 5000 89
* 51 1175
s 5002
= 577 5003
imp 5004 89
all 5005
imp 5006 89
* 1 5003
+ 5008 127
= 1138 5009
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
imp 5007 5014
imp 5015 89
* 51 1183
s 5017
= 680 5018
imp 5019 89
all 5020
imp 5021 89
* 1 5018
+ 5023 112
= 1146 5024
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 5022 5029
imp 5030 89
= 169 2201
imp 5032 89
all 5033
imp 5034 89
+ 2206 17
= 1062 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5035 5041
imp 5042 89
imp 5043 4690
imp 5031 5044
imp 5016 5045
all 5046
all 5047
all 5048
all 5049
imp 5001 5050
ind 4698
* 51 51
= 5053 1
spec 915 1 2857
imp 526 772
all 5056
all 5057
s 4464
= 577 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 127
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
imp 5072 89
imp 5058 5073
imp 5074 89
imp 5075 89
imp 748 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
= 231 5003
imp 5085 89
all 5086
imp 5087 89
+ 5008 0
= 1138 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5088 5094
imp 5095 89
* 51 1138
s 5097
= 929 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 379
= 2335 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
= 7 5098
imp 5112 89
all 5113
imp 5114 89
+ 5103 5
= 2335 5116
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 5115 5121
imp 5122 89
= 127 1
imp 5123 5124
imp 5111 5125
* 51 2335
s 5127
= 169 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 17
= 2312 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
= 7 5128
imp 5142 89
all 5143
imp 5144 89
+ 5133 5
= 2312 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 104
imp 5141 5154
all 5155
* 298 2312
s 5157
= 169 5158
imp 5159 89
all 5160
imp 5161 89
* 1 5158
+ 5163 17
= 2319 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
imp 5162 5169
imp 5170 89
= 7 5158
imp 5172 89
all 5173
imp 5174 89
+ 5163 5
= 2319 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 104
imp 5171 5184
all 5185
all 5186
= 2295 477
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 475 5192
imp 5193 89
= 2295 632
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 631 5199
imp 5200 89
imp 5201 104
imp 5194 5202
all 5203
all 5204
all 5205
spec 645 1175 2857
spec 5206 1146 5207
spec 5187 0 5208
spec 5156 112 5209
spec 5126 0 5210
mp 5016 5211 2857
mp 5096 5212 2857
subst 5084 112 0 5213 2857
mp 913 5055 5214
subst 4341 1 51 5215 4350
spec 56 51 2857
subst 5054 51 1 5216 5217
= 4011 5053
= 733 5018
imp 5220 89
all 5221
imp 5222 89
+ 5023 51
= 1146 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5223 5229
imp 5230 89
* 51 1146
s 5232
= 577 5233
imp 5234 89
all 5235
imp 5236 89
* 1 5233
+ 5238 127
= 1175 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5237 5244
imp 5245 89
= 7 5233
imp 5247 89
all 5248
imp 5249 89
+ 5238 5
= 1175 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5250 5256
imp 5257 89
imp 5258 4205
imp 5246 5259
= 169 5003
imp 5261 89
all 5262
imp 5263 89
+ 5008 17
= 1138 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
= 7 5003
imp 5273 89
all 5274
imp 5275 89
+ 5008 5
= 1138 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
imp 5284 104
imp 5272 5285
all 5286
* 298 1138
s 5288
= 169 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 17
= 2335 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
= 7 5289
imp 5303 89
all 5304
imp 5305 89
+ 5294 5
= 2335 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 104
imp 5302 5315
all 5316
all 5317
= 2312 477
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 475 5323
imp 5324 89
= 2312 632
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 631 5330
imp 5331 89
imp 5332 104
imp 5325 5333
all 5334
all 5335
all 5336
spec 645 1183 2857
spec 5337 1062 5338
spec 5318 0 5339
spec 5287 17 5340
spec 5260 51 5341
mp 5031 5342 2857
mp 5231 5343 2857
subst 4077 17 51 5344 4079
= 55 5053
= 1 17
= 733 2201
imp 5348 89
all 5349
imp 5350 89
+ 2206 51
= 1062 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5351 5357
imp 5358 89
* 51 1062
s 5360
= 680 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 112
= 1183 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
= 7 5361
imp 5375 89
all 5376
imp 5377 89
+ 5366 5
= 1183 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5378 5384
imp 5385 89
imp 5386 2550
imp 5374 5387
= 169 5018
imp 5389 89
all 5390
imp 5391 89
+ 5023 17
= 1146 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
= 7 5018
imp 5401 89
all 5402
imp 5403 89
+ 5023 5
= 1146 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 104
imp 5400 5413
all 5414
* 298 1146
s 5416
= 169 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 17
= 1175 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
= 7 5417
imp 5431 89
all 5432
imp 5433 89
+ 5422 5
= 1175 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5434 5440
imp 5441 89
imp 5442 104
imp 5430 5443
all 5444
all 5445
= 1138 477
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 475 5451
imp 5452 89
= 1138 632
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
imp 631 5458
imp 5459 89
imp 5460 104
imp 5453 5461
all 5462
all 5463
all 5464
spec 645 921 2857
spec 5465 794 5466
spec 5446 0 5467
spec 5415 5 5468
spec 5388 51 5469
mp 5043 5470 2857
mp 5359 5471 2857
refl 5
law 5473
subst 5347 5 51 5472 5474
refl 5053
law 5476
subst 5346 51 5 5475 5477
subst 5219 51 17 5345 5478
subst 4745 5053 1 5218 5479
intro 5480
intro 5481
intro 5482
intro 5483
gen 5484
gen 5485
gen 5486
gen 5487
intro 5488
mp 5051 5052 5489
* 844 2319
s 5491
= 7 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 5
= 2295 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
imp 5505 89
all 5506
* 168 2295
s 5508
= 7 5509
imp 5510 89
all 5511
imp 5512 89
* 1 5509
+ 5514 5
= 2302 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 5513 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 3593 333
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 322 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
all 5535
spec 350 2312 2857
spec 5536 2335 5537
spec 5525 127 5538
= 363 5
= 7 2314
imp 5541 89
all 5542
imp 5543 89
+ 2320 5
= 2319 5545
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
imp 5544 5550
imp 5551 89
imp 5552 89
all 5553
* 168 2319
s 5555
= 7 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 5
= 2295 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
= 2302 333
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 322 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
all 5582
spec 350 2335 2857
spec 5583 1138 5584
spec 5572 379 5585
= 2533 17
* 930 2335
s 5588
= 7 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 5
= 2312 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
imp 5602 89
all 5603
* 168 2312
s 5605
= 7 5606
imp 5607 89
all 5608
imp 5609 89
* 1 5606
+ 5611 5
= 2319 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5610 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
= 2295 333
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 322 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
all 5632
spec 350 1138 2857
spec 5633 1175 5634
spec 5622 527 5635
= 2616 112
* 1070 1138
s 5638
= 7 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 5
= 2335 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
imp 5652 89
all 5653
* 168 2335
s 5655
= 7 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 5
= 2312 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 2319 333
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 322 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
all 5682
spec 350 1175 2857
spec 5683 1146 5684
spec 5672 534 5685
= 3820 127
imp 3325 89
all 5688
spec 888 112 2857
= 3860 379
* 705 534
= 5692 527
+ 527 534
s 5694
+ 5695 1
= 5696 534
imp 5697 89
all 5698
imp 5699 89
imp 5700 191
= 2649 5694
imp 5702 89
all 5703
imp 5704 89
+ 794 921
= 2654 5706
+ 1175 1138
= 169 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 772
all 5713
all 5714
+ 1183 1146
s 5716
* 5717 5
s 5718
= 929 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 379
= 17 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
imp 5732 89
imp 5715 5733
imp 5734 89
imp 5735 89
imp 748 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 2714 1618
imp 5745 89
imp 5746 89
imp 5744 5747
imp 5748 89
imp 5749 89
imp 5707 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5705 5764
imp 5765 89
imp 5701 5766
imp 5767 89
imp 5768 89
all 5769
+ 534 705
s 5771
+ 5772 1
= 5773 17
imp 5774 89
all 5775
imp 5776 89
imp 5777 191
= 25 5771
imp 5779 89
all 5780
imp 5781 89
+ 921 1062
= 1060 5783
+ 1138 2335
= 169 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 772
all 5790
all 5791
s 2374
* 5793 5
s 5794
= 929 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 379
= 17 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5808 89
imp 5792 5809
imp 5810 89
imp 5811 89
imp 748 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 1735
imp 5821 89
imp 5822 89
imp 5784 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5782 5837
imp 5838 89
imp 5778 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
+ 127 379
spec 2041 5845 2857
spec 5844 379 5846
* 794 705
= 5848 534
* 921 794
= 5850 1
* 2451 3974
* 112 379
* 5 127
* 5853 5854
= 5855 1
* 1 2533
* 5857 17
* 5 2616
* 5859 112
= 5860 1
* 64 17
= 169 5783
imp 5863 89
all 5864
imp 5865 89
imp 5866 772
all 5867
all 5868
s 2372
* 5870 5
s 5871
= 3173 5872
imp 5873 89
all 5874
imp 5875 89
* 1 5872
+ 5877 921
= 17 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5876 5883
imp 5884 89
imp 5885 89
imp 5869 5886
imp 5887 89
imp 5888 89
imp 748 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
= 5773 705
imp 5898 89
all 5899
imp 5900 89
imp 5901 1461
= 2796 5771
imp 5903 89
all 5904
imp 5905 89
= 3050 5783
imp 3110 1544
imp 5908 89
imp 5909 89
imp 5820 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5906 5927
imp 5928 89
imp 5902 5929
imp 5930 89
= 2294 1513
imp 5932 89
all 5933
imp 5934 89
+ 1518 527
= 17 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5935 5941
imp 5942 89
imp 5943 89
imp 1510 5944
imp 5945 89
imp 5946 89
imp 748 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
= 169 2382
imp 5956 89
all 5957
imp 5958 89
imp 5959 772
all 5960
all 5961
s 5706
* 5963 5
s 5964
= 680 5965
imp 5966 89
all 5967
imp 5968 89
* 1 5965
+ 5970 112
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5969 5976
imp 5977 89
imp 5978 89
imp 5962 5979
imp 5980 89
imp 5981 89
imp 748 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
= 3959 1
imp 5990 5991
imp 5955 5992
imp 1097 5993
imp 5931 5994
+ 5870 1
= 5996 794
imp 5997 89
all 5998
imp 5999 89
imp 6000 2562
= 3180 2372
imp 6002 89
all 6003
imp 6004 89
= 3185 2382
+ 2335 2312
= 169 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 772
all 6012
all 6013
s 5708
* 6015 5
s 6016
= 929 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 379
= 17 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
imp 6030 89
imp 6014 6031
imp 6032 89
imp 6033 89
imp 748 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
* 59 527
= 6043 17
imp 6044 89
imp 1026 6045
imp 6046 89
imp 6047 89
imp 3245 6048
imp 6049 89
imp 6050 89
imp 6042 6051
imp 6052 89
imp 6053 89
imp 6006 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6005 6068
imp 6069 89
imp 6001 6070
imp 6071 89
= 169 5716
imp 6073 89
all 6074
imp 6075 89
imp 6076 772
all 6077
all 6078
s 5783
* 6080 5
s 6081
= 680 6082
imp 6083 89
all 6084
imp 6085 89
* 1 6082
+ 6087 112
= 17 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
imp 6095 89
imp 6079 6096
imp 6097 89
imp 6098 89
imp 748 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
= 3951 1
imp 6107 6108
imp 2120 6109
imp 5955 6110
imp 6072 6111
all 6112
+ 5963 1
= 6114 921
imp 6115 89
all 6116
imp 6117 89
imp 6118 2050
= 3340 5706
imp 6120 89
all 6121
imp 6122 89
= 3345 5716
+ 2312 2319
= 169 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 772
all 6130
all 6131
s 5785
* 6133 5
s 6134
= 929 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 379
= 17 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
imp 6148 89
imp 6132 6149
imp 6150 89
imp 6151 89
imp 748 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 3405 2126
imp 6161 89
imp 6162 89
imp 6160 6163
imp 6164 89
imp 6165 89
imp 6124 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6123 6180
imp 6181 89
imp 6119 6182
imp 6183 89
= 680 2385
imp 6185 89
all 6186
imp 6187 89
+ 2390 112
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6196 89
imp 2381 6197
imp 6198 89
imp 6199 89
imp 748 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 2189
imp 1211 6209
imp 1503 6210
imp 6184 6211
all 6212
all 6213
+ 6080 1
= 6215 1062
imp 6216 89
all 6217
imp 6218 89
imp 6219 2050
= 3476 5783
imp 6221 89
all 6222
imp 6223 89
= 3481 2374
+ 2319 2295
= 169 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 772
all 6231
all 6232
s 6007
* 6234 5
s 6235
= 929 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 379
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
imp 6249 89
imp 6233 6250
imp 6251 89
imp 6252 89
imp 748 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 3541 2126
imp 6262 89
imp 6263 89
imp 6261 6264
imp 6265 89
imp 6266 89
imp 6225 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6224 6281
imp 6282 89
imp 6220 6283
imp 6284 89
= 929 1186
imp 6286 89
all 6287
imp 6288 89
+ 1191 379
= 17 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6289 6295
imp 6296 89
imp 6297 89
imp 1182 6298
imp 6299 89
imp 6300 89
imp 748 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
= 680 5719
imp 6310 89
all 6311
imp 6312 89
+ 5724 112
= 17 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 89
imp 5715 6322
imp 6323 89
imp 6324 89
imp 748 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 2189
imp 2714 6334
imp 6309 6335
imp 6285 6336
all 6337
all 6338
all 6339
+ 1062 379
s 6341
+ 6342 1
= 6343 379
imp 6344 89
all 6345
imp 6346 89
imp 6347 2050
= 2052 6341
imp 6349 89
all 6350
imp 6351 89
+ 1175 705
= 2057 6353
+ 2295 1146
= 169 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 772
all 6360
all 6361
+ 2312 1062
s 6363
* 6364 5
s 6365
= 929 6366
imp 6367 89
all 6368
imp 6369 89
* 1 6366
+ 6371 379
= 17 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6370 6377
imp 6378 89
imp 6379 89
imp 6362 6380
imp 6381 89
imp 6382 89
imp 748 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 2129
imp 6392 89
imp 6393 89
imp 6354 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6352 6408
imp 6409 89
imp 6348 6410
imp 6411 89
+ 1138 794
= 169 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 772
all 6418
all 6419
+ 1146 534
s 6421
* 6422 5
s 6423
= 680 6424
imp 6425 89
all 6426
imp 6427 89
* 1 6424
+ 6429 112
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6428 6435
imp 6436 89
imp 6437 89
imp 6420 6438
imp 6439 89
imp 6440 89
imp 748 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 2189
imp 992 6450
imp 1174 6451
imp 6412 6452
all 6453
all 6454
all 6455
all 6456
spec 2198 379 2857
spec 6457 527 6458
spec 6340 1 6459
spec 6214 5 6460
spec 6113 17 6461
spec 5995 534 6462
mp 5768 6463 2857
mp 1121 6464 2857
mp 1097 6465 2857
= 3333 5059
imp 6467 89
all 6468
imp 6469 89
+ 5064 1062
= 17 6471
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 6470 6476
imp 6477 89
imp 6478 89
imp 5058 6479
imp 6480 89
imp 6481 89
imp 748 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
s 1184
* 6491 3696
s 6492
= 5696 6493
imp 6494 89
all 6495
imp 6496 89
v n23
* 1 6493
+ 6499 5694
= 6498 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6497 6505
imp 6506 89
= 3333 6493
imp 6508 89
all 6509
imp 6510 89
+ 6499 1062
= 6498 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
imp 6511 6517
imp 6518 89
s 1147
* 6520 6498
s 6521
= 3469 6522
imp 6523 89
all 6524
imp 6525 89
v n24
* 1 6522
+ 6528 1183
= 6527 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6526 6534
imp 6535 89
= 7 6522
imp 6537 89
all 6538
imp 6539 89
+ 6528 5
= 6527 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
= 1062 1
imp 6548 6549
imp 6536 6550
s 2663
* 6552 6527
s 6553
= 169 6554
imp 6555 89
all 6556
imp 6557 89
v n25
* 1 6554
+ 6560 17
= 6559 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6558 6566
imp 6567 89
= 7 6554
imp 6569 89
all 6570
imp 6571 89
+ 6560 5
= 6559 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6572 6578
imp 6579 89
imp 6580 104
imp 6568 6581
all 6582
* 298 6559
s 6584
= 169 6585
imp 6586 89
all 6587
imp 6588 89
v n26
* 1 6585
+ 6591 17
= 6590 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6589 6597
imp 6598 89
= 7 6585
imp 6600 89
all 6601
imp 6602 89
+ 6591 5
= 6590 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 104
imp 6599 6612
all 6613
all 6614
v n27
= 6616 477
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 475 6621
imp 6622 89
= 6616 632
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 631 6628
imp 6629 89
imp 6630 104
imp 6623 6631
all 6632
all 6633
all 6634
spec 645 3696 2857
spec 6635 3593 6636
spec 6615 1476 6637
spec 6583 921 6638
spec 6551 2360 6639
mp 6519 6640 2857
s 5853
+ 6642 1
* 6491 2302
s 6644
= 6643 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 5853
= 3593 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
s 5854
+ 6659 1
* 6491 2319
s 6661
= 6660 6662
imp 6663 89
all 6664
imp 6665 89
* 1 6662
+ 6667 5854
= 2295 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 6666 6673
imp 6674 89
imp 6675 89
imp 6658 6676
imp 6677 89
imp 6678 89
imp 6507 6679
* 1184 2319
s 6681
= 577 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 127
= 2295 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
* 1184 2302
s 6696
= 929 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 379
= 3593 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
* 1184 3696
s 6711
= 2294 6712
imp 6713 89
all 6714
imp 6715 89
* 1 6712
+ 6717 527
= 6498 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6716 6723
imp 6724 89
* 1184 6527
s 6726
= 1124 6727
imp 6728 89
all 6729
imp 6730 89
* 1 6727
+ 6732 534
= 6559 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6731 6738
imp 6739 89
= 3469 2312
imp 6741 89
all 6742
imp 6743 89
= 3580 2319
imp 6745 89
all 6746
imp 6747 89
* 1147 6559
s 6749
= 2642 6750
imp 6751 89
all 6752
imp 6753 89
* 1 6750
+ 6755 705
= 6590 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6754 6761
imp 6762 89
* 1147 6498
s 6764
= 1124 6765
imp 6766 89
all 6767
imp 6768 89
* 1 6765
+ 6770 534
= 6527 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6769 6776
imp 6777 89
* 1147 3593
s 6779
= 2294 6780
imp 6781 89
all 6782
imp 6783 89
* 1 6780
+ 6785 527
= 3696 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
* 1147 2295
s 6794
= 929 6795
imp 6796 89
all 6797
imp 6798 89
* 1 6795
+ 6800 379
= 2302 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
imp 5901 191
imp 3110 1618
imp 6810 89
imp 6811 89
imp 5820 6812
imp 6813 89
imp 6814 89
imp 5907 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 5906 6829
imp 6830 89
imp 6809 6831
imp 6832 89
= 5773 6522
imp 6834 89
all 6835
imp 6836 89
+ 6528 5771
= 6527 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6837 6843
imp 6844 89
* 127 527
s 6846
+ 6847 1
* 6520 3593
s 6849
= 6848 6850
imp 6851 89
all 6852
imp 6853 89
* 1 6850
+ 6855 6846
= 3696 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
* 5 379
s 6864
+ 6865 1
* 6520 2295
s 6867
= 6866 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 6864
= 2302 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
imp 6881 89
imp 6863 6882
imp 6883 89
imp 6884 89
imp 6845 6885
imp 6886 89
imp 6833 6887
imp 5955 6888
imp 6808 6889
imp 6793 6890
imp 6778 6891
imp 6763 6892
imp 6748 6893
= 3685 2295
imp 6895 89
all 6896
imp 6897 89
* 2663 6590
s 6899
= 3039 6900
imp 6901 89
all 6902
imp 6903 89
* 1 6900
+ 6905 794
= 6616 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 6904 6911
imp 6912 89
* 2663 6527
s 6914
= 2642 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 705
= 6559 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
* 2663 3696
s 6929
= 1124 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 534
= 6498 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
* 2663 2302
s 6944
= 2294 6945
imp 6946 89
all 6947
imp 6948 89
* 1 6945
+ 6950 527
= 3593 6951
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 6949 6956
imp 6957 89
imp 6000 191
imp 3245 1618
imp 6960 89
imp 6961 89
imp 6042 6962
imp 6963 89
imp 6964 89
imp 6006 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6005 6979
imp 6980 89
imp 6959 6981
imp 6982 89
= 5996 6554
imp 6984 89
all 6985
imp 6986 89
+ 6560 2372
= 6559 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
* 17 534
s 6996
+ 6997 1
* 6552 3696
s 6999
= 6998 7000
imp 7001 89
all 7002
imp 7003 89
* 1 7000
+ 7005 6996
= 6498 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7004 7011
imp 7012 89
* 5 527
s 7014
+ 7015 1
* 6552 2302
s 7017
= 7016 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 7014
= 3593 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
imp 7031 89
imp 7013 7032
imp 7033 89
imp 7034 89
imp 6995 7035
imp 7036 89
imp 6983 7037
imp 2120 7038
imp 6958 7039
imp 6943 7040
imp 6928 7041
imp 6913 7042
imp 6898 7043
all 7044
+ 3059 1
= 7046 2302
imp 7047 89
all 7048
imp 7049 89
* 3059 6616
s 7051
= 3173 7052
imp 7053 89
all 7054
imp 7055 89
v n28
* 1 7052
+ 7058 921
= 7057 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7056 7064
imp 7065 89
* 3059 6559
s 7067
= 3039 7068
imp 7069 89
all 7070
imp 7071 89
* 1 7068
+ 7073 794
= 6590 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7072 7079
imp 7080 89
* 3059 6498
s 7082
= 2642 7083
imp 7084 89
all 7085
imp 7086 89
* 1 7083
+ 7088 705
= 6527 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7087 7094
imp 7095 89
* 3059 3593
s 7097
= 680 7098
imp 7099 89
all 7100
imp 7101 89
* 1 7098
+ 7103 112
= 3696 7104
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7102 7109
imp 7110 89
imp 6118 191
imp 3405 1618
imp 7113 89
imp 7114 89
imp 6160 7115
imp 7116 89
imp 7117 89
imp 6124 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 6123 7132
imp 7133 89
imp 7112 7134
imp 7135 89
s 3059
* 7137 6559
s 7138
= 6114 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 5706
= 6590 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
* 17 705
s 7153
+ 7154 1
* 7137 6498
s 7156
= 7155 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 7153
= 6527 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
* 7137 3593
s 7171
= 2471 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 2469
= 3696 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
imp 7185 89
imp 7170 7186
imp 7187 89
imp 7188 89
imp 7152 7189
imp 7190 89
imp 7136 7191
imp 1211 7192
imp 7111 7193
imp 7096 7194
imp 7081 7195
imp 7066 7196
imp 7050 7197
all 7198
all 7199
+ 3194 1
= 7201 3593
imp 7202 89
all 7203
imp 7204 89
* 3194 7057
s 7206
= 3333 7207
imp 7208 89
all 7209
imp 7210 89
v n29
* 1 7207
+ 7213 1062
= 7212 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7211 7219
imp 7220 89
* 3194 6590
s 7222
= 3173 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 921
= 6616 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
* 3194 6527
s 7237
= 577 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 127
= 6559 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
* 3194 3696
s 7252
= 680 7253
imp 7254 89
all 7255
imp 7256 89
* 1 7253
+ 7258 112
= 6498 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7257 7264
imp 7265 89
imp 6219 191
imp 3541 1618
imp 7268 89
imp 7269 89
imp 6261 7270
imp 7271 89
imp 7272 89
imp 6225 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 6224 7287
imp 7288 89
imp 7267 7289
imp 7290 89
s 3194
* 7292 6590
s 7293
= 6215 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 5783
= 6616 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
* 7292 6527
s 7308
= 2453 7309
imp 7310 89
all 7311
imp 7312 89
* 1 7309
+ 7314 2451
= 6559 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7313 7320
imp 7321 89
* 7292 3696
s 7323
= 2471 7324
imp 7325 89
all 7326
imp 7327 89
* 1 7324
+ 7329 2469
= 6498 7330
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
imp 7328 7335
imp 7336 89
imp 7337 89
imp 7322 7338
imp 7339 89
imp 7340 89
imp 7307 7341
imp 7342 89
imp 7291 7343
imp 2714 7344
imp 7266 7345
imp 7251 7346
imp 7236 7347
imp 7221 7348
imp 7205 7349
all 7350
all 7351
all 7352
+ 3354 1
= 7354 3696
imp 7355 89
all 7356
imp 7357 89
* 3354 7212
s 7359
= 3469 7360
imp 7361 89
all 7362
imp 7363 89
v n30
* 1 7360
+ 7366 1183
= 7365 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7364 7372
imp 7373 89
* 3354 6616
s 7375
= 929 7376
imp 7377 89
all 7378
imp 7379 89
* 1 7376
+ 7381 379
= 7057 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7380 7387
imp 7388 89
* 3354 6559
s 7390
= 577 7391
imp 7392 89
all 7393
imp 7394 89
* 1 7391
+ 7396 127
= 6590 7397
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 7395 7402
imp 7403 89
* 3354 6498
s 7405
= 680 7406
imp 7407 89
all 7408
imp 7409 89
* 1 7406
+ 7411 112
= 6527 7412
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 7410 7417
imp 7418 89
+ 379 1183
s 7420
+ 7421 1
= 7422 1183
imp 7423 89
all 7424
imp 7425 89
imp 7426 191
= 3586 7420
imp 7428 89
all 7429
imp 7430 89
+ 705 1138
= 3591 7432
+ 1146 2302
= 169 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 772
all 7439
all 7440
+ 1062 2319
s 7442
* 7443 5
s 7444
= 929 7445
imp 7446 89
all 7447
imp 7448 89
* 1 7445
+ 7450 379
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7449 7456
imp 7457 89
imp 7458 89
imp 7441 7459
imp 7460 89
imp 7461 89
imp 748 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 3652 1618
imp 7471 89
imp 7472 89
imp 7470 7473
imp 7474 89
imp 7475 89
imp 7433 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
imp 7431 7490
imp 7491 89
imp 7427 7492
imp 7493 89
s 3354
* 7495 6616
s 7496
= 7422 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 7420
= 7057 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
* 7495 6559
s 7511
= 2453 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 2451
= 6590 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
* 7495 6498
s 7526
= 2471 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 2469
= 6527 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
imp 7540 89
imp 7525 7541
imp 7542 89
imp 7543 89
imp 7510 7544
imp 7545 89
imp 7494 7546
imp 3110 7547
imp 7419 7548
imp 7404 7549
imp 7389 7550
imp 7374 7551
imp 7358 7552
all 7553
all 7554
all 7555
all 7556
+ 3490 1
= 7558 6498
imp 7559 89
all 7560
imp 7561 89
* 3490 7365
s 7563
= 2294 7564
imp 7565 89
all 7566
imp 7567 89
v n31
* 1 7564
+ 7570 527
= 7569 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7568 7576
imp 7577 89
* 3490 7057
s 7579
= 929 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 379
= 7212 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
* 3490 6590
s 7594
= 577 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 127
= 6616 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
* 3490 6527
s 7609
= 680 7610
imp 7611 89
all 7612
imp 7613 89
* 1 7610
+ 7615 112
= 6559 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7614 7621
imp 7622 89
s 3490
* 7624 7057
s 7625
= 2362 7626
imp 7627 89
all 7628
imp 7629 89
* 1 7626
+ 7631 2360
= 7212 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7630 7637
imp 7638 89
* 7624 6590
s 7640
= 2453 7641
imp 7642 89
all 7643
imp 7644 89
* 1 7641
+ 7646 2451
= 6616 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7645 7652
imp 7653 89
* 7624 6527
s 7655
= 2471 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 2469
= 6559 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
imp 7669 89
imp 7654 7670
imp 7671 89
imp 7672 89
imp 7639 7673
imp 7674 89
imp 2434 7675
imp 1121 7676
imp 7623 7677
imp 7608 7678
imp 7593 7679
imp 7578 7680
imp 7562 7681
all 7682
all 7683
all 7684
all 7685
all 7686
= 1124 6527
imp 7688 89
all 7689
imp 7690 89
* 965 7569
s 7692
= 2294 7693
imp 7694 89
all 7695
imp 7696 89
v n32
* 1 7693
+ 7699 527
= 7698 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7697 7705
imp 7706 89
* 965 7212
s 7708
= 929 7709
imp 7710 89
all 7711
imp 7712 89
* 1 7709
+ 7714 379
= 7365 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
* 965 6616
s 7723
= 577 7724
imp 7725 89
all 7726
imp 7727 89
* 1 7724
+ 7729 127
= 7057 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7728 7735
imp 7736 89
* 965 6559
s 7738
= 680 7739
imp 7740 89
all 7741
imp 7742 89
* 1 7739
+ 7744 112
= 6590 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7743 7750
imp 7751 89
* 2435 7212
s 7753
= 2362 7754
imp 7755 89
all 7756
imp 7757 89
* 1 7754
+ 7759 2360
= 7365 7760
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7758 7765
imp 7766 89
* 2435 6616
s 7768
= 2453 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 2451
= 7057 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
* 2435 6559
s 7783
= 2471 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 2469
= 6590 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
imp 7797 89
imp 7782 7798
imp 7799 89
imp 7800 89
imp 7767 7801
imp 7802 89
imp 2434 7803
imp 1121 7804
imp 7752 7805
imp 7737 7806
imp 7722 7807
imp 7707 7808
imp 7691 7809
all 7810
all 7811
all 7812
all 7813
all 7814
all 7815
spec 7816 1062 2857
spec 7687 527 7817
spec 7557 379 7818
spec 7353 127 7819
spec 7200 112 7820
spec 7045 17 7821
spec 6894 1 7822
mp 6744 7823 2857
mp 6740 7824 2857
mp 6725 7825 2857
mp 6710 7826 2857
mp 6695 7827 2857
mp 1097 7828 2857
mp 5768 7829 2857
mp 6507 2857 2857
intro 7831
intro 7832
mp 6680 7830 7833
intro 7834
dne 7835
mp 6507 6641 7836
subst 6490 921 2360 7837 2857
mp 5897 6466 7838
* 59 112
= 7840 3959
= 1 2616
= 2616 1
imp 4869 7843
imp 6808 7844
imp 6793 7845
imp 6778 7846
= 169 6945
imp 7848 89
all 7849
imp 7850 89
+ 6950 17
= 3593 7852
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 7851 7857
imp 7858 89
= 4198 1
imp 3027 7860
imp 7859 7861
imp 6943 7862
imp 6928 7863
all 7864
= 680 7083
imp 7866 89
all 7867
imp 7868 89
+ 7088 112
= 6527 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7869 7875
imp 7876 89
= 169 7098
imp 7878 89
all 7879
imp 7880 89
+ 7103 17
= 3696 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 7881 7887
imp 7888 89
= 680 1478
imp 7890 89
all 7891
imp 7892 89
+ 1483 112
= 17 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7893 7899
imp 7900 89
imp 7901 89
imp 1475 7902
imp 7903 89
imp 7904 89
imp 748 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 2507
imp 7889 7914
imp 7877 7915
imp 7081 7916
all 7917
all 7918
= 577 7223
imp 7920 89
all 7921
imp 7922 89
+ 7228 127
= 6616 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7923 7929
imp 7930 89
= 680 7238
imp 7932 89
all 7933
imp 7934 89
+ 7243 112
= 6559 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7935 7941
imp 7942 89
= 169 7253
imp 7944 89
all 7945
imp 7946 89
+ 7258 17
= 6498 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 7947 7953
imp 7954 89
imp 7955 4690
imp 7943 7956
imp 7931 7957
all 7958
all 7959
all 7960
= 3586 2312
imp 7962 89
all 7963
imp 7964 89
= 3586 1184
imp 7966 89
all 7967
imp 7968 89
+ 1146 1
= 7970 1147
imp 7971 89
all 7972
imp 7973 89
= 3580 5
imp 7975 89
all 7976
imp 7977 89
= 7970 5
imp 7979 89
all 7980
imp 7981 89
imp 7978 7982
imp 7974 7983
+ 1175 1
= 7985 17
imp 7986 89
all 7987
imp 7988 89
= 7985 5
imp 7990 89
all 7991
imp 7992 89
imp 108 7993
imp 7989 7994
all 7995
spec 125 1062 2857
spec 7996 1476 7997
spec 7984 2335 7998
spec 102 1062 2857
mp 7969 7999 8000
mp 6744 8001 2857
mp 7965 2857 8002
spec 7961 379 8003
spec 7919 127 8004
spec 7865 112 8005
spec 7847 5 8006
mp 6725 8007 2857
mp 6710 8008 2857
mp 6695 8009 2857
mp 1121 8010 2857
refl 2533
law 8012
subst 7842 2533 5 8011 8013
refl 5862
law 8015
subst 7841 5 2533 8014 8016
subst 5861 5862 534 7839 8017
* 17 3952
* 1 8019
= 1 5860
* 1 3952
* 8022 17
* 127 379
* 5 8024
* 8025 112
= 8026 1
* 1 3953
* 8024 112
* 5 8029
= 8030 59
= 8029 1
* 127 5853
= 8033 1
* 3947 127
spec 4006 127 4007
* 2533 379
= 8037 4621
refl 3971
law 8039
subst 8038 363 3947 4013 8040
= 1 8037
* 2533 1
* 127 253
= 8043 8044
* 2995 1
* 379 59
= 8046 8047
all 8048
spec 86 112 2857
spec 8049 17 8050
spec 8045 127 8051
subst 8042 3971 3956 8052 8040
subst 8034 3971 8035 8041 8053
subst 8034 8035 8019 8036 8054
* 127 2811
= 8056 3165
* 379 1
= 8058 4621
spec 66 127 2857
spec 8059 17 8060
refl 3996
law 8062
subst 8057 146 2451 8061 8063
* 8024 1
* 127 8058
= 8065 8066
spec 8049 127 8050
spec 8067 17 8068
subst 8032 3996 3956 8064 8069
subst 8032 3956 8019 8055 8070
refl 8028
law 8072
subst 8031 3953 8019 8071 8073
* 8025 1
* 5 8065
= 8075 8076
spec 86 1 2857
spec 85 3952 8078
spec 8077 17 8079
subst 8027 8028 8020 8074 8080
= 5860 3974
= 5859 59
spec 8059 112 8060
refl 5857
law 8085
subst 8083 2533 3952 8084 8086
refl 5858
law 8088
subst 8082 5857 8022 8087 8089
subst 5861 8023 8020 8081 8090
subst 8021 5858 8020 8091 8089
* 17 8022
* 112 8025
= 8094 1
* 4011 3952
* 2469 1
* 5 253
= 8097 8098
spec 85 17 8078
spec 8099 3952 8100
* 70 3952
* 148 8024
* 1 8024
= 8103 8104
spec 3975 1 3976
refl 8102
law 8107
subst 8105 70 4011 8106 8108
= 1 8103
spec 3988 1 3989
spec 3965 3952 8111
subst 8110 8102 8093 8112 8108
subst 8095 8102 8096 8109 8113
subst 8095 8096 8020 8101 8114
* 127 3974
* 17 8116
* 379 5854
* 112 8118
= 8119 253
= 8118 1
* 3972 112
* 6864 1
* 5 8058
= 8123 8124
spec 85 127 8078
spec 8125 112 8126
* 3165 112
* 2995 127
= 8129 3972
spec 8059 1 8060
refl 8128
law 8132
subst 8130 3165 3972 8131 8133
= 1 8129
* 4198 1
* 527 59
= 8136 8137
all 8138
spec 86 127 2857
spec 8139 1 8140
spec 8048 112 8141
subst 8135 8128 8116 8142 8133
subst 8121 8128 8122 8134 8143
subst 8121 8122 5857 8127 8144
subst 8121 5857 8022 8087 8145
refl 8117
law 8147
subst 8120 8116 8022 8146 8148
* 5853 1
* 112 8058
= 8150 8151
spec 3988 127 3989
spec 8152 3974 8153
subst 5856 8117 8093 8149 8154
subst 5856 8093 8020 8115 8155
subst 5856 8020 5858 8092 8156
subst 5856 5858 534 8018 8157
* 1 794
= 8159 5855
= 1 921
= 3173 6645
imp 8162 89
all 8163
imp 8164 89
+ 6650 921
= 3593 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
= 3333 6850
imp 8174 89
all 8175
imp 8176 89
+ 6855 1062
= 3696 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
= 7 6850
imp 8186 89
all 8187
imp 8188 89
+ 6855 5
= 3696 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8189 8195
imp 8196 89
= 921 1
imp 8197 8198
imp 8185 8199
= 169 7000
imp 8201 89
all 8202
imp 8203 89
+ 7005 17
= 6498 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
= 7 7000
imp 8213 89
all 8214
imp 8215 89
+ 7005 5
= 6498 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
imp 8224 104
imp 8212 8225
all 8226
* 298 6498
s 8228
= 169 8229
imp 8230 89
all 8231
imp 8232 89
* 1 8229
+ 8234 17
= 6527 8235
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 8233 8240
imp 8241 89
= 7 8229
imp 8243 89
all 8244
imp 8245 89
+ 8234 5
= 6527 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
imp 8254 104
imp 8242 8255
all 8256
all 8257
= 6559 477
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 475 8263
imp 8264 89
= 6559 632
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 631 8270
imp 8271 89
imp 8272 104
imp 8265 8273
all 8274
all 8275
all 8276
spec 645 2302 2857
spec 8277 2295 8278
spec 8258 1476 8279
spec 8227 794 8280
spec 8200 2451 8281
mp 8173 8282 2857
mp 6678 2857 2857
intro 8284
intro 8285
mp 6680 7830 8286
intro 8287
dne 8288
mp 6658 2857 2857
intro 8290
intro 8291
mp 6677 8289 8292
intro 8293
dne 8294
mp 6658 8283 8295
refl 794
law 8297
subst 8161 794 2451 8296 8298
= 8150 5855
= 1 794
= 3039 6662
imp 8302 89
all 8303
imp 8304 89
+ 6667 794
= 2295 8306
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 8305 8311
imp 8312 89
= 3173 6868
imp 8314 89
all 8315
imp 8316 89
+ 6873 921
= 2302 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
= 7 6868
imp 8326 89
all 8327
imp 8328 89
+ 6873 5
= 2302 8330
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 8329 8335
imp 8336 89
= 794 1
imp 8337 8338
imp 8325 8339
= 169 7018
imp 8341 89
all 8342
imp 8343 89
+ 7023 17
= 3593 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8344 8350
imp 8351 89
= 7 7018
imp 8353 89
all 8354
imp 8355 89
+ 7023 5
= 3593 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 104
imp 8352 8365
all 8366
* 298 3593
s 8368
= 169 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 17
= 3696 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
= 7 8369
imp 8383 89
all 8384
imp 8385 89
+ 8374 5
= 3696 8387
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 104
imp 8382 8395
all 8396
all 8397
= 6498 477
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 475 8403
imp 8404 89
= 6498 632
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 631 8410
imp 8411 89
imp 8412 104
imp 8405 8413
all 8414
all 8415
all 8416
spec 645 2319 2857
spec 8417 2312 8418
spec 8398 1476 8419
spec 8367 705 8420
spec 8340 3974 8421
mp 8313 8422 2857
mp 6675 2857 2857
intro 8424
intro 8425
mp 6677 8289 8426
intro 8427
dne 8428
mp 6675 8423 8429
refl 705
law 8431
subst 8301 705 3974 8430 8432
refl 5852
law 8434
subst 8300 3974 705 8433 8435
subst 8160 2451 794 8299 8436
subst 5851 5852 534 8158 8437
mp 5849 2857 8438
intro 8439
gen 8440
mp 5770 5847 8441
intro 8442
dne 8443
mp 5693 2857 8444
intro 8445
gen 8446
mp 5689 5690 8447
intro 8448
dne 8449
mp 5691 2857 8450
intro 8451
gen 8452
mp 5689 5690 8453
intro 8454
dne 8455
mp 5687 2857 8456
intro 8457
gen 8458
mp 5654 5686 8459
intro 8460
dne 8461
mp 5637 2857 8462
intro 8463
gen 8464
mp 5604 5636 8465
intro 8466
dne 8467
mp 5587 2857 8468
intro 8469
gen 8470
mp 5554 5586 8471
intro 8472
dne 8473
mp 5540 2857 8474
intro 8475
gen 8476
mp 5507 5539 8477
intro 8478
dne 8479
intro 8480
intro 8481
intro 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
intro 8488
intro 8489
gen 8490
mp 4997 5490 8491
mp 4699 4942 8492
intro 8493
intro 8494
intro 8495
intro 8496
intro 8497
intro 8498
intro 8499
intro 8500
gen 8501
gen 8502
gen 8503
gen 8504
gen 8505
gen 8506
gen 8507
gen 8508
gen 8509
gen 8510
gen 8511
gen 8512
gen 8513
mp 2528 4644 8514
intro 8515
= 3971 1
= 5845 1686
+ 534 527
s 8519
+ 8520 1
= 8521 527
imp 8522 89
all 8523
imp 8524 89
imp 8525 1129
= 1131 8519
imp 8527 89
all 8528
imp 8529 89
= 1136 2151
+ 1138 1175
= 169 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 772
all 8537
all 8538
+ 1146 1183
s 8540
* 8541 5
s 8542
= 929 8543
imp 8544 89
all 8545
imp 8546 89
* 1 8543
+ 8548 379
= 17 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8547 8554
imp 8555 89
imp 8556 89
imp 8539 8557
imp 8558 89
imp 8559 89
imp 748 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 1220
imp 8569 89
imp 8570 89
imp 8531 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
all 8583
imp 8584 89
imp 8530 8585
imp 8586 89
imp 8526 8587
imp 8588 89
= 2360 2043
+ 1062 921
= 169 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 772
all 8596
all 8597
s 2058
* 8599 5
s 8600
= 577 8601
imp 8602 89
all 8603
imp 8604 89
* 1 8601
+ 8606 127
= 17 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
imp 8614 89
imp 8598 8615
imp 8616 89
imp 8617 89
imp 748 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
* 70 127
= 8627 5
imp 4869 8628
imp 957 8629
imp 8626 8630
imp 8590 8631
imp 8589 8632
+ 2160 1
= 8634 534
imp 8635 89
all 8636
imp 8637 89
imp 8638 2647
= 2649 2159
imp 8640 89
all 8641
imp 8642 89
= 2654 8591
+ 2335 1138
= 169 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 772
all 8650
all 8651
s 2060
* 8653 5
s 8654
= 929 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 379
= 17 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
imp 8668 89
imp 8652 8669
imp 8670 89
imp 8671 89
imp 748 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 8680 2723
imp 8681 89
imp 8682 89
imp 8644 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8643 8697
imp 8698 89
imp 8639 8699
imp 8700 89
= 5694 8519
= 169 2068
imp 8703 89
all 8704
imp 8705 89
imp 8706 772
all 8707
all 8708
s 2151
* 8710 5
s 8711
= 929 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 379
= 17 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
imp 8725 89
imp 8709 8726
imp 8727 89
imp 8728 89
imp 748 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 3027 1540
imp 1820 8738
imp 8737 8739
imp 8702 8740
imp 8701 8741
all 8742
+ 8599 1
= 8744 705
imp 8745 89
all 8746
imp 8747 89
imp 8748 3044
= 2796 2058
imp 8750 89
all 8751
imp 8752 89
= 3050 2068
+ 2312 2335
= 169 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 772
all 8760
all 8761
s 8532
* 8763 5
s 8764
= 929 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 379
= 17 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 89
imp 8762 8779
imp 8780 89
imp 8781 89
imp 748 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 3119
imp 8791 89
imp 8792 89
imp 8754 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 8753 8807
imp 8808 89
imp 8749 8809
imp 8810 89
= 5771 2159
= 169 8540
imp 8813 89
all 8814
imp 8815 89
imp 8816 772
all 8817
all 8818
s 8591
* 8820 5
s 8821
= 929 8822
imp 8823 89
all 8824
imp 8825 89
* 1 8822
+ 8827 379
= 17 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 8826 8833
imp 8834 89
imp 8835 89
imp 8819 8836
imp 8837 89
imp 8838 89
imp 748 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 7913 6044
imp 1538 8848
imp 8847 8849
imp 8812 8850
imp 8811 8851
all 8852
all 8853
+ 8710 1
= 8855 794
imp 8856 89
all 8857
imp 8858 89
imp 8859 3178
= 3180 2151
imp 8861 89
all 8862
imp 8863 89
= 3185 8540
+ 2319 2312
= 169 8866
imp 8867 89
all 8868
imp 8869 89
imp 8870 772
all 8871
all 8872
s 8645
* 8874 5
s 8875
= 929 8876
imp 8877 89
all 8878
imp 8879 89
* 1 8876
+ 8881 379
= 17 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8880 8887
imp 8888 89
imp 8889 89
imp 8873 8890
imp 8891 89
imp 8892 89
imp 748 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 3254
imp 8902 89
imp 8903 89
imp 8865 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8864 8918
imp 8919 89
imp 8860 8920
imp 8921 89
imp 1026 2122
imp 2120 8923
imp 2096 8924
imp 2059 8925
imp 8922 8926
all 8927
all 8928
all 8929
+ 8820 1
= 8931 921
imp 8932 89
all 8933
imp 8934 89
imp 8935 1129
= 3340 8591
imp 8937 89
all 8938
imp 8939 89
= 3345 2060
+ 2295 2319
= 169 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 772
all 8947
all 8948
s 8755
* 8950 5
s 8951
= 929 8952
imp 8953 89
all 8954
imp 8955 89
* 1 8952
+ 8957 379
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8956 8963
imp 8964 89
imp 8965 89
imp 8949 8966
imp 8967 89
imp 8968 89
imp 748 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 3405 1217
imp 8978 89
imp 8979 89
imp 8977 8980
imp 8981 89
imp 8982 89
imp 8941 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8940 8997
imp 8998 89
imp 8936 8999
imp 9000 89
imp 1211 1443
imp 8568 9002
imp 8531 9003
imp 9001 9004
all 9005
all 9006
all 9007
all 9008
+ 2069 1
= 9010 527
imp 9011 89
all 9012
imp 9013 89
imp 9014 1129
= 1131 2068
imp 9016 89
all 9017
imp 9018 89
= 1136 8532
+ 2302 2295
= 169 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 772
all 9026
all 9027
s 8866
* 9029 5
s 9030
= 929 9031
imp 9032 89
all 9033
imp 9034 89
* 1 9031
+ 9036 379
= 17 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9035 9042
imp 9043 89
imp 9044 89
imp 9028 9045
imp 9046 89
imp 9047 89
imp 748 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 1220
imp 9057 89
imp 9058 89
imp 9020 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9019 9073
imp 9074 89
imp 9015 9075
imp 9076 89
= 1060 8591
imp 8680 1444
imp 9078 9079
imp 9077 9080
all 9081
all 9082
all 9083
all 9084
all 9085
spec 1453 1686 2857
spec 9086 127 9087
spec 9009 112 9088
spec 8930 379 9089
spec 8854 1 9090
spec 8743 5 9091
spec 8633 17 9092
mp 2150 9093 2857
= 1 2043
+ 1 527
= 1131 9096
spec 15 379 2857
spec 9097 127 9098
refl 1686
law 9100
subst 9095 1686 5845 9099 9101
mp 8518 9094 9102
mp 2187 9103 2857
mp 992 9104 2857
mp 957 9105 2857
= 1 8035
refl 3959
law 9108
subst 9107 3959 3948 3969 9109
subst 8517 3959 3948 3969 3980
subst 8517 3948 3959 9110 9111
subst 8517 3959 1 9106 9112
subst 3981 3970 3948 9111 3979
subst 3950 3948 3970 9114 4017
subst 3950 3970 1 9113 9115
intro 9116
intro 9117
intro 9118
intro 9119
gen 9120
gen 9121
gen 9122
gen 9123
gen 9124
gen 9125
mp 2199 8516 9126
intro 9127
s 298
+ 9129 1
= 9130 17
imp 9131 89
all 9132
imp 9133 89
imp 9134 191
= 25 298
imp 9136 89
all 9137
imp 9138 89
= 1060 844
= 929 1923
imp 9141 89
all 9142
imp 9143 89
+ 1928 379
= 17 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9144 9150
imp 9151 89
imp 9152 89
imp 1920 9153
imp 9154 89
imp 9155 89
imp 748 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 1735
imp 9165 89
imp 9166 89
imp 9140 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9139 9181
imp 9182 89
imp 9135 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
all 9188
imp 2041 9189
all 9190
imp 240 191
= 25 0
imp 9193 89
all 9194
imp 9195 89
= 1060 0
= 929 735
imp 9198 89
all 9199
imp 9200 89
+ 740 379
= 17 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9201 9207
imp 9208 89
imp 9209 89
imp 775 9210
imp 9211 89
imp 9212 89
imp 748 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 1735
imp 9222 89
imp 9223 89
imp 9197 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9196 9238
imp 9239 89
imp 9192 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
all 9245
ind 2041
imp 244 917
imp 216 89
all 9249
imp 9250 89
= 919 0
imp 9221 1035
imp 9253 89
imp 9254 89
imp 9252 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
imp 9251 9269
imp 9270 89
imp 9248 9271
imp 9272 89
spec 9243 0 2857
imp 244 9273
spec 1058 0 2857
spec 9275 1 9276
spec 4112 1 4113
mp 97 9278 4066
subst 191 0 1 2857 4118
mp 191 2857 9280
intro 9281
mp 4047 9279 9282
mp 244 9277 9283
mp 9273 9274 9284
intro 9285
mp 9245 2857 9286
intro 9287
imp 244 1258
imp 9221 1880
imp 9290 89
imp 9291 89
imp 9252 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9251 9306
imp 9307 89
imp 9289 9308
imp 9309 89
spec 9243 51 2857
subst 4341 1 0 2857 4350
spec 1339 0 2857
subst 9310 0 1 9312 9313
mp 9310 9311 9314
intro 9315
mp 9245 2857 9316
intro 9317
mp 192 9288 9318
intro 9319
dne 9320
gen 9321
mp 9246 9247 9322
spec 198 1 2857
mp 192 9324 2857
= 1973 112
imp 9326 89
all 9327
imp 9328 89
imp 9329 191
= 113 576
imp 9331 89
all 9332
imp 9333 89
= 1771 965
imp 2007 1848
imp 9336 89
imp 9337 89
imp 9335 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9334 9352
imp 9353 89
imp 9330 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
= 577 17
imp 9360 89
all 9361
imp 9362 89
imp 9363 191
= 25 127
imp 9365 89
all 9366
imp 9367 89
= 1060 534
imp 1796 1735
imp 9370 89
imp 9371 89
imp 9369 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
all 9384
imp 9385 89
imp 9368 9386
imp 9387 89
imp 9364 9388
imp 9389 89
imp 9390 89
all 9391
= 929 17
imp 9393 89
all 9394
imp 9395 89
imp 9396 191
= 25 379
imp 9398 89
all 9399
imp 9400 89
= 1060 705
imp 1503 1735
imp 9403 89
imp 9404 89
imp 9402 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9401 9419
imp 9420 89
imp 9397 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
spec 9426 1 2857
= 1644 127
imp 9428 89
all 9429
imp 9430 89
imp 9431 191
= 128 578
imp 9433 89
all 9434
imp 9435 89
= 1467 930
imp 1538 1618
imp 9438 89
imp 9439 89
imp 1685 9440
imp 9441 89
imp 9442 89
imp 9437 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9436 9457
imp 9458 89
imp 9432 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
= 929 298
imp 9465 89
all 9466
imp 9467 89
imp 9468 191
= 1912 705
imp 1503 1951
imp 9471 89
imp 9472 89
imp 9470 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 2532 9487
imp 9488 89
imp 9469 9489
imp 9490 89
imp 9491 89
all 9492
= 2294 17
imp 9494 89
all 9495
imp 9496 89
imp 9497 191
= 25 527
imp 9499 89
all 9500
imp 9501 89
= 1060 794
imp 6309 1735
imp 9504 89
imp 9505 89
imp 9503 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9502 9520
imp 9521 89
imp 9498 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
spec 9527 6 2857
s 844
+ 9529 1
= 9530 379
imp 9531 89
all 9532
imp 9533 89
imp 9534 191
= 2052 844
imp 9536 89
all 9537
imp 9538 89
= 2057 1070
= 169 2663
imp 9541 89
all 9542
imp 9543 89
imp 9544 772
all 9545
all 9546
* 6491 5
s 9548
= 929 9549
imp 9550 89
all 9551
imp 9552 89
* 1 9549
+ 9554 379
= 17 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9553 9560
imp 9561 89
imp 9562 89
imp 9547 9563
imp 9564 89
imp 9565 89
imp 748 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 2120 1618
imp 9575 89
imp 9576 89
imp 9574 9577
imp 9578 89
imp 9579 89
imp 9540 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9539 9594
imp 9595 89
imp 9535 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9431 216
imp 1538 1692
imp 9603 89
imp 9604 89
imp 1685 9605
imp 9606 89
imp 9607 89
imp 9437 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9436 9622
imp 9623 89
imp 9602 9624
imp 9625 89
spec 9599 8 2857
= 9530 5
imp 9628 89
all 9629
imp 9630 89
= 18 0
imp 9631 9632
= 8 844
imp 9634 89
all 9635
imp 9636 89
= 919 1070
* 59 2043
= 9639 17
imp 9640 89
imp 1026 9641
imp 9642 89
imp 9643 89
imp 992 9644
imp 9645 89
imp 9646 89
imp 9574 9647
imp 9648 89
imp 9649 89
imp 9638 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9637 9664
imp 9665 89
imp 9633 9666
imp 9667 89
= 1 127
refl 112
law 9670
subst 9669 112 168 2857 9671
= 929 112
imp 9673 89
all 9674
imp 9675 89
imp 9676 1461
= 1771 705
imp 1503 1823
imp 9679 89
imp 9680 89
imp 9678 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 4427 9695
imp 9696 89
imp 9677 9697
imp 9698 89
= 2294 127
imp 9700 89
all 9701
imp 9702 89
imp 9703 2562
= 128 527
imp 9705 89
all 9706
imp 9707 89
= 1467 794
imp 1538 6048
imp 9710 89
imp 9711 89
imp 6309 9712
imp 9713 89
imp 9714 89
imp 9709 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9708 9729
imp 9730 89
imp 9704 9731
imp 9732 89
= 2294 576
imp 9734 89
all 9735
imp 9736 89
imp 9737 191
= 577 527
imp 9739 89
all 9740
imp 9741 89
= 1578 794
imp 6309 1621
imp 9744 89
imp 9745 89
imp 9743 9746
imp 9747 89
imp 9748 89
all 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9742 9760
imp 9761 89
imp 9738 9762
imp 9763 89
= 9530 576
imp 9765 89
all 9766
imp 9767 89
imp 9768 9193
= 577 844
imp 9770 89
all 9771
imp 9772 89
= 1578 1070
+ 527 127
* 59 9775
= 9776 17
imp 9777 89
imp 1026 9778
imp 9779 89
imp 9780 89
imp 1614 9781
imp 9782 89
imp 9783 89
imp 9574 9784
imp 9785 89
imp 9786 89
imp 9774 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9773 9801
imp 9802 89
imp 9769 9803
imp 9804 89
imp 9764 9805
imp 9733 9806
= 1124 379
imp 9808 89
all 9809
imp 9810 89
imp 9811 1461
= 2052 534
imp 9813 89
all 9814
imp 9815 89
= 2057 921
imp 2120 1544
imp 9818 89
imp 9819 89
imp 1174 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9816 9837
imp 9838 89
imp 9812 9839
imp 9840 89
= 1124 578
imp 9842 89
all 9843
imp 9844 89
imp 9845 191
= 929 534
imp 9847 89
all 9848
imp 9849 89
+ 930 112
= 9851 921
= 577 1660
imp 9853 89
all 9854
imp 9855 89
+ 1665 127
= 17 9857
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 9856 9862
imp 9863 89
imp 9864 89
imp 1657 9865
imp 9866 89
imp 9867 89
imp 748 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 1618
imp 9877 89
imp 9878 89
imp 1174 9879
imp 9880 89
imp 9881 89
imp 9852 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9850 9896
imp 9897 89
imp 9846 9898
imp 9899 89
+ 2435 1
= 9901 578
imp 9902 89
all 9903
imp 9904 89
imp 9905 216
= 929 965
imp 9907 89
all 9908
imp 9909 89
= 9851 1511
= 169 3059
imp 9912 89
all 9913
imp 9914 89
imp 9915 772
all 9916
all 9917
* 6520 5
s 9919
= 929 9920
imp 9921 89
all 9922
imp 9923 89
* 1 9920
+ 9925 379
= 17 9926
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9924 9931
imp 9932 89
imp 9933 89
imp 9918 9934
imp 9935 89
imp 9936 89
imp 748 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9876 1692
imp 9946 89
imp 9947 89
imp 9945 9948
imp 9949 89
imp 9950 89
imp 9911 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9910 9965
imp 9966 89
imp 9906 9967
imp 9968 89
imp 9900 9969
imp 9841 9970
all 9971
= 2642 112
imp 9973 89
all 9974
imp 9975 89
imp 9976 1461
= 113 705
imp 9978 89
all 9979
imp 9980 89
= 1771 1062
imp 2690 1823
imp 9983 89
imp 9984 89
imp 9982 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9981 9999
imp 10000 89
imp 9977 10001
imp 10002 89
= 2642 298
imp 10004 89
all 10005
imp 10006 89
imp 10007 191
= 1912 1062
imp 2690 1951
imp 10010 89
imp 10011 89
imp 10009 10012
imp 10013 89
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 4215 10026
imp 10027 89
imp 10008 10028
imp 10029 89
s 930
+ 10031 1
= 10032 298
imp 10033 89
all 10034
imp 10035 89
imp 10036 216
= 680 930
imp 10038 89
all 10039
imp 10040 89
= 1912 1476
= 169 3194
imp 10043 89
all 10044
imp 10045 89
imp 10046 772
all 10047
all 10048
* 6552 5
s 10050
= 929 10051
imp 10052 89
all 10053
imp 10054 89
* 1 10051
+ 10056 379
= 17 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10055 10062
imp 10063 89
imp 10064 89
imp 10049 10065
imp 10066 89
imp 10067 89
imp 748 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 2010
imp 10077 89
imp 10078 89
imp 10042 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10041 10093
imp 10094 89
imp 10037 10095
imp 10096 89
imp 10030 10097
imp 10003 10098
all 10099
all 10100
spec 2036 127 2857
spec 10101 17 10102
spec 9972 5 10103
spec 9807 1 10104
mp 9699 10105 2857
mp 9491 10106 2857
subst 9668 168 112 9672 10107
mp 9626 9627 10108
intro 10109
mp 9601 2857 10110
intro 10111
gen 10112
mp 9493 9528 10113
intro 10114
dne 10115
mp 9464 2857 10116
intro 10117
gen 10118
mp 9392 9427 10119
intro 10120
dne 10121
mp 9359 2857 10122
intro 10123
gen 10124
mp 196 9325 10125
intro 10126
dne 10127
mp 9188 2857 10128
intro 10129
+ 756 1
= 10131 5
imp 10132 89
all 10133
imp 10134 89
imp 10135 1258
= 8 168
imp 10137 89
all 10138
imp 10139 89
= 919 578
= 169 1511
imp 10142 89
all 10143
imp 10144 89
imp 10145 772
all 10146
all 10147
* 10031 5
s 10149
= 929 10150
imp 10151 89
all 10152
imp 10153 89
* 1 10150
+ 10155 379
= 17 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10154 10161
imp 10162 89
imp 10163 89
imp 10148 10164
imp 10165 89
imp 10166 89
imp 748 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 1880
imp 10176 89
imp 10177 89
imp 10141 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10140 10192
imp 10193 89
imp 10136 10194
imp 10195 89
spec 9186 51 2857
= 9130 5
imp 10198 89
all 10199
imp 10200 89
imp 10201 1258
= 8 298
imp 10203 89
all 10204
imp 10205 89
= 919 844
imp 9164 1880
imp 10208 89
imp 10209 89
imp 10207 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10206 10224
imp 10225 89
imp 10202 10226
imp 10227 89
spec 1339 6 2857
subst 10228 0 1 9312 10229
mp 10196 10197 10230
intro 10231
mp 9188 2857 10232
intro 10233
mp 192 10130 10234
intro 10235
dne 10236
gen 10237
intro 10238
gen 10239
mp 9191 9323 10240
mp 2042 9128 10241
intro 10242
imp 1765 89
imp 4155 89
= 17 112
imp 10246 89
imp 4206 4388
imp 650 10248
spec 210 17 2857
spec 10249 112 10250
imp 4620 89
= 8 379
imp 10253 89
all 10254
imp 10255 89
imp 10252 10256
spec 1343 112 2857
spec 10257 17 10258
mp 10244 10259 2857
mp 1770 10251 10260
subst 4077 17 112 2857 4079
mp 4155 2857 10262
intro 10263
mp 10247 10261 10264
imp 1648 9632
imp 1614 9644
imp 10267 89
imp 10268 89
imp 1685 10269
imp 10270 89
imp 10271 89
imp 1650 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 582 10286
imp 10287 89
imp 10266 10288
imp 10289 89
imp 1572 1461
imp 1614 1544
imp 10292 89
imp 10293 89
imp 1503 10294
imp 10295 89
imp 10296 89
imp 1579 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 1577 10311
imp 10312 89
imp 10291 10313
imp 10314 89
imp 1460 2562
imp 1503 9712
imp 10317 89
imp 10318 89
imp 1468 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 1466 10333
imp 10334 89
imp 10316 10335
imp 10336 89
+ 576 5
= 10338 379
= 2294 379
imp 10340 89
all 10341
imp 10342 89
imp 10343 2050
= 2052 527
imp 10345 89
all 10346
imp 10347 89
= 2057 794
imp 6309 2129
imp 10350 89
imp 10351 89
imp 10349 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10348 10366
imp 10367 89
imp 10344 10368
imp 10369 89
= 2294 578
imp 10371 89
all 10372
imp 10373 89
imp 10374 191
= 929 527
imp 10376 89
all 10377
imp 10378 89
= 9851 794
imp 6309 9879
imp 10381 89
imp 10382 89
imp 10380 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10379 10397
imp 10398 89
imp 10375 10399
imp 10400 89
= 9530 578
imp 10402 89
all 10403
imp 10404 89
= 113 0
imp 10405 10406
= 929 844
imp 10408 89
all 10409
imp 10410 89
= 9851 1070
+ 534 127
* 59 10413
= 10414 17
imp 10415 89
imp 1026 10416
imp 10417 89
imp 10418 89
imp 9876 10419
imp 10420 89
imp 10421 89
imp 9574 10422
imp 10423 89
imp 10424 89
imp 10412 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10411 10439
imp 10440 89
imp 10407 10441
imp 10442 89
imp 10401 10443
imp 10370 10444
imp 10339 10445
+ 578 17
= 10447 527
imp 1128 1461
imp 1211 1544
imp 10450 89
imp 10451 89
imp 1174 10452
imp 10453 89
imp 10454 89
imp 1137 10455
imp 10456 89
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 1135 10469
imp 10470 89
imp 10449 10471
imp 10472 89
= 1124 844
imp 10474 89
all 10475
imp 10476 89
imp 10477 191
= 2294 534
imp 10479 89
all 10480
imp 10481 89
+ 1070 112
= 10483 921
= 577 9549
imp 10485 89
all 10486
imp 10487 89
+ 9554 127
= 17 10489
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10488 10494
imp 10495 89
imp 10496 89
imp 9547 10497
imp 10498 89
imp 10499 89
imp 748 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10508 1618
imp 10509 89
imp 10510 89
imp 1174 10511
imp 10512 89
imp 10513 89
imp 10484 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
all 10526
imp 10527 89
imp 10482 10528
imp 10529 89
imp 10478 10530
imp 10531 89
= 9901 844
imp 10533 89
all 10534
imp 10535 89
imp 10536 216
= 2294 965
imp 10538 89
all 10539
imp 10540 89
= 10483 1511
imp 10508 1692
imp 10543 89
imp 10544 89
imp 9945 10545
imp 10546 89
imp 10547 89
imp 10542 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10541 10562
imp 10563 89
imp 10537 10564
imp 10565 89
imp 10532 10566
imp 10473 10567
imp 10448 10568
all 10569
+ 844 17
= 10571 534
imp 2646 1461
imp 2714 1544
imp 10574 89
imp 10575 89
imp 2690 10576
imp 10577 89
imp 10578 89
imp 2655 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 2653 10593
imp 10594 89
imp 10573 10595
imp 10596 89
= 2642 965
imp 10598 89
all 10599
imp 10600 89
imp 10601 191
= 1124 705
imp 10603 89
all 10604
imp 10605 89
+ 1511 112
= 10607 1062
= 577 9920
imp 10609 89
all 10610
imp 10611 89
+ 9925 127
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
imp 10620 89
imp 9918 10621
imp 10622 89
imp 10623 89
imp 748 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
all 10630
imp 10631 89
imp 10632 1618
imp 10633 89
imp 10634 89
imp 2690 10635
imp 10636 89
imp 10637 89
imp 10608 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10606 10652
imp 10653 89
imp 10602 10654
imp 10655 89
= 10032 965
imp 10657 89
all 10658
imp 10659 89
imp 10660 216
= 1124 930
imp 10662 89
all 10663
imp 10664 89
= 10607 1476
imp 10632 1692
imp 10667 89
imp 10668 89
imp 10076 10669
imp 10670 89
imp 10671 89
imp 10666 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10665 10686
imp 10687 89
imp 10661 10688
imp 10689 89
imp 10656 10690
imp 10597 10691
imp 10572 10692
all 10693
all 10694
= 1455 705
= 3039 127
imp 10697 89
all 10698
imp 10699 89
imp 10700 1461
= 128 794
imp 10702 89
all 10703
imp 10704 89
= 1467 1183
imp 3086 1547
imp 10707 89
imp 10708 89
imp 10706 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10705 10723
imp 10724 89
imp 10701 10725
imp 10726 89
= 3039 576
imp 10728 89
all 10729
imp 10730 89
imp 10731 191
= 577 794
imp 10733 89
all 10734
imp 10735 89
= 1578 1183
imp 3086 1621
imp 10738 89
imp 10739 89
imp 10737 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 10736 10754
imp 10755 89
imp 10732 10756
imp 10757 89
+ 1921 1
= 10759 576
imp 10760 89
all 10761
imp 10762 89
imp 10763 216
= 577 1070
imp 10765 89
all 10766
imp 10767 89
= 1578 1184
= 169 3354
imp 10770 89
all 10771
imp 10772 89
imp 10773 772
all 10774
all 10775
* 7137 5
s 10777
= 929 10778
imp 10779 89
all 10780
imp 10781 89
* 1 10778
+ 10783 379
= 17 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10782 10789
imp 10790 89
imp 10791 89
imp 10776 10792
imp 10793 89
imp 10794 89
imp 748 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 1695
imp 10804 89
imp 10805 89
imp 10769 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
imp 10768 10820
imp 10821 89
imp 10764 10822
imp 10823 89
imp 10758 10824
imp 10727 10825
imp 10696 10826
all 10827
all 10828
all 10829
spec 1723 127 2857
spec 10830 112 10831
spec 10695 1 10832
spec 10570 17 10833
spec 10446 5 10834
mp 1908 10835 2857
mp 10337 10836 2857
mp 10315 10837 2857
mp 10290 2857 10838
intro 10839
gen 10840
mp 1910 10265 10841
intro 10842
dne 10843
mp 2031 2857 10844
intro 10845
imp 1648 191
imp 1685 1621
imp 10848 89
imp 10849 89
imp 1650 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 582 10864
imp 10865 89
imp 10847 10866
imp 10867 89
= 1 18
= 13 51
= 680 112
imp 10871 89
all 10872
imp 10873 89
imp 10874 1258
= 113 112
imp 10876 89
all 10877
imp 10878 89
= 1771 527
imp 1820 1315
imp 10881 89
imp 10882 89
imp 1097 10883
imp 10884 89
imp 10885 89
imp 10880 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10879 10900
imp 10901 89
imp 10875 10902
imp 10903 89
imp 10874 1461
imp 1097 1823
imp 10906 89
imp 10907 89
imp 10880 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10879 10922
imp 10923 89
imp 10905 10924
imp 10925 89
= 577 127
imp 10927 89
all 10928
imp 10929 89
imp 10930 2562
= 128 127
imp 10932 89
all 10933
imp 10934 89
= 1467 534
imp 1796 9712
imp 10937 89
imp 10938 89
imp 10936 10939
imp 10940 89
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 10935 10953
imp 10954 89
imp 10931 10955
imp 10956 89
imp 10930 191
imp 1796 9440
imp 10959 89
imp 10960 89
imp 10936 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
imp 10935 10975
imp 10976 89
imp 10958 10977
imp 10978 89
imp 10979 2550
imp 10957 10980
= 929 379
imp 10982 89
all 10983
imp 10984 89
imp 10985 1461
= 2057 705
imp 1503 9820
imp 10988 89
imp 10989 89
imp 10987 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 4930 11004
imp 11005 89
imp 10986 11006
imp 11007 89
imp 10985 191
imp 1503 9577
imp 11010 89
imp 11011 89
imp 10987 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
imp 4930 11026
imp 11027 89
imp 11009 11028
imp 11029 89
imp 11030 104
imp 11008 11031
all 11032
= 2294 112
imp 11034 89
all 11035
imp 11036 89
imp 11037 1461
= 113 527
imp 11039 89
all 11040
imp 11041 89
= 1771 794
imp 6309 1823
imp 11044 89
imp 11045 89
imp 11043 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 11042 11060
imp 11061 89
imp 11038 11062
imp 11063 89
imp 11037 191
imp 6309 1848
imp 11066 89
imp 11067 89
imp 11043 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11042 11082
imp 11083 89
imp 11065 11084
imp 11085 89
imp 11086 104
imp 11064 11087
all 11088
all 11089
spec 1874 17 2857
spec 11090 17 11091
spec 11033 5 11092
spec 10981 51 11093
imp 2567 2562
= 1467 127
imp 1285 9712
imp 11097 89
imp 11098 89
imp 11096 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 650 11113
imp 11114 89
imp 11095 11115
imp 11116 89
subst 11117 112 17 2857 2857
mp 10926 11094 11118
spec 1901 17 2857
mp 10904 11119 11120
subst 5347 5 51 11121 5474
= 231 51
imp 1642 191
imp 1572 11124
imp 9524 191
imp 9497 11126
all 11127
spec 1760 112 2857
spec 11128 168 11129
spec 11125 1 11130
= 7 576
imp 11132 89
all 11133
imp 11134 89
subst 9669 112 17 2857 9671
spec 92 168 2857
subst 11135 17 112 11136 11137
mp 1906 11131 11138
mp 1972 11139 2857
subst 4341 1 0 11140 4350
add0 51
law 11142
subst 11123 0 1 11141 11143
subst 10870 51 5 11122 11144
refl 8
law 11146
subst 10869 8 51 11145 11147
imp 11135 1258
= 1578 127
imp 1614 1315
imp 11151 89
imp 11152 89
imp 1285 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 4388 11170
imp 11171 89
imp 11149 11172
imp 11173 89
= 298 193
refl 168
law 11176
subst 11175 17 112 11136 11177
spec 1901 168 2857
subst 11174 168 298 11178 11179
subst 10868 51 8 11148 11180
mp 2031 2857 11181
intro 11182
mp 10245 10846 11183
intro 11184
dne 11185
mp 2031 2857 11186
intro 11187
= 13 0
imp 1460 191
imp 1503 9440
imp 11191 89
imp 11192 89
imp 1468 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 1466 11207
imp 11208 89
imp 11190 11209
imp 11210 89
imp 11211 191
imp 1460 11212
spec 11128 17 11129
spec 11213 5 11214
mp 1765 11215 2857
mp 1844 11216 2857
subst 5347 5 0 11217 5474
= 2 0
= 113 298
imp 11220 89
all 11221
imp 11222 89
imp 650 4620
imp 1460 11224
= 2294 5
imp 11226 89
all 11227
imp 11228 89
imp 108 11229
imp 9497 11230
all 11231
spec 125 298 2857
spec 11232 17 11233
spec 11225 168 11234
mp 1765 11235 2857
spec 102 17 2857
mp 11223 11236 11237
mp 1906 11131 11238
mp 1972 11239 2857
subst 4341 1 0 11240 4350
add0 0
law 11242
subst 11219 0 1 11241 11243
subst 11189 0 5 11218 11244
subst 10869 8 0 11245 11147
= 1644 5
imp 11247 89
all 11248
imp 11249 89
imp 11250 917
= 8 578
imp 11252 89
all 11253
imp 11254 89
= 919 930
imp 1685 1035
imp 11257 89
imp 11258 89
imp 11256 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11255 11273
imp 11274 89
imp 11251 11275
imp 11276 89
imp 11250 11277
spec 1058 298 2857
spec 11278 168 11279
= 1644 6
imp 11281 89
all 11282
imp 11283 89
imp 4620 11284
spec 175 298 2857
spec 11285 17 11286
mp 1765 11287 2857
mp 1977 11280 11288
subst 10868 0 8 11246 11289
mp 2031 2857 11290
intro 11291
mp 10244 11188 11292
intro 11293
dne 11294
intro 11295
intro 11296
gen 11297
gen 11298
gen 11299
gen 11300
mp 2037 10243 11301
intro 11302
spec 888 1 2857
= 169 17
imp 11305 89
all 11306
imp 11307 89
imp 11308 1258
= 25 17
imp 11310 89
all 11311
imp 11312 89
= 1060 379
imp 1121 1315
imp 11315 89
imp 11316 89
imp 957 11317
imp 11318 89
imp 11319 89
imp 11314 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11313 11334
imp 11335 89
imp 11309 11336
imp 11337 89
* 52 51
= 11339 1
+ 5 0
= 11341 5
+ 17 0
= 11343 17
= 1310 5
imp 11345 10904
imp 913 11346
imp 1437 11347
imp 1437 11348
imp 11344 11349
+ 112 0
= 11351 112
= 929 1001
imp 11353 89
all 11354
imp 11355 89
+ 1006 379
= 17 11357
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 11356 11362
imp 11363 89
imp 11364 89
imp 999 11365
imp 11366 89
imp 11367 89
imp 748 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
= 577 1001
imp 11377 89
all 11378
imp 11379 89
+ 1006 127
= 17 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11380 11386
imp 11387 89
imp 11388 89
imp 999 11389
imp 11390 89
imp 11391 89
imp 748 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 10930 1258
imp 1538 1315
imp 11402 89
imp 11403 89
imp 1796 11404
imp 11405 89
imp 11406 89
imp 10936 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 10935 11421
imp 11422 89
imp 11401 11423
imp 11424 89
imp 1311 11425
imp 913 11426
imp 11400 11427
imp 11376 11428
imp 11352 11429
all 11430
+ 127 0
= 11432 127
imp 10985 1258
imp 2120 1315
imp 11435 89
imp 11436 89
imp 1503 11437
imp 11438 89
imp 11439 89
imp 10987 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
imp 4930 11454
imp 11455 89
imp 11434 11456
imp 11457 89
imp 1311 11458
imp 913 11459
imp 992 11460
imp 1285 11461
imp 11433 11462
all 11463
all 11464
= 2294 527
imp 11466 89
all 11467
imp 11468 89
imp 11469 1258
= 1131 527
imp 11471 89
all 11472
imp 11473 89
= 1136 794
imp 1211 1315
imp 11476 89
imp 11477 89
imp 6309 11478
imp 11479 89
imp 11480 89
imp 11475 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11474 11495
imp 11496 89
imp 11470 11497
imp 11498 89
imp 1311 11499
imp 1026 11500
imp 1121 11501
imp 957 11502
imp 11314 11503
all 11504
all 11505
all 11506
= 1124 534
imp 11508 89
all 11509
imp 11510 89
imp 11511 1129
= 2649 534
imp 11513 89
all 11514
imp 11515 89
= 2654 921
imp 2714 1217
imp 11518 89
imp 11519 89
imp 1174 11520
imp 11521 89
imp 11522 89
imp 11517 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11516 11537
imp 11538 89
imp 11512 11539
imp 11540 89
imp 1123 11541
imp 1026 11542
imp 1820 11543
imp 1097 11544
imp 10880 11545
all 11546
all 11547
all 11548
all 11549
= 2642 527
imp 11551 89
all 11552
imp 11553 89
imp 11554 1129
= 1131 705
imp 11556 89
all 11557
imp 11558 89
= 1136 1062
imp 2690 1220
imp 11561 89
imp 11562 89
imp 11560 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11559 11577
imp 11578 89
imp 11555 11579
imp 11580 89
imp 1123 11581
imp 1026 11582
imp 1121 11583
imp 1796 11584
imp 9369 11585
all 11586
all 11587
all 11588
all 11589
all 11590
spec 1252 5 2857
spec 11591 5 11592
spec 11550 51 11593
spec 11507 0 11594
spec 11465 1 11595
spec 11431 1 11596
spec 11350 51 11597
add0 5
law 11599
mp 11342 11598 11600
mp 843 11601 2857
mp 843 11602 2857
mp 787 11603 2857
* 5 51
* 11605 51
= 11606 1
spec 53 1 2857
= 11606 52
refl 11339
law 11610
subst 11609 52 1 11608 11611
subst 11607 52 1 11608 11612
mp 11340 11604 11613
mp 11338 2857 11614
intro 11615
gen 11616
mp 887 11304 11617
intro 11618
dne 11619
gen 11620
mp 1902 11303 11621
intro 11622
imp 3461 89
all 11624
spec 888 127 2857
imp 1026 89
all 11627
spec 888 17 2857
= 379 127
= 69 193
imp 11631 89
all 11632
= 59 0
imp 11634 89
spec 198 59 2857
= 0 59
spec 4048 59 4049
= 231 148
imp 11639 89
all 11640
imp 11641 89
imp 244 11642
imp 508 11643
spec 251 5 2857
spec 11644 1 11645
spec 3028 5 3029
mp 1820 11647 2857
mp 240 11646 11648
imp 3325 244
spec 1726 112 2857
spec 11650 1 11651
mp 1026 11652 2857
mp 244 11649 11653
mp 248 11638 11654
= 1 69
refl 59
law 11657
subst 11656 59 0 2857 11658
mp 11637 11655 11659
intro 11660
mp 11635 11636 11661
= 527 379
* 527 193
* 379 193
= 11664 11665
* 534 193
= 11667 11664
= 534 527
imp 11668 11669
* 705 193
= 11671 221
= 705 5
imp 11672 11673
all 11674
spec 229 527 2857
spec 11675 379 11676
spec 11670 1 11677
* 534 1
* 527 1
= 11679 11680
* 534 363
= 11682 1
* 69 527
* 379 69
* 363 534
= 11686 1
* 69 379
* 363 527
= 11689 1
* 17 379
* 5 11691
* 527 363
= 1 11693
= 11693 1
* 379 3958
* 527 3947
= 11697 1
* 379 17
* 5 11699
* 527 112
* 17 11701
= 11702 70
* 1 527
= 11680 11704
spec 66 379 2857
spec 11705 17 11706
refl 11700
law 11708
subst 11703 11699 11691 11707 11709
* 6864 17
* 17 527
* 11712 1
* 17 11680
= 11713 11714
spec 3966 379 3967
spec 11715 17 11716
* 2995 17
* 2940 112
= 11719 3974
spec 11705 5 11706
refl 11718
law 11722
subst 11720 2995 6864 11721 11723
= 1 11719
* 2940 1
* 527 70
= 11726 11727
* 4225 1
* 534 59
= 11729 11730
all 11731
spec 86 379 2857
spec 11732 5 11733
spec 11728 17 11734
subst 11725 11718 11696 11735 11723
subst 11698 11718 11711 11724 11736
subst 11698 11711 11700 11717 11737
subst 11698 11700 11692 11710 11738
= 11693 11680
refl 11685
law 11741
subst 11740 69 3958 3977 11742
subst 11695 11696 11692 11739 11743
subst 11694 11685 11692 11744 11742
* 3958 379
spec 3962 379 3968
= 11689 11704
refl 11688
law 11749
subst 11748 69 3958 3977 11750
subst 11690 11746 11692 11747 11751
subst 11690 11692 11685 11745 11752
= 1 11689
= 2294 1478
imp 11755 89
all 11756
imp 11757 89
+ 1483 527
= 17 11759
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 11758 11764
imp 11765 89
imp 11766 89
imp 1475 11767
imp 11768 89
imp 11769 89
imp 748 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
= 10413 705
imp 3043 2647
imp 3110 2720
imp 11781 89
imp 11782 89
imp 3086 11783
imp 11784 89
imp 11785 89
imp 3051 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
imp 3049 11800
imp 11801 89
imp 11780 11802
imp 11803 89
imp 3177 3044
imp 3245 3116
imp 11806 89
imp 11807 89
imp 3221 11808
imp 11809 89
imp 11810 89
imp 3186 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 3184 11825
imp 11826 89
imp 11805 11827
imp 11828 89
+ 705 379
= 11830 794
= 1124 1186
imp 11832 89
all 11833
imp 11834 89
+ 1191 534
= 17 11836
imp 11837 89
all 11838
imp 11839 89
imp 11840 89
imp 11835 11841
imp 11842 89
imp 11843 89
imp 1182 11844
imp 11845 89
imp 11846 89
imp 748 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
all 11853
imp 11854 89
* 253 527
= 11856 127
imp 3461 11857
imp 11778 11858
imp 11855 11859
imp 11831 11860
imp 11829 11861
imp 3337 3178
imp 3405 3251
imp 11864 89
imp 11865 89
imp 3381 11866
imp 11867 89
imp 11868 89
imp 3346 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 3344 11883
imp 11884 89
imp 11863 11885
imp 11886 89
+ 794 527
= 11888 921
= 2642 1149
imp 11890 89
all 11891
imp 11892 89
+ 1154 705
= 17 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11893 11899
imp 11900 89
imp 11901 89
imp 1145 11902
imp 11903 89
imp 11904 89
imp 748 11905
imp 11906 89
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
= 2121 379
imp 4869 11914
imp 1211 11915
imp 11913 11916
imp 11889 11917
imp 11887 11918
all 11919
imp 3473 3338
imp 3541 3411
imp 11922 89
imp 11923 89
imp 3517 11924
imp 11925 89
imp 11926 89
imp 3482 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 3480 11941
imp 11942 89
imp 11921 11943
imp 11944 89
+ 921 534
= 11946 1062
imp 3027 1213
imp 2714 11948
imp 2690 11949
imp 11947 11950
imp 11945 11951
all 11952
all 11953
imp 3584 3474
imp 3652 3547
imp 11956 89
imp 11957 89
imp 3628 11958
imp 11959 89
imp 11960 89
imp 3592 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
imp 3590 11975
imp 11976 89
imp 11955 11977
imp 11978 89
imp 3110 3572
imp 3086 11980
imp 3051 11981
imp 11979 11982
all 11983
all 11984
all 11985
= 3685 1146
imp 11987 89
all 11988
imp 11989 89
imp 11990 1129
= 7970 1175
imp 11992 89
all 11993
imp 11994 89
+ 2335 112
= 11996 2312
= 577 3603
imp 11998 89
all 11999
imp 12000 89
+ 3608 127
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12001 12007
imp 12008 89
imp 12009 89
imp 3600 12010
imp 12011 89
imp 12012 89
imp 748 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
imp 12021 1217
imp 12022 89
imp 12023 89
imp 3731 12024
imp 12025 89
imp 12026 89
imp 11997 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
all 12033
imp 12034 89
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 11995 12041
imp 12042 89
imp 11991 12043
imp 12044 89
imp 3245 1443
imp 3221 12046
imp 3186 12047
imp 12045 12048
all 12049
all 12050
all 12051
all 12052
= 7046 527
imp 12054 89
all 12055
imp 12056 89
imp 12057 1129
= 1131 1138
imp 12059 89
all 12060
imp 12061 89
= 1136 2319
= 169 6498
imp 12064 89
all 12065
imp 12066 89
imp 12067 772
all 12068
all 12069
s 3593
* 12071 5
s 12072
= 929 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 379
= 17 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
imp 12086 89
imp 12070 12087
imp 12088 89
imp 12089 89
imp 748 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 1220
imp 12099 89
imp 12100 89
imp 12063 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
all 12113
imp 12114 89
imp 12062 12115
imp 12116 89
imp 12058 12117
imp 12118 89
= 1060 1175
imp 3381 1444
imp 12120 12121
imp 12119 12122
all 12123
all 12124
all 12125
all 12126
all 12127
spec 1453 705 2857
spec 12128 534 12129
spec 12053 379 12130
spec 11986 127 12131
spec 11954 112 12132
spec 11920 17 12133
spec 11862 5 12134
mp 11804 12135 2857
mp 11779 12136 2857
mp 11778 12137 2857
mp 1796 12138 2857
mp 992 12139 2857
subst 11754 11688 112 12140 11750
subst 5124 11688 11685 11753 12141
* 253 534
= 12143 127
imp 3461 12144
imp 11778 12145
imp 11855 12146
imp 11831 12147
imp 3275 12148
= 1212 379
imp 4869 12150
imp 1211 12151
imp 11913 12152
imp 11889 12153
imp 3435 12154
all 12155
imp 3027 2716
imp 2714 12157
imp 2690 12158
imp 11947 12159
imp 3571 12160
all 12161
all 12162
= 921 0
imp 3584 12164
* 59 1175
= 12166 17
imp 12167 89
imp 1026 12168
imp 12169 89
imp 12170 89
imp 3652 12171
imp 12172 89
imp 12173 89
imp 3628 12174
imp 12175 89
imp 12176 89
imp 3592 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 3590 12191
imp 12192 89
imp 12165 12193
imp 12194 89
imp 1026 3112
imp 3110 12196
imp 3086 12197
imp 3051 12198
imp 12195 12199
all 12200
all 12201
all 12202
spec 12053 527 12130
spec 12203 127 12204
spec 12163 112 12205
spec 12156 17 12206
spec 12149 5 12207
mp 3140 12208 2857
mp 11779 12209 2857
mp 11778 12210 2857
mp 1796 12211 2857
mp 992 12212 2857
subst 11687 112 11685 12142 12213
* 5 11712
= 1 11686
* 3958 527
spec 3962 527 3968
* 1 534
= 11686 12219
refl 11684
law 12221
subst 12220 69 3958 3977 12222
subst 11687 12217 12215 12218 12223
subst 12216 11684 12215 12224 12222
* 527 3958
* 534 3947
= 12227 1
* 5 2940
* 17 2935
= 12230 70
= 11679 12219
spec 66 527 2857
spec 12232 17 12233
refl 12229
law 12235
subst 12231 2940 11712 12234 12236
* 7014 17
* 6996 1
* 17 11679
= 12239 12240
spec 3966 527 3967
spec 12241 17 12242
* 4198 17
* 534 17
* 12245 112
= 12246 3974
spec 12232 5 12233
refl 12244
law 12249
subst 12247 4198 7014 12248 12250
= 1 12246
* 12245 1
* 534 70
= 12253 12254
* 4252 1
* 705 59
= 12256 12257
all 12258
spec 86 527 2857
spec 12259 5 12260
spec 12255 17 12261
subst 12252 12244 12226 12262 12250
subst 12228 12244 12238 12251 12263
subst 12228 12238 12229 12243 12264
subst 12228 12229 12215 12237 12265
= 11682 11679
* 527 69
refl 12268
law 12269
subst 12267 69 3958 3977 12270
subst 11683 12226 12215 12266 12271
subst 11683 12215 11684 12225 12272
subst 11683 11684 11685 12214 12273
subst 11681 69 193 2857 12274
mp 11666 11678 12275
mp 11663 2857 12276
intro 12277
gen 12278
mp 11633 11662 12279
intro 12280
dne 12281
mp 11630 2857 12282
intro 12283
gen 12284
mp 11628 11629 12285
intro 12286
dne 12287
mp 4180 2857 12288
intro 12289
gen 12290
mp 11625 11626 12291
intro 12292
dne 12293
mp 4155 2857 12294
intro 12295
gen 12296
mp 11625 11626 12297
intro 12298
dne 12299
mp 37 2857 12300
intro 12301
gen 12302
mp 1769 10260 12303
intro 12304
dne 12305
mp 104 2857 12306
intro 12307
spec 11213 1 11214
mp 1765 12309 2857
mp 1869 12310 2857
subst 4341 1 0 12311 4350
subst 2550 0 1 12312 11217
mp 104 2857 12313
intro 12314
mp 10244 12308 12315
intro 12316
dne 12317
intro 12318
intro 12319
gen 12320
gen 12321
gen 12322
gen 12323
mp 1875 11623 12324
intro 12325
mp 1732 2857 2857
intro 12327
intro 12328
mp 1755 2857 12329
intro 12330
dne 12331
mp 1731 12332 2857
intro 12333
intro 12334
gen 12335
gen 12336
gen 12337
mp 1761 12326 12338
intro 12339
imp 1368 244
all 12341
imp 1726 12342
all 12343
imp 913 244
all 12345
ind 1726
mp 913 5055 2857
subst 4341 1 51 12348 4350
spec 235 0 2857
subst 244 51 1 12349 12350
intro 12351
gen 12352
mp 12346 12347 12353
= 169 965
imp 12355 89
all 12356
imp 12357 89
imp 12358 772
all 12359
all 12360
* 1643 5
s 12362
= 680 12363
imp 12364 89
all 12365
imp 12366 89
* 1 12363
+ 12368 112
= 17 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 12367 12374
imp 12375 89
imp 12376 89
imp 12361 12377
imp 12378 89
imp 12379 89
imp 748 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
= 5 303
imp 12389 89
imp 1026 12390
imp 12391 89
imp 12392 89
all 12393
imp 12394 89
imp 12388 12395
spec 1412 5 2857
spec 12396 1 12397
mp 1368 12398 2857
subst 5347 5 1403 2857 5474
= 231 583
imp 12401 89
all 12402
imp 12403 89
imp 244 12404
imp 4384 12405
spec 251 168 2857
spec 12406 1 12407
spec 235 17 2857
mp 4380 12408 12409
spec 3033 1 2857
mp 1402 12411 2857
mp 244 12410 12412
subst 244 1403 5 12400 12413
intro 12414
mp 1404 2857 2857
intro 12416
intro 12417
mp 1406 2857 12418
intro 12419
dne 12420
mp 1404 12415 12421
intro 12422
mp 1402 2857 2857
intro 12424
intro 12425
mp 1406 2857 12426
intro 12427
dne 12428
mp 1402 12423 12429
intro 12430
mp 1407 12431 2857
mp 240 2857 12432
intro 12433
gen 12434
mp 1409 12399 12435
intro 12436
dne 12437
intro 12438
gen 12439
intro 12440
gen 12441
mp 12344 12354 12442
mp 1727 12340 12443
intro 12444
imp 10405 9632
imp 9876 9644
imp 12447 89
imp 12448 89
imp 9574 12449
imp 12450 89
imp 12451 89
imp 10412 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 10411 12466
imp 12467 89
imp 12446 12468
imp 12469 89
+ 112 17
= 12471 0
imp 10536 12472
* 59 8519
= 12474 17
imp 12475 89
imp 1026 12476
imp 12477 89
imp 12478 89
imp 10508 12479
imp 12480 89
imp 12481 89
imp 9945 12482
imp 12483 89
imp 12484 89
imp 10542 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 10541 12499
imp 12500 89
imp 12473 12501
imp 12502 89
imp 10660 9252
* 59 2159
= 12505 17
imp 12506 89
imp 1026 12507
imp 12508 89
imp 12509 89
imp 10632 12510
imp 12511 89
imp 12512 89
imp 10076 12513
imp 12514 89
imp 12515 89
imp 10666 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
imp 10665 12530
imp 12531 89
imp 12504 12532
imp 12533 89
* 578 1
* 1000 12535
* 12536 919
* 965 17
= 12537 12538
* 930 112
s 12540
+ 12541 1
= 12542 10150
imp 12543 89
all 12544
imp 12545 89
+ 10155 12540
= 17 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 12554 89
imp 10148 12555
imp 12556 89
imp 12557 89
imp 748 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
* 1070 127
s 12567
+ 12568 1
= 12569 1923
imp 12570 89
all 12571
imp 12572 89
+ 1928 12567
= 17 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12573 12579
imp 12580 89
imp 12581 89
imp 1920 12582
imp 12583 89
imp 12584 89
imp 748 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
* 1511 379
s 12594
+ 12595 1
= 12596 1589
imp 12597 89
all 12598
imp 12599 89
+ 1594 12594
= 17 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12600 12606
imp 12607 89
imp 12608 89
imp 1586 12609
imp 12610 89
imp 12611 89
imp 748 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
+ 844 578
= 12621 965
+ 965 844
= 12623 930
* 1476 527
s 12625
+ 12626 1
= 12627 1660
imp 12628 89
all 12629
imp 12630 89
+ 1665 12625
= 17 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12631 12637
imp 12638 89
imp 12639 89
imp 1657 12640
imp 12641 89
imp 12642 89
imp 748 12643
imp 12644 89
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
= 680 1923
imp 12652 89
all 12653
imp 12654 89
+ 1928 112
= 17 12656
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
imp 12655 12661
imp 12662 89
imp 12663 89
imp 1920 12664
imp 12665 89
imp 12666 89
imp 748 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
* 12538 1
* 12676 1686
= 12677 12540
= 10759 930
imp 12679 89
all 12680
imp 12681 89
= 1686 0
imp 12682 12683
= 2642 1070
imp 12685 89
all 12686
imp 12687 89
+ 1476 112
= 12689 1184
= 577 10051
imp 12691 89
all 12692
imp 12693 89
+ 10056 127
= 17 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12694 12700
imp 12701 89
imp 12702 89
imp 10049 12703
imp 12704 89
imp 12705 89
imp 748 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
* 59 2058
= 12715 17
imp 12716 89
imp 1026 12717
imp 12718 89
imp 12719 89
imp 12714 12720
imp 12721 89
imp 12722 89
imp 10803 12723
imp 12724 89
imp 12725 89
imp 12690 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
all 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
all 12738
imp 12739 89
imp 12688 12740
imp 12741 89
imp 12684 12742
imp 12743 89
imp 12678 12744
imp 12675 12745
imp 12620 12746
imp 12651 12747
imp 12624 12748
+ 930 965
= 12750 1070
* 1184 534
s 12752
+ 12753 1
= 12754 9549
imp 12755 89
all 12756
imp 12757 89
+ 9554 12752
= 17 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12758 12764
imp 12765 89
imp 12766 89
imp 9547 12767
imp 12768 89
imp 12769 89
imp 748 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
= 680 1589
imp 12779 89
all 12780
imp 12781 89
+ 1594 112
= 17 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12782 12788
imp 12789 89
imp 12790 89
imp 1586 12791
imp 12792 89
imp 12793 89
imp 748 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
= 9639 12567
+ 1587 1
= 12804 1070
imp 12805 89
all 12806
imp 12807 89
= 2043 0
imp 12808 12809
= 3039 1511
imp 12811 89
all 12812
imp 12813 89
+ 1184 112
= 12815 1147
= 169 3490
imp 12817 89
all 12818
imp 12819 89
imp 12820 772
all 12821
all 12822
* 7292 5
s 12824
= 929 12825
imp 12826 89
all 12827
imp 12828 89
* 1 12825
+ 12830 379
= 17 12831
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12829 12836
imp 12837 89
imp 12838 89
imp 12823 12839
imp 12840 89
imp 12841 89
imp 748 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
= 577 10778
imp 12851 89
all 12852
imp 12853 89
+ 10783 127
= 17 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12854 12860
imp 12861 89
imp 12862 89
imp 10776 12863
imp 12864 89
imp 12865 89
imp 748 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
all 12872
imp 12873 89
* 59 2151
= 12875 17
imp 12876 89
imp 1026 12877
imp 12878 89
imp 12879 89
imp 12874 12880
imp 12881 89
imp 12882 89
imp 12850 12883
imp 12884 89
imp 12885 89
imp 12816 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
all 12898
imp 12899 89
imp 12814 12900
imp 12901 89
imp 12810 12902
imp 12903 89
imp 12803 12904
imp 12802 12905
imp 9876 12906
imp 12778 12907
imp 12751 12908
all 12909
+ 1070 930
= 12911 1511
= 680 1660
imp 12913 89
all 12914
imp 12915 89
+ 1665 112
= 17 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12916 12922
imp 12923 89
imp 12924 89
imp 1657 12925
imp 12926 89
imp 12927 89
imp 748 12928
imp 12929 89
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
all 12934
imp 12935 89
+ 1658 1
= 12937 1511
imp 12938 89
all 12939
imp 12940 89
= 8519 0
imp 12941 12942
= 3173 1476
imp 12944 89
all 12945
imp 12946 89
+ 1147 112
= 12948 2663
= 169 3601
imp 12950 89
all 12951
imp 12952 89
imp 12953 772
all 12954
all 12955
* 7495 5
s 12957
= 929 12958
imp 12959 89
all 12960
imp 12961 89
* 1 12958
+ 12963 379
= 17 12964
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
imp 12962 12969
imp 12970 89
imp 12971 89
imp 12956 12972
imp 12973 89
imp 12974 89
imp 748 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
= 577 12825
imp 12984 89
all 12985
imp 12986 89
+ 12830 127
= 17 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12987 12993
imp 12994 89
imp 12995 89
imp 12823 12996
imp 12997 89
imp 12998 89
imp 748 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
* 59 8591
= 13008 17
imp 13009 89
imp 1026 13010
imp 13011 89
imp 13012 89
imp 13007 13013
imp 13014 89
imp 13015 89
imp 12983 13016
imp 13017 89
imp 13018 89
imp 12949 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 12947 13033
imp 13034 89
imp 12943 13035
imp 13036 89
imp 12475 13037
imp 12936 13038
imp 10508 13039
imp 9945 13040
imp 12912 13041
all 13042
all 13043
+ 6491 1
= 13045 1476
imp 13046 89
all 13047
imp 13048 89
= 2159 0
imp 13049 13050
= 3333 1184
imp 13052 89
all 13053
imp 13054 89
+ 2663 112
= 13056 3059
= 169 3704
imp 13058 89
all 13059
imp 13060 89
imp 13061 772
all 13062
all 13063
* 7624 5
s 13065
= 929 13066
imp 13067 89
all 13068
imp 13069 89
* 1 13066
+ 13071 379
= 17 13072
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 13070 13077
imp 13078 89
imp 13079 89
imp 13064 13080
imp 13081 89
imp 13082 89
imp 748 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
= 577 12958
imp 13092 89
all 13093
imp 13094 89
+ 12963 127
= 17 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
imp 13095 13101
imp 13102 89
imp 13103 89
imp 12956 13104
imp 13105 89
imp 13106 89
imp 748 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
* 59 2068
= 13116 17
imp 13117 89
imp 1026 13118
imp 13119 89
imp 13120 89
imp 13115 13121
imp 13122 89
imp 13123 89
imp 13091 13124
imp 13125 89
imp 13126 89
imp 13057 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13055 13141
imp 13142 89
imp 13051 13143
imp 13144 89
imp 12506 13145
imp 1026 13146
imp 10632 13147
imp 10076 13148
imp 10666 13149
all 13150
all 13151
all 13152
+ 6520 1
= 13154 1184
imp 13155 89
all 13156
imp 13157 89
imp 13158 1129
= 3469 1147
imp 13160 89
all 13161
imp 13162 89
+ 3059 112
= 13164 3194
= 169 12071
imp 13166 89
all 13167
imp 13168 89
imp 13169 772
all 13170
all 13171
s 3601
* 13173 5
s 13174
= 929 13175
imp 13176 89
all 13177
imp 13178 89
* 1 13175
+ 13180 379
= 17 13181
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 13179 13186
imp 13187 89
imp 13188 89
imp 13172 13189
imp 13190 89
imp 13191 89
imp 748 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
= 577 13066
imp 13201 89
all 13202
imp 13203 89
+ 13071 127
= 17 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13204 13210
imp 13211 89
imp 13212 89
imp 13064 13213
imp 13214 89
imp 13215 89
imp 748 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 1217
imp 13225 89
imp 13226 89
imp 13200 13227
imp 13228 89
imp 13229 89
imp 13165 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
all 13242
imp 13243 89
imp 13163 13244
imp 13245 89
imp 13159 13246
imp 13247 89
imp 1123 13248
imp 1026 13249
imp 12714 13250
imp 10803 13251
imp 12690 13252
all 13253
all 13254
all 13255
all 13256
= 1060 1147
+ 6552 1
= 13259 527
imp 13260 89
all 13261
imp 13262 89
imp 13263 1129
= 1131 2663
imp 13265 89
all 13266
imp 13267 89
= 1136 3354
s 3696
= 169 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 772
all 13275
all 13276
s 3704
* 13278 5
s 13279
= 929 13280
imp 13281 89
all 13282
imp 13283 89
* 1 13280
+ 13285 379
= 17 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 13284 13291
imp 13292 89
imp 13293 89
imp 13277 13294
imp 13295 89
imp 13296 89
imp 748 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
imp 13305 1220
imp 13306 89
imp 13307 89
imp 13269 13308
imp 13309 89
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
imp 13268 13322
imp 13323 89
imp 13264 13324
imp 13325 89
imp 1123 13326
imp 1026 13327
imp 1121 13328
imp 12850 13329
imp 13258 13330
all 13331
all 13332
all 13333
all 13334
all 13335
spec 1252 965 2857
spec 13336 844 13337
spec 13257 919 13338
spec 13153 578 13339
spec 13044 12538 13340
spec 12910 1000 13341
spec 12749 12535 13342
= 12623 1
+ 844 379
s 13345
+ 965 527
s 13347
= 13348 193
refl 13346
law 13350
subst 13349 13345 534 2857 13351
+ 51 2360
+ 51 13353
= 1 13348
= 13348 1
+ 13353 51
+ 51 5694
+ 13358 51
= 13359 1
+ 2360 51
+ 51 13361
+ 5694 51
+ 51 13363
= 13364 231
= 13363 1
+ 51 527
+ 379 13367
+ 527 231
+ 51 1131
= 13369 13370
+ 534 8
+ 5 2649
= 13372 13373
all 13374
spec 34 379 2857
spec 13375 51 13376
spec 13371 527 13377
+ 527 51
+ 379 13379
+ 534 51
+ 527 13381
= 13382 1131
+ 1 534
= 2649 13384
spec 15 527 2857
spec 13385 51 13386
refl 13380
law 13388
subst 13383 13379 13367 13387 13389
+ 5694 1
+ 527 2649
= 13391 13392
+ 534 5
+ 13394 1
= 13395 13372
all 13396
spec 23 379 2857
spec 13397 527 13398
spec 13393 51 13399
subst 13366 13380 13368 13390 13400
subst 13366 13368 13353 13378 13401
refl 13362
law 13403
subst 13365 13361 13353 13402 13404
+ 13358 1
+ 51 13391
= 13406 13407
+ 51 5
+ 13409 1
+ 51 8
= 13410 13411
all 13412
spec 23 51 2857
spec 13413 2360 13414
spec 13408 51 13415
subst 13360 13362 13354 13405 13416
s 13353
= 1 13359
+ 13353 0
s 13420
+ 13358 0
s 13422
= 13423 193
add0 13353
law 13425
refl 13421
law 13427
subst 13424 13420 13353 13426 13428
addS 13353 0
law 13430
subst 13360 13421 13418 13429 13431
refl 13357
law 13433
subst 13419 13357 13418 13432 13434
= 13347 1
+ 13367 379
+ 51 534
+ 13438 527
= 13439 1
+ 51 2043
+ 51 8519
= 13442 231
spec 13385 379 13386
refl 13441
law 13445
subst 13443 2043 2360 13444 13446
+ 13438 1
+ 51 2649
= 13448 13449
spec 13413 527 13414
spec 13450 379 13451
subst 13440 13441 13353 13447 13452
= 13347 9096
= 965 1
= 1 13381
= 13381 1
+ 527 0
s 13458
+ 534 0
s 13460
= 13461 193
add0 527
law 13463
refl 13459
law 13465
subst 13462 13458 527 13464 13466
addS 527 0
law 13468
subst 13457 13459 844 13467 13469
refl 13379
law 13471
subst 13456 13379 844 13470 13472
subst 13455 13379 13367 13387 13473
refl 13345
law 13475
subst 13454 844 13367 13474 13476
subst 13436 13437 13353 13453 13477
subst 13349 13345 13353 13478 13351
subst 13356 13418 13357 13435 13479
subst 13356 13357 13354 13417 13480
subst 13355 13346 13354 13481 13351
+ 51 379
+ 13367 13483
+ 13438 13367
= 13485 1
+ 527 13483
+ 51 13487
+ 534 13367
+ 51 13489
= 13490 231
= 13489 1
+ 534 231
= 13493 13449
+ 705 8
+ 5 2796
= 13495 13496
all 13497
spec 34 527 2857
spec 13498 51 13499
spec 13494 379 13500
subst 13492 13441 13353 13447 13501
refl 13488
law 13503
subst 13491 13487 13353 13502 13504
spec 13450 13483 13451
subst 13486 13488 13354 13505 13506
+ 13367 578
+ 13438 844
= 13509 13448
= 844 1
+ 379 51
spec 9097 51 9098
= 1 13379
= 13379 1
+ 379 0
s 13516
= 13459 193
add0 379
law 13519
refl 13517
law 13521
subst 13518 13516 379 13520 13522
addS 379 0
law 13524
subst 13515 13517 578 13523 13525
refl 13512
law 13527
subst 13514 13512 578 13526 13528
subst 13511 13512 13483 13513 13529
refl 13508
law 13531
subst 13510 578 13483 13530 13532
+ 1 844
= 12623 13534
refl 12621
law 13536
subst 13535 844 13367 13474 13537
subst 13344 13508 13484 13533 13538
subst 13344 13484 13354 13507 13539
subst 13344 13354 13346 13482 13540
subst 13344 13346 965 13352 13541
mp 12622 13343 13542
* 1476 112
s 13544
+ 13545 1
= 13546 1660
imp 13547 89
all 13548
imp 13549 89
+ 1665 13544
= 17 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
imp 13550 13556
imp 13557 89
imp 13558 89
imp 1657 13559
imp 13560 89
imp 13561 89
imp 748 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 7913 13570
spec 884 534 2857
spec 13571 17 13572
mp 1796 13573 2857
mp 12620 13543 13574
* 1511 112
s 13576
+ 13577 1
= 13578 1589
imp 13579 89
all 13580
imp 13581 89
+ 1594 13576
= 17 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13590 89
imp 1586 13591
imp 13592 89
imp 13593 89
imp 748 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 3027 13602
spec 884 527 2857
spec 13603 5 13604
mp 1820 13605 2857
mp 12593 13575 13606
* 1070 112
s 13608
+ 13609 1
= 13610 1923
imp 13611 89
all 13612
imp 13613 89
+ 1928 13608
= 17 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 13614 13620
imp 13621 89
imp 13622 89
imp 1920 13623
imp 13624 89
imp 13625 89
imp 748 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
imp 4869 13634
spec 884 379 2857
spec 13635 1 13636
mp 3461 13637 2857
mp 12566 13607 13638
* 12538 1000
* 13640 1686
= 13641 1
* 5 12535
* 13643 127
* 844 13644
* 1000 1
* 13646 112
* 578 13647
+ 13645 13648
* 17 1000
* 13650 379
* 965 13651
* 12538 5
* 13653 127
* 844 13654
+ 13652 13655
= 13656 1
* 844 17
* 578 17
+ 13658 13659
* 965 112
* 844 112
+ 13661 13662
* 193 112
= 13663 13664
= 1 705
= 1 13347
subst 13667 13345 534 2857 13476
refl 534
law 13669
subst 13666 534 13345 13668 13670
= 13663 1
+ 11691 11712
+ 17 13673
+ 17 13674
* 13346 17
* 13348 112
= 1 13677
= 13677 1
* 13354 17
+ 51 13358
* 13681 112
= 13682 1
* 51 17
* 13353 17
+ 13684 13685
* 51 112
* 13358 112
+ 13687 13688
= 13689 1
+ 17 13685
+ 112 13688
= 13692 113
= 13688 1
* 2360 17
+ 13684 13695
* 5694 112
+ 13687 13697
= 13698 1
+ 17 13695
+ 112 13697
= 13701 113
= 13697 1
+ 11699 2940
+ 11701 2935
= 13705 1
+ 11691 2940
* 112 527
+ 13708 2935
+ 13708 1
= 13709 13710
refl 13707
law 13712
subst 13711 2940 11712 12234 13713
+ 1 2935
= 13705 13715
refl 13704
law 13717
subst 13716 11699 11691 11707 13718
subst 13706 13707 13673 13714 13719
* 5694 1
+ 11680 11679
= 13721 13722
* 13394 1
+ 11679 59
= 13724 13725
all 13726
spec 80 379 2857
spec 13727 527 13728
spec 13723 17 13729
subst 13703 13704 13673 13720 13730
refl 13700
law 13732
subst 13702 13695 13673 13731 13733
+ 1 13697
= 13698 13735
spec 56 17 2857
refl 13696
law 13738
subst 13736 13684 17 13737 13739
subst 13699 13700 13674 13734 13740
* 13358 1
+ 55 13721
= 13742 13743
* 13409 1
+ 55 59
= 13745 13746
all 13747
spec 80 51 2857
spec 13748 2360 13749
spec 13744 17 13750
subst 13694 13696 13674 13741 13751
refl 13691
law 13753
subst 13693 13685 13674 13752 13754
+ 1 13688
= 13689 13756
refl 13686
law 13758
subst 13757 13684 17 13737 13759
subst 13690 13691 13675 13755 13760
* 13681 1
+ 55 13742
= 13762 13763
spec 13748 13353 13749
spec 13764 17 13765
subst 13683 13686 13675 13761 13766
= 13677 3974
refl 13676
law 13769
subst 13768 13346 13354 13481 13770
subst 13679 13680 13675 13767 13771
subst 13678 13676 13675 13772 13770
+ 17 11712
+ 17 11691
+ 13774 13775
* 112 534
+ 112 13777
+ 112 13708
+ 13778 13779
= 13780 1
+ 11712 13775
+ 17 13782
+ 13777 13779
+ 112 13784
= 13785 113
= 13784 1
+ 11712 11691
+ 17 13788
+ 13777 13708
+ 112 13790
= 13791 113
+ 13777 1
+ 1 13777
= 13793 13794
spec 15 11712 2857
spec 13795 11691 13796
refl 13789
law 13798
subst 13792 13788 13673 13797 13799
+ 13777 113
+ 112 13793
= 13801 13802
* 127 705
+ 13804 8
+ 13804 1
+ 5 13806
= 13805 13807
all 13808
spec 34 11712 2857
spec 13809 17 13810
spec 13803 11691 13811
subst 13787 13789 13674 13800 13812
refl 13783
law 13814
subst 13786 13782 13674 13813 13815
+ 13778 1
= 13817 13802
+ 127 5
+ 13819 1
+ 127 8
= 13820 13821
all 13822
spec 23 17 2857
spec 13823 11712 13824
spec 13818 13775 13825
subst 13781 13783 13675 13816 13826
+ 13774 13659
+ 13778 13662
= 13829 13817
= 13662 1
* 13483 17
* 13367 112
= 13833 1
+ 13684 11699
+ 13687 11701
= 13836 1
+ 17 11699
+ 112 11701
= 13839 113
refl 13838
law 13841
subst 13840 11699 11691 11707 13842
+ 1 11701
= 13836 13844
refl 13835
law 13846
subst 13845 13684 17 13737 13847
subst 13837 13838 13775 13843 13848
* 13367 1
+ 55 11680
= 13850 13851
spec 13748 379 13749
spec 13852 17 13853
subst 13834 13835 13775 13849 13854
= 13662 3974
refl 13659
law 13857
subst 13856 578 13483 13530 13858
subst 13831 13832 13775 13855 13859
refl 13828
law 13861
subst 13830 13659 13775 13860 13862
+ 1 13662
= 13663 13864
= 13661 1
* 13367 17
* 13438 112
= 13868 1
+ 13684 2940
+ 13687 2935
= 13871 1
+ 17 2940
+ 112 2935
= 13874 113
refl 13873
law 13876
subst 13875 2940 11712 12234 13877
= 13871 13715
refl 13870
law 13880
subst 13879 13684 17 13737 13881
subst 13872 13873 13774 13878 13882
* 13438 1
+ 55 11679
= 13884 13885
spec 13748 527 13749
spec 13886 17 13887
subst 13869 13870 13774 13883 13888
= 13661 3974
refl 13658
law 13891
subst 13890 844 13367 13474 13892
subst 13866 13867 13774 13889 13893
refl 13660
law 13895
subst 13865 13658 13774 13894 13896
subst 13672 13828 13776 13863 13897
subst 13672 13776 13675 13827 13898
subst 13672 13675 13676 13773 13899
subst 13665 13345 534 13671 13900
* 965 1
+ 13902 13655
= 13903 13663
= 1 13651
+ 527 578
= 13906 534
imp 2646 1129
imp 2690 11520
imp 13909 89
imp 13910 89
imp 2655 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 2653 13925
imp 13926 89
imp 13908 13927
imp 13928 89
+ 534 844
= 13930 705
* 70 379
= 13932 112
imp 12675 13933
imp 1796 13934
imp 11778 13935
imp 13931 13936
imp 11804 13937
+ 705 965
= 13939 794
= 6043 127
imp 12802 13941
imp 2120 13942
imp 11855 13943
imp 13940 13944
imp 11829 13945
all 13946
+ 794 930
= 13948 921
imp 12936 2122
imp 1211 13950
imp 1174 13951
imp 13949 13952
imp 11887 13953
all 13954
all 13955
imp 1026 1213
imp 2714 13957
imp 2690 13958
imp 2655 13959
imp 11945 13960
all 13961
all 13962
all 13963
spec 3684 127 3763
spec 13964 578 13965
spec 13956 17 13966
spec 13947 5 13967
spec 13938 12535 13968
mp 13929 13969 2857
= 13930 1
subst 13667 13345 13353 13478 13476
= 13930 2649
refl 13906
law 13974
subst 13973 578 13483 13530 13975
subst 13971 13487 13353 13502 13976
subst 13971 13353 13345 13972 13977
subst 13971 13345 534 2857 13978
mp 13907 13970 13979
mp 1796 13980 2857
mp 1820 13981 2857
mp 12566 13982 13638
refl 13644
law 13984
subst 13905 13644 17 13983 13985
* 844 1
+ 13661 13987
= 13988 13663
= 1 13654
= 13345 534
imp 10601 2050
imp 10632 2126
imp 13993 89
imp 13994 89
imp 2690 13995
imp 13996 89
imp 13997 89
imp 10608 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 10606 14012
imp 14013 89
imp 13992 14014
imp 14015 89
= 3039 930
imp 14017 89
all 14018
imp 14019 89
imp 14020 1129
= 2642 794
imp 14022 89
all 14023
imp 14024 89
= 12689 1183
imp 12714 1217
imp 14027 89
imp 14028 89
imp 3086 14029
imp 14030 89
imp 14031 89
imp 14026 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 14025 14046
imp 14047 89
imp 14021 14048
imp 14049 89
= 13347 705
* 12676 127
= 14052 112
imp 4869 14053
imp 12620 14054
imp 11778 14055
imp 14051 14056
imp 14050 14057
= 3173 1070
imp 14059 89
all 14060
imp 14061 89
imp 14062 2647
= 3039 921
imp 14064 89
all 14065
imp 14066 89
= 12815 1146
imp 12874 2720
imp 14069 89
imp 14070 89
imp 3221 14071
imp 14072 89
imp 14073 89
imp 14068 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 14067 14088
imp 14089 89
imp 14063 14090
imp 14091 89
+ 930 534
= 14093 794
= 1539 127
imp 3027 14095
imp 9876 14096
imp 11855 14097
imp 14094 14098
imp 14092 14099
all 14100
= 3333 1511
imp 14102 89
all 14103
imp 14104 89
imp 14105 3044
= 3173 1062
imp 14107 89
all 14108
imp 14109 89
= 12948 1175
imp 13007 3116
imp 14112 89
imp 14113 89
imp 3381 14114
imp 14115 89
imp 14116 89
imp 14111 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14110 14131
imp 14132 89
imp 14106 14133
imp 14134 89
+ 1070 705
= 14136 921
imp 10508 8848
imp 1174 14138
imp 14137 14139
imp 14135 14140
all 14141
all 14142
= 3469 1476
imp 14144 89
all 14145
imp 14146 89
imp 14147 3178
= 3333 1183
imp 14149 89
all 14150
imp 14151 89
= 13056 1138
imp 13115 3251
imp 14154 89
imp 14155 89
imp 3517 14156
imp 14157 89
imp 14158 89
imp 14153 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 14152 14173
imp 14174 89
imp 14148 14175
imp 14176 89
imp 10632 8923
imp 2690 14178
imp 10608 14179
imp 14177 14180
all 14181
all 14182
all 14183
= 3580 1184
imp 14185 89
all 14186
imp 14187 89
imp 14188 1129
= 3469 1146
imp 14190 89
all 14191
imp 14192 89
= 13164 2335
imp 3628 13227
imp 14195 89
imp 14196 89
imp 14194 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14193 14211
imp 14212 89
imp 14189 14213
imp 14214 89
imp 12714 1443
imp 3086 14216
imp 14026 14217
imp 14215 14218
all 14219
all 14220
all 14221
all 14222
spec 3761 844 3762
spec 14223 112 14224
spec 14184 379 14225
spec 14143 17 14226
spec 14101 1000 14227
spec 14058 1 14228
mp 14016 14229 2857
mp 13991 14230 2857
mp 1796 14231 2857
mp 12593 14232 13606
mp 3461 14233 2857
refl 13647
law 14235
subst 13990 13647 17 14234 14236
subst 13989 17 13647 14237 13896
subst 13904 17 13644 13986 14238
subst 13657 13660 12538 13901 14239
* 1 2469
* 5 5853
* 1 14242
* 379 527
* 112 14244
* 5 14245
* 1 14246
* 5 13708
* 1 14248
* 1 5854
* 1 8025
* 127 14244
* 5 14252
* 1 14253
* 5 6846
* 1 14255
+ 14254 14256
+ 14251 14257
+ 14250 14258
+ 14249 14259
+ 14247 14260
+ 14243 14261
+ 14241 14262
= 1 13656
+ 14247 14249
+ 14243 14265
+ 14241 14266
+ 14259 14267
* 17 14244
* 5 14269
* 527 534
* 379 14271
* 17 14272
* 5 14273
* 379 534
* 17 14275
* 5 14276
+ 14274 14277
+ 14270 14278
+ 11692 14279
* 5 2451
* 17 6846
* 5 14282
* 127 14271
* 17 14284
* 5 14285
* 127 534
* 17 14287
* 5 14288
+ 14286 14289
+ 14283 14290
+ 14281 14291
+ 14280 14292
= 14293 1
+ 14249 14258
+ 14247 14295
+ 14243 14296
+ 14241 14297
+ 14250 14298
+ 14289 14279
+ 14286 14300
+ 14283 14301
+ 14281 14302
+ 11692 14303
= 14304 1
+ 14250 14297
+ 14241 14306
+ 11692 14302
+ 14281 14308
+ 14281 1
= 14309 14310
= 14308 1
+ 14250 14296
+ 14243 14313
+ 11692 14301
+ 14283 14315
+ 14283 1
= 14316 14317
= 14315 1
+ 14250 14295
+ 14247 14320
+ 11692 14300
+ 14286 14322
+ 14286 1
= 14323 14324
+ 14289 1
+ 11692 14326
+ 11692 1
+ 14289 14328
= 14327 14329
* 17 13708
+ 14331 8
+ 14331 1
+ 5 14333
= 14332 14334
all 14335
spec 34 14250 2857
spec 14336 14249 14337
spec 14330 14258 14338
refl 14321
law 14340
subst 14325 14320 14260 14339 14341
+ 11692 14324
+ 14286 14328
= 14343 14344
spec 14336 14247 14337
spec 14345 14295 14346
subst 14319 14321 14261 14342 14347
refl 14314
law 14349
subst 14318 14313 14261 14348 14350
+ 11692 14317
+ 14283 14328
= 14352 14353
spec 14336 14243 14337
spec 14354 14296 14355
subst 14312 14314 14262 14351 14356
refl 14307
law 14358
subst 14311 14306 14262 14357 14359
+ 11692 14310
+ 14281 14328
= 14361 14362
spec 14336 14241 14337
spec 14363 14297 14364
subst 14305 14307 14263 14360 14365
+ 14258 14267
+ 14250 14367
+ 14279 14292
+ 11692 14369
= 14370 14328
= 14369 1
+ 14249 14257
+ 14247 14373
+ 14243 14374
+ 14241 14375
+ 14251 14376
+ 14289 14278
+ 14286 14378
+ 14283 14379
+ 14281 14380
+ 14270 14381
= 14382 1
+ 14251 14375
+ 14241 14384
+ 14270 14380
+ 14281 14386
= 14387 14310
= 14386 1
+ 14251 14374
+ 14243 14390
+ 14270 14379
+ 14283 14392
= 14393 14317
= 14392 1
+ 14251 14373
+ 14247 14396
+ 14270 14378
+ 14286 14398
= 14399 14324
+ 14270 14326
+ 14270 1
+ 14289 14402
= 14401 14403
* 112 14271
* 17 14405
+ 14406 8
+ 14406 1
+ 5 14408
= 14407 14409
all 14410
spec 34 14251 2857
spec 14411 14249 14412
spec 14404 14257 14413
refl 14397
law 14415
subst 14400 14396 14295 14414 14416
+ 14270 14324
+ 14286 14402
= 14418 14419
spec 14411 14247 14412
spec 14420 14373 14421
subst 14395 14397 14296 14417 14422
refl 14391
law 14424
subst 14394 14390 14296 14423 14425
+ 14270 14317
+ 14283 14402
= 14427 14428
spec 14411 14243 14412
spec 14429 14374 14430
subst 14389 14391 14297 14426 14431
refl 14385
law 14433
subst 14388 14384 14297 14432 14434
+ 14270 14310
+ 14281 14402
= 14436 14437
spec 14411 14241 14412
spec 14438 14375 14439
subst 14383 14385 14298 14435 14440
+ 14257 14267
+ 14251 14442
+ 14278 14292
+ 14270 14444
= 14445 14402
= 14444 1
+ 14249 14256
+ 14247 14448
+ 14243 14449
+ 14241 14450
+ 14254 14451
+ 14289 14277
+ 14286 14453
+ 14283 14454
+ 14281 14455
+ 14274 14456
= 14457 1
+ 14254 14450
+ 14241 14459
+ 14274 14455
+ 14281 14461
= 14462 14310
= 14461 1
+ 14254 14449
+ 14243 14465
+ 14274 14454
+ 14283 14467
= 14468 14317
= 14467 1
+ 14254 14448
+ 14247 14471
+ 14274 14453
+ 14286 14473
= 14474 14324
+ 14274 14326
+ 14274 1
+ 14289 14477
= 14476 14478
* 534 705
* 527 14480
* 112 14481
* 17 14482
+ 14483 8
+ 14483 1
+ 5 14485
= 14484 14486
all 14487
spec 34 14254 2857
spec 14488 14249 14489
spec 14479 14256 14490
refl 14472
law 14492
subst 14475 14471 14373 14491 14493
+ 14274 14324
+ 14286 14477
= 14495 14496
spec 14488 14247 14489
spec 14497 14448 14498
subst 14470 14472 14374 14494 14499
refl 14466
law 14501
subst 14469 14465 14374 14500 14502
+ 14274 14317
+ 14283 14477
= 14504 14505
spec 14488 14243 14489
spec 14506 14449 14507
subst 14464 14466 14375 14503 14508
refl 14460
law 14510
subst 14463 14459 14375 14509 14511
+ 14274 14310
+ 14281 14477
= 14513 14514
spec 14488 14241 14489
spec 14515 14450 14516
subst 14458 14460 14376 14512 14517
+ 14256 14267
+ 14254 14519
+ 14277 14292
+ 14274 14521
= 14522 14477
= 14521 1
+ 14256 14266
+ 14241 14525
+ 14277 14291
+ 14281 14527
= 14528 14310
= 14527 1
+ 14256 14265
+ 14243 14531
+ 14277 14290
+ 14283 14533
= 14534 14317
= 14533 1
+ 14256 14249
+ 14247 14537
+ 14277 14289
+ 14286 14539
= 14540 14324
+ 14277 1
+ 1 14277
= 14542 14543
spec 15 14256 2857
spec 14544 14249 14545
refl 14538
law 14547
subst 14541 14537 14448 14546 14548
+ 14277 14324
+ 14286 14542
= 14550 14551
* 527 705
* 112 14553
* 17 14554
+ 14555 8
+ 14555 1
+ 5 14557
= 14556 14558
all 14559
spec 34 14256 2857
spec 14560 14247 14561
spec 14552 14249 14562
subst 14536 14538 14449 14549 14563
refl 14532
law 14565
subst 14535 14531 14449 14564 14566
+ 14277 14317
+ 14283 14542
= 14568 14569
spec 14560 14243 14561
spec 14570 14265 14571
subst 14530 14532 14450 14567 14572
refl 14526
law 14574
subst 14529 14525 14450 14573 14575
+ 14277 14310
+ 14281 14542
= 14577 14578
spec 14560 14241 14561
spec 14579 14266 14580
subst 14524 14526 14451 14576 14581
refl 14520
law 14583
subst 14523 14519 14451 14582 14584
+ 14278 1
+ 14274 14542
= 14586 14587
+ 14483 5
+ 14589 1
= 14590 14484
all 14591
spec 23 14254 2857
spec 14592 14256 14593
spec 14588 14267 14594
subst 14447 14520 14452 14585 14595
subst 14447 14452 14376 14518 14596
refl 14443
law 14598
subst 14446 14442 14376 14597 14599
+ 14279 1
+ 14270 14586
= 14601 14602
+ 14406 5
+ 14604 1
= 14605 14407
all 14606
spec 23 14251 2857
spec 14607 14257 14608
spec 14603 14267 14609
subst 14372 14443 14377 14600 14610
subst 14372 14377 14298 14441 14611
refl 14368
law 14613
subst 14371 14367 14298 14612 14614
+ 14280 1
+ 11692 14601
= 14616 14617
+ 14331 5
+ 14619 1
= 14620 14332
all 14621
spec 23 14250 2857
spec 14622 14258 14623
spec 14618 14267 14624
subst 14294 14368 14299 14615 14625
subst 14294 14299 14263 14366 14626
+ 14259 13648
+ 14280 13655
= 14629 14616
= 13655 1
+ 14241 14249
* 13483 14632
+ 14281 14289
* 13367 14634
= 14635 1
+ 14243 14247
+ 14632 14637
+ 14283 14286
+ 14634 14639
= 14640 1
+ 14249 14637
+ 14241 14642
+ 14289 14639
+ 14281 14644
= 14645 14310
= 14644 1
+ 14249 14247
+ 14243 14648
+ 14289 14286
+ 14283 14650
= 14651 14317
+ 1 14289
= 14326 14653
spec 15 14249 2857
spec 14654 14247 14655
refl 14649
law 14657
subst 14652 14648 14265 14656 14658
+ 14289 14317
+ 14283 14326
= 14660 14661
* 379 705
* 112 14663
* 17 14664
+ 14665 8
+ 14665 1
+ 5 14667
= 14666 14668
all 14669
spec 34 14249 2857
spec 14670 14243 14671
spec 14662 14247 14672
subst 14647 14649 14266 14659 14673
refl 14643
law 14675
subst 14646 14642 14266 14674 14676
+ 14634 1
+ 14281 14326
= 14678 14679
* 17 5853
+ 14681 5
+ 14682 1
+ 14681 8
= 14683 14684
all 14685
spec 23 14241 2857
spec 14686 14249 14687
spec 14680 14637 14688
subst 14641 14643 14267 14677 14689
* 51 14632
* 379 14632
+ 14691 14692
* 51 14634
* 527 14634
+ 14694 14695
= 14696 1
+ 14632 14692
+ 14634 14695
= 14699 14678
= 14695 1
* 379 14241
* 379 14249
+ 14702 14703
* 527 14281
* 527 14289
+ 14705 14706
= 14707 1
+ 14243 14703
+ 14283 14706
= 14710 14317
= 14706 1
* 379 14248
* 1 14713
* 527 14288
* 5 14715
= 14716 59
= 14715 1
* 379 13708
* 5 14719
* 527 14287
* 17 14721
= 14722 70
= 14721 1
* 5853 527
* 6846 1
* 127 11680
= 14726 14727
spec 8049 379 8050
spec 14728 527 14729
* 2811 527
* 2884 534
= 14732 12219
spec 11705 112 11706
refl 14731
law 14735
subst 14733 2811 5853 14734 14736
= 1 14732
* 2884 1
* 527 3165
= 14739 14740
spec 11732 112 11733
spec 14741 527 14742
subst 14738 14731 14719 14743 14736
subst 14724 14731 14725 14737 14744
subst 14724 14725 14245 14730 14745
refl 14720
law 14747
subst 14723 14719 14245 14746 14748
* 6864 13708
spec 11715 13708 11716
* 2995 13708
* 2940 14287
* 1 14287
= 14753 14754
refl 14752
law 14756
subst 14755 2995 6864 11721 14757
= 1 14753
spec 11728 13708 11734
subst 14759 14752 14713 14760 14757
subst 14718 14752 14750 14758 14761
subst 14718 14750 14720 14751 14762
subst 14718 14720 14246 14749 14763
refl 14714
law 14765
subst 14717 14713 14246 14764 14766
* 4621 14248
* 7014 1
* 5 11680
= 14769 14770
spec 85 379 8078
spec 14771 14248 14772
* 8058 14248
* 4198 14288
* 1 14288
= 14775 14776
spec 11705 1 11706
refl 14774
law 14779
subst 14777 8058 4621 14778 14780
= 1 14775
spec 11732 1 11733
spec 8138 14248 14783
subst 14782 14774 14703 14784 14780
subst 14712 14774 14768 14781 14785
subst 14712 14768 14714 14773 14786
subst 14712 14714 14247 14767 14787
refl 14709
law 14789
subst 14711 14703 14247 14788 14790
+ 1 14706
= 14707 14792
= 14705 1
* 379 2469
* 1 14795
* 527 2451
* 5 14797
= 14798 59
= 14797 1
* 5 2811
* 17 2884
= 14802 70
refl 14801
law 14804
subst 14803 2811 5853 14734 14805
* 6864 112
spec 11715 112 11716
* 2995 112
* 2940 127
= 14810 3972
refl 14809
law 14812
subst 14811 2995 6864 11721 14813
= 1 14810
spec 11728 112 11734
subst 14815 14809 14795 14816 14813
subst 14800 14809 14807 14814 14817
subst 14800 14807 14801 14808 14818
subst 14800 14801 14242 14806 14819
refl 14796
law 14821
subst 14799 14795 14242 14820 14822
* 4621 2469
spec 14771 2469 14772
* 8058 2469
* 4198 2451
* 1 2451
= 14827 14828
refl 14826
law 14830
subst 14829 8058 4621 14778 14831
= 1 14827
spec 8138 2469 14783
subst 14833 14826 14702 14834 14831
subst 14794 14826 14824 14832 14835
subst 14794 14824 14796 14825 14836
subst 14794 14796 14243 14823 14837
refl 14704
law 14839
subst 14793 14702 14243 14838 14840
subst 14708 14709 14637 14791 14841
* 527 14310
+ 14705 11680
= 14843 14844
* 534 8
+ 4225 11679
= 14846 14847
all 14848
spec 74 379 2857
spec 14849 14241 14850
spec 14845 14249 14851
subst 14701 14704 14637 14842 14852
refl 14698
law 14854
subst 14700 14692 14637 14853 14855
+ 1 14695
= 14696 14857
= 14694 1
* 51 14241
* 51 14249
+ 14860 14861
* 51 14281
* 51 14289
+ 14863 14864
= 14865 1
+ 14241 14861
+ 14281 14864
= 14868 14310
spec 56 14249 2857
refl 14867
law 14871
subst 14869 14861 14249 14870 14872
+ 1 14864
= 14865 14874
spec 56 14241 2857
refl 14862
law 14877
subst 14875 14860 14241 14876 14878
subst 14866 14867 14632 14873 14879
* 51 14310
+ 14863 55
= 14881 14882
* 51 8
+ 734 55
= 14884 14885
all 14886
spec 74 51 2857
spec 14887 14241 14888
spec 14883 14249 14889
subst 14859 14862 14632 14880 14890
refl 14693
law 14892
subst 14858 14691 14632 14891 14893
subst 14697 14698 14638 14856 14894
spec 13852 14632 13853
subst 14636 14693 14638 14895 14896
subst 14636 14638 14267 14690 14897
* 13483 13647
* 13367 13654
= 14900 13850
= 13654 1
* 1 7014
+ 64 14903
* 14904 112
* 5 6996
+ 3958 14906
* 14907 127
= 14908 1
* 64 112
* 14903 112
+ 14910 14911
* 3958 127
* 14906 127
+ 14913 14914
= 14915 1
+ 14241 14911
+ 14281 14914
= 14918 14310
= 14914 1
* 7014 112
* 1 14921
* 6996 127
* 5 14923
= 14924 59
= 14923 1
* 5 11701
* 534 127
* 17 14928
= 14929 70
spec 12232 112 12233
refl 14927
law 14932
subst 14930 11701 13708 14931 14933
spec 12241 112 12242
subst 14926 14927 14248 14934 14935
refl 14922
law 14937
subst 14925 14921 14248 14936 14938
* 14906 1
* 5 12239
= 14940 14941
spec 85 7014 8078
spec 14942 112 14943
subst 14920 14922 14249 14939 14944
refl 14917
law 14946
subst 14919 14911 14249 14945 14947
+ 1 14914
= 14915 14949
* 3958 1
* 5 70
= 14951 14952
spec 85 5 8078
spec 14953 112 14954
refl 14912
law 14956
subst 14950 14910 14241 14955 14957
subst 14916 14917 14632 14948 14958
* 14907 1
+ 14951 14940
= 14960 14961
+ 3947 5
* 14963 1
+ 3960 59
= 14964 14965
all 14966
spec 80 64 2857
spec 14967 14903 14968
spec 14962 112 14969
subst 14909 14912 14632 14959 14970
= 13654 3972
= 13653 1
+ 5 7014
* 14974 1
+ 17 6996
* 14976 5
= 14977 1
+ 59 14769
* 6996 5
+ 69 14980
= 14981 1
+ 64 14769
+ 3958 14980
+ 3958 1
= 14984 14985
= 14980 1
* 5 11704
* 5 534
* 17 14989
= 14990 1
* 64 527
spec 14953 527 14954
* 69 534
= 14994 12219
= 70 4011
spec 66 5 2857
spec 14996 1 14997
refl 6043
law 14999
subst 14995 59 64 14998 15000
= 1 14994
spec 3966 1 3967
spec 84 527 15003
subst 15002 6043 14988 15004 15000
subst 14991 6043 14992 15001 15005
subst 14991 14992 14903 14993 15006
* 17 4225
= 15008 70
spec 12232 1 12233
refl 14770
law 15011
subst 15009 11680 11704 15010 15012
spec 12241 1 12242
subst 14987 14770 14988 15013 15014
subst 14987 14988 14903 15007 15015
refl 14983
law 15017
subst 14986 14769 14903 15016 15018
+ 1 14980
= 14981 15020
refl 14979
law 15022
subst 15021 59 64 14998 15023
subst 14982 14983 14904 15019 15024
* 14976 1
+ 70 12239
= 15026 15027
* 135 1
+ 253 59
= 15029 15030
all 15031
spec 80 5 2857
spec 15032 7014 15033
spec 15028 1 15034
subst 14978 14979 14904 15025 15035
= 13653 64
= 12538 1
* 13367 5
* 13438 17
= 15040 1
+ 734 4198
+ 13684 12245
= 15043 1
+ 5 4198
+ 17 12245
= 15046 25
refl 15045
law 15048
subst 15047 4198 7014 12248 15049
+ 1 12245
= 15043 15051
spec 56 5 2857
refl 15042
law 15054
subst 15052 734 5 15053 15055
subst 15044 15045 14974 15050 15056
spec 13886 5 13887
subst 15041 15042 14974 15057 15058
= 12538 4011
refl 1000
law 15061
subst 15060 844 13367 13474 15062
subst 15038 15039 14974 15059 15063
refl 13646
law 15065
subst 15037 1000 14974 15064 15066
subst 14973 14975 14904 15036 15067
subst 14972 13646 14904 15068 14236
subst 14902 14905 14632 14971 15069
refl 14899
law 15071
subst 14901 13647 14632 15070 15072
* 1 13654
= 13655 15074
refl 13648
law 15076
subst 15075 578 13483 13530 15077
subst 14631 14899 14633 15073 15078
subst 14631 14633 14267 14898 15079
refl 14628
law 15081
subst 14630 13648 14267 15080 15082
+ 1 13655
= 13656 15084
= 13652 1
+ 14250 14251
* 13367 15087
+ 11692 14270
* 13438 15089
= 15090 1
+ 15087 14257
+ 15089 1
+ 11692 14402
= 15093 15094
spec 14622 14251 14623
spec 15095 14257 15096
* 51 15087
* 527 15087
+ 15098 15099
* 51 15089
* 534 15089
+ 15101 15102
= 15103 1
+ 15087 15099
+ 15089 15102
= 15106 15093
= 15102 1
+ 14256 14254
spec 14544 14254 14545
* 527 14250
* 527 14251
+ 15111 15112
* 534 11692
* 534 14270
+ 15114 15115
= 15116 1
+ 14256 15112
+ 14277 15115
= 15119 14542
= 15115 1
* 527 8025
* 1 15122
* 534 14269
* 5 15124
= 15125 59
= 15124 1
* 527 8024
* 5 15128
* 534 14244
* 17 15130
= 15131 70
= 15130 1
* 127 3820
* 379 3860
= 15135 8058
spec 12232 379 12233
refl 15134
law 15138
subst 15136 3820 14244 15137 15139
* 6846 379
* 14275 1
* 379 11679
= 15142 15143
spec 8139 527 8140
spec 15144 379 15145
* 2884 379
* 2913 527
= 15148 11704
spec 12232 127 12233
refl 15147
law 15151
subst 15149 2884 6846 15150 15152
= 1 15148
* 2913 1
* 534 8058
= 15155 15156
spec 12259 127 12260
spec 15157 379 15158
subst 15154 15147 15128 15159 15152
subst 15133 15147 15141 15153 15160
subst 15133 15141 15134 15146 15161
subst 15133 15134 14252 15140 15162
refl 15129
law 15164
subst 15132 15128 14252 15163 15165
* 7014 8024
spec 12241 8024 12242
* 4198 8024
* 12245 14244
* 1 14244
= 15170 15171
refl 15169
law 15173
subst 15172 4198 7014 12248 15174
= 1 15170
spec 12255 8024 12261
subst 15176 15169 15122 15177 15174
subst 15127 15169 15167 15175 15178
subst 15127 15167 15129 15168 15179
subst 15127 15129 14253 15166 15180
refl 15123
law 15182
subst 15126 15122 14253 15181 15183
* 11704 8025
* 14989 1
* 5 11679
= 15186 15187
spec 85 527 8078
spec 15188 8025 15189
* 11680 8025
* 4225 14269
* 1 14269
= 15192 15193
refl 15191
law 15195
subst 15194 11680 11704 15010 15196
= 1 15192
spec 12259 1 12260
spec 11731 8025 15199
subst 15198 15191 15112 15200 15196
subst 15121 15191 15185 15197 15201
subst 15121 15185 15123 15190 15202
subst 15121 15123 14254 15184 15203
refl 15118
law 15205
subst 15120 15112 14254 15204 15206
+ 1 15115
= 15116 15208
= 15114 1
* 527 5854
* 1 15211
* 534 11691
* 5 15213
= 15214 59
= 15213 1
* 5 2884
* 17 2913
= 15218 70
refl 15217
law 15220
subst 15219 2884 6846 15150 15221
* 7014 127
spec 12241 127 12242
* 4198 127
* 12245 379
= 15226 4621
refl 15225
law 15228
subst 15227 4198 7014 12248 15229
= 1 15226
spec 12255 127 12261
subst 15231 15225 15211 15232 15229
subst 15216 15225 15223 15230 15233
subst 15216 15223 15217 15224 15234
subst 15216 15217 14255 15222 15235
refl 15212
law 15237
subst 15215 15211 14255 15236 15238
* 11704 5854
spec 15188 5854 15189
* 11680 5854
* 4225 11691
* 1 11691
= 15243 15244
refl 15242
law 15246
subst 15245 11680 11704 15010 15247
= 1 15243
spec 11731 5854 15199
subst 15249 15242 15111 15250 15247
subst 15210 15242 15240 15248 15251
subst 15210 15240 15212 15241 15252
subst 15210 15212 14256 15239 15253
refl 15113
law 15255
subst 15209 15111 14256 15254 15256
subst 15117 15118 15109 15207 15257
* 534 14328
+ 15114 11679
= 15259 15260
* 705 8
* 705 1
+ 4252 15263
= 15262 15264
all 15265
spec 74 527 2857
spec 15266 14250 15267
spec 15261 14251 15268
subst 15108 15113 15109 15258 15269
subst 15108 15109 14257 15110 15270
refl 15105
law 15272
subst 15107 15099 14257 15271 15273
+ 1 15102
= 15103 15275
= 15101 1
* 51 14250
* 51 14251
+ 15278 15279
* 51 11692
* 51 14270
+ 15281 15282
= 15283 1
+ 14250 15279
+ 11692 15282
= 15286 14328
spec 56 14251 2857
refl 15285
law 15289
subst 15287 15279 14251 15288 15290
+ 1 15282
= 15283 15292
spec 56 14250 2857
refl 15280
law 15295
subst 15293 15278 14250 15294 15296
subst 15284 15285 15087 15291 15297
* 51 14328
+ 15281 55
= 15299 15300
spec 14887 14250 14888
spec 15301 14251 15302
subst 15277 15280 15087 15298 15303
refl 15100
law 15305
subst 15276 15098 15087 15304 15306
subst 15104 15105 15092 15274 15307
spec 13886 15087 13887
subst 15091 15100 15092 15308 15309
subst 15091 15092 14259 15097 15310
* 13367 13644
* 13438 13651
= 15313 13884
= 13651 1
* 1 6864
+ 64 15316
* 15317 127
+ 3958 12215
* 15319 379
= 15320 1
* 64 127
* 15316 127
+ 15322 15323
* 12215 379
+ 11746 15325
= 15326 1
+ 14250 15323
+ 11692 15325
= 15329 14328
= 15325 1
* 6864 127
* 1 15332
* 11712 379
* 5 15334
= 15335 59
= 15334 1
* 17 3820
= 15338 70
spec 11705 127 11706
refl 5859
law 15341
subst 15339 2616 8024 15340 15342
spec 11715 127 11716
subst 15337 5859 8025 15343 15344
refl 15333
law 15346
subst 15336 15332 8025 15345 15347
* 12215 1
* 5 11713
= 15349 15350
spec 85 6864 8078
spec 15351 127 15352
subst 15331 15333 14251 15348 15353
refl 15328
law 15355
subst 15330 15323 14251 15354 15356
+ 1 15325
= 15326 15358
spec 14953 127 14954
refl 15324
law 15361
subst 15359 15322 14250 15360 15362
subst 15327 15328 15087 15357 15363
* 15319 1
+ 14951 15349
= 15365 15366
spec 14967 15316 14968
spec 15367 127 15368
subst 15321 15324 15087 15364 15369
= 13651 4621
= 13650 1
+ 1 4621
* 5 15373
* 17 14974
= 15375 1
* 5 4621
+ 59 15377
* 17 7014
+ 69 15379
= 15380 1
+ 64 15377
+ 3958 15379
= 15383 14985
= 15379 1
* 64 379
spec 14953 379 14954
= 11684 11704
refl 1539
law 15389
subst 15388 59 64 14998 15390
= 1 11684
spec 84 379 15003
subst 15392 1539 15377 15393 15390
subst 15385 1539 15386 15391 15394
subst 15385 15386 15316 15387 15395
refl 15382
law 15397
subst 15384 15377 15316 15396 15398
+ 1 15379
= 15380 15400
refl 15378
law 15402
subst 15401 59 64 14998 15403
subst 15381 15382 15317 15399 15404
* 112 8
+ 148 253
= 15406 15407
all 15408
spec 74 5 2857
spec 15409 1 15410
spec 72 4621 15411
subst 15376 15378 15317 15405 15412
= 13650 70
= 1000 1
* 13483 1
= 15039 1
+ 55 8058
= 15042 1
+ 1 8058
= 15045 8
refl 15420
law 15422
subst 15421 8058 4621 14778 15423
+ 1 4198
= 15042 15425
spec 56 1 2857
refl 15418
law 15428
subst 15426 55 1 15427 15429
subst 15419 15420 15373 15424 15430
spec 13852 1 13853
subst 15417 15418 15373 15431 15432
= 1000 64
refl 12535
law 15435
subst 15434 578 13483 13530 15436
subst 15415 15416 15373 15433 15437
refl 13643
law 15439
subst 15414 12535 15373 15438 15440
subst 15372 15374 15317 15413 15441
subst 15371 13643 15317 15442 13985
subst 15315 15318 15087 15370 15443
refl 15312
law 15445
subst 15314 13644 15087 15444 15446
* 1 13651
= 13652 15448
refl 13645
law 15450
subst 15449 844 13367 13474 15451
subst 15086 15312 15088 15447 15452
subst 15086 15088 14259 15311 15453
refl 13649
law 15455
subst 15085 13645 14259 15454 15456
subst 13657 14628 14268 15083 15457
subst 13657 14268 14263 14627 15458
subst 14264 13649 14263 15459 15456
* 5 14244
* 1 15461
+ 15462 14903
+ 15316 15463
+ 64 15464
+ 112 127
* 15465 15466
* 17 14271
* 5 15468
+ 15469 14906
+ 12215 15470
+ 3958 15471
* 15472 5845
= 15473 1
+ 14241 14250
+ 15475 14297
+ 14281 11692
+ 15477 14302
= 15478 1
+ 15477 1
= 15480 14362
spec 14686 14250 14687
spec 15481 14297 15482
subst 15479 14307 14263 14360 15483
* 64 15466
* 15464 15466
+ 15485 15486
* 3958 5845
* 15471 5845
+ 15488 15489
= 15490 1
+ 15475 15486
+ 15477 15489
= 15493 15480
= 15489 1
+ 14243 14251
+ 15496 14374
+ 14283 14270
+ 15498 14379
= 15499 1
+ 15498 1
= 15501 14428
* 112 14275
* 17 15503
+ 15504 5
+ 15505 1
+ 15504 8
= 15506 15507
all 15508
spec 23 14243 2857
spec 15509 14251 15510
spec 15502 14374 15511
subst 15500 14391 14297 14426 15512
* 15316 15466
* 15463 15466
+ 15514 15515
* 12215 5845
* 15470 5845
+ 15517 15518
= 15519 1
+ 15496 15515
+ 15498 15518
= 15522 15501
= 15518 1
+ 14247 14254
+ 15525 14448
+ 14286 14274
+ 15527 14453
= 15528 1
+ 15527 1
= 15530 14496
* 379 14480
* 112 15532
* 17 15533
+ 15534 5
+ 15535 1
+ 15534 8
= 15536 15537
all 15538
spec 23 14247 2857
spec 15539 14254 15540
spec 15531 14448 15541
subst 15529 14472 14374 14494 15542
* 15462 15466
* 14903 15466
+ 15544 15545
* 15469 5845
* 14906 5845
+ 15547 15548
= 15549 1
+ 15525 15545
+ 15527 15548
= 15552 15530
= 15548 1
* 14903 127
+ 14911 15555
* 14906 379
+ 14914 15557
= 15558 1
+ 14249 15555
+ 14289 15557
= 15561 14326
= 15557 1
* 1 15223
* 6996 379
* 5 15565
= 15566 59
= 15565 1
subst 15568 15217 14255 15222 15224
refl 15564
law 15570
subst 15567 15223 14255 15569 15571
spec 14942 127 14943
subst 15563 15564 14256 15572 15573
refl 15560
law 15575
subst 15562 15555 14256 15574 15576
+ 1 15557
= 15558 15578
refl 15556
law 15580
subst 15579 14911 14249 14945 15581
subst 15559 15560 14448 15577 15582
* 14906 128
+ 14914 14940
= 15584 15585
* 112 705
* 17 15587
* 15588 8
* 15588 5
* 15588 1
+ 15590 15591
= 15589 15592
all 15593
spec 74 14903 2857
spec 15594 112 15595
spec 15586 127 15596
subst 15554 15556 14448 15583 15597
refl 15551
law 15599
subst 15553 15545 14448 15598 15600
+ 1 15548
= 15549 15602
= 15547 1
* 15462 112
* 15462 127
+ 15605 15606
* 15469 127
* 15469 379
+ 15608 15609
= 15610 1
+ 14247 15606
+ 14286 15609
= 15613 14324
= 15609 1
* 15461 127
* 1 15616
* 15468 379
* 5 15618
= 15619 59
= 15618 1
* 14244 127
* 5 15622
* 14271 379
* 17 15624
= 15625 70
= 15624 1
* 379 6846
* 527 14275
= 15629 1
* 8024 527
* 14244 1
* 379 11680
= 15632 15633
spec 8139 379 8140
spec 15634 527 15635
* 2616 527
* 3820 534
= 15638 12219
refl 15637
law 15640
subst 15639 2616 8024 15340 15641
= 1 15638
* 3820 1
* 527 8058
= 15644 15645
spec 11732 127 11733
spec 15646 527 15647
subst 15643 15637 15628 15648 15641
subst 15630 15637 15631 15642 15649
subst 15630 15631 14252 15636 15650
* 379 2884
* 527 2913
= 15653 11680
refl 15652
law 15655
subst 15654 2884 6846 15150 15656
* 14271 1
* 527 11679
= 15658 15659
spec 11732 527 11733
spec 15660 127 15661
subst 15627 15652 15628 15657 15662
subst 15627 15628 14252 15651 15663
refl 15623
law 15665
subst 15626 15622 14252 15664 15666
* 15468 1
* 17 15658
= 15668 15669
spec 3966 14244 3967
spec 15670 127 15671
subst 15621 15623 14253 15667 15672
refl 15617
law 15674
subst 15620 15616 14253 15673 15675
* 15469 1
* 5 15668
= 15677 15678
spec 85 15461 8078
spec 15679 127 15680
subst 15615 15617 14254 15676 15681
refl 15612
law 15683
subst 15614 15606 14254 15682 15684
+ 1 15609
= 15610 15686
= 15608 1
* 15461 112
* 1 15689
* 15468 127
* 5 15691
= 15692 59
= 15691 1
* 14244 112
* 5 15695
* 14271 127
* 17 15697
= 15698 70
= 15697 1
* 379 11701
* 527 14928
= 15702 11680
refl 15701
law 15704
subst 15703 11701 13708 14931 15705
spec 15660 112 15661
subst 15700 15701 14719 15706 15707
subst 15700 14719 14245 14746 15708
refl 15696
law 15710
subst 15699 15695 14245 15709 15711
spec 15670 112 15671
subst 15694 15696 14246 15712 15713
refl 15690
law 15715
subst 15693 15689 14246 15714 15716
spec 15679 112 15680
subst 15688 15690 14247 15717 15718
refl 15607
law 15720
subst 15687 15605 14247 15719 15721
subst 15611 15612 15525 15685 15722
* 15469 128
+ 15608 15677
= 15724 15725
* 112 14480
* 17 15727
* 15728 8
* 15728 5
* 15728 1
+ 15730 15731
= 15729 15732
all 15733
spec 74 15462 2857
spec 15734 112 15735
spec 15726 127 15736
subst 15604 15607 15525 15723 15737
refl 15546
law 15739
subst 15603 15544 15525 15738 15740
subst 15550 15551 15526 15601 15741
* 15470 1
+ 15677 14940
= 15743 15744
+ 15728 5
* 15746 1
+ 15731 59
= 15747 15748
all 15749
spec 80 15462 2857
spec 15750 14903 15751
spec 15745 15466 15752
subst 15524 15546 15526 15742 15753
subst 15524 15526 14374 15543 15754
refl 15521
law 15756
subst 15523 15515 14374 15755 15757
+ 1 15518
= 15519 15759
= 15517 1
* 15316 112
+ 15762 15323
* 12215 127
+ 15764 15325
= 15765 1
+ 14243 15323
+ 14283 15325
= 15768 14317
refl 15767
law 15770
subst 15769 15323 14251 15354 15771
= 15765 15358
= 15764 1
* 1 14807
* 11712 127
* 5 15776
= 15777 59
= 15776 1
subst 15779 14801 14242 14806 14808
refl 15775
law 15781
subst 15778 14807 14242 15780 15782
spec 15351 112 15352
subst 15774 15775 14243 15783 15784
refl 15763
law 15786
subst 15773 15762 14243 15785 15787
subst 15766 15767 15496 15772 15788
* 12215 128
+ 15764 15349
= 15790 15791
* 17 13777
* 15793 8
* 15793 5
* 15793 1
+ 15795 15796
= 15794 15797
all 15798
spec 74 15316 2857
spec 15799 112 15800
spec 15792 127 15801
subst 15761 15763 15496 15789 15802
refl 15516
law 15804
subst 15760 15514 15496 15803 15805
subst 15520 15521 15497 15758 15806
* 15471 1
+ 15349 15743
= 15808 15809
+ 15793 5
* 15811 1
+ 15796 59
= 15812 15813
all 15814
spec 80 15316 2857
spec 15815 15463 15816
spec 15810 15466 15817
subst 15495 15516 15497 15807 15818
subst 15495 15497 14297 15513 15819
refl 15492
law 15821
subst 15494 15486 14297 15820 15822
+ 1 15489
= 15490 15824
= 15488 1
+ 14910 15322
+ 14913 11746
= 15828 1
+ 14241 15322
+ 14281 11746
= 15831 14310
refl 15830
law 15833
subst 15832 15322 14250 15360 15834
+ 1 11746
= 15828 15836
refl 15827
law 15838
subst 15837 14910 14241 14955 15839
subst 15829 15830 15475 15835 15840
* 3958 128
+ 14913 14951
= 15842 15843
* 3947 8
+ 3951 3960
= 15845 15846
all 15847
spec 74 64 2857
spec 15848 112 15849
spec 15844 127 15850
subst 15826 15827 15475 15841 15851
refl 15487
law 15853
subst 15825 15485 15475 15852 15854
subst 15491 15492 15476 15823 15855
* 15472 1
+ 14951 15808
= 15857 15858
spec 14967 15464 14968
spec 15859 15466 15860
subst 15474 15487 15476 15856 15861
subst 15474 15476 14263 15484 15862
* 15465 919
* 15472 1686
= 15865 15857
= 2052 4548
spec 15 127 2857
spec 15867 112 15868
refl 15864
law 15870
subst 15866 919 15466 15869 15871
* 1 1686
= 13641 15873
= 13640 1
* 14974 15373
* 14976 14974
= 15877 1
+ 15317 15463
+ 15319 1
+ 12215 1
+ 3958 15881
= 15880 15882
+ 14963 1
+ 3947 8
= 15884 15885
all 15886
spec 23 64 2857
spec 15887 15316 15888
spec 15883 15463 15889
* 7014 15373
+ 15374 15891
* 6996 14974
+ 15375 15893
= 15894 1
+ 15317 15891
+ 15319 15893
= 15897 15880
= 15893 1
+ 14903 15462
+ 14906 1
+ 1 14906
= 15901 15902
spec 15 14903 2857
spec 15903 15462 15904
* 7014 4621
+ 14769 15906
* 6996 7014
+ 14980 15908
= 15909 1
+ 14903 15906
+ 14906 15908
= 15912 15901
= 15908 1
* 5 15171
* 5 14271
* 17 15916
= 15917 1
* 64 14244
spec 14953 14244 14954
* 59 14244
* 69 14271
* 1 14271
= 15922 15923
refl 15921
law 15925
subst 15924 59 64 14998 15926
= 1 15922
spec 84 14244 15003
subst 15928 15921 15915 15929 15926
subst 15918 15921 15919 15927 15930
subst 15918 15919 15462 15920 15931
* 527 4621
* 5 15933
* 534 7014
* 17 15935
= 15936 70
= 15935 1
* 1 3820
* 5 3860
= 15940 59
refl 15939
law 15942
subst 15941 3820 14244 15137 15943
* 11704 379
spec 15188 379 15189
* 11680 379
* 4225 527
= 15948 11704
refl 15947
law 15950
subst 15949 11680 11704 15010 15951
= 1 15948
spec 11731 379 15199
subst 15953 15947 15933 15954 15951
subst 15938 15947 15945 15952 15955
subst 15938 15945 15939 15946 15956
subst 15938 15939 15171 15944 15957
refl 15934
law 15959
subst 15937 15933 15171 15958 15960
spec 12241 4621 12242
subst 15914 15934 15915 15961 15962
subst 15914 15915 15462 15932 15963
refl 15911
law 15965
subst 15913 15906 15462 15964 15966
+ 1 15908
= 15909 15968
refl 15907
law 15970
subst 15969 14769 14903 15016 15971
subst 15910 15911 15900 15967 15972
* 6996 8
+ 14980 12239
= 15974 15975
* 15587 8
* 15587 5
* 15587 1
+ 15978 15979
= 15977 15980
all 15981
spec 74 7014 2857
spec 15982 1 15983
spec 15976 4621 15984
subst 15899 15907 15900 15973 15985
subst 15899 15900 15463 15905 15986
refl 15896
law 15988
subst 15898 15891 15463 15987 15989
+ 1 15893
= 15894 15991
refl 15892
law 15993
subst 15992 15374 15317 15413 15994
subst 15895 15896 15879 15990 15995
spec 15028 15373 15034
subst 15878 15892 15879 15996 15997
subst 15878 15879 15465 15890 15998
* 14974 12535
* 14976 1000
= 16001 15026
refl 16000
law 16003
subst 16002 12535 15373 15438 16004
* 1 1000
= 13640 16006
refl 12536
law 16008
subst 16007 1000 14974 15064 16009
subst 15875 16000 15876 16005 16010
subst 15875 15876 15465 15999 16011
refl 12537
law 16013
subst 15874 12536 15465 16012 16014
subst 13642 15864 15467 15872 16015
subst 13642 15467 14263 15863 16016
subst 13642 14263 13649 15460 16017
subst 13642 13649 12538 14240 16018
mp 12539 13639 16019
mp 12534 2857 16020
intro 16021
gen 16022
mp 11625 11626 16023
intro 16024
dne 16025
mp 12503 2857 16026
intro 16027
gen 16028
mp 11625 11626 16029
intro 16030
dne 16031
mp 12470 2857 16032
intro 16033
gen 16034
mp 11625 11626 16035
intro 16036
dne 16037
intro 16038
intro 16039
intro 16040
gen 16041
gen 16042
gen 16043
gen 16044
gen 16045
mp 1724 12445 16046
intro 16047
mp 1238 2857 2857
intro 16049
intro 16050
mp 1240 2857 16051
intro 16052
dne 16053
spec 1133 112 2857
mp 1061 16055 2857
intro 16056
mp 1135 16054 16057
= 11688 112
= 11689 127
* 2533 534
= 16061 379
* 2616 705
= 16063 527
* 3820 794
= 16065 1
= 1 534
= 3039 1149
imp 16068 89
all 16069
imp 16070 89
+ 1154 794
= 17 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 16071 16077
imp 16078 89
imp 16079 89
imp 1145 16080
imp 16081 89
imp 16082 89
imp 748 16083
imp 16084 89
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
all 16089
imp 16090 89
= 3173 2665
imp 16092 89
all 16093
imp 16094 89
+ 2670 921
= 17 16096
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
imp 16095 16101
imp 16102 89
imp 16103 89
imp 2662 16104
imp 16105 89
imp 16106 89
imp 748 16107
imp 16108 89
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
all 16113
imp 16114 89
= 680 2665
imp 16116 89
all 16117
imp 16118 89
+ 2670 112
= 17 16120
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 16119 16125
imp 16126 89
imp 16127 89
imp 2662 16128
imp 16129 89
imp 16130 89
imp 748 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 16139 4556
imp 16115 16140
= 680 3061
imp 16142 89
all 16143
imp 16144 89
+ 3066 112
= 17 16146
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 16145 16151
imp 16152 89
imp 16153 89
imp 3058 16154
imp 16155 89
imp 16156 89
imp 748 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
all 16163
imp 16164 89
imp 16165 104
imp 3245 16166
all 16167
spec 1441 921 2857
spec 16168 527 16169
spec 16141 17 16170
mp 16091 16171 2857
mp 1174 16172 2857
refl 527
law 16174
subst 16067 527 17 16173 16175
* 4621 794
= 16177 112
= 1 527
= 2642 1186
imp 16180 89
all 16181
imp 16182 89
+ 1191 705
= 17 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 89
imp 1182 16192
imp 16193 89
imp 16194 89
imp 748 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
= 680 1149
imp 16204 89
all 16205
imp 16206 89
+ 1154 112
= 17 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16207 16213
imp 16214 89
imp 16215 89
imp 1145 16216
imp 16217 89
imp 16218 89
imp 748 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
all 16225
imp 16226 89
imp 16227 2902
imp 16091 16228
imp 16139 104
imp 3110 16230
all 16231
spec 1441 794 2857
spec 16232 379 16233
spec 16229 5 16234
mp 16203 16235 2857
mp 1211 16236 2857
refl 379
law 16238
subst 16179 379 5 16237 16239
* 70 794
= 16241 112
imp 7913 2829
imp 3164 16243
= 680 1186
imp 16245 89
all 16246
imp 16247 89
+ 1191 112
= 17 16249
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16248 16254
imp 16255 89
imp 16256 89
imp 1182 16257
imp 16258 89
imp 16259 89
imp 748 16260
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 104
imp 1211 16269
all 16270
spec 1441 534 2857
spec 16271 127 16272
spec 16244 1 16273
mp 2768 16274 2857
+ 794 534
= 1136 16276
+ 1 705
= 4545 16278
= 127 705
imp 16279 16280
spec 4551 534 4552
spec 16281 794 16282
+ 921 127
= 16284 1
+ 921 705
= 1 16286
refl 16276
law 16288
subst 16287 16276 921 2857 16289
subst 16285 921 16276 16290 2857
mp 16277 16283 16291
subst 5084 112 534 16292 2857
mp 3027 16275 16293
subst 4558 127 1 16294 4560
subst 16242 1 127 16295 2857
subst 16178 5 379 16240 16296
subst 16066 17 527 16176 16297
intro 16298
mp 1213 2857 2857
intro 16300
intro 16301
mp 1215 2857 16302
intro 16303
dne 16304
mp 1213 16299 16305
intro 16306
mp 1026 2857 2857
intro 16308
intro 16309
mp 1215 2857 16310
intro 16311
dne 16312
mp 1026 16307 16313
intro 16314
mp 1216 2857 2857
intro 16316
intro 16317
mp 1218 2857 16318
intro 16319
dne 16320
mp 1216 16315 16321
intro 16322
mp 1211 2857 2857
intro 16324
intro 16325
mp 1218 2857 16326
intro 16327
dne 16328
mp 1211 16323 16329
intro 16330
mp 1219 2857 2857
intro 16332
intro 16333
mp 1221 2857 16334
intro 16335
dne 16336
mp 1219 16331 16337
intro 16338
mp 1174 2857 2857
intro 16340
intro 16341
mp 1221 2857 16342
intro 16343
dne 16344
mp 1174 16339 16345
intro 16346
mp 1222 2857 2857
intro 16348
intro 16349
mp 1224 2857 16350
intro 16351
dne 16352
mp 1222 16347 16353
intro 16354
mp 1137 2857 2857
intro 16356
intro 16357
mp 1224 2857 16358
intro 16359
dne 16360
mp 1137 16355 16361
intro 16362
mp 1225 16363 2857
mp 16064 2857 16364
intro 16365
gen 16366
mp 1227 2857 16367
intro 16368
dne 16369
mp 16062 2857 16370
intro 16371
gen 16372
mp 1230 2857 16373
intro 16374
dne 16375
mp 16060 2857 16376
intro 16377
gen 16378
mp 1233 2857 16379
intro 16380
dne 16381
mp 16059 2857 16382
intro 16383
gen 16384
mp 1236 16058 16385
intro 16386
dne 16387
intro 16388
intro 16389
intro 16390
intro 16391
intro 16392
gen 16393
gen 16394
gen 16395
gen 16396
gen 16397
gen 16398
gen 16399
mp 1454 16048 16400
intro 16401
= 577 12363
imp 16403 89
all 16404
imp 16405 89
+ 12368 127
= 17 16407
imp 16408 89
all 16409
imp 16410 89
imp 16411 89
imp 16406 16412
imp 16413 89
imp 16414 89
imp 12361 16415
imp 16416 89
imp 16417 89
imp 748 16418
imp 16419 89
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
all 16424
imp 16425 89
imp 12388 104
imp 16426 16427
all 16428
all 16429
imp 1441 16430
all 16431
imp 913 104
imp 1309 16433
all 16434
all 16435
ind 1441
spec 915 5 2857
mp 1309 16438 2857
subst 2550 51 1 12349 16439
intro 16440
intro 16441
gen 16442
gen 16443
mp 16436 16437 16444
= 17 303
imp 16446 89
imp 1026 16447
imp 16448 89
imp 16449 89
all 16450
= 169 930
imp 16452 89
all 16453
imp 16454 89
imp 16455 772
all 16456
all 16457
* 9529 5
s 16459
= 680 16460
imp 16461 89
all 16462
imp 16463 89
* 1 16460
+ 16465 112
= 17 16466
imp 16467 89
all 16468
imp 16469 89
imp 16470 89
imp 16464 16471
imp 16472 89
imp 16473 89
imp 16458 16474
imp 16475 89
imp 16476 89
imp 748 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
= 5 586
imp 16486 89
imp 3325 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 16485 16492
spec 1412 17 2857
spec 16493 5 16494
mp 16426 16495 2857
= 17 586
imp 16497 89
imp 3325 16498
imp 16499 89
imp 16500 89
all 16501
= 577 16460
imp 16503 89
all 16504
imp 16505 89
+ 16465 127
= 17 16507
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
imp 16506 16512
imp 16513 89
imp 16514 89
imp 16458 16515
imp 16516 89
imp 16517 89
imp 748 16518
imp 16519 89
imp 16520 89
all 16521
imp 16522 89
imp 16523 89
all 16524
imp 16525 89
= 169 1070
imp 16527 89
all 16528
imp 16529 89
imp 16530 772
all 16531
all 16532
* 2435 5
s 16534
= 680 16535
imp 16536 89
all 16537
imp 16538 89
* 1 16535
+ 16540 112
= 17 16541
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
imp 16539 16546
imp 16547 89
imp 16548 89
imp 16533 16549
imp 16550 89
imp 16551 89
imp 748 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
imp 16559 89
= 5 12535
imp 16561 89
imp 3461 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
imp 16560 16567
spec 1412 112 2857
spec 16568 5 16569
mp 16526 16570 2857
= 13659 1
mp 16497 2857 2857
intro 16573
intro 16574
mp 16499 2857 16575
intro 16576
dne 16577
subst 4077 17 586 16578 4079
= 13659 12535
imp 3461 2550
imp 957 16581
imp 4869 104
imp 1820 16583
all 16584
spec 16585 5 2857
spec 16582 1 16586
= 112 583
imp 16588 89
imp 992 16589
mp 992 2857 2857
intro 16591
intro 16592
mp 16590 2857 16593
intro 16594
dne 16595
mp 992 16587 16596
mp 3325 2857 2857
intro 16598
intro 16599
mp 16499 2857 16600
intro 16601
dne 16602
mp 3325 16597 16603
refl 583
law 16605
subst 16580 5 1 16604 16606
subst 16572 586 17 16579 16607
mp 16588 2857 2857
intro 16609
intro 16610
mp 16590 2857 16611
intro 16612
dne 16613
subst 5124 583 17 16608 16614
mp 4155 2857 16615
intro 16616
gen 16617
mp 16502 16571 16618
intro 16619
dne 16620
mp 37 2857 16621
intro 16622
gen 16623
mp 16451 16496 16624
intro 16625
dne 16626
intro 16627
intro 16628
gen 16629
gen 16630
intro 16631
gen 16632
mp 16432 16445 16633
mp 1442 16402 16634
intro 16635
imp 16451 89
= 112 586
imp 16638 89
imp 3325 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
s 13659
= 7 16645
imp 16646 89
all 16647
imp 16648 89
* 1 16645
+ 16650 5
= 112 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16649 16656
imp 16657 89
imp 16658 89
all 16659
= 379 333
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 322 16665
imp 16666 89
imp 16667 89
all 16668
imp 16669 89
all 16670
spec 350 5 2857
spec 16671 1 16672
spec 348 112 16673
= 127 12535
imp 16675 89
imp 3461 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
spec 16679 1 2857
= 127 741
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 739 16687
imp 16688 89
= 527 333
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 322 16694
imp 16695 89
= 527 764
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 762 16701
imp 16702 89
imp 16696 16703
imp 996 16704
all 16705
all 16706
= 169 1001
imp 16708 89
all 16709
imp 16710 89
+ 1006 17
= 127 16712
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16711 16717
imp 16718 89
imp 16719 89
imp 16707 16720
imp 16721 89
imp 16722 89
imp 16689 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
spec 3323 17 2857
s 13684
= 733 16730
imp 16731 89
all 16732
imp 16733 89
* 1 16730
+ 16735 51
= 112 16736
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 16734 16741
imp 16742 89
* 756 127
s 16744
= 755 16745
imp 16746 89
all 16747
imp 16748 89
* 1 16745
+ 16750 753
= 379 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 16749 16756
imp 16757 89
imp 818 16758
imp 1372 16759
all 16760
all 16761
imp 16762 16659
imp 16763 89
imp 16764 89
imp 16743 16765
imp 16766 89
spec 16726 5 2857
mp 16743 2857 2857
= 7 399
imp 16770 89
all 16771
imp 16772 89
* 1 399
+ 16774 5
= 527 16775
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
imp 16773 16780
imp 16781 89
+ 5059 1
* 9129 379
s 16784
= 16783 16785
imp 16786 89
all 16787
imp 16788 89
* 1 16785
+ 16790 4464
= 527 16791
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 16789 16796
imp 16797 89
imp 16782 16798
imp 10041 16799
* 756 527
s 16801
= 755 16802
imp 16803 89
all 16804
imp 16805 89
* 1 16802
+ 16807 753
= 534 16808
imp 16809 89
all 16810
imp 16811 89
imp 16812 89
imp 16806 16813
imp 16814 89
imp 543 16815
imp 16530 16816
all 16817
spec 16818 5 2857
spec 16800 1 16819
= 2649 965
imp 16821 89
all 16822
imp 16823 89
= 2796 5
imp 16825 89
all 16826
imp 16827 89
imp 16828 4592
imp 4215 16829
imp 108 4388
imp 9363 16831
all 16832
spec 125 6 2857
spec 16833 527 16834
spec 16830 844 16835
mp 1372 16836 2857
spec 102 527 2857
mp 16824 16837 16838
mp 12358 16820 16839
mp 818 16840 2857
intro 16841
intro 16842
gen 16843
gen 16844
mp 16762 2857 16845
mp 16658 16846 2857
intro 16847
mp 16764 16769 16848
intro 16849
mp 16767 16768 16850
intro 16851
mp 16728 16729 16852
intro 16853
mp 3325 2857 16854
+ 1377 1
* 1643 17
s 16857
= 16856 16858
imp 16859 89
all 16860
imp 16861 89
* 1 16858
+ 16863 1376
= 112 16864
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 16862 16869
imp 16870 89
= 577 16858
imp 16872 89
all 16873
imp 16874 89
+ 16863 127
= 112 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 16875 16881
imp 16882 89
* 9529 112
s 16884
= 929 16885
imp 16886 89
all 16887
imp 16888 89
* 1 16885
+ 16890 379
= 127 16891
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 16889 16896
imp 16897 89
= 7 16885
imp 16899 89
all 16900
imp 16901 89
+ 16890 5
= 127 16903
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16902 16908
imp 16909 89
imp 16910 5124
imp 16898 16911
* 2435 127
s 16913
= 169 16914
imp 16915 89
all 16916
imp 16917 89
* 1 16914
+ 16919 17
= 379 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16918 16925
imp 16926 89
= 7 16914
imp 16928 89
all 16929
imp 16930 89
+ 16919 5
= 379 16932
imp 16933 89
all 16934
imp 16935 89
imp 16936 89
imp 16931 16937
imp 16938 89
imp 16939 104
imp 16927 16940
all 16941
= 169 399
imp 16943 89
all 16944
imp 16945 89
+ 16774 17
= 527 16947
imp 16948 89
all 16949
imp 16950 89
imp 16951 89
imp 16946 16952
imp 16953 89
imp 16782 104
imp 16954 16955
all 16956
all 16957
= 534 477
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 475 16963
imp 16964 89
= 534 632
imp 16966 89
all 16967
imp 16968 89
imp 16969 89
imp 631 16970
imp 16971 89
imp 16972 104
imp 16965 16973
all 16974
all 16975
all 16976
spec 645 17 2857
spec 16977 5 16978
spec 16958 576 16979
spec 16942 112 16980
spec 16912 586 16981
mp 16883 16982 2857
= 929 578
imp 16984 89
all 16985
imp 16986 89
= 2294 844
imp 16988 89
all 16989
imp 16990 89
s 13662
= 7 16992
imp 16993 89
all 16994
imp 16995 89
* 1 16992
+ 16997 5
= 127 16998
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 16996 17003
imp 17004 89
+ 1001 1
= 17006 16885
imp 17007 89
all 17008
imp 17009 89
+ 16890 1000
= 127 17011
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 17010 17016
imp 17017 89
imp 17005 17018
imp 16991 17019
imp 12358 16759
all 17021
spec 17022 127 2857
spec 17020 1 17023
spec 92 576 2857
mp 16987 17024 17025
mp 16658 17026 2857
mp 16871 16983 17027
mp 16638 16855 17028
intro 17029
mp 16641 16682 17030
intro 17031
mp 16681 2857 17032
intro 17033
gen 17034
mp 16660 16674 17035
intro 17036
dne 17037
intro 17038
mp 1356 2857 2857
intro 17040
intro 17041
mp 1358 2857 17042
intro 17043
dne 17044
mp 1356 17039 17045
intro 17046
mp 851 2857 2857
intro 17048
intro 17049
mp 1358 2857 17050
intro 17051
dne 17052
mp 851 17047 17053
intro 17054
mp 1359 2857 2857
intro 17056
intro 17057
mp 1361 2857 17058
intro 17059
dne 17060
mp 1359 17055 17061
intro 17062
mp 748 2857 2857
intro 17064
intro 17065
mp 1361 2857 17066
intro 17067
dne 17068
mp 748 17063 17069
intro 17070
mp 1362 17071 2857
mp 16644 2857 17072
intro 17073
gen 17074
mp 1364 2857 17075
intro 17076
dne 17077
mp 16637 2857 17078
intro 17079
gen 17080
mp 1367 2857 17081
intro 17082
dne 17083
intro 17084
gen 17085
gen 17086
mp 1413 16636 17087
intro 17088
imp 204 89
spec 574 1 2857
spec 573 5 17091
mp 17090 17092 2857
mp 186 2857 17093
intro 17094
dne 17095
intro 17096
gen 17097
gen 17098
mp 1344 17089 17099
intro 17100
imp 752 1258
= 2 17
imp 17103 89
all 17104
imp 17105 89
= 1260 379
imp 957 1318
imp 17108 89
imp 17109 89
imp 17107 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17106 17124
imp 17125 89
imp 17102 17126
imp 17127 89
* 55 51
= 17129 1
+ 0 5
= 17131 5
+ 0 17
= 17133 17
= 17129 5
= 680 0
imp 17136 89
all 17137
imp 17138 89
imp 17139 1258
= 1260 527
imp 1097 1318
imp 17142 89
imp 17143 89
imp 17141 17144
imp 17145 89
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 4110 17158
imp 17159 89
imp 17140 17160
imp 17161 89
imp 17135 17162
imp 1402 17163
imp 787 17164
imp 1437 17165
imp 17134 17166
= 1260 112
= 577 0
imp 17169 89
all 17170
imp 17171 89
imp 17172 1258
= 1260 534
imp 1796 1318
imp 17175 89
imp 17176 89
imp 17174 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 4146 17191
imp 17192 89
imp 17173 17193
imp 17194 89
imp 1311 17195
imp 1026 17196
imp 1309 17197
imp 11376 17198
imp 17168 17199
all 17200
+ 0 127
= 17202 127
= 929 0
imp 17204 89
all 17205
imp 17206 89
imp 17207 1258
= 1260 705
imp 1503 1318
imp 17210 89
imp 17211 89
imp 17209 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 5001 17226
imp 17227 89
imp 17208 17228
imp 17229 89
imp 1311 17230
imp 3325 17231
imp 1309 17232
imp 1285 17233
imp 17203 17234
all 17235
all 17236
= 2294 0
imp 17238 89
all 17239
imp 17240 89
imp 17241 1258
= 2 527
imp 17243 89
all 17244
imp 17245 89
= 1260 794
imp 6309 1318
imp 17248 89
imp 17249 89
imp 17247 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
imp 17246 17264
imp 17265 89
imp 17242 17266
imp 17267 89
imp 1311 17268
imp 1026 17269
imp 1309 17270
imp 957 17271
imp 17107 17272
all 17273
all 17274
all 17275
= 1124 0
imp 17277 89
all 17278
imp 17279 89
imp 17280 1129
= 2 534
imp 17282 89
all 17283
imp 17284 89
= 1260 921
imp 1309 1217
imp 17287 89
imp 17288 89
imp 1174 17289
imp 17290 89
imp 17291 89
imp 17286 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17285 17306
imp 17307 89
imp 17281 17308
imp 17309 89
imp 1123 17310
imp 1026 17311
imp 1309 17312
imp 1097 17313
imp 17141 17314
all 17315
all 17316
all 17317
all 17318
spec 11591 0 11592
spec 17319 51 17320
spec 17276 5 17321
spec 17237 1 17322
spec 17201 51 17323
spec 17167 1 17324
spec 3 5 2857
mp 17132 17325 17326
mp 843 17327 2857
mp 787 17328 2857
mp 843 17329 2857
* 734 51
= 17331 1
= 17331 52
refl 17129
law 17334
subst 17333 55 1 15427 17335
subst 17332 52 1 11608 17336
mp 17130 17330 17337
mp 17128 2857 17338
intro 17339
gen 17340
mp 887 11304 17341
intro 17342
dne 17343
gen 17344
mp 1340 17101 17345
intro 17346
spec 181 527 2857
= 2649 5
imp 17349 89
all 17350
imp 17351 89
= 2642 5
imp 17353 89
all 17354
imp 17355 89
imp 17352 17356
imp 2646 17357
= 3039 17
imp 17359 89
all 17360
imp 17361 89
= 3039 5
imp 17363 89
all 17364
imp 17365 89
imp 108 17366
imp 17362 17367
all 17368
spec 125 844 2857
spec 17369 379 17370
spec 17358 527 17371
mp 1128 17372 2857
mp 1135 17373 16057
mp 11511 17348 17374
intro 17375
dne 17376
intro 17377
mp 1130 2857 17378
+ 705 527
= 17380 794
imp 4869 2123
imp 17382 89
imp 17383 89
imp 2120 17384
imp 17385 89
imp 17386 89
imp 6309 17387
imp 17388 89
imp 17389 89
imp 17381 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
spec 1235 112 2857
+ 534 379
= 17403 705
= 1124 1478
imp 17405 89
all 17406
imp 17407 89
+ 1483 534
= 17 17409
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
imp 17408 17414
imp 17415 89
imp 17416 89
imp 1475 17417
imp 17418 89
imp 17419 89
imp 748 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 13941 89
imp 3461 17429
imp 17430 89
imp 17431 89
imp 1538 17432
imp 17433 89
imp 17434 89
imp 17428 17435
imp 17436 89
imp 17437 89
imp 17404 17438
imp 17439 89
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
all 17444
imp 17445 89
spec 17399 17 2857
= 9775 534
imp 13933 89
imp 3325 17449
imp 17450 89
imp 17451 89
imp 1097 17452
imp 17453 89
imp 17454 89
imp 5955 17455
imp 17456 89
imp 17457 89
imp 17448 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
spec 17444 5 2857
spec 17461 1 2857
mp 1061 2857 2857
mp 1097 2857 2857
mp 1121 2857 2857
mp 1123 16308 2857
intro 17469
mp 1617 17468 17470
intro 17471
mp 1734 17467 17472
intro 17473
mp 1737 17466 17474
intro 17475
mp 1740 17465 17476
intro 17477
mp 17463 17464 17478
intro 17479
mp 17446 17447 17480
intro 17481
mp 17401 17402 17482
intro 17483
intro 17484
mp 1238 17379 17485
intro 17486
intro 17487
intro 17488
intro 17489
intro 17490
intro 17491
gen 17492
gen 17493
gen 17494
gen 17495
gen 17496
gen 17497
gen 17498
mp 1253 17347 17499
intro 17500
intro 4118
mp 918 2857 17502
spec 181 5 2857
imp 108 4592
imp 1731 17505
spec 16833 1 16834
spec 17506 5 17507
mp 186 17508 2857
mp 204 17509 2857
mp 11308 17504 17510
intro 17511
dne 17512
intro 17513
mp 1053 17503 17514
intro 17515
intro 17516
gen 17517
gen 17518
mp 1059 17501 17519
intro 17520
= 5 51
= 17 51
= 577 16730
imp 17524 89
all 17525
imp 17526 89
+ 16735 127
= 112 17528
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 17527 17533
imp 17534 89
= 7 16730
imp 17536 89
all 17537
imp 17538 89
+ 16735 5
= 112 17540
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
imp 17539 17545
imp 17546 89
imp 17547 4205
imp 17535 17548
s 13687
= 169 17550
imp 17551 89
all 17552
imp 17553 89
* 1 17550
+ 17555 17
= 127 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 89
imp 17554 17561
imp 17562 89
= 7 17550
imp 17564 89
all 17565
imp 17566 89
+ 17555 5
= 127 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17567 17573
imp 17574 89
imp 17575 104
imp 17563 17576
all 17577
= 527 477
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
imp 475 17583
imp 17584 89
= 527 632
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 631 17590
imp 17591 89
imp 17592 104
imp 17585 17593
all 17594
all 17595
all 17596
spec 645 5 2857
spec 17597 1 17598
spec 643 0 17599
spec 17578 17 17600
spec 17549 51 17601
mp 901 17602 2857
mp 748 17603 2857
intro 17604
mp 901 2857 2857
intro 17606
intro 17607
mp 903 2857 17608
intro 17609
dne 17610
mp 901 17605 17611
intro 17612
mp 775 2857 2857
intro 17614
intro 17615
mp 903 2857 17616
intro 17617
dne 17618
mp 775 17613 17619
intro 17620
mp 904 2857 2857
intro 17622
intro 17623
mp 906 2857 17624
intro 17625
dne 17626
mp 904 17621 17627
intro 17628
mp 906 2857 17066
intro 17630
dne 17631
mp 748 17629 17632
intro 17633
mp 907 17634 2857
mp 17523 2857 17635
intro 17636
gen 17637
mp 909 2857 17638
intro 17639
dne 17640
mp 17522 2857 17641
intro 17642
gen 17643
mp 912 2857 17644
intro 17645
dne 17646
intro 17647
gen 17648
mp 916 17521 17649
intro 17650
imp 1368 89
all 17652
imp 17653 89
imp 888 17654
all 17655
imp 913 89
all 17657
imp 17658 89
ind 888
spec 17657 51 2857
mp 787 17661 2857
intro 17662
mp 17659 17660 17663
imp 12388 89
all 17665
imp 17666 89
spec 17665 58 2857
* 578 112
s 17669
+ 17670 1
= 17671 12363
imp 17672 89
all 17673
imp 17674 89
+ 12368 17669
= 17 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17675 17681
imp 17682 89
imp 17683 89
imp 12361 17684
imp 17685 89
imp 17686 89
imp 748 17687
imp 17688 89
imp 17689 89
all 17690
imp 17691 89
imp 17692 89
all 17693
imp 17694 89
imp 1402 17695
spec 884 5 2857
spec 17696 1 17697
mp 843 17698 2857
mp 882 17668 17699
intro 17700
mp 17667 2857 17701
intro 17702
gen 17703
mp 887 2857 17704
intro 17705
dne 17706
intro 17707
gen 17708
mp 17656 17664 17709
mp 889 17651 17710
intro 17711
* 578 127
s 17713
+ 17714 1
= 17715 12363
imp 17716 89
all 17717
imp 17718 89
+ 12368 17713
= 17 17720
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 17719 17725
imp 17726 89
imp 17727 89
imp 12361 17728
imp 17729 89
imp 17730 89
imp 748 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
* 844 379
s 17740
+ 17741 1
= 17742 16460
imp 17743 89
all 17744
imp 17745 89
+ 16465 17740
= 17 17747
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
imp 17746 17752
imp 17753 89
imp 17754 89
imp 16458 17755
imp 17756 89
imp 17757 89
imp 748 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
= 7 396
imp 17767 89
all 17768
imp 17769 89
* 1 396
+ 17771 5
= 527 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 17770 17777
imp 17778 89
imp 17779 340
imp 16455 17780
all 17781
all 17782
imp 17783 89
imp 17754 17784
imp 17785 89
imp 17786 89
all 17787
imp 17788 89
imp 17789 89
all 17790
imp 543 340
imp 16530 17792
all 17793
all 17794
imp 17795 89
imp 16548 17796
imp 17797 89
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
all 17802
imp 17803 89
* 298 17
= 794 707
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 704 17810
imp 17811 89
imp 17812 340
imp 698 17813
all 17814
all 17815
imp 17816 89
imp 694 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
all 17823
imp 17824 89
all 17825
all 17826
spec 730 5 2857
spec 17827 1 17828
spec 728 298 17829
spec 17804 17805 17830
* 965 527
s 17832
+ 17833 1
= 17834 16535
imp 17835 89
all 17836
imp 17837 89
+ 16540 17832
= 17 17839
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 17838 17844
imp 17845 89
imp 17846 89
imp 16533 17847
imp 17848 89
imp 17849 89
imp 748 17850
imp 17851 89
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
* 930 534
s 17859
+ 17860 1
= 17861 10150
imp 17862 89
all 17863
imp 17864 89
+ 10155 17859
= 17 17866
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
imp 17865 17871
imp 17872 89
imp 17873 89
imp 10148 17874
imp 17875 89
imp 17876 89
imp 748 17877
imp 17878 89
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
all 17883
imp 17884 89
= 112 741
imp 17886 89
all 17887
imp 17888 89
imp 17889 89
imp 739 17890
imp 17891 89
= 379 764
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
imp 762 17897
imp 17898 89
imp 16667 17899
imp 16530 17900
all 17901
all 17902
= 112 17839
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 17838 17908
imp 17909 89
imp 17910 89
imp 17903 17911
imp 17912 89
imp 17913 89
imp 17892 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
spec 17883 5 2857
spec 17917 1 2857
= 733 17550
imp 17922 89
all 17923
imp 17924 89
+ 17555 51
= 127 17926
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 17925 17931
imp 17932 89
= 231 844
imp 17934 89
all 17935
imp 17936 89
= 231 965
imp 17938 89
all 17939
imp 17940 89
* 51 127
s 17942
= 7 17943
imp 17944 89
all 17945
imp 17946 89
* 1 17943
+ 17948 5
= 379 17949
imp 17950 89
all 17951
imp 17952 89
imp 17953 89
imp 17947 17954
imp 17955 89
imp 17956 17547
imp 17941 17957
spec 17782 0 2857
spec 17958 51 17959
spec 235 379 2857
mp 17937 17960 17961
mp 17933 17962 2857
mp 748 2857 17963
= 5 534
imp 17965 89
* 756 379
s 17967
= 755 17968
imp 17969 89
all 17970
imp 17971 89
* 1 17968
+ 17973 753
= 527 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17972 17979
imp 17980 89
= 10131 930
imp 17982 89
all 17983
imp 17984 89
= 9130 1070
imp 17986 89
all 17987
imp 17988 89
* 9129 527
s 17990
= 7 17991
imp 17992 89
all 17993
imp 17994 89
* 1 17991
+ 17996 5
= 534 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17995 18002
imp 18003 89
* 9129 127
s 18005
= 7 18006
imp 18007 89
all 18008
imp 18009 89
* 1 18006
+ 18011 5
= 379 18012
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
imp 18010 18017
imp 18018 89
imp 18004 18019
imp 17989 18020
imp 714 17779
imp 10145 18022
all 18023
spec 18024 6 2857
spec 18021 58 18025
= 9130 6
imp 18027 89
all 18028
imp 18029 89
imp 4592 18030
spec 175 6 2857
spec 18031 534 18032
mp 996 18033 2857
mp 17985 18026 18034
* 298 527
s 18036
= 7 18037
imp 18038 89
all 18039
imp 18040 89
* 1 18037
+ 18042 5
= 534 18043
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 18041 18048
imp 18049 89
= 16783 17991
imp 18051 89
all 18052
imp 18053 89
+ 17996 4464
= 534 18055
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
imp 18054 18060
imp 18061 89
imp 18050 18062
imp 4241 18063
* 756 534
s 18065
= 755 18066
imp 18067 89
all 18068
imp 18069 89
* 1 18066
+ 18071 753
= 705 18072
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
imp 18070 18077
imp 18078 89
imp 714 18079
imp 925 18080
all 18081
spec 18082 5 2857
spec 18064 1 18083
mp 996 18084 2857
all 18024
imp 1917 804
all 18087
all 18088
= 680 1070
imp 18090 89
all 18091
imp 18092 89
imp 639 18050
imp 18093 18094
imp 18089 18095
* 168 794
s 18097
= 7 18098
imp 18099 89
all 18100
imp 18101 89
* 1 18098
+ 18103 5
= 921 18104
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
imp 18102 18109
imp 18110 89
imp 18111 714
imp 1583 18112
all 18113
all 18114
imp 17779 714
imp 10145 18116
imp 18115 18117
all 18118
* 168 921
s 18120
= 7 18121
imp 18122 89
all 18123
imp 18124 89
* 1 18121
+ 18126 5
= 1062 18127
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
imp 18125 18132
imp 18133 89
imp 18134 803
imp 526 18135
all 18136
all 18137
imp 543 803
imp 811 18139
imp 18138 18140
all 18141
all 18142
* 168 1062
s 18144
= 7 18145
imp 18146 89
all 18147
imp 18148 89
* 1 18145
+ 18150 5
= 1183 18151
imp 18152 89
all 18153
imp 18154 89
imp 18155 89
imp 18149 18156
imp 18157 89
= 921 536
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
imp 533 18163
imp 18164 89
imp 18158 18165
imp 526 18166
all 18167
all 18168
= 705 658
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 656 18174
imp 18175 89
imp 18176 18111
imp 811 18177
imp 18169 18178
all 18179
all 18180
all 18181
* 168 1183
s 18183
= 7 18184
imp 18185 89
all 18186
imp 18187 89
* 1 18184
+ 18189 5
= 1146 18190
imp 18191 89
all 18192
imp 18193 89
imp 18194 89
imp 18188 18195
imp 18196 89
imp 18197 543
imp 526 18198
all 18199
all 18200
imp 818 18134
imp 811 18202
imp 18201 18203
all 18204
all 18205
all 18206
all 18207
= 1175 796
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
imp 793 18213
imp 18214 89
imp 18215 543
imp 526 18216
all 18217
all 18218
= 1183 536
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
imp 533 18224
imp 18225 89
imp 818 18226
imp 811 18227
imp 18219 18228
all 18229
all 18230
all 18231
all 18232
all 18233
spec 827 379 2857
spec 18234 127 18235
spec 18208 112 18236
spec 18182 17 18237
spec 18143 965 18238
spec 18119 5 18239
spec 18096 1 18240
mp 18086 18241 2857
mp 16455 18242 2857
mp 340 18243 2857
mp 17779 18085 18244
mp 17981 18035 18245
intro 18246
= 25 705
imp 18248 89
all 18249
imp 18250 89
imp 2551 4592
imp 121 18252
spec 210 5 2857
spec 18253 534 18254
= 680 6
imp 18256 89
all 18257
imp 18258 89
imp 18259 121
spec 267 5 2857
spec 18260 534 18261
mp 16455 18262 2857
mp 18251 18255 18263
mp 17966 18264 2857
mp 996 18247 18265
mp 771 2857 18266
intro 18267
* 6 17
s 18269
+ 18270 1
s 6
* 18272 127
s 18273
= 18271 18274
imp 18275 89
all 18276
imp 18277 89
* 1 18274
+ 18279 18269
= 379 18280
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
imp 18278 18285
imp 18286 89
subst 5347 5 534 2857 5474
+ 1072 1
* 1921 127
s 18290
= 18289 18291
imp 18292 89
all 18293
imp 18294 89
* 1 18291
+ 18296 1071
= 379 18297
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 18295 18302
imp 18303 89
= 7 12541
imp 18305 89
all 18306
imp 18307 89
* 1 12541
+ 18309 5
= 127 18310
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 18308 18315
imp 18316 89
= 1124 12541
imp 18318 89
all 18319
imp 18320 89
+ 18309 534
= 127 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18321 18327
imp 18328 89
= 2642 12568
imp 18330 89
all 18331
imp 18332 89
* 1 12568
+ 18334 705
= 379 18335
imp 18336 89
all 18337
imp 18338 89
imp 18339 89
imp 18333 18340
imp 18341 89
= 7 12568
imp 18343 89
all 18344
imp 18345 89
+ 18334 5
= 379 18347
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 18346 18352
imp 18353 89
imp 18354 4556
imp 18342 18355
= 169 12595
imp 18357 89
all 18358
imp 18359 89
* 1 12595
+ 18361 17
= 527 18362
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
imp 18360 18367
imp 18368 89
= 7 12595
imp 18370 89
all 18371
imp 18372 89
+ 18361 5
= 527 18374
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
imp 18373 18379
imp 18380 89
imp 18381 104
imp 18369 18382
all 18383
= 169 18037
imp 18385 89
all 18386
imp 18387 89
+ 18042 17
= 534 18389
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
imp 18388 18394
imp 18395 89
imp 18050 104
imp 18396 18397
all 18398
all 18399
= 705 477
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 475 18405
imp 18406 89
= 705 632
imp 18408 89
all 18409
imp 18410 89
imp 18411 89
imp 631 18412
imp 18413 89
imp 18414 104
imp 18407 18415
all 18416
all 18417
all 18418
spec 645 112 2857
spec 18419 17 18420
spec 18400 534 18421
spec 18384 527 18422
spec 18356 1 18423
* 930 379
s 18425
= 1124 18426
imp 18427 89
all 18428
imp 18429 89
* 1 18426
+ 18431 534
= 527 18432
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 18430 18437
imp 18438 89
= 2642 930
imp 18440 89
all 18441
imp 18442 89
= 3039 1070
imp 18444 89
all 18445
imp 18446 89
* 1070 527
s 18448
= 7 18449
imp 18450 89
all 18451
imp 18452 89
* 1 18449
+ 18454 5
= 534 18455
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
imp 18453 18460
imp 18461 89
imp 18462 18354
imp 18447 18463
spec 18024 534 2857
spec 18464 527 18465
spec 92 965 2857
mp 18443 18466 18467
mp 18439 18468 2857
mp 18329 18424 18469
= 169 440
imp 18471 89
all 18472
imp 18473 89
* 1 440
+ 18475 17
= 379 18476
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
imp 18474 18481
imp 18482 89
subst 18483 5 534 2857 2857
mp 18317 18470 18484
subst 18304 527 1 18485 2857
subst 18287 534 5 18288 18486
mp 771 2857 18487
intro 18488
mp 17966 18268 18489
intro 18490
dne 18491
intro 18492
intro 18493
gen 18494
gen 18495
mp 16458 2857 18496
mp 17754 18497 2857
intro 18498
mp 17757 17964 18499
intro 18500
mp 17760 17921 18501
intro 18502
mp 17919 17920 18503
intro 18504
intro 18505
mp 17783 2857 2857
intro 18507
intro 18508
mp 17785 2857 18509
intro 18510
dne 18511
mp 17783 18506 18512
intro 18513
mp 17754 2857 2857
intro 18515
intro 18516
mp 17785 2857 18517
intro 18518
dne 18519
mp 17754 18514 18520
intro 18521
mp 17786 18522 2857
mp 17885 2857 18523
intro 18524
gen 18525
mp 17788 2857 18526
intro 18527
dne 18528
mp 17858 2857 18529
intro 18530
gen 18531
mp 17791 17831 18532
intro 18533
dne 18534
intro 18535
mp 694 2857 2857
intro 18537
intro 18538
mp 833 2857 18539
intro 18540
dne 18541
mp 694 18536 18542
intro 18543
mp 831 2857 2857
intro 18545
intro 18546
mp 833 2857 18547
intro 18548
dne 18549
mp 831 18544 18550
intro 18551
mp 834 2857 2857
intro 18553
intro 18554
mp 836 2857 18555
intro 18556
dne 18557
mp 834 18552 18558
intro 18559
mp 836 2857 17066
intro 18561
dne 18562
mp 748 18560 18563
intro 18564
mp 837 18565 2857
mp 17766 2857 18566
intro 18567
gen 18568
mp 839 2857 18569
intro 18570
dne 18571
mp 17739 2857 18572
intro 18573
gen 18574
mp 842 2857 18575
intro 18576
dne 18577
intro 18578
gen 18579
gen 18580
mp 885 17712 18581
intro 18582
* 298 534
s 18584
= 7 18585
imp 18586 89
all 18587
imp 18588 89
* 1 18585
+ 18590 5
= 705 18591
imp 18592 89
all 18593
imp 18594 89
imp 18595 89
imp 18589 18596
imp 18597 89
imp 18598 89
all 18599
imp 803 89
all 18601
imp 18602 89
= 921 333
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 322 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
all 18613
spec 350 527 2857
spec 18614 379 18615
spec 18603 5 18616
= 169 18585
imp 18618 89
all 18619
imp 18620 89
+ 18590 17
= 705 18622
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 18621 18627
imp 18628 89
* 576 705
s 18630
= 7 18631
imp 18632 89
all 18633
imp 18634 89
* 1 18631
+ 18636 5
= 794 18637
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 18635 18642
imp 18643 89
* 576 527
s 18645
= 169 18646
imp 18647 89
all 18648
imp 18649 89
* 1 18646
+ 18651 17
= 534 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 18650 18657
imp 18658 89
= 7 18646
imp 18660 89
all 18661
imp 18662 89
+ 18651 5
= 534 18664
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18663 18669
imp 18670 89
imp 18671 104
imp 18659 18672
* 578 534
s 18674
= 169 18675
imp 18676 89
all 18677
imp 18678 89
* 1 18675
+ 18680 17
= 705 18681
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
imp 18679 18686
imp 18687 89
= 7 18675
imp 18689 89
all 18690
imp 18691 89
+ 18680 5
= 705 18693
imp 18694 89
all 18695
imp 18696 89
imp 18697 89
imp 18692 18698
imp 18699 89
imp 18700 104
imp 18688 18701
all 18702
* 298 705
s 18704
= 169 18705
imp 18706 89
all 18707
imp 18708 89
* 1 18705
+ 18710 17
= 794 18711
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18709 18716
imp 18717 89
= 7 18705
imp 18719 89
all 18720
imp 18721 89
+ 18710 5
= 794 18723
imp 18724 89
all 18725
imp 18726 89
imp 18727 89
imp 18722 18728
imp 18729 89
imp 18730 104
imp 18718 18731
all 18732
all 18733
= 921 477
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
imp 475 18739
imp 18740 89
= 921 632
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 631 18746
imp 18747 89
imp 18748 104
imp 18741 18749
all 18750
all 18751
all 18752
spec 645 379 2857
spec 18753 127 18754
spec 18734 17 18755
spec 18703 1 18756
spec 18673 5 18757
imp 18644 18671
imp 1577 18759
imp 698 18112
all 18761
spec 18762 17 2857
spec 18760 1 18763
mp 1911 18764 2857
mp 18598 18765 2857
mp 16782 18758 18766
mp 16954 18767 2857
subst 18644 1 5 18768 2857
mp 18629 2857 18769
intro 18770
gen 18771
mp 18600 18617 18772
intro 18773
dne 18774
intro 18775
intro 18776
intro 18777
gen 18778
gen 18779
gen 18780
gen 18781
gen 18782
gen 18783
gen 18784
mp 828 18583 18785
intro 18786
= 51 741
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
imp 739 18792
imp 18793 89
= 51 333
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 322 18799
imp 18800 89
= 51 764
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 762 18806
imp 18807 89
imp 18801 18808
imp 752 18809
all 18810
all 18811
imp 18794 89
imp 18812 18813
imp 18814 89
imp 18815 89
imp 18794 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
spec 785 51 2857
s 5053
= 733 18823
imp 18824 89
all 18825
imp 18826 89
* 1 18823
+ 18828 51
= 51 18829
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18827 18834
imp 18835 89
* 168 51
s 18837
= 7 18838
imp 18839 89
all 18840
imp 18841 89
* 1 18838
+ 18843 5
= 51 18844
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
imp 18842 18849
imp 18850 89
* 756 51
s 18852
= 755 18853
imp 18854 89
all 18855
imp 18856 89
* 1 18853
+ 18858 753
= 51 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
imp 18857 18864
imp 18865 89
imp 18851 18866
imp 752 18867
all 18868
all 18869
imp 18836 89
imp 18870 18871
imp 18872 89
imp 18873 89
imp 18836 18874
imp 18875 89
spec 18819 51 2857
+ 732 0
= 18878 18823
spec 18825 0 2857
= 18878 1
+ 51 51
= 1 18823
= 18823 1
= 1 18882
= 18882 1
+ 51 0
s 18887
= 18888 193
refl 18888
law 18890
subst 18889 18887 51 11143 18891
addS 51 0
law 18893
subst 18886 18888 732 18892 18894
refl 18882
law 18896
subst 18885 18882 732 18895 18897
= 18823 193
refl 18823
law 18900
subst 18899 5053 51 5217 18901
subst 18884 732 18882 18898 18902
subst 18883 18823 18882 18903 18901
+ 18882 0
add0 18882
law 18906
= 18878 4022
refl 18878
law 18909
subst 18908 732 18882 18898 18910
subst 18881 18905 18882 18907 18911
subst 18881 18882 18823 18904 18912
mp 18879 18880 18913
intro 18914
mp 18827 2857 18915
* 0 18823
+ 18917 51
= 51 18918
spec 18831 0 2857
= 1 18918
= 18918 1
+ 0 51
spec 3 51 2857
+ 1 51
= 18918 18925
= 18917 1
* 0 18882
spec 49 18882 2857
= 18917 48
refl 18917
law 18931
subst 18930 18823 18882 18903 18932
subst 18927 18928 0 18929 18933
refl 18918
law 18935
subst 18926 18917 0 18934 18936
subst 18922 18923 51 18924 18937
subst 18921 18918 51 18938 18936
mp 18919 18920 18939
intro 18940
mp 18833 18916 18941
intro 18942
mp 18836 2857 18943
imp 97 4592
imp 17139 18945
spec 16833 0 16834
spec 18946 5 18947
mp 752 18948 2857
spec 97 5 2857
mp 17106 18949 18950
mp 11308 17504 18951
intro 18952
dne 18953
intro 18954
intro 18955
gen 18956
gen 18957
mp 18870 2857 18958
mp 18836 18959 18943
intro 18960
mp 18873 18944 18961
intro 18962
mp 18876 18877 18963
intro 18964
mp 18821 18822 18965
intro 18966
mp 787 18787 18967
intro 18968
imp 378 283
imp 244 18970
all 18971
+ 379 17
+ 18973 1
= 18974 5
imp 18975 89
all 18976
imp 18977 89
imp 18978 89
imp 18972 18979
imp 18980 89
imp 18981 89
imp 244 18982
imp 18983 89
imp 18984 89
all 18985
+ 1771 1
= 18987 5
imp 18988 89
all 18989
imp 18990 89
imp 18991 89
imp 286 18992
imp 18993 89
imp 18994 89
imp 244 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
spec 296 113 2857
spec 19000 5 19001
imp 803 340
imp 1372 19003
all 19004
all 19005
imp 19006 89
imp 1425 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 714 665
imp 698 19016
all 19017
all 19018
imp 19019 89
all 19020
= 2052 5
imp 19022 89
all 19023
imp 19024 89
imp 10256 283
imp 244 19026
all 19027
imp 803 665
imp 1372 19029
all 19030
all 19031
imp 19032 89
all 19033
imp 19034 89
imp 4435 19035
imp 19028 19036
imp 244 19037
imp 18111 665
imp 526 19039
all 19040
all 19041
imp 19042 89
all 19043
imp 19044 89
imp 17352 19045
imp 286 19046
imp 244 19047
all 19048
= 1062 536
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
imp 533 19054
imp 19055 89
imp 19056 665
imp 526 19057
all 19058
all 19059
imp 19060 89
all 19061
imp 19062 89
imp 16828 19063
imp 286 19064
imp 244 19065
all 19066
all 19067
spec 678 127 2857
spec 19068 112 19069
spec 19049 17 19070
spec 19038 1 19071
mp 244 19072 2857
mp 18972 19073 2857
= 2052 18973
imp 19075 89
all 19076
imp 19077 89
= 1131 1771
imp 19079 89
all 19080
imp 19081 89
imp 18991 4435
imp 19082 19083
= 2649 17
imp 19085 89
all 19086
imp 19087 89
imp 108 17352
imp 19088 19089
all 19090
spec 125 127 2857
spec 19091 13819 19092
spec 19084 1 19093
= 13819 13819
spec 19076 5 2857
refl 13819
law 19097
mp 19095 19096 19098
intro 19099
mp 19078 19094 19100
mp 18978 19101 2857
mp 19025 19074 19102
imp 18111 340
imp 996 19104
all 19105
all 19106
imp 19107 89
imp 11364 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
= 577 17670
imp 19117 89
all 19118
imp 19119 89
* 1 17670
+ 19121 127
= 5 19122
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
imp 19120 19127
imp 19128 89
= 127 17772
imp 19130 89
all 19131
imp 19132 89
imp 19133 89
imp 17770 19134
imp 19135 89
= 112 17772
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 17770 19141
imp 19142 89
imp 19136 19143
imp 1372 19144
all 19145
all 19146
imp 19147 89
imp 19129 19148
imp 19149 89
imp 19150 89
all 19151
imp 10256 431
imp 244 19153
all 19154
imp 4439 512
imp 244 19156
all 19157
* 844 127
s 19159
= 169 19160
imp 19161 89
all 19162
imp 19163 89
* 1 19160
+ 19165 17
= 5 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19164 19171
imp 19172 89
= 379 536
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
imp 533 19178
imp 19179 89
imp 19180 550
imp 996 19181
all 19182
all 19183
imp 19184 89
imp 19173 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
imp 279 19190
imp 19158 19191
imp 508 19192
imp 279 383
imp 244 19194
all 19195
= 5 16947
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
imp 16946 19201
imp 19202 89
= 527 707
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
imp 704 19208
imp 19209 89
= 112 707
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 704 19215
imp 19216 89
imp 19210 19217
imp 526 19218
all 19219
all 19220
imp 19221 89
imp 19203 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 378 19227
imp 19196 19228
imp 374 19229
all 19230
spec 566 1 2857
spec 565 5 19232
spec 19231 112 19233
spec 19193 17 19234
mp 240 19235 2857
mp 19155 19236 2857
= 18987 17
imp 19238 89
all 19239
imp 19240 89
= 113 1771
imp 19242 89
all 19243
imp 19244 89
= 128 10413
imp 19246 89
all 19247
imp 19248 89
+ 10413 1
= 19250 5
imp 19251 89
all 19252
imp 19253 89
imp 19254 650
imp 19249 19255
= 2052 17
imp 19257 89
all 19258
imp 19259 89
imp 108 19025
imp 19260 19261
all 19262
spec 125 17 2857
spec 19263 18973 19264
spec 19256 5 19265
+ 17 379
= 19267 18973
spec 19243 379 2857
+ 1 112
= 113 19270
spec 15 17 2857
spec 19271 379 19272
mp 19268 19269 19273
intro 19274
mp 19245 19266 19275
mp 19241 19276 2857
mp 117 19237 19277
= 2294 967
imp 19279 89
all 19280
imp 19281 89
+ 972 527
= 17 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19282 19288
imp 19289 89
imp 18134 340
imp 961 19291
all 19292
all 19293
imp 19294 89
imp 19290 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
all 19301
imp 19302 89
spec 19301 1 2857
imp 803 19143
imp 1372 19305
all 19306
all 19307
imp 19308 89
imp 19129 19309
imp 19310 89
spec 19111 17 2857
mp 19129 2857 2857
= 379 18043
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
imp 18041 19318
imp 19319 89
= 127 18043
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
imp 18041 19325
imp 19326 89
imp 19320 19327
imp 4215 19328
= 379 707
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 704 19334
imp 19335 89
imp 19210 19336
imp 961 19337
all 19338
spec 19339 5 2857
spec 19329 1 19340
mp 1372 19341 2857
* 298 794
s 19343
= 7 19344
imp 19345 89
all 19346
imp 19347 89
* 1 19344
+ 19349 5
= 921 19350
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
imp 19348 19355
imp 19356 89
imp 19357 19320
imp 4215 19358
imp 18134 19210
imp 961 19360
all 19361
spec 19362 5 2857
spec 19359 1 19363
mp 1372 19364 2857
mp 803 19365 2857
mp 19136 19342 19366
intro 19367
intro 19368
gen 19369
gen 19370
mp 19308 19313 19371
intro 19372
mp 19311 19312 19373
intro 19374
mp 19113 19304 19375
intro 19376
intro 19377
mp 19147 2857 2857
intro 19379
intro 19380
mp 19149 2857 19381
intro 19382
dne 19383
mp 19147 19378 19384
intro 19385
intro 19313
intro 19387
mp 19149 2857 19388
intro 19389
dne 19390
mp 19129 19386 19391
intro 19392
mp 19150 19393 2857
mp 19303 2857 19394
intro 19395
gen 19396
mp 19152 19278 19397
intro 19398
dne 19399
mp 19116 2857 19400
intro 19401
gen 19402
mp 19021 19103 19403
intro 19404
dne 19405
intro 19406
mp 18978 2857 2857
intro 19408
intro 19409
mp 18980 2857 19410
intro 19411
dne 19412
mp 18978 19407 19413
intro 19414
mp 18972 2857 2857
intro 19416
intro 19417
mp 18980 2857 19418
intro 19419
dne 19420
mp 18972 19415 19421
intro 19422
mp 18981 2857 2857
intro 19424
intro 19425
mp 18983 2857 19426
intro 19427
dne 19428
mp 18981 19423 19429
intro 19430
mp 244 2857 2857
intro 19432
intro 19433
mp 18983 2857 19434
intro 19435
dne 19436
mp 244 19431 19437
intro 19438
mp 18984 19439 2857
mp 19015 2857 19440
intro 19441
gen 19442
mp 18986 19002 19443
intro 19444
dne 19445
gen 19446
gen 19447
gen 19448
gen 19449
mp 731 18969 19450
intro 19451
= 169 127
imp 19453 89
all 19454
imp 19455 89
imp 714 19143
imp 19456 19457
all 19458
all 19459
imp 19460 89
all 19461
imp 19462 89
imp 279 19463
all 19464
spec 19464 5 2857
spec 92 5 2857
mp 11313 19466 19467
intro 19468
= 169 576
imp 19470 89
all 19471
imp 19472 89
imp 19473 19457
all 19474
all 19475
imp 19476 89
all 19477
imp 19478 89
imp 438 19479
imp 19464 19480
all 19481
imp 752 666
all 19483
all 19484
imp 19485 89
all 19486
imp 19487 89
imp 17106 19488
ind 19464
= 0 333
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 322 19495
imp 19496 89
imp 17779 19497
imp 752 19498
all 19499
all 19500
spec 19486 0 2857
mp 19501 19502 18958
intro 19503
intro 19504
mp 19489 19490 19505
mp 279 2857 2857
= 169 578
imp 19508 89
all 19509
imp 19510 89
imp 803 550
imp 19511 19512
all 19513
all 19514
imp 19515 89
all 19516
imp 19517 89
imp 18050 89
all 19519
imp 714 89
all 19521
imp 19522 89
= 794 333
imp 19524 89
all 19525
imp 19526 89
imp 19527 89
imp 322 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
all 19533
spec 350 379 2857
spec 19534 127 19535
spec 19523 5 19536
imp 18111 19217
imp 848 19538
all 19539
all 19540
imp 19541 89
all 19542
imp 19543 89
* 576 379
s 19545
= 169 19546
imp 19547 89
all 19548
imp 19549 89
* 1 19546
+ 19551 17
= 5 19552
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
imp 19550 19557
imp 19558 89
imp 19336 19217
imp 698 19560
all 19561
all 19562
imp 19563 89
imp 19559 19564
imp 19565 89
imp 19566 89
all 19567
= 59 527
imp 19569 89
all 19570
imp 19571 89
imp 10256 19572
imp 244 19573
all 19574
= 5 2282
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 2280 19580
imp 19581 89
= 527 796
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 793 19587
imp 19588 89
= 112 796
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
imp 793 19594
imp 19595 89
imp 19589 19596
imp 1372 19597
all 19598
all 19599
imp 19600 89
imp 19582 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 10256 19606
imp 19575 19607
imp 2994 19608
= 231 527
imp 19610 89
all 19611
imp 19612 89
= 59 534
imp 19614 89
all 19615
imp 19616 89
imp 279 19617
imp 244 19618
all 19619
= 5 18622
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 18621 19625
imp 19626 89
= 534 18104
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
imp 18102 19632
imp 19633 89
= 112 18104
imp 19635 89
all 19636
imp 19637 89
imp 19638 89
imp 18102 19639
imp 19640 89
imp 19634 19641
imp 526 19642
all 19643
all 19644
imp 19645 89
imp 19627 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 4439 19651
imp 19620 19652
imp 19613 19653
all 19654
= 705 536
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
imp 533 19660
imp 19661 89
imp 19662 550
imp 526 19663
all 19664
all 19665
imp 19666 89
imp 522 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 279 19672
imp 515 19673
imp 508 19674
all 19675
all 19676
spec 566 5 2857
spec 19677 112 19678
spec 19655 17 19679
spec 19609 1 19680
mp 374 19681 2857
= 8 534
imp 19683 89
all 19684
imp 19685 89
imp 19686 19572
imp 244 19687
spec 19688 1 2857
mp 244 19689 2857
imp 19025 108
imp 9401 19691
spec 125 1 2857
spec 124 112 19693
spec 19692 379 19694
mp 378 19695 2857
mp 9708 19696 2857
mp 4439 19690 19697
intro 19698
intro 19699
gen 19700
mp 386 19682 19701
= 2649 127
imp 19703 89
all 19704
imp 19705 89
imp 16828 108
imp 18251 19707
spec 124 527 19693
spec 19708 112 19709
* 576 534
s 19711
= 7 19712
imp 19713 89
all 19714
imp 19715 89
* 1 19712
+ 19717 5
= 705 19718
imp 19719 89
all 19720
imp 19721 89
imp 19722 89
imp 19716 19723
imp 19724 89
= 8 705
imp 19726 89
all 19727
imp 19728 89
imp 19725 19729
= 8 794
imp 19731 89
all 19732
imp 19733 89
imp 803 19734
all 19735
= 8 921
imp 19737 89
all 19738
imp 19739 89
imp 18610 19740
all 19741
all 19742
spec 571 527 2857
spec 19743 379 19744
spec 19736 17 19745
spec 19730 1 19746
mp 18050 19747 2857
mp 19686 19710 19748
mp 19706 19749 2857
mp 378 19702 19750
imp 18134 19596
imp 12358 19752
all 19753
all 19754
imp 19755 89
all 19756
imp 19757 89
spec 19756 1 2857
= 5 379
imp 19760 89
= 680 534
imp 19762 89
all 19763
imp 19764 89
= 527 18723
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 18722 19770
imp 19771 89
= 127 18723
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 18722 19777
imp 19778 89
imp 19772 19779
imp 19765 19780
= 379 18104
imp 19782 89
all 19783
imp 19784 89
imp 19785 89
imp 18102 19786
imp 19787 89
imp 19634 19788
imp 996 19789
all 19790
spec 19791 5 2857
spec 19781 1 19792
mp 698 19793 2857
* 298 921
s 19795
= 7 19796
imp 19797 89
all 19798
imp 19799 89
* 1 19796
+ 19801 5
= 1062 19802
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 19800 19807
imp 19808 89
imp 19809 19772
imp 19765 19810
imp 18158 19634
imp 996 19812
all 19813
spec 19814 5 2857
spec 19811 1 19815
mp 698 19816 2857
mp 18111 19817 2857
mp 19336 19794 19818
intro 19819
spec 18253 379 18254
spec 18260 379 18261
mp 848 19822 2857
mp 9502 19821 19823
mp 19761 19824 2857
mp 698 19820 19825
mp 19217 2857 19826
intro 19827
* 6 705
s 19829
= 169 19830
imp 19831 89
all 19832
imp 19833 89
* 1 19830
+ 19835 17
= 127 19836
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 19834 19841
imp 19842 89
subst 5347 5 379 2857 5474
= 7 4716
imp 19845 89
all 19846
imp 19847 89
+ 4721 5
= 921 19849
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 19848 19854
imp 19855 89
= 7 4781
imp 19857 89
all 19858
imp 19859 89
+ 4786 5
= 127 19861
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 19860 19866
imp 19867 89
= 7 4766
imp 19869 89
all 19870
imp 19871 89
+ 4771 5
= 1062 19873
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 19872 19878
imp 19879 89
imp 19880 5124
imp 4779 19881
= 169 4817
imp 19883 89
all 19884
imp 19885 89
+ 4822 17
= 1183 19887
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 19886 19892
imp 19893 89
= 7 4817
imp 19895 89
all 19896
imp 19897 89
+ 4822 5
= 1183 19899
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 19898 19904
imp 19905 89
imp 19906 104
imp 19894 19907
all 19908
* 298 1183
s 19910
= 169 19911
imp 19912 89
all 19913
imp 19914 89
* 1 19911
+ 19916 17
= 1146 19917
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 19915 19922
imp 19923 89
= 7 19911
imp 19925 89
all 19926
imp 19927 89
+ 19916 5
= 1146 19929
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 19928 19934
imp 19935 89
imp 19936 104
imp 19924 19937
all 19938
all 19939
= 1175 477
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 475 19945
imp 19946 89
= 1175 632
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
imp 631 19952
imp 19953 89
imp 19954 104
imp 19947 19955
all 19956
all 19957
all 19958
spec 645 794 2857
spec 19959 705 19960
spec 19940 379 19961
spec 19909 112 19962
spec 19882 1 19963
mp 4729 19964 2857
mp 19856 19965 2857
subst 19868 112 1 19966 2857
intro 19967
* 6 921
s 19969
= 169 19970
imp 19971 89
all 19972
imp 19973 89
* 1 19970
+ 19975 17
= 1062 19976
imp 19977 89
all 19978
imp 19979 89
imp 19980 89
imp 19974 19981
imp 19982 89
subst 16179 379 5 19844 16239
subst 19983 5 379 19984 2857
mp 19856 19968 19985
subst 19843 379 5 19844 19986
mp 19217 2857 19987
intro 19988
mp 19761 19828 19989
intro 19990
dne 19991
intro 19992
intro 19993
gen 19994
gen 19995
mp 19541 19759 19996
intro 19997
intro 19998
mp 19563 2857 2857
intro 20000
intro 20001
mp 19565 2857 20002
intro 20003
dne 20004
mp 19563 19999 20005
intro 20006
mp 19559 2857 2857
intro 20008
intro 20009
mp 19565 2857 20010
intro 20011
dne 20012
mp 19559 20007 20013
intro 20014
mp 19566 20015 2857
mp 19758 2857 20016
intro 20017
gen 20018
mp 19568 19751 20019
intro 20020
dne 20021
mp 19544 2857 20022
intro 20023
gen 20024
mp 19520 19537 20025
intro 20026
dne 20027
mp 19518 2857 20028
intro 20029
gen 20030
mp 19462 19507 20031
intro 20032
dne 20033
intro 20034
= 25 168
imp 20036 89
all 20037
imp 20038 89
imp 186 108
imp 20039 20040
spec 124 193 19693
spec 20041 17 20042
spec 102 1 2857
mp 102 20043 20044
mp 438 20045 2857
mp 279 20035 20046
intro 20047
intro 20048
gen 20049
mp 19482 19506 20050
mp 19465 19469 20051
intro 20052
intro 20053
intro 20054
gen 20055
gen 20056
gen 20057
gen 20058
mp 679 19452 20059
intro 20060
+ 485 5
= 20062 379
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 631 20067
imp 20068 89
+ 485 17
= 20070 379
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 475 20075
imp 20076 89
= 680 19546
imp 20078 89
all 20079
imp 20080 89
* 19546 1
+ 20082 112
= 20083 527
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 20081 20088
imp 20089 89
= 7 19546
imp 20091 89
all 20092
imp 20093 89
+ 20082 5
= 20095 527
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20094 20100
imp 20101 89
imp 20102 2550
imp 20090 20103
* 2276 1
+ 20105 17
= 20106 534
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
imp 2280 20111
imp 20112 89
= 7 2276
imp 20114 89
all 20115
imp 20116 89
+ 20105 5
= 20118 534
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 20117 20123
imp 20124 89
imp 20125 104
imp 20113 20126
all 20127
= 602 705
imp 20129 89
all 20130
imp 20131 89
imp 20132 89
imp 601 20133
imp 20134 89
= 304 705
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 302 20140
imp 20141 89
imp 20142 104
imp 20135 20143
all 20144
all 20145
spec 621 127 2857
spec 20146 317 20147
spec 20128 5 20148
spec 20104 1 20149
+ 19551 5
= 527 20151
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20094 20156
imp 20157 89
imp 20158 20102
* 529 1
+ 20160 5
= 20161 534
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
imp 533 20166
imp 20167 89
imp 543 20168
all 20169
= 705 333
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
imp 322 20175
imp 20176 89
= 324 705
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
imp 322 20182
imp 20183 89
imp 20177 20184
all 20185
all 20186
spec 626 127 2857
spec 20187 112 20188
spec 20170 17 20189
spec 20159 5 20190
mp 484 20191 2857
mp 20077 20150 20192
spec 20159 1 20190
mp 639 20194 2857
mp 20069 20193 20195
intro 20196
intro 20197
gen 20198
gen 20199
gen 20200
gen 20201
gen 20202
mp 646 20061 20203
intro 20204
mp 322 2857 2857
intro 20206
intro 20207
mp 339 2857 20208
intro 20209
dne 20210
mp 322 2857 20211
mp 337 2857 2857
intro 20213
intro 20214
mp 339 2857 20215
intro 20216
dne 20217
spec 20072 1 2857
* 443 5
+ 20220 17
= 20221 1
subst 4558 127 333 2857 4560
= 20221 42
= 485 476
spec 66 318 2857
spec 20225 1 20226
refl 324
law 20228
subst 20224 323 332 20227 20229
subst 20222 333 127 20223 20230
mp 325 20219 20231
intro 20232
mp 20074 2857 20233
intro 20234
gen 20235
mp 336 20218 20236
intro 20237
dne 20238
mp 328 20212 20239
intro 20240
intro 20241
gen 20242
gen 20243
gen 20244
gen 20245
mp 627 20205 20246
intro 20247
imp 588 89
all 20249
+ 583 17
= 584 20251
= 4545 19270
imp 20253 4180
spec 4551 17 4552
spec 20254 583 20255
+ 13659 127
= 20257 1
+ 12535 112
+ 13659 112
= 20259 20260
imp 279 2550
imp 121 20262
spec 214 5 2857
spec 20263 1 20264
= 680 578
imp 20266 89
all 20267
imp 20268 89
+ 1376 112
= 20270 527
+ 12535 127
= 20272 527
imp 20273 204
imp 20271 20274
imp 9773 20275
+ 1000 127
= 20277 534
+ 13987 379
= 20279 534
imp 20280 204
imp 20278 20281
imp 9910 20282
all 20283
= 2294 930
imp 20285 89
all 20286
imp 20287 89
+ 966 379
= 20289 705
+ 13902 17
= 20291 705
imp 20292 204
imp 20290 20293
imp 20288 20294
all 20295
all 20296
+ 931 112
= 20298 794
* 930 1
+ 20300 17
= 20301 794
imp 20302 204
imp 20299 20303
imp 10768 20304
all 20305
all 20306
all 20307
all 4480
spec 596 379 2857
spec 20309 127 20310
spec 20308 17 20311
spec 20297 112 20312
spec 20284 1 20313
spec 20276 5 20314
mp 20269 20315 2857
mp 588 20316 2857
mp 585 20317 2857
mp 108 20265 20318
= 20257 527
= 20259 527
imp 20321 279
imp 20320 20322
imp 10411 20323
+ 1000 379
= 20325 534
+ 13987 127
= 20327 534
imp 20328 204
imp 20326 20329
imp 10541 20330
all 20331
+ 966 527
= 20333 705
imp 20334 20293
imp 10665 20335
all 20336
all 20337
spec 20308 112 20311
spec 20338 17 20339
spec 20332 5 20340
spec 20324 1 20341
mp 582 20342 2857
mp 585 20343 2857
mp 588 20344 2857
mp 204 20319 20345
subst 5347 5 1 20346 5474
subst 4341 1 5 20347 4350
refl 20251
law 20349
subst 20261 5 1 20348 20350
= 1 20270
refl 587
law 20353
subst 20352 587 379 2857 20354
subst 2902 587 20251 20351 20355
subst 20258 379 20251 20356 2857
mp 20252 20256 20357
mp 4155 2857 20358
intro 20359
gen 20360
mp 20250 2857 20361
intro 20362
dne 20363
mp 37 2857 20364
intro 20365
gen 20366
mp 605 2857 20367
intro 20368
dne 20369
intro 20370
mp 613 2857 2857
intro 20372
intro 20373
mp 615 2857 20374
intro 20375
dne 20376
mp 613 20371 20377
intro 20378
mp 302 2857 2857
intro 20380
intro 20381
mp 615 2857 20382
intro 20383
dne 20384
mp 302 20379 20385
intro 20386
mp 616 20387 2857
intro 20388
mp 606 2857 2857
intro 20390
intro 20391
mp 608 2857 20392
intro 20393
dne 20394
mp 606 20389 20395
intro 20396
mp 601 2857 2857
intro 20398
intro 20399
mp 608 2857 20400
intro 20401
dne 20402
mp 601 20397 20403
intro 20404
mp 609 20405 2857
intro 20406
intro 20407
gen 20408
gen 20409
gen 20410
gen 20411
mp 622 20248 20412
intro 20413
s 20257
+ 20415 1
= 20416 20257
imp 20417 89
all 20418
imp 20419 89
spec 181 584 2857
+ 20270 1
= 20422 20257
imp 20423 89
all 20424
imp 20425 89
= 20416 20270
imp 20427 89
all 20428
imp 20429 89
+ 13662 379
s 20431
+ 20432 1
+ 13658 127
= 20433 20434
imp 20435 89
all 20436
imp 20437 89
+ 20434 1
= 20439 5
imp 20440 89
all 20441
imp 20442 89
= 20433 5
imp 20444 89
all 20445
imp 20446 89
imp 20443 20447
imp 20438 20448
* 965 127
+ 20450 527
s 20451
+ 20452 1
= 20453 17
imp 20454 89
all 20455
imp 20456 89
= 20453 5
imp 20458 89
all 20459
imp 20460 89
imp 108 20461
imp 20457 20462
all 20463
s 584
spec 125 20465 2857
spec 20464 587 20466
spec 20449 584 20467
+ 13659 578
+ 20469 1
= 20470 20270
imp 20471 89
all 20472
imp 20473 89
= 20416 20469
imp 20475 89
all 20476
imp 20477 89
+ 13662 844
= 20433 20479
imp 20480 89
all 20481
imp 20482 89
+ 20479 1
= 20484 5
imp 20485 89
all 20486
imp 20487 89
imp 20488 20447
imp 20483 20489
+ 583 576
spec 20464 20491 20466
spec 20490 587 20492
+ 13659 576
+ 20494 1
= 20495 20469
imp 20496 89
all 20497
imp 20498 89
= 20416 20494
imp 20500 89
all 20501
imp 20502 89
+ 13662 578
= 20433 20504
imp 20505 89
all 20506
imp 20507 89
+ 20504 1
= 20509 5
imp 20510 89
all 20511
imp 20512 89
imp 20513 20447
imp 20508 20514
+ 583 298
spec 20464 20516 20466
spec 20515 20491 20517
= 20465 20516
= 20415 1
imp 20520 20447
spec 110 20465 2857
spec 20521 20516 20522
= 1 20494
addS 583 112
law 20525
refl 20516
law 20527
subst 20524 20516 20465 20526 20528
mp 20519 20523 20529
mp 20503 20518 20530
+ 13659 1
= 20532 13659
imp 20533 89
all 20534
imp 20535 89
+ 13662 1
= 20537 13662
imp 20538 89
all 20539
imp 20540 89
+ 13662 5
= 20509 20542
imp 20543 89
all 20544
imp 20545 89
imp 4620 20546
imp 20541 20547
+ 20450 1
= 20549 20450
imp 20550 89
all 20551
imp 20552 89
+ 20450 17
+ 20554 1
+ 20450 5
= 20555 20556
imp 20557 89
all 20558
imp 20559 89
imp 108 20560
imp 20553 20561
all 20562
+ 18425 1
= 20564 112
imp 20565 89
all 20566
imp 20567 89
+ 18425 17
+ 20569 1
= 20570 135
imp 20571 89
all 20572
imp 20573 89
imp 108 20574
imp 20568 20575
all 20576
all 20577
spec 144 583 2857
spec 20578 583 20579
spec 20563 298 20580
spec 20548 576 20581
spec 92 583 2857
mp 20536 20582 20583
mp 582 20584 2857
mp 20499 20531 20585
mp 20478 20493 20586
+ 1376 1
= 20588 20270
imp 20589 89
all 20590
imp 20591 89
= 20470 1376
imp 20593 89
all 20594
imp 20595 89
= 20484 13658
imp 20597 89
all 20598
imp 20599 89
+ 13658 1
= 20601 5
imp 20602 89
all 20603
imp 20604 89
imp 20605 20488
imp 20600 20606
+ 20450 965
+ 20608 1
= 20609 17
imp 20610 89
all 20611
imp 20612 89
= 20609 5
imp 20614 89
all 20615
imp 20616 89
imp 108 20617
imp 20613 20618
all 20619
spec 125 20491 2857
spec 20620 586 20621
spec 20607 587 20622
* 578 168
+ 20624 1
= 20625 1376
imp 20626 89
all 20627
imp 20628 89
= 20470 20624
imp 20630 89
all 20631
imp 20632 89
* 844 298
= 20484 20634
imp 20635 89
all 20636
imp 20637 89
+ 20634 1
= 20639 5
imp 20640 89
all 20641
imp 20642 89
imp 20643 20488
imp 20638 20644
* 576 6
spec 20620 20646 20621
spec 20645 586 20647
= 20491 20646
= 20469 1
imp 20650 20488
spec 110 20491 2857
spec 20651 20646 20652
= 1 20624
mulS 576 5
law 20655
refl 20646
law 20657
subst 20654 20646 20491 20656 20658
mp 20649 20653 20659
mp 20633 20648 20660
= 20639 1000
imp 20662 89
all 20663
imp 20664 89
imp 4592 20665
imp 16991 20666
= 1124 965
imp 20668 89
all 20669
imp 20670 89
+ 12538 1
= 20672 966
imp 20673 89
all 20674
imp 20675 89
imp 108 20676
imp 20671 20677
all 20678
* 930 17
+ 20680 1
= 20681 148
imp 20682 89
all 20683
imp 20684 89
imp 108 20685
imp 9976 20686
all 20687
all 20688
spec 157 576 2857
spec 20689 576 20690
spec 20679 6 20691
spec 20667 1 20692
mp 16987 20693 17025
mp 186 20694 2857
mp 20629 20661 20695
mp 20596 20623 20696
= 587 587
spec 20590 17 2857
mp 20698 20699 20354
intro 20700
mp 20592 20697 20701
mp 20474 20587 20702
mp 20430 20468 20703
= 587 584
= 20270 1
imp 20706 20443
spec 110 587 2857
spec 20707 584 20708
= 1 20257
refl 584
law 20711
subst 20710 584 379 2857 20712
subst 20706 379 584 20713 2857
mp 20705 20709 20714
mp 20426 20704 20715
mp 20420 20421 20716
intro 20717
mp 186 20718 17093
intro 20719
dne 20720
intro 20721
intro 20722
intro 20723
gen 20724
gen 20725
gen 20726
gen 20727
gen 20728
gen 20729
mp 597 20414 20730
intro 20731
imp 4341 89
spec 210 1 2857
spec 209 5 20734
imp 287 279
spec 206 5 2857
spec 20736 1 20737
mp 200 20738 2857
mp 204 20735 20739
imp 2550 121
spec 110 5 2857
spec 20741 1 20742
subst 4341 1 5 2857 4350
mp 104 20743 20744
mp 108 2857 20745
intro 20746
mp 20733 20740 20747
intro 20748
gen 20749
gen 20750
mp 575 20732 20751
intro 20752
+ 5 332
= 20754 127
spec 9399 332 2857
* 5 443
+ 17 20757
= 20758 1
= 25 42
spec 15 5 2857
spec 20760 332 20761
subst 20759 333 127 20223 20762
mp 20755 20756 20763
intro 20764
mp 9401 2857 20765
intro 20766
gen 20767
mp 336 20218 20768
intro 20769
dne 20770
intro 20771
gen 20772
gen 20773
gen 20774
gen 20775
mp 572 20753 20776
intro 20777
s 4504
* 20779 1
* 19546 17
s 20781
= 20780 20782
imp 20783 89
all 20784
imp 20785 89
imp 2567 20786
all 20787
imp 20788 89
all 20789
imp 204 383
imp 244 20791
all 20792
* 6 527
s 20794
* 20795 1
* 18037 17
s 20797
= 20796 20798
imp 20799 89
all 20800
imp 20801 89
imp 438 20802
all 20803
imp 20804 89
all 20805
imp 20806 89
imp 20793 20807
imp 374 20808
spec 457 17 2857
spec 20809 5 20810
mp 508 20811 2857
mp 515 20812 2857
+ 19551 112
= 5 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
imp 20081 20819
imp 20820 89
imp 714 19217
imp 698 20822
all 20823
all 20824
imp 20825 89
imp 20821 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
s 20220
* 442 379
+ 20833 17
* 20832 20834
+ 379 20835
= 20836 477
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
imp 475 20841
imp 20842 89
* 2276 112
s 20844
* 2275 534
+ 20846 127
* 20845 20847
+ 534 20848
= 20849 536
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 533 20854
imp 20855 89
imp 543 20856
imp 526 20857
all 20858
all 20859
imp 20860 89
imp 20843 20861
imp 20862 89
s 323
* 317 127
+ 20865 5
* 20864 20866
+ 127 20867
spec 20829 20868 2857
= 25 442
imp 20870 89
all 20871
imp 20872 89
imp 121 18259
spec 175 5 2857
spec 20874 317 20875
= 128 442
imp 20877 89
all 20878
imp 20879 89
imp 19025 121
imp 4427 20881
= 128 17
imp 20883 89
all 20884
imp 20885 89
imp 108 650
imp 20886 20887
all 20888
spec 125 5 2857
spec 20889 112 20890
spec 20882 317 20891
mp 9368 20892 2857
+ 17942 1
= 20894 442
imp 20895 89
all 20896
imp 20897 89
= 128 17942
imp 20899 89
all 20900
imp 20901 89
* 51 379
= 2052 20903
imp 20904 89
all 20905
imp 20906 89
+ 20903 1
= 20908 5
imp 20909 89
all 20910
imp 20911 89
imp 20912 19025
imp 20907 20913
= 1131 17
imp 20915 89
all 20916
imp 20917 89
imp 108 4435
imp 20918 20919
all 20920
spec 125 112 2857
spec 20921 13687 20922
spec 20914 317 20923
= 112 13687
imp 5124 19025
spec 110 112 2857
spec 20926 13687 20927
= 1 17942
spec 56 112 2857
refl 13687
law 20931
subst 20929 13687 112 20930 20932
mp 20925 20928 20933
mp 20902 20924 20934
= 20908 583
imp 20936 89
all 20937
imp 20938 89
imp 19025 20939
imp 4384 20940
= 231 578
imp 20942 89
all 20943
imp 20944 89
+ 13684 1
= 20946 1376
imp 20947 89
all 20948
imp 20949 89
imp 108 20950
imp 20945 20951
all 20952
= 20946 148
imp 20954 89
all 20955
imp 20956 89
imp 108 20957
imp 508 20958
all 20959
all 20960
spec 157 51 2857
spec 20961 168 20962
spec 20953 112 20963
spec 20941 112 20964
mp 4380 20965 12409
spec 92 112 2857
mp 10935 20966 20967
mp 20898 20935 20968
mp 20880 20893 20969
mp 20873 20876 20970
mp 475 2857 20971
* 1 20866
+ 20973 127
* 20974 318
+ 20975 5
= 20868 20976
spec 20838 20974 2857
s 485
* 20979 20834
+ 379 20980
* 1 20834
+ 20982 379
* 20983 443
+ 20984 17
= 20981 20985
s 20082
* 19545 527
+ 20988 5
* 20987 20989
+ 527 20990
* 1 20989
+ 20992 527
* 20993 19546
+ 20994 5
= 20991 20995
all 20996
s 20105
* 2275 17
+ 20999 5
* 20998 21000
+ 17 21001
* 1 21000
+ 21003 17
* 21004 2276
+ 21005 5
= 21002 21006
all 21007
all 21008
spec 470 317 2857
spec 21009 127 21010
spec 20997 5 21011
spec 20986 1 21012
mp 20977 20978 21013
intro 21014
mp 20840 20972 21015
intro 21016
mp 20843 2857 21017
= 20160 20848
imp 21019 89
all 21020
imp 21021 89
* 18585 1
= 21023 5
imp 21024 89
all 21025
imp 21026 89
+ 705 5
= 21028 18622
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
imp 18621 21033
imp 21034 89
imp 21027 21035
imp 18629 21036
+ 20988 112
* 20782 21038
= 169 18631
imp 21040 89
all 21041
imp 21042 89
+ 18636 17
= 794 21044
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 21043 21049
imp 21050 89
* 18631 1
= 21052 5
imp 21053 89
all 21054
imp 21055 89
+ 794 5
= 21057 21044
imp 21058 89
all 21059
imp 21060 89
imp 21061 89
imp 21043 21062
imp 21063 89
imp 21056 21064
imp 21051 21065
all 21066
= 169 19344
imp 21068 89
all 21069
imp 21070 89
+ 19349 17
= 921 21072
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
imp 21071 21077
imp 21078 89
* 19344 1
= 21080 5
imp 21081 89
all 21082
imp 21083 89
+ 921 5
= 21085 21072
imp 21086 89
all 21087
imp 21088 89
imp 21089 89
imp 21071 21090
imp 21091 89
imp 21084 21092
imp 21079 21093
all 21094
all 21095
= 1062 477
imp 21097 89
all 21098
imp 21099 89
imp 21100 89
imp 475 21101
imp 21102 89
+ 1062 5
= 21104 477
imp 21105 89
all 21106
imp 21107 89
imp 21108 89
imp 475 21109
imp 21110 89
imp 489 21111
imp 21103 21112
all 21113
all 21114
all 21115
spec 503 527 2857
spec 21116 379 21117
spec 21096 5 21118
spec 21067 1 21119
spec 21037 21039 21120
mp 543 21121 2857
= 20160 20845
imp 21123 89
all 21124
imp 21125 89
* 4731 127
s 21127
= 21023 21128
imp 21129 89
all 21130
imp 21131 89
* 21128 5
= 21023 21133
imp 21134 89
all 21135
imp 21136 89
imp 21132 21137
= 21052 17
imp 21139 89
all 21140
imp 21141 89
= 21052 69
imp 21143 89
all 21144
imp 21145 89
imp 21142 21146
all 21147
spec 264 20779 2857
spec 21148 20782 21149
spec 21138 21038 21150
* 6 534
s 21152
* 21153 1
= 21154 21128
imp 21155 89
all 21156
imp 21157 89
imp 4174 21158
spec 21159 5 2857
mp 526 21160 2857
mp 21126 21151 21161
mp 21022 21122 21162
intro 21163
intro 21164
gen 21165
gen 21166
mp 20860 21018 21167
intro 21168
mp 20863 20869 21169
intro 21170
mp 20831 2857 21171
intro 21172
gen 21173
mp 20790 20813 21174
intro 21175
dne 21176
intro 21177
intro 21178
intro 21179
gen 21180
gen 21181
gen 21182
gen 21183
mp 567 20778 21184
intro 21185
mp 475 2857 2857
intro 21187
intro 21188
mp 483 2857 21189
intro 21190
dne 21191
mp 475 2857 21192
mp 481 2857 2857
intro 21194
intro 21195
mp 483 2857 21196
intro 21197
dne 21198
= 2793 20814
imp 21200 89
all 21201
imp 21202 89
= 20082 17
imp 21204 89
all 21205
+ 2281 127
= 1467 21207
imp 21208 89
all 21209
imp 21210 89
* 8 19546
+ 21212 112
= 2793 21213
spec 21209 8 2857
* 18 2276
+ 21216 127
= 19270 21217
* 5 19546
+ 21219 112
subst 16067 527 21220 2857 16175
* 17 2276
+ 21222 127
+ 21223 1
= 21224 21217
* 2276 5
= 1 21226
refl 20082
law 21228
subst 21227 20082 17 2857 21229
subst 4077 17 20082 21230 4079
+ 21223 21226
= 21232 1
+ 6864 112
+ 8025 21234
+ 5 21235
+ 4621 21236
+ 8104 21237
+ 1 21238
= 1 21217
= 21217 1
+ 8025 6864
+ 5 21242
+ 4621 21243
+ 8104 21244
+ 1 21245
+ 21246 112
+ 14269 11712
+ 17 21248
+ 7014 21249
+ 15461 21250
+ 5 21251
+ 21252 127
= 21253 1
+ 21245 112
+ 1 21255
+ 21251 127
+ 5 21257
= 21258 8
= 21257 1
+ 21244 112
+ 8104 21261
+ 21250 127
+ 15461 21263
+ 15461 1
= 21264 21265
= 21263 1
+ 21243 112
+ 4621 21268
+ 21249 127
+ 7014 21270
+ 7014 1
= 21271 21272
= 21270 1
+ 21242 112
+ 5 21275
+ 21248 127
+ 17 21277
= 21278 25
+ 21248 1
+ 11712 1
+ 14269 21281
= 21280 21282
+ 14405 5
+ 21284 1
+ 14405 8
= 21285 21286
all 21287
spec 23 8025 2857
spec 21288 6864 21289
spec 21283 112 21290
refl 21276
law 21292
subst 21279 21275 21235 21291 21293
+ 21249 1
+ 17 21280
= 21295 21296
+ 112 8
= 159 21298
all 21299
spec 23 5 2857
spec 21300 21242 21301
spec 21297 112 21302
subst 21274 21276 21236 21294 21303
refl 21269
law 21305
subst 21273 21268 21236 21304 21306
+ 21250 1
+ 7014 21295
= 21308 21309
+ 6996 5
+ 21311 1
+ 6996 8
= 21312 21313
all 21314
spec 23 4621 2857
spec 21315 21243 21316
spec 21310 112 21317
subst 21267 21269 21237 21307 21318
refl 21262
law 21320
subst 21266 21261 21237 21319 21321
+ 21251 1
+ 15461 21308
= 21323 21324
+ 15468 5
+ 21326 1
+ 15468 8
= 21327 21328
all 21329
spec 23 8104 2857
spec 21330 21244 21331
spec 21325 112 21332
subst 21260 21262 21238 21322 21333
refl 21256
law 21335
subst 21259 21255 21238 21334 21336
+ 21252 1
+ 5 21323
= 21338 21339
spec 23 1 2857
spec 22 21245 21341
spec 21340 112 21342
subst 21254 21256 21239 21337 21343
= 21217 4545
= 21216 1
+ 8024 379
+ 51 21347
* 13 21348
+ 5 17
+ 14244 527
+ 51 21351
* 21350 21352
= 21353 1
+ 8104 4621
+ 1 21355
+ 21356 21243
+ 15461 7014
+ 5 21358
+ 21359 21249
= 21360 1
+ 21355 21243
+ 1 21362
+ 21358 21249
+ 5 21364
= 21365 8
+ 21358 1
+ 15461 21272
= 21367 21368
spec 21330 4621 21331
spec 21369 21243 21370
refl 21363
law 21372
subst 21366 21362 21245 21371 21373
+ 21359 1
+ 5 21367
= 21375 21376
spec 22 21355 21341
spec 21377 21243 21378
subst 21361 21363 21246 21374 21379
* 1 21348
* 5 21348
+ 21381 21382
* 5 21352
* 17 21352
+ 21384 21385
= 21386 1
+ 21356 21382
+ 21359 21385
= 21389 21375
= 21385 1
* 5 21347
+ 11605 21392
* 17 51
* 17 21351
+ 21394 21395
= 21396 1
+ 5 21392
+ 17 21395
= 21399 25
+ 14244 1
* 17 21401
+ 14269 70
= 21402 21403
spec 15409 8024 15410
spec 21404 379 21405
refl 21398
law 21407
subst 21400 21392 21242 21406 21408
+ 1 21395
= 21396 21410
spec 53 5 2857
refl 21393
law 21413
subst 21411 11605 5 21412 21414
subst 21397 21398 21243 21409 21415
* 17 231
+ 21394 70
= 21417 21418
spec 15409 51 15410
spec 21419 21347 21420
subst 21391 21393 21243 21416 21421
refl 21388
law 21423
subst 21390 21382 21243 21422 21424
+ 1 21385
= 21386 21426
= 21384 1
* 1 21347
+ 52 21429
* 5 21351
+ 11605 21431
= 21432 1
+ 1 21429
+ 5 21431
= 21435 8
* 5 21401
+ 15461 59
= 21437 21438
spec 74 1 2857
spec 73 8024 21440
spec 21439 379 21441
refl 21434
law 21443
subst 21436 21429 21355 21442 21444
+ 1 21431
= 21432 21446
refl 21430
law 21448
subst 21447 52 1 11608 21449
subst 21433 21434 21356 21445 21450
* 5 231
+ 11605 59
= 21452 21453
spec 73 51 21440
spec 21454 21347 21455
subst 21428 21430 21356 21451 21456
refl 21383
law 21458
subst 21427 21381 21356 21457 21459
subst 21387 21388 21357 21425 21460
* 21350 1
+ 59 70
= 21462 21463
spec 80 1 2857
spec 79 5 21465
spec 21464 21348 21466
subst 21354 21383 21357 21461 21467
subst 21354 21357 21246 21380 21468
* 13 19546
* 21350 2276
= 21471 21462
= 2276 1
+ 21347 51
+ 21351 51
= 21475 1
+ 8024 13483
+ 14244 231
+ 51 21401
= 21478 21479
+ 14271 8
+ 14271 1
+ 5 21482
= 21481 21483
all 21484
spec 34 8024 2857
spec 21485 51 21486
spec 21480 379 21487
+ 8024 13512
+ 14244 13379
= 21490 21401
refl 21489
law 21492
subst 21491 13512 13483 13513 21493
+ 21351 1
+ 14244 1131
= 21495 21496
+ 14271 5
+ 21498 1
= 21499 21481
all 21500
spec 23 8024 2857
spec 21501 379 21502
spec 21497 51 21503
subst 21476 21489 21477 21494 21504
subst 21476 21477 21348 21488 21505
s 21347
= 1 21475
+ 21347 0
s 21509
+ 21351 0
s 21511
= 21512 193
add0 21347
law 21514
refl 21510
law 21516
subst 21513 21509 21347 21515 21517
addS 21347 0
law 21519
subst 21476 21510 21507 21518 21520
refl 21474
law 21522
subst 21508 21474 21507 21521 21523
= 2276 193
= 2275 1
+ 51 127
* 21527 379
* 13483 527
= 21529 1
+ 379 8024
spec 9097 8024 9098
+ 20903 8024
+ 2230 14244
+ 1 14244
= 21534 21535
spec 56 379 2857
refl 21533
law 21538
subst 21536 20903 379 21537 21539
= 15416 15418
spec 13748 127 13749
spec 21541 379 21542
subst 21530 21533 21531 21540 21543
subst 21530 21531 21347 21532 21544
= 2275 11704
= 578 1
+ 127 51
spec 15867 51 15868
= 1 13512
= 13512 1
s 11432
= 13517 193
add0 127
law 21554
refl 21552
law 21556
subst 21553 11432 127 21555 21557
addS 127 0
law 21559
subst 21551 21552 576 21558 21560
refl 21548
law 21562
subst 21550 21548 576 21561 21563
subst 21547 21548 21527 21549 21564
refl 19545
law 21566
subst 21546 576 21527 21565 21567
subst 21526 21528 21347 21545 21568
refl 19546
law 21570
subst 21525 19545 21347 21569 21571
subst 21473 21507 21474 21524 21572
subst 21473 21474 21348 21506 21573
refl 21470
law 21575
subst 21472 19546 21348 21574 21576
= 21216 2281
spec 20760 1 20761
refl 21212
law 21580
subst 21578 8 13 21579 21581
subst 21346 21470 21349 21577 21582
subst 21346 21349 21246 21469 21583
refl 21213
law 21585
subst 21345 21212 21246 21584 21586
subst 21241 21247 21239 21344 21587
subst 21240 21213 21239 21588 21586
+ 21236 21356
+ 11712 127
+ 14269 21591
+ 17 21592
+ 21593 21359
= 21594 1
+ 4621 21235
+ 8104 21596
+ 1 21597
+ 5 21598
+ 7014 21592
+ 15461 21600
+ 5 21601
+ 17 21602
= 21603 1
+ 5 21597
+ 1 21605
+ 17 21601
+ 5 21607
= 21608 8
= 21607 1
+ 5 21596
+ 8104 21611
+ 17 21600
+ 15461 21613
= 21614 21265
+ 17 21272
+ 7014 25
= 21616 21617
+ 5 113
= 21298 21619
all 21620
spec 34 5 2857
spec 21621 4621 21622
spec 21618 21235 21623
refl 21612
law 21625
subst 21615 21611 21237 21624 21626
+ 17 21265
+ 15461 25
= 21628 21629
spec 21621 8104 21622
spec 21630 21596 21631
subst 21610 21612 21238 21627 21632
refl 21606
law 21634
subst 21609 21605 21238 21633 21635
spec 21621 1 21622
spec 32 21597 21637
subst 21604 21606 21239 21636 21638
+ 21235 21356
+ 5 21640
+ 21592 21359
+ 17 21642
= 21643 25
= 21642 1
+ 4621 21234
+ 8104 21646
+ 1 21647
+ 8025 21648
+ 7014 21591
+ 15461 21650
+ 5 21651
+ 14269 21652
= 21653 1
+ 8025 21647
+ 1 21655
+ 14269 21651
+ 5 21657
= 21658 8
= 21657 1
+ 8025 21646
+ 8104 21661
+ 14269 21650
+ 15461 21663
= 21664 21265
+ 14269 21272
+ 14269 1
+ 7014 21667
= 21666 21668
+ 14405 1
+ 5 21670
= 21286 21671
all 21672
spec 34 8025 2857
spec 21673 4621 21674
spec 21669 21234 21675
refl 21662
law 21677
subst 21665 21661 21596 21676 21678
+ 14269 21265
+ 15461 21667
= 21680 21681
spec 21673 8104 21674
spec 21682 21646 21683
subst 21660 21662 21597 21679 21684
refl 21656
law 21686
subst 21659 21655 21597 21685 21687
+ 14269 8
+ 5 21667
= 21689 21690
spec 21673 1 21674
spec 21691 21647 21692
subst 21654 21656 21598 21688 21693
+ 21234 21356
+ 8025 21695
+ 21591 21359
+ 14269 21697
= 21698 21667
= 21697 1
+ 4621 112
+ 8104 21701
+ 1 21702
+ 6864 21703
+ 7014 127
+ 15461 21705
+ 5 21706
+ 11712 21707
= 21708 1
+ 6864 21702
+ 1 21710
+ 11712 21706
+ 5 21712
= 21713 8
= 21712 1
+ 6864 21701
+ 8104 21716
+ 11712 21705
+ 15461 21718
= 21719 21265
+ 11712 21272
+ 7014 21281
= 21721 21722
+ 13777 8
+ 5 13793
= 21724 21725
all 21726
spec 34 6864 2857
spec 21727 4621 21728
spec 21723 112 21729
refl 21717
law 21731
subst 21720 21716 21646 21730 21732
+ 11712 21265
+ 15461 21281
= 21734 21735
spec 21727 8104 21728
spec 21736 21701 21737
subst 21715 21717 21647 21733 21738
refl 21711
law 21740
subst 21714 21710 21647 21739 21741
+ 11712 8
+ 5 21281
= 21743 21744
spec 21727 1 21728
spec 21745 21702 21746
subst 21709 21711 21648 21742 21747
+ 112 21356
+ 6864 21749
+ 127 21359
+ 11712 21751
= 21752 21281
= 21751 1
+ 112 21355
+ 1 21755
+ 127 21358
+ 5 21757
= 21758 8
= 21757 1
+ 112 4621
+ 8104 21761
+ 127 7014
+ 15461 21763
= 21764 21265
= 128 4545
spec 15 112 2857
spec 21766 4621 21767
refl 21762
law 21769
subst 21765 21761 21701 21768 21770
+ 127 21265
+ 15461 128
= 21772 21773
+ 379 8
+ 5 2052
= 21775 21776
all 21777
spec 34 112 2857
spec 21778 8104 21779
spec 21774 4621 21780
subst 21760 21762 21702 21771 21781
refl 21756
law 21783
subst 21759 21755 21702 21782 21784
+ 5 128
= 13821 21786
spec 21778 1 21779
spec 21787 21355 21788
subst 21754 21756 21703 21785 21789
refl 21750
law 21791
subst 21753 21749 21703 21790 21792
+ 21591 1
+ 11712 128
= 21794 21795
+ 13777 5
+ 21797 1
= 21798 21724
all 21799
spec 23 6864 2857
spec 21800 112 21801
spec 21796 21356 21802
subst 21700 21750 21704 21793 21803
subst 21700 21704 21648 21748 21804
refl 21696
law 21806
subst 21699 21695 21648 21805 21807
+ 21592 1
+ 14269 21794
= 21809 21810
spec 21288 21234 21289
spec 21811 21356 21812
subst 21645 21696 21649 21808 21813
subst 21645 21649 21598 21694 21814
refl 21641
law 21816
subst 21644 21640 21598 21815 21817
+ 21593 1
+ 17 21809
= 21819 21820
spec 21300 21235 21301
spec 21821 21356 21822
subst 21595 21641 21599 21818 21823
subst 21595 21599 21239 21639 21824
+ 21236 20082
+ 21593 21226
= 21827 21819
= 21226 1
* 21348 1
* 21352 5
= 21831 1
* 21347 1
+ 55 21833
* 21351 5
+ 734 21835
= 21836 1
+ 1 21833
+ 5 21835
= 21839 8
= 21835 1
+ 8065 8058
* 14244 5
+ 21843 4198
= 21844 1
+ 8104 8058
+ 15461 4198
= 21847 21265
refl 21846
law 21849
subst 21848 8058 4621 14778 21850
= 21844 15425
= 21843 1
* 127 4621
* 379 7014
= 21855 1
* 3972 379
spec 8125 379 8126
* 3165 379
* 2995 527
= 21860 11704
refl 21859
law 21862
subst 21861 3165 3972 8131 21863
= 1 21860
spec 8048 379 8141
subst 21865 21859 21854 21866 21863
subst 21856 21859 21857 21864 21867
subst 21856 21857 8104 21858 21868
* 379 4198
= 21870 8058
refl 8066
law 21872
subst 21871 8058 4621 14778 21873
spec 15634 1 15635
subst 21853 8066 21854 21874 21875
subst 21853 21854 8104 21869 21876
refl 21842
law 21878
subst 21852 8065 8104 21877 21879
subst 21845 21846 21355 21851 21880
* 21351 1
+ 15632 11680
= 21882 21883
* 21498 1
+ 15658 59
= 21885 21886
all 21887
spec 80 8024 2857
spec 21888 379 21889
spec 21884 1 21890
subst 21841 21842 21355 21881 21891
refl 21838
law 21893
subst 21840 21833 21355 21892 21894
+ 1 21835
= 21836 21896
refl 21834
law 21898
subst 21897 55 1 15427 21899
subst 21837 21838 21356 21895 21900
* 21352 1
+ 55 21882
= 21902 21903
spec 13748 21347 13749
spec 21904 1 21905
subst 21832 21834 21356 21901 21906
= 21226 64
subst 21908 19546 21348 21574 21229
subst 21829 21830 21356 21907 21909
refl 21826
law 21911
subst 21828 20082 21356 21910 21912
+ 1 21226
= 21232 21914
= 21223 1
= 21223 4545
= 21222 1
= 21222 70
refl 21219
law 21920
subst 21919 19546 21348 21574 21921
subst 21918 21382 21243 21422 21922
refl 21220
law 21924
subst 21917 21219 21243 21923 21925
subst 21916 21268 21236 21304 21926
+ 21220 20082
refl 21928
law 21929
subst 21915 21220 21236 21927 21930
subst 21233 21826 21590 21913 21931
subst 21233 21590 21239 21825 21932
subst 21233 21239 21213 21589 21933
subst 21225 20082 17 21231 21934
subst 21218 21220 527 21221 21935
mp 21214 21215 21936
intro 21937
mp 21211 2857 21938
intro 21939
gen 21940
mp 21206 2857 21941
intro 21942
dne 21943
mp 21203 2857 21944
intro 21945
gen 21946
mp 480 21199 21947
intro 21948
dne 21949
mp 494 21193 21950
intro 21951
intro 21952
intro 21953
gen 21954
gen 21955
gen 21956
gen 21957
gen 21958
mp 504 21186 21959
intro 21960
* 681 2534
+ 112 21962
= 21963 1
* 1 3947
* 112 112
* 17 21966
* 1 21967
+ 17 3947
+ 5 21969
+ 21968 21970
+ 21965 21971
+ 14241 21972
+ 64 21973
* 5 2534
+ 21975 112
* 21976 576
+ 21977 17
= 1 21978
= 21978 1
+ 21968 21969
+ 21965 21981
+ 14241 21982
+ 64 21983
+ 21984 5
* 5 3952
* 127 127
* 112 21987
* 5 21988
+ 112 3952
+ 21989 21990
+ 21986 21991
+ 14281 21992
+ 3958 21993
+ 21994 17
= 21995 1
+ 21983 5
+ 64 21997
+ 21993 17
+ 3958 21999
= 22000 14985
= 21999 1
+ 21982 5
+ 14241 22003
+ 21992 17
+ 14281 22005
= 22006 14310
= 22005 1
+ 21981 5
+ 21965 22009
+ 21991 17
+ 21986 22011
+ 21986 1
= 22012 22013
= 22011 1
+ 21969 5
+ 21968 22016
+ 21990 17
+ 21989 22018
+ 21989 1
= 22019 22020
= 22018 1
+ 5 3947
+ 17 22023
+ 112 25
+ 17 113
= 22025 22026
all 21787
spec 34 17 2857
spec 22028 5 22029
spec 22027 3947 22030
+ 17 14963
+ 3952 17
+ 112 22033
= 22034 113
+ 3952 1
+ 1 3952
= 22036 22037
spec 15 3947 2857
spec 22038 5 22039
refl 22032
law 22041
subst 22035 14963 22023 22040 22042
+ 21990 1
+ 112 22036
= 22044 22045
spec 13823 3947 13824
spec 22046 5 22047
subst 22022 22032 22024 22043 22048
subst 22022 22024 21970 22031 22049
refl 22017
law 22051
subst 22021 22016 21970 22050 22052
+ 21991 1
+ 21989 22044
= 22054 22055
* 379 379
* 127 22057
* 17 22058
+ 22059 5
+ 22060 1
+ 22059 8
= 22061 22062
all 22063
spec 23 21968 2857
spec 22064 21969 22065
spec 22056 5 22066
subst 22015 22017 21971 22053 22067
refl 22010
law 22069
subst 22014 22009 21971 22068 22070
+ 21992 1
+ 21986 22054
= 22072 22073
* 17 8024
+ 22075 5
+ 22076 1
+ 22075 8
= 22077 22078
all 22079
spec 23 21965 2857
spec 22080 21981 22081
spec 22074 5 22082
subst 22008 22010 21972 22071 22083
refl 22004
law 22085
subst 22007 22003 21972 22084 22086
+ 21993 1
+ 14281 22072
= 22088 22089
spec 14686 21982 14687
spec 22090 5 22091
subst 22002 22004 21973 22087 22092
refl 21998
law 22094
subst 22001 21997 21973 22093 22095
+ 21994 1
+ 3958 22088
= 22097 22098
spec 15887 21983 15888
spec 22099 5 22100
subst 21996 21998 21974 22096 22101
= 21978 42
= 21977 1
+ 21965 17
+ 64 22105
+ 51 112
* 22106 22107
+ 21986 112
+ 3958 22109
* 22110 21527
= 22111 1
+ 64 14241
+ 22113 21982
+ 3958 14281
+ 22115 1
+ 3958 14310
= 22116 22117
spec 15887 14241 15888
spec 22118 21982 22119
* 64 22107
* 22105 22107
+ 22121 22122
* 3958 21527
* 22109 21527
+ 22124 22125
= 22126 1
+ 22113 22122
+ 22115 22125
= 22129 22116
= 22125 1
+ 21965 21968
+ 22132 21969
+ 21986 21989
+ 22134 1
+ 21986 22020
= 22135 22136
spec 22080 21968 22081
spec 22137 21969 22138
* 21965 22107
* 17 22107
+ 22140 22141
* 21986 21527
* 112 21527
+ 22143 22144
= 22145 1
+ 22132 22141
+ 22134 22144
= 22148 22135
= 22144 1
+ 21394 3947
* 112 51
+ 22152 3952
= 22153 22037
spec 53 17 2857
refl 22151
law 22156
subst 22154 21394 17 22155 22157
* 112 231
+ 22152 253
= 22159 22160
* 127 8
+ 2543 3165
= 22162 22163
all 22164
spec 74 17 2857
spec 22165 51 22166
spec 22161 112 22167
subst 22150 22151 21969 22158 22168
refl 22147
law 22170
subst 22149 22141 21969 22169 22171
+ 1 22144
= 22145 22173
= 22143 1
* 21965 51
* 21965 112
+ 22176 22177
* 21986 51
* 21986 127
+ 22179 22180
= 22181 1
+ 21965 22177
+ 21986 22180
= 22184 22013
= 22180 1
* 3947 112
* 1 22187
* 3952 127
* 5 22189
= 22190 59
spec 4006 112 4007
refl 22188
law 22193
subst 22191 22187 21967 22192 22194
* 21986 1
* 5 4004
= 22196 22197
spec 85 3947 8078
spec 22198 112 22199
subst 22186 22188 21968 22195 22200
refl 22183
law 22202
subst 22185 22177 21968 22201 22203
+ 1 22180
= 22181 22205
spec 53 21965 2857
refl 22178
law 22208
subst 22206 22176 21965 22207 22209
subst 22182 22183 22132 22204 22210
* 21986 231
+ 22179 22196
= 22212 22213
* 22075 8
* 22075 5
* 22075 1
+ 22216 22217
= 22215 22218
all 22219
spec 74 21965 2857
spec 22220 51 22221
spec 22214 112 22222
subst 22175 22178 22132 22211 22223
refl 22142
law 22225
subst 22174 22140 22132 22224 22226
subst 22146 22147 22133 22172 22227
* 22109 1
+ 22196 253
= 22229 22230
* 22076 1
+ 22217 59
= 22232 22233
all 22234
spec 80 21965 2857
spec 22235 17 22236
spec 22231 22107 22237
subst 22131 22142 22133 22228 22238
subst 22131 22133 21982 22139 22239
refl 22128
law 22241
subst 22130 22122 21982 22240 22242
+ 1 22125
= 22126 22244
= 22124 1
* 64 51
+ 22247 14910
* 3958 51
+ 22249 14913
= 22250 1
+ 64 14910
+ 3958 14913
= 22253 14985
refl 22252
law 22255
subst 22254 14910 14241 14955 22256
+ 1 14913
= 22250 22258
spec 53 64 2857
refl 22248
law 22261
subst 22259 22247 64 22260 22262
subst 22251 22252 22113 22257 22263
* 3958 231
+ 22249 14951
= 22265 22266
spec 15848 51 15849
spec 22267 112 22268
subst 22246 22248 22113 22264 22269
refl 22123
law 22271
subst 22245 22121 22113 22270 22272
subst 22127 22128 22114 22243 22273
* 22110 1
+ 14951 22229
= 22275 22276
spec 14967 22105 14968
spec 22277 22107 22278
subst 22112 22123 22114 22274 22279
subst 22112 22114 21984 22120 22280
* 22106 298
* 22110 576
= 22283 22275
= 576 1
+ 112 51
spec 21766 51 21767
= 1 21548
= 21548 1
s 11351
= 21552 193
add0 112
law 22292
refl 22290
law 22294
subst 22291 11351 112 22293 22295
addS 112 0
law 22297
subst 22289 22290 298 22296 22298
refl 22286
law 22300
subst 22288 22286 298 22299 22301
subst 22285 22286 22107 22287 22302
refl 22282
law 22304
subst 22284 298 22107 22303 22305
* 1 576
= 21977 22307
= 21976 1
+ 64 21965
+ 22310 17
+ 3958 21986
+ 22312 1
+ 3958 22013
= 22313 22314
spec 15887 21965 15888
spec 22315 17 22316
= 21976 19270
= 21975 1
* 1 22023
* 5 25
+ 3958 59
= 22321 22322
spec 73 5 21440
spec 22323 3947 22324
= 21975 59
= 2534 1
= 2534 42
refl 460
law 22329
subst 22328 363 3947 4013 22330
subst 22327 14963 22023 22040 22331
refl 463
law 22333
subst 22326 460 22023 22332 22334
subst 22319 22320 22310 22325 22335
refl 464
law 22337
subst 22318 463 22310 22336 22338
subst 22309 22311 22106 22317 22339
refl 465
law 22341
subst 22308 464 22106 22340 22342
subst 22104 22282 22108 22306 22343
subst 22104 22108 21984 22281 22344
refl 466
law 22346
subst 22103 465 21984 22345 22347
subst 21980 21985 21974 22102 22348
subst 21979 466 21974 22349 22347
+ 21968 22023
+ 21965 22351
+ 14241 22352
+ 64 22353
+ 17 22354
+ 17 3952
+ 21989 22356
+ 21986 22357
+ 14281 22358
+ 3958 22359
+ 112 22360
= 22361 1
+ 17 22353
+ 64 22363
+ 112 22359
+ 3958 22365
= 22366 14985
= 22365 1
+ 17 22352
+ 14241 22369
+ 112 22358
+ 14281 22371
= 22372 14310
= 22371 1
+ 17 22351
+ 21965 22375
+ 112 22357
+ 21986 22377
= 22378 22013
= 22377 1
+ 21968 22024
+ 112 22356
+ 21989 22382
= 22383 22020
refl 22381
law 22385
subst 22384 22024 21970 22031 22386
+ 112 22020
+ 21989 113
= 22388 22389
spec 22028 21968 22029
spec 22390 22023 22391
subst 22380 22381 21971 22387 22392
refl 22376
law 22394
subst 22379 22375 21971 22393 22395
+ 112 22013
+ 21986 113
= 22397 22398
spec 22028 21965 22029
spec 22399 22351 22400
subst 22374 22376 21972 22396 22401
refl 22370
law 22403
subst 22373 22369 21972 22402 22404
+ 112 14310
+ 14281 113
= 22406 22407
spec 22028 14241 22029
spec 22408 22352 22409
subst 22368 22370 21973 22405 22410
refl 22364
law 22412
subst 22367 22363 21973 22411 22413
+ 112 14985
+ 3958 113
= 22415 22416
spec 22028 64 22029
spec 22417 22353 22418
subst 22362 22364 21974 22414 22419
= 21963 113
= 21962 1
+ 1 3974
+ 51 22423
* 22424 22023
+ 5 5854
+ 51 22426
* 22427 22356
= 22428 1
+ 14241 22132
+ 64 22430
+ 22023 22431
+ 14281 22134
+ 3958 22433
+ 22356 22434
= 22435 1
+ 21968 3947
+ 21965 22437
+ 14241 22438
+ 64 22439
+ 5 22440
+ 21989 3952
+ 21986 22442
+ 14281 22443
+ 3958 22444
+ 17 22445
= 22446 1
+ 5 22439
+ 64 22448
+ 17 22444
+ 3958 22450
= 22451 14985
= 22450 1
+ 5 22438
+ 14241 22454
+ 17 22443
+ 14281 22456
= 22457 14310
= 22456 1
+ 5 22437
+ 21965 22460
+ 17 22442
+ 21986 22462
= 22463 22013
+ 17 22020
+ 21989 25
= 22465 22466
spec 21621 21968 21622
spec 22467 3947 22468
refl 22461
law 22470
subst 22464 22460 22351 22469 22471
+ 17 22013
+ 21986 25
= 22473 22474
spec 21621 21965 21622
spec 22475 22437 22476
subst 22459 22461 22352 22472 22477
refl 22455
law 22479
subst 22458 22454 22352 22478 22480
+ 17 14310
+ 14281 25
= 22482 22483
spec 21621 14241 21622
spec 22484 22438 22485
subst 22453 22455 22353 22481 22486
refl 22449
law 22488
subst 22452 22448 22353 22487 22489
+ 17 14985
+ 3958 25
= 22491 22492
spec 21621 64 21622
spec 22493 22439 22494
subst 22447 22449 22354 22490 22495
+ 3947 22431
+ 5 22497
+ 3952 22434
+ 17 22499
= 22500 25
= 22499 1
+ 3947 22430
+ 64 22503
+ 3952 22433
+ 3958 22505
= 22506 14985
= 22505 1
+ 3947 22132
+ 14241 22509
+ 3952 22134
+ 14281 22511
= 22512 14310
= 22511 1
+ 3947 21968
+ 21965 22515
+ 3952 21989
+ 21986 22517
= 22518 22013
spec 22038 21968 22039
refl 22516
law 22521
subst 22519 22515 22437 22520 22522
+ 3952 22013
+ 21986 22036
= 22524 22525
+ 8024 8
+ 8024 1
+ 5 22528
= 22527 22529
all 22530
spec 34 3947 2857
spec 22531 21965 22532
spec 22526 21968 22533
subst 22514 22516 22438 22523 22534
refl 22510
law 22536
subst 22513 22509 22438 22535 22537
+ 3952 14310
+ 14281 22036
= 22539 22540
spec 22531 14241 22532
spec 22541 22132 22542
subst 22508 22510 22439 22538 22543
refl 22504
law 22545
subst 22507 22503 22439 22544 22546
+ 3952 14985
+ 3958 22036
= 22548 22549
spec 22531 64 22532
spec 22550 22430 22551
subst 22502 22504 22440 22547 22552
refl 22498
law 22554
subst 22501 22497 22440 22553 22555
+ 22356 1
+ 17 22036
= 22557 22558
spec 21300 3947 21301
spec 22559 22431 22560
subst 22436 22498 22441 22556 22561
subst 22436 22441 22354 22496 22562
* 51 22023
* 22423 22023
+ 22564 22565
* 51 22356
* 22426 22356
+ 22567 22568
= 22569 1
+ 22023 22565
+ 22356 22568
= 22572 22557
= 22568 1
+ 14241 21968
+ 22310 22575
+ 14281 21989
+ 22312 22577
= 22578 1
+ 21965 22575
+ 64 22580
+ 21986 22577
+ 3958 22582
= 22583 14985
+ 21986 14310
+ 14281 22013
= 22585 22586
+ 22075 1
+ 5 22588
= 22078 22589
all 22590
spec 34 21965 2857
spec 22591 14241 22592
spec 22587 21968 22593
refl 22581
law 22595
subst 22584 22580 22430 22594 22596
spec 22315 22575 22316
subst 22579 22581 22431 22597 22598
* 3974 22023
+ 22320 22600
* 5 22356
* 5854 22356
+ 22602 22603
= 22604 1
+ 22310 22600
+ 22312 22603
= 22607 22313
= 22603 1
* 3974 5
* 3974 3947
+ 22610 22611
* 5854 17
* 5854 3952
+ 22613 22614
= 22615 1
+ 14241 22611
+ 14281 22614
= 22618 14310
= 22614 1
* 112 3947
* 1 22621
* 127 3952
* 5 22623
= 22624 59
= 22623 1
* 363 112
* 2533 127
= 22628 3972
refl 22627
law 22630
subst 22629 363 3947 4013 22631
= 1 22628
spec 8045 112 8051
subst 22633 22627 22621 22634 22631
subst 22626 22627 22187 22632 22635
subst 22626 22187 21967 22192 22636
refl 22622
law 22638
subst 22625 22621 21967 22637 22639
* 5854 1
* 5 3165
= 22641 22642
spec 85 112 8078
spec 22643 3947 22644
subst 22620 22622 21968 22640 22645
refl 22617
law 22647
subst 22619 22611 21968 22646 22648
+ 1 22614
= 22615 22650
= 22613 1
* 1 148
* 5 146
= 22654 59
refl 22653
law 22656
subst 22655 148 2469 4000 22657
spec 22643 5 22644
subst 22652 22653 14241 22658 22659
refl 22612
law 22661
subst 22651 22610 14241 22660 22662
subst 22616 22617 22575 22649 22663
* 5854 25
+ 22613 22641
= 22665 22666
* 11691 8
* 11691 5
* 11691 1
+ 22669 22670
= 22668 22671
all 22672
spec 74 3974 2857
spec 22673 5 22674
spec 22667 3947 22675
subst 22609 22612 22575 22664 22676
refl 22606
law 22678
subst 22608 22600 22575 22677 22679
+ 1 22603
= 22604 22681
refl 22601
law 22683
subst 22682 22320 22310 22325 22684
subst 22605 22606 22576 22680 22685
* 22426 1
+ 59 22641
= 22687 22688
spec 79 3974 21465
spec 22689 22023 22690
subst 22574 22601 22576 22686 22691
subst 22574 22576 22431 22599 22692
refl 22571
law 22694
subst 22573 22565 22431 22693 22695
+ 1 22568
= 22569 22697
= 22567 1
* 51 3947
+ 734 22700
* 51 3952
+ 13684 22702
= 22703 1
+ 5 22700
+ 17 22702
= 22706 25
spec 56 3947 2857
refl 22705
law 22709
subst 22707 22700 3947 22708 22710
+ 1 22702
= 22703 22712
refl 22701
law 22714
subst 22713 734 5 15053 22715
subst 22704 22705 22023 22711 22716
* 51 25
+ 13684 55
= 22718 22719
spec 14887 5 14888
spec 22720 3947 22721
subst 22699 22701 22023 22717 22722
refl 22566
law 22724
subst 22698 22564 22023 22723 22725
subst 22570 22571 22432 22696 22726
* 22427 1
+ 55 22687
= 22728 22729
spec 13748 22423 13749
spec 22730 22023 22731
subst 22429 22566 22432 22727 22732
subst 22429 22432 22354 22563 22733
* 22424 460
* 22427 2534
= 22736 22728
refl 22735
law 22738
subst 22737 460 22023 22332 22739
* 1 2534
= 21962 22741
= 681 1
+ 22423 51
+ 22426 51
= 22745 1
+ 51 3974
+ 1 22747
+ 5 231
= 22749 13411
spec 34 1 2857
spec 33 51 22751
spec 22750 3974 22752
+ 3974 51
+ 1 22754
+ 5854 51
+ 5 22756
= 22757 8
+ 5854 1
+ 1 5854
= 22759 22760
spec 15 3974 2857
spec 22761 51 22762
refl 22755
law 22764
subst 22758 22754 22747 22763 22765
+ 22426 1
+ 5 22759
= 22767 22768
spec 22 3974 21341
spec 22769 51 22770
subst 22746 22755 22748 22766 22771
subst 22746 22748 22424 22753 22772
s 22423
= 1 22745
+ 22423 0
s 22776
+ 22426 0
s 22778
= 22779 193
add0 22423
law 22781
refl 22777
law 22783
subst 22780 22776 22423 22782 22784
addS 22423 0
law 22786
subst 22746 22777 22774 22785 22787
refl 22744
law 22789
subst 22775 22744 22774 22788 22790
= 681 193
= 583 1
* 22107 1
* 21527 5
= 22795 1
+ 55 253
+ 734 2543
= 22798 1
+ 1 253
+ 5 2543
= 22801 8
spec 3998 1 3999
refl 22800
law 22804
subst 22802 253 3974 22803 22805
+ 1 2543
= 22798 22807
refl 22797
law 22809
subst 22808 55 1 15427 22810
subst 22799 22800 22423 22806 22811
* 21527 1
+ 55 3165
= 22813 22814
spec 13748 112 13749
spec 22815 1 22816
subst 22796 22797 22423 22812 22817
= 583 64
refl 303
law 22820
subst 22819 298 22107 22303 22821
subst 22793 22794 22423 22818 22822
refl 459
law 22824
subst 22792 303 22423 22823 22825
subst 22743 22774 22744 22791 22826
subst 22743 22744 22424 22773 22827
refl 461
law 22829
subst 22742 459 22424 22828 22830
subst 22422 22735 22425 22740 22831
subst 22422 22425 22354 22734 22832
refl 462
law 22834
subst 22421 461 22354 22833 22835
subst 21964 22355 21974 22420 22836
subst 21964 21974 466 22350 22837
gen 22838
gen 22839
gen 22840
gen 22841
mp 471 21961 22842
intro 22843
imp 438 20786
all 22845
imp 22846 89
all 22847
imp 22848 89
imp 204 22849
all 22850
spec 22850 1 2857
spec 92 1 2857
mp 92 22852 22853
intro 22854
imp 302 20786
all 22856
imp 22857 89
all 22858
imp 22859 89
imp 394 22860
imp 22850 22861
all 22862
imp 1257 449
all 22864
imp 22865 89
all 22866
imp 22867 89
imp 97 22868
ind 22850
s 4448
* 22871 1
* 318 0
s 22873
= 22872 22874
imp 22875 89
all 22876
imp 22877 89
imp 1257 22878
all 22879
spec 22866 0 2857
spec 181 1 2857
imp 97 186
imp 752 22883
all 17506
spec 125 193 2857
spec 22885 0 22886
spec 22884 1 22887
mp 1257 22888 2857
mp 97 22889 4066
mp 180 22882 22890
intro 22891
dne 22892
intro 22893
gen 22894
mp 22880 22881 22895
intro 22896
intro 22897
mp 22869 22870 22898
spec 20041 5 20042
mp 102 22900 20044
mp 394 22901 2857
mp 204 2857 22902
* 2276 17
s 22904
= 20796 22905
imp 22906 89
all 22907
imp 22908 89
imp 11135 22909
all 22910
imp 22911 89
all 22912
imp 22913 89
* 399 5
= 22915 20987
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
all 22920
* 529 5
= 22922 20998
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
all 22927
imp 22928 89
imp 2567 22929
imp 10935 22930
imp 19575 22931
imp 2994 22932
imp 4439 19617
imp 244 22934
all 22935
* 700 5
s 21023
= 22937 22938
imp 22939 89
all 22940
imp 22941 89
imp 22942 89
all 22943
imp 22944 89
imp 394 22945
imp 9401 22946
imp 22936 22947
imp 19613 22948
all 22949
= 231 534
imp 22951 89
all 22952
imp 22953 89
= 59 705
imp 22955 89
all 22956
imp 22957 89
imp 378 22958
imp 244 22959
all 22960
* 789 5
* 18705 1
s 22963
= 22962 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
all 22969
imp 22970 89
imp 394 22971
imp 390 22972
imp 22961 22973
imp 22954 22974
all 22975
all 22976
spec 415 112 2857
spec 22977 17 22978
spec 22950 17 22979
spec 22933 5 22980
mp 374 22981 2857
mp 386 22982 2857
spec 92 17 2857
mp 10879 22983 22984
mp 811 22985 2857
= 7 578
imp 22987 89
all 22988
imp 22989 89
* 4731 17
s 22991
= 21154 22992
imp 22993 89
all 22994
imp 22995 89
imp 22990 22996
all 22997
imp 22998 89
all 22999
imp 23000 89
= 7 844
imp 23002 89
all 23003
imp 23004 89
* 19830 1
* 4781 17
s 23007
= 23006 23008
imp 23009 89
all 23010
imp 23011 89
imp 23005 23012
all 23013
imp 23014 89
all 23015
imp 23016 89
* 127 22992
+ 23018 17
* 4731 23019
s 23020
= 21154 23021
imp 23022 89
all 23023
imp 23024 89
imp 22990 23025
all 23026
* 17 20987
+ 23028 1
spec 23015 23029 2857
* 789 1
= 23031 5
imp 23032 89
all 23033
imp 23034 89
s 21226
* 20845 23036
* 112 23036
+ 23038 5
* 2276 23039
s 23040
= 1 23021
* 4731 1
s 23043
* 127 23044
+ 23045 1
* 4731 23046
s 23047
* 21128 23044
= 23048 23049
* 4781 1
s 23051
* 5 23052
+ 23053 1
* 4781 23054
s 23055
* 4781 5
s 23057
* 23058 23052
= 23056 23059
all 23060
spec 426 2276 2857
spec 23061 112 23062
spec 23050 5 23063
refl 23041
law 23065
subst 23042 23041 23037 23064 23066
imp 9669 89
* 21128 22992
= 21154 23069
imp 23070 89
all 23071
imp 23072 89
* 4781 379
s 23074
= 23031 23075
imp 23076 89
all 23077
imp 23078 89
* 23075 5
= 23031 23080
imp 23081 89
all 23082
imp 23083 89
imp 23079 23084
= 21080 17
imp 23086 89
all 23087
imp 23088 89
= 21080 69
imp 23090 89
all 23091
imp 23092 89
imp 23089 23093
all 23094
* 193 527
s 23096
spec 264 23097 2857
spec 23095 20845 23098
spec 23085 23036 23099
= 23006 23075
imp 23101 89
all 23102
imp 23103 89
imp 4174 23104
spec 23105 1 2857
spec 209 127 20734
spec 267 1 2857
spec 266 127 23108
mp 22990 23109 2857
mp 10256 23107 23110
mp 23068 23111 2857
mp 2542 23106 23112
mp 21158 23100 23113
mp 23073 2857 23114
intro 23115
* 4781 112
s 23117
* 23075 23118
= 23006 23119
imp 23120 89
all 23121
imp 23122 89
subst 4341 1 127 2857 4350
* 844 705
s 23125
* 23126 1
= 23127 5
imp 23128 89
all 23129
imp 23130 89
* 23036 20845
= 1 23069
* 21128 1
* 1 21128
= 23134 23135
spec 66 20845 2857
spec 23136 23036 23137
refl 23037
law 23139
subst 23133 23037 23132 23138 23140
* 18675 1
= 23142 22992
imp 23143 89
all 23144
imp 23145 89
= 23127 23118
imp 23147 89
all 23148
imp 23149 89
* 23118 5
= 23127 23151
imp 23152 89
all 23153
imp 23154 89
imp 23150 23155
* 965 794
s 23157
* 23158 1
= 23159 17
imp 23160 89
all 23161
imp 23162 89
= 23159 69
imp 23164 89
all 23165
imp 23166 89
imp 23163 23167
all 23168
spec 264 18646 2857
spec 23169 23036 23170
spec 23156 20845 23171
* 18646 17
= 23173 23036
spec 23144 17 2857
mp 23174 23175 2857
intro 23176
mp 23146 23172 23177
subst 23131 23132 23037 23141 23178
subst 23123 127 1 23124 23179
mp 23073 2857 23180
intro 23181
mp 23068 23116 23182
intro 23183
dne 23184
subst 23035 23037 23041 23067 23185
intro 23186
gen 23187
mp 23027 23030 23188
intro 23189
mp 23017 2857 23190
intro 23191
gen 23192
mp 22918 2857 23193
intro 23194
dne 23195
mp 23001 2857 23196
intro 23197
gen 23198
mp 22921 22986 23199
intro 23200
dne 23201
mp 22914 2857 23202
intro 23203
gen 23204
mp 22848 22903 23205
intro 23206
dne 23207
intro 23208
intro 23209
gen 23210
mp 22863 22899 23211
mp 22851 22855 23212
intro 23213
intro 23214
gen 23215
gen 23216
mp 458 22844 23217
intro 23218
s 148
* 17 23220
+ 23221 5
* 112 23222
s 23223
= 23224 1
* 17 17
* 5 23226
* 1 23227
+ 4011 3958
+ 23228 23229
+ 51 23230
s 363
* 23232 23220
= 1 23233
= 23233 1
+ 51 3958
+ 51 4011
* 23236 23237
+ 51 3947
+ 51 2469
* 23239 23240
= 23241 1
+ 23228 3958
+ 23237 23243
* 5 21967
+ 23245 3947
+ 23240 23246
= 23247 1
+ 4011 23243
+ 51 23249
+ 2469 23246
+ 51 23251
= 23252 231
+ 23245 1
+ 2469 23254
+ 2469 1
+ 23245 23256
= 23255 23257
+ 2451 8
+ 2451 1
+ 5 23260
= 23259 23261
all 23262
spec 34 4011 2857
spec 23263 23228 23264
spec 23258 3958 23265
refl 23250
law 23267
subst 23253 23249 23230 23266 23268
+ 23240 1
+ 51 23256
= 23270 23271
spec 13413 4011 13414
spec 23272 23243 23273
subst 23248 23250 23231 23269 23274
* 51 23237
* 3958 23237
+ 23276 23277
* 51 23240
* 3947 23240
+ 23279 23280
= 23281 1
+ 23237 23277
+ 23240 23280
= 23284 23270
= 23280 1
+ 3958 23228
+ 3947 1
+ 1 3947
= 23288 23289
spec 15 3958 2857
spec 23290 23228 23291
* 3958 4011
+ 22249 23293
* 3947 51
* 3947 2469
+ 23295 23296
= 23297 1
+ 3958 23293
+ 3947 23296
= 23300 23288
= 23296 1
* 1 23226
* 5 23303
* 5 21966
* 17 23305
= 23306 1
* 64 23226
spec 14953 23226 14954
* 59 23226
* 69 21966
* 1 21966
= 23311 23312
refl 23310
law 23314
subst 23313 59 64 14998 23315
= 1 23311
spec 84 23226 15003
subst 23317 23310 23304 23318 23315
subst 23307 23310 23308 23316 23319
subst 23307 23308 23228 23309 23320
* 17 4011
* 5 23322
* 112 2469
* 17 23324
= 23325 70
= 23324 1
* 4011 17
spec 8099 17 8100
* 70 17
* 148 112
= 23331 3974
refl 23330
law 23333
subst 23332 70 4011 8106 23334
= 1 23331
spec 3965 17 8111
subst 23336 23330 23322 23337 23334
subst 23327 23330 23328 23335 23338
subst 23327 23328 23303 23329 23339
refl 23323
law 23341
subst 23326 23322 23303 23340 23342
spec 3962 4011 3968
subst 23302 23323 23304 23343 23344
subst 23302 23304 23228 23321 23345
refl 23299
law 23347
subst 23301 23293 23228 23346 23348
+ 1 23296
= 23297 23350
spec 53 3958 2857
refl 23294
law 23353
subst 23351 22249 3958 23352 23354
subst 23298 23299 23287 23349 23355
* 3947 231
+ 23295 3960
= 23357 23358
* 3952 8
* 3952 5
+ 23361 4004
= 23360 23362
all 23363
spec 74 3958 2857
spec 23364 51 23365
spec 23359 4011 23366
subst 23286 23294 23287 23356 23367
subst 23286 23287 23243 23292 23368
refl 23283
law 23370
subst 23285 23277 23243 23369 23371
+ 1 23280
= 23281 23373
= 23279 1
* 51 4011
+ 5053 23376
* 51 2469
+ 5053 23378
= 23379 1
+ 51 23376
+ 51 23378
= 23382 231
spec 56 4011 2857
refl 23381
law 23385
subst 23383 23376 4011 23384 23386
+ 1 23378
= 23379 23388
refl 23377
law 23390
subst 23389 5053 51 5217 23391
subst 23380 23381 23237 23387 23392
* 51 231
+ 5053 55
= 23394 23395
spec 14887 51 14888
spec 23396 4011 23397
subst 23375 23377 23237 23393 23398
refl 23278
law 23400
subst 23374 23276 23237 23399 23401
subst 23282 23283 23244 23372 23402
* 23239 1
+ 55 3960
= 23404 23405
spec 13748 3958 13749
spec 23406 23237 23407
subst 23242 23278 23244 23403 23408
subst 23242 23244 23231 23275 23409
* 23236 417
* 23239 23220
= 23412 23404
= 23220 1
+ 4011 51
+ 1 2469
= 23256 23416
spec 15 4011 2857
spec 23417 51 23418
s 4011
+ 2469 51
= 1 23421
= 23421 1
+ 4011 0
s 23424
+ 2469 0
s 23426
= 23427 193
add0 4011
law 23429
refl 23425
law 23431
subst 23428 23424 4011 23430 23432
addS 4011 0
law 23434
subst 23423 23425 23420 23433 23435
refl 23415
law 23437
subst 23422 23415 23420 23436 23438
= 23220 193
refl 417
law 23441
subst 23440 70 4011 8106 23442
subst 23414 23420 23415 23439 23443
subst 23414 23415 23237 23419 23444
refl 23411
law 23446
subst 23413 417 23237 23445 23447
* 1 23220
= 23233 23449
= 23232 1
+ 3958 51
spec 23290 51 23291
s 3958
+ 3947 51
= 1 23455
= 23455 1
+ 3958 0
s 23458
+ 3947 0
s 23460
= 23461 193
add0 3958
law 23463
refl 23459
law 23465
subst 23462 23458 3958 23464 23466
addS 3958 0
law 23468
subst 23457 23459 23454 23467 23469
refl 23452
law 23471
subst 23456 23452 23454 23470 23472
= 23232 193
refl 422
law 23475
subst 23474 69 3958 3977 23476
subst 23451 23454 23452 23473 23477
subst 23451 23452 23236 23453 23478
refl 423
law 23480
subst 23450 422 23236 23479 23481
subst 23235 23411 23238 23448 23482
subst 23235 23238 23231 23410 23483
subst 23234 423 23231 23484 23481
+ 23230 51
+ 2469 3947
+ 23245 23487
+ 23488 51
= 23489 1
+ 51 23229
+ 23228 23491
+ 23245 231
+ 51 23254
= 23493 23494
* 17 21988
+ 23496 8
+ 23496 1
+ 5 23498
= 23497 23499
all 23500
spec 34 23228 2857
spec 23501 51 23502
spec 23495 23229 23503
+ 23229 51
+ 23228 23505
+ 23487 51
+ 23245 23507
= 23508 23254
= 23507 1
+ 4011 23236
+ 2469 231
= 23512 23271
spec 23263 51 23264
spec 23513 3958 23514
+ 4011 23452
+ 2469 23455
= 23517 23256
refl 23516
law 23519
subst 23518 23452 23236 23453 23520
+ 23487 1
+ 2469 23288
= 23522 23523
+ 2451 5
+ 23525 1
= 23526 23259
all 23527
spec 23 4011 2857
spec 23528 3958 23529
spec 23524 51 23530
subst 23510 23516 23511 23521 23531
subst 23510 23511 23491 23515 23532
refl 23506
law 23534
subst 23509 23505 23491 23533 23535
+ 23488 1
+ 23245 23522
= 23537 23538
+ 23496 5
+ 23540 1
= 23541 23497
all 23542
spec 23 23228 2857
spec 23543 23229 23544
spec 23539 51 23545
subst 23490 23506 23492 23536 23546
subst 23490 23492 23231 23504 23547
s 23230
= 1 23489
+ 23230 0
s 23551
+ 23488 0
s 23553
= 23554 193
add0 23230
law 23556
refl 23552
law 23558
subst 23555 23551 23230 23557 23559
addS 23230 0
law 23561
subst 23490 23552 23549 23560 23562
refl 23486
law 23564
subst 23550 23486 23549 23563 23565
= 23224 193
= 23223 1
* 1 3958
+ 23569 5
+ 1 23570
* 17 23571
+ 3948 17
+ 5 23573
* 112 23574
= 23575 1
* 17 23570
+ 70 23577
* 112 23573
+ 148 23579
= 23580 1
+ 4011 23577
+ 2469 23579
= 23583 23256
= 23579 1
* 17 23569
+ 23586 69
* 112 3948
+ 23588 363
= 23589 1
+ 23228 69
+ 23245 363
= 23592 23254
refl 23591
law 23594
subst 23593 69 3958 3977 23595
+ 1 363
= 23589 23597
= 23588 1
* 17 3958
* 1 23600
* 5 22621
= 23602 59
= 22621 1
* 3958 17
spec 3962 17 3968
* 69 17
= 22627 3974
refl 23607
law 23609
subst 23608 69 3958 3977 23610
= 1 22627
spec 3984 17 3990
subst 23612 23607 23600 23613 23610
subst 23604 23607 23605 23611 23614
subst 23604 23605 23227 23606 23615
refl 23601
law 23617
subst 23603 23600 23227 23616 23618
* 4011 3958
spec 8099 3958 8100
* 70 3958
* 148 3947
= 23623 21965
refl 23622
law 23625
subst 23624 70 4011 8106 23626
= 1 23623
spec 3965 3958 8111
subst 23628 23622 23586 23629 23626
subst 23599 23622 23620 23627 23630
subst 23599 23620 23601 23621 23631
subst 23599 23601 23228 23619 23632
refl 23587
law 23634
subst 23598 23586 23228 23633 23635
subst 23590 23591 23243 23596 23636
+ 3948 1
* 112 23638
+ 23588 253
= 23639 23640
spec 22165 23569 22166
spec 23641 5 23642
subst 23585 23587 23243 23637 23643
refl 23582
law 23645
subst 23584 23577 23243 23644 23646
+ 1 23579
= 23580 23648
refl 23578
law 23650
subst 23649 70 4011 8106 23651
subst 23581 23582 23249 23647 23652
spec 22165 1 22166
spec 15408 23570 23654
subst 23576 23578 23249 23653 23655
subst 23576 23249 23230 23266 23656
= 23223 253
= 23222 1
+ 23570 1
+ 23573 5
= 23661 1
+ 23569 13
+ 3948 8
+ 5 23638
= 23664 23665
+ 8019 8
+ 8019 1
+ 5 23668
= 23667 23669
all 23670
spec 34 23569 2857
spec 23671 1 23672
spec 23666 5 23673
+ 23569 8
+ 3948 18
= 23676 23638
refl 23675
law 23678
subst 23677 8 13 21579 23679
+ 23573 1
+ 3948 25
= 23681 23682
+ 8019 5
+ 23684 1
= 23685 23667
all 23686
spec 23 23569 2857
spec 23687 5 23688
spec 23683 1 23689
subst 23662 23675 23663 23680 23690
subst 23662 23663 23571 23674 23691
= 23222 13
= 23221 1
* 5 23237
* 17 23240
= 23696 1
+ 5 23569
spec 20760 23569 20761
* 5 4011
+ 11605 23700
+ 21394 3955
= 23702 1
+ 5 23700
+ 17 3955
= 23705 25
= 3955 1
spec 14953 17 14954
* 59 17
= 3970 3974
refl 23709
law 23711
subst 23710 59 64 14998 23712
= 1 3970
spec 84 17 15003
subst 23714 23709 23700 23715 23712
subst 23707 23709 5862 23713 23716
subst 23707 5862 23569 23708 23717
refl 23704
law 23719
subst 23706 23700 23569 23718 23720
+ 1 3955
= 23702 23722
refl 23701
law 23724
subst 23723 11605 5 21412 23725
subst 23703 23704 23698 23721 23726
spec 21419 4011 21420
subst 23697 23701 23698 23727 23728
subst 23697 23698 23570 23699 23729
= 23221 70
refl 418
law 23732
subst 23731 417 23237 23445 23733
subst 23694 23695 23570 23730 23734
refl 419
law 23736
subst 23693 418 23570 23735 23737
subst 23659 23660 23571 23692 23738
refl 420
law 23740
subst 23658 419 23571 23739 23741
subst 23568 23572 23230 23657 23742
refl 421
law 23744
subst 23567 420 23230 23743 23745
subst 23225 23549 23486 23566 23746
subst 23225 23486 23231 23548 23747
subst 23225 23231 423 23485 23748
gen 23749
gen 23750
gen 23751
mp 427 23219 23752
intro 23753
* 18037 5
* 18646 1
s 23756
= 23755 23757
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
all 23762
imp 23763 89
= 58 379
imp 23765 89
all 23766
spec 19574 193 2857
spec 235 1 2857
mp 235 23768 23769
imp 650 186
imp 19456 23771
spec 22885 17 22886
spec 23772 112 23773
+ 193 5
= 23775 17
spec 436 5 2857
+ 6 17
= 23778 1
+ 51 13
+ 168 5
= 1 23781
= 23781 1
+ 51 17
+ 23784 5
= 23785 1
+ 51 18
= 23787 231
refl 13411
law 23789
subst 23788 8 13 21579 23790
+ 23784 1
+ 51 25
= 23792 23793
spec 13413 5 13414
spec 23794 1 23795
subst 23786 13411 23780 23791 23796
= 23781 13
= 168 1
+ 5 51
spec 20760 51 20761
+ 17 51
= 1 23802
= 23802 1
s 11341
s 11343
= 23806 193
refl 23805
law 23808
subst 23807 11341 5 11600 23809
addS 5 0
law 23811
subst 23804 23805 6 23810 23812
refl 23800
law 23814
subst 23803 23800 6 23813 23815
subst 23799 23800 13409 23801 23816
refl 7
law 23818
subst 23798 6 13409 23817 23819
subst 23783 13410 23780 23797 23820
subst 23782 7 23780 23821 23819
+ 231 5
spec 13413 1 13414
spec 13412 5 23824
= 23778 42
= 6 1
spec 15 1 2857
spec 14 51 23828
= 1 23800
= 23800 1
s 4022
= 23805 193
add0 1
law 23834
refl 23832
law 23836
subst 23833 4022 1 23835 23837
addS 1 0
law 23839
subst 23831 23832 193 23838 23840
refl 18925
law 23842
subst 23830 18925 193 23841 23843
subst 23827 18925 231 23829 23844
refl 23775
law 23846
subst 23826 193 231 23845 23847
subst 23779 23823 23780 23825 23848
subst 23779 23780 7 23822 23849
subst 23779 7 17 2857 23850
mp 23776 23777 23851
intro 23852
mp 438 23774 23853
mp 1770 23854 2857
mp 2567 23770 23855
* 19712 5
s 23142
= 23857 23858
imp 23859 89
all 23860
imp 23861 89
imp 23862 89
all 23863
imp 23864 89
* 18037 1
* 18036 18036
* 18036 23867
s 23868
= 23866 23869
imp 23870 89
all 23871
= 231 18036
imp 23873 89
all 23874
imp 23875 89
spec 361 395 2857
spec 12406 379 12407
mp 4380 23878 12409
mp 19613 23879 2857
mp 23876 23877 23880
* 2261 5
s 23127
= 23882 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
* 576 17
* 576 19711
* 23891 23892
+ 23893 5
* 19712 23894
= 23895 23858
imp 23896 89
all 23897
imp 23898 89
* 298 18036
* 4464 23900
+ 23901 1
spec 23888 23902 2857
* 18037 23902
* 18646 23901
s 23905
= 23904 23906
spec 23897 23901 2857
= 23895 1
* 18037 23901
+ 23910 23866
* 19712 23893
+ 23912 23857
= 23913 1
+ 23910 23869
* 19711 19711
* 19711 23916
s 23917
+ 23912 23918
= 23919 1
* 528 23901
s 23921
+ 23910 23922
* 18584 23893
s 23924
+ 23912 23925
= 23926 1
+ 18037 528
* 23928 23901
s 23929
+ 19712 18584
* 23931 23893
s 23932
* 1 23893
s 23934
= 23933 23935
= 1 18675
= 18675 1
+ 298 168
* 23939 527
s 23940
+ 576 298
* 23942 534
s 23943
= 23944 1
+ 18036 528
s 23946
= 1 23931
+ 19712 1
+ 19711 1
s 23950
= 23949 23951
spec 11 18036 2857
spec 23952 528 23953
refl 23928
law 23955
subst 23948 23928 23947 23954 23956
= 23944 193
* 23942 1
+ 586 303
= 23959 23960
+ 578 5
* 23962 1
+ 12535 59
= 23963 23964
all 23965
spec 80 298 2857
spec 23966 168 23967
spec 23961 527 23968
refl 23941
law 23970
subst 23958 23940 23946 23969 23971
subst 23945 23947 23928 23957 23972
s 12219
= 18675 23974
s 1455
= 1 23942
addS 298 17
law 23978
refl 23939
law 23980
subst 23977 23939 23976 23979 23981
= 578 193
+ 576 112
= 1 23984
refl 1455
law 23986
subst 23985 1455 127 2857 23987
refl 576
law 23989
subst 23983 127 1455 23988 23990
subst 21547 23976 23939 23982 23991
refl 18646
law 23993
subst 23975 576 23939 23992 23994
subst 23938 23941 23928 23973 23995
subst 23937 18646 23928 23996 23994
refl 23930
law 23998
subst 23936 23928 18646 23997 23999
+ 23910 23921
s 24001
+ 23912 23924
s 24003
= 24004 193
= 1 23932
* 23931 1
* 19712 1
* 18584 1
+ 24008 24009
= 24007 24010
+ 2261 5
* 24012 1
* 2261 1
+ 24014 59
= 24013 24015
all 24016
spec 80 18037 2857
spec 24017 528 24018
spec 24011 23901 24019
refl 23929
law 24021
subst 24006 23929 24001 24020 24022
refl 24002
law 24024
subst 24005 24001 23929 24023 24025
addS 23910 23921
law 24027
subst 23927 24002 23930 24026 24028
subst 23927 23930 23906 24000 24029
+ 23912 193
= 23919 24031
= 1 23924
= 23924 1
* 168 4464
* 527 23900
* 24035 24036
* 534 23892
* 1 24038
= 24039 23917
* 298 23891
= 1 24041
= 24041 1
* 298 753
* 576 17805
= 24045 586
refl 24044
law 24047
subst 24046 753 527 2857 24048
+ 3948 2469
+ 3958 24050
+ 5 24051
= 1 24045
= 24045 1
+ 5 3958
* 22107 24055
* 21527 21969
= 24057 1
+ 24055 24050
+ 21969 1
+ 17 23288
= 24060 24061
spec 21300 3958 21301
spec 24062 24050 24063
* 51 24055
* 112 24055
+ 24065 24066
* 51 21969
* 127 21969
+ 24068 24069
= 24070 1
+ 24055 24066
+ 21969 24069
= 24073 24060
= 24069 1
+ 2469 3948
+ 1 2451
= 23260 24077
spec 15 2469 2857
spec 24078 3948 24079
* 112 3958
+ 148 24081
* 127 3947
+ 146 24083
= 24084 1
+ 2469 24081
+ 2451 24083
= 24087 23260
= 24083 1
* 5 363
* 17 2533
= 24091 70
refl 24090
law 24093
subst 24092 363 3947 4013 24094
* 2469 17
* 2451 1
* 17 3165
= 24097 24098
spec 3966 112 3967
spec 24099 17 24100
* 148 17
* 146 112
= 24103 3974
refl 24102
law 24105
subst 24104 148 2469 4000 24106
= 1 24103
* 146 1
* 127 70
= 24109 24110
spec 8049 5 8050
spec 24111 17 24112
subst 24108 24102 24081 24113 24106
subst 24089 24102 24096 24107 24114
subst 24089 24096 24090 24101 24115
subst 24089 24090 3948 24095 24116
refl 24086
law 24118
subst 24088 24081 3948 24117 24119
+ 1 24083
= 24084 24121
refl 24082
law 24123
subst 24122 148 2469 4000 24124
subst 24085 24086 24076 24120 24125
* 127 25
+ 146 3165
= 24127 24128
* 379 8
+ 2995 8058
= 24130 24131
all 24132
spec 74 112 2857
spec 24133 5 24134
spec 24129 3958 24135
subst 24075 24082 24076 24126 24136
subst 24075 24076 24050 24080 24137
refl 24072
law 24139
subst 24074 24066 24050 24138 24140
+ 1 24069
= 24070 24142
= 24068 1
* 51 3958
+ 734 24145
+ 13684 22700
= 24147 1
+ 5 24145
+ 17 22700
= 24150 25
spec 56 3958 2857
refl 24149
law 24153
subst 24151 24145 3958 24152 24154
+ 1 22700
= 24147 24156
refl 24146
law 24158
subst 24157 734 5 15053 24159
subst 24148 24149 24055 24155 24160
spec 22720 3958 22721
subst 24144 24146 24055 24161 24162
refl 24067
law 24164
subst 24143 24065 24055 24163 24165
subst 24071 24072 24059 24141 24166
spec 22815 24055 22816
subst 24058 24067 24059 24167 24168
subst 24058 24059 24052 24064 24169
* 22107 753
* 21527 17805
= 24172 22813
= 17805 1
* 23784 5
* 22107 17
= 24176 1
+ 734 69
+ 13684 363
= 24179 1
+ 5 69
+ 17 363
= 24182 25
refl 24181
law 24184
subst 24183 69 3958 3977 24185
= 24179 23597
refl 24178
law 24188
subst 24187 734 5 15053 24189
subst 24180 24181 24055 24186 24190
= 22794 22797
spec 13748 17 13749
spec 24192 5 24193
subst 24177 24178 24055 24191 24194
= 17805 4011
= 298 1
spec 19271 51 19272
= 1 22286
= 22286 1
= 22290 193
add0 17
law 24202
refl 23806
law 24204
subst 24201 11343 17 24203 24205
addS 17 0
law 24207
subst 24200 23806 168 24206 24208
refl 23802
law 24210
subst 24199 23802 168 24209 24211
subst 24197 23802 23784 24198 24212
refl 753
law 24214
subst 24196 168 23784 24213 24215
subst 24174 24175 24055 24195 24216
refl 24171
law 24218
subst 24173 753 24055 24217 24219
* 1 17805
= 24045 24221
subst 24222 298 22107 22303 24048
subst 24054 24171 24056 24220 24223
subst 24054 24056 24052 24170 24224
subst 24053 24044 24052 24225 24048
+ 5 2469
* 23784 24227
+ 17 2451
* 22107 24229
= 24230 1
+ 3958 3948
+ 24227 24232
+ 3947 8019
+ 24229 24234
= 24235 1
+ 2469 24232
+ 5 24237
+ 2451 24234
+ 17 24239
= 24240 25
= 24239 1
+ 3958 24076
+ 2451 8019
+ 3947 24244
= 24245 23288
refl 24243
law 24247
subst 24246 24076 24050 24080 24248
+ 2451 23288
+ 3947 23260
= 24250 24251
+ 5853 8
+ 5853 1
+ 5 24254
= 24253 24255
all 24256
spec 34 2469 2857
spec 24257 3958 24258
spec 24252 3948 24259
subst 24242 24243 24051 24249 24260
refl 24238
law 24262
subst 24241 24237 24051 24261 24263
+ 24229 1
+ 17 23260
= 24265 24266
spec 21300 2469 21301
spec 24267 24232 24268
subst 24236 24238 24052 24264 24269
* 51 24227
* 17 24227
+ 24271 24272
* 51 24229
* 112 24229
+ 24274 24275
= 24276 1
+ 24227 24272
+ 24229 24275
= 24279 24265
= 24275 1
+ 69 3955
+ 363 3956
= 24283 1
+ 3958 3955
+ 3947 3956
= 24286 23288
refl 24285
law 24288
subst 24287 3955 3948 3994 24289
+ 1 3956
= 24283 24291
refl 24282
law 24293
subst 24292 69 3958 3977 24294
subst 24284 24285 24232 24290 24295
* 112 25
+ 363 253
= 24297 24298
spec 22165 5 22166
spec 24299 2469 24300
subst 24281 24282 24232 24296 24301
refl 24278
law 24303
subst 24280 24272 24232 24302 24304
+ 1 24275
= 24276 24306
= 24274 1
+ 734 23378
* 51 2451
+ 13684 24310
= 24311 1
+ 5 23378
+ 17 24310
= 24314 25
spec 56 2469 2857
refl 24313
law 24317
subst 24315 23378 2469 24316 24318
+ 1 24310
= 24311 24320
refl 24309
law 24322
subst 24321 734 5 15053 24323
subst 24312 24313 24227 24319 24324
spec 22720 2469 22721
subst 24308 24309 24227 24325 24326
refl 24273
law 24328
subst 24307 24271 24227 24327 24329
subst 24277 24278 24233 24305 24330
spec 24192 24227 24193
subst 24231 24273 24233 24331 24332
subst 24231 24233 24052 24270 24333
* 23784 4464
* 22107 23891
= 24336 22794
= 23891 1
* 22107 5
* 21527 17
= 24340 1
+ 734 148
+ 13684 146
= 24343 1
+ 5 148
+ 17 146
= 24346 25
refl 24345
law 24348
subst 24347 148 2469 4000 24349
+ 1 146
= 24343 24351
refl 24342
law 24353
subst 24352 734 5 15053 24354
subst 24344 24345 24227 24350 24355
spec 22815 5 22816
subst 24341 24342 24227 24356 24357
= 23891 4011
refl 4464
law 24360
subst 24359 298 22107 22303 24361
subst 24338 24339 24227 24358 24362
refl 24335
law 24364
subst 24337 4464 24227 24363 24365
* 1 23891
= 24041 24367
refl 24035
law 24369
subst 24368 168 23784 24213 24370
subst 24043 24335 24228 24366 24371
subst 24043 24228 24052 24334 24372
subst 24043 24052 24044 24226 24373
subst 24043 24044 18036 24049 24374
subst 24042 24035 18036 24375 24370
* 19711 1
= 24377 23917
= 1 24038
= 24038 1
* 527 298
* 24381 18036
* 534 576
* 24383 19711
* 1 19711
= 24384 24385
spec 12232 298 12233
refl 24382
law 24388
subst 24386 24381 18036 24387 24389
= 1 24384
* 24383 1
* 534 586
= 24392 24393
spec 12259 298 12260
spec 24394 18036 24395
subst 24391 24382 24036 24396 24389
subst 24380 24382 23867 24390 24397
refl 24036
law 24399
subst 24379 24036 23867 24398 24400
refl 23868
law 24402
subst 24378 23867 24036 24401 24403
subst 24040 18036 24035 24376 24404
* 23891 1
* 18584 24406
* 24041 11679
= 24407 24408
* 18630 59
* 583 15263
= 24410 24411
all 24412
* 13659 59
* 1376 70
= 24414 24415
all 24416
all 24417
spec 369 168 2857
spec 24418 527 24419
spec 24413 4464 24420
spec 24409 23900 24421
subst 24034 24037 23868 24405 24422
refl 23921
law 24424
subst 24033 23921 23868 24423 24425
refl 23915
law 24427
subst 24032 23868 23921 24426 24428
subst 23920 23923 23906 24030 24429
+ 23912 1
= 23913 24431
refl 23911
law 24433
subst 24432 23866 23869 2857 24434
subst 23914 23915 23906 24430 24435
+ 23893 1
* 19712 24437
+ 23912 24008
= 24438 24439
* 2261 8
+ 23882 24014
= 24441 24442
all 24443
spec 74 18037 2857
spec 24444 23901 24445
spec 24440 1 24446
subst 23909 23911 23906 24436 24447
mp 23907 23908 24448
intro 24449
mp 23899 23903 24450
intro 24451
mp 23890 2857 24452
intro 24453
gen 24454
mp 23872 23881 24455
intro 24456
dne 24457
mp 23865 2857 24458
intro 24459
gen 24460
mp 23767 23856 24461
intro 24462
dne 24463
mp 23764 2857 24464
intro 24465
gen 24466
mp 393 2857 24467
intro 24468
dne 24469
intro 24470
intro 24471
intro 24472
intro 24473
gen 24474
gen 24475
gen 24476
gen 24477
mp 416 23754 24478
intro 24479
* 2533 69
= 24481 1
* 112 83
* 112 69
* 127 24484
= 24485 1
* 112 14952
* 146 148
= 1 24488
spec 24111 70 24112
refl 365
law 24491
subst 24489 365 24487 24490 24492
= 24485 3165
= 24484 1
= 1 3995
= 3995 1
= 3995 70
refl 14952
law 24499
subst 24498 70 4011 8106 24500
subst 24497 23700 23569 23718 24501
subst 24496 14952 23569 24502 24500
* 17 64
= 24081 1
* 1 69
= 24090 59
refl 24506
law 24508
subst 24507 69 3958 3977 24509
* 4011 5
spec 8099 5 8100
* 70 5
= 24102 4011
refl 24513
law 24515
subst 24514 70 4011 8106 24516
= 1 24102
spec 3965 5 8111
subst 24518 24513 24504 24519 24516
subst 24505 24513 24511 24517 24520
subst 24505 24511 24506 24512 24521
subst 24505 24506 23569 24510 24522
= 24484 253
refl 83
law 24525
subst 24524 59 64 14998 24526
subst 24495 24504 23569 24523 24527
subst 24495 23569 14952 24503 24528
refl 24483
law 24530
subst 24494 83 14952 24529 24531
subst 24486 24487 365 24493 24532
spec 8045 59 8051
subst 24482 24483 365 24533 24534
gen 24535
gen 24536
gen 24537
gen 24538
mp 370 24480 24539
intro 24540
spec 352 1 2857
mp 244 24542 2857
* 17 23226
s 24544
= 1403 24545
imp 24546 89
all 24547
imp 24548 89
s 59
* 6 24550
= 24551 356
spec 24547 24550 2857
s 64
* 193 24554
* 1 1
* 1 24556
s 24557
= 24555 24558
subst 5347 5 193 2857 5474
* 6 5
s 24561
* 18272 24562
= 24563 1
+ 24556 24557
+ 24556 24565
+ 24556 24566
+ 1 24567
+ 1 24568
+ 1 24569
+ 51 24570
+ 51 24571
* 193 193
* 193 24573
s 24574
* 6 6
* 6 24576
s 24577
= 1 24578
= 24578 1
+ 24571 51
+ 354 355
+ 354 24582
+ 354 24583
+ 5 24584
+ 5 24585
+ 5 24586
+ 51 24587
+ 24588 51
= 24589 1
+ 24570 51
+ 51 24591
+ 24587 51
+ 51 24593
= 24594 231
= 24593 1
+ 51 24569
+ 1 24597
spec 22750 24569 22752
+ 24569 51
+ 1 24600
+ 24586 51
+ 5 24602
= 24603 8
= 24602 1
+ 51 24568
+ 1 24606
spec 22750 24568 22752
+ 24568 51
+ 1 24609
+ 24585 51
+ 5 24611
= 24612 8
= 24611 1
+ 51 24567
+ 1 24615
spec 22750 24567 22752
+ 24567 51
+ 1 24618
+ 24584 51
+ 5 24620
= 24621 8
= 24620 1
+ 51 24566
+ 24556 24624
+ 354 231
+ 354 1
+ 51 24627
= 24626 24628
+ 23226 8
+ 23226 1
+ 5 24631
= 24630 24632
all 24633
spec 34 24556 2857
spec 24634 51 24635
spec 24629 24566 24636
+ 24566 51
+ 24556 24638
+ 24583 51
+ 354 24640
= 24641 24627
= 24640 1
+ 51 24565
+ 24556 24644
spec 24629 24565 24636
+ 24565 51
+ 24556 24647
+ 24582 51
+ 354 24649
= 24650 24627
= 24649 1
+ 51 24557
+ 24556 24653
spec 24629 24557 24636
+ 24557 51
+ 24556 24656
+ 355 51
+ 354 24658
= 24659 24627
+ 355 1
+ 1 355
= 24661 24662
spec 15 24557 2857
spec 24663 51 24664
refl 24657
law 24666
subst 24660 24656 24653 24665 24667
+ 24582 1
+ 354 24661
= 24669 24670
+ 23226 5
+ 24672 1
= 24673 24630
all 24674
spec 23 24556 2857
spec 24675 24557 24676
spec 24671 51 24677
subst 24652 24657 24654 24668 24678
subst 24652 24654 24644 24655 24679
refl 24648
law 24681
subst 24651 24647 24644 24680 24682
+ 24583 1
+ 354 24669
= 24684 24685
spec 24675 24565 24676
spec 24686 51 24687
subst 24643 24648 24645 24683 24688
subst 24643 24645 24624 24646 24689
refl 24639
law 24691
subst 24642 24638 24624 24690 24692
+ 24584 1
+ 354 24684
= 24694 24695
spec 24675 24566 24676
spec 24696 51 24697
subst 24623 24639 24625 24693 24698
subst 24623 24625 24615 24637 24699
refl 24619
law 24701
subst 24622 24618 24615 24700 24702
+ 24585 1
+ 5 24694
= 24704 24705
spec 22 24567 21341
spec 24706 51 24707
subst 24614 24619 24616 24703 24708
subst 24614 24616 24606 24617 24709
refl 24610
law 24711
subst 24613 24609 24606 24710 24712
+ 24586 1
+ 5 24704
= 24714 24715
spec 22 24568 21341
spec 24716 51 24717
subst 24605 24610 24607 24713 24718
subst 24605 24607 24597 24608 24719
refl 24601
law 24721
subst 24604 24600 24597 24720 24722
+ 24587 1
+ 5 24714
= 24724 24725
spec 22 24569 21341
spec 24726 51 24727
subst 24596 24601 24598 24723 24728
subst 24596 24598 24571 24599 24729
refl 24592
law 24731
subst 24595 24591 24571 24730 24732
+ 24588 1
+ 51 24724
= 24734 24735
spec 13413 24570 13414
spec 24736 51 24737
subst 24590 24592 24572 24733 24738
s 24571
= 1 24589
+ 24571 0
s 24742
+ 24588 0
s 24744
= 24745 193
add0 24571
law 24747
refl 24743
law 24749
subst 24746 24742 24571 24748 24750
addS 24571 0
law 24752
subst 24590 24743 24740 24751 24753
refl 24581
law 24755
subst 24741 24581 24740 24754 24756
= 24578 193
= 24577 1
+ 1 24556
+ 1 24760
+ 51 24761
* 231 24762
+ 5 354
+ 5 24764
+ 51 24765
* 13409 24766
= 24767 1
+ 1 24566
+ 24762 24769
+ 5 24583
+ 24766 24771
= 24772 1
+ 24761 24769
+ 51 24774
+ 24765 24771
+ 51 24776
= 24777 231
= 24776 1
+ 24760 24769
+ 1 24780
+ 24764 24771
+ 5 24782
= 24783 8
= 24782 1
+ 24556 24769
+ 1 24786
+ 354 24771
+ 5 24788
= 24789 8
+ 354 8
+ 5 24627
= 24791 24792
spec 24634 1 24635
spec 24793 24566 24794
refl 24787
law 24796
subst 24790 24786 24568 24795 24797
+ 24764 1
= 24799 24792
spec 22 24556 21341
spec 24800 24769 24801
subst 24785 24787 24569 24798 24802
refl 24781
law 24804
subst 24784 24780 24569 24803 24805
+ 24765 1
+ 5 24799
= 24807 24808
spec 22 24760 21341
spec 24809 24769 24810
subst 24779 24781 24570 24806 24811
refl 24775
law 24813
subst 24778 24774 24570 24812 24814
+ 24766 1
+ 51 24807
= 24816 24817
spec 13413 24761 13414
spec 24818 24769 24819
subst 24773 24775 24571 24815 24820
* 51 24762
* 1 24762
+ 24822 24823
* 51 24766
* 5 24766
+ 24825 24826
= 24827 1
+ 24762 24823
+ 24766 24826
= 24830 24816
= 24826 1
* 1 24761
+ 52 24833
* 5 24765
+ 11605 24835
= 24836 1
+ 1 24833
+ 5 24835
= 24839 8
= 24835 1
* 1 24760
+ 24556 24842
* 5 24764
+ 354 24844
= 24845 24627
* 5 8
+ 354 59
= 24847 24848
spec 73 1 21440
spec 24849 24556 24850
refl 24843
law 24852
subst 24846 24842 24565 24851 24853
spec 24849 24760 24850
subst 24841 24843 24566 24854 24855
refl 24838
law 24857
subst 24840 24833 24566 24856 24858
+ 1 24835
= 24836 24860
refl 24834
law 24862
subst 24861 52 1 11608 24863
subst 24837 24838 24769 24859 24864
spec 21454 24761 21455
subst 24832 24834 24769 24865 24866
refl 24829
law 24868
subst 24831 24823 24769 24867 24869
+ 1 24826
= 24827 24871
= 24825 1
* 51 24761
+ 5053 24874
* 51 24765
+ 5053 24876
= 24877 1
+ 51 24874
+ 51 24876
= 24880 231
= 24876 1
* 51 24760
+ 55 24883
* 51 24764
+ 734 24885
= 24886 1
+ 1 24883
+ 5 24885
= 24889 8
= 24885 1
* 51 24556
+ 55 24892
* 51 354
+ 734 24894
= 24895 1
+ 1 24892
+ 5 24894
= 24898 8
spec 56 24556 2857
refl 24897
law 24901
subst 24899 24892 24556 24900 24902
+ 1 24894
= 24895 24904
refl 24893
law 24906
subst 24905 55 1 15427 24907
subst 24896 24897 24760 24903 24908
spec 14887 1 14888
spec 14886 24556 24910
subst 24891 24893 24760 24909 24911
refl 24888
law 24913
subst 24890 24883 24760 24912 24914
+ 1 24885
= 24886 24916
refl 24884
law 24918
subst 24917 55 1 15427 24919
subst 24887 24888 24761 24915 24920
spec 14886 24760 24910
subst 24882 24884 24761 24921 24922
refl 24879
law 24924
subst 24881 24874 24761 24923 24925
+ 1 24876
= 24877 24927
refl 24875
law 24929
subst 24928 5053 51 5217 24930
subst 24878 24879 24762 24926 24931
spec 23396 24761 23397
subst 24873 24875 24762 24932 24933
refl 24824
law 24935
subst 24872 24822 24762 24934 24936
subst 24828 24829 24770 24870 24937
spec 13748 1 13749
spec 13747 24762 24939
subst 24768 24824 24770 24938 24940
subst 24768 24770 24571 24821 24941
* 231 24573
* 13409 24576
= 24944 13745
= 24576 1
* 231 231
* 13409 13409
= 24948 1
+ 231 24760
spec 13412 24760 23824
* 1 231
+ 23394 24952
* 51 13409
* 5 13409
+ 24954 24955
= 24956 1
+ 231 24952
+ 13409 24955
= 24959 13410
= 24955 1
+ 52 24556
+ 11605 354
+ 1 354
= 24963 24964
refl 24962
law 24966
subst 24965 52 1 11608 24967
spec 21454 1 21455
subst 24961 24962 24760 24968 24969
refl 24958
law 24971
subst 24960 24952 24760 24970 24972
+ 1 24955
= 24956 24974
= 24954 1
+ 5053 734
= 24977 1
+ 51 55
+ 51 734
= 24980 231
refl 24979
law 24982
subst 24981 55 1 15427 24983
+ 1 734
= 24977 24985
refl 23395
law 24987
subst 24986 5053 51 5217 24988
subst 24978 24979 231 24984 24989
spec 23396 1 23397
subst 24976 23395 231 24990 24991
refl 24953
law 24993
subst 24975 23394 231 24992 24994
subst 24957 24958 24950 24973 24995
spec 13747 231 24939
subst 24949 24953 24950 24996 24997
subst 24949 24950 24762 24951 24998
* 231 193
* 13409 6
= 25001 13745
refl 25000
law 25003
subst 25002 193 231 23845 25004
* 1 6
= 24576 25006
refl 24573
law 25008
subst 25007 193 231 23845 25009
subst 24946 25000 24947 25005 25010
subst 24946 24947 24762 24999 25011
refl 24943
law 25013
subst 24945 24573 24762 25012 25014
* 1 24576
= 24577 25016
refl 24574
law 25018
subst 25017 193 231 23845 25019
subst 24759 24943 24763 25015 25020
subst 24759 24763 24571 24942 25021
refl 24575
law 25023
subst 24758 24574 24571 25022 25024
subst 24580 24740 24581 24757 25025
subst 24580 24581 24572 24739 25026
subst 24579 24575 24572 25027 25024
+ 51 231
+ 51 24760
* 25029 25030
+ 51 13409
+ 51 24764
* 25032 25033
= 25034 1
+ 1 24769
+ 51 25036
+ 25030 25037
+ 5 24771
+ 51 25039
+ 25033 25040
= 25041 1
+ 24760 25037
+ 51 25043
+ 24764 25040
+ 51 25045
= 25046 231
= 25045 1
+ 24556 25037
+ 1 25049
+ 354 25040
+ 5 25051
= 25052 8
= 25051 1
+ 24556 25036
+ 51 25055
+ 354 25039
+ 51 25057
= 25058 231
= 25057 1
spec 24793 24769 24794
subst 25060 24787 24569 24798 25061
refl 25056
law 25063
subst 25059 25055 24569 25062 25064
spec 24629 25036 24636
subst 25054 25056 24597 25065 25066
refl 25050
law 25068
subst 25053 25049 24597 25067 25069
spec 24800 25037 24801
subst 25048 25050 24598 25070 25071
subst 25048 24598 24571 24599 25072
refl 25044
law 25074
subst 25047 25043 24571 25073 25075
+ 25033 1
+ 51 24799
= 25077 25078
spec 13413 24760 13414
spec 25079 25037 25080
subst 25042 25044 24572 25076 25081
* 51 25030
* 231 25030
+ 25083 25084
* 51 25033
* 13409 25033
+ 25086 25087
= 25088 1
+ 25030 25084
+ 25033 25087
= 25091 25077
= 25087 1
+ 1 24565
+ 25030 25094
+ 5 24582
+ 25033 25096
= 25097 1
+ 24760 25094
+ 51 25099
+ 24764 25096
+ 51 25101
= 25102 231
= 25101 1
+ 24556 25094
+ 1 25105
+ 354 25096
+ 5 25107
= 25108 8
spec 24793 24565 24794
refl 25106
law 25111
subst 25109 25105 24769 25110 25112
spec 24800 25094 24801
subst 25104 25106 25036 25113 25114
refl 25100
law 25116
subst 25103 25099 25036 25115 25117
spec 25079 25094 25080
subst 25098 25100 25037 25118 25119
* 1 25030
+ 25083 25121
* 5 25033
+ 25086 25123
= 25124 1
+ 25030 25121
+ 25033 25123
= 25127 25077
= 25123 1
+ 52 24842
+ 11605 24844
= 25131 1
+ 1 24842
+ 5 24844
= 25134 8
refl 25133
law 25136
subst 25135 24842 24565 24851 25137
+ 1 24844
= 25131 25139
refl 25130
law 25141
subst 25140 52 1 11608 25142
subst 25132 25133 25094 25138 25143
spec 21454 24760 21455
subst 25129 25130 25094 25144 25145
refl 25126
law 25147
subst 25128 25121 25094 25146 25148
+ 1 25123
= 25124 25150
= 25086 1
+ 5053 24883
+ 5053 24885
= 25154 1
+ 51 24883
+ 51 24885
= 25157 231
refl 25156
law 25159
subst 25158 24883 24760 24912 25160
= 25154 24916
refl 25153
law 25163
subst 25162 5053 51 5217 25164
subst 25155 25156 25030 25161 25165
spec 23396 24760 23397
subst 25152 25153 25030 25166 25167
refl 25122
law 25169
subst 25151 25083 25030 25168 25170
subst 25125 25126 25095 25149 25171
spec 13747 25030 24939
subst 25093 25122 25095 25172 25173
subst 25093 25095 25037 25120 25174
refl 25090
law 25176
subst 25092 25084 25037 25175 25177
+ 1 25087
= 25088 25179
refl 25085
law 25181
subst 25180 25083 25030 25168 25182
subst 25089 25090 25038 25178 25183
* 25032 1
+ 55 13745
= 25185 25186
spec 13748 231 13749
spec 25187 25030 25188
subst 25035 25085 25038 25184 25189
subst 25035 25038 24572 25082 25190
* 193 1
s 25192
* 25029 25193
* 25032 24562
= 25195 25185
= 24562 1
+ 24760 51
+ 24764 51
= 25199 1
+ 51 24556
+ 1 25201
spec 22750 24556 22752
+ 24556 51
+ 1 25204
+ 354 51
+ 5 25206
= 25207 8
= 24627 24964
spec 15 24556 2857
spec 25209 51 25210
refl 25205
law 25212
subst 25208 25204 25201 25211 25213
spec 24800 51 24801
subst 25200 25205 25202 25214 25215
subst 25200 25202 25030 25203 25216
s 24760
= 1 25199
+ 24760 0
s 25220
+ 24764 0
s 25222
= 25223 193
add0 24760
law 25225
refl 25221
law 25227
subst 25224 25220 24760 25226 25228
addS 24760 0
law 25230
subst 25200 25221 25218 25229 25231
refl 25198
law 25233
subst 25219 25198 25218 25232 25234
= 24562 193
= 24561 1
* 231 1
* 13409 5
= 25239 1
+ 55 24556
+ 734 354
= 25242 24964
refl 25241
law 25244
subst 25243 55 1 15427 25245
spec 13747 1 24939
subst 25240 25241 24760 25246 25247
= 24561 64
refl 25192
law 25250
subst 25249 193 231 23845 25251
subst 25237 25238 24760 25248 25252
refl 25193
law 25254
subst 25236 25192 24760 25253 25255
subst 25197 25218 25198 25235 25256
subst 25197 25198 25030 25217 25257
refl 25194
law 25259
subst 25196 25193 25030 25258 25260
* 1 24562
= 24563 25262
s 193
= 18272 1
+ 231 51
+ 13409 51
= 25267 1
+ 51 18925
+ 51 23800
= 25270 231
refl 25269
law 25272
subst 25271 18925 231 23829 25273
spec 13412 51 23824
subst 25268 25269 25029 25274 25275
s 231
= 1 25267
+ 231 0
s 25279
+ 13409 0
s 25281
= 25282 193
add0 231
law 25284
refl 25280
law 25286
subst 25283 25279 231 25285 25287
addS 231 0
law 25289
subst 25268 25280 25277 25288 25290
refl 25266
law 25292
subst 25278 25266 25277 25291 25293
= 18272 193
refl 25264
law 25296
subst 25295 193 231 23845 25297
subst 25265 25277 25266 25294 25298
subst 25265 25266 25029 25276 25299
* 25264 25193
refl 25301
law 25302
subst 25263 25264 25029 25300 25303
subst 24564 25194 25031 25261 25304
subst 24564 25031 24572 25191 25305
subst 24564 24572 24575 25028 25306
subst 24559 193 5 24560 25307
mp 24552 24553 25308
intro 25309
mp 24549 2857 25310
intro 25311
gen 25312
mp 196 24543 25313
intro 25314
dne 25315
intro 25316
gen 25317
mp 362 24541 25318
intro 25319
spec 4048 1 4049
mp 244 25321 2857
mp 4046 25322 9312
intro 25323
mp 192 9324 25324
intro 25325
gen 25326
mp 353 25320 25327
intro 25328
imp 331 89
all 25330
= 20062 17
imp 25332 89
all 25333
imp 25334 89
imp 25335 89
imp 631 25336
imp 25337 89
imp 25338 89
all 25339
imp 25340 89
* 193 5
spec 315 25342 2857
spec 25341 17 25343
imp 639 89
all 25345
imp 25346 89
spec 25345 1 2857
imp 20069 639
* 396 1
+ 25350 5
= 25351 527
imp 25352 89
all 25353
imp 25354 89
imp 25355 89
imp 17770 25356
imp 25357 89
imp 25358 17779
all 25359
= 324 534
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
imp 322 25365
imp 25366 89
= 534 333
imp 25368 89
all 25369
imp 25370 89
imp 25371 89
imp 322 25372
imp 25373 89
imp 25367 25374
all 25375
all 25376
spec 344 112 2857
spec 25377 17 25378
spec 25360 5 25379
spec 25349 1 25380
mp 331 25381 2857
mp 340 25348 25382
intro 25383
mp 25347 2857 25384
intro 25385
gen 25386
mp 25331 25344 25387
intro 25388
dne 25389
gen 25390
gen 25391
gen 25392
mp 351 25329 25393
intro 25394
mp 330 2857 20208
intro 25396
dne 25397
mp 322 2857 25398
mp 328 2857 2857
intro 25400
intro 25401
mp 330 2857 25402
intro 25403
dne 25404
spec 479 1 2857
= 1 20221
subst 25407 324 127 2857 20229
subst 2829 324 333 20230 25408
mp 334 25406 25409
intro 25410
mp 481 2857 25411
intro 25412
gen 25413
mp 327 25405 25414
intro 25415
dne 25416
mp 337 25399 25417
intro 25418
intro 25419
gen 25420
gen 25421
gen 25422
gen 25423
mp 345 25395 25424
intro 25425
= 304 168
imp 25427 89
all 25428
imp 25429 89
imp 25430 89
imp 302 25431
imp 25432 89
imp 25433 89
all 25434
imp 25435 89
imp 314 25436
all 25437
= 7 168
imp 25439 89
all 25440
imp 25441 89
+ 1403 5
= 25443 0
imp 25444 89
all 25445
imp 25446 89
imp 25447 89
imp 25442 25448
imp 25449 89
imp 25450 89
all 25451
imp 25452 89
ind 314
+ 58 0
= 25455 0
imp 25456 89
all 25457
imp 25458 89
imp 25459 89
imp 235 25460
imp 25461 89
spec 25451 0 2857
mp 235 2857 23769
* 193 0
+ 25465 0
= 25466 0
spec 25457 0 2857
* 6 0
+ 25469 0
= 25470 1
mul0 193
law 25472
add0 25465
law 25474
subst 25471 25465 0 25473 25475
mp 25467 25468 25476
intro 25477
mp 25459 25464 25478
intro 25479
mp 25462 25463 25480
intro 25481
mp 25453 25454 25482
+ 586 5
= 25484 298
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
imp 11135 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
mp 308 2857 2857
intro 25495
intro 25496
mp 310 2857 25497
intro 25498
dne 25499
+ 12535 5
= 25501 576
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
imp 22990 25506
imp 25507 89
imp 25508 89
all 25509
imp 25510 89
= 6 298
imp 25512 89
= 10131 576
imp 25514 89
all 25515
imp 25516 89
+ 586 168
= 25518 298
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
imp 25517 25523
imp 25524 89
spec 25509 6 2857
imp 23799 89
imp 25527 10201
imp 4592 25528
spec 210 6 2857
spec 25529 298 25530
mp 19473 25531 2857
mp 25513 25532 2857
mp 25517 2857 25533
+ 303 6
= 25535 168
spec 25520 1 2857
+ 583 168
= 25538 1
s 304
s 20251
= 25541 193
refl 25540
law 25543
subst 25542 304 17 2857 25544
addS 303 5
law 25546
subst 25539 25540 168 25545 25547
mp 25536 25537 25548
intro 25549
mp 25522 25534 25550
intro 25551
mp 25525 25526 25552
intro 25553
mp 25511 2857 25554
intro 25555
+ 586 0
= 25557 298
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
imp 4384 25562
imp 25563 89
spec 25509 0 2857
spec 235 112 2857
mp 4384 2857 25566
* 298 193
+ 25568 0
= 25569 168
spec 25559 193 2857
+ 20646 0
= 25572 1
+ 303 298
= 20491 1
+ 64 1
+ 64 168
= 25576 25577
= 1 576
= 1 168
refl 6
law 25581
subst 25580 6 298 2857 25582
refl 298
law 25584
subst 25579 298 6 25583 25585
+ 58 6
refl 25587
law 25588
subst 25578 6 298 25586 25589
subst 25575 25535 168 25548 25590
mulS 298 1
law 25592
add0 25568
law 25594
subst 25573 25568 25574 25593 25595
subst 25573 25574 168 25591 25596
mp 25570 25571 25597
intro 25598
mp 25561 25567 25599
intro 25600
mp 25564 25565 25601
intro 25602
mp 25511 2857 25603
intro 25604
mp 25513 25556 25605
intro 25606
dne 25607
mp 25511 2857 25608
intro 25609
gen 25610
mp 307 25500 25611
intro 25612
dne 25613
intro 25614
mp 310 2857 20382
intro 25616
dne 25617
mp 302 25615 25618
mp 25494 2857 25619
intro 25620
gen 25621
mp 313 2857 25622
intro 25623
dne 25624
intro 25625
gen 25626
mp 25438 25483 25627
gen 25628
mp 316 25426 25629
intro 25630
imp 10206 283
imp 244 25632
all 25633
imp 25634 287
imp 25635 89
imp 25636 89
imp 244 25637
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
imp 295 25642
all 25643
imp 9251 283
imp 244 25645
all 25646
imp 25647 200
imp 25648 89
imp 25649 89
imp 244 25650
imp 25651 89
imp 25652 89
all 25653
imp 25654 89
ind 295
= 59 168
imp 25657 89
all 25658
imp 25659 89
imp 9251 25660
imp 244 25661
all 25662
imp 102 89
imp 25663 25664
imp 25665 89
imp 25666 89
imp 235 25667
imp 25668 89
spec 25653 193 2857
= 231 0
imp 25671 89
all 25672
imp 25673 89
spec 181 0 2857
spec 4059 1 4060
spec 4058 0 25676
mp 244 25677 2857
mp 9251 25678 2857
mp 25674 25675 25679
intro 25680
dne 25681
intro 25682
intro 25683
gen 25684
mp 25663 2857 25685
mp 102 25686 20044
intro 25687
mp 25666 25464 25688
intro 25689
mp 25669 25670 25690
intro 25691
mp 25655 25656 25692
= 8 576
imp 25694 89
all 25695
imp 25696 89
imp 25697 283
imp 244 25698
all 25699
imp 650 89
imp 25700 25701
imp 25702 89
imp 25703 89
imp 244 25704
imp 25705 89
imp 25706 89
all 25707
imp 25708 89
* 5 168
= 231 25710
imp 25711 89
all 25712
imp 25713 89
* 17 298
= 59 25715
imp 25716 89
all 25717
imp 25718 89
imp 10206 25719
imp 244 25720
all 25721
= 113 25710
imp 25723 89
all 25724
imp 25725 89
imp 25726 89
imp 25722 25727
imp 25728 89
imp 25729 89
imp 25714 25730
imp 25731 89
spec 25707 25006 2857
spec 251 1 2857
spec 250 6 25734
mp 244 25735 2857
spec 235 5 2857
mp 4054 25736 25737
mp 25714 2857 25738
imp 25580 89
= 70 112
imp 25741 89
all 25742
imp 25743 89
= 70 148
imp 25745 89
all 25746
imp 25747 89
imp 25744 25748
spec 264 1 2857
spec 263 5 25750
spec 25749 168 25751
imp 378 431
imp 244 25753
spec 25754 1 2857
mp 244 25755 2857
spec 266 17 23108
spec 209 168 20734
mp 10206 25758 2857
mp 25740 25759 2857
mp 302 25757 25760
mp 279 25756 25761
mp 283 25752 25762
mp 25719 2857 25763
intro 25764
= 64 25710
spec 25717 5 2857
= 4011 25715
subst 4341 1 168 2857 4350
* 1 298
= 303 25770
spec 66 168 2857
spec 25771 5 25772
subst 25768 168 1 25769 25773
mp 25766 25767 25774
intro 25775
mp 25719 2857 25776
intro 25777
mp 25740 25765 25778
intro 25779
dne 25780
intro 25781
intro 25782
gen 25783
mp 25722 2857 25784
= 8 25710
imp 25786 89
all 25787
imp 25788 89
spec 19263 1 19264
spec 20888 25006 25790
mp 121 25791 2857
spec 274 1 2857
spec 273 6 25793
mp 4054 25794 25737
mp 25789 25792 25795
mp 25726 25785 25796
intro 25797
mp 25729 25739 25798
intro 25799
mp 25732 25733 25800
intro 25801
intro 25802
mp 121 2857 2857
intro 25804
intro 25805
mp 288 2857 25806
intro 25807
dne 25808
mp 121 25803 25809
intro 25810
mp 286 2857 2857
intro 25812
intro 25813
mp 288 2857 25814
intro 25815
dne 25816
mp 286 25811 25817
intro 25818
mp 289 2857 2857
intro 25820
intro 25821
mp 291 2857 25822
intro 25823
dne 25824
mp 289 25819 25825
intro 25826
mp 291 2857 19434
intro 25828
dne 25829
mp 244 25827 25830
intro 25831
mp 292 25832 2857
mp 25709 2857 25833
intro 25834
gen 25835
mp 294 2857 25836
intro 25837
dne 25838
intro 25839
gen 25840
mp 25644 25693 25841
gen 25842
mp 297 25631 25843
intro 25844
+ 21394 1
= 25846 69
imp 25847 89
all 25848
imp 25849 89
= 25 21394
imp 25851 89
all 25852
imp 25853 89
= 113 22152
imp 25855 89
all 25856
imp 25857 89
+ 22152 1
= 25859 5
imp 25860 89
all 25861
imp 25862 89
imp 25863 121
imp 25858 25864
spec 20889 11605 20890
spec 25865 59 25866
= 5 11605
spec 20741 11605 20742
= 1 21394
refl 11605
law 25871
subst 25870 11605 5 21412 25872
mp 25868 25869 25873
mp 25854 25867 25874
= 25859 148
imp 25876 89
all 25877
imp 25878 89
imp 244 25879
imp 10879 25880
= 147 2543
imp 25882 89
all 25883
imp 25884 89
imp 108 25885
imp 10935 25886
all 25887
+ 11699 1
= 25889 148
imp 25890 89
all 25891
imp 25892 89
imp 108 25893
imp 4431 25894
all 25895
all 25896
spec 157 5 2857
spec 25897 5 25898
spec 25888 51 25899
spec 25881 1 25900
mp 11313 25901 19467
mp 244 25902 2857
mp 25850 25875 25903
intro 25904
gen 25905
gen 25906
mp 275 25845 25907
intro 25908
+ 23802 1
= 25910 23800
imp 25911 89
all 25912
imp 25913 89
= 13820 18
imp 25915 89
all 25916
imp 25917 89
imp 25918 20886
all 25919
spec 166 5 2857
spec 25920 1 25921
spec 164 51 25922
= 169 23800
imp 25924 89
all 25925
imp 25926 89
= 25910 168
imp 25928 89
all 25929
imp 25930 89
+ 22286 1
= 25932 298
imp 25933 89
all 25934
imp 25935 89
= 25932 5
imp 25937 89
all 25938
imp 25939 89
imp 4592 25940
imp 25936 25941
+ 21548 1
= 25943 17
imp 25944 89
all 25945
imp 25946 89
= 25943 5
imp 25948 89
all 25949
imp 25950 89
imp 108 25951
imp 25947 25952
all 25953
spec 125 23800 2857
spec 25954 6 25955
spec 25942 18925 25956
= 23800 6
imp 23804 25940
spec 110 23800 2857
spec 25959 6 25960
subst 25580 6 13409 23817 25582
subst 23804 13409 6 25962 23801
mp 25958 25961 25963
mp 25931 25957 25964
= 7 23800
imp 25966 89
all 25967
imp 25968 89
imp 186 4592
imp 4447 25970
spec 16833 193 16834
spec 25971 18925 25972
mp 173 25973 2857
= 193 18925
imp 23827 186
spec 110 193 2857
spec 25976 18925 25977
subst 23830 18925 231 23829 23843
subst 23827 231 18925 25979 23845
mp 25975 25978 25980
mp 25969 25974 25981
mp 25927 25965 25982
mp 25914 25923 25983
intro 25984
gen 25985
gen 25986
mp 268 25909 25987
intro 25988
= 3165 363
imp 25990 89
all 25991
imp 25992 89
* 112 64
= 25994 69
spec 25991 64 2857
* 127 3958
= 25997 1
* 253 5
* 2543 17
= 26000 4011
refl 25999
law 26002
subst 26001 253 17 2857 26003
= 1 26000
spec 8049 1 8050
spec 3987 5 26006
subst 26005 25999 25994 26007 26003
subst 25998 25999 69 26004 26008
mp 25995 25996 26009
intro 26010
mp 25993 2857 26011
intro 26012
gen 26013
mp 256 2857 26014
intro 26015
dne 26016
intro 26017
gen 26018
gen 26019
gen 26020
mp 265 25989 26021
intro 26022
+ 5053 1
= 26024 69
imp 26025 89
all 26026
imp 26027 89
= 231 5053
imp 26029 89
all 26030
imp 26031 89
= 26024 5
imp 26033 89
all 26034
imp 26035 89
imp 26036 244
imp 26032 26037
spec 4059 5053 4060
spec 26038 59 26039
= 51 5053
= 51 1
imp 26042 244
spec 110 51 2857
spec 26043 5053 26044
= 1 5053
subst 26046 5053 51 5217 5477
mp 26041 26045 26047
mp 26032 26040 26048
= 26024 148
imp 26050 89
all 26051
imp 26052 89
imp 244 26053
imp 508 26054
= 20946 2543
imp 26056 89
all 26057
imp 26058 89
imp 108 26059
imp 374 26060
all 26061
spec 20961 5 20962
spec 26062 51 26063
spec 26055 1 26064
mp 240 26065 2857
mp 244 26066 2857
mp 26028 26049 26067
intro 26068
intro 26069
gen 26070
gen 26071
mp 252 26023 26072
intro 26073
gen 4067
mp 236 26074 26075
intro 26076
imp 117 89
= 221 220
* 112 193
= 220 26080
imp 26081 10246
imp 1770 26082
= 26080 221
imp 26084 2549
imp 20886 26085
all 26086
spec 226 5 2857
spec 26087 17 26088
spec 26083 1 26089
imp 25701 378
spec 206 17 2857
spec 26091 5 26092
mp 26078 26093 2857
mp 390 26090 26094
* 112 6
= 1 26096
refl 220
law 26098
subst 26097 220 221 2857 26099
mp 26079 26095 26100
subst 5347 5 17 26101 5474
mp 37 2857 26102
intro 26103
= 26080 220
imp 26105 4155
imp 132 26106
* 127 193
= 26108 221
= 127 5
imp 26109 26110
imp 19260 26111
all 26112
spec 226 17 2857
spec 26113 5 26114
spec 26107 1 26115
mp 117 26116 2857
mp 222 26117 2857
mp 37 2857 26118
intro 26119
mp 26078 26104 26120
intro 26121
dne 26122
intro 26123
gen 26124
gen 26125
gen 26126
mp 230 26077 26127
intro 26128
= 25006 0
= 127 128
= 1 11432
refl 11351
law 26133
subst 26132 11351 112 22293 26134
subst 26131 0 1 9312 26135
subst 5124 113 17 2857 26136
intro 26137
= 25576 0
= 14985 0
imp 26140 191
spec 218 64 2857
spec 26141 1 26142
+ 3958 5
= 26144 1
= 1 25710
mulS 1 5
law 26147
refl 25006
law 26149
subst 26146 25006 25576 26148 26150
subst 26145 25006 0 2857 26151
mp 26139 26143 26152
mp 191 26138 26153
intro 26154
+ 26096 25006
+ 26096 0
= 26156 26157
+ 1 25710
= 26159 4022
= 25710 0
imp 26160 26161
+ 1 25715
= 26163 13
= 25715 5
imp 26164 26165
all 26166
spec 46 25006 2857
spec 26167 0 26168
spec 26162 26096 26169
* 127 168
+ 26171 25710
= 26172 1
* 113 6
* 13819 168
= 26175 1
* 17 6
* 112 168
= 26178 1
+ 26171 0
= 1 26180
add0 26096
law 26182
refl 26157
law 26184
subst 26181 26157 26096 26183 26185
= 1 26171
refl 26096
law 26188
subst 26187 26096 26177 2857 26189
subst 26179 26096 26157 26186 26190
* 1 168
= 26175 26192
refl 26174
law 26194
subst 26193 113 17 2857 26195
subst 26176 26177 26157 26191 26196
+ 2469 112
+ 64 26198
+ 1 26199
= 1 26175
* 19270 13409
+ 5 127
* 26203 23784
= 26204 1
+ 1 64
+ 26206 26198
+ 24055 1
+ 5 14985
= 26208 26209
spec 22 64 21341
spec 26210 26198 26211
* 1 13409
* 112 13409
+ 26213 26214
* 5 23784
* 127 23784
+ 26216 26217
= 26218 1
+ 26206 26214
+ 24055 26217
= 26221 26208
= 26217 1
+ 112 2469
spec 21766 2469 21767
+ 22152 148
* 127 51
+ 26227 146
= 26228 1
+ 112 148
+ 127 146
= 26231 128
refl 26230
law 26233
subst 26232 148 2469 4000 26234
= 26228 24351
spec 53 112 2857
refl 26226
law 26238
subst 26236 22152 112 26237 26239
subst 26229 26230 26224 26235 26240
* 127 231
+ 26227 3165
= 26242 26243
spec 24133 51 24134
spec 26244 5 26245
subst 26223 26226 26224 26241 26246
subst 26223 26224 26198 26225 26247
refl 26220
law 26249
subst 26222 26214 26198 26248 26250
+ 1 26217
= 26218 26252
= 26216 1
+ 52 64
+ 11605 3958
+ 1 3958
= 26256 26257
refl 26255
law 26259
subst 26258 52 1 11608 26260
spec 21454 5 21455
subst 26254 26255 26206 26261 26262
refl 26215
law 26264
subst 26253 26213 26206 26263 26265
subst 26219 26220 26207 26251 26266
* 26203 1
+ 59 3165
= 26268 26269
spec 79 112 21465
spec 26270 13409 26271
subst 26205 26215 26207 26267 26272
subst 26205 26207 26200 26212 26273
* 19270 6
* 26203 168
= 26276 26268
refl 26275
law 26278
subst 26277 6 13409 23817 26279
spec 21766 1 21767
subst 26193 113 19270 26281 26195
subst 26176 26275 26202 26280 26282
subst 26176 26202 26200 26274 26283
subst 26201 26174 26200 26284 26195
+ 26198 26206
+ 2451 127
+ 26287 24055
= 26288 1
+ 64 112
+ 1 26290
+ 2469 26291
+ 3958 127
+ 5 26293
+ 2451 26294
= 26295 1
+ 2469 26290
+ 1 26297
+ 2451 26293
+ 5 26299
= 26300 8
+ 2451 14985
+ 3958 23260
= 26302 26303
spec 24257 64 24258
spec 26304 112 26305
refl 26298
law 26307
subst 26301 26297 26199 26306 26308
spec 24257 1 24258
spec 23262 26290 26310
subst 26296 26298 26200 26309 26311
+ 112 26206
+ 2469 26313
+ 127 24055
+ 2451 26315
= 26316 23260
= 26315 1
+ 112 64
+ 1 26319
+ 127 3958
+ 5 26321
= 26322 8
spec 21766 64 21767
refl 26320
law 26325
subst 26323 26319 26290 26324 26326
spec 21787 64 21788
subst 26318 26320 26291 26327 26328
refl 26314
law 26330
subst 26317 26313 26291 26329 26331
+ 26287 1
+ 2451 128
= 26333 26334
+ 5853 5
+ 26336 1
= 26337 24253
all 26338
spec 23 2469 2857
spec 26339 112 26340
spec 26335 26206 26341
subst 26289 26314 26292 26332 26342
subst 26289 26292 26200 26312 26343
+ 26198 25006
+ 26287 25710
= 26346 26333
= 25710 1
= 25710 59
subst 26349 6 13409 23817 26150
subst 26348 26213 26206 26263 26350
refl 26345
law 26352
subst 26347 25006 26206 26351 26353
= 26172 26159
= 26171 1
= 26171 3165
subst 26357 6 13409 23817 26189
subst 26356 26214 26198 26248 26358
refl 26156
law 26360
subst 26355 26096 26198 26359 26361
subst 26173 26345 26286 26354 26362
subst 26173 26286 26200 26344 26363
subst 26173 26200 26174 26285 26364
subst 26173 26174 26157 26197 26365
mp 26158 26170 26366
mp 26130 26155 26367
mp 4155 2857 26368
intro 26369
gen 26370
mp 116 2857 26371
intro 26372
dne 26373
intro 26374
intro 26375
gen 26376
gen 26377
gen 26378
mp 227 26129 26379
intro 26380
+ 5 193
= 26382 0
= 193 0
imp 26383 26384
imp 217 26385
all 26386
= 4022 0
imp 26388 917
ind 217
mp 26389 26390 17502
= 9 0
nz 8
law 26393
s 18
= 26395 1
+ 17 6
= 1 26397
addS 5 1
law 26399
refl 26382
law 26401
subst 26398 26382 9 26400 26402
subst 26396 26382 0 2857 26403
mp 26392 26394 26404
intro 26405
dne 26406
intro 26407
intro 26408
gen 26409
mp 26387 26391 26410
gen 26411
mp 219 26381 26412
intro 26413
spec 18253 1 18254
mp 108 26415 2857
mp 187 26416 2857
mp 186 17508 26417
mp 204 26418 2857
mp 11308 17504 26419
intro 26420
dne 26421
intro 26422
intro 26423
gen 26424
gen 26425
mp 215 26414 26426
intro 26427
spec 1763 1 2857
= 10338 1
= 1 133
refl 135
law 26432
subst 26431 135 17 2857 26433
subst 4077 17 135 26434 4079
= 10338 128
+ 51 19270
+ 112 193
+ 127 6
= 1 26439
= 26439 1
+ 112 231
+ 127 13409
= 26443 1
+ 51 113
+ 51 13819
= 26446 231
refl 26445
law 26448
subst 26447 113 19270 26281 26449
+ 127 231
+ 51 128
= 26451 26452
spec 21778 51 21779
spec 26453 1 26454
subst 26444 26445 26437 26450 26455
= 26439 128
refl 26438
law 26458
subst 26457 193 231 23845 26459
subst 26441 26442 26437 26456 26460
subst 26440 26438 26437 26461 26459
+ 22107 1
+ 21527 5
= 26464 1
+ 21527 1
= 26466 26452
spec 13413 112 13414
spec 26467 1 26468
subst 26465 26445 26437 26450 26469
= 10338 13
refl 680
law 26472
subst 26471 298 22107 22303 26473
subst 26430 26463 26437 26470 26474
subst 26430 26437 26438 26462 26475
subst 26436 193 5 24560 26476
subst 26430 135 17 26435 26477
mp 1728 26429 26478
intro 26479
mp 1765 2857 26480
intro 26481
gen 26482
mp 196 9325 26483
intro 26484
dne 26485
mp 1731 2857 26486
intro 26487
= 112 113
= 1 11351
refl 11343
law 26491
subst 26490 11343 17 24203 26492
subst 26489 0 1 9312 26493
subst 4205 25 5 2857 26494
mp 37 2857 26495
intro 26496
dne 26497
mp 1731 2857 26498
intro 26499
mp 192 26488 26500
intro 26501
dne 26502
mp 1731 2857 26503
intro 26504
gen 26505
mp 107 2857 26506
intro 26507
dne 26508
intro 26509
intro 26510
gen 26511
gen 26512
mp 211 26428 26513
intro 26514
imp 1341 10140
all 26516
imp 206 26517
all 26518
imp 97 89
imp 26520 9251
all 26521
ind 206
mp 97 2857 4066
intro 26524
dne 26525
intro 26526
gen 26527
mp 26522 26523 26528
spec 175 1 2857
spec 174 17 26530
spec 26091 1 2857
imp 650 4411
spec 175 17 2857
spec 26533 1 26534
mp 121 26535 2857
subst 4388 193 5 24560 26536
mp 1731 2857 26537
intro 26538
mp 287 26532 26539
mp 279 26531 26540
subst 25697 193 5 24560 26541
mp 9139 2857 26542
intro 26543
gen 26544
mp 196 9325 26545
intro 26546
dne 26547
mp 10140 2857 26548
intro 26549
spec 97 6 2857
subst 10206 0 1 9312 26551
mp 10140 2857 26552
intro 26553
mp 192 26550 26554
intro 26555
dne 26556
intro 26557
gen 26558
intro 26559
gen 26560
mp 26519 26529 26561
mp 207 26515 26562
intro 26563
imp 26384 89
= 6 193
imp 26566 89
all 26567
imp 26568 89
imp 26565 26569
imp 198 26570
all 26571
imp 917 89
= 0 193
imp 26574 89
all 26575
imp 26576 89
imp 26573 26577
ind 198
mp 917 2857 4118
intro 26580
dne 26581
intro 26582
mp 26578 26579 26583
= 193 193
spec 26567 1 2857
refl 193
law 26587
mp 26585 26586 26588
intro 26589
intro 26590
intro 26591
gen 26592
mp 26572 26584 26593
mp 199 26564 26594
intro 26595
spec 110 1 2857
spec 109 5 26597
subst 5347 5 1 2857 5474
mp 4341 26598 26599
mp 204 17509 26600
mp 11308 17504 26601
intro 26602
intro 26603
gen 26604
gen 26605
mp 190 26596 26606
intro 26607
nz 1
law 26609
= 26382 11341
+ 1 6
= 26612 4022
= 6 0
imp 26613 26614
+ 1 168
= 26616 13
= 168 5
imp 26617 26618
all 26619
spec 46 193 2857
spec 26620 0 26621
spec 26615 5 26622
= 26397 1
= 1 11343
refl 11341
law 26626
subst 26625 11341 5 11600 26627
subst 23783 5 11341 26628 2857
+ 17 13409
= 26630 1
+ 17 231
= 26632 23793
spec 21621 51 21622
spec 26633 1 26634
subst 26631 13411 23780 23791 26635
= 26397 25
subst 26637 193 231 23845 26402
subst 26624 22749 23780 26636 26638
subst 26624 23780 7 23822 26639
subst 26624 7 11341 26629 26640
mp 26611 26623 26641
mp 26384 26610 26642
mp 89 2857 26643
intro 26644
gen 26645
mp 179 2857 26646
intro 26647
dne 26648
intro 26649
gen 26650
mp 182 26608 26651
intro 26652
spec 4445 1 2857
+ 298 5
= 26655 193
= 1 135
refl 25
law 26658
subst 26657 25 5 2857 26659
subst 5347 5 25 26660 5474
= 26655 1
+ 51 42
s 25
s 135
= 1 26665
= 26665 1
+ 42 51
+ 5 112
+ 26669 51
= 26670 1
+ 1 23784
spec 22750 17 22752
+ 1 23802
+ 5 22286
= 26675 8
refl 26674
law 26677
subst 26676 23802 23784 24198 26678
+ 26669 1
= 26680 21619
spec 22 17 21341
spec 26681 51 26682
subst 26671 26674 26672 26679 26683
subst 26671 26672 26663 26673 26684
s 42
= 1 26670
+ 42 0
s 26688
+ 26669 0
s 26690
= 26691 193
add0 42
law 26693
refl 26689
law 26695
subst 26692 26688 42 26694 26696
addS 42 0
law 26698
subst 26671 26689 26686 26697 26699
refl 26668
law 26701
subst 26687 26668 26686 26700 26702
= 26665 193
spec 19271 1 19272
refl 26664
law 26706
subst 26704 25 42 26705 26707
subst 26667 26686 26668 26703 26708
subst 26667 26668 26663 26685 26709
subst 26666 26664 26663 26710 26707
+ 22107 5
= 26712 1
+ 51 135
= 26714 231
refl 23793
law 26716
subst 26715 25 42 26705 26717
= 26463 26445
spec 13413 17 13414
spec 26719 1 26720
subst 26713 23793 26663 26718 26721
= 26655 13
refl 169
law 26724
subst 26723 168 23784 24213 26725
subst 26662 23792 26663 26722 26726
subst 26662 26663 26664 26711 26727
subst 26656 25 5 26661 26728
mp 170 26654 26729
intro 26730
mp 4447 2857 26731
intro 26732
gen 26733
mp 107 2857 26734
intro 26735
dne 26736
intro 26737
gen 26738
gen 26739
mp 176 26653 26740
intro 26741
spec 130 1 2857
+ 113 5
= 26744 18
= 13820 113
= 13819 112
imp 26746 26747
= 18974 8
= 18973 5
imp 26749 26750
all 26751
spec 40 113 2857
spec 26752 17 26753
spec 26748 5 26754
+ 13819 17
= 26756 1
+ 1 26669
+ 133 5
= 1 26759
= 26759 1
+ 17 127
+ 26762 5
= 26763 1
+ 5 19270
spec 32 112 21637
+ 17 13819
= 26767 25
refl 21619
law 26769
subst 26768 113 19270 26281 26770
+ 26762 1
+ 17 128
= 26772 26773
spec 21300 112 21301
spec 26774 1 26775
subst 26764 21619 26765 26771 26776
subst 26764 26765 26758 26766 26777
= 26759 13
spec 21766 5 21767
refl 159
law 26781
subst 26779 135 26669 26780 26782
subst 26761 26680 26758 26778 26783
subst 26760 159 26758 26784 26782
+ 19270 5
+ 26203 17
= 26787 1
+ 1 135
+ 5 133
= 26790 8
refl 26789
law 26792
subst 26791 135 26669 26780 26793
+ 26203 1
= 26795 21786
spec 22 112 21341
spec 26796 5 26797
subst 26788 26789 26758 26794 26798
= 26756 42
refl 26744
law 26801
subst 26800 113 19270 26281 26802
subst 26757 26786 26758 26799 26803
subst 26757 26758 159 26785 26804
subst 26757 159 18 2857 26805
mp 26745 26755 26806
mp 114 26743 26807
intro 26808
mp 132 2857 26809
intro 26810
gen 26811
mp 162 2857 26812
intro 26813
dne 26814
intro 26815
gen 26816
gen 26817
gen 26818
mp 167 26742 26819
intro 26820
= 4175 146
imp 26822 89
all 26823
imp 26824 89
+ 2884 1
= 26826 2811
imp 26827 89
all 26828
imp 26829 89
+ 2469 3165
+ 2811 26831
= 26832 146
spec 26828 26831 2857
+ 2451 64
+ 2884 26835
= 26836 3974
= 1 2793
refl 490
law 26839
subst 26838 490 127 2857 26840
subst 4558 127 490 26841 4560
* 2793 5
+ 2451 26843
+ 2884 26844
* 2793 1
= 26845 26846
= 1 13819
refl 113
law 26849
subst 26848 113 17 2857 26850
subst 4077 17 113 26851 4079
= 26845 1
+ 2469 5853
+ 4621 26854
+ 64 26855
* 490 113
* 2793 13819
= 1 26858
= 26858 1
+ 5 379
* 26861 19270
+ 17 527
* 26863 26203
= 26864 1
+ 64 2469
+ 4621 5853
+ 26866 26867
+ 3958 2451
+ 7014 6846
+ 26869 26870
= 26871 1
+ 2469 26867
+ 64 26873
+ 2451 26870
+ 3958 26875
= 26876 14985
+ 2451 21272
+ 7014 23260
= 26878 26879
spec 24257 4621 24258
spec 26880 5853 26881
refl 26874
law 26883
subst 26877 26873 26855 26882 26884
+ 26869 1
= 26886 26303
spec 15887 2469 15888
spec 26887 26867 26888
subst 26872 26874 26856 26885 26889
* 5 19270
* 379 19270
+ 26891 26892
* 17 26203
* 527 26203
+ 26894 26895
= 26896 1
+ 26866 26892
+ 26869 26895
= 26899 26886
= 26895 1
+ 8058 2811
+ 4198 2884
= 26903 1
+ 4621 2811
+ 7014 2884
= 26906 21272
refl 26905
law 26908
subst 26907 2811 5853 14734 26909
+ 1 2884
= 26903 26911
refl 26902
law 26913
subst 26912 8058 4621 14778 26914
subst 26904 26905 26867 26910 26915
* 527 8
+ 4198 11680
= 26917 26918
spec 14849 1 14850
spec 26919 112 26920
subst 26901 26902 26867 26916 26921
refl 26898
law 26923
subst 26900 26892 26867 26922 26924
+ 1 26895
= 26896 26926
= 26894 1
+ 59 2469
+ 69 2451
= 26930 24077
refl 26929
law 26932
subst 26931 59 64 14998 26933
spec 72 112 15411
subst 26928 26929 26866 26934 26935
refl 26893
law 26937
subst 26927 26891 26866 26936 26938
subst 26897 26898 26868 26925 26939
* 26863 1
+ 70 11680
= 26941 26942
spec 15032 379 15033
spec 26943 19270 26944
subst 26865 26893 26868 26940 26945
subst 26865 26868 26856 26890 26946
* 26861 113
* 26863 13819
= 26949 26941
refl 26948
law 26951
subst 26950 113 19270 26281 26952
* 1 13819
= 26858 26954
spec 9097 5 9098
refl 26857
law 26957
subst 26955 490 26861 26956 26958
subst 26860 26948 26862 26953 26959
subst 26860 26862 26856 26947 26960
subst 26859 26857 26856 26961 26958
+ 4621 2469
+ 64 26963
+ 5853 26964
+ 7014 2451
+ 3958 26966
+ 6846 26967
= 26968 1
+ 5853 26963
+ 64 26970
+ 6846 26966
+ 3958 26972
= 26973 14985
= 26972 1
+ 5853 2469
+ 4621 26976
+ 6846 2451
+ 7014 26978
= 26979 21272
+ 6846 1
+ 1 6846
= 26981 26982
spec 15 5853 2857
spec 26983 2469 26984
refl 26977
law 26986
subst 26980 26976 26854 26985 26987
+ 6846 21272
+ 7014 26981
= 26989 26990
+ 14275 8
+ 14275 1
+ 5 26993
= 26992 26994
all 26995
spec 34 5853 2857
spec 26996 4621 26997
spec 26991 2469 26998
subst 26975 26977 26855 26988 26999
refl 26971
law 27001
subst 26974 26970 26855 27000 27002
+ 6846 14985
+ 3958 26981
= 27004 27005
spec 26996 64 26997
spec 27006 26963 27007
subst 26969 26971 26856 27003 27008
* 490 1
+ 2469 27010
+ 5853 27011
+ 6846 26844
= 27013 26981
= 26844 1
+ 64 4621
+ 2469 27016
+ 3958 7014
+ 2451 27018
= 27019 1
+ 2469 4621
+ 64 27021
+ 2451 7014
+ 3958 27023
= 27024 14985
spec 24078 4621 24079
refl 27022
law 27027
subst 27025 27021 26963 27026 27028
spec 26304 4621 26305
subst 27020 27022 26964 27029 27030
= 26844 23260
= 26843 1
* 26861 1
* 26863 5
= 27035 1
+ 59 8058
+ 69 4198
= 27038 1
+ 64 8058
+ 3958 4198
= 27041 14985
refl 27040
law 27043
subst 27042 8058 4621 14778 27044
= 27038 15425
refl 27037
law 27047
subst 27046 59 64 14998 27048
subst 27039 27040 27016 27045 27049
spec 26943 1 26944
subst 27036 27037 27016 27050 27051
= 26843 64
refl 27010
law 27054
subst 27053 490 26861 26956 27055
subst 27033 27034 27016 27052 27056
refl 27011
law 27058
subst 27032 27010 27016 27057 27059
subst 27015 27017 26964 27031 27060
refl 27012
law 27062
subst 27014 27011 26964 27061 27063
+ 1 26844
= 26845 27065
+ 2811 27011
refl 27067
law 27068
subst 27066 2811 5853 14734 27069
subst 26853 27012 26965 27064 27070
subst 26853 26965 26856 27009 27071
subst 26853 26856 26857 26962 27072
subst 26847 113 17 26852 27073
subst 26837 490 127 26842 27074
mp 26833 26834 27075
intro 27076
mp 26830 2857 27077
intro 27078
gen 27079
mp 116 2857 27080
intro 27081
dne 27082
mp 26825 2857 27083
intro 27084
gen 27085
mp 131 2857 27086
intro 27087
dne 27088
intro 27089
intro 27090
gen 27091
gen 27092
gen 27093
gen 27094
mp 158 26821 27095
intro 27096
+ 1060 1
= 27098 133
imp 27099 89
all 27100
imp 27101 89
+ 9775 1
= 27103 1060
imp 27104 89
all 27105
imp 27106 89
+ 1060 8
= 27108 133
spec 27105 8 2857
+ 9775 18
= 27111 19270
+ 2793 1
= 27111 27113
= 27111 1
+ 112 379
+ 5 27116
+ 1 27117
+ 490 113
+ 2793 13819
= 1 27120
= 27120 1
+ 26861 19270
+ 26863 26203
= 27124 1
+ 1 27116
+ 5 27126
spec 32 27116 21637
+ 379 19270
+ 5 27129
+ 527 26203
+ 17 27131
= 27132 25
= 27131 1
+ 1 1060
+ 5 9775
= 27136 8
spec 9097 112 9098
refl 27135
law 27139
subst 27137 1060 27116 27138 27140
+ 527 8
+ 5 1131
= 27142 27143
spec 13375 1 13376
spec 27144 112 27145
subst 27134 27135 27126 27141 27146
refl 27130
law 27148
subst 27133 27129 27126 27147 27149
+ 26863 1
+ 17 1131
= 27151 27152
spec 21300 379 21301
spec 27153 19270 27154
subst 27125 27130 27127 27150 27155
subst 27125 27127 27118 27128 27156
+ 26861 113
+ 26863 13819
= 27159 27151
refl 27158
law 27161
subst 27160 113 19270 26281 27162
+ 1 13819
= 27120 27164
refl 27119
law 27166
subst 27165 490 26861 26956 27167
subst 27122 27158 27123 27163 27168
subst 27122 27123 27118 27157 27169
subst 27121 27119 27118 27170 27167
+ 27116 13
+ 127 527
+ 27173 21350
= 27174 1
+ 1 26861
+ 112 27176
+ 5 26863
+ 127 27178
= 27179 1
+ 112 26861
+ 1 27181
+ 127 26863
+ 5 27183
= 27184 8
+ 127 25
= 27186 26773
spec 21778 5 21779
spec 27187 379 27188
refl 27182
law 27190
subst 27185 27181 27117 27189 27191
spec 21787 26861 21788
subst 27180 27182 27118 27192 27193
+ 379 13
+ 112 27195
+ 527 21350
+ 127 27197
= 27198 128
= 27197 1
+ 1 490
+ 5 2793
= 27202 8
refl 27201
law 27204
subst 27203 490 26861 26956 27205
spec 27144 5 27145
subst 27200 27201 27176 27206 27207
refl 27196
law 27209
subst 27199 27195 27176 27208 27210
+ 27173 1
+ 127 1131
= 27212 27213
+ 490 1
= 27215 21775
all 27216
spec 23 112 2857
spec 27217 379 27218
spec 27214 13 27219
subst 27175 27196 27177 27211 27220
subst 27175 27177 27118 27194 27221
+ 27116 8
+ 27173 18
= 27224 27212
refl 27223
law 27226
subst 27225 8 13 21579 27227
+ 1 18
= 27111 27229
refl 27108
law 27231
subst 27230 1060 27116 27138 27232
subst 27115 27223 27172 27228 27233
subst 27115 27172 27118 27222 27234
subst 27115 27118 27119 27171 27235
subst 27114 113 17 26852 27236
subst 27112 490 127 26842 27237
mp 27109 27110 27238
intro 27239
mp 27107 2857 27240
intro 27241
gen 27242
mp 116 2857 27243
intro 27244
dne 27245
mp 27102 2857 27246
intro 27247
gen 27248
mp 131 2857 27249
intro 27250
dne 27251
intro 27252
intro 27253
gen 27254
gen 27255
gen 27256
gen 27257
mp 145 27097 27258
intro 27259
= 13821 17
spec 4429 8 2857
+ 379 18
= 27263 1
= 27263 13
= 1 18973
subst 27266 13819 112 2857 19098
subst 9669 112 13819 27267 9671
+ 1 26203
+ 18973 5
= 1 27270
= 27270 1
+ 19267 5
= 27273 1
+ 5 4545
spec 32 127 21637
+ 17 490
= 27277 25
spec 15867 1 15868
refl 21786
law 27280
subst 27278 128 4545 27279 27281
+ 19267 1
+ 17 2052
= 27283 27284
spec 21300 127 21301
spec 27285 1 27286
subst 27274 21786 27275 27282 27287
subst 27274 27275 27269 27276 27288
= 27270 13
spec 15867 5 15868
refl 13820
law 27292
subst 27290 13819 26203 27291 27293
subst 27272 26795 27269 27289 27294
subst 27271 13820 27269 27295 27293
+ 127 13
+ 379 21350
= 27298 1
+ 5 18973
= 27300 8
refl 27164
law 27302
subst 27301 13819 26203 27291 27303
all 27144
spec 34 127 2857
spec 27305 1 27306
spec 21777 5 27307
subst 27299 27164 27269 27304 27308
= 27263 2052
refl 13821
law 27311
subst 27310 8 13 21579 27312
subst 27264 27297 27269 27309 27313
subst 27264 27269 13820 27296 27314
subst 27265 13819 112 27268 27315
subst 27264 113 17 26852 27316
mp 27261 27262 27317
intro 27318
mp 4431 2857 27319
intro 27320
gen 27321
mp 116 2857 27322
intro 27323
dne 27324
mp 20886 2857 27325
intro 27326
gen 27327
mp 116 2857 27328
intro 27329
dne 27330
intro 27331
intro 27332
gen 27333
gen 27334
gen 27335
mp 126 27260 27336
intro 27337
= 11341 1
spec 106 0 2857
= 11343 1
subst 27341 5 1 2857 11600
mp 27339 27340 27342
intro 27343
intro 27344
gen 27345
gen 27346
mp 111 27338 27347
intro 27348
= 18925 193
spec 100 51 2857
= 1 6
subst 27352 193 231 23845 26588
subst 23831 231 193 27353 23829
mp 27350 27351 27354
intro 27355
gen 27356
mp 103 27349 27357
intro 27358
spec 95 1 2857
spec 3 1 2857
mp 3 27360 27361
intro 27362
gen 27363
mp 98 27359 27364
intro 27365
= 4022 1
spec 90 0 2857
mp 27367 27368 23835
intro 27369
gen 27370
mp 93 27366 27371
intro 27372
* 69 193
* 17 221
= 27374 27375
imp 84 27376
all 27377
* 1 0
* 5 27379
= 1027 27380
ind 84
* 69 0
= 27383 1
* 5 0
* 17 0
= 27386 70
= 1 27385
mul0 1
law 27389
refl 27379
law 27391
subst 27388 27379 0 27390 27392
refl 27385
law 27394
subst 27387 0 27379 27393 27395
= 1 27386
mul0 5
law 27398
subst 27397 27385 0 27399 27395
subst 4046 27385 27380 27396 27400
mul0 59
law 27402
subst 27384 0 27380 27401 27403
mp 27381 27382 27404
* 363 6
= 27406 1
+ 82 69
+ 2188 363
= 27409 1
+ 83 69
+ 24484 363
= 27412 1
+ 59 5
* 17 27414
+ 69 17
* 112 27416
= 27417 253
= 1 26177
mulS 5 1
law 27420
refl 221
law 27422
subst 27419 221 27414 27421 27423
refl 27415
law 27425
subst 27418 27414 221 27424 27426
= 1 27417
* 112 2599
+ 24484 253
= 27429 27430
spec 22165 59 22166
spec 27431 5 27432
subst 27428 27415 27411 27433 27426
subst 27413 27415 27375 27427 27434
= 27409 23597
refl 27408
law 27437
subst 27436 82 83 2857 27438
subst 27410 27411 27375 27435 27439
mulS 69 1
law 27441
subst 27407 27408 27375 27440 27442
intro 27443
gen 27444
mp 27378 27405 27445
gen 27446
gen 27447
mp 87 27373 27448
intro 27449
* 12471 5
= 27451 1
* 1 18
* 5 12471
= 27454 1
+ 4011 64
+ 2469 3958
= 27457 1
+ 70 64
+ 148 3958
= 27460 2581
spec 66 1 2857
spec 65 5 27462
refl 27459
law 27464
subst 27461 64 59 27463 27465
= 27457 26257
spec 65 17 27462
refl 27456
law 27469
subst 27467 4011 70 27468 27470
subst 27458 27459 77 27466 27471
* 5 113
+ 2469 59
= 27473 27474
spec 73 17 21440
spec 27475 5 27476
subst 27455 27456 77 27472 27477
* 12471 1
* 1 12471
= 27479 27480
spec 66 18 2857
spec 27481 1 27482
subst 27452 27453 77 27478 27483
gen 27484
gen 27485
gen 27486
mp 81 27450 27487
intro 27488
* 17 26382
+ 69 220
= 27490 27491
imp 72 27492
all 27493
* 5 4022
+ 59 27385
= 27495 27496
ind 72
* 17 11341
= 27499 1
+ 59 0
+ 69 0
= 27502 2599
refl 27501
law 27504
subst 27503 0 27385 27400 27505
= 1 27502
add0 59
law 27508
subst 27507 27501 59 27509 27505
subst 2507 27501 27496 27506 27510
= 27499 70
refl 27495
law 27513
subst 27512 4022 1 23835 27514
subst 27500 59 27496 27511 27515
mp 27497 27498 27516
* 112 26397
= 27518 1
* 17 9
* 112 26395
= 27521 1
+ 68 17
* 112 18
+ 27524 112
= 27525 1
+ 71 17
+ 363 148
+ 27528 112
= 27529 1
+ 70 17
+ 69 27531
+ 148 112
+ 363 27533
= 27534 2568
mulS 17 1
law 27536
subst 26097 220 27531 27537 26099
refl 27532
law 27539
subst 27535 27531 220 27538 27540
+ 27528 1
+ 363 2581
= 27542 27543
+ 4157 1
+ 2533 8
= 27545 27546
all 27547
spec 23 69 2857
spec 27548 70 27549
spec 27544 17 27550
subst 27530 27532 27491 27541 27551
= 27525 19270
refl 27523
law 27554
subst 27553 68 71 2857 27555
subst 27526 27527 27491 27552 27556
mulS 17 8
law 27558
subst 27522 27523 27491 27557 27559
= 27518 253
refl 27490
law 27562
subst 27561 26382 9 26400 27563
subst 27519 27520 27491 27560 27564
intro 27565
gen 27566
mp 27494 27517 27567
gen 27568
gen 27569
mp 75 27489 27570
intro 27571
= 221 25342
imp 65 27573
all 27574
= 27379 48
ind 65
= 27385 1
* 0 5
= 1 27579
spec 49 1 2857
refl 48
law 27582
subst 27580 48 0 27581 27583
subst 27578 0 48 27584 27390
mp 27576 27577 27585
= 26177 1
= 27416 1
+ 64 5
= 1 18269
spec 62 1 2857
spec 61 5 27591
refl 25342
law 27593
subst 27590 25342 27589 27592 27594
= 27416 42
refl 27414
law 27597
subst 27596 59 64 2857 27598
subst 27588 27589 25342 27595 27599
subst 27587 27414 25342 27600 27421
intro 27601
gen 27602
mp 27575 27586 27603
gen 27604
mp 67 27572 27605
intro 27606
* 6 193
+ 221 193
= 27608 27609
imp 61 27610
all 27611
+ 27379 0
= 25465 27613
ind 61
= 25469 1
+ 27385 0
= 1 27617
add0 27379
law 27619
refl 27613
law 27621
subst 27618 27613 27379 27620 27622
subst 4046 27379 27613 27623 27393
subst 27616 0 27613 27624 25473
mp 27614 27615 27625
* 168 6
= 27627 1
+ 753 168
= 27629 1
+ 60 6
+ 69 5
+ 27632 168
= 27633 1
+ 60 5
s 27635
+ 27632 17
s 27637
= 27638 1
+ 27414 1
s 27640
+ 27416 5
s 27642
= 27643 1
+ 27414 193
+ 27416 6
= 27646 26612
refl 27645
law 27648
subst 27647 27414 221 27424 27649
= 1 27646
addS 27414 1
law 27652
subst 27651 27645 27641 27653 27649
subst 27644 27645 27609 27650 27654
= 27638 193
+ 27632 1
+ 2599 5
= 27657 27658
+ 460 1
+ 2568 5
= 27660 27661
all 27662
spec 29 59 2857
spec 27663 1 27664
spec 27659 5 27665
refl 27636
law 27667
subst 27656 27635 27640 27666 27668
subst 27639 27641 27609 27655 27669
addS 60 5
law 27671
subst 27634 27636 27609 27670 27672
= 27629 26616
subst 27674 58 60 2857 25589
subst 27630 27631 27609 27673 27675
mulS 6 1
law 27677
subst 27628 25587 27609 27676 27678
intro 27679
gen 27680
mp 27612 27626 27681
gen 27682
mp 63 27607 27683
intro 27684
* 51 193
= 27686 193
imp 56 27687
all 27688
* 51 0
= 27690 0
ind 56
mul0 51
law 27693
mp 27691 27692 27694
* 51 6
= 27696 1
+ 55 51
+ 734 51
= 27699 1
+ 55 0
s 27701
+ 734 0
s 27703
= 27704 1
s 55
= 735 193
refl 27706
law 27708
subst 27707 55 1 2857 27709
= 27704 193
add0 55
law 27712
refl 27702
law 27714
subst 27711 27701 55 27713 27715
subst 27705 27706 193 27710 27716
addS 55 0
law 27718
subst 27700 27702 193 27717 27719
mulS 51 1
law 27721
subst 27697 27698 193 27720 27722
intro 27723
gen 27724
mp 27689 27695 27725
mp 57 27685 27726
intro 27727
= 11605 1
+ 27379 1
+ 27385 5
= 27731 1
= 27731 13
refl 27730
law 27734
subst 27733 27379 0 27390 27735
subst 27732 2 1 27361 27736
mulS 1 0
law 27738
subst 27729 27730 1 27737 27739
gen 27740
mp 54 27728 27741
intro 27742
* 0 193
= 27744 0
imp 49 27745
all 27746
* 0 0
= 27748 0
ind 49
mul0 0
law 27751
mp 27749 27750 27752
* 0 6
= 27754 1
+ 48 0
+ 27579 0
= 27757 1
add0 48
law 27759
subst 27758 48 0 2857 27760
mulS 0 1
law 27762
subst 27755 27756 0 27761 27763
intro 27764
gen 27765
mp 27747 27753 27766
mp 50 27743 27767
intro 27768
= 113 25
imp 27770 4155
= 128 8
imp 27772 26110
all 27773
spec 40 17 2857
spec 27774 5 27775
spec 27771 1 27776
= 135 1
= 26669 1
spec 14 5 23828
subst 27779 13 8 27780 2857
subst 27778 42 8 27781 26705
mp 36 27777 27782
intro 27783
gen 27784
gen 27785
gen 27786
mp 47 27769 27787
intro 27788
+ 17 193
= 27790 26382
imp 27791 37
imp 38 27792
all 27793
= 11341 4022
imp 27795 104
ind 38
subst 27341 4022 1 23835 2857
subst 2550 11341 1 27798 26628
intro 27799
mp 27796 27797 27800
= 26664 9
inj 25 8
law 27803
+ 112 6
= 27805 1
subst 27806 26382 9 26400 2857
= 1 27805
addS 17 1
law 27809
refl 27790
law 27811
subst 27808 27790 26664 27810 27812
subst 26667 27790 9 27807 27813
mp 27802 27804 27814
mp 36 2857 27815
intro 27816
intro 27817
gen 27818
mp 27794 27801 27819
gen 27820
gen 27821
mp 41 27789 27822
intro 27823
+ 112 18
= 27825 1
+ 12471 5
= 27827 1
+ 21350 1
+ 17 112
+ 27830 1
= 27831 22026
spec 21300 17 21301
spec 27832 1 27833
= 27827 13
spec 19271 5 19272
refl 19
law 27837
subst 27835 18 21350 27836 27838
subst 27828 27829 31 27834 27839
= 1 27827
+ 12471 1
= 27842 22025
spec 13823 5 13824
spec 27843 1 27844
subst 27841 19 20 27845 27838
subst 27826 19 31 27840 27846
gen 27847
gen 27848
gen 27849
mp 35 27824 27850
intro 27851
+ 17 13
+ 135 17
= 1 27854
spec 13823 1 13824
spec 21299 5 27856
refl 26
law 27858
subst 27855 26 27853 27857 27859
= 27825 113
refl 20
law 27862
subst 27861 8 13 21579 27863
subst 27826 27853 26 27860 27864
subst 27828 20 26 27865 27845
gen 27866
gen 27867
gen 27868
mp 30 27852 27869
intro 27870
+ 18 193
+ 17 26382
= 27872 27873
imp 21 27874
all 27875
+ 8 0
+ 5 4022
= 27877 27878
ind 21
+ 18 0
= 27881 1
= 18 25
= 1 11341
refl 4022
law 27885
subst 27884 4022 1 23835 27886
subst 27883 1 4022 27887 11147
add0 8
law 27889
subst 27882 8 27878 27888 27890
mp 27879 27880 27891
+ 12471 6
= 27893 1
s 19
s 27827
= 27896 1
s 20
s 27825
= 27899 1
+ 17 9
+ 112 26395
= 27902 113
refl 27901
law 27904
subst 27903 9 26382 26403 27905
= 1 27902
addS 17 8
law 27908
subst 27907 27901 27898 27909 27905
subst 27900 27901 27873 27906 27910
= 27896 193
refl 27895
law 27913
subst 27912 19 20 2857 27914
subst 27897 27898 27873 27911 27915
addS 18 1
law 27917
subst 27894 27895 27873 27916 27918
intro 27919
gen 27920
mp 27876 27892 27921
gen 27922
gen 27923
mp 24 27871 27924
intro 27925
= 26382 23775
imp 14 27927
all 27928
= 4022 2
ind 14
= 1 17131
refl 2
law 27933
subst 27932 2 1 27361 27934
subst 27339 1 2 27935 23835
mp 27930 27931 27936
s 13
= 1 23778
spec 11 1 2857
spec 10 5 27940
subst 27939 23775 27938 27941 23847
= 26395 193
refl 9
law 27944
subst 27943 8 13 2857 27945
subst 26396 27938 23775 27942 27946
subst 26624 9 23775 27947 26400
intro 27948
gen 27949
mp 27929 27937 27950
gen 27951
mp 16 27926 27952
intro 27953
+ 6 193
s 26382
= 27955 27956
imp 10 27957
all 27958
+ 193 0
= 27960 23832
ind 10
+ 6 0
= 27963 1
subst 26566 1 4022 27887 26588
add0 193
law 27966
subst 27964 193 23832 27965 27967
mp 27961 27962 27968
+ 168 6
= 27970 1
s 7
s 23781
= 27973 1
s 9
s 26395
= 27976 193
refl 27975
law 27978
subst 27977 9 26382 26403 27979
= 27973 193
refl 27972
law 27982
subst 27981 7 9 2857 27983
subst 27974 27975 27956 27980 27984
addS 6 1
law 27986
subst 27971 27972 27956 27985 27987
intro 27988
gen 27989
mp 27959 27969 27990
gen 27991
mp 12 27954 27992
intro 27993
+ 0 193
= 27995 193
imp 3 27996
all 27997
+ 0 0
= 27999 0
ind 3
mp 28000 28001 11243
+ 0 6
= 28003 1
s 2
s 17131
= 28006 193
refl 28005
law 28008
subst 28007 2 1 2857 28009
addS 0 1
law 28011
subst 28004 28005 193 28010 28012
intro 28013
gen 28014
mp 27998 28002 28015
mp 4 27994 28016"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 2
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 4
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 2 result12
    (link Peanis.Theory.pa target part12.rest 4 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n13 : Nat, ((n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n11)) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n13) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n20 : Nat, ((n0 = ((n20 * (Nat.succ ((Nat.succ n13) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n5))) → False)) → False) → (((∀ n20 : Nat, ((n4 = ((n20 * (Nat.succ ((Nat.succ n13) * n5))) + n16)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n17)) → False)) → False) → False)) → False) → (((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n14) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n14) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ (n15 + n14)) + n20) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n14 + n20) = (n15 + n14)) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n14 + n20) = (n15 + n14)) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (n15 + n14)) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (n15 + n14)) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ (n15 + n14)) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n14) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ (n15 + n14)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) → False)) → False) → (((∀ n20 : Nat, ((n2 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) + (n15 + n14))) → False)) → False) → False)) → False) → (((((((∀ n20 : Nat, ((((Nat.succ (n18 * n16)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n5))) → False)) → False) → (((∀ n20 : Nat, ((n4 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n5))) + (n18 * n16))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n19 * n17)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n7))) → False)) → False) → (((∀ n20 : Nat, ((n6 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n7))) + (n19 * n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((n10 * n11) = n12)))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (n0 + n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + n1)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 * n3) * n4) = n5))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n2) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → ((n1 + n5) = n0)) → ((((∀ n8 : Nat, (((n0 + n8) = n1) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((n4 * n6) = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n4 * n6)) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n4 * n6)) → False)) → False) → (((((n4 * n6) * n7) + n8) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n7)))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) → (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n13 : Nat, (n6 = ((n13 * (Nat.succ ((Nat.succ n8) * n7))) + n11)))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n13) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n14) + n20) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n20 : Nat, (n0 = ((n20 * (Nat.succ ((Nat.succ n13) * n1))) + n14)))) → (((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) → (((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n13) * n5)))) ∧ (∃ n20 : Nat, (n4 = ((n20 * (Nat.succ ((Nat.succ n13) * n5))) + n16)))) → (((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ n13) * n7))) + n17)))) → ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n14)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n14) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n14) * n21))) + n18)))))))) → ((((∃ n20 : Nat, (((Nat.succ (n15 + n14)) + n20) = n14)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n14 + n20) = (n15 + n14))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n14 + n20) = (n15 + n14)) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (n15 + n14))) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (n15 + n14)) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ (n15 + n14)) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n14)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n14) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n14) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) → (((∃ n20 : Nat, (((Nat.succ (n15 + n14)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n3)))) ∧ (∃ n20 : Nat, (n2 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n3))) + (n15 + n14))))) ∧ (((∃ n20 : Nat, (((Nat.succ (n18 * n16)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n5)))) ∧ (∃ n20 : Nat, (n4 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n5))) + (n18 * n16))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n19 * n17)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n7)))) ∧ (∃ n20 : Nat, (n6 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n7))) + (n19 * n17))))))))))))))))))))) → ((n10 * n11) = n12)))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (n0 + n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + n1))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n0 + n1)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + n1)) * n7))) + n5)))))))) → (((n2 * n3) * n4) = n5))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n1)) → (n2 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n2) = n9))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n3)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)))))))) → ((((∃ n8 : Nat, ((n1 + n8) = n0)) → ((n1 + n5) = n0)) ∧ ((∃ n8 : Nat, ((n0 + n8) = n1)) → (n5 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n6)))))))) → (((((n4 * n6) = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n4 * n6))) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n4 * n6))) ∧ ((((n4 * n6) * n7) + n8) = n3))))) → (n2 = n7))))))))))))))))))))) :=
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
