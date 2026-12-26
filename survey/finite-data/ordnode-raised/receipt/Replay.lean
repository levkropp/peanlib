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
v n0
+ 0 1
= 2 0
bot
imp 3 4
all 5
imp 6 4
all 7
s 0
= 2 9
imp 10 4
all 11
imp 12 4
all 13
v n2
s 15
+ 16 1
= 17 0
imp 18 4
all 19
imp 20 4
= 2 16
imp 22 4
all 23
imp 24 4
= 1 9
imp 25 26
imp 21 27
all 28
all 29
+ 15 1
+ 15 0
s 32
= 31 33
imp 26 34
all 35
all 36
all 37
+ 1 15
+ 0 15
s 40
= 39 41
imp 26 42
all 43
all 44
all 45
= 31 0
imp 47 4
all 48
imp 49 4
= 31 9
imp 51 4
all 52
imp 53 4
imp 50 54
all 55
all 56
v n3
+ 58 0
= 59 15
imp 60 4
= 32 58
imp 61 62
+ 58 1
v n4
+ 65 0
= 64 66
imp 67 4
all 68
imp 69 4
+ 65 1
= 71 59
imp 72 4
all 73
imp 74 4
imp 75 50
imp 70 76
imp 63 77
all 78
all 79
all 80
all 81
imp 82 4
imp 57 83
imp 84 4
imp 85 4
imp 46 86
imp 87 4
imp 88 4
imp 38 89
imp 90 4
imp 91 4
imp 30 92
imp 93 4
imp 94 4
imp 14 95
imp 96 4
imp 97 4
imp 8 98
imp 99 4"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
+ 119 0
= 130 21
imp 131 83
all 132
imp 133 83
imp 134 101
all 135
all 136
all 137
s 20
+ 139 0
= 140 9
imp 141 83
all 142
imp 143 83
imp 92 144
all 145
all 146
= 10 8
imp 148 83
all 149
imp 150 83
imp 151 83
all 152
= 0 1
imp 154 83
s 0
= 8 156
imp 157 83
all 158
imp 159 83
imp 155 160
all 161
imp 92 83
= 11 20
imp 164 83
all 165
imp 166 83
imp 163 167
all 168
all 169
imp 88 83
= 140 8
imp 172 83
all 173
imp 174 83
imp 171 175
imp 92 176
all 177
all 178
imp 167 88
imp 92 180
all 181
all 182
= 10 20
imp 184 83
all 185
imp 186 83
imp 163 187
all 188
all 189
imp 175 83
imp 191 167
all 192
all 193
= 96 8
= 20 0
+ 96 20
= 197 11
imp 196 198
imp 195 199
all 200
all 201
all 202
all 203
+ 54 0
= 156 205
all 206
* 1 20
+ 208 0
= 8 209
imp 88 210
all 211
all 212
all 213
v n6
v n5
+ 215 216
= 217 20
+ 111 96
= 219 8
* 215 0
+ 221 111
* 216 0
+ 223 96
+ 222 224
+ 70 8
= 225 226
imp 220 227
imp 218 228
all 229
all 230
all 231
all 232
all 233
all 234
all 235
= 11 9
imp 237 83
all 238
imp 239 83
all 240
= 11 139
imp 242 83
all 243
imp 244 83
= 0 9
imp 245 246
imp 175 247
all 248
all 249
s 21
= 28 251
imp 246 252
all 253
all 254
all 255
+ 8 20
s 257
= 45 258
imp 246 259
all 260
all 261
all 262
= 28 9
imp 264 83
all 265
imp 266 83
imp 92 267
all 268
all 269
= 119 20
imp 271 83
= 21 96
imp 272 273
+ 111 8
= 97 275
imp 276 83
all 277
imp 278 83
= 112 119
imp 280 83
all 281
imp 282 83
imp 283 92
imp 279 284
imp 274 285
all 286
all 287
all 288
all 289
imp 290 83
imp 270 291
imp 292 83
imp 293 83
imp 263 294
imp 295 83
imp 296 83
imp 256 297
imp 298 83
imp 299 83
imp 250 300
imp 301 83
imp 302 83
imp 241 303
imp 304 83
= 11 8
imp 306 83
all 307
imp 308 83
all 309
hyp
spec 193 0 311
spec 192 0 312
spec 152 0 311
= 10 9
imp 315 83
all 316
imp 317 83
= 140 139
imp 319 83
all 320
imp 321 83
imp 175 175
imp 322 323
s 96
+ 325 0
= 326 20
imp 327 83
all 328
imp 329 83
= 326 8
imp 331 83
all 332
imp 333 83
imp 92 334
imp 330 335
all 336
spec 109 156 311
spec 337 156 338
spec 324 0 339
+ 156 1
= 341 156
spec 316 1 311
+ 9 1
= 344 0
+ 55 54
= 9 0
+ 54 8
= 348 0
+ 51 54
+ 55 1
+ 350 351
+ 54 1
= 353 54
+ 1 54
= 355 54
= 352 346
imp 354 357
imp 356 358
= 353 8
+ 55 8
= 352 361
imp 360 362
imp 356 363
all 364
= 355 20
= 352 226
imp 360 367
imp 366 368
all 369
all 370
+ 54 96
= 372 8
+ 55 96
+ 350 374
= 375 226
imp 373 376
imp 366 377
all 378
all 379
all 380
+ 51 111
+ 382 374
= 383 226
imp 220 384
imp 366 385
all 386
all 387
all 388
all 389
+ 1 216
= 391 20
+ 382 224
= 393 226
imp 220 394
imp 392 395
all 396
all 397
all 398
all 399
all 400
spec 235 1 311
spec 401 54 402
spec 390 54 403
spec 381 1 404
spec 371 54 405
spec 365 54 406
spec 359 0 407
spec 6 54 311
mp 356 408 409
spec 3 54 311
mp 354 410 411
= 0 351
= 54 350
* 1 8
+ 415 54
= 54 416
+ 416 0
= 348 418
imp 88 419
imp 417 420
= 54 8
+ 54 20
= 423 11
imp 196 424
imp 422 425
all 426
all 427
spec 203 54 311
spec 428 0 429
spec 427 350 430
spec 421 351 431
= 54 54
= 54 0
+ 415 0
= 54 435
imp 434 436
spec 213 0 311
spec 212 54 438
spec 437 54 439
refl 54
law 441
mp 433 440 442
mp 414 432 443
* 54 8
+ 445 1
= 0 446
= 446 0
add0 0
law 449
= 446 2
spec 56 0 311
refl 351
law 453
subst 451 55 0 452 454
subst 448 2 0 450 455
subst 447 351 0 456 454
mp 413 444 457
subst 349 352 346 412 458
spec 206 0 311
subst 347 205 346 459 460
refl 156
law 462
subst 246 156 346 461 463
+ 51 1
+ 346 465
= 466 346
imp 354 467
imp 354 468
= 466 361
imp 360 470
imp 354 471
all 472
= 353 20
= 466 226
imp 360 475
imp 474 476
all 477
all 478
+ 51 96
+ 346 480
= 481 226
imp 373 482
imp 474 483
all 484
all 485
all 486
+ 55 111
+ 488 480
= 489 226
imp 220 490
imp 474 491
all 492
all 493
all 494
all 495
+ 54 216
= 497 20
+ 488 224
= 499 226
imp 220 500
imp 498 501
all 502
all 503
all 504
all 505
all 506
spec 235 54 311
spec 507 1 508
spec 496 54 509
spec 487 1 510
spec 479 54 511
spec 473 54 512
spec 469 0 513
mp 354 514 411
mp 354 515 411
= 1 465
= 156 346
+ 445 54
= 9 519
= 1 0
+ 519 0
= 344 522
imp 521 523
imp 520 524
= 139 8
+ 139 1
= 527 11
imp 521 528
imp 526 529
all 530
= 325 8
+ 325 20
= 533 11
imp 196 534
imp 532 535
all 536
all 537
spec 203 156 311
spec 538 1 539
spec 531 346 540
spec 525 465 541
mp 518 542 461
= 1 1
= 1 435
imp 521 545
spec 212 1 438
spec 546 1 547
refl 1
law 549
mp 544 548 550
mp 517 543 551
subst 345 466 346 516 552
subst 345 346 156 464 553
mp 342 343 554
intro 555
mp 318 340 556
mp 151 557 311
mp 151 314 558
intro 559
mp 152 313 560
gen 561
mp 310 311 562
s 9
+ 564 0
= 565 8
imp 566 83
all 567
imp 568 83
imp 569 83
s 139
+ 571 0
= 572 8
imp 573 83
all 574
imp 575 83
imp 576 83
imp 577 245
spec 193 156 311
spec 578 0 579
= 10 564
imp 581 83
all 582
imp 583 83
= 140 571
imp 585 83
all 586
imp 587 83
imp 576 175
imp 588 589
s 156
spec 337 591 338
spec 590 0 592
+ 156 54
= 594 591
spec 582 54 311
+ 9 54
= 597 0
s 54
+ 55 599
= 0 564
= 564 0
+ 54 156
+ 54 9
= 604 0
+ 350 346
+ 54 54
= 607 599
= 606 600
imp 608 609
imp 356 610
= 607 8
= 606 361
imp 612 613
imp 356 614
all 615
= 606 226
imp 612 617
imp 366 618
all 619
all 620
spec 381 54 404
spec 621 54 622
spec 616 599 623
spec 611 0 624
mp 356 625 409
= 607 0
s 353
= 628 156
refl 628
law 630
subst 629 353 54 411 631
addS 54 1
law 633
subst 627 628 599 632 634
mp 608 626 635
= 604 418
imp 347 637
imp 417 638
= 139 0
+ 54 139
= 641 11
imp 640 642
imp 422 643
all 644
spec 428 156 429
spec 645 350 646
spec 639 346 647
mp 414 648 443
mp 518 649 461
subst 605 606 600 636 650
spec 206 156 311
subst 602 603 600 651 652
refl 591
law 654
subst 601 591 600 653 655
+ 346 350
= 657 600
imp 608 658
imp 354 659
= 657 361
imp 612 661
imp 354 662
all 663
= 657 226
imp 612 665
imp 474 666
all 667
all 668
spec 487 54 510
spec 669 54 670
spec 664 599 671
spec 660 0 672
mp 354 673 411
mp 608 674 635
= 597 522
imp 434 676
imp 520 677
+ 139 54
= 679 11
imp 434 680
imp 526 681
all 682
spec 538 54 539
spec 683 346 684
spec 678 350 685
mp 518 686 461
mp 414 687 443
subst 598 657 600 675 688
subst 598 600 591 656 689
mp 595 596 690
intro 691
mp 584 593 692
mp 569 693 311
mp 151 314 694
intro 695
mp 570 580 696
gen 697
mp 241 311 698
spec 182 0 311
spec 181 9 700
s 325
+ 702 0
= 703 8
imp 704 83
all 705
imp 706 83
imp 707 83
= 11 325
imp 709 83
all 710
imp 711 83
imp 708 712
spec 193 9 311
spec 713 0 714
+ 139 8
s 716
+ 717 0
= 718 716
imp 719 83
all 720
imp 721 83
spec 152 10 311
+ 8 571
+ 724 0
= 725 716
imp 726 83
all 727
imp 728 83
= 718 724
imp 730 83
all 731
imp 732 83
s 533
+ 734 0
+ 20 702
= 735 736
imp 737 83
all 738
imp 739 83
+ 736 0
= 741 8
imp 742 83
all 743
imp 744 83
= 735 8
imp 746 83
all 747
imp 748 83
imp 745 749
imp 740 750
s 111
+ 752 96
s 753
+ 754 0
= 755 20
imp 756 83
all 757
imp 758 83
= 755 8
imp 760 83
all 761
imp 762 83
imp 92 763
imp 759 764
all 765
+ 0 564
s 10
spec 109 768 311
spec 766 767 769
spec 751 10 770
+ 768 1
= 772 767
spec 731 1 311
+ 717 1
= 775 0
+ 445 599
+ 55 777
= 0 724
= 724 0
+ 415 1
+ 55 781
+ 51 777
+ 782 783
+ 781 777
= 785 777
+ 208 1
* 54 20
+ 788 599
+ 787 789
= 790 789
+ 55 787
+ 51 789
+ 792 793
+ 55 789
= 794 795
imp 791 796
imp 354 797
* 1 96
+ 799 1
* 54 96
+ 801 599
+ 800 802
= 803 8
+ 55 800
+ 51 802
+ 805 806
= 807 361
imp 804 808
imp 354 809
all 810
* 1 111
+ 812 1
* 54 111
+ 814 599
+ 813 815
= 816 8
+ 55 813
+ 51 815
+ 818 819
= 820 226
imp 817 821
imp 474 822
all 823
all 824
* 1 216
+ 826 1
+ 827 96
= 828 8
+ 55 827
+ 830 480
= 831 226
imp 829 832
imp 474 833
all 834
all 835
all 836
spec 496 781 509
spec 837 777 838
spec 825 54 839
spec 811 777 840
spec 798 0 841
mp 354 842 411
+ 1 599
= 844 599
+ 465 600
= 846 600
imp 845 847
imp 356 848
= 844 8
= 846 361
imp 850 851
imp 356 852
all 853
= 846 226
imp 850 855
imp 366 856
all 857
all 858
+ 1 96
= 860 8
+ 465 374
= 862 226
imp 861 863
imp 366 864
all 865
all 866
all 867
spec 390 1 403
spec 868 599 869
spec 859 54 870
spec 854 599 871
spec 849 8 872
mp 356 873 409
spec 6 599 311
mp 845 874 875
mp 786 843 876
= 564 783
= 0 782
+ 445 787
= 8 880
= 571 0
+ 880 0
= 724 883
imp 882 884
imp 881 885
= 702 0
= 736 11
imp 887 888
imp 40 889
all 890
spec 203 0 311
spec 202 564 892
spec 891 782 893
spec 886 783 894
= 0 880
= 880 0
+ 0 781
+ 8 787
= 899 11
= 787 0
+ 1 1
add0 1
law 903
= 787 2
spec 52 8 311
refl 781
law 907
subst 905 415 1 906 908
subst 901 902 1 904 909
refl 898
law 911
subst 900 781 1 910 912
+ 0 787
= 880 914
refl 782
law 916
subst 915 55 0 452 917
subst 897 898 2 913 918
subst 897 2 0 450 919
subst 896 782 0 920 917
mp 879 895 921
= 641 0
+ 51 416
+ 51 519
+ 924 925
+ 416 519
= 927 777
= 902 1
+ 208 54
+ 788 54
+ 930 931
= 932 789
+ 51 930
+ 51 931
+ 934 935
= 936 793
imp 933 937
imp 929 938
+ 799 54
+ 801 54
+ 940 941
= 942 8
+ 51 940
+ 51 941
+ 944 945
+ 51 8
= 946 947
imp 943 948
imp 929 949
all 950
= 902 20
+ 812 54
+ 814 54
+ 953 954
= 955 8
+ 51 953
+ 51 954
+ 957 958
= 959 226
imp 956 960
imp 952 961
all 962
all 963
+ 826 54
+ 965 96
= 966 8
+ 51 965
+ 968 480
= 969 226
imp 967 970
imp 952 971
all 972
all 973
all 974
+ 382 480
= 976 226
imp 220 977
imp 952 978
all 979
all 980
all 981
all 982
spec 401 1 402
spec 983 416 984
spec 975 519 985
spec 964 1 986
spec 951 777 987
spec 939 0 988
spec 3 1 311
mp 929 989 990
spec 611 8 624
mp 356 992 409
mp 608 993 635
mp 928 991 994
= 9 925
= 54 924
+ 415 930
= 54 998
+ 998 0
= 641 1000
imp 640 1001
imp 999 1002
= 325 0
+ 54 325
= 1005 11
imp 1004 1006
imp 422 1007
all 1008
spec 428 9 429
spec 1009 924 1010
spec 1003 925 1011
spec 437 416 439
= 54 209
imp 434 1014
+ 799 0
= 8 1016
imp 88 1017
all 1018
spec 213 8 311
spec 1019 54 1020
spec 1015 54 1021
mp 433 1022 442
mp 417 1013 1023
mp 997 1012 1024
= 423 0
+ 51 446
+ 924 1027
+ 416 446
= 1029 519
+ 788 1
+ 930 1031
= 1032 931
+ 51 1031
+ 934 1034
= 1035 935
imp 1033 1036
imp 929 1037
+ 801 1
+ 940 1039
= 1040 8
+ 51 1039
+ 944 1042
= 1043 947
imp 1041 1044
imp 929 1045
all 1046
+ 814 1
+ 953 1048
= 1049 8
+ 51 1048
+ 957 1051
= 1052 226
imp 1050 1053
imp 952 1054
all 1055
all 1056
spec 975 446 985
spec 1057 1 1058
spec 1047 519 1059
spec 1038 0 1060
mp 929 1061 990
spec 359 8 407
mp 356 1063 409
mp 354 1064 411
mp 1030 1062 1065
= 8 1027
= 423 1000
imp 196 1068
imp 999 1069
= 96 0
= 372 11
imp 1071 1072
imp 422 1073
all 1074
spec 428 8 429
spec 1075 924 1076
spec 1070 1027 1077
mp 997 1078 1024
+ 415 1031
= 0 1080
= 1080 0
+ 1 8
spec 6 8 311
+ 1 446
+ 1 1031
= 1086 5
= 1031 0
+ 8 1
add0 8
law 1090
= 1031 2
spec 56 8 311
refl 446
law 1094
subst 1092 445 8 1093 1095
subst 1088 1089 8 1091 1096
refl 1085
law 1098
subst 1087 446 8 1097 1099
+ 0 1031
= 1080 1101
spec 52 0 311
refl 1027
law 1104
subst 1102 51 1 1103 1105
subst 1082 1085 1083 1100 1106
subst 1082 1083 8 1084 1107
subst 1081 1027 8 1108 1105
mp 1067 1079 1109
subst 1026 1028 925 1066 1110
spec 206 8 311
subst 640 348 925 1111 1112
mp 996 1025 1113
subst 923 926 783 995 1114
spec 206 9 311
subst 882 604 783 1115 1116
mp 878 922 1117
subst 780 784 778 877 1118
refl 767
law 1120
subst 779 767 778 1119 1121
+ 51 781
+ 778 1123
+ 777 781
= 1125 777
+ 789 787
= 1127 789
+ 51 787
+ 795 1129
= 1130 795
imp 1128 1131
imp 354 1132
+ 802 800
= 1134 8
+ 55 802
+ 51 800
+ 1136 1137
= 1138 361
imp 1135 1139
imp 354 1140
all 1141
+ 815 813
= 1143 8
+ 55 815
+ 51 813
+ 1145 1146
= 1147 226
imp 1144 1148
imp 474 1149
all 1150
all 1151
* 54 216
+ 1153 599
+ 1154 96
= 1155 8
+ 55 1154
+ 1157 480
= 1158 226
imp 1156 1159
imp 474 1160
all 1161
all 1162
all 1163
spec 496 777 509
spec 1164 781 1165
spec 1152 54 1166
spec 1142 777 1167
spec 1133 0 1168
mp 354 1169 411
+ 599 1
= 1171 599
+ 600 465
= 1173 600
imp 1172 1174
imp 354 1175
= 1171 8
= 1173 361
imp 1177 1178
imp 354 1179
all 1180
= 1173 226
imp 1177 1182
imp 474 1183
all 1184
all 1185
+ 599 96
= 1187 8
+ 600 480
= 1189 226
imp 1188 1190
imp 474 1191
all 1192
all 1193
all 1194
spec 496 599 509
spec 1195 1 1196
spec 1186 54 1197
spec 1181 599 1198
spec 1176 8 1199
mp 354 1200 411
spec 3 599 311
mp 1172 1201 1202
mp 1126 1170 1203
= 1 1123
= 768 778
+ 445 789
= 717 1207
+ 1207 0
= 775 1209
imp 521 1210
imp 1208 1211
= 734 8
+ 734 1
= 1214 11
imp 521 1215
imp 1213 1216
all 1217
= 754 8
+ 754 20
= 1220 11
imp 196 1221
imp 1219 1222
all 1223
all 1224
spec 203 768 311
spec 1225 1 1226
spec 1218 778 1227
spec 1212 1123 1228
= 717 0
+ 54 10
+ 54 716
= 1232 0
+ 55 519
+ 924 1234
+ 55 931
+ 934 1236
= 1237 795
imp 933 1238
imp 356 1239
+ 55 941
+ 944 1241
= 1242 361
imp 943 1243
imp 356 1244
all 1245
+ 55 954
+ 957 1247
= 1248 226
imp 956 1249
imp 366 1250
all 1251
all 1252
+ 968 374
= 1254 226
imp 967 1255
imp 366 1256
all 1257
all 1258
all 1259
spec 390 416 403
spec 1260 519 1261
spec 1253 54 1262
spec 1246 777 1263
spec 1240 0 1264
mp 356 1265 409
mp 928 1266 994
= 10 1234
= 716 0
= 1232 1000
imp 1269 1270
imp 999 1271
= 533 0
+ 54 533
= 1274 11
imp 1273 1275
imp 422 1276
all 1277
spec 428 10 429
spec 1278 924 1279
spec 1272 1234 1280
mp 997 1281 1024
+ 925 782
+ 519 781
= 1284 519
+ 931 787
= 1286 931
+ 935 792
= 1288 1236
imp 1287 1289
imp 356 1290
+ 941 800
= 1292 8
+ 945 805
= 1294 361
imp 1293 1295
imp 356 1296
all 1297
+ 954 813
= 1299 8
+ 958 818
= 1301 226
imp 1300 1302
imp 366 1303
all 1304
all 1305
+ 1153 54
+ 1307 96
= 1308 8
+ 51 1307
+ 1310 374
= 1311 226
imp 1309 1312
imp 366 1313
all 1314
all 1315
all 1316
spec 390 519 403
spec 1317 781 1318
spec 1306 54 1319
spec 1298 519 1320
spec 1291 0 1321
mp 356 1322 409
spec 469 8 513
mp 354 1324 411
mp 354 1325 411
mp 1285 1323 1326
+ 415 931
= 139 1328
+ 1328 0
= 716 1330
imp 88 1331
imp 1329 1332
= 752 8
+ 752 20
= 1335 11
imp 196 1336
imp 1334 1337
all 1338
all 1339
spec 203 9 311
spec 1340 0 1341
spec 537 925 1342
spec 1333 782 1343
mp 996 1344 1113
mp 879 1345 921
subst 1269 1283 1234 1327 1346
mp 1268 1282 1347
subst 1233 1235 778 1267 1348
spec 206 10 311
subst 1230 1231 778 1349 1350
mp 1206 1229 1351
= 1 781
spec 546 781 547
= 1 209
imp 521 1355
spec 1019 1 1020
spec 1356 1 1357
mp 544 1358 550
mp 1353 1354 1359
mp 1205 1352 1360
subst 776 1124 778 1204 1361
subst 776 778 767 1122 1362
mp 773 774 1363
intro 1364
mp 733 771 1365
= 28 325
imp 1367 83
all 1368
imp 1369 83
+ 325 8
= 741 1371
imp 1372 83
all 1373
imp 1374 83
imp 707 1375
imp 1370 1376
= 97 752
imp 1378 83
all 1379
imp 1380 83
+ 197 0
+ 752 8
= 1382 1383
imp 1384 83
all 1385
imp 1386 83
imp 92 1387
imp 1381 1388
all 1389
spec 128 0 311
spec 127 9 1391
spec 1390 564 1392
spec 1377 0 1393
mp 245 1394 311
mp 576 1395 311
mp 729 1366 1396
mp 722 723 1397
intro 1398
mp 577 715 1399
mp 245 701 1400
= 10 139
imp 1402 83
all 1403
imp 1404 83
imp 1405 83
spec 192 9 312
+ 8 139
s 1408
+ 1409 0
= 1410 1408
imp 1411 83
all 1412
imp 1413 83
+ 0 9
spec 152 1415 311
+ 139 9
+ 1417 0
= 1418 1408
imp 1419 83
all 1420
imp 1421 83
= 1410 1417
imp 1423 83
all 1424
imp 1425 83
+ 20 325
s 1427
+ 1428 0
+ 325 139
= 1429 1430
imp 1431 83
all 1432
imp 1433 83
+ 1430 0
= 1435 8
imp 1436 83
all 1437
imp 1438 83
= 1429 8
imp 1440 83
all 1441
imp 1442 83
imp 1439 1443
imp 1434 1444
+ 96 752
s 1446
+ 1447 0
= 1448 20
imp 1449 83
all 1450
imp 1451 83
= 1448 8
imp 1453 83
all 1454
imp 1455 83
imp 92 1456
imp 1452 1457
all 1458
+ 9 156
s 1415
spec 109 1461 311
spec 1459 1460 1462
spec 1445 1415 1463
+ 1461 1
= 1465 1460
spec 1424 1 311
+ 1409 1
= 1468 0
= 0 1417
= 1417 0
+ 55 416
+ 925 1472
+ 519 416
= 1474 777
+ 931 930
= 1476 789
+ 55 930
+ 935 1478
= 1479 795
imp 1477 1480
imp 356 1481
+ 941 940
= 1483 8
+ 55 940
+ 945 1485
= 1486 361
imp 1484 1487
imp 356 1488
all 1489
+ 954 953
= 1491 8
+ 55 953
+ 958 1493
= 1494 226
imp 1492 1495
imp 366 1496
all 1497
all 1498
spec 1317 416 1318
spec 1499 54 1500
spec 1490 777 1501
spec 1482 0 1502
mp 356 1503 409
spec 660 8 672
mp 354 1505 411
mp 608 1506 635
mp 1475 1504 1507
= 156 1472
= 1417 1330
imp 347 1510
imp 1329 1511
= 1430 11
imp 640 1513
imp 532 1514
all 1515
spec 1340 156 1341
spec 1516 925 1517
spec 1512 1472 1518
mp 996 1519 1113
+ 924 782
+ 416 781
= 1522 416
+ 930 787
= 1524 930
+ 934 792
= 1526 1478
imp 1525 1527
imp 356 1528
+ 940 800
= 1530 8
+ 944 805
= 1532 361
imp 1531 1533
imp 356 1534
all 1535
+ 953 813
= 1537 8
+ 957 818
= 1539 226
imp 1538 1540
imp 366 1541
all 1542
all 1543
spec 1260 781 1261
spec 1544 54 1545
spec 1536 416 1546
spec 1529 0 1547
mp 356 1548 409
+ 350 465
= 1550 350
imp 354 1551
imp 929 1552
= 1550 947
imp 360 1554
imp 929 1555
all 1556
= 1550 226
imp 360 1558
imp 952 1559
all 1560
all 1561
+ 350 480
= 1563 226
imp 373 1564
imp 952 1565
all 1566
all 1567
all 1568
spec 983 54 984
spec 1569 1 1570
spec 1562 1 1571
spec 1557 54 1572
spec 1553 8 1573
mp 929 1574 990
mp 354 1575 411
mp 1523 1549 1576
= 348 1000
imp 88 1578
imp 999 1579
spec 427 924 430
spec 1580 782 1581
mp 997 1582 1024
mp 879 1583 921
subst 349 1521 1472 1577 1584
subst 347 205 1472 1585 460
mp 1509 1520 1586
subst 1471 1473 778 1508 1587
refl 1460
law 1589
subst 1470 1460 778 1588 1590
= 1461 778
= 1409 1207
= 1468 1209
imp 521 1594
imp 1593 1595
= 1428 8
+ 1428 1
= 1598 11
imp 521 1599
imp 1597 1600
all 1601
= 1447 8
+ 1447 20
= 1604 11
imp 196 1605
imp 1603 1606
all 1607
all 1608
spec 203 1461 311
spec 1609 1 1610
spec 1602 778 1611
spec 1596 1123 1612
= 1409 0
+ 54 1415
+ 54 1408
= 1616 0
= 1415 1234
= 1408 0
= 1616 1000
imp 1619 1620
imp 999 1621
= 1427 0
+ 54 1427
= 1624 11
imp 1623 1625
imp 422 1626
all 1627
spec 428 1415 429
spec 1628 924 1629
spec 1622 1234 1630
mp 997 1631 1024
+ 782 925
+ 781 519
= 1634 519
+ 787 931
= 1636 931
+ 792 935
= 1638 1236
imp 1637 1639
imp 354 1640
+ 800 941
= 1642 8
+ 805 945
= 1644 361
imp 1643 1645
imp 354 1646
all 1647
+ 813 954
= 1649 8
+ 818 958
= 1651 226
imp 1650 1652
imp 474 1653
all 1654
all 1655
spec 837 519 838
spec 1656 54 1657
spec 1648 519 1658
spec 1641 0 1659
mp 354 1660 411
+ 465 346
= 1662 346
imp 356 1663
imp 356 1664
= 355 8
= 1662 361
imp 1666 1667
imp 356 1668
all 1669
= 1662 226
imp 1666 1671
imp 366 1672
all 1673
all 1674
spec 868 54 869
spec 1675 54 1676
spec 1670 54 1677
spec 1665 8 1678
mp 356 1679 409
mp 356 1680 409
mp 1635 1661 1681
= 1408 883
imp 640 1683
imp 881 1684
= 1427 11
imp 1004 1686
imp 40 1687
all 1688
spec 202 9 892
spec 1689 782 1690
spec 1685 925 1691
mp 879 1692 921
mp 996 1693 1113
subst 1619 1633 1234 1682 1694
mp 1618 1632 1695
subst 1617 1235 778 1267 1696
spec 206 1415 311
subst 1614 1615 778 1697 1698
mp 1592 1613 1699
mp 1205 1700 1360
subst 1469 1124 778 1204 1701
subst 1469 778 1460 1591 1702
mp 1466 1467 1703
intro 1704
mp 1426 1464 1705
= 1435 21
imp 1707 83
all 1708
imp 1709 83
imp 175 1710
imp 330 1711
+ 752 0
= 1713 96
imp 1714 83
all 1715
imp 1716 83
+ 1335 0
= 1718 119
imp 1719 83
all 1720
imp 1721 83
imp 92 1722
imp 1717 1723
all 1724
s 216
+ 1726 0
= 1727 96
imp 1728 83
all 1729
imp 1730 83
+ 1726 20
+ 1732 0
= 1733 119
imp 1734 83
all 1735
imp 1736 83
imp 92 1737
imp 1731 1738
all 1739
all 1740
spec 128 9 311
spec 1741 0 1742
spec 1725 156 1743
spec 1712 9 1744
mp 175 1745 311
mp 1405 1746 311
mp 1422 1706 1747
mp 1414 1416 1748
intro 1749
mp 1406 1407 1750
mp 175 1401 1751
intro 1752
intro 1753
gen 1754
gen 1755
mp 250 311 1756
s 197
+ 1758 0
= 1759 119
imp 1760 83
all 1761
imp 1762 83
= 130 1758
imp 1764 83
all 1765
imp 1766 83
= 118 8
imp 1768 83
all 1769
imp 1770 83
= 11 117
imp 1772 83
all 1773
imp 1774 83
= 119 0
imp 1775 1776
imp 1771 1777
spec 182 28 311
spec 1778 251 1779
s 1758
+ 1781 0
= 1782 119
imp 1783 83
all 1784
imp 1785 83
imp 1786 83
s 219
s 1788
+ 1789 0
= 1790 8
imp 1791 83
all 1792
imp 1793 83
imp 1794 83
= 11 1788
imp 1796 83
all 1797
imp 1798 83
imp 1795 1799
spec 193 251 311
spec 1800 28 1801
+ 139 119
s 1803
+ 1804 0
= 1805 1803
imp 1806 83
all 1807
imp 1808 83
+ 9 28
spec 152 1810 311
+ 8 1781
+ 1812 0
= 1813 1803
imp 1814 83
all 1815
imp 1816 83
= 1805 1812
imp 1818 83
all 1819
imp 1820 83
+ 325 117
s 1822
+ 1823 0
+ 20 1789
= 1824 1825
imp 1826 83
all 1827
imp 1828 83
+ 1825 0
= 1830 8
imp 1831 83
all 1832
imp 1833 83
= 1824 8
imp 1835 83
all 1836
imp 1837 83
imp 1834 1838
imp 1829 1839
+ 216 96
+ 752 1841
s 1842
+ 1843 0
= 1844 20
imp 1845 83
all 1846
imp 1847 83
= 1844 8
imp 1849 83
all 1850
imp 1851 83
imp 92 1852
imp 1848 1853
all 1854
s 251
+ 0 1856
s 1810
spec 109 1858 311
spec 1855 1857 1859
spec 1840 1810 1860
+ 1858 1
= 1862 1857
spec 1819 1 311
+ 1804 1
= 1865 0
+ 55 1207
= 0 1812
= 1812 0
+ 415 787
+ 55 1870
+ 51 1207
+ 1871 1872
+ 1870 1207
= 1874 1207
+ 208 800
+ 788 802
+ 1876 1877
= 1878 1877
+ 55 1876
+ 51 1877
+ 1880 1881
+ 55 1877
= 1882 1883
imp 1879 1884
imp 354 1885
+ 799 813
+ 801 815
+ 1887 1888
= 1889 8
+ 55 1887
+ 51 1888
+ 1891 1892
= 1893 361
imp 1890 1894
imp 354 1895
all 1896
+ 812 827
+ 814 1154
+ 1898 1899
= 1900 8
+ 55 1898
+ 51 1899
+ 1902 1903
= 1904 226
imp 1901 1905
imp 474 1906
all 1907
all 1908
* 1 215
+ 1910 1
+ 826 1911
+ 1912 96
= 1913 8
+ 55 1912
+ 1915 480
= 1916 226
imp 1914 1917
imp 474 1918
all 1919
all 1920
all 1921
spec 496 1870 509
spec 1922 1207 1923
spec 1909 54 1924
spec 1897 1207 1925
spec 1886 0 1926
mp 354 1927 411
= 803 802
+ 1137 1136
= 1930 1136
imp 1929 1931
imp 356 1932
+ 1146 1145
= 1934 361
imp 817 1935
imp 356 1936
all 1937
+ 827 1154
= 1939 8
+ 51 827
+ 1941 1157
= 1942 226
imp 1940 1943
imp 366 1944
all 1945
all 1946
+ 1911 96
= 1948 8
+ 51 1911
+ 1950 374
= 1951 226
imp 1949 1952
imp 366 1953
all 1954
all 1955
all 1956
spec 390 787 403
spec 1957 789 1958
spec 1947 54 1959
spec 1938 789 1960
spec 1933 8 1961
mp 356 1962 409
spec 849 20 872
mp 356 1964 409
mp 845 1965 875
mp 791 1963 1966
mp 1875 1928 1967
= 1856 1872
= 0 1871
+ 445 1876
= 8 1971
= 1781 0
+ 1971 0
= 1812 1974
imp 1973 1975
imp 1972 1976
= 1789 0
= 1825 11
imp 1978 1979
imp 40 1980
all 1981
spec 202 1856 892
spec 1982 1871 1983
spec 1977 1872 1984
= 0 1971
= 1971 0
+ 0 1870
+ 8 1876
= 1989 11
= 1876 0
+ 1 787
+ 1 800
= 1993 5
= 800 0
= 800 2
spec 52 20 311
refl 787
law 1998
subst 1996 208 1 1997 1999
subst 1995 902 1 904 2000
refl 1992
law 2002
subst 1994 787 1 2001 2003
+ 0 800
= 1876 2005
refl 1870
law 2007
subst 2006 415 1 906 2008
subst 1991 1992 902 2004 2009
subst 1991 902 1 904 2010
refl 1988
law 2012
subst 1990 1870 1 2011 2013
+ 0 1876
= 1971 2015
refl 1871
law 2017
subst 2016 55 0 452 2018
subst 1987 1988 2 2014 2019
subst 1987 2 0 450 2020
subst 1986 1871 0 2021 2018
mp 1970 1985 2022
+ 54 251
+ 54 1758
= 2025 0
+ 51 998
+ 445 931
+ 51 2028
+ 2027 2029
+ 998 2028
= 2031 1207
+ 208 940
+ 788 941
+ 2033 2034
= 2035 1877
+ 51 2033
+ 51 2034
+ 2037 2038
= 2039 1881
imp 2036 2040
imp 929 2041
+ 799 953
+ 801 954
+ 2043 2044
= 2045 8
+ 51 2043
+ 51 2044
+ 2047 2048
= 2049 947
imp 2046 2050
imp 929 2051
all 2052
+ 812 965
+ 814 1307
+ 2054 2055
= 2056 8
+ 51 2054
+ 51 2055
+ 2058 2059
= 2060 226
imp 2057 2061
imp 952 2062
all 2063
all 2064
+ 1910 54
+ 826 2066
+ 2067 96
= 2068 8
+ 51 2067
+ 2070 480
= 2071 226
imp 2069 2072
imp 952 2073
all 2074
all 2075
all 2076
spec 983 998 984
spec 2077 2028 2078
spec 2065 1 2079
spec 2053 1207 2080
spec 2042 0 2081
mp 929 2082 990
= 942 802
= 1242 1136
imp 2084 2085
imp 356 2086
= 1248 361
imp 956 2088
imp 356 2089
all 2090
+ 965 1307
= 2092 8
+ 55 1307
+ 968 2094
= 2095 226
imp 2093 2096
imp 366 2097
all 2098
all 2099
+ 2066 96
= 2101 8
+ 51 2066
+ 2103 374
= 2104 226
imp 2102 2105
imp 366 2106
all 2107
all 2108
all 2109
spec 390 930 403
spec 2110 931 2111
spec 2100 54 2112
spec 2091 789 2113
spec 2087 8 2114
mp 356 2115 409
spec 611 20 624
mp 356 2117 409
mp 608 2118 635
mp 933 2116 2119
mp 2032 2083 2120
= 251 2029
= 54 2027
+ 415 2033
= 54 2124
= 1758 0
+ 2124 0
= 2025 2127
imp 2126 2128
imp 2125 2129
= 1788 0
+ 54 1788
= 2132 11
imp 2131 2133
imp 422 2134
all 2135
spec 428 251 429
spec 2136 2027 2137
spec 2130 2029 2138
spec 437 998 439
= 54 930
spec 1015 930 1021
= 54 1016
imp 434 2143
+ 812 0
= 8 2145
imp 88 2146
all 2147
spec 213 20 311
spec 2148 54 2149
spec 2144 54 2150
mp 433 2151 442
mp 2141 2142 2152
mp 999 2140 2153
mp 2123 2139 2154
+ 54 21
+ 54 197
= 2157 0
+ 445 1031
+ 51 2159
+ 2027 2160
+ 998 2159
= 2162 2028
+ 788 1039
+ 2033 2164
= 2165 2034
+ 51 2164
+ 2037 2167
= 2168 2038
imp 2166 2169
imp 929 2170
+ 801 1048
+ 2043 2172
= 2173 8
+ 51 2172
+ 2047 2175
= 2176 947
imp 2174 2177
imp 929 2178
all 2179
+ 1153 1
+ 814 2181
+ 2054 2182
= 2183 8
+ 51 2182
+ 2058 2185
= 2186 226
imp 2184 2187
imp 952 2188
all 2189
all 2190
spec 2077 2159 2078
spec 2191 1 2192
spec 2180 2028 2193
spec 2171 0 2194
mp 929 2195 990
= 1040 941
+ 55 1039
+ 944 2198
= 2199 1241
imp 2197 2200
imp 356 2201
+ 55 1048
+ 957 2203
= 2204 361
imp 1050 2205
imp 356 2206
all 2207
+ 965 2181
= 2209 8
+ 55 2181
+ 968 2211
= 2212 226
imp 2210 2213
imp 366 2214
all 2215
all 2216
spec 2110 1031 2111
spec 2217 54 2218
spec 2208 931 2219
spec 2202 8 2220
mp 356 2221 409
spec 359 20 407
mp 356 2223 409
mp 354 2224 411
mp 1033 2222 2225
mp 2163 2196 2226
= 21 2160
= 197 0
= 2157 2127
imp 2229 2230
imp 2125 2231
= 219 0
+ 54 219
= 2234 11
imp 2233 2235
imp 422 2236
all 2237
spec 428 21 429
spec 2238 2027 2239
spec 2232 2160 2240
mp 2123 2241 2154
+ 51 1080
+ 51 880
+ 2243 2244
+ 1080 880
= 2246 2159
+ 208 1039
+ 788 800
+ 2248 2249
= 2250 2164
+ 51 2248
+ 51 2249
+ 2252 2253
= 2254 2167
imp 2251 2255
imp 929 2256
+ 799 1048
+ 801 813
+ 2258 2259
= 2260 8
+ 51 2258
+ 51 2259
+ 2262 2263
= 2264 947
imp 2261 2265
imp 929 2266
all 2267
+ 812 2181
+ 814 827
+ 2269 2270
= 2271 8
+ 51 2269
+ 51 2270
+ 2273 2274
= 2275 226
imp 2272 2276
imp 952 2277
all 2278
all 2279
* 54 215
+ 2281 1
+ 826 2282
+ 2283 96
= 2284 8
+ 51 2283
+ 2286 480
= 2287 226
imp 2285 2288
imp 952 2289
all 2290
all 2291
all 2292
spec 983 1080 984
spec 2293 880 2294
spec 2280 1 2295
spec 2268 2159 2296
spec 2257 0 2297
mp 929 2298 990
+ 1031 787
= 2300 1031
+ 1039 800
= 2302 1039
+ 1042 805
= 2304 2198
imp 2303 2305
imp 356 2306
+ 1048 813
= 2308 8
+ 1051 818
= 2310 361
imp 2309 2311
imp 356 2312
all 2313
+ 2181 827
= 2315 8
+ 51 2181
+ 2317 830
= 2318 226
imp 2316 2319
imp 366 2320
all 2321
all 2322
+ 2282 96
= 2324 8
+ 51 2282
+ 2326 374
= 2327 226
imp 2325 2328
imp 366 2329
all 2330
all 2331
all 2332
spec 390 1031 403
spec 2333 787 2334
spec 2323 54 2335
spec 2314 1031 2336
spec 2307 8 2337
mp 356 2338 409
+ 351 465
= 2340 351
imp 929 2341
imp 354 2342
= 902 8
= 2340 361
imp 2344 2345
imp 354 2346
all 2347
= 2340 226
imp 2344 2349
imp 474 2350
all 2351
all 2352
+ 351 480
= 2354 226
imp 861 2355
imp 474 2356
all 2357
all 2358
all 2359
spec 496 1 509
spec 2360 1 2361
spec 2353 54 2362
spec 2348 1 2363
spec 2343 20 2364
mp 354 2365 411
mp 929 2366 990
mp 2301 2339 2367
mp 2247 2299 2368
= 8 2244
= 20 2243
+ 415 2248
= 96 2372
+ 2372 0
= 197 2374
imp 196 2375
imp 2373 2376
= 111 8
= 219 11
imp 1071 2379
imp 2378 2380
all 2381
= 216 8
+ 216 20
= 2384 11
imp 196 2385
imp 2383 2386
all 2387
all 2388
spec 203 20 311
spec 2389 8 2390
spec 2382 2243 2391
spec 2377 2244 2392
= 0 2372
= 2372 0
+ 1 20
spec 6 20 311
+ 1 1080
+ 1 2248
= 2399 5
= 2248 0
+ 1 1039
= 2402 5
= 1039 0
+ 20 1
add0 20
law 2406
= 1039 2
spec 56 20 311
refl 1031
law 2410
subst 2408 788 20 2409 2411
subst 2404 2405 20 2407 2412
refl 1086
law 2414
subst 2403 1031 20 2413 2415
+ 0 1039
= 2248 2417
refl 1080
law 2419
subst 2418 415 1 906 2420
subst 2401 1086 2396 2416 2421
subst 2401 2396 20 2397 2422
refl 2398
law 2424
subst 2400 1080 20 2423 2425
+ 0 2248
= 2372 2427
refl 2243
law 2429
subst 2428 51 1 1103 2430
subst 2395 2398 2396 2426 2431
subst 2395 2396 20 2397 2432
subst 2394 2243 20 2433 2430
mp 2371 2393 2434
+ 415 2249
= 0 2436
= 2436 0
+ 1 880
+ 1 2249
= 2440 5
= 2249 0
+ 20 800
= 2443 28
refl 899
law 2445
subst 2444 787 1 2001 2446
= 2249 2005
refl 880
law 2449
subst 2448 445 8 1093 2450
subst 2442 899 1089 2447 2451
subst 2442 1089 8 1091 2452
refl 2439
law 2454
subst 2441 880 8 2453 2455
+ 0 2249
= 2436 2457
refl 2244
law 2459
subst 2458 51 1 1103 2460
subst 2438 2439 1083 2456 2461
subst 2438 1083 8 1084 2462
subst 2437 2244 8 2463 2460
mp 2370 2435 2464
subst 2229 2245 2160 2369 2465
mp 2228 2242 2466
subst 2158 2161 2029 2227 2467
spec 206 21 311
subst 2126 2156 2029 2468 2469
mp 2122 2155 2470
subst 2026 2030 1872 2121 2471
spec 206 251 311
subst 1973 2024 1872 2472 2473
mp 1969 2023 2474
subst 1869 1873 1867 1968 2475
refl 1857
law 2477
subst 1868 1857 1867 2476 2478
+ 51 1870
+ 1867 2480
+ 1207 1870
= 2482 1207
+ 1877 1876
= 2484 1877
+ 51 1876
+ 1883 2486
= 2487 1883
imp 2485 2488
imp 354 2489
+ 1888 1887
= 2491 8
+ 55 1888
+ 51 1887
+ 2493 2494
= 2495 361
imp 2492 2496
imp 354 2497
all 2498
+ 1899 1898
= 2500 8
+ 55 1899
+ 51 1898
+ 2502 2503
= 2504 226
imp 2501 2505
imp 474 2506
all 2507
all 2508
+ 2281 599
+ 1153 2510
+ 2511 96
= 2512 8
+ 55 2511
+ 2514 480
= 2515 226
imp 2513 2516
imp 474 2517
all 2518
all 2519
all 2520
spec 496 1207 509
spec 2521 1870 2522
spec 2509 54 2523
spec 2499 1207 2524
spec 2490 0 2525
mp 354 2526 411
= 1134 802
= 1138 1136
imp 2528 2529
imp 354 2530
= 1147 361
imp 1144 2532
imp 354 2533
all 2534
+ 1154 827
= 2536 8
+ 1157 1941
= 2538 226
imp 2537 2539
imp 474 2540
all 2541
all 2542
+ 2510 96
= 2544 8
+ 55 2510
+ 2546 480
= 2547 226
imp 2545 2548
imp 474 2549
all 2550
all 2551
all 2552
spec 496 789 509
spec 2553 787 2554
spec 2543 54 2555
spec 2535 789 2556
spec 2531 8 2557
mp 354 2558 411
spec 1176 20 1199
mp 354 2560 411
mp 1172 2561 1202
mp 1128 2559 2562
mp 2483 2527 2563
= 1 2480
= 1858 1867
+ 445 1877
= 1804 2567
+ 2567 0
= 1865 2569
imp 521 2570
imp 2568 2571
= 1823 8
+ 1823 1
= 2574 11
imp 521 2575
imp 2573 2576
all 2577
= 1843 8
+ 1843 20
= 2580 11
imp 196 2581
imp 2579 2582
all 2583
all 2584
spec 203 1858 311
spec 2585 1 2586
spec 2578 1867 2587
spec 2572 2480 2588
= 1804 0
+ 54 1810
+ 54 1803
= 2592 0
+ 55 2028
+ 2027 2594
+ 55 2034
+ 2037 2596
= 2597 1883
imp 2036 2598
imp 356 2599
+ 55 2044
+ 2047 2601
= 2602 361
imp 2046 2603
imp 356 2604
all 2605
+ 55 2055
+ 2058 2607
= 2608 226
imp 2057 2609
imp 366 2610
all 2611
all 2612
+ 2070 374
= 2614 226
imp 2069 2615
imp 366 2616
all 2617
all 2618
all 2619
spec 390 998 403
spec 2620 2028 2621
spec 2613 54 2622
spec 2606 1207 2623
spec 2600 0 2624
mp 356 2625 409
mp 2032 2626 2120
= 1810 2594
= 1803 0
= 2592 2127
imp 2629 2630
imp 2125 2631
= 1822 0
+ 54 1822
= 2634 11
imp 2633 2635
imp 422 2636
all 2637
spec 428 1810 429
spec 2638 2027 2639
spec 2632 2594 2640
mp 2123 2641 2154
+ 445 930
+ 51 2643
+ 55 1080
+ 2644 2645
+ 2643 1080
= 2647 2028
+ 788 940
+ 2649 2248
= 2650 2034
+ 51 2649
+ 55 2248
+ 2652 2653
= 2654 2596
imp 2651 2655
imp 356 2656
+ 801 953
+ 2658 2258
= 2659 8
+ 51 2658
+ 55 2258
+ 2661 2662
= 2663 361
imp 2660 2664
imp 356 2665
all 2666
+ 814 965
+ 2668 2269
= 2669 8
+ 51 2668
+ 55 2269
+ 2671 2672
= 2673 226
imp 2670 2674
imp 366 2675
all 2676
all 2677
+ 1153 2066
+ 2679 96
= 2680 8
+ 51 2679
+ 2682 374
= 2683 226
imp 2681 2684
imp 366 2685
all 2686
all 2687
all 2688
spec 390 2643 403
spec 2689 1080 2690
spec 2678 54 2691
spec 2667 2028 2692
spec 2657 0 2693
mp 356 2694 409
+ 1485 1042
= 2696 1241
imp 2197 2697
imp 354 2698
+ 1493 1051
= 2700 361
imp 1050 2701
imp 354 2702
all 2703
+ 55 965
+ 2705 2317
= 2706 226
imp 2210 2707
imp 474 2708
all 2709
all 2710
+ 55 2066
+ 2712 480
= 2713 226
imp 2102 2714
imp 474 2715
all 2716
all 2717
all 2718
spec 496 930 509
spec 2719 1031 2720
spec 2711 54 2721
spec 2704 931 2722
spec 2699 8 2723
mp 354 2724 411
mp 1033 2725 2225
mp 2648 2695 2726
= 28 2645
= 9 2644
+ 415 2649
= 139 2730
+ 2730 0
= 1803 2732
imp 1776 2733
imp 2731 2734
= 117 0
= 1822 11
imp 2736 2737
imp 532 2738
all 2739
spec 1340 28 1341
spec 2740 2644 2741
spec 2735 2645 2742
+ 2027 2244
+ 998 880
= 2745 2643
+ 2033 2249
= 2747 2649
+ 2037 2253
= 2749 2652
imp 2748 2750
imp 929 2751
+ 2043 2259
= 2753 8
+ 2047 2263
= 2755 947
imp 2754 2756
imp 929 2757
all 2758
+ 2054 2270
= 2760 8
+ 2058 2274
= 2762 226
imp 2761 2763
imp 952 2764
all 2765
all 2766
spec 2077 880 2078
spec 2767 1 2768
spec 2759 2643 2769
spec 2752 0 2770
mp 929 2771 990
= 1530 940
= 1532 1485
imp 2773 2774
imp 356 2775
= 1539 361
imp 1538 2777
imp 356 2778
all 2779
+ 965 827
= 2781 8
+ 968 830
= 2783 226
imp 2782 2784
imp 366 2785
all 2786
all 2787
spec 2110 787 2111
spec 2788 54 2789
spec 2780 930 2790
spec 2776 8 2791
mp 356 2792 409
spec 1553 20 1573
mp 929 2794 990
mp 354 2795 411
mp 1525 2793 2796
mp 2746 2772 2797
= 423 2127
imp 196 2799
imp 2125 2800
spec 1075 2027 1076
spec 2801 2244 2802
mp 2123 2803 2154
mp 2370 2804 2464
subst 1026 2744 2644 2798 2805
subst 640 348 2644 2806 1112
mp 2729 2743 2807
+ 2243 1871
+ 1080 1870
= 2810 1080
+ 2248 1876
= 2812 2248
+ 2252 1880
= 2814 2653
imp 2813 2815
imp 356 2816
+ 2258 1887
= 2818 8
+ 2262 1891
= 2820 361
imp 2819 2821
imp 356 2822
all 2823
+ 2269 1898
= 2825 8
+ 2273 1902
= 2827 226
imp 2826 2828
imp 366 2829
all 2830
all 2831
+ 2286 374
= 2833 226
imp 2285 2834
imp 366 2835
all 2836
all 2837
all 2838
spec 390 1080 403
spec 2839 1870 2840
spec 2832 54 2841
spec 2824 1080 2842
spec 2817 0 2843
mp 356 2844 409
+ 1042 1137
= 2846 1042
imp 2303 2847
imp 929 2848
+ 1051 1146
= 2850 947
imp 2309 2851
imp 929 2852
all 2853
+ 2317 1941
= 2855 226
imp 2316 2856
imp 952 2857
all 2858
all 2859
+ 2326 480
= 2861 226
imp 2325 2862
imp 952 2863
all 2864
all 2865
all 2866
spec 983 1031 984
spec 2867 787 2868
spec 2860 1 2869
spec 2854 1031 2870
spec 2849 8 2871
mp 929 2872 990
mp 2301 2873 2367
mp 2811 2845 2874
= 119 2374
imp 88 2876
imp 2373 2877
= 117 11
imp 196 2879
imp 2378 2880
all 2881
spec 2389 0 2390
spec 2882 2243 2883
spec 2878 1871 2884
mp 2371 2885 2434
mp 1970 2886 2022
subst 1776 2809 2645 2875 2887
mp 2728 2808 2888
subst 2629 2646 2594 2727 2889
mp 2628 2642 2890
subst 2593 2595 1867 2627 2891
spec 206 1810 311
subst 2590 2591 1867 2892 2893
mp 2566 2589 2894
= 1 1870
spec 546 1870 547
= 1 787
spec 1356 787 1357
= 1 1016
imp 521 2900
spec 2148 1 2149
spec 2901 1 2902
mp 544 2903 550
mp 2898 2899 2904
mp 2896 2897 2905
mp 2565 2895 2906
subst 1866 2481 1867 2564 2907
subst 1866 1867 1857 2479 2908
mp 1863 1864 2909
intro 2910
mp 1821 1861 2911
= 1830 1371
imp 2913 83
all 2914
imp 2915 83
imp 1794 2916
imp 1370 2917
spec 1390 1856 1392
spec 2918 28 2919
spec 94 0 311
spec 93 9 2921
mp 246 2922 311
mp 245 2920 2923
mp 1786 2924 311
mp 1817 2912 2925
mp 1809 1811 2926
intro 2927
mp 1787 1802 2928
mp 1767 1780 2929
s 119
+ 2931 0
= 2932 1758
imp 2933 83
all 2934
imp 2935 83
imp 2936 83
s 117
+ 2938 0
= 2939 8
imp 2940 83
all 2941
imp 2942 83
imp 2943 83
imp 2944 1775
spec 193 28 311
spec 2945 251 2946
+ 8 1758
s 2948
+ 2949 0
= 2950 2948
imp 2951 83
all 2952
imp 2953 83
+ 0 251
spec 152 2955 311
+ 139 2931
+ 2957 0
= 2958 2948
imp 2959 83
all 2960
imp 2961 83
= 2950 2957
imp 2963 83
all 2964
imp 2965 83
+ 20 1788
s 2967
+ 2968 0
+ 325 2938
= 2969 2970
imp 2971 83
all 2972
imp 2973 83
+ 2970 0
= 2975 8
imp 2976 83
all 2977
imp 2978 83
= 2969 8
imp 2980 83
all 2981
imp 2982 83
imp 2979 2983
imp 2974 2984
+ 216 111
s 2986
+ 96 2987
s 2988
+ 2989 0
= 2990 20
imp 2991 83
all 2992
imp 2993 83
= 2990 8
imp 2995 83
all 2996
imp 2997 83
imp 92 2998
imp 2994 2999
all 3000
s 28
+ 9 3002
s 2955
spec 109 3004 311
spec 3001 3003 3005
spec 2985 2955 3006
+ 3004 1
= 3008 3003
spec 2964 1 311
+ 2949 1
= 3011 0
= 0 2957
= 2957 0
+ 55 1328
+ 2644 3015
+ 2643 1328
= 3017 1207
+ 208 941
+ 2649 3019
= 3020 1877
+ 55 3019
+ 2652 3022
= 3023 1883
imp 3021 3024
imp 356 3025
+ 799 954
+ 2658 3027
= 3028 8
+ 55 3027
+ 2661 3030
= 3031 361
imp 3029 3032
imp 356 3033
all 3034
+ 812 1307
+ 2668 3036
= 3037 8
+ 55 3036
+ 2671 3039
= 3040 226
imp 3038 3041
imp 366 3042
all 3043
all 3044
spec 2689 1328 2690
spec 3045 54 3046
spec 3035 1207 3047
spec 3026 0 3048
mp 356 3049 409
+ 1485 945
= 3051 1136
imp 2084 3052
imp 354 3053
+ 1493 958
= 3055 361
imp 956 3056
imp 354 3057
all 3058
+ 2705 1310
= 3060 226
imp 2093 3061
imp 474 3062
all 3063
all 3064
spec 2719 931 2720
spec 3065 54 3066
spec 3059 789 3067
spec 3054 8 3068
mp 354 3069 411
mp 933 3070 2119
mp 3018 3050 3071
= 3002 3015
= 2931 0
= 2957 2732
imp 3074 3075
imp 2731 3076
= 2938 0
= 2970 11
imp 3078 3079
imp 532 3080
all 3081
spec 1340 3002 1341
spec 3082 2644 3083
spec 3077 3015 3084
mp 2729 3085 2807
+ 54 28
+ 54 119
= 3088 0
+ 2027 2645
+ 998 1080
= 3091 1328
+ 2033 2248
= 3093 3019
+ 2037 2653
= 3095 3022
imp 3094 3096
imp 356 3097
+ 2043 2258
= 3099 8
+ 2047 2662
= 3101 361
imp 3100 3102
imp 356 3103
all 3104
+ 2054 2269
= 3106 8
+ 2058 2672
= 3108 226
imp 3107 3109
imp 366 3110
all 3111
all 3112
spec 2620 1080 2621
spec 3113 54 3114
spec 3105 1328 3115
spec 3098 0 3116
mp 356 3117 409
= 1043 945
imp 2197 3119
imp 929 3120
= 1052 947
imp 1050 3122
imp 929 3123
all 3124
+ 968 2317
= 3126 226
imp 2210 3127
imp 952 3128
all 3129
all 3130
+ 2103 480
= 3132 226
imp 2102 3133
imp 952 3134
all 3135
all 3136
all 3137
spec 983 930 984
spec 3138 1031 3139
spec 3131 1 3140
spec 3125 931 3141
spec 3121 8 3142
mp 929 3143 990
mp 1033 3144 2225
mp 3092 3118 3145
= 3088 2127
imp 1776 3147
imp 2125 3148
+ 54 117
= 3150 11
imp 2736 3151
imp 422 3152
all 3153
spec 428 28 429
spec 3154 2027 3155
spec 3149 2645 3156
mp 2123 3157 2154
mp 2728 3158 2888
subst 3089 3090 3015 3146 3159
spec 206 28 311
subst 3074 3087 3015 3160 3161
mp 3073 3086 3162
subst 3014 3016 1867 3072 3163
refl 3003
law 3165
subst 3013 3003 1867 3164 3166
= 3004 1867
= 2949 2567
= 3011 2569
imp 521 3170
imp 3169 3171
= 2968 8
+ 2968 1
= 3174 11
imp 521 3175
imp 3173 3176
all 3177
= 2989 8
+ 2989 20
= 3180 11
imp 196 3181
imp 3179 3182
all 3183
all 3184
spec 203 3004 311
spec 3185 1 3186
spec 3178 1867 3187
spec 3172 2480 3188
= 2949 0
+ 54 2955
+ 54 2948
= 3192 0
= 2955 2594
= 2948 0
= 3192 2127
imp 3195 3196
imp 2125 3197
= 2967 0
+ 54 2967
= 3200 11
imp 3199 3201
imp 422 3202
all 3203
spec 428 2955 429
spec 3204 2027 3205
spec 3198 2594 3206
mp 2123 3207 2154
+ 1871 2029
+ 1870 2028
= 3210 2028
+ 1876 2034
= 3212 2034
+ 1880 2038
= 3214 2596
imp 3213 3215
imp 354 3216
+ 1887 2044
= 3218 8
+ 1891 2048
= 3220 361
imp 3219 3221
imp 354 3222
all 3223
+ 1898 2055
= 3225 8
+ 1902 2059
= 3227 226
imp 3226 3228
imp 474 3229
all 3230
all 3231
spec 1922 2028 1923
spec 3232 54 3233
spec 3224 2028 3234
spec 3217 0 3235
mp 354 3236 411
= 1642 941
+ 1137 1241
= 3239 1241
imp 3238 3240
imp 356 3241
+ 1146 1247
= 3243 361
imp 1650 3244
imp 356 3245
all 3246
+ 827 1307
= 3248 8
+ 1941 2094
= 3250 226
imp 3249 3251
imp 366 3252
all 3253
all 3254
spec 1957 931 1958
spec 3255 54 3256
spec 3247 931 3257
spec 3242 8 3258
mp 356 3259 409
spec 1665 20 1678
mp 356 3261 409
mp 356 3262 409
mp 1637 3260 3263
mp 3211 3237 3264
= 2948 1974
imp 2126 3266
imp 1972 3267
= 2967 11
imp 2131 3269
imp 40 3270
all 3271
spec 202 251 892
spec 3272 1871 3273
spec 3268 2029 3274
mp 1970 3275 2022
mp 2122 3276 2470
subst 3195 3209 2594 3265 3277
mp 3194 3208 3278
subst 3193 2595 1867 2627 3279
spec 206 2955 311
subst 3190 3191 1867 3280 3281
mp 3168 3189 3282
mp 2565 3283 2906
subst 3012 2481 1867 2564 3284
subst 3012 1867 3003 3167 3285
mp 3009 3010 3286
intro 3287
mp 2966 3007 3288
= 2975 21
imp 3290 83
all 3291
imp 3292 83
imp 2943 3293
imp 330 3294
spec 1725 3002 1743
spec 3295 251 3296
imp 640 334
spec 94 9 311
spec 3298 0 3299
= 0 8
refl 0
law 3302
subst 3301 0 9 311 3303
mp 347 3300 3304
mp 175 3297 3305
mp 2936 3306 311
mp 2962 3289 3307
mp 2954 2956 3308
intro 3309
mp 2937 2947 3310
mp 1763 2930 3311
intro 3312
gen 3313
gen 3314
gen 3315
mp 256 311 3316
+ 20 96
s 3318
+ 3319 0
+ 8 96
= 3320 3321
imp 3322 83
all 3323
imp 3324 83
+ 3321 0
= 3326 3319
imp 3327 83
all 3328
imp 3329 83
+ 20 111
+ 3331 0
= 3332 8
imp 3333 83
all 3334
imp 3335 83
= 11 3331
imp 3337 83
all 3338
imp 3339 83
= 3321 0
imp 3340 3341
imp 3336 3342
spec 182 45 311
spec 3343 258 3344
s 3319
+ 3346 0
= 3347 3321
imp 3348 83
all 3349
imp 3350 83
imp 3351 83
+ 96 111
s 3353
s 3354
+ 3355 0
= 3356 8
imp 3357 83
all 3358
imp 3359 83
imp 3360 83
= 11 3354
imp 3362 83
all 3363
imp 3364 83
imp 3361 3365
spec 193 258 311
spec 3366 45 3367
+ 139 3321
s 3369
+ 3370 0
= 3371 3369
imp 3372 83
all 3373
imp 3374 83
+ 9 45
spec 152 3376 311
+ 8 3346
+ 3378 0
= 3379 3369
imp 3380 83
all 3381
imp 3382 83
= 3371 3378
imp 3384 83
all 3385
imp 3386 83
+ 325 3331
s 3388
+ 3389 0
+ 20 3355
= 3390 3391
imp 3392 83
all 3393
imp 3394 83
+ 3391 0
= 3396 8
imp 3397 83
all 3398
imp 3399 83
= 3390 8
imp 3401 83
all 3402
imp 3403 83
imp 3400 3404
imp 3395 3405
+ 96 216
+ 752 3407
s 3408
+ 3409 0
= 3410 20
imp 3411 83
all 3412
imp 3413 83
= 3410 8
imp 3415 83
all 3416
imp 3417 83
imp 92 3418
imp 3414 3419
all 3420
s 258
+ 0 3422
s 3376
spec 109 3424 311
spec 3421 3423 3425
spec 3406 3376 3426
+ 3424 1
= 3428 3423
spec 3385 1 311
+ 3370 1
= 3431 0
= 0 3378
= 3378 0
= 3422 1872
= 3346 0
= 3378 1974
imp 3436 3437
imp 1972 3438
= 3355 0
= 3391 11
imp 3440 3441
imp 40 3442
all 3443
spec 202 3422 892
spec 3444 1871 3445
spec 3439 1872 3446
mp 1970 3447 2022
+ 54 258
+ 54 3319
= 3450 0
= 258 2029
= 3319 0
= 3450 2127
imp 3453 3454
imp 2125 3455
= 3354 0
+ 54 3354
= 3458 11
imp 3457 3459
imp 422 3460
all 3461
spec 428 258 429
spec 3462 2027 3463
spec 3456 2029 3464
mp 2123 3465 2154
+ 54 257
+ 54 3318
= 3468 0
= 257 2160
= 3318 0
= 3468 2127
imp 3471 3472
imp 2125 3473
= 3353 0
+ 54 3353
= 3476 11
imp 3475 3477
imp 422 3478
all 3479
spec 428 257 429
spec 3480 2027 3481
spec 3474 2160 3482
mp 2123 3483 2154
+ 2244 2243
+ 880 1080
= 3486 2159
+ 2249 2248
= 3488 2164
+ 2253 2252
= 3490 2167
imp 3489 3491
imp 929 3492
+ 2259 2258
= 3494 8
+ 2263 2262
= 3496 947
imp 3495 3497
imp 929 3498
all 3499
+ 2270 2269
= 3501 8
+ 2274 2273
= 3503 226
imp 3502 3504
imp 952 3505
all 3506
all 3507
+ 1153 1911
+ 3509 96
= 3510 8
+ 51 3509
+ 3512 480
= 3513 226
imp 3511 3514
imp 952 3515
all 3516
all 3517
all 3518
spec 983 880 984
spec 3519 1080 3520
spec 3508 1 3521
spec 3500 2159 3522
spec 3493 0 3523
mp 929 3524 990
+ 787 1031
= 3526 1031
+ 800 1039
= 3528 1039
+ 805 1042
= 3530 2198
imp 3529 3531
imp 354 3532
+ 813 1048
= 3534 8
+ 818 1051
= 3536 361
imp 3535 3537
imp 354 3538
all 3539
+ 827 2181
= 3541 8
+ 830 2317
= 3543 226
imp 3542 3544
imp 474 3545
all 3546
all 3547
+ 55 1911
+ 3549 480
= 3550 226
imp 1949 3551
imp 474 3552
all 3553
all 3554
all 3555
spec 496 787 509
spec 3556 1031 3557
spec 3548 54 3558
spec 3540 1031 3559
spec 3533 8 3560
mp 354 3561 411
+ 465 351
= 3563 351
imp 929 3564
imp 356 3565
= 3563 361
imp 2344 3567
imp 356 3568
all 3569
= 3563 226
imp 2344 3571
imp 366 3572
all 3573
all 3574
spec 868 1 869
spec 3575 54 3576
spec 3570 1 3577
spec 3566 20 3578
mp 356 3579 409
mp 929 3580 990
mp 3527 3562 3581
mp 3487 3525 3582
= 20 2436
+ 2436 0
= 3318 3585
imp 1071 3586
imp 3584 3587
= 111 0
= 3353 11
imp 3589 3590
imp 195 3591
all 3592
all 2882
spec 203 8 311
spec 3594 20 3595
spec 3593 2244 3596
spec 3588 2243 3597
mp 2370 3598 2464
mp 2371 3599 2434
subst 3471 3485 2160 3583 3600
mp 3470 3484 3601
subst 3469 2161 2029 2227 3602
spec 206 257 311
subst 3453 3467 2029 3603 3604
mp 3452 3466 3605
subst 3451 2030 1872 2121 3606
spec 206 258 311
subst 3436 3449 1872 3607 3608
mp 3435 3448 3609
subst 3434 1873 1867 1968 3610
refl 3423
law 3612
subst 3433 3423 1867 3611 3613
= 3424 1867
= 3370 2567
= 3431 2569
imp 521 3617
imp 3616 3618
= 3389 8
+ 3389 1
= 3621 11
imp 521 3622
imp 3620 3623
all 3624
= 3409 8
+ 3409 20
= 3627 11
imp 196 3628
imp 3626 3629
all 3630
all 3631
spec 203 3424 311
spec 3632 1 3633
spec 3625 1867 3634
spec 3619 2480 3635
= 3370 0
+ 54 3376
+ 54 3369
= 3639 0
= 3376 2594
= 3369 0
= 3639 2127
imp 3642 3643
imp 2125 3644
= 3388 0
+ 54 3388
= 3647 11
imp 3646 3648
imp 422 3649
all 3650
spec 428 3376 429
spec 3651 2027 3652
spec 3645 2594 3653
mp 2123 3654 2154
= 45 2645
= 3369 2732
imp 3341 3657
imp 2731 3658
= 3331 0
= 3388 11
imp 3660 3661
imp 532 3662
all 3663
spec 1340 45 1341
spec 3664 2644 3665
spec 3659 2645 3666
mp 2729 3667 2807
+ 1871 2243
+ 1870 1080
= 3670 1080
+ 1876 2248
= 3672 2248
+ 1880 2252
= 3674 2653
imp 3673 3675
imp 354 3676
+ 1887 2258
= 3678 8
+ 1891 2262
= 3680 361
imp 3679 3681
imp 354 3682
all 3683
+ 1898 2269
= 3685 8
+ 1902 2273
= 3687 226
imp 3686 3688
imp 474 3689
all 3690
all 3691
spec 1922 1080 1923
spec 3692 54 3693
spec 3684 1080 3694
spec 3677 0 3695
mp 354 3696 411
+ 1137 1042
= 3698 1042
imp 3529 3699
imp 929 3700
+ 1146 1051
= 3702 947
imp 3535 3703
imp 929 3704
all 3705
+ 1941 2317
= 3707 226
imp 3542 3708
imp 952 3709
all 3710
all 3711
+ 1950 480
= 3713 226
imp 1949 3714
imp 952 3715
all 3716
all 3717
all 3718
spec 983 787 984
spec 3719 1031 3720
spec 3712 1 3721
spec 3706 1031 3722
spec 3701 8 3723
mp 929 3724 990
mp 3527 3725 3581
mp 3671 3697 3726
= 3321 1974
imp 1071 3728
imp 1972 3729
= 3331 11
imp 3589 3731
imp 40 3732
all 3733
spec 202 20 892
spec 3734 1871 3735
spec 3730 2243 3736
mp 1970 3737 2022
mp 2371 3738 2434
subst 3341 3669 2645 3727 3739
mp 3656 3668 3740
subst 3642 2646 2594 2727 3741
mp 3641 3655 3742
subst 3640 2595 1867 2627 3743
spec 206 3376 311
subst 3637 3638 1867 3744 3745
mp 3615 3636 3746
mp 2565 3747 2906
subst 3432 2481 1867 2564 3748
subst 3432 1867 3423 3614 3749
mp 3429 3430 3750
intro 3751
mp 3387 3427 3752
= 3396 1371
imp 3754 83
all 3755
imp 3756 83
imp 3360 3757
imp 1370 3758
spec 1390 3422 1392
spec 3759 45 3760
mp 245 3761 2923
mp 3351 3762 311
mp 3383 3753 3763
mp 3375 3377 3764
intro 3765
mp 3352 3368 3766
mp 3330 3345 3767
s 3321
+ 3769 0
= 3770 3319
imp 3771 83
all 3772
imp 3773 83
imp 3774 83
s 3331
+ 3776 0
= 3777 8
imp 3778 83
all 3779
imp 3780 83
imp 3781 83
imp 3782 3340
spec 193 45 311
spec 3783 258 3784
+ 8 3319
s 3786
+ 3787 0
= 3788 3786
imp 3789 83
all 3790
imp 3791 83
+ 0 258
spec 152 3793 311
+ 139 3769
+ 3795 0
= 3796 3786
imp 3797 83
all 3798
imp 3799 83
= 3788 3795
imp 3801 83
all 3802
imp 3803 83
+ 20 3354
s 3805
+ 3806 0
+ 325 3776
= 3807 3808
imp 3809 83
all 3810
imp 3811 83
+ 3808 0
= 3813 8
imp 3814 83
all 3815
imp 3816 83
= 3807 8
imp 3818 83
all 3819
imp 3820 83
imp 3817 3821
imp 3812 3822
+ 111 216
s 3824
+ 96 3825
s 3826
+ 3827 0
= 3828 20
imp 3829 83
all 3830
imp 3831 83
= 3828 8
imp 3833 83
all 3834
imp 3835 83
imp 92 3836
imp 3832 3837
all 3838
s 45
+ 9 3840
s 3793
spec 109 3842 311
spec 3839 3841 3843
spec 3823 3793 3844
+ 3842 1
= 3846 3841
spec 3802 1 311
+ 3787 1
= 3849 0
= 0 3795
= 3795 0
= 3840 3015
= 3769 0
= 3795 2732
imp 3854 3855
imp 2731 3856
= 3776 0
= 3808 11
imp 3858 3859
imp 532 3860
all 3861
spec 1340 3840 1341
spec 3862 2644 3863
spec 3857 3015 3864
mp 2729 3865 2807
+ 54 45
+ 54 3321
= 3868 0
= 3868 2127
imp 3341 3870
imp 2125 3871
+ 54 3331
= 3873 11
imp 3660 3874
imp 422 3875
all 3876
spec 428 45 429
spec 3877 2027 3878
spec 3872 2645 3879
mp 2123 3880 2154
mp 3656 3881 3740
subst 3869 3090 3015 3146 3882
spec 206 45 311
subst 3854 3867 3015 3883 3884
mp 3853 3866 3885
subst 3852 3016 1867 3072 3886
refl 3841
law 3888
subst 3851 3841 1867 3887 3889
= 3842 1867
= 3787 2567
= 3849 2569
imp 521 3893
imp 3892 3894
= 3806 8
+ 3806 1
= 3897 11
imp 521 3898
imp 3896 3899
all 3900
= 3827 8
+ 3827 20
= 3903 11
imp 196 3904
imp 3902 3905
all 3906
all 3907
spec 203 3842 311
spec 3908 1 3909
spec 3901 1867 3910
spec 3895 2480 3911
= 3787 0
+ 54 3793
+ 54 3786
= 3915 0
= 3793 2594
= 3786 0
= 3915 2127
imp 3918 3919
imp 2125 3920
= 3805 0
+ 54 3805
= 3923 11
imp 3922 3924
imp 422 3925
all 3926
spec 428 3793 429
spec 3927 2027 3928
spec 3921 2594 3929
mp 2123 3930 2154
= 3786 1974
imp 3453 3932
imp 1972 3933
= 3805 11
imp 3457 3935
imp 40 3936
all 3937
spec 202 258 892
spec 3938 1871 3939
spec 3934 2029 3940
mp 1970 3941 2022
mp 3452 3942 3605
subst 3918 3209 2594 3265 3943
mp 3917 3931 3944
subst 3916 2595 1867 2627 3945
spec 206 3793 311
subst 3913 3914 1867 3946 3947
mp 3891 3912 3948
mp 2565 3949 2906
subst 3850 2481 1867 2564 3950
subst 3850 1867 3841 3890 3951
mp 3847 3848 3952
intro 3953
mp 3804 3845 3954
= 3813 21
imp 3956 83
all 3957
imp 3958 83
imp 3781 3959
imp 330 3960
spec 1725 3840 1743
spec 3961 258 3962
mp 175 3963 3305
mp 3774 3964 311
mp 3800 3955 3965
mp 3792 3794 3966
intro 3967
mp 3775 3785 3968
mp 3325 3768 3969
intro 3970
gen 3971
gen 3972
gen 3973
mp 263 311 3974
= 565 20
imp 3976 83
all 3977
imp 3978 83
imp 3979 83
spec 578 8 579
+ 258 0
= 3982 257
imp 3983 83
all 3984
imp 3985 83
spec 152 16 311
+ 20 564
+ 3988 0
= 3989 257
imp 3990 83
all 3991
imp 3992 83
= 3982 3988
imp 3994 83
all 3995
imp 3996 83
+ 96 571
= 3320 3998
imp 3999 83
all 4000
imp 4001 83
+ 3998 0
= 4003 8
imp 4004 83
all 4005
imp 4006 83
= 3320 8
imp 4008 83
all 4009
imp 4010 83
imp 4007 4011
imp 4002 4012
+ 3354 0
= 4014 20
imp 4015 83
all 4016
imp 4017 83
= 4014 8
imp 4019 83
all 4020
imp 4021 83
imp 92 4022
imp 4018 4023
all 4024
+ 8 591
s 16
spec 109 4027 311
spec 4025 4026 4028
spec 4013 16 4029
+ 4027 54
= 4031 4026
spec 3995 54 311
+ 258 54
= 4034 0
= 0 3988
= 3988 0
+ 415 599
+ 55 4038
+ 1027 4039
+ 446 4038
= 4041 777
+ 208 599
+ 1031 4043
= 4044 789
+ 55 4043
+ 1034 4046
= 4047 795
imp 4045 4048
imp 356 4049
+ 799 599
+ 1039 4051
= 4052 8
+ 55 4051
+ 1042 4054
= 4055 361
imp 4053 4056
imp 356 4057
all 4058
+ 812 599
+ 1048 4060
= 4061 8
+ 55 4060
+ 1051 4063
= 4064 226
imp 4062 4065
imp 366 4066
all 4067
all 4068
+ 2181 96
= 4070 8
+ 2317 374
= 4072 226
imp 4071 4073
imp 366 4074
all 4075
all 4076
all 4077
spec 390 446 403
spec 4078 4038 4079
spec 4069 54 4080
spec 4059 777 4081
spec 4050 0 4082
mp 356 4083 409
+ 51 599
+ 351 4085
= 4086 600
imp 845 4087
imp 354 4088
= 4086 361
imp 850 4090
imp 354 4091
all 4092
= 4086 226
imp 850 4094
imp 474 4095
all 4096
all 4097
spec 2360 599 2361
spec 4098 54 4099
spec 4093 599 4100
spec 4089 8 4101
mp 354 4102 411
mp 845 4103 875
mp 4042 4084 4104
= 591 4039
= 20 1080
+ 1080 0
= 3988 4108
imp 602 4109
imp 4107 4110
= 3998 11
imp 882 4112
imp 195 4113
all 4114
spec 3594 591 3595
spec 4115 1027 4116
spec 4111 4039 4117
mp 1067 4118 1109
+ 924 1472
+ 416 416
= 4121 4038
+ 930 930
= 4123 4043
+ 934 1478
= 4125 4046
imp 4124 4126
imp 356 4127
+ 940 940
= 4129 8
+ 944 1485
= 4131 361
imp 4130 4132
imp 356 4133
all 4134
+ 953 953
= 4136 8
+ 957 1493
= 4138 226
imp 4137 4139
imp 366 4140
all 4141
all 4142
spec 1260 416 1261
spec 4143 54 4144
spec 4135 4038 4145
spec 4128 0 4146
mp 356 4147 409
+ 350 350
= 4149 4085
imp 608 4150
imp 929 4151
= 4149 947
imp 612 4153
imp 929 4154
all 4155
= 4149 226
imp 612 4157
imp 952 4158
all 4159
all 4160
spec 1569 54 1570
spec 4161 1 4162
spec 4156 599 4163
spec 4152 8 4164
mp 929 4165 990
mp 608 4166 635
mp 4122 4148 4167
= 604 1000
imp 347 4169
imp 999 4170
spec 645 924 646
spec 4171 1472 4172
mp 997 4173 1024
mp 1509 4174 1586
subst 605 4120 4039 4168 4175
subst 602 603 4039 4176 652
mp 4106 4119 4177
subst 4037 4040 778 4105 4178
refl 4026
law 4180
subst 4036 4026 778 4179 4181
+ 1234 924
+ 1236 934
= 4184 795
imp 1477 4185
imp 354 4186
+ 1241 944
= 4188 361
imp 1484 4189
imp 354 4190
all 4191
+ 1247 957
= 4193 226
imp 1492 4194
imp 474 4195
all 4196
all 4197
+ 2094 480
= 4199 226
imp 1309 4200
imp 474 4201
all 4202
all 4203
all 4204
spec 496 519 509
spec 4205 416 4206
spec 4198 54 4207
spec 4192 777 4208
spec 4187 0 4209
mp 354 4210 411
mp 1475 4211 1507
= 4027 1234
= 258 2028
+ 2028 0
= 4034 4215
imp 434 4216
imp 4214 4217
= 3319 8
+ 3319 54
= 4220 11
imp 434 4221
imp 4219 4222
all 4223
= 3354 8
+ 3354 20
= 4226 11
imp 196 4227
imp 4225 4228
all 4229
all 4230
spec 203 4027 311
spec 4231 54 4232
spec 4224 1234 4233
spec 4218 924 4234
= 258 0
+ 54 16
= 3467 0
+ 55 446
+ 924 4239
+ 55 1031
+ 934 4241
= 4242 1236
imp 1033 4243
imp 356 4244
= 2199 361
imp 1041 4246
imp 356 4247
all 4248
= 2204 226
imp 1050 4250
imp 366 4251
all 4252
all 4253
spec 1260 446 1261
spec 4254 54 4255
spec 4249 519 4256
spec 4245 0 4257
mp 356 4258 409
mp 1030 4259 1065
= 16 4239
= 257 0
= 3467 1000
imp 4262 4263
imp 999 4264
= 3468 11
imp 3471 4266
imp 422 4267
all 4268
spec 428 16 429
spec 4269 924 4270
spec 4265 4239 4271
mp 997 4272 1024
+ 782 1027
+ 781 446
= 4275 446
+ 792 1034
= 4277 4241
imp 3527 4278
imp 354 4279
= 3528 8
= 3530 361
imp 4281 4282
imp 354 4283
all 4284
= 3536 226
imp 3535 4286
imp 474 4287
all 4288
all 4289
spec 837 446 838
spec 4290 54 4291
spec 4285 446 4292
spec 4280 0 4293
mp 354 4294 411
spec 3566 8 3578
mp 356 4296 409
mp 929 4297 990
mp 4276 4295 4298
= 257 883
imp 196 4300
imp 881 4301
= 3318 11
imp 1071 4303
imp 40 4304
all 4305
spec 202 8 892
spec 4306 782 4307
spec 4302 1027 4308
mp 879 4309 921
mp 1067 4310 1109
subst 4262 4274 4239 4299 4311
mp 4261 4273 4312
subst 4238 4240 1234 4260 4313
spec 206 16 311
subst 4236 4237 1234 4314 4315
mp 4213 4235 4316
mp 997 4317 1024
subst 4035 4183 778 4212 4318
subst 4035 778 4026 4182 4319
mp 4032 4033 4320
intro 4321
mp 3997 4030 4322
= 4003 21
imp 4324 83
all 4325
imp 4326 83
imp 576 4327
imp 101 4328
+ 216 0
= 4330 96
imp 4331 83
all 4332
imp 4333 83
+ 2384 0
= 4335 119
imp 4336 83
all 4337
imp 4338 83
imp 92 4339
imp 4334 4340
all 4341
all 4342
spec 128 8 311
spec 4343 0 4344
spec 126 591 4345
spec 4329 8 4346
mp 92 4347 311
mp 3979 4348 311
mp 3993 4323 4349
mp 3986 3987 4350
intro 4351
mp 3980 3981 4352
intro 4353
gen 4354
gen 4355
mp 270 311 4356
+ 3318 0
= 4358 3321
imp 4359 83
all 4360
imp 4361 83
+ 275 0
= 4363 21
imp 4364 83
all 4365
imp 4366 83
= 112 20
imp 4368 83
all 4369
imp 4370 83
imp 4367 4371
all 4372
spec 137 8 311
spec 4373 0 4374
spec 135 20 4375
= 112 3321
imp 4377 83
all 4378
imp 4379 83
= 4358 111
imp 4381 83
all 4382
imp 4383 83
+ 3353 0
= 4385 216
imp 4386 83
all 4387
imp 4388 83
= 4330 8
imp 4390 83
all 4391
imp 4392 83
= 4385 8
imp 4394 83
all 4395
imp 4396 83
imp 4393 4397
imp 4389 4398
+ 3824 0
= 4400 20
imp 4401 83
all 4402
imp 4403 83
= 4400 8
imp 4405 83
all 4406
imp 4407 83
imp 92 4408
imp 4404 4409
all 4410
spec 109 257 311
spec 4411 96 4412
spec 4399 45 4413
= 257 96
imp 3471 4397
spec 94 257 311
spec 4416 96 4417
mp 272 311 311
= 0 197
+ 0 96
= 97 4421
spec 18 20 311
spec 4422 8 4423
refl 21
law 4425
subst 4420 21 257 4424 4426
subst 3471 21 96 4419 4427
mp 4415 4418 4428
mp 4384 4414 4429
= 130 3321
imp 4431 83
all 4432
imp 4433 83
= 4330 117
imp 4435 83
all 4436
imp 4437 83
imp 1771 4393
imp 4438 4439
+ 215 0
= 4441 20
imp 4442 83
all 4443
imp 4444 83
= 4441 8
imp 4446 83
all 4447
imp 4448 83
imp 92 4449
imp 4445 4450
all 4451
spec 109 96 311
spec 4452 28 4453
spec 4440 45 4454
mp 283 4455 311
= 28 45
imp 1776 1771
spec 94 28 311
spec 4458 45 4459
spec 4422 0 4423
mp 4457 4460 4461
mp 4434 4456 4462
mp 4380 4430 4463
mp 4362 4376 4464
mp 92 311 4465
intro 4466
+ 8 111
= 3332 4468
imp 4469 83
all 4470
imp 4471 83
spec 135 96 4375
= 97 4468
imp 4474 83
all 4475
imp 4476 83
= 3332 96
imp 4478 83
all 4479
imp 4480 83
+ 3407 0
= 4482 111
imp 4483 83
all 4484
imp 4485 83
= 112 8
imp 4487 83
all 4488
imp 4489 83
= 4482 8
imp 4491 83
all 4492
imp 4493 83
imp 4490 4494
imp 4486 4495
+ 111 215
+ 4497 0
= 4498 20
imp 4499 83
all 4500
imp 4501 83
= 4498 8
imp 4503 83
all 4504
imp 4505 83
imp 92 4506
imp 4502 4507
all 4508
spec 109 3321 311
spec 4509 20 4510
spec 4496 4421 4511
= 3321 20
imp 3660 4494
spec 94 3321 311
spec 4514 20 4515
= 0 117
+ 0 111
= 112 4518
spec 18 96 311
spec 4519 8 4520
refl 119
law 4522
subst 4517 119 3321 4521 4523
subst 3660 119 20 311 4524
mp 4513 4516 4525
mp 4481 4512 4526
= 4363 4468
imp 4528 83
all 4529
imp 4530 83
= 112 2384
imp 4532 83
all 4533
imp 4534 83
= 4335 8
imp 4536 83
all 4537
imp 4538 83
imp 4539 4490
imp 4535 4540
= 4330 20
imp 4542 83
all 4543
imp 4544 83
imp 92 4393
imp 4545 4546
all 4547
spec 109 20 311
spec 4548 97 4549
spec 4541 4421 4550
mp 279 4551 311
= 275 0
imp 4553 4539
spec 94 97 311
spec 4554 4421 4555
spec 4519 0 4520
mp 4422 4556 4557
mp 4531 4552 4558
mp 4477 4527 4559
mp 4472 4473 4560
mp 92 311 4561
intro 4562
mp 272 4467 4563
intro 4564
dne 4565
intro 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
gen 4572
mp 290 4357 4573
intro 4574
mp 293 3975 4575
intro 4576
mp 296 3317 4577
intro 4578
mp 299 1757 4579
intro 4580
mp 302 699 4581
intro 4582
mp 305 563 4583
intro 4584
intro 4585
v n7
* 4587 8
+ 4588 216
* 215 8
+ 4590 111
+ 4589 4591
= 4592 0
* 217 0
+ 4594 219
+ 4587 215
* 4596 8
+ 4597 2986
= 4598 0
+ 70 219
* 96 8
+ 4601 2986
+ 4601 0
= 4602 4603
refl 4600
law 4605
subst 4604 219 8 311 4606
+ 64 2986
= 4598 4608
refl 4595
law 4610
subst 4609 217 20 311 4611
subst 4599 4600 226 4607 4612
* 0 216
* 0 215
+ 4615 3353
+ 4614 4616
= 0 4598
+ 4614 4615
+ 4619 3353
* 8 215
* 8 4587
+ 4621 4622
+ 4623 0
+ 4622 0
+ 4621 4625
= 4624 4626
* 20 4587
+ 4628 8
+ 4629 0
+ 4628 11
= 4630 4631
all 4632
spec 26 4614 311
spec 4633 4615 4634
spec 4627 3353 4635
+ 4619 219
+ 4623 2986
= 4638 4624
+ 0 216
= 4330 4640
spec 18 111 311
spec 4641 96 4642
refl 4637
law 4644
subst 4639 219 3353 4643 4645
+ 0 2986
= 4598 4647
= 4597 0
+ 216 215
* 4650 0
+ 215 4587
* 4652 8
= 4653 0
+ 223 221
+ 4590 4588
= 4656 0
+ 4614 221
+ 4621 4588
+ 4621 0
= 4659 4660
* 4587 0
* 0 4587
= 4662 4663
spec 66 215 311
spec 4664 0 4665
refl 4658
law 4667
subst 4661 221 4615 4666 4668
+ 0 4588
= 4656 4670
= 221 4615
spec 66 216 311
spec 4672 0 4673
refl 4655
law 4675
subst 4671 223 4614 4674 4676
subst 4657 4658 4619 4669 4677
* 4652 0
+ 221 4662
= 4679 4680
+ 4587 8
* 4682 0
+ 4662 59
= 4683 4684
all 4685
spec 80 216 311
spec 4686 215 4687
spec 4681 0 4688
subst 4654 4655 4619 4678 4689
= 4597 64
+ 4587 0
+ 0 4587
= 4692 4693
spec 18 215 311
spec 4694 216 4695
refl 4594
law 4697
subst 4691 217 4650 4696 4698
subst 4649 4651 4619 4690 4699
subst 4648 4594 4619 4700 4611
subst 4599 4637 4620 4646 4701
subst 4599 4620 4617 4636 4702
subst 4618 4595 4617 4703 4611
+ 4615 111
+ 4614 96
+ 4705 4706
+ 4622 216
+ 4621 111
+ 4708 4709
= 4710 0
+ 4614 3353
+ 4615 4712
+ 4622 4660
= 4714 4626
v n8
* 20 4716
+ 4717 11
+ 4717 0
+ 8 4719
= 4718 4720
all 4721
spec 37 4615 311
spec 4722 4614 4723
spec 4715 3353 4724
+ 111 4706
+ 4615 4726
+ 216 4709
+ 4622 4728
= 4729 4625
= 4728 0
+ 4614 219
+ 4621 2986
= 4733 4660
refl 4732
law 4735
subst 4734 219 3353 4643 4736
+ 216 4660
+ 4621 4330
= 4738 4739
+ 215 11
+ 8 4441
= 4741 4742
all 4743
spec 37 111 311
spec 4744 4614 4745
spec 4740 96 4746
subst 4731 4732 4712 4737 4747
refl 4727
law 4749
subst 4730 4726 4712 4748 4750
+ 4708 0
+ 4622 4330
= 4752 4753
+ 4717 8
+ 4755 0
= 4756 4718
all 4757
spec 26 4615 311
spec 4758 111 4759
spec 4754 4706 4760
subst 4711 4727 4713 4751 4761
subst 4711 4713 4617 4725 4762
+ 4705 224
+ 4708 4591
= 4765 4752
= 4591 4518
refl 224
law 4768
subst 4767 223 4614 4674 4769
refl 4764
law 4771
subst 4766 224 4706 4770 4772
+ 0 4591
= 4592 4774
= 4589 4640
refl 222
law 4777
subst 4776 221 4615 4666 4778
refl 225
law 4780
subst 4775 222 4705 4779 4781
subst 4593 4764 4707 4773 4782
subst 4593 4707 4617 4763 4783
subst 4593 4617 4595 4704 4784
subst 4593 4595 226 4613 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
gen 4792
gen 4793
gen 4794
mp 236 4586 4795
intro 4796
+ 799 8
= 0 4798
= 4798 0
spec 6 0 311
= 4798 16
refl 209
law 4803
subst 4802 208 1 1997 4804
subst 4800 5 0 4801 4805
subst 4799 209 0 4806 4804
subst 196 0 209 4807 311
intro 4808
gen 4809
gen 4810
gen 4811
mp 214 4797 4812
intro 4813
+ 0 54
spec 18 0 311
spec 17 54 4816
+ 8 54
= 0 4818
= 4818 0
s 2
s 1089
= 4822 156
refl 4821
law 4824
subst 4823 2 0 450 4825
addS 0 1
law 4827
subst 4820 4821 156 4826 4828
refl 4815
law 4830
subst 4819 4815 156 4829 4831
subst 347 4815 205 4817 4832
gen 4833
mp 207 4814 4834
intro 4835
= 3318 28
refl 257
law 4838
subst 4837 20 0 311 4839
= 219 4421
refl 197
law 4842
subst 4841 96 8 311 4843
subst 2233 257 11 4840 4844
intro 4845
intro 4846
gen 4847
gen 4848
gen 4849
gen 4850
mp 204 4836 4851
intro 4852
imp 167 83
spec 189 0 311
spec 188 8 4855
mp 4854 4856 311
mp 175 311 4857
intro 4858
dne 4859
intro 4860
gen 4861
gen 4862
mp 194 4853 4863
intro 4864
imp 3301 83
spec 178 0 311
spec 177 8 4867
imp 105 83
= 11 96
imp 4870 83
all 4871
imp 4872 83
imp 4869 4873
spec 169 8 311
spec 4874 0 4875
mp 163 4876 311
mp 167 4868 4877
imp 196 105
spec 94 8 311
spec 4879 0 4880
subst 3301 0 8 311 3303
mp 88 4881 4882
mp 92 311 4883
intro 4884
mp 4866 4878 4885
intro 4886
gen 4887
gen 4888
mp 190 4865 4889
intro 4890
= 140 20
imp 4892 83
all 4893
imp 4894 83
spec 152 8 311
= 1713 20
imp 4897 83
all 4898
imp 4899 83
= 1713 8
imp 4901 83
all 4902
imp 4903 83
imp 92 4904
imp 4900 4905
all 4906
spec 109 9 311
spec 4907 0 4908
spec 336 8 4909
imp 196 83
imp 4911 334
imp 105 4912
spec 178 8 311
spec 4913 0 4914
mp 92 4915 311
mp 171 4916 311
mp 175 4910 4917
mp 167 4918 311
mp 4895 4896 4919
intro 4920
dne 4921
intro 4922
intro 4923
gen 4924
gen 4925
mp 183 4891 4926
intro 4927
spec 161 0 311
mp 155 4929 311
spec 1715 0 311
= 1383 0
= 0 96
subst 4517 119 20 311 4523
refl 20
law 4935
subst 4933 20 119 4934 4936
= 1383 112
= 0 20
refl 8
law 4940
subst 4939 8 156 311 4941
+ 54 4421
+ 96 156
+ 111 9
= 0 4945
= 4945 0
+ 96 205
+ 111 348
= 4949 0
+ 54 97
+ 54 275
= 4952 205
refl 4951
law 4954
subst 4953 97 4421 4557 4955
+ 111 205
+ 54 112
= 4957 4958
+ 216 11
+ 8 4330
= 4960 4961
all 4962
spec 37 96 311
spec 4963 54 4964
spec 4959 0 4965
subst 4950 4951 4943 4956 4966
= 4945 112
refl 4944
law 4969
subst 4968 156 205 4833 4970
subst 4947 4948 4943 4967 4971
subst 4946 4944 4943 4972 4970
+ 372 0
+ 54 111
+ 4975 8
= 4976 0
+ 4975 0
= 4978 4958
+ 348 0
+ 54 11
= 4980 4981
all 4982
spec 26 54 311
spec 4983 96 4984
spec 4979 0 4985
subst 4977 4951 4943 4956 4986
= 1383 16
= 752 0
+ 96 54
spec 4519 54 4520
+ 111 54
= 0 4992
= 4992 0
+ 96 1
s 4995
+ 111 1
s 4997
= 4998 156
add0 96
law 5000
refl 4996
law 5002
subst 4999 4995 96 5001 5003
addS 96 1
law 5005
subst 4994 4996 325 5004 5006
refl 4990
law 5008
subst 4993 4990 325 5007 5009
subst 4989 4990 372 4991 5010
refl 326
law 5012
subst 4988 325 372 5011 5013
subst 4932 4974 4943 4987 5014
subst 4932 4943 4944 4973 5015
subst 4938 156 8 4942 5016
subst 4932 119 20 4937 5017
mp 327 4931 5018
intro 5019
mp 1717 311 5020
intro 5021
gen 5022
mp 159 4930 5023
intro 5024
dne 5025
mp 330 311 5026
intro 5027
= 96 97
subst 3301 0 1 311 3303
= 0 4995
refl 2405
law 5032
subst 5031 2405 20 2407 5033
subst 5029 1 0 5030 5034
subst 1071 28 8 311 5035
mp 40 311 5036
intro 5037
dne 5038
mp 330 311 5039
intro 5040
mp 155 5028 5041
intro 5042
dne 5043
mp 330 311 5044
intro 5045
gen 5046
mp 91 311 5047
intro 5048
dne 5049
intro 5050
intro 5051
gen 5052
gen 5053
mp 179 4928 5054
intro 5055
imp 191 245
all 5057
imp 169 5058
all 5059
imp 86 83
= 11 1
imp 5062 83
all 5063
imp 5064 83
imp 5061 5065
all 5066
ind 169
spec 86 0 311
mp 86 311 5069
intro 5070
dne 5071
intro 5072
gen 5073
mp 5067 5068 5074
= 11 752
imp 5076 83
all 5077
imp 5078 83
spec 146 0 311
spec 145 20 5080
imp 4490 83
= 11 111
imp 5083 83
all 5084
imp 5085 83
imp 5082 5086
spec 5087 0 311
= 1713 9
imp 5089 83
all 5090
imp 5091 83
imp 4490 5092
spec 146 20 311
spec 5093 0 5094
mp 105 5095 311
subst 4904 156 8 4942 5096
mp 330 311 5097
intro 5098
mp 4869 5088 5099
mp 4873 5081 5100
subst 5079 156 8 4942 5101
mp 1370 311 5102
intro 5103
gen 5104
mp 159 4930 5105
intro 5106
dne 5107
mp 245 311 5108
intro 5109
spec 86 9 311
subst 712 1 0 5030 5111
mp 245 311 5112
intro 5113
mp 155 5110 5114
intro 5115
dne 5116
intro 5117
gen 5118
intro 5119
gen 5120
mp 5060 5075 5121
mp 170 5056 5122
intro 5123
= 156 1
imp 5125 83
= 9 156
imp 5127 83
all 5128
imp 5129 83
imp 5126 5130
imp 161 5131
all 5132
imp 544 83
= 1 156
imp 5135 83
all 5136
imp 5137 83
imp 5134 5138
ind 161
mp 544 311 550
intro 5141
dne 5142
intro 5143
mp 5139 5140 5144
= 156 156
spec 5128 0 311
mp 5146 5147 463
intro 5148
intro 5149
intro 5150
gen 5151
mp 5133 5145 5152
mp 162 5124 5153
intro 5154
nz 0
law 5156
+ 8 156
= 5158 1089
= 1415 2
= 9 1
imp 5160 5161
+ 0 139
= 5163 16
imp 5164 526
all 5165
spec 49 156 311
spec 5166 1 5167
spec 5162 8 5168
+ 20 9
= 5170 0
= 0 2405
refl 1089
law 5173
subst 5172 1089 8 1091 5174
subst 1269 8 1089 5175 311
= 0 716
+ 423 8
= 5178 0
= 2156 205
spec 18 8 311
spec 4457 0 5181
refl 4981
law 5183
subst 5180 11 16 5182 5184
+ 423 0
= 5186 3087
spec 4983 8 4984
spec 5187 0 5188
subst 5179 4981 4237 5185 5189
= 716 16
spec 4457 54 5181
+ 20 54
= 0 5193
= 5193 0
s 2405
= 5196 156
refl 4822
law 5198
subst 5197 1089 8 1091 5199
addS 8 1
law 5201
subst 5195 4822 9 5200 5202
refl 4818
law 5204
subst 5194 4818 9 5203 5205
subst 640 4818 348 5192 5206
refl 10
law 5208
subst 5191 9 348 5207 5209
subst 1269 4980 4237 5190 5210
subst 5177 10 4237 5211 5209
+ 8 205
+ 20 348
= 5214 0
+ 20 205
= 5216 3087
+ 96 11
+ 8 97
= 5218 5219
all 5220
spec 37 8 311
spec 5221 54 5222
spec 5217 0 5223
subst 5215 4981 4237 5185 5224
= 5170 28
refl 5158
law 5227
subst 5226 156 205 4833 5228
subst 5171 5213 4237 5225 5229
subst 5171 4237 10 5212 5230
subst 5171 10 1089 5176 5231
mp 5159 5169 5232
mp 5125 5157 5233
mp 83 311 5234
intro 5235
gen 5236
mp 150 311 5237
intro 5238
dne 5239
intro 5240
gen 5241
mp 153 5155 5242
intro 5243
= 326 139
imp 5245 83
all 5246
imp 5247 83
spec 5246 0 311
= 1371 156
= 0 119
refl 28
law 5252
subst 5251 28 8 311 5253
subst 4939 8 28 5254 4941
= 1371 0
= 0 2931
+ 45 54
+ 3321 54
= 5259 0
+ 0 423
= 5213 4981
spec 37 0 311
spec 36 54 5263
spec 5262 20 5264
+ 0 5193
+ 8 4990
= 5267 11
spec 4422 54 4423
refl 5266
law 5270
subst 5268 5193 423 5269 5271
= 3326 5219
spec 26 0 311
spec 25 20 5274
spec 5273 54 5275
subst 5260 5266 5261 5272 5276
subst 5260 5261 3867 5265 5277
= 0 5259
+ 45 1
s 5280
+ 3321 1
s 5282
= 5283 156
add0 45
law 5285
refl 5281
law 5287
subst 5284 5280 45 5286 5288
addS 45 1
law 5290
subst 5260 5281 3840 5289 5291
refl 5258
law 5293
subst 5279 5258 3840 5292 5294
= 2931 156
refl 3002
law 5297
subst 5296 28 45 4461 5298
subst 3074 3840 5258 5295 5299
subst 3074 5258 3867 5278 5300
subst 5257 3002 3867 5301 5298
+ 372 8
= 5303 0
= 3088 205
refl 3087
law 5306
subst 5305 28 45 4461 5307
= 4974 4951
spec 4983 20 4984
spec 5309 0 5310
subst 5304 3087 3867 5308 5311
= 1371 16
= 0 4990
= 4990 0
= 4996 156
refl 5196
law 5317
subst 5316 2405 20 2407 5318
addS 20 1
law 5320
subst 5315 5196 139 5319 5321
refl 5193
law 5323
subst 5314 5193 139 5322 5324
subst 1004 5193 423 5269 5325
refl 140
law 5327
subst 5313 139 423 5326 5328
subst 5256 5186 3867 5312 5329
subst 5256 3867 3002 5302 5330
subst 5250 28 8 5255 5331
mp 141 5249 5332
intro 5333
mp 5248 311 5334
intro 5335
gen 5336
mp 91 311 5337
intro 5338
dne 5339
intro 5340
gen 5341
gen 5342
mp 147 5244 5343
intro 5344
spec 114 0 311
+ 97 8
= 5347 21
= 4363 97
= 275 96
imp 5349 5350
= 4335 11
= 2384 8
imp 5352 5353
all 5354
spec 43 97 311
spec 5355 20 5356
spec 5351 8 5357
+ 275 20
= 5359 0
+ 0 3321
+ 117 8
= 0 5362
= 5362 0
+ 3331 8
= 5365 0
+ 8 4421
spec 5221 0 5222
spec 35 96 5368
+ 20 275
= 5370 28
refl 5219
law 5372
subst 5371 97 4421 4557 5373
+ 20 112
= 3332 5375
= 130 5218
all 5377
spec 26 8 311
spec 5378 96 5379
spec 5376 0 5380
subst 5366 5219 5367 5374 5381
subst 5366 5367 5361 5369 5382
= 5362 16
refl 130
law 5385
subst 5384 119 3321 4521 5386
subst 5364 3326 5361 5383 5387
subst 5363 130 5361 5388 5386
+ 4421 8
+ 4468 20
= 5391 0
+ 0 119
+ 8 117
= 5394 11
refl 5393
law 5396
subst 5395 119 3321 4521 5397
+ 4468 0
+ 8 112
= 5399 5400
spec 25 96 5274
spec 5401 8 5402
subst 5392 5393 5361 5398 5403
= 5359 45
refl 5347
law 5406
subst 5405 97 4421 4557 5407
subst 5360 5390 5361 5404 5408
subst 5360 5361 130 5389 5409
subst 5360 130 21 311 5410
mp 5348 5358 5411
mp 98 5346 5412
intro 5413
mp 116 311 5414
intro 5415
gen 5416
mp 133 311 5417
intro 5418
dne 5419
intro 5420
gen 5421
gen 5422
gen 5423
mp 138 5345 5424
intro 5425
+ 1841 0
= 5427 117
imp 5428 83
all 5429
imp 5430 83
+ 215 111
+ 5432 0
= 5433 1841
imp 5434 83
all 5435
imp 5436 83
+ 1841 11
= 5438 117
spec 5435 11 311
+ 5432 21
= 5441 4421
+ 216 8
= 0 216
+ 215 20
= 0 5445
refl 5443
law 5447
subst 5446 5443 111 311 5448
refl 111
law 5450
subst 5444 111 5443 5449 5451
+ 5445 0
= 5441 5453
= 0 275
refl 97
law 5456
subst 5455 97 20 311 5457
subst 4933 20 97 5458 4936
= 5441 0
+ 8 3407
+ 0 5461
+ 5443 97
+ 5445 275
= 0 5464
= 5464 0
+ 8 216
+ 5467 4421
+ 20 215
+ 5469 4468
= 5470 0
+ 0 3407
+ 8 5472
spec 35 3407 5368
+ 216 4421
+ 8 5475
+ 215 4468
+ 20 5477
= 5478 28
= 5477 0
+ 0 1841
+ 8 5432
= 5482 11
+ 0 215
= 4441 5484
spec 18 216 311
spec 5485 96 5486
refl 5481
law 5488
subst 5483 1841 3407 5487 5489
+ 4587 11
+ 8 4692
= 5491 5492
all 5493
spec 37 216 311
spec 5494 0 5495
spec 4743 96 5496
subst 5480 5481 5472 5490 5497
refl 5476
law 5499
subst 5479 5475 5472 5498 5500
+ 5469 0
+ 20 4441
= 5502 5503
spec 5378 216 5379
spec 5504 4421 5505
subst 5471 5476 5473 5501 5506
subst 5471 5473 5462 5474 5507
+ 5467 97
+ 5469 275
= 5510 5502
refl 5509
law 5512
subst 5511 97 4421 4557 5513
+ 0 275
= 5464 5515
spec 5485 8 5486
refl 5463
law 5518
subst 5516 5443 5467 5517 5519
subst 5466 5509 5468 5514 5520
subst 5466 5468 5462 5508 5521
subst 5465 5463 5462 5522 5519
+ 3407 16
+ 4497 257
= 5525 0
+ 0 5467
+ 96 5527
+ 8 5469
+ 111 5529
= 5530 0
+ 96 5467
+ 0 5532
+ 111 5469
+ 8 5534
= 5535 11
+ 111 28
= 5537 5375
spec 4963 8 4964
spec 5538 216 5539
refl 5533
law 5541
subst 5536 5532 5461 5540 5542
+ 111 11
= 5544 5400
spec 4963 0 4964
spec 5545 5467 5546
subst 5531 5533 5462 5543 5547
+ 216 16
+ 96 5549
+ 215 257
+ 111 5551
= 5552 112
= 5551 0
+ 0 5443
+ 8 5445
= 5556 11
refl 5555
law 5558
subst 5557 5443 5467 5517 5559
spec 4743 8 5496
subst 5554 5555 5527 5560 5561
refl 5550
law 5563
subst 5553 5549 5527 5562 5564
+ 111 4441
= 4498 5566
+ 5443 0
= 5568 4960
all 5569
spec 26 96 311
spec 5570 216 5571
spec 5567 16 5572
subst 5526 5550 5528 5565 5573
subst 5526 5528 5462 5548 5574
+ 3407 11
+ 4497 21
= 5577 4498
refl 5576
law 5579
subst 5578 11 16 5182 5580
+ 0 21
= 5441 5582
refl 5438
law 5584
subst 5583 1841 3407 5487 5585
subst 5460 5576 5524 5581 5586
subst 5460 5524 5462 5575 5587
subst 5460 5462 5463 5523 5588
subst 5454 97 20 5459 5589
subst 5442 5443 111 5452 5590
mp 5439 5440 5591
intro 5592
mp 5437 311 5593
intro 5594
gen 5595
mp 100 311 5596
intro 5597
dne 5598
mp 5431 311 5599
intro 5600
gen 5601
mp 115 311 5602
intro 5603
dne 5604
intro 5605
intro 5606
gen 5607
gen 5608
gen 5609
gen 5610
mp 129 5426 5611
intro 5612
= 5544 20
spec 4332 11 311
+ 216 21
= 5616 0
= 5616 16
= 0 111
= 0 2384
refl 275
law 5621
subst 5620 275 96 311 5622
refl 96
law 5624
subst 5619 96 275 5623 5625
+ 0 4468
+ 2384 8
= 0 5628
= 5628 0
+ 20 216
+ 5631 8
= 5632 0
+ 8 4518
spec 35 111 5368
+ 20 5443
= 5636 28
spec 4641 0 4642
refl 5400
law 5639
subst 5637 112 4518 5638 5640
+ 5631 0
+ 20 4330
= 5642 5643
spec 5378 111 5379
spec 5644 0 5645
subst 5633 5400 5634 5641 5646
subst 5633 5634 5627 5635 5647
= 5628 16
spec 4641 8 4642
refl 4363
law 5651
subst 5649 275 4468 5650 5652
subst 5630 5399 5627 5648 5653
subst 5629 4363 5627 5654 5652
+ 111 16
+ 216 257
= 5657 0
+ 8 2384
= 5659 11
refl 5515
law 5661
subst 5660 275 4468 5650 5662
spec 4744 0 4745
spec 4962 8 5664
subst 5658 5515 5627 5663 5665
= 5616 4330
refl 5544
law 5668
subst 5667 11 16 5182 5669
subst 5617 5656 5627 5666 5670
subst 5617 5627 4363 5655 5671
subst 5618 275 96 5626 5672
subst 5617 97 20 5459 5673
mp 5614 5615 5674
intro 5675
mp 4334 311 5676
intro 5677
gen 5678
mp 100 311 5679
intro 5680
dne 5681
mp 4371 311 5682
intro 5683
gen 5684
mp 100 311 5685
intro 5686
dne 5687
intro 5688
intro 5689
gen 5690
gen 5691
gen 5692
mp 110 5613 5693
intro 5694
= 1089 0
spec 90 1 311
= 2405 0
subst 5698 8 0 311 1091
mp 5696 5697 5699
intro 5700
intro 5701
gen 5702
gen 5703
mp 95 5695 5704
intro 5705
spec 84 0 311
mp 6 5707 4801
intro 5708
gen 5709
mp 87 5706 5710
intro 5711
* 197 8
= 5713 0
* 0 21
* 8 197
= 5716 0
* 0 20
+ 5718 64
* 8 96
* 8 20
+ 5720 5721
= 5722 0
+ 70 64
+ 4601 5721
= 5725 4603
spec 66 0 311
spec 65 8 5727
refl 5724
law 5729
subst 5726 64 59 5728 5730
+ 0 5721
= 5722 5732
spec 65 20 5727
refl 5719
law 5735
subst 5733 5718 70 5734 5736
subst 5723 5724 77 5731 5737
* 8 97
+ 5720 59
= 5739 5740
spec 74 0 311
spec 73 20 5742
spec 5741 8 5743
subst 5717 5719 77 5738 5744
* 197 0
* 0 197
= 5746 5747
spec 66 21 311
spec 5748 0 5749
subst 5714 5715 77 5745 5750
gen 5751
gen 5752
gen 5753
mp 81 5712 5754
intro 5755
* 20 5158
* 20 156
+ 69 5758
= 5757 5759
imp 72 5760
all 5761
* 8 2
* 8 1
+ 59 5764
= 5763 5765
ind 72
* 20 1089
= 5768 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5772 5773
* 20 1
= 0 5775
mul0 8
law 5777
refl 5764
law 5779
subst 5776 5764 1 5778 5780
refl 5771
law 5782
subst 5774 1 5764 5781 5783
= 0 5772
add0 59
law 5786
subst 5785 5771 59 5787 5783
subst 5770 5771 5765 5784 5788
= 5768 70
refl 5763
law 5791
subst 5790 2 0 450 5792
subst 5769 59 5765 5789 5793
mp 5766 5767 5794
* 96 5170
= 5796 0
* 20 12
* 96 251
= 5799 0
+ 68 20
* 96 21
+ 5802 96
= 5803 0
+ 71 20
* 96 20
+ 5806 4601
+ 5807 96
= 5808 0
+ 70 20
+ 69 5810
+ 4601 96
+ 5806 5812
+ 5806 0
= 5813 5814
* 96 9
= 0 5816
mulS 20 0
law 5818
refl 5758
law 5820
subst 5817 5758 5810 5819 5821
refl 5811
law 5823
subst 5815 5810 5758 5822 5824
+ 5807 0
+ 5806 4603
= 5826 5827
* 111 96
+ 5829 8
+ 5830 0
+ 5829 11
= 5831 5832
all 5833
spec 26 69 311
spec 5834 70 5835
spec 5828 20 5836
subst 5809 5811 5759 5825 5837
= 5803 4421
refl 5801
law 5840
subst 5839 68 71 311 5841
subst 5804 5805 5759 5838 5842
mulS 20 11
law 5844
subst 5800 5801 5759 5843 5845
* 96 0
= 5796 5847
addS 8 0
law 5849
refl 5757
law 5851
subst 5848 5158 12 5850 5852
subst 5797 5798 5759 5846 5853
intro 5854
gen 5855
mp 5762 5795 5856
gen 5857
gen 5858
mp 75 5756 5859
intro 5860
* 8 156
* 156 8
= 5862 5863
imp 65 5864
all 5865
* 0 1
= 5867 51
ind 65
= 5764 0
= 0 415
refl 51
law 5872
subst 5871 51 1 1103 5873
mul0 0
law 5875
subst 5870 1 51 5874 5876
mp 5868 5869 5877
* 20 9
= 5879 0
+ 59 8
+ 69 20
= 5882 0
+ 64 8
* 9 20
= 0 5885
spec 62 0 311
spec 61 8 5887
refl 5863
law 5889
subst 5886 5863 5884 5888 5890
= 5882 45
refl 5881
law 5893
subst 5892 59 64 311 5894
subst 5883 5884 5863 5891 5895
mulS 8 0
law 5897
subst 5880 5881 5863 5896 5898
intro 5899
gen 5900
mp 5866 5878 5901
gen 5902
mp 67 5861 5903
intro 5904
* 9 156
+ 5862 156
= 5906 5907
imp 61 5908
all 5909
* 156 1
+ 5867 1
= 5911 5912
ind 61
* 9 1
= 5915 0
+ 5764 1
= 0 5917
add0 5867
law 5919
refl 5912
law 5921
subst 5918 5912 5867 5920 5922
= 0 5764
refl 5867
law 5925
subst 5924 5867 1 5876 5926
subst 521 5867 5912 5923 5927
mul0 156
law 5929
subst 5916 1 5912 5928 5930
mp 5913 5914 5931
* 139 9
= 5933 0
+ 58 9
* 139 8
+ 5936 139
= 5937 0
+ 60 9
+ 69 8
+ 5940 139
= 5941 0
+ 60 8
s 5943
+ 5940 20
s 5945
= 5946 0
+ 5881 0
s 5948
+ 5882 8
s 5950
= 5951 0
+ 5881 156
+ 5882 9
= 5954 1415
= 0 5879
refl 5862
law 5957
subst 5956 5862 5881 5898 5958
refl 5953
law 5960
subst 5955 5881 5862 5959 5961
= 0 5954
addS 5881 0
law 5964
subst 5963 5953 5949 5965 5961
subst 5952 5953 5907 5962 5966
= 5946 156
+ 5940 0
+ 5773 8
= 5969 5970
+ 5806 8
+ 5972 0
+ 5814 8
= 5973 5974
all 5975
spec 32 59 311
spec 5976 0 5977
spec 5971 8 5978
refl 5944
law 5980
subst 5968 5943 5948 5979 5981
subst 5947 5949 5907 5967 5982
addS 60 8
law 5984
subst 5942 5944 5907 5983 5985
= 5937 5163
refl 5935
law 5988
subst 5987 58 60 311 5989
subst 5938 5939 5907 5986 5990
mulS 9 0
law 5992
subst 5934 5935 5907 5991 5993
intro 5994
gen 5995
mp 5910 5932 5996
gen 5997
mp 63 5905 5998
intro 5999
* 54 156
= 6001 156
imp 56 6002
all 6003
* 54 1
= 6005 1
ind 56
mul0 54
law 6008
mp 6006 6007 6009
* 54 9
= 6011 0
= 519 0
s 351
s 446
= 6015 0
s 55
s 445
= 6018 156
refl 6017
law 6020
subst 6019 55 0 311 6021
= 6015 156
add0 55
law 6024
refl 6014
law 6026
subst 6023 351 55 6025 6027
subst 6016 6017 156 6022 6028
addS 55 1
law 6030
subst 6013 6014 156 6029 6031
mulS 54 0
law 6033
subst 6012 346 156 6032 6034
intro 6035
gen 6036
mp 6004 6010 6037
mp 57 6000 6038
intro 6039
* 1 156
= 6041 1
imp 52 6042
all 6043
* 1 1
= 6045 1
ind 52
mul0 1
law 6048
mp 6046 6047 6049
* 1 9
= 6051 0
= 781 0
add0 51
law 6054
subst 6053 51 1 311 6055
mulS 1 0
law 6057
subst 6052 465 1 6056 6058
intro 6059
gen 6060
mp 6044 6050 6061
mp 53 6040 6062
intro 6063
= 97 28
= 96 20
imp 6065 6066
= 112 11
imp 6068 2378
all 6069
spec 43 20 311
spec 6070 8 6071
spec 6067 0 6072
spec 17 8 4816
subst 3341 16 11 6074 311
subst 1776 45 11 6075 4461
mp 39 6073 6076
intro 6077
gen 6078
gen 6079
gen 6080
mp 50 6064 6081
intro 6082
+ 20 156
= 6084 5158
imp 6085 40
imp 41 6086
all 6087
= 1089 2
imp 6089 88
ind 41
subst 5698 2 0 450 311
subst 196 1089 0 6092 5175
intro 6093
mp 6090 6091 6094
= 3002 12
inj 28 11
law 6097
+ 96 9
= 6099 0
subst 6100 5158 12 5850 311
= 0 6099
addS 20 0
law 6103
refl 6084
law 6105
subst 6102 6084 3002 6104 6106
subst 3074 6084 12 6101 6107
mp 6096 6098 6108
mp 39 311 6109
intro 6110
intro 6111
gen 6112
mp 6088 6095 6113
gen 6114
gen 6115
mp 44 6083 6116
intro 6117
+ 96 21
= 6119 0
+ 197 8
= 6121 0
+ 257 0
+ 20 97
= 4358 6124
spec 5378 20 5379
spec 6125 0 6126
= 6121 16
refl 22
law 6129
subst 6128 21 257 4424 6130
subst 6122 6123 34 6127 6131
= 0 6121
+ 96 28
= 1382 6134
= 4363 5544
all 6136
spec 26 20 311
spec 6137 8 6138
spec 6135 0 6139
subst 6133 22 23 6140 6130
subst 6120 22 34 6132 6141
gen 6142
gen 6143
gen 6144
mp 38 6118 6145
intro 6146
+ 20 16
+ 119 20
= 0 6149
spec 6137 0 6138
spec 5377 8 6151
refl 29
law 6153
subst 6150 29 6148 6152 6154
= 6119 97
refl 23
law 6157
subst 6156 11 16 5182 6158
subst 6120 6148 29 6155 6159
subst 6122 23 29 6160 6140
gen 6161
gen 6162
gen 6163
mp 33 6147 6164
intro 6165
+ 21 156
+ 20 5158
= 6167 6168
imp 24 6169
all 6170
+ 11 1
+ 8 2
= 6172 6173
ind 24
+ 21 1
= 6176 0
= 21 28
= 0 1089
refl 2
law 6180
subst 6179 2 0 450 6181
refl 11
law 6183
subst 6178 0 2 6182 6184
add0 11
law 6186
subst 6177 11 6173 6185 6187
mp 6174 6175 6188
+ 197 9
= 6190 0
s 22
s 6121
= 6193 0
s 23
s 6119
= 6196 0
+ 20 12
+ 96 251
= 6199 97
= 0 5170
subst 6201 5158 12 5850 5228
refl 6198
law 6203
subst 6200 12 5158 6202 6204
= 0 6199
addS 20 11
law 6207
subst 6206 6198 6195 6208 6204
subst 6197 6198 6168 6205 6209
= 6193 156
refl 6192
law 6212
subst 6211 22 23 311 6213
subst 6194 6195 6168 6210 6214
addS 21 0
law 6216
subst 6191 6192 6168 6215 6217
intro 6218
gen 6219
mp 6171 6189 6220
gen 6221
gen 6222
mp 27 6166 6223
intro 6224
+ 156 8
= 5158 6226
imp 17 6227
all 6228
= 2 5
ind 17
= 0 1083
refl 5
law 6233
subst 6232 5 0 4801 6234
subst 5696 0 5 6235 450
mp 6230 6231 6236
= 251 0
+ 9 20
= 0 6239
spec 14 0 311
spec 13 8 6241
refl 6226
law 6243
subst 6240 6226 4027 6242 6244
= 251 156
refl 12
law 6247
subst 6246 11 16 311 6248
subst 6238 4027 6226 6245 6249
subst 5171 12 6226 6250 5850
intro 6251
gen 6252
mp 6229 6237 6253
gen 6254
mp 19 6225 6255
intro 6256
s 5158
= 1460 6258
imp 13 6259
all 6260
= 341 4821
ind 13
subst 5127 0 2 6182 463
add0 156
law 6265
subst 345 156 4821 6264 6266
mp 6262 6263 6267
s 12
= 1856 156
refl 6269
law 6271
subst 6270 12 5158 6202 6272
= 717 156
refl 768
law 6275
subst 6274 10 12 311 6276
subst 1230 6269 6258 6273 6277
addS 9 0
law 6279
subst 1471 768 6258 6278 6280
intro 6281
gen 6282
mp 6261 6268 6283
gen 6284
mp 15 6257 6285
intro 6286
+ 1 156
= 6288 156
imp 6 6289
all 6290
ind 6
mp 929 6292 904
+ 1 9
= 6294 0
s 5
s 1083
= 6297 156
refl 6296
law 6299
subst 6298 5 0 311 6300
addS 1 0
law 6302
subst 6295 6296 156 6301 6303
intro 6304
gen 6305
mp 6291 6293 6306
mp 7 6287 6307
intro 6308
gen 450
mp 4 6309 6310"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 + n1) = n0) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = (Nat.succ n0)) → False)) → False) → (n1 = (Nat.succ n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (Nat.succ n1)) → ((n0 + n2) = (Nat.succ (n0 + n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (Nat.succ n1)) → ((n2 + n0) = (Nat.succ (n1 + n0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (((∀ n4 : Nat, (((n1 + n4) = (n0 + n3)) → False)) → False) → (((∀ n4 : Nat, (((n0 + n4) = (n1 + n3)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, ((n0 + n1) = n0))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, ((n0 + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = (Nat.succ n0))) → (n1 = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (Nat.succ n1)) → ((n0 + n2) = (Nat.succ (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n2 = (Nat.succ n1)) → ((n2 + n0) = (Nat.succ (n1 + n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((∃ n4 : Nat, ((n1 + n4) = (n0 + n3))) → ((∃ n4 : Nat, ((n0 + n4) = (n1 + n3))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))))))))) :=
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
