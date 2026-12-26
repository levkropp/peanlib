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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 10
+ 11 4
= 2 12
imp 9 13
+ 4 2
= 15 0
imp 16 6
all 17
imp 18 6
* 4 4
+ 20 4
+ 21 10
= 2 22
imp 19 23
imp 24 6
imp 14 25
imp 26 6
z
s 28
s 29
* 30 10
* 30 31
s 30
s 33
+ 32 34
= 3 35
imp 36 6
all 37
imp 38 6
s 4
+ 40 2
= 41 35
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
imp 27 48
all 49
all 50
all 51
+ 31 29
* 30 53
+ 54 34
= 3 55
imp 56 6
all 57
imp 58 6
= 41 55
imp 60 6
all 61
imp 62 6
imp 63 6
imp 59 64
imp 65 6
imp 27 66
all 67
all 68
all 69
+ 32 29
+ 71 34
= 3 72
imp 73 6
all 74
imp 75 6
= 41 72
imp 77 6
all 78
imp 79 6
imp 80 6
imp 76 81
imp 82 6
imp 27 83
all 84
all 85
all 86
s 10
+ 88 2
+ 54 29
+ 90 34
= 89 91
imp 92 6
all 93
imp 94 6
all 95
imp 96 6
imp 87 97
imp 98 6
imp 99 6
imp 70 100
imp 101 6
imp 102 6
imp 52 103
imp 104 6"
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
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
= 8 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 2 5
imp 76 71
all 77
imp 78 71
all 79
= 5 1
= 25 5
imp 82 71
all 83
imp 84 71
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 71
all 92
imp 93 71
= 90 5
imp 95 71
all 96
imp 97 71
imp 85 98
imp 94 99
all 100
all 101
all 102
v n4
+ 104 1
= 105 89
imp 106 71
all 107
imp 108 71
* 104 17
+ 110 1
* 89 5
= 111 112
imp 113 71
all 114
imp 115 71
imp 85 116
imp 109 117
all 118
all 119
all 120
all 121
s 17
+ 123 1
= 124 6
imp 125 71
all 126
imp 127 71
imp 85 128
all 129
all 130
= 1 0
imp 132 71
s 1
= 5 134
imp 135 71
all 136
imp 137 71
imp 133 138
all 139
imp 85 71
= 8 17
imp 142 71
all 143
imp 144 71
imp 141 145
all 146
all 147
imp 81 71
= 124 5
imp 150 71
all 151
imp 152 71
imp 149 153
imp 85 154
all 155
all 156
= 7 17
imp 158 71
all 159
imp 160 71
imp 141 161
all 162
all 163
imp 153 71
imp 165 145
all 166
all 167
* 5 5
= 8 169
imp 170 71
all 171
imp 172 71
all 173
s 89
+ 175 1
= 176 17
imp 177 71
all 178
imp 179 71
+ 169 17
= 1 181
imp 180 182
= 25 89
imp 184 71
all 185
imp 186 71
* 17 17
+ 188 17
+ 189 5
= 1 190
imp 187 191
imp 192 71
imp 183 193
imp 194 71
imp 98 141
imp 196 71
imp 195 197
all 198
all 199
all 200
s 39
* 202 5
* 202 203
s 202
s 205
+ 204 206
= 176 207
imp 208 71
all 209
imp 210 71
= 124 207
imp 212 71
all 213
imp 214 71
imp 215 71
imp 211 216
imp 217 71
imp 195 218
all 219
all 220
all 221
+ 203 39
* 202 223
+ 224 206
= 176 225
imp 226 71
all 227
imp 228 71
= 124 225
imp 230 71
all 231
imp 232 71
imp 233 71
imp 229 234
imp 235 71
imp 195 236
all 237
all 238
all 239
+ 204 39
+ 241 206
= 176 242
imp 243 71
all 244
imp 245 71
= 124 242
imp 247 71
all 248
imp 249 71
imp 250 71
imp 246 251
imp 252 71
imp 195 253
all 254
all 255
all 256
+ 224 39
+ 258 206
= 7 259
imp 260 71
all 261
imp 262 71
all 263
imp 264 71
imp 257 265
imp 266 71
imp 267 71
imp 240 268
imp 269 71
hyp
mp 222 271 271
mp 240 271 271
mp 257 271 271
mp 264 274 271
intro 275
mp 267 273 276
intro 277
mp 270 272 278
intro 279
intro 280
* 205 1
s 206
s 283
+ 282 284
+ 134 285
* 202 1
+ 287 39
* 202 288
+ 289 39
+ 290 206
= 286 291
spec 261 285 271
* 205 5
+ 294 284
+ 6 295
= 296 1
+ 1 1
+ 1 298
+ 1 299
+ 39 300
+ 39 301
+ 39 302
+ 39 303
+ 39 304
+ 39 305
+ 39 306
= 1 259
= 259 1
+ 39 39
+ 39 310
+ 39 311
+ 303 312
+ 5 5
+ 5 314
+ 5 315
+ 39 316
+ 39 317
+ 39 318
+ 319 312
= 320 1
+ 302 312
+ 39 322
+ 318 312
+ 39 324
+ 39 1
= 325 326
= 324 1
+ 301 312
+ 39 329
+ 317 312
+ 39 331
= 332 326
= 331 1
+ 300 312
+ 39 335
+ 316 312
+ 39 337
= 338 326
= 337 1
+ 39 299
+ 39 341
+ 39 342
+ 39 343
+ 1 344
+ 39 315
+ 39 346
+ 39 347
+ 39 348
+ 5 349
= 350 1
+ 1 343
+ 39 352
+ 5 348
+ 39 354
= 355 326
= 354 1
+ 1 342
+ 39 358
+ 5 347
+ 39 360
= 361 326
= 360 1
+ 1 341
+ 39 364
+ 5 346
+ 39 366
= 367 326
+ 5 326
+ 39 8
= 369 370
spec 34 1 271
spec 33 39 372
spec 371 299 373
refl 365
law 375
subst 368 364 301 374 376
spec 371 341 373
subst 363 365 302 377 378
refl 359
law 380
subst 362 358 302 379 381
spec 371 342 373
subst 357 359 303 382 383
refl 353
law 385
subst 356 352 303 384 386
spec 371 343 373
subst 351 353 304 387 388
+ 299 312
+ 1 390
+ 315 312
+ 5 392
= 393 8
= 392 1
+ 39 298
+ 39 396
+ 39 397
+ 39 398
+ 1 399
+ 39 314
+ 39 401
+ 39 402
+ 39 403
+ 5 404
= 405 1
+ 1 398
+ 39 407
+ 5 403
+ 39 409
= 410 326
= 409 1
+ 1 397
+ 39 413
+ 5 402
+ 39 415
= 416 326
= 415 1
+ 1 396
+ 39 419
+ 5 401
+ 39 421
= 422 326
spec 371 298 373
refl 420
law 425
subst 423 419 341 424 426
spec 371 396 373
subst 418 420 342 427 428
refl 414
law 430
subst 417 413 342 429 431
spec 371 397 373
subst 412 414 343 432 433
refl 408
law 435
subst 411 407 343 434 436
spec 371 398 373
subst 406 408 344 437 438
+ 298 312
+ 1 440
+ 314 312
+ 5 442
= 443 8
= 442 1
+ 39 326
+ 39 446
+ 39 447
+ 1 448
+ 39 5
+ 39 450
+ 39 451
+ 39 452
+ 5 453
= 454 1
+ 1 447
+ 39 456
+ 5 452
+ 39 458
= 459 326
= 458 1
+ 1 446
+ 39 462
+ 5 451
+ 39 464
= 465 326
= 464 1
+ 1 326
+ 39 468
+ 5 450
+ 39 470
= 471 326
spec 371 1 373
refl 469
law 474
subst 472 468 396 473 475
spec 371 326 373
subst 467 469 397 476 477
refl 463
law 479
subst 466 462 397 478 480
spec 371 446 373
subst 461 463 398 481 482
refl 457
law 484
subst 460 456 398 483 485
spec 371 447 373
subst 455 457 399 486 487
+ 1 312
+ 1 489
+ 5 312
+ 5 491
= 492 8
= 491 1
+ 1 311
+ 39 495
+ 5 311
+ 39 497
= 498 326
= 497 1
+ 1 310
+ 39 501
+ 5 310
+ 39 503
= 504 326
= 503 1
+ 1 39
+ 39 507
+ 5 39
+ 39 509
= 510 326
spec 15 1 271
spec 14 39 512
refl 508
law 514
subst 511 507 326 513 515
spec 371 39 373
subst 506 508 446 516 517
refl 502
law 519
subst 505 501 446 518 520
spec 371 310 373
subst 500 502 447 521 522
refl 496
law 524
subst 499 495 447 523 525
spec 371 311 373
subst 494 496 448 526 527
refl 490
law 529
subst 493 489 448 528 530
+ 314 1
+ 5 8
= 532 533
spec 23 1 271
spec 22 1 535
spec 534 312 536
subst 445 490 449 531 537
subst 445 449 399 488 538
refl 441
law 540
subst 444 440 399 539 541
+ 315 1
+ 5 532
= 543 544
spec 22 298 535
spec 545 312 546
subst 395 441 400 542 547
subst 395 400 344 439 548
refl 391
law 550
subst 394 390 344 549 551
+ 316 1
+ 5 543
= 553 554
spec 22 299 535
spec 555 312 556
subst 340 391 345 552 557
subst 340 345 304 389 558
refl 336
law 560
subst 339 335 304 559 561
+ 317 1
+ 39 553
= 563 564
+ 450 1
= 566 370
all 567
spec 23 39 271
spec 568 300 569
spec 565 312 570
subst 334 336 305 562 571
refl 330
law 573
subst 333 329 305 572 574
+ 318 1
+ 39 563
= 576 577
spec 568 301 569
spec 578 312 579
subst 328 330 306 575 580
refl 323
law 582
subst 327 322 306 581 583
+ 319 1
+ 39 576
= 585 586
spec 568 302 569
spec 587 312 588
subst 321 323 307 584 589
+ 303 206
+ 319 206
= 592 585
= 206 1
+ 311 39
= 595 1
+ 310 39
+ 39 597
= 598 326
+ 310 1
= 600 446
spec 568 39 569
spec 601 39 602
refl 598
law 604
subst 599 597 311 603 605
+ 311 1
+ 39 600
= 607 608
spec 568 310 569
spec 609 39 610
subst 596 598 312 606 611
s 311
= 1 595
+ 311 0
s 615
= 616 134
add0 311
law 618
refl 616
law 620
subst 617 615 311 619 621
addS 311 0
law 623
subst 596 616 613 622 624
refl 595
law 626
subst 614 595 613 625 627
= 206 134
= 205 1
s 310
= 1 597
= 597 1
+ 310 0
s 634
= 635 134
add0 310
law 637
refl 635
law 639
subst 636 634 310 638 640
addS 310 0
law 642
subst 633 635 631 641 643
refl 597
law 645
subst 632 597 631 644 646
= 205 134
= 1 310
= 310 1
+ 39 0
s 651
= 652 134
add0 39
law 654
refl 652
law 656
subst 653 651 39 655 657
addS 39 0
law 659
subst 650 652 202 658 660
refl 310
law 662
subst 649 310 202 661 663
refl 205
law 665
subst 648 202 310 664 666
subst 630 631 597 647 667
subst 630 597 311 603 668
refl 206
law 670
subst 629 205 311 669 671
subst 594 613 595 628 672
subst 594 595 312 612 673
refl 591
law 675
subst 593 206 312 674 676
+ 1 206
= 259 678
= 258 1
+ 302 39
+ 318 39
= 682 1
+ 301 39
+ 39 684
+ 317 39
+ 39 686
= 687 326
= 686 1
+ 300 39
+ 39 690
+ 316 39
+ 39 692
= 693 326
= 692 1
+ 299 39
+ 1 696
+ 315 39
+ 5 698
= 699 8
= 698 1
+ 298 39
+ 1 702
+ 314 39
+ 5 704
= 705 8
= 704 1
+ 1 507
+ 5 509
= 709 8
refl 708
law 711
subst 710 507 326 513 712
spec 534 39 536
subst 707 708 468 713 714
subst 707 468 396 473 715
refl 703
law 717
subst 706 702 396 716 718
spec 545 39 546
subst 701 703 419 719 720
subst 701 419 341 424 721
refl 697
law 723
subst 700 696 341 722 724
spec 555 39 556
subst 695 697 364 725 726
subst 695 364 301 374 727
refl 691
law 729
subst 694 690 301 728 730
spec 565 39 570
subst 689 691 302 731 732
refl 685
law 734
subst 688 684 302 733 735
spec 578 39 579
subst 683 685 303 736 737
= 258 507
= 224 1
* 310 396
* 310 401
= 742 1
+ 396 396
+ 401 401
= 745 1
+ 298 396
+ 39 747
+ 314 401
+ 39 749
= 750 326
= 749 1
+ 1 419
+ 5 421
= 754 8
refl 753
law 756
subst 755 419 341 424 757
spec 534 396 536
subst 752 753 364 758 759
subst 752 364 301 374 760
refl 748
law 762
subst 751 747 301 761 763
+ 401 1
+ 39 532
= 765 766
spec 568 298 569
spec 767 396 768
subst 746 748 302 764 769
* 39 396
+ 771 771
* 39 401
+ 773 773
= 774 1
+ 396 771
+ 401 773
= 777 765
= 773 1
* 39 39
* 39 298
+ 780 781
* 39 314
+ 780 783
= 784 1
+ 39 781
+ 39 783
= 787 326
= 783 1
+ 43 43
* 39 5
+ 791 791
= 792 1
+ 1 43
+ 5 791
= 795 8
spec 44 1 271
refl 794
law 798
subst 796 43 1 797 799
+ 1 791
= 792 801
refl 790
law 803
subst 802 43 1 797 804
subst 793 794 298 800 805
* 39 8
+ 791 43
= 807 808
all 809
spec 62 39 271
spec 810 1 811
spec 809 1 812
subst 789 790 298 806 813
refl 786
law 815
subst 788 781 298 814 816
+ 1 783
= 784 818
spec 44 39 271
refl 782
law 821
subst 819 780 39 820 822
subst 785 786 396 817 823
* 39 326
+ 780 43
= 825 826
spec 810 39 811
spec 827 298 828
subst 779 782 396 824 829
refl 776
law 831
subst 778 771 396 830 832
+ 1 773
= 774 834
refl 772
law 836
subst 835 771 396 830 837
subst 775 776 744 833 838
* 310 1
= 840 790
* 450 1
+ 43 47
= 842 843
all 844
spec 68 39 271
spec 845 39 846
spec 841 396 847
subst 743 772 744 839 848
subst 743 744 302 770 849
* 310 288
* 310 223
= 852 840
= 223 1
= 223 507
= 203 1
* 310 5
= 857 1
spec 841 1 847
subst 858 790 298 806 859
= 203 52
refl 287
law 862
subst 861 202 310 664 863
subst 856 840 298 860 864
refl 288
law 866
subst 855 287 298 865 867
subst 854 702 396 716 868
refl 851
law 870
subst 853 288 396 869 871
* 1 223
= 224 873
refl 289
law 875
subst 874 202 310 664 876
subst 740 851 741 872 877
subst 740 741 302 850 878
refl 290
law 880
subst 739 289 302 879 881
subst 680 681 303 738 882
refl 291
law 884
subst 679 290 303 883 885
subst 309 591 313 677 886
subst 309 313 307 590 887
subst 308 291 307 888 885
+ 39 344
+ 39 890
+ 326 891
+ 39 349
+ 39 893
+ 450 894
= 895 1
+ 1 891
+ 39 897
+ 5 894
+ 39 899
= 900 326
= 899 1
+ 1 890
+ 39 903
+ 5 893
+ 39 905
= 906 326
= 905 1
+ 39 345
+ 39 350
= 910 326
refl 909
law 912
subst 911 345 304 389 913
spec 371 344 373
subst 908 909 305 914 915
refl 904
law 917
subst 907 903 305 916 918
spec 371 890 373
subst 902 904 306 919 920
refl 898
law 922
subst 901 897 306 921 923
spec 568 1 569
spec 567 891 925
subst 896 898 307 924 926
+ 326 285
+ 450 295
= 929 566
= 295 1
+ 39 312
+ 39 932
+ 299 933
+ 315 933
= 935 1
+ 39 399
+ 39 937
+ 1 938
+ 39 404
+ 39 940
+ 5 941
= 942 1
+ 1 937
+ 39 944
+ 5 940
+ 39 946
= 947 326
= 946 1
+ 39 400
+ 39 405
= 951 326
refl 950
law 953
subst 952 400 344 439 954
spec 371 399 373
subst 949 950 890 955 956
refl 945
law 958
subst 948 944 890 957 959
spec 371 937 373
subst 943 945 891 960 961
+ 298 933
+ 1 963
+ 314 933
+ 5 965
= 966 8
= 965 1
+ 39 448
+ 39 969
+ 1 970
+ 39 453
+ 39 972
+ 5 973
= 974 1
+ 1 969
+ 39 976
+ 5 972
+ 39 978
= 979 326
= 978 1
+ 39 449
+ 39 454
= 983 326
refl 982
law 985
subst 984 449 399 488 986
spec 371 448 373
subst 981 982 937 987 988
refl 977
law 990
subst 980 976 937 989 991
spec 371 969 373
subst 975 977 938 992 993
+ 1 933
+ 1 995
+ 5 933
+ 5 997
= 998 8
= 997 1
+ 1 932
+ 39 1001
+ 5 932
+ 39 1003
= 1004 326
= 1003 1
+ 39 489
+ 39 491
= 1008 326
refl 1007
law 1010
subst 1009 489 448 528 1011
spec 371 312 373
subst 1006 1007 969 1012 1013
refl 1002
law 1015
subst 1005 1001 969 1014 1016
spec 371 932 373
subst 1000 1002 970 1017 1018
refl 996
law 1020
subst 999 995 970 1019 1021
spec 534 933 536
subst 968 996 971 1022 1023
subst 968 971 938 994 1024
refl 964
law 1026
subst 967 963 938 1025 1027
spec 545 933 546
subst 936 964 939 1028 1029
subst 936 939 891 962 1030
+ 299 284
+ 315 284
= 1033 543
= 284 1
+ 932 39
= 1036 1
+ 312 39
+ 39 1038
= 1039 326
= 1038 1
+ 39 595
= 1042 326
refl 1042
law 1044
subst 1043 595 312 612 1045
+ 312 1
+ 39 607
= 1047 1048
spec 568 311 569
spec 1049 39 1050
subst 1041 1042 932 1046 1051
refl 1039
law 1053
subst 1040 1038 932 1052 1054
+ 932 1
+ 39 1047
= 1056 1057
spec 568 312 569
spec 1058 39 1059
subst 1037 1039 933 1055 1060
s 932
= 1 1036
+ 932 0
s 1064
= 1065 134
add0 932
law 1067
refl 1065
law 1069
subst 1066 1064 932 1068 1070
addS 932 0
law 1072
subst 1037 1065 1062 1071 1073
refl 1036
law 1075
subst 1063 1036 1062 1074 1076
= 284 134
= 283 1
s 312
= 1 1038
+ 312 0
s 1082
= 1083 134
add0 312
law 1085
refl 1083
law 1087
subst 1084 1082 312 1086 1088
addS 312 0
law 1090
subst 1041 1083 1080 1089 1091
refl 1038
law 1093
subst 1081 1038 1080 1092 1094
= 283 134
refl 283
law 1097
subst 1096 206 312 674 1098
subst 1079 1080 1038 1095 1099
subst 1079 1038 932 1052 1100
refl 284
law 1102
subst 1078 283 932 1101 1103
subst 1035 1062 1036 1077 1104
subst 1035 1036 933 1061 1105
refl 1032
law 1107
subst 1034 284 933 1106 1108
+ 1 284
= 295 1110
= 294 1
* 311 1
* 311 5
= 1114 1
+ 43 840
+ 791 857
= 1117 1
+ 1 840
+ 5 857
= 1120 8
refl 1119
law 1122
subst 1121 840 298 860 1123
+ 1 857
= 1117 1125
refl 1116
law 1127
subst 1126 43 1 797 1128
subst 1118 1119 299 1124 1129
= 1113 1116
spec 845 310 846
spec 1131 1 1132
subst 1115 1116 299 1130 1133
= 294 52
refl 282
law 1136
subst 1135 205 311 669 1137
subst 1112 1113 299 1134 1138
refl 285
law 1140
subst 1111 282 299 1139 1141
subst 931 1032 934 1109 1142
subst 931 934 891 1031 1143
refl 928
law 1145
subst 930 285 891 1144 1146
+ 1 295
= 296 1148
= 6 1
= 1 509
= 509 1
+ 1 0
s 1153
+ 5 0
s 1155
= 1156 134
add0 1
law 1158
refl 1154
law 1160
subst 1157 1153 1 1159 1161
addS 1 0
law 1163
subst 1152 1154 134 1162 1164
refl 507
law 1166
subst 1151 507 134 1165 1167
subst 1150 507 326 513 1168
refl 286
law 1170
subst 1149 134 326 1169 1171
subst 297 928 892 1147 1172
subst 297 892 307 927 1173
subst 297 307 291 889 1174
mp 292 293 1175
intro 1176
gen 1177
mp 264 281 1178
intro 1179
= 7 242
imp 1181 71
all 1182
imp 1183 71
= 176 6
imp 1185 71
all 1186
imp 1187 71
s 104
+ 1189 1
= 1190 123
imp 1191 71
all 1192
imp 1193 71
= 1190 5
imp 1195 71
all 1196
imp 1197 71
imp 153 1198
imp 1194 1199
* 202 287
+ 1201 39
+ 1202 206
v n5
s 1204
+ 1205 1
= 1206 17
imp 1207 71
all 1208
imp 1209 71
= 1206 5
imp 1211 71
all 1212
imp 1213 71
imp 85 1214
imp 1210 1215
all 1216
spec 102 123 271
spec 1217 134 1218
spec 1200 1203 1219
= 105 5
imp 1221 71
all 1222
imp 1223 71
= 1190 6
imp 1225 71
all 1226
imp 1227 71
imp 1224 1228
spec 130 17 271
spec 1229 1 1230
= 1190 89
imp 1232 71
all 1233
imp 1234 71
+ 188 89
= 1 1236
imp 1235 1237
= 90 104
imp 1239 71
all 1240
imp 1241 71
* 89 89
+ 1243 89
+ 1244 17
= 1 1245
imp 1242 1246
imp 1247 71
imp 1238 1248
imp 1249 71
imp 98 71
imp 1224 1251
imp 1252 71
imp 1250 1253
+ 169 104
= 1 1255
imp 1210 1256
= 25 1204
imp 1258 71
all 1259
imp 1260 71
* 104 104
+ 1262 104
+ 1263 5
= 1 1264
imp 1261 1265
imp 1266 71
imp 1257 1267
imp 1268 71
+ 1204 1
= 1270 5
imp 1271 71
all 1272
imp 1273 71
imp 1274 141
imp 1275 71
imp 1269 1276
all 1277
spec 200 17 271
spec 1278 5 1279
spec 1254 1 1280
mp 195 1281 271
mp 98 271 271
intro 1283
intro 1284
mp 196 1282 1285
intro 1286
dne 1287
mp 98 1231 1288
mp 1188 1220 1289
+ 282 206
+ 134 1291
= 1292 1203
spec 1182 1291 271
+ 294 206
+ 6 1295
= 1296 1
= 1 242
= 242 1
+ 301 206
+ 317 206
= 1301 563
refl 1300
law 1303
subst 1302 206 312 674 1304
= 242 678
= 241 1
= 241 507
= 204 1
* 310 298
* 310 314
= 1311 1
+ 298 298
spec 534 298 536
+ 781 781
+ 783 783
= 1316 1
+ 298 781
+ 314 783
= 1319 532
refl 1318
law 1321
subst 1320 781 298 814 1322
= 1316 818
refl 1315
law 1325
subst 1324 781 298 814 1326
subst 1317 1318 1313 1323 1327
spec 841 298 847
subst 1312 1315 1313 1328 1329
subst 1312 1313 300 1314 1330
* 310 287
* 310 203
= 1333 840
refl 1332
law 1335
subst 1334 287 298 865 1336
* 1 203
= 204 1338
refl 1201
law 1340
subst 1339 202 310 664 1341
subst 1309 1332 1310 1337 1342
subst 1309 1310 300 1331 1343
refl 1202
law 1345
subst 1308 1201 300 1344 1346
subst 1307 690 301 728 1347
refl 1203
law 1349
subst 1306 1202 301 1348 1350
subst 1299 1300 329 1305 1351
subst 1299 329 305 572 1352
subst 1298 1203 305 1353 1350
+ 326 344
+ 450 349
= 1356 1
spec 567 344 925
subst 1357 909 305 914 1358
+ 326 1291
+ 450 1295
= 1361 566
= 1295 1
+ 299 206
+ 315 206
= 1365 543
refl 1364
law 1367
subst 1366 206 312 674 1368
= 1295 678
refl 1291
law 1371
subst 1370 282 299 1139 1372
subst 1363 1364 390 1369 1373
subst 1363 390 344 549 1374
refl 1360
law 1376
subst 1362 1291 344 1375 1377
+ 1 1295
= 1296 1379
refl 1292
law 1381
subst 1380 134 326 1169 1382
subst 1297 1360 1355 1378 1383
subst 1297 1355 305 1359 1384
subst 1297 305 1203 1354 1385
mp 1293 1294 1386
intro 1387
mp 1184 1290 1388
mp 246 271 1389
= 176 123
imp 1391 71
all 1392
imp 1393 71
= 176 5
imp 1395 71
all 1396
imp 1397 71
imp 153 1398
imp 1394 1399
= 1190 17
imp 1401 71
all 1402
imp 1403 71
imp 85 1198
imp 1404 1405
all 1406
spec 102 6 271
spec 1407 134 1408
spec 1400 1203 1409
imp 98 1188
spec 130 5 271
spec 1411 1 1412
mp 85 271 271
intro 1414
intro 1415
mp 196 1282 1416
intro 1417
dne 1418
mp 85 1413 1419
mp 128 1410 1420
mp 1184 1421 1388
mp 250 1390 1422
intro 1423
intro 1424
gen 1425
gen 1426
gen 1427
mp 257 1180 1428
intro 1429
= 7 225
imp 1431 71
all 1432
imp 1433 71
+ 289 206
spec 1200 1435 1219
mp 1188 1436 1289
+ 282 283
+ 134 1438
= 1439 1435
spec 1432 1438 271
+ 294 283
+ 6 1442
= 1443 1
= 1 225
= 225 1
+ 302 206
+ 318 206
= 1448 576
refl 1447
law 1450
subst 1449 206 312 674 1451
= 225 678
refl 1435
law 1454
subst 1453 289 302 879 1455
subst 1446 1447 322 1452 1456
subst 1446 322 306 581 1457
subst 1445 1435 306 1458 1455
+ 326 890
+ 450 893
= 1461 1
spec 567 890 925
subst 1462 904 306 919 1463
+ 326 1438
+ 450 1442
= 1466 566
= 1442 1
+ 299 932
+ 315 932
= 1470 1
+ 298 932
+ 1 1472
+ 314 932
+ 5 1474
= 1475 8
= 1474 1
+ 1 1001
+ 5 1003
= 1479 8
refl 1478
law 1481
subst 1480 1001 969 1014 1482
spec 534 932 536
subst 1477 1478 976 1483 1484
subst 1477 976 937 989 1485
refl 1473
law 1487
subst 1476 1472 937 1486 1488
spec 545 932 546
subst 1471 1473 944 1489 1490
subst 1471 944 890 957 1491
+ 299 283
+ 315 283
= 1494 543
refl 1493
law 1496
subst 1495 283 932 1101 1497
+ 1 283
= 1442 1499
refl 1438
law 1501
subst 1500 282 299 1139 1502
subst 1468 1493 1469 1498 1503
subst 1468 1469 890 1492 1504
refl 1465
law 1506
subst 1467 1438 890 1505 1507
+ 1 1442
= 1443 1509
refl 1439
law 1511
subst 1510 134 326 1169 1512
subst 1444 1465 1460 1508 1513
subst 1444 1460 306 1464 1514
subst 1444 306 1435 1459 1515
mp 1440 1441 1516
intro 1517
mp 1434 1437 1518
mp 229 271 1519
spec 1400 1435 1409
mp 128 1521 1420
mp 1434 1522 1518
mp 233 1520 1523
intro 1524
intro 1525
gen 1526
gen 1527
gen 1528
mp 240 1430 1529
intro 1530
= 7 207
imp 1532 71
all 1533
imp 1534 71
+ 1201 206
spec 1200 1536 1219
mp 1188 1537 1289
+ 282 205
+ 134 1539
= 1540 1536
spec 1533 1539 271
+ 294 205
+ 6 1543
= 1544 1
= 1 207
= 207 1
+ 300 206
+ 316 206
= 1549 553
refl 1548
law 1551
subst 1550 206 312 674 1552
= 207 678
refl 1536
law 1555
subst 1554 1201 300 1344 1556
subst 1547 1548 335 1553 1557
subst 1547 335 304 559 1558
subst 1546 1536 304 1559 1556
+ 326 343
+ 450 348
= 1562 1
spec 567 343 925
subst 1563 353 304 387 1564
+ 326 1539
+ 450 1543
= 1567 566
= 1543 1
+ 299 311
+ 315 311
= 1571 1
+ 298 311
+ 1 1573
+ 314 311
+ 5 1575
= 1576 8
= 1575 1
+ 1 495
+ 5 497
= 1580 8
refl 1579
law 1582
subst 1581 495 447 523 1583
spec 534 311 536
subst 1578 1579 456 1584 1585
subst 1578 456 398 483 1586
refl 1574
law 1588
subst 1577 1573 398 1587 1589
spec 545 311 546
subst 1572 1574 407 1590 1591
subst 1572 407 343 434 1592
+ 299 205
+ 315 205
= 1595 543
refl 1594
law 1597
subst 1596 205 311 669 1598
+ 1 205
= 1543 1600
refl 1539
law 1602
subst 1601 282 299 1139 1603
subst 1569 1594 1570 1599 1604
subst 1569 1570 343 1593 1605
refl 1566
law 1607
subst 1568 1539 343 1606 1608
+ 1 1543
= 1544 1610
refl 1540
law 1612
subst 1611 134 326 1169 1613
subst 1545 1566 1561 1609 1614
subst 1545 1561 304 1565 1615
subst 1545 304 1536 1560 1616
mp 1541 1542 1617
intro 1618
mp 1535 1538 1619
mp 211 271 1620
spec 1400 1536 1409
mp 128 1622 1420
mp 1535 1623 1619
mp 215 1621 1624
intro 1625
intro 1626
gen 1627
gen 1628
gen 1629
mp 222 1531 1630
intro 1631
imp 180 71
= 1 5
mp 192 271 271
intro 1635
intro 1636
mp 194 271 1637
intro 1638
dne 1639
imp 1198 71
= 8 104
imp 1642 71
all 1643
imp 1644 71
imp 1641 1645
spec 167 17 271
spec 1646 5 1647
mp 1633 1648 271
mp 187 1640 1649
refl 1
law 1651
subst 1634 1 190 1650 1652
+ 188 5
+ 17 1654
= 1655 190
= 90 1245
imp 1657 71
spec 1658 1654 271
+ 1243 17
+ 89 1660
= 1661 1
+ 17 188
+ 5 1663
= 1245 1
+ 1663 5
+ 89 1243
+ 1667 17
= 1668 1
+ 5 188
+ 17 1670
+ 89 25
+ 17 90
= 1672 1673
+ 104 8
+ 5 105
= 1675 1676
all 1677
spec 34 17 271
spec 1678 5 1679
spec 1674 188 1680
= 1661 90
+ 1243 1
+ 1 1243
= 1683 1684
spec 15 188 271
spec 1685 5 1686
refl 1655
law 1688
subst 1682 1654 1670 1687 1689
+ 1667 1
+ 89 1683
= 1691 1692
+ 104 5
+ 1694 1
= 1695 1675
all 1696
spec 23 17 271
spec 1697 188 1698
spec 1693 5 1699
subst 1669 1655 1671 1690 1700
subst 1669 1671 1664 1681 1701
+ 1 17
= 1245 1703
spec 1685 17 1686
refl 190
law 1706
subst 1704 189 1663 1705 1707
subst 1665 1666 1664 1702 1708
subst 1246 190 1664 1709 1707
subst 1662 1671 1664 1681 1690
subst 1662 1664 190 1710 1711
mp 1656 1659 1712
intro 1713
subst 1224 190 1 1653 1714
mp 98 271 1715
+ 5 189
= 1717 190
= 25 1245
imp 1719 71
spec 1720 189 271
+ 17 1244
= 1722 1
= 1722 25
refl 1717
law 1725
subst 1724 189 1663 1705 1726
subst 1723 1664 190 1710 1727
mp 1718 1721 1728
intro 1729
subst 98 190 1 1653 1730
mp 85 1716 1731
intro 1732
mp 197 271 1733
intro 1734
mp 183 271 271
intro 1736
intro 1737
mp 194 271 1738
intro 1739
dne 1740
mp 180 1741 271
subst 1634 1 181 1742 1652
+ 17 169
= 1744 181
= 90 1236
imp 1746 71
spec 1747 169 271
+ 1 89
= 90 1749
spec 15 17 271
spec 1750 169 1751
mp 1745 1748 1752
intro 1753
subst 1224 181 1 1743 1754
mp 98 271 1755
+ 188 1
= 1757 1236
imp 1758 71
all 1759
imp 1760 71
= 25 188
imp 1762 71
all 1763
imp 1764 71
= 90 1243
imp 1766 71
all 1767
imp 1768 71
= 1683 5
imp 1770 71
all 1771
imp 1772 71
imp 1773 98
imp 1769 1774
= 105 17
imp 1776 71
all 1777
imp 1778 71
imp 85 1224
imp 1779 1780
all 1781
spec 102 5 271
spec 1782 169 1783
spec 1775 181 1784
spec 173 5 271
mp 1765 1785 1786
= 181 181
spec 1759 17 271
refl 181
law 1790
mp 1788 1789 1791
intro 1792
mp 1761 1787 1793
subst 98 181 1 1743 1794
mp 85 1756 1795
intro 1796
mp 197 271 1797
intro 1798
mp 1633 1735 1799
intro 1800
dne 1801
intro 1802
gen 1803
gen 1804
gen 1805
mp 201 1632 1806
intro 1807
* 5 39
+ 1809 1
= 1810 169
imp 1811 71
all 1812
imp 1813 71
= 8 1809
imp 1815 71
all 1816
imp 1817 71
* 17 39
= 25 1819
imp 1820 71
all 1821
imp 1822 71
+ 1819 1
= 1824 5
imp 1825 71
all 1826
imp 1827 71
imp 1828 85
imp 1823 1829
* 1 1
spec 102 1 271
spec 101 40 1832
spec 1830 1831 1833
= 1 40
spec 87 1 271
spec 86 40 1836
= 1 1809
spec 41 1 271
refl 40
law 1840
subst 1838 40 1 1839 1841
mp 1835 1837 1842
mp 1818 1834 1843
+ 169 1
= 1845 169
imp 1846 71
all 1847
imp 1848 71
= 1824 188
imp 1850 71
all 1851
imp 1852 71
= 1757 5
imp 1854 71
all 1855
imp 1856 71
imp 1857 1828
imp 1853 1858
* 89 39
+ 1860 1
= 1861 17
imp 1862 71
all 1863
imp 1864 71
= 1861 5
imp 1866 71
all 1867
imp 1868 71
imp 85 1869
imp 1865 1870
all 1871
spec 102 40 271
spec 1872 1831 1873
spec 1859 1831 1874
= 326 5
imp 1876 71
all 1877
imp 1878 71
= 25 17
imp 1880 71
all 1881
imp 1882 71
= 1824 57
imp 1884 71
all 1885
imp 1886 71
imp 1879 1887
imp 1883 1888
= 90 89
imp 1890 71
all 1891
imp 1892 71
* 89 17
+ 1894 1
= 1895 112
imp 1896 71
all 1897
imp 1898 71
imp 85 1899
imp 1893 1900
all 1901
spec 121 1 271
spec 120 1 1903
spec 1902 39 1904
spec 1889 1 1905
spec 74 1 271
mp 74 1906 1907
= 0 1
imp 1909 71
imp 1910 1879
imp 79 1911
spec 156 0 271
spec 1912 1 1913
spec 79 1 271
mp 79 1914 1915
refl 0
law 1917
subst 132 0 1 271 1918
mp 132 271 1919
intro 1920
mp 1910 1916 1921
mp 1879 1908 1922
mp 1814 1875 1923
= 1831 1831
= 169 1
imp 1926 1857
spec 87 1831 271
spec 1927 1831 1928
refl 1831
law 1930
mp 1925 1929 1931
mp 1849 1924 1932
mp 1814 1844 1933
mp 173 271 1934
intro 1935
= 1 1831
spec 86 1831 1836
subst 1634 1 0 271 1652
* 0 0
= 1 1940
mul0 0
law 1942
refl 1940
law 1944
subst 1941 1940 0 1943 1945
subst 1937 0 1 1939 1946
mp 1937 1938 1947
mp 173 271 1948
intro 1949
mp 133 1936 1950
intro 1951
dne 1952
gen 1953
mp 174 1808 1954
intro 1955
imp 145 71
spec 163 1 271
spec 162 5 1958
mp 1957 1959 271
mp 153 271 1960
intro 1961
dne 1962
intro 1963
gen 1964
gen 1965
mp 168 1956 1966
intro 1967
imp 1634 71
spec 156 1 271
spec 155 5 1970
= 8 89
imp 1972 71
all 1973
imp 1974 71
imp 1251 1975
spec 147 5 271
spec 1976 1 1977
mp 141 1978 271
mp 145 1971 1979
= 17 1
imp 1981 98
spec 87 5 271
spec 1982 1 1983
subst 1634 1 5 271 1652
mp 81 1984 1985
mp 85 271 1986
intro 1987
mp 1969 1980 1988
intro 1989
gen 1990
gen 1991
mp 164 1968 1992
intro 1993
spec 139 1 271
mp 133 1995 271
spec 1233 1 271
+ 1189 5
= 1998 1
+ 89 5
= 1 89
+ 104 17
= 1 2002
refl 2000
law 2004
subst 2003 2000 17 271 2005
refl 17
law 2007
subst 2001 17 2000 2006 2008
= 1998 105
= 1 17
refl 5
law 2012
subst 2011 5 134 271 2013
+ 39 1749
+ 89 134
+ 104 6
= 1 2017
= 2017 1
+ 89 326
+ 104 450
= 2021 1
+ 39 90
+ 39 1694
= 2024 326
+ 1 104
= 105 2026
spec 15 89 271
spec 2027 1 2028
refl 2023
law 2030
subst 2025 90 1749 2029 2031
+ 104 326
+ 39 105
= 2033 2034
+ 1204 8
+ 5 1270
= 2036 2037
all 2038
spec 34 89 271
spec 2039 39 2040
spec 2035 1 2041
subst 2022 2023 2015 2032 2042
= 2017 105
refl 2016
law 2045
subst 2044 134 326 1169 2046
subst 2019 2020 2015 2043 2047
subst 2018 2016 2015 2048 2046
+ 39 89
+ 2050 1
+ 39 104
+ 2052 5
= 2053 1
+ 2052 1
= 2055 2034
spec 568 89 569
spec 2056 1 2057
subst 2054 2023 2015 2032 2058
= 1998 13
= 1189 1
+ 89 39
spec 2027 39 2028
+ 104 39
= 1 2064
= 2064 1
+ 89 0
s 2067
+ 104 0
s 2069
= 2070 134
add0 89
law 2072
refl 2068
law 2074
subst 2071 2067 89 2073 2075
addS 89 0
law 2077
subst 2066 2068 175 2076 2078
refl 2062
law 2080
subst 2065 2062 175 2079 2081
subst 2061 2062 2050 2063 2082
refl 176
law 2084
subst 2060 175 2050 2083 2085
subst 1999 2051 2015 2059 2086
subst 1999 2015 2016 2049 2087
subst 2010 134 5 2014 2088
subst 1999 2000 17 2009 2089
mp 177 1997 2090
intro 2091
mp 1235 271 2092
intro 2093
gen 2094
mp 137 1996 2095
intro 2096
dne 2097
mp 180 271 2098
intro 2099
= 17 5
= 89 1
= 89 90
= 1 2067
+ 17 0
add0 17
law 2106
refl 2105
law 2108
subst 2104 2105 17 2107 2109
subst 2103 0 1 1939 2110
subst 2102 25 5 271 2111
mp 2101 271 2112
intro 2113
dne 2114
mp 180 271 2115
intro 2116
mp 133 2100 2117
intro 2118
dne 2119
mp 180 271 2120
intro 2121
gen 2122
mp 84 271 2123
intro 2124
dne 2125
intro 2126
intro 2127
gen 2128
gen 2129
mp 157 1994 2130
intro 2131
= 8 123
imp 2133 71
all 2134
imp 2135 71
imp 165 2136
all 2137
imp 147 2138
all 2139
imp 79 71
= 8 0
imp 2142 71
all 2143
imp 2144 71
imp 2141 2145
all 2146
ind 147
mp 79 271 1915
intro 2149
dne 2150
intro 2151
gen 2152
mp 2147 2148 2153
= 25 175
imp 2155 71
all 2156
imp 2157 71
= 8 1189
imp 2159 71
all 2160
imp 2161 71
spec 130 1 271
spec 129 17 2163
imp 1224 71
imp 2165 1645
spec 2166 1 271
mp 98 1231 271
subst 1198 134 5 2014 2168
mp 180 271 2169
intro 2170
mp 1251 2167 2171
mp 1975 2164 2172
subst 2162 134 5 2014 2173
mp 2158 271 2174
intro 2175
gen 2176
mp 137 1996 2177
intro 2178
dne 2179
mp 2136 271 2180
intro 2181
= 8 175
imp 2183 71
all 2184
imp 2185 71
spec 79 6 271
subst 2186 0 1 1939 2187
mp 2136 271 2188
intro 2189
mp 133 2182 2190
intro 2191
dne 2192
intro 2193
gen 2194
intro 2195
gen 2196
mp 2140 2154 2197
mp 148 2132 2198
intro 2199
= 134 0
imp 2201 71
= 6 134
imp 2203 71
all 2204
imp 2205 71
imp 2202 2206
imp 139 2207
all 2208
= 0 0
imp 2210 71
= 0 134
imp 2212 71
all 2213
imp 2214 71
imp 2211 2215
ind 139
mp 2210 271 1918
intro 2218
dne 2219
intro 2220
mp 2216 2217 2221
= 134 134
spec 2204 1 271
refl 134
law 2225
mp 2223 2224 2226
intro 2227
intro 2228
intro 2229
gen 2230
mp 2209 2222 2231
mp 140 2200 2232
intro 2233
spec 1392 1 271
+ 175 5
= 2236 134
= 1 2000
refl 25
law 2239
subst 2238 25 5 271 2240
subst 2011 5 25 2241 2013
= 2236 1
+ 39 1703
s 25
s 2000
= 1 2246
= 2246 1
+ 1703 39
+ 5 89
+ 2250 39
= 2251 1
+ 39 17
+ 1 2253
spec 371 17 373
+ 17 39
+ 1 2256
+ 5 2062
= 2258 8
spec 1750 39 1751
refl 2257
law 2261
subst 2259 2256 2253 2260 2262
+ 2250 1
+ 5 90
= 2264 2265
spec 22 17 535
spec 2266 39 2267
subst 2252 2257 2254 2263 2268
subst 2252 2254 2244 2255 2269
s 1703
= 1 2251
+ 1703 0
s 2273
+ 2250 0
s 2275
= 2276 134
add0 1703
law 2278
refl 2274
law 2280
subst 2277 2273 1703 2279 2281
addS 1703 0
law 2283
subst 2252 2274 2271 2282 2284
refl 2249
law 2286
subst 2272 2249 2271 2285 2287
= 2246 134
spec 1750 1 1751
refl 2245
law 2291
subst 2289 25 1703 2290 2292
subst 2248 2271 2249 2288 2293
subst 2248 2249 2244 2270 2294
subst 2247 2245 2244 2295 2292
+ 2253 1
+ 2050 5
= 2298 1
+ 39 25
+ 39 2000
= 2301 326
refl 2300
law 2303
subst 2302 25 1703 2290 2304
= 2051 2023
spec 568 17 569
spec 2306 1 2307
subst 2299 2300 2244 2305 2308
= 2236 13
= 175 1
= 1 2062
= 2062 1
s 2105
= 2068 134
refl 2314
law 2316
subst 2315 2105 17 2107 2317
addS 17 0
law 2319
subst 2313 2314 123 2318 2320
refl 2256
law 2322
subst 2312 2256 123 2321 2323
subst 2311 2256 2253 2260 2324
refl 124
law 2326
subst 2310 123 2253 2325 2327
subst 2243 2297 2244 2309 2328
subst 2243 2244 2245 2296 2329
subst 2237 25 5 2242 2330
mp 125 2235 2331
intro 2332
mp 1394 271 2333
intro 2334
gen 2335
mp 84 271 2336
intro 2337
dne 2338
intro 2339
gen 2340
gen 2341
mp 131 2234 2342
intro 2343
* 1204 89
+ 2345 1
= 2346 110
imp 2347 71
all 2348
imp 2349 71
v n6
* 2351 104
+ 2352 1
= 2353 2345
imp 2354 71
all 2355
imp 2356 71
* 5 89
* 104 1
+ 2358 2359
+ 2345 2360
= 2361 110
spec 2355 2360 271
* 17 104
+ 2364 52
+ 2352 2365
* 1 89
= 2366 2367
+ 1204 5
= 1 1204
+ 2351 17
= 1 2371
refl 2369
law 2373
subst 2372 2369 104 271 2374
refl 104
law 2376
subst 2370 104 2369 2375 2377
* 2371 5
+ 2364 2379
+ 2352 2380
* 2371 1
= 2381 2382
= 1 1694
refl 90
law 2385
subst 2384 90 17 271 2386
subst 2001 17 90 2387 2008
= 2381 1
* 1 1204
* 89 1204
+ 2358 2391
+ 2390 2392
+ 52 2393
* 2369 90
* 2371 1694
= 1 2396
= 2396 1
+ 5 1204
* 2399 1749
+ 17 2351
+ 5 104
* 2401 2402
= 2403 1
+ 52 2358
+ 2390 2391
+ 2405 2406
* 5 17
+ 2408 2364
* 5 2351
* 104 2351
+ 2410 2411
+ 2409 2412
= 2413 1
+ 2358 2406
+ 52 2415
+ 2364 2412
+ 2408 2417
+ 2408 1
= 2418 2419
+ 2410 1
+ 2364 2421
+ 2364 1
+ 2410 2423
= 2422 2424
+ 2391 8
+ 2391 1
+ 5 2427
= 2426 2428
all 2429
spec 34 2358 271
spec 2430 2390 2431
spec 2425 2391 2432
refl 2416
law 2434
subst 2420 2415 2393 2433 2435
+ 2409 1
+ 2408 2423
= 2437 2438
* 17 89
+ 2440 5
+ 2441 1
+ 2440 8
= 2442 2443
all 2444
spec 23 52 271
spec 2445 2358 2446
spec 2439 2406 2447
subst 2414 2416 2394 2436 2448
* 5 1749
* 1204 1749
+ 2450 2451
* 17 2402
* 2351 2402
+ 2453 2454
= 2455 1
+ 2405 2451
+ 2409 2454
= 2458 2437
= 2454 1
* 1204 1
+ 2461 2345
* 2351 5
+ 2463 2352
= 2464 1
+ 2390 2345
+ 2410 2352
= 2467 2421
* 2351 1
* 1 2351
= 2469 2470
spec 54 1204 271
spec 2471 89 2472
refl 2466
law 2474
subst 2468 2345 2391 2473 2475
+ 1 2352
= 2464 2477
spec 2471 1 2472
refl 2462
law 2480
subst 2478 2461 2390 2479 2481
subst 2465 2466 2406 2476 2482
* 2351 8
+ 2463 2469
= 2484 2485
v n7
* 2487 8
* 2487 5
* 2487 1
+ 2489 2490
= 2488 2491
all 2492
spec 62 1204 271
spec 2493 1 2494
spec 2486 89 2495
subst 2460 2462 2406 2483 2496
refl 2457
law 2498
subst 2459 2451 2406 2497 2499
+ 1 2454
= 2455 2501
= 2453 1
+ 47 2358
+ 57 2364
+ 1 2364
= 2505 2506
* 1 17
= 58 2508
spec 54 5 271
spec 2509 1 2510
refl 2504
law 2512
subst 2507 47 52 2511 2513
* 89 8
* 89 1
+ 112 2516
= 2515 2517
all 2518
spec 62 5 271
spec 2519 1 2520
spec 60 89 2521
subst 2503 2504 2405 2514 2522
refl 2452
law 2524
subst 2502 2450 2405 2523 2525
subst 2456 2457 2407 2500 2526
* 2401 1
+ 58 2469
= 2528 2529
* 2000 1
+ 2516 47
= 2531 2532
all 2533
spec 68 5 271
spec 2534 1204 2535
spec 2530 1749 2536
subst 2404 2452 2407 2527 2537
subst 2404 2407 2394 2449 2538
* 2399 90
* 2401 1694
= 2541 2528
refl 2540
law 2543
subst 2542 90 1749 2029 2544
* 1 1694
= 2396 2546
+ 2351 1
+ 1 2351
= 2548 2549
spec 15 1204 271
spec 2550 5 2551
refl 2395
law 2553
subst 2547 2369 2399 2552 2554
subst 2398 2540 2400 2545 2555
subst 2398 2400 2394 2539 2556
subst 2397 2395 2394 2557 2554
+ 2390 2358
+ 52 2559
+ 2391 2560
+ 2410 2364
+ 2408 2562
+ 2411 2563
= 2564 1
+ 2391 2559
+ 52 2566
+ 2411 2562
+ 2408 2568
= 2569 2419
= 2568 1
+ 2391 2358
+ 2390 2572
+ 2411 2364
+ 2410 2574
= 2575 2421
+ 2411 1
+ 1 2411
= 2577 2578
spec 15 2391 271
spec 2579 2358 2580
refl 2573
law 2582
subst 2576 2572 2392 2581 2583
+ 2411 2421
+ 2410 2577
= 2585 2586
* 1204 2487
+ 2588 8
+ 2588 1
+ 5 2590
= 2589 2591
all 2592
spec 34 2391 271
spec 2593 2390 2594
spec 2587 2358 2595
subst 2571 2573 2393 2584 2596
refl 2567
law 2598
subst 2570 2566 2393 2597 2599
+ 2411 2419
+ 2408 2577
= 2601 2602
spec 2593 52 2594
spec 2603 2559 2604
subst 2565 2567 2394 2600 2605
* 2369 1
+ 2358 2607
+ 2391 2608
+ 2411 2380
= 2610 2577
= 2380 1
+ 52 2390
+ 2358 2613
+ 2408 2410
+ 2364 2615
= 2616 1
+ 2358 2390
+ 52 2618
+ 2364 2410
+ 2408 2620
= 2621 2419
= 2423 2506
spec 15 2358 271
spec 2623 2390 2624
refl 2619
law 2626
subst 2622 2618 2559 2625 2627
+ 2364 2419
= 2629 2438
spec 2430 52 2431
spec 2630 2390 2631
subst 2617 2619 2560 2628 2632
= 2380 2423
= 2379 1
* 2399 1
* 2401 5
= 2637 1
+ 47 2461
+ 57 2463
= 2640 1
+ 52 2461
+ 2408 2463
= 2643 2419
refl 2642
law 2645
subst 2644 2461 2390 2479 2646
+ 1 2463
= 2640 2648
refl 2639
law 2650
subst 2649 47 52 2511 2651
subst 2641 2642 2613 2647 2652
spec 2530 1 2536
subst 2638 2639 2613 2653 2654
= 2379 52
refl 2607
law 2657
subst 2656 2369 2399 2552 2658
subst 2635 2636 2613 2655 2659
refl 2608
law 2661
subst 2634 2607 2613 2660 2662
subst 2612 2614 2560 2633 2663
refl 2609
law 2665
subst 2611 2608 2560 2664 2666
+ 1 2380
= 2381 2668
+ 2345 2608
refl 2670
law 2671
subst 2669 2345 2391 2473 2672
subst 2389 2609 2561 2667 2673
subst 2389 2561 2394 2606 2674
subst 2389 2394 2395 2558 2675
subst 2383 90 17 2388 2676
subst 2368 2369 104 2378 2677
mp 2362 2363 2678
intro 2679
mp 2357 271 2680
intro 2681
gen 2682
mp 93 271 2683
intro 2684
dne 2685
mp 2350 271 2686
intro 2687
gen 2688
mp 108 271 2689
intro 2690
dne 2691
intro 2692
intro 2693
gen 2694
gen 2695
gen 2696
gen 2697
mp 122 2344 2698
intro 2699
= 1270 89
imp 2701 71
all 2702
imp 2703 71
= 1675 17
spec 2702 8 271
+ 1204 18
= 2707 1
= 2707 13
= 1 104
+ 1204 17
= 1 2711
refl 1694
law 2713
subst 2712 1694 89 271 2714
refl 89
law 2716
subst 2710 89 1694 2715 2717
+ 1 2402
+ 2711 5
= 1 2720
= 2720 1
+ 2402 1
+ 17 1204
+ 2724 5
= 2725 1
+ 5 2026
+ 89 8
= 2728 2265
all 2729
spec 34 5 271
spec 2730 1 2731
spec 32 104 2732
+ 17 2369
= 2734 25
+ 1 1204
= 1270 2736
spec 15 104 271
spec 2737 1 2738
refl 1676
law 2740
subst 2735 105 2026 2739 2741
+ 2724 1
+ 17 1270
= 2743 2744
+ 2000 1
= 2746 2728
all 2747
spec 23 5 271
spec 2748 104 2749
spec 2745 1 2750
subst 2726 1676 2727 2742 2751
subst 2726 2727 2719 2733 2752
= 2720 13
spec 2737 5 2738
refl 1695
law 2756
subst 2754 1694 2402 2755 2757
subst 2722 2723 2719 2753 2758
subst 2721 1695 2719 2759 2757
+ 104 13
+ 5 17
+ 1204 2762
= 2763 1
+ 1 1694
+ 5 2711
= 2766 8
refl 2765
law 2768
subst 2767 1694 2402 2755 2769
+ 2351 8
+ 5 2548
= 2771 2772
all 2773
spec 34 104 271
spec 2774 1 2775
spec 2038 5 2776
subst 2764 2765 2719 2770 2777
= 2707 1270
= 25 1703
spec 15 5 271
spec 2780 1 2781
refl 1675
law 2783
subst 2779 8 13 2782 2784
subst 2708 2761 2719 2778 2785
subst 2708 2719 1695 2760 2786
subst 2709 1694 89 2718 2787
subst 2708 90 17 2388 2788
mp 2705 2706 2789
intro 2790
mp 2704 271 2791
intro 2792
gen 2793
mp 93 271 2794
intro 2795
dne 2796
mp 1779 271 2797
intro 2798
gen 2799
mp 93 271 2800
intro 2801
dne 2802
intro 2803
intro 2804
gen 2805
gen 2806
gen 2807
mp 103 2700 2808
intro 2809
= 1155 1
spec 83 0 271
= 2105 1
add0 5
law 2814
subst 2813 5 1 271 2815
mp 2811 2812 2816
intro 2817
intro 2818
gen 2819
gen 2820
mp 88 2810 2821
intro 2822
spec 77 1 271
spec 3 1 271
mp 3 2824 2825
intro 2826
gen 2827
mp 80 2823 2828
intro 2829
= 1153 1
spec 72 0 271
mp 2831 2832 1159
intro 2833
gen 2834
mp 75 2830 2835
intro 2836
+ 89 17
* 2838 5
= 2839 1
* 1 18
* 5 2838
= 2842 1
+ 2508 52
+ 2358 2408
= 2845 1
+ 58 52
+ 112 2408
+ 112 1
= 2848 2849
spec 54 1 271
spec 53 5 2851
refl 2847
law 2853
subst 2850 52 47 2852 2854
+ 1 2408
= 2845 2856
spec 53 17 2851
refl 2844
law 2859
subst 2857 2508 58 2858 2860
subst 2846 2847 65 2855 2861
* 5 90
+ 2358 47
= 2863 2864
spec 62 1 271
spec 61 17 2866
spec 2865 5 2867
subst 2843 2844 65 2862 2868
* 2838 1
* 1 2838
= 2870 2871
spec 54 18 271
spec 2872 1 2873
subst 2840 2841 65 2869 2874
gen 2875
gen 2876
gen 2877
mp 69 2837 2878
intro 2879
+ 5 134
* 17 2881
* 17 134
+ 57 2883
= 2882 2884
imp 60 2885
all 2886
* 5 1153
* 5 0
+ 47 2889
= 2888 2890
ind 60
* 17 1155
= 2893 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 2897 2898
* 17 0
= 1 2900
mul0 5
law 2902
refl 2889
law 2904
subst 2901 2889 0 2903 2905
refl 2896
law 2907
subst 2899 0 2889 2906 2908
= 1 2897
add0 47
law 2911
subst 2910 2896 47 2912 2908
subst 2895 2896 2890 2909 2913
= 2893 58
refl 2888
law 2916
subst 2915 1153 1 1159 2917
subst 2894 47 2890 2914 2918
mp 2891 2892 2919
+ 17 6
* 89 2921
= 2922 1
* 17 9
s 18
* 89 2925
= 2926 1
+ 56 17
* 89 18
+ 2929 89
= 2930 1
+ 59 17
+ 1894 112
+ 2933 89
= 2934 1
+ 58 17
+ 57 2936
+ 112 89
+ 1894 2938
= 2939 1895
* 89 6
= 1 2941
mulS 17 1
law 2943
refl 2883
law 2945
subst 2942 2883 2936 2944 2946
refl 2937
law 2948
subst 2940 2936 2883 2947 2949
+ 2933 1
+ 1894 2849
= 2951 2952
* 104 89
+ 2954 5
+ 2955 1
+ 2954 8
= 2956 2957
all 2958
spec 23 57 271
spec 2959 58 2960
spec 2953 17 2961
subst 2935 2937 2884 2950 2962
= 2930 1749
refl 2928
law 2965
subst 2964 56 59 271 2966
subst 2931 2932 2884 2963 2967
mulS 17 8
law 2969
subst 2927 2928 2884 2968 2970
= 2922 2516
addS 5 1
law 2973
refl 2882
law 2975
subst 2972 2881 9 2974 2976
subst 2923 2924 2884 2971 2977
intro 2978
gen 2979
mp 2887 2920 2980
gen 2981
gen 2982
mp 63 2880 2983
intro 2984
* 5 134
* 134 5
= 2986 2987
imp 53 2988
all 2989
* 1 0
= 2991 36
ind 53
= 2889 1
* 0 5
= 1 2995
spec 37 1 271
refl 36
law 2998
subst 2996 36 0 2997 2999
mul0 1
law 3001
subst 2994 0 36 3000 3002
mp 2992 2993 3003
* 17 6
= 3005 1
+ 47 5
+ 57 17
= 3008 1
+ 52 5
* 6 17
= 1 3011
spec 50 1 271
spec 49 5 3013
refl 2987
law 3015
subst 3012 2987 3010 3014 3016
= 3008 1703
refl 3007
law 3019
subst 3018 47 52 271 3020
subst 3009 3010 2987 3017 3021
mulS 5 1
law 3023
subst 3006 3007 2987 3022 3024
intro 3025
gen 3026
mp 2990 3004 3027
gen 3028
mp 55 2985 3029
intro 3030
* 6 134
+ 2986 134
= 3032 3033
imp 49 3034
all 3035
* 134 0
+ 2991 0
= 3037 3038
ind 49
* 6 0
= 3041 1
+ 2889 0
= 1 3043
add0 2991
law 3045
refl 3038
law 3047
subst 3044 3038 2991 3046 3048
= 1 2889
refl 2991
law 3051
subst 3050 2991 0 3002 3052
subst 1909 2991 3038 3049 3053
mul0 134
law 3055
subst 3042 0 3038 3054 3056
mp 3039 3040 3057
* 123 6
= 3059 1
+ 46 6
* 123 5
+ 3062 123
= 3063 1
+ 48 6
+ 57 5
+ 3066 123
= 3067 1
+ 48 5
s 3069
+ 3066 17
s 3071
= 3072 1
+ 3007 1
s 3074
+ 3008 5
s 3076
= 3077 1
+ 3007 134
+ 3008 6
+ 1 6
= 3080 3081
= 1 3005
refl 2986
law 3084
subst 3083 2986 3007 3024 3085
refl 3079
law 3087
subst 3082 3007 2986 3086 3088
= 1 3080
addS 3007 1
law 3091
subst 3090 3079 3075 3092 3088
subst 3078 3079 3033 3089 3093
= 3072 134
+ 3066 1
+ 2898 5
= 3096 3097
+ 1894 5
+ 3099 1
+ 1895 5
= 3100 3101
all 3102
spec 29 47 271
spec 3103 1 3104
spec 3098 5 3105
refl 3070
law 3107
subst 3095 3069 3074 3106 3108
subst 3073 3075 3033 3094 3109
addS 48 5
law 3111
subst 3068 3070 3033 3110 3112
+ 1 123
= 3063 3114
refl 3061
law 3116
subst 3115 46 48 271 3117
subst 3064 3065 3033 3113 3118
mulS 6 1
law 3120
subst 3060 3061 3033 3119 3121
intro 3122
gen 3123
mp 3036 3058 3124
gen 3125
mp 51 3031 3126
intro 3127
* 39 134
= 3129 134
imp 44 3130
all 3131
* 39 0
= 3133 0
ind 44
mul0 39
law 3136
mp 3134 3135 3137
* 39 6
= 3139 1
+ 43 39
+ 791 39
= 3142 1
+ 43 0
s 3144
+ 791 0
s 3146
= 3147 1
s 43
s 791
= 3150 134
refl 3149
law 3152
subst 3151 43 1 271 3153
= 3147 134
add0 43
law 3156
refl 3145
law 3158
subst 3155 3144 43 3157 3159
subst 3148 3149 134 3154 3160
addS 43 0
law 3162
subst 3143 3145 134 3161 3163
mulS 39 1
law 3165
subst 3140 3141 134 3164 3166
intro 3167
gen 3168
mp 3132 3138 3169
mp 45 3128 3170
intro 3171
= 1809 1
+ 2991 1
+ 2889 5
= 3175 1
= 3175 13
refl 3174
law 3178
subst 3177 2991 0 3002 3179
subst 3176 2 1 2825 3180
mulS 1 0
law 3182
subst 3173 3174 1 3181 3183
gen 3184
mp 42 3172 3185
intro 3186
* 0 134
= 3188 0
imp 37 3189
all 3190
= 1940 0
ind 37
mp 3192 3193 1943
* 0 6
= 3195 1
+ 36 0
+ 2995 0
= 3198 1
add0 36
law 3200
subst 3199 36 0 271 3201
mulS 0 1
law 3203
subst 3196 3197 0 3202 3204
intro 3205
gen 3206
mp 3191 3194 3207
mp 38 3187 3208
intro 3209
+ 89 18
= 3211 1
+ 2838 5
= 3213 1
+ 2762 1
+ 17 89
+ 3216 1
= 3217 1673
spec 2748 17 2749
spec 3218 1 3219
= 3213 13
spec 1750 5 1751
refl 19
law 3223
subst 3221 18 2762 3222 3224
subst 3214 3215 31 3220 3225
= 1 3213
+ 2838 1
= 3228 1672
spec 1697 5 1698
spec 3229 1 3230
subst 3227 19 20 3231 3224
subst 3212 19 31 3226 3232
gen 3233
gen 3234
gen 3235
mp 35 3210 3236
intro 3237
+ 17 13
+ 2000 17
= 1 3240
spec 1697 1 1698
spec 2747 5 3242
refl 26
law 3244
subst 3241 26 3239 3243 3245
= 3211 90
refl 20
law 3248
subst 3247 8 13 2782 3249
subst 3212 3239 26 3246 3250
subst 3214 20 26 3251 3231
gen 3252
gen 3253
gen 3254
mp 30 3238 3255
intro 3256
+ 18 134
+ 17 2881
= 3258 3259
imp 21 3260
all 3261
+ 8 0
+ 5 1153
= 3263 3264
ind 21
+ 18 0
= 3267 1
= 18 25
= 1 1155
refl 1153
law 3271
subst 3270 1153 1 1159 3272
refl 8
law 3274
subst 3269 1 1153 3273 3275
add0 8
law 3277
subst 3268 8 3264 3276 3278
mp 3265 3266 3279
+ 2838 6
= 3281 1
s 19
s 3213
= 3284 1
s 20
s 3211
= 3287 1
+ 17 9
+ 89 2925
= 3290 90
= 1 2921
refl 2881
law 3293
subst 3292 2881 9 2974 3294
refl 3289
law 3296
subst 3291 9 2881 3295 3297
= 1 3290
addS 17 8
law 3300
subst 3299 3289 3286 3301 3297
subst 3288 3289 3259 3298 3302
= 3284 134
refl 3283
law 3305
subst 3304 19 20 271 3306
subst 3285 3286 3259 3303 3307
addS 18 1
law 3309
subst 3282 3283 3259 3308 3310
intro 3311
gen 3312
mp 3262 3280 3313
gen 3314
gen 3315
mp 24 3257 3316
intro 3317
+ 134 5
= 2881 3319
imp 14 3320
all 3321
= 1153 2
ind 14
+ 0 5
= 1 3325
refl 2
law 3327
subst 3326 2 1 2825 3328
subst 2811 1 2 3329 1159
mp 3323 3324 3330
= 2921 1
= 2925 1
s 13
+ 6 17
= 1 3335
spec 11 1 271
spec 10 5 3337
refl 3319
law 3339
subst 3336 3319 3334 3338 3340
= 2925 134
refl 9
law 3343
subst 3342 8 13 271 3344
subst 3333 3334 3319 3341 3345
subst 3332 9 3319 3346 2974
intro 3347
gen 3348
mp 3322 3331 3349
gen 3350
mp 16 3318 3351
intro 3352
+ 6 134
s 2881
= 3354 3355
imp 10 3356
all 3357
+ 134 0
= 3359 1154
ind 10
+ 6 0
= 3362 1
subst 2203 1 1153 3273 2226
add0 134
law 3365
subst 3363 134 1154 3364 3366
mp 3360 3361 3367
+ 123 6
= 3369 1
s 7
+ 123 5
s 3372
= 3373 1
s 9
s 2925
= 3376 134
refl 3375
law 3378
subst 3377 9 2881 3295 3379
= 3373 134
refl 3371
law 3382
subst 3381 7 9 271 3383
subst 3374 3375 3355 3380 3384
addS 6 1
law 3386
subst 3370 3371 3355 3385 3387
intro 3388
gen 3389
mp 3358 3368 3390
gen 3391
mp 12 3353 3392
intro 3393
+ 0 134
= 3395 134
imp 3 3396
all 3397
+ 0 0
= 3399 0
ind 3
add0 0
law 3402
mp 3400 3401 3403
+ 0 6
= 3405 1
s 2
s 3325
= 3408 134
refl 3407
law 3410
subst 3409 2 1 271 3411
addS 0 1
law 3413
subst 3406 3407 134 3412 3414
intro 3415
gen 3416
mp 3398 3404 3417
mp 4 3394 3418"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 5 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 1 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = ((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = (((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((∃ n3 : Nat, (((Nat.succ n0) + n3) = ((((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (∃ n3 : Nat, (((Nat.succ n1) + n3) = ((((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ n0) + n1) = ((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))) :=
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
