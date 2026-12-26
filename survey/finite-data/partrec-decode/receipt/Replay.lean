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
  peanis_table% "v n7
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
v n5
* 11 11
+ 12 4
= 10 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
* 4 4
+ 21 4
+ 22 11
= 10 23
imp 20 24
imp 25 6
imp 15 26
imp 27 6
v n2
* 29 29
+ 30 2
= 31 11
imp 32 6
all 33
imp 34 6
s 11
+ 36 2
s 29
* 38 38
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 35 44
imp 45 6
v n1
* 47 47
+ 48 2
= 49 10
s 47
+ 51 2
= 52 29
imp 53 6
all 54
imp 55 6
v n3
= 57 2
= 29 47
imp 59 6
imp 58 60
imp 61 6
imp 56 62
+ 29 2
= 64 47
imp 65 6
all 66
imp 67 6
= 57 47
+ 47 29
= 70 2
imp 71 6
imp 69 72
imp 73 6
imp 68 74
imp 75 6
imp 63 76
imp 77 6
imp 78 6
imp 50 79
imp 80 6
imp 81 6
imp 46 82
imp 83 6
= 57 4
= 29 11
imp 86 6
imp 85 87
imp 88 6
imp 84 89
imp 28 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
* 57 57
+ 99 2
= 100 4
imp 101 6
all 102
imp 103 6
s 4
+ 105 2
s 57
* 107 107
= 106 108
imp 109 6
all 110
imp 111 6
imp 112 6
imp 104 113
imp 114 6
+ 30 47
= 116 11
+ 38 2
= 118 57
imp 119 6
all 120
imp 121 6
= 10 47
= 57 29
imp 124 6
imp 123 125
imp 126 6
imp 122 127
+ 57 2
= 129 29
imp 130 6
all 131
imp 132 6
= 10 29
+ 29 57
= 135 47
imp 136 6
imp 134 137
imp 138 6
imp 133 139
imp 140 6
imp 128 141
imp 142 6
imp 143 6
imp 117 144
imp 145 6
imp 146 6
imp 115 147
imp 148 6
= 37 10
imp 150 6
all 151
imp 152 6
+ 99 10
= 2 154
imp 153 155
+ 10 2
= 157 11
imp 158 6
all 159
imp 160 6
* 10 10
+ 162 10
+ 163 57
= 2 164
imp 161 165
imp 166 6
imp 156 167
imp 168 6
= 2 11
imp 169 170
imp 149 171
all 172
all 173
all 174
all 175
all 176
all 177
= 129 11
imp 179 6
all 180
imp 181 6
+ 10 57
+ 183 2
= 184 11
imp 185 6
all 186
imp 187 6
z
= 10 189
imp 190 6
s 10
+ 192 2
= 193 11
imp 194 6
all 195
imp 196 6
imp 191 197
= 57 189
= 29 189
imp 200 6
imp 199 201
imp 202 6
imp 190 203
imp 204 6
imp 198 205
imp 206 6
imp 207 6
imp 188 208
imp 209 6
imp 210 6
imp 182 211
imp 212 6
imp 213 6
imp 161 214
imp 215 6
imp 84 216
all 217
all 218
all 219
all 220
all 221
+ 107 2
= 223 29
imp 224 6
all 225
imp 226 6
+ 48 29
= 2 228
imp 227 229
= 64 57
imp 231 6
all 232
imp 233 6
+ 30 29
+ 235 47
= 2 236
imp 234 237
imp 238 6
imp 230 239
imp 240 6
= 129 47
imp 242 6
all 243
imp 244 6
+ 57 29
+ 246 2
= 247 47
imp 248 6
all 249
imp 250 6
imp 251 6
imp 68 252
imp 253 6
imp 254 6
imp 245 255
imp 256 6
imp 241 257
all 258
all 259
all 260
imp 261 6
imp 222 262
imp 263 6
imp 264 6
imp 178 265
imp 266 6
imp 267 6
imp 98 268
imp 269 6
s 189
s 271
= 193 272
imp 273 6
all 274
imp 275 6
* 272 11
+ 277 57
= 278 4
imp 279 6
imp 276 280
imp 281 6
= 223 272
imp 283 6
all 284
imp 285 6
* 272 10
+ 287 29
= 288 11
imp 289 6
imp 286 290
imp 291 6
= 118 47
imp 293 6
all 294
imp 295 6
* 2 2
+ 297 47
= 10 298
imp 296 299
+ 47 2
= 301 29
imp 302 6
all 303
imp 304 6
+ 48 47
+ 306 2
= 10 307
imp 305 308
imp 309 6
imp 300 310
imp 311 6
s 272
s 313
+ 0 314
= 37 315
imp 316 6
all 317
imp 318 6
= 118 315
imp 320 6
all 321
imp 322 6
= 52 315
imp 324 6
all 325
imp 326 6
+ 4 314
* 272 287
+ 329 314
= 328 330
imp 200 331
imp 199 332
= 29 271
+ 287 271
* 272 335
+ 336 314
= 328 337
imp 334 338
imp 199 339
= 57 271
+ 329 271
+ 342 314
= 328 343
imp 200 344
imp 341 345
+ 336 271
+ 347 314
= 328 348
imp 334 349
imp 341 350
imp 351 6
imp 346 352
imp 353 6
imp 354 6
imp 340 355
imp 356 6
imp 357 6
imp 333 358
imp 359 6
imp 360 6
imp 327 361
imp 362 6
imp 363 6
imp 323 364
imp 365 6
imp 366 6
imp 319 367
imp 368 6
imp 312 369
imp 292 370
imp 282 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
= 118 314
imp 380 6
all 381
imp 382 6
= 2 189
imp 383 384
+ 314 2
= 386 29
imp 387 6
all 388
imp 389 6
v n8
= 328 391
= 106 11
imp 393 6
all 394
imp 395 6
+ 162 11
= 0 397
imp 396 398
+ 11 2
= 400 4
imp 401 6
all 402
imp 403 6
+ 12 11
+ 405 10
= 0 406
imp 404 407
imp 408 6
imp 399 409
imp 410 6
v n9
= 37 412
imp 413 6
all 414
imp 415 6
= 118 412
imp 417 6
all 418
imp 419 6
= 52 412
imp 421 6
all 422
imp 423 6
imp 424 6
imp 420 425
imp 426 6
imp 427 6
imp 416 428
imp 429 6
imp 430 6
imp 411 431
imp 432 6
imp 433 6
imp 312 434
imp 435 6
imp 436 6
imp 292 437
imp 438 6
imp 439 6
imp 282 440
imp 441 6
imp 442 6
imp 392 443
imp 444 6
imp 445 6
all 446
imp 447 6
imp 448 6
all 449
imp 450 6
imp 451 6
all 452
imp 453 6
imp 454 6
all 455
imp 456 6
imp 457 6
all 458
imp 459 6
imp 460 6
all 461
imp 462 6
imp 463 6
all 464
imp 465 6
imp 390 466
imp 467 6
imp 385 468
imp 469 6
imp 470 6
all 471
imp 472 6
all 473
= 118 11
imp 475 6
all 476
imp 477 6
* 38 57
s 479
= 52 480
imp 481 6
all 482
imp 483 6
* 2 480
+ 485 47
= 10 486
imp 487 6
all 488
imp 489 6
imp 490 6
imp 484 491
imp 492 6
imp 493 470
imp 478 494
all 495
all 496
imp 497 6
all 498
imp 499 6
imp 500 6
all 501
imp 502 6
all 503
imp 504 6
imp 474 505
imp 506 6
imp 507 6
imp 379 508
imp 509 6
imp 510 6
imp 270 511
imp 512 6"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
* 17 17
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
* 5 5
+ 233 1
= 234 112
imp 235 89
all 236
imp 237 89
s 112
+ 239 1
* 6 6
= 240 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 238 246
imp 247 89
imp 248 108
imp 232 249
all 250
all 251
all 252
* 168 168
= 240 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 232 259
imp 260 89
imp 248 104
imp 261 262
all 263
all 264
all 265
imp 173 108
all 267
all 268
= 8 233
imp 270 89
all 271
imp 272 89
all 273
= 8 0
imp 275 89
all 276
imp 277 89
imp 278 191
all 279
* 0 0
+ 281 1
= 282 0
imp 283 89
all 284
imp 285 89
+ 51 1
* 51 51
= 287 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
s 233
+ 296 1
= 297 241
imp 298 89
all 299
imp 300 89
all 301
= 234 233
imp 303 89
all 304
imp 305 89
imp 301 89
imp 306 307
imp 308 89
all 309
= 234 17
imp 311 89
all 312
imp 313 89
= 169 241
imp 315 89
all 316
imp 317 89
imp 318 89
imp 314 319
imp 320 89
= 234 239
imp 322 89
all 323
imp 324 89
s 239
+ 326 1
= 327 241
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
all 335
imp 336 89
imp 321 337
all 338
all 339
imp 321 89
all 341
imp 342 89
all 343
s 135
+ 345 1
= 346 18
imp 347 89
all 348
imp 349 89
= 240 17
imp 351 89
all 352
imp 353 89
imp 350 354
all 355
all 356
all 357
= 287 5
imp 359 89
all 360
imp 361 89
imp 362 197
all 363
= 287 6
imp 365 89
all 366
imp 367 89
all 368
= 7 239
imp 370 89
all 371
imp 372 89
* 239 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
= 7 112
imp 388 89
all 389
imp 390 89
+ 69 1
= 392 112
imp 393 89
imp 391 394
imp 395 89
imp 396 89
all 397
imp 398 89
imp 399 89
all 400
imp 401 89
imp 362 402
all 403
all 404
= 287 17
imp 406 89
all 407
imp 408 89
= 287 69
imp 410 89
all 411
imp 412 89
imp 362 413
imp 409 414
all 415
all 416
* 112 1
= 418 17
imp 419 89
all 420
imp 421 89
= 418 69
imp 423 89
all 424
imp 425 89
imp 422 426
all 427
all 428
all 429
= 25 69
imp 431 89
all 432
imp 433 89
imp 362 434
all 435
all 436
= 8 112
imp 438 89
all 439
imp 440 89
= 59 17
imp 442 89
all 443
imp 444 89
imp 441 445
imp 362 446
all 447
imp 121 89
imp 448 449
imp 450 89
imp 451 89
imp 362 452
imp 453 89
imp 454 89
all 455
imp 456 89
all 457
all 458
* 168 112
s 460
= 7 461
imp 462 89
all 463
imp 464 89
* 461 1
+ 466 5
= 467 127
imp 468 89
all 469
imp 470 89
imp 471 89
imp 465 472
imp 473 89
* 1 461
+ 475 5
= 127 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 465 481
imp 482 89
imp 474 483
all 484
all 485
all 486
all 487
imp 483 89
all 489
imp 490 89
all 491
all 492
all 493
* 5 233
s 495
= 58 496
imp 497 89
all 498
imp 499 89
imp 362 500
all 501
* 112 17
* 503 59
* 148 70
= 504 505
all 506
all 507
all 508
all 509
= 287 127
imp 511 89
all 512
imp 513 89
= 8 127
imp 515 89
all 516
imp 517 89
v n5
= 59 519
imp 520 89
all 521
imp 522 89
imp 518 523
imp 362 524
all 525
= 25 112
imp 527 89
all 528
imp 529 89
* 168 519
s 531
* 532 5
* 239 519
s 534
* 535 1
s 536
= 533 537
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 219 544
imp 530 545
imp 526 546
imp 514 547
all 548
all 549
all 550
all 551
s 70
* 5 553
+ 554 1
* 17 555
s 556
s 69
* 558 553
= 557 559
all 560
all 561
all 562
= 59 112
imp 564 89
all 565
imp 566 89
imp 204 567
imp 362 568
all 569
* 6 127
s 571
* 572 1
* 239 127
s 574
* 575 17
s 576
= 573 577
imp 578 89
all 579
imp 580 89
imp 391 581
all 582
imp 583 89
all 584
imp 585 89
imp 570 586
imp 409 587
all 588
all 589
s 374
+ 503 5
* 591 592
+ 17 593
* 1 592
+ 595 17
* 596 239
+ 597 5
= 594 598
all 599
all 600
all 601
all 602
= 169 575
imp 604 89
all 605
imp 606 89
* 1 575
+ 608 17
= 519 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 607 614
imp 615 89
* 575 1
= 617 5
imp 618 89
all 619
imp 620 89
+ 519 5
= 622 609
imp 623 89
all 624
imp 625 89
imp 626 89
imp 607 627
imp 628 89
imp 621 629
imp 616 630
all 631
all 632
all 633
all 634
all 635
= 287 112
imp 637 89
all 638
imp 639 89
= 59 127
imp 641 89
all 642
imp 643 89
imp 441 644
imp 362 645
all 646
= 5 609
imp 648 89
all 649
imp 650 89
imp 651 89
imp 607 652
imp 653 89
= 169 519
imp 655 89
all 656
imp 657 89
v n6
* 168 659
s 660
= 7 661
imp 662 89
all 663
imp 664 89
v n7
* 1 661
+ 667 5
= 666 668
imp 669 89
all 670
imp 671 89
imp 672 89
imp 665 673
imp 674 89
= 112 668
imp 676 89
all 677
imp 678 89
imp 679 89
imp 665 680
imp 681 89
imp 675 682
imp 658 683
all 684
all 685
imp 686 89
imp 654 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 441 692
imp 647 693
imp 640 694
all 695
all 696
all 697
all 698
imp 483 518
all 700
all 701
all 702
all 703
s 127
+ 705 1
s 519
= 706 707
imp 708 89
all 709
imp 710 89
* 705 5
+ 712 112
= 713 519
* 705 1
+ 715 17
= 716 519
imp 717 204
imp 714 718
imp 711 719
all 720
all 721
all 722
all 723
all 724
all 725
= 169 239
imp 727 89
all 728
imp 729 89
+ 374 17
= 731 127
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
= 375 127
imp 739 89
all 740
imp 741 89
imp 742 89
imp 373 743
imp 744 89
imp 745 104
imp 738 746
all 747
all 748
all 749
all 750
imp 483 474
all 752
all 753
all 754
all 755
= 7 575
imp 757 89
all 758
imp 759 89
+ 608 5
= 519 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 760 766
imp 767 89
imp 768 104
imp 616 769
all 770
all 771
all 772
all 773
all 774
= 128 5
imp 776 89
all 777
imp 778 89
* 168 127
s 780
= 7 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 5
= 112 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 675 794
imp 658 795
all 796
all 797
imp 798 89
all 799
imp 800 89
imp 779 801
imp 448 802
imp 362 803
all 804
all 805
all 806
all 807
s 712
= 240 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 112
= 17 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
= 169 659
imp 823 89
all 824
imp 825 89
* 168 666
s 827
= 7 828
imp 829 89
all 830
imp 831 89
v n8
* 1 828
+ 834 5
= 833 835
imp 836 89
all 837
imp 838 89
imp 839 89
imp 832 840
imp 841 89
imp 842 483
imp 826 843
all 844
all 845
imp 846 89
imp 822 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
all 855
all 856
all 857
all 858
* 168 833
s 860
= 7 861
imp 862 89
all 863
imp 864 89
v n9
* 1 861
+ 867 5
= 866 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 865 873
imp 874 89
imp 875 675
imp 658 876
all 877
all 878
= 169 112
imp 880 89
all 881
imp 882 89
= 519 787
imp 884 89
all 885
imp 886 89
imp 887 89
imp 785 888
imp 889 89
imp 890 675
imp 883 891
imp 879 892
all 893
all 894
all 895
all 896
all 897
all 898
all 899
+ 233 17
= 1 901
imp 354 902
+ 227 17
+ 904 5
= 1 905
imp 530 906
imp 907 89
imp 903 908
imp 909 89
* 112 112
+ 911 1
= 912 5
imp 913 89
all 914
imp 915 89
* 239 239
= 7 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 530 924
imp 910 925
all 926
all 927
all 928
= 228 5
imp 930 89
all 931
imp 932 89
= 7 254
imp 934 89
all 935
imp 936 89
imp 937 89
imp 933 938
imp 939 89
imp 354 940
imp 910 941
all 942
all 943
all 944
+ 707 1
= 946 127
imp 947 89
all 948
imp 949 89
+ 911 127
= 1 951
imp 950 952
= 128 519
imp 954 89
all 955
imp 956 89
* 127 127
+ 958 127
+ 959 112
= 1 960
imp 957 961
imp 962 89
imp 953 963
imp 964 89
= 127 17
= 112 5
imp 967 89
imp 966 968
imp 969 89
imp 910 970
imp 965 971
all 972
all 973
all 974
all 975
all 976
= 228 519
imp 978 89
all 979
imp 980 89
= 946 254
imp 982 89
all 983
imp 984 89
imp 985 89
imp 981 986
imp 987 89
= 234 127
= 112 1
imp 37 89
imp 990 991
imp 992 89
imp 219 993
+ 5 17
= 995 1
imp 996 89
imp 967 997
imp 998 89
imp 108 999
imp 1000 89
imp 994 1001
imp 1002 89
imp 1003 89
imp 989 1004
imp 1005 89
imp 1006 89
imp 988 1007
imp 1008 89
= 706 112
imp 1010 89
all 1011
imp 1012 89
+ 227 112
= 127 1014
imp 1013 1015
= 113 127
imp 1017 89
all 1018
imp 1019 89
+ 911 112
+ 1021 17
= 127 1022
imp 1020 1023
imp 1024 89
imp 1016 1025
imp 1026 89
imp 1009 1027
all 1028
all 1029
all 1030
all 1031
all 1032
= 5 1014
imp 1013 1034
= 5 1022
imp 1020 1036
imp 1037 89
imp 1035 1038
imp 1039 89
= 1 1014
imp 1013 1041
= 1 1022
imp 1020 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 104
imp 1040 1048
all 1049
all 1050
all 1051
all 1052
imp 910 121
all 1054
all 1055
all 1056
imp 910 108
all 1058
all 1059
all 1060
+ 112 17
+ 1062 1
= 1063 5
imp 1064 89
all 1065
imp 1066 89
imp 910 1067
all 1068
all 1069
all 1070
= 240 5
imp 1072 89
all 1073
imp 1074 89
imp 192 1075
imp 910 1076
all 1077
all 1078
all 1079
* 1 1
+ 1081 5
= 0 1082
imp 186 1083
+ 233 5
+ 1085 1
= 0 1086
imp 204 1087
imp 1088 89
imp 1084 1089
imp 1090 89
= 5 0
imp 1092 192
imp 1093 89
imp 1091 1094
all 1095
all 1096
imp 121 200
imp 1098 89
imp 910 1099
all 1100
all 1101
all 1102
s 51
= 706 1104
imp 1105 89
all 1106
imp 1107 89
* 1104 519
+ 1109 112
= 1110 659
imp 1111 89
imp 1108 1112
imp 1113 89
= 240 1104
imp 1115 89
all 1116
imp 1117 89
* 1104 127
+ 1119 17
= 1120 519
imp 1121 89
imp 1118 1122
imp 1123 89
= 127 1082
imp 186 1125
= 127 1086
imp 204 1127
imp 1128 89
imp 1126 1129
imp 1130 89
s 1104
s 1132
+ 666 1133
= 946 1134
imp 1135 89
all 1136
imp 1137 89
= 169 1134
imp 1139 89
all 1140
imp 1141 89
= 7 1134
imp 1143 89
all 1144
imp 1145 89
= 112 0
= 17 0
+ 659 1133
* 1104 1119
+ 1150 1133
= 1149 1151
imp 1148 1152
imp 1147 1153
= 17 51
+ 1119 51
* 1104 1156
+ 1157 1133
= 1149 1158
imp 1155 1159
imp 1147 1160
= 112 51
+ 1150 51
+ 1163 1133
= 1149 1164
imp 1148 1165
imp 1162 1166
+ 1157 51
+ 1168 1133
= 1149 1169
imp 1155 1170
imp 1162 1171
imp 1172 89
imp 1167 1173
imp 1174 89
imp 1175 89
imp 1161 1176
imp 1177 89
imp 1178 89
imp 1154 1179
imp 1180 89
imp 1181 89
imp 1146 1182
imp 1183 89
imp 1184 89
imp 1142 1185
imp 1186 89
imp 1187 89
imp 1138 1188
imp 1189 89
imp 1131 1190
imp 1124 1191
imp 1114 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
= 17 1082
imp 186 1201
= 17 1086
imp 204 1203
imp 1204 89
imp 1202 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
all 1213
imp 910 89
all 1215
imp 1216 89
all 1217
all 1218
= 169 1133
imp 1220 89
all 1221
imp 1222 89
imp 1223 191
+ 1133 1
= 1225 17
imp 1226 89
all 1227
imp 1228 89
= 1149 833
s 659
+ 1231 1
= 1232 519
imp 1233 89
all 1234
imp 1235 89
+ 958 519
= 666 1237
imp 1236 1238
+ 519 1
= 1240 659
imp 1241 89
all 1242
imp 1243 89
* 519 519
+ 1245 519
+ 1246 127
= 666 1247
imp 1244 1248
imp 1249 89
imp 1239 1250
imp 1251 89
= 946 866
imp 1253 89
all 1254
imp 1255 89
= 169 866
imp 1257 89
all 1258
imp 1259 89
= 7 866
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1260 1265
imp 1266 89
imp 1267 89
imp 1256 1268
imp 1269 89
imp 1270 89
imp 1252 1271
imp 1272 89
imp 1273 89
imp 1131 1274
imp 1275 89
imp 1276 89
imp 1124 1277
imp 1278 89
imp 1279 89
imp 1114 1280
imp 1281 89
imp 1282 89
imp 1230 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1229 1306
imp 1307 89
imp 1224 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
all 1313
imp 219 1313
all 1315
imp 483 1310
imp 658 1317
all 1318
all 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1316 1326
all 1327
all 1326
imp 1329 89
imp 1314 1330
imp 1331 89
imp 1332 89
imp 1200 1333
imp 1334 89
s 666
+ 1336 1
= 1337 659
imp 1338 89
all 1339
imp 1340 89
+ 1245 659
= 127 1342
imp 1341 1343
+ 659 1
= 1345 666
imp 1346 89
all 1347
imp 1348 89
* 659 659
+ 1350 659
+ 1351 519
= 127 1352
imp 1349 1353
imp 1354 89
imp 1344 1355
imp 1356 89
= 112 659
= 17 519
imp 1359 89
imp 1358 1360
imp 1361 89
imp 1009 1362
imp 1357 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
= 912 659
imp 1372 89
all 1373
imp 1374 89
= 1232 917
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1375 1380
imp 1381 89
+ 227 5
= 1383 519
= 127 5
= 112 17
imp 1386 89
imp 1385 1387
imp 1388 89
imp 883 1389
+ 17 112
= 1391 5
imp 1392 89
imp 966 1393
imp 1394 89
imp 117 1395
imp 1396 89
imp 1390 1397
imp 1398 89
imp 1399 89
imp 1384 1400
imp 1401 89
imp 1402 89
imp 1382 1403
imp 1404 89
= 1 519
imp 965 1406
imp 1405 1407
all 1408
all 1409
all 1410
all 1411
all 1412
all 1413
= 113 519
imp 1415 89
all 1416
imp 1417 89
+ 127 112
+ 1419 1
= 1420 519
imp 1421 89
all 1422
imp 1423 89
= 127 0
imp 1425 89
= 706 519
imp 1427 89
all 1428
imp 1429 89
imp 1426 1430
imp 1148 89
imp 1147 1432
imp 1433 89
imp 1425 1434
imp 1435 89
imp 1431 1436
imp 1437 89
imp 1438 89
imp 1424 1439
imp 1440 89
imp 1441 89
imp 1418 1442
imp 1443 89
imp 1444 89
imp 957 1445
imp 1446 89
imp 1009 1447
all 1448
all 1449
all 1450
all 1451
all 1452
imp 1067 89
imp 108 1454
imp 1455 89
imp 1456 89
imp 121 1457
imp 1458 89
imp 910 1459
all 1460
all 1461
all 1462
imp 1463 89
imp 1453 1464
imp 1465 89
imp 1466 89
imp 1414 1467
imp 1468 89
imp 1469 89
imp 1371 1470
imp 1471 89
hyp
s 833
+ 1474 1
= 1475 666
imp 1476 89
all 1477
imp 1478 89
+ 1350 666
= 1 1480
imp 1479 1481
+ 666 1
= 1483 833
imp 1484 89
all 1485
imp 1486 89
* 666 666
+ 1488 666
+ 1489 659
= 1 1490
imp 1487 1491
imp 1492 89
imp 1482 1493
imp 1494 89
= 127 666
imp 1358 89
imp 1496 1497
imp 1498 89
imp 1495 1499
imp 965 1500
= 1 1237
imp 1236 1502
= 1 1247
imp 1244 1504
imp 1505 89
imp 1503 1506
imp 1507 89
s 866
+ 1509 1
= 1510 17
imp 1511 89
all 1512
imp 1513 89
+ 233 833
= 1 1515
imp 1514 1516
= 25 866
imp 1518 89
all 1519
imp 1520 89
* 833 833
+ 1522 833
+ 1523 5
= 1 1524
imp 1521 1525
imp 1526 89
imp 1517 1527
imp 1528 89
= 519 833
imp 1385 89
imp 1530 1531
imp 1532 89
imp 1529 1533
imp 1508 1534
all 1535
= 1 1342
imp 1341 1537
= 1 1352
imp 1349 1539
imp 1540 89
imp 1538 1541
imp 1542 89
= 659 17
= 519 5
imp 1545 89
imp 1544 1546
imp 1547 89
imp 910 1548
imp 1543 1549
all 1550
all 1551
= 1475 127
imp 1553 89
all 1554
imp 1555 89
+ 911 666
= 1 1557
imp 1556 1558
= 128 833
imp 1560 89
all 1561
imp 1562 89
+ 1489 112
= 1 1564
imp 1563 1565
imp 1566 89
imp 1559 1567
imp 1568 89
= 666 17
imp 1570 968
imp 1571 89
imp 910 1572
imp 1569 1573
all 1574
all 1575
all 1576
spec 976 112 1473
spec 1577 17 1578
spec 1552 659 1579
spec 1536 519 1580
spec 1501 127 1581
= 127 1
imp 1583 1387
imp 1584 89
imp 391 1585
= 1391 1
imp 1587 89
imp 966 1588
imp 1589 89
imp 121 1590
imp 1591 89
imp 1586 1592
imp 1593 89
imp 1594 89
imp 978 1595
imp 1596 89
imp 1597 89
imp 1382 1598
imp 1599 89
= 519 951
imp 950 1601
= 519 960
imp 957 1603
imp 1604 89
imp 1602 1605
imp 1606 89
imp 1600 1607
= 228 666
imp 1609 89
all 1610
imp 1611 89
= 1337 254
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1612 1617
imp 1618 89
= 234 659
= 519 1
imp 1621 1531
imp 1622 89
imp 219 1623
+ 5 127
= 1625 1
imp 1626 89
imp 1545 1627
imp 1628 89
imp 108 1629
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1620 1634
imp 1635 89
imp 1636 89
imp 1619 1637
imp 1638 89
= 659 1237
imp 1236 1640
= 659 1247
imp 1244 1642
imp 1643 89
imp 1641 1644
imp 1645 89
imp 1639 1646
all 1647
= 228 833
imp 1649 89
all 1650
imp 1651 89
= 1475 254
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1652 1657
imp 1658 89
= 234 666
= 659 1
imp 1661 991
imp 1662 89
imp 219 1663
= 659 5
imp 1665 997
imp 1666 89
imp 108 1667
imp 1668 89
imp 1664 1669
imp 1670 89
imp 1671 89
imp 1660 1672
imp 1673 89
imp 1674 89
imp 1659 1675
imp 1676 89
= 1337 112
imp 1678 89
all 1679
imp 1680 89
+ 227 659
= 666 1682
imp 1681 1683
= 113 666
imp 1685 89
all 1686
imp 1687 89
+ 1351 17
= 666 1689
imp 1688 1690
imp 1691 89
imp 1684 1692
imp 1693 89
imp 1677 1694
all 1695
all 1696
= 228 866
imp 1698 89
all 1699
imp 1700 89
= 1510 254
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1701 1706
imp 1707 89
= 234 833
imp 1709 1004
imp 1710 89
imp 1711 89
imp 1708 1712
imp 1713 89
= 833 1014
imp 1013 1715
= 833 1022
imp 1020 1717
imp 1718 89
imp 1716 1719
imp 1720 89
imp 1714 1721
all 1722
all 1723
all 1724
spec 1032 127 1473
spec 1725 112 1726
spec 1697 17 1727
spec 1648 5 1728
spec 1608 1 1729
mp 1009 1730 1473
mp 1027 1582 1731
mp 1357 1732 1473
intro 1733
intro 1734
gen 1735
gen 1736
gen 1737
gen 1738
gen 1739
gen 1740
gen 1741
mp 1371 1473 1742
= 5 1237
imp 1236 1744
= 5 1247
imp 1244 1746
imp 1747 89
imp 1745 1748
imp 1749 89
imp 1508 104
imp 1750 1751
= 5 1342
imp 1341 1753
= 5 1352
imp 1349 1755
imp 1756 89
imp 1754 1757
imp 1758 89
imp 1543 104
imp 1759 1760
all 1761
= 1475 112
imp 1763 89
all 1764
imp 1765 89
+ 227 666
= 5 1767
imp 1766 1768
= 113 833
imp 1770 89
all 1771
imp 1772 89
+ 1489 17
= 5 1774
imp 1773 1775
imp 1776 89
imp 1769 1777
imp 1778 89
= 1 1767
imp 1766 1780
= 1 1774
imp 1773 1782
imp 1783 89
imp 1781 1784
imp 1785 89
imp 1786 104
imp 1779 1787
all 1788
all 1789
spec 1052 127 1473
spec 1790 112 1791
spec 1762 1 1792
spec 1752 519 1793
mp 965 1794 1473
+ 958 1
= 1796 666
imp 1797 89
all 1798
imp 1799 89
* 705 705
= 1337 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
= 7 127
imp 1809 89
all 1810
imp 1811 89
= 127 112
imp 1813 89
imp 1621 1814
imp 1815 89
imp 1812 1816
= 519 112
+ 112 127
= 1819 1
imp 1820 89
imp 1818 1821
imp 1822 89
imp 779 1823
imp 1824 89
imp 1817 1825
imp 1826 89
imp 1827 89
imp 1372 1828
imp 1829 89
imp 1830 89
imp 1808 1831
imp 1832 89
imp 1833 1646
imp 1661 1546
imp 1835 89
imp 219 1836
+ 5 519
= 1838 1
imp 1839 89
imp 1665 1840
imp 1841 89
imp 108 1842
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 89
imp 1660 1847
imp 1848 89
imp 1849 89
imp 1659 1850
imp 1851 89
= 666 1342
imp 1341 1853
= 666 1352
imp 1349 1855
imp 1856 89
imp 1854 1857
imp 1858 89
imp 1852 1859
all 1860
= 666 1
imp 1862 991
imp 1863 89
imp 219 1864
= 666 5
imp 1866 997
imp 1867 89
imp 108 1868
imp 1869 89
imp 1865 1870
imp 1871 89
imp 1872 89
imp 1709 1873
imp 1874 89
imp 1875 89
imp 1708 1876
imp 1877 89
= 833 1767
imp 1766 1879
= 833 1774
imp 1773 1881
imp 1882 89
imp 1880 1883
imp 1884 89
imp 1878 1885
all 1886
all 1887
v n10
= 228 1889
imp 1890 89
all 1891
imp 1892 89
s 1889
+ 1894 1
= 1895 254
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1893 1900
imp 1901 89
= 234 866
imp 1903 1004
imp 1904 89
imp 1905 89
imp 1902 1906
imp 1907 89
= 866 1014
imp 1013 1909
= 866 1022
imp 1020 1911
imp 1912 89
imp 1910 1913
imp 1914 89
imp 1908 1915
all 1916
all 1917
all 1918
spec 1032 519 1473
spec 1919 127 1920
spec 1888 112 1921
spec 1861 17 1922
spec 1834 5 1923
mp 1405 1924 1473
mp 1607 1795 1925
intro 1926
intro 1927
gen 1928
gen 1929
gen 1930
gen 1931
gen 1932
gen 1933
mp 1414 1473 1934
= 1240 5
imp 1936 89
all 1937
imp 1938 89
imp 965 1939
= 1232 17
imp 1941 89
all 1942
imp 1943 89
+ 233 519
= 1 1945
imp 1944 1946
= 25 659
imp 1948 89
all 1949
imp 1950 89
+ 1246 5
= 1 1952
imp 1951 1953
imp 1954 89
imp 1947 1955
imp 1956 89
= 1345 5
imp 1958 89
all 1959
imp 1960 89
imp 1957 1961
all 1962
spec 1056 112 1473
spec 1963 17 1964
spec 1940 127 1965
mp 1027 1966 1473
mp 957 1473 1967
imp 965 779
imp 1957 108
all 1970
spec 1060 112 1473
spec 1971 17 1972
spec 1969 127 1973
mp 1027 1974 1473
mp 1418 1473 1975
+ 519 127
+ 1977 1
= 1978 5
imp 1979 89
all 1980
imp 1981 89
imp 965 1982
+ 659 17
+ 1984 1
= 1985 5
imp 1986 89
all 1987
imp 1988 89
imp 1957 1989
all 1990
spec 1070 112 1473
spec 1991 17 1992
spec 1983 127 1993
mp 1027 1994 1473
mp 1424 1473 1995
= 946 5
imp 1997 89
all 1998
imp 1999 89
imp 192 2000
imp 965 2001
= 1232 5
imp 2003 89
all 2004
imp 2005 89
imp 192 2006
imp 1957 2007
all 2008
spec 1079 112 1473
spec 2009 17 2010
spec 2002 127 2011
mp 1027 2012 1473
mp 1426 2013 1473
intro 2014
mp 1431 1473 2015
= 0 1014
imp 1013 2017
= 0 1022
imp 1020 2019
imp 2020 89
imp 2018 2021
imp 2022 89
+ 1081 127
= 0 2024
imp 2000 2025
= 8 519
imp 2027 89
all 2028
imp 2029 89
+ 959 1
= 0 2031
imp 2030 2032
imp 2033 89
imp 2026 2034
imp 2035 89
imp 1425 192
imp 2037 89
imp 2036 2038
spec 1096 112 1473
spec 2039 17 2040
subst 965 127 0 1473 1473
mp 2023 2041 2042
intro 2043
mp 1435 2016 2044
intro 2045
mp 1438 1996 2046
intro 2047
mp 1441 1976 2048
intro 2049
mp 1444 1968 2050
intro 2051
intro 2052
mp 1027 2053 1731
intro 2054
gen 2055
gen 2056
gen 2057
gen 2058
gen 2059
mp 1453 1473 2060
imp 1047 779
= 946 17
imp 2063 89
all 2064
imp 2065 89
+ 233 127
= 1 2067
imp 2066 2068
= 25 519
imp 2070 89
all 2071
imp 2072 89
+ 959 5
= 1 2074
imp 2073 2075
imp 2076 89
imp 2069 2077
imp 2078 89
imp 2079 1939
all 2080
spec 1056 17 1473
spec 2081 5 2082
spec 2062 1 2083
mp 910 2084 1473
mp 121 1473 2085
imp 1047 121
imp 2079 108
all 2088
spec 1060 17 1473
spec 2089 5 2090
spec 2087 1 2091
mp 910 2092 1473
mp 108 1473 2093
= 1420 5
imp 2095 89
all 2096
imp 2097 89
imp 1047 2098
+ 519 17
+ 2100 1
= 2101 5
imp 2102 89
all 2103
imp 2104 89
imp 2079 2105
all 2106
spec 1070 17 1473
spec 2107 5 2108
spec 2099 1 2109
mp 910 2110 1473
mp 1067 2094 2111
intro 2112
mp 1456 2086 2113
intro 2114
intro 2115
gen 2116
gen 2117
gen 2118
mp 1463 2061 2119
intro 2120
mp 1466 1935 2121
intro 2122
mp 1469 1743 2123
intro 2124
mp 1472 1473 2125
mp 1200 1473 1473
mp 1314 1473 1473
mp 1329 2128 1473
intro 2129
mp 1332 2127 2130
intro 2131
mp 1335 2126 2132
intro 2133
intro 2134
spec 1327 1 1473
spec 1313 1 1473
intro 2137
gen 2138
mp 1316 2136 2139
gen 2140
mp 1329 2135 2141
intro 2142
= 7 168
imp 2144 89
all 2145
imp 2146 89
imp 2147 1313
all 2148
= 169 707
imp 2150 89
all 2151
imp 2152 89
imp 2153 1317
all 2154
all 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2149 2162
imp 1327 2163
all 2164
= 7 0
imp 2166 89
all 2167
imp 2168 89
imp 2169 1313
all 2170
= 169 0
imp 2172 89
all 2173
imp 2174 89
imp 2175 1317
all 2176
all 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2171 2184
ind 1327
= 0 476
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 465 2191
imp 2192 89
imp 2193 1310
imp 2175 2194
all 2195
all 2196
imp 2197 89
all 2198
imp 2199 89
spec 2182 0 1473
* 168 0
s 2202
= 7 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 5
= 0 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 1310
imp 2175 2217
all 2218
all 2219
spec 2198 0 1473
= 169 17
imp 2222 89
all 2223
imp 2224 89
spec 181 5 1473
= 2 17
imp 2227 89
all 2228
imp 2229 89
= 240 0
imp 2231 89
all 2232
imp 2233 89
imp 97 1075
imp 2234 2235
= 706 17
imp 2237 89
all 2238
imp 2239 89
= 706 5
imp 2241 89
all 2242
imp 2243 89
imp 108 2244
imp 2240 2245
all 2246
spec 125 6 1473
spec 2247 0 2248
spec 2236 5 2249
mp 2175 2250 1473
spec 97 5 1473
mp 2230 2251 2252
mp 2225 2226 2253
intro 2254
dne 2255
intro 2256
intro 2257
gen 2258
gen 2259
mp 2220 2221 2260
intro 2261
mp 2200 2201 2262
intro 2263
intro 2264
mp 2185 2186 2265
imp 373 1313
spec 2267 1 1473
= 25 168
imp 2269 89
all 2270
imp 2271 89
imp 121 186
imp 883 2273
imp 108 1075
imp 354 2275
all 2276
spec 125 193 1473
spec 2277 5 2278
spec 2274 6 2279
mp 219 2280 1473
spec 102 5 1473
mp 2272 2281 2282
mp 2147 2268 2283
intro 2284
gen 2285
mp 1316 1473 2286
= 169 1231
imp 2288 89
all 2289
imp 2290 89
imp 2291 1317
all 2292
all 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
= 169 1336
imp 2301 89
all 2302
imp 2303 89
imp 2304 1317
all 2305
all 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
= 706 1133
imp 2314 89
all 2315
imp 2316 89
imp 2317 191
= 1225 127
imp 2319 89
all 2320
imp 2321 89
= 1149 1889
v n11
= 946 2324
imp 2325 89
all 2326
imp 2327 89
= 169 2324
imp 2329 89
all 2330
imp 2331 89
= 7 2324
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
imp 2332 2337
imp 2338 89
imp 2339 89
imp 2328 2340
imp 2341 89
imp 2342 89
imp 1252 2343
imp 2344 89
imp 2345 89
imp 1131 2346
imp 2347 89
imp 2348 89
imp 1124 2349
imp 2350 89
imp 2351 89
imp 1114 2352
imp 2353 89
imp 2354 89
imp 2323 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2322 2378
imp 2379 89
imp 2318 2380
imp 2381 89
imp 2382 89
all 2383
= 240 239
imp 2385 89
all 2386
imp 2387 89
= 7 705
imp 2389 89
all 2390
imp 2391 89
imp 2392 1313
spec 2393 17 1473
spec 92 168 1473
mp 2388 2394 2395
= 169 1474
imp 2397 89
all 2398
imp 2399 89
imp 2400 1317
all 2401
all 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
* 1231 5
s 2410
= 240 2411
imp 2412 89
all 2413
imp 2414 89
* 1 2411
+ 2416 112
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2415 2422
imp 2423 89
= 169 833
imp 2425 89
all 2426
imp 2427 89
imp 675 483
imp 2428 2429
all 2430
all 2431
imp 2432 89
imp 2424 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
* 1336 5
s 2441
= 240 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 112
= 17 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
imp 1260 843
all 2456
all 2457
imp 2458 89
imp 2455 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 875 483
imp 826 2468
all 2469
all 2470
imp 2471 89
imp 822 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
all 2480
= 1889 835
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 832 2486
imp 2487 89
imp 2488 483
imp 826 2489
all 2490
all 2491
imp 2492 89
imp 822 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
all 2501
all 2502
spec 858 17 1473
spec 2503 5 2504
spec 2481 112 2505
spec 2467 1 2506
= 169 1509
imp 2508 89
all 2509
imp 2510 89
imp 2511 1317
all 2512
all 2513
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
= 169 1894
imp 2521 89
all 2522
imp 2523 89
imp 2524 1317
all 2525
all 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
= 519 476
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 465 2538
imp 2539 89
imp 2540 1310
imp 2511 2541
all 2542
all 2543
imp 2544 89
all 2545
imp 2546 89
spec 2531 5 1473
spec 2545 1 1473
= 5 666
imp 2550 89
= 240 866
imp 2552 89
all 2553
imp 2554 89
* 239 666
s 2556
= 7 2557
imp 2558 89
all 2559
imp 2560 89
* 1 2557
+ 2562 5
= 833 2563
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
imp 2561 2568
imp 2569 89
= 240 1133
imp 2571 89
all 2572
imp 2573 89
imp 2574 191
= 1225 112
imp 2576 89
all 2577
imp 2578 89
= 1149 866
= 946 1889
imp 2581 89
all 2582
imp 2583 89
= 169 1889
imp 2585 89
all 2586
imp 2587 89
= 7 1889
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2588 2593
imp 2594 89
imp 2595 89
imp 2584 2596
imp 2597 89
imp 2598 89
imp 1252 2599
imp 2600 89
imp 2601 89
imp 1131 2602
imp 2603 89
imp 2604 89
imp 1124 2605
imp 2606 89
imp 2607 89
imp 1114 2608
imp 2609 89
imp 2610 89
imp 2580 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2579 2634
imp 2635 89
imp 2575 2636
imp 2637 89
imp 2570 2638
imp 2555 2639
imp 875 1310
imp 2588 2641
all 2642
spec 2643 5 1473
spec 2640 1 2644
mp 2428 2645 1473
= 7 532
imp 2647 89
all 2648
imp 2649 89
* 1 532
+ 2651 5
= 659 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
imp 875 2659
imp 2588 2660
all 2661
all 2662
* 168 866
s 2664
= 7 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 5
= 1889 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 675
imp 2332 2679
all 2680
all 2681
imp 768 2570
imp 2555 2683
imp 2682 2684
v n12
= 169 2686
imp 2687 89
all 2688
imp 2689 89
* 168 1889
s 2691
= 7 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 5
= 2324 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 842
imp 2690 2706
all 2707
all 2708
imp 2659 875
imp 2588 2710
imp 2709 2711
all 2712
* 168 2324
s 2714
= 7 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 5
= 2686 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 875
imp 658 2729
all 2730
all 2731
imp 675 2678
imp 883 2733
imp 2732 2734
all 2735
all 2736
* 168 2686
s 2738
= 7 2739
imp 2740 89
all 2741
imp 2742 89
v n13
* 1 2739
+ 2745 5
= 2744 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2743 2751
imp 2752 89
= 1889 668
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 665 2758
imp 2759 89
imp 2753 2760
imp 658 2761
all 2762
all 2763
= 833 787
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 785 2769
imp 2770 89
imp 2771 2705
imp 883 2772
imp 2764 2773
all 2774
all 2775
all 2776
* 168 2744
s 2778
= 7 2779
imp 2780 89
all 2781
imp 2782 89
v n14
* 1 2779
+ 2785 5
= 2784 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2783 2791
imp 2792 89
imp 2793 675
imp 658 2794
all 2795
all 2796
imp 890 2728
imp 883 2798
imp 2797 2799
all 2800
all 2801
all 2802
all 2803
v n15
= 2805 868
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 865 2810
imp 2811 89
imp 2812 675
imp 658 2813
all 2814
all 2815
= 2744 668
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 665 2821
imp 2822 89
imp 890 2823
imp 883 2824
imp 2816 2825
all 2826
all 2827
all 2828
all 2829
all 2830
spec 899 659 1473
spec 2831 519 2832
spec 2804 112 2833
spec 2777 17 2834
spec 2737 666 2835
spec 2713 5 2836
spec 2685 1 2837
mp 2663 2838 1473
mp 2428 2839 1473
mp 483 2840 1473
mp 675 2646 2841
intro 2842
= 25 833
imp 2844 89
all 2845
imp 2846 89
= 17 1
imp 2848 89
imp 2849 1075
imp 121 2850
spec 210 5 1473
spec 2851 666 2852
= 240 6
imp 2854 89
all 2855
imp 2856 89
imp 2857 121
spec 268 5 1473
spec 2858 666 2859
mp 2400 2860 1473
mp 2847 2853 2861
mp 2551 2862 1473
mp 2428 2843 2863
mp 1310 1473 2864
intro 2865
= 7 1133
imp 2867 89
all 2868
imp 2869 89
imp 2870 1092
= 1225 5
imp 2872 89
all 2873
imp 2874 89
= 1149 666
= 833 1237
imp 1236 2877
= 833 1247
imp 1244 2879
imp 2880 89
imp 2878 2881
imp 2882 89
= 946 833
imp 2884 89
all 2885
imp 2886 89
= 7 833
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2428 2892
imp 2893 89
imp 2894 89
imp 2887 2895
imp 2896 89
imp 2897 89
imp 2883 2898
imp 2899 89
imp 2900 89
imp 1131 2901
imp 2902 89
imp 2903 89
imp 1124 2904
imp 2905 89
imp 2906 89
imp 1114 2907
imp 2908 89
imp 2909 89
imp 2876 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2875 2933
imp 2934 89
imp 2871 2935
imp 2936 89
= 1 17
refl 5
law 2939
subst 2938 5 666 1473 2940
= 1510 1133
imp 2942 89
all 2943
imp 2944 89
imp 2945 191
= 1225 866
imp 2947 89
all 2948
imp 2949 89
= 1149 2805
v n16
= 946 2952
imp 2953 89
all 2954
imp 2955 89
= 169 2952
imp 2957 89
all 2958
imp 2959 89
= 7 2952
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2960 2965
imp 2966 89
imp 2967 89
imp 2956 2968
imp 2969 89
imp 2970 89
imp 1252 2971
imp 2972 89
imp 2973 89
imp 1131 2974
imp 2975 89
imp 2976 89
imp 1124 2977
imp 2978 89
imp 2979 89
imp 1114 2980
imp 2981 89
imp 2982 89
imp 2951 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2950 3006
imp 3007 89
imp 2946 3008
imp 3009 89
* 1474 112
s 3011
= 7 3012
imp 3013 89
all 3014
imp 3015 89
* 1 3012
+ 3017 5
= 127 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3016 3023
imp 3024 89
= 946 3012
imp 3026 89
all 3027
imp 3028 89
+ 3017 519
= 127 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
* 1509 127
s 3038
= 1232 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 659
= 519 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
= 7 3039
imp 3053 89
all 3054
imp 3055 89
+ 3044 5
= 519 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 1621
imp 3052 3065
* 1894 519
s 3067
= 169 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 17
= 659 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
= 7 3068
imp 3082 89
all 3083
imp 3084 89
+ 3073 5
= 659 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3085 3091
imp 3092 89
imp 3093 104
imp 3081 3094
all 3095
* 239 659
s 3097
= 169 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 17
= 666 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
= 7 3098
imp 3112 89
all 3113
imp 3114 89
+ 3103 5
= 666 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3115 3121
imp 3122 89
imp 3123 104
imp 3111 3124
all 3125
all 3126
= 833 609
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 607 3132
imp 3133 89
= 833 761
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 760 3139
imp 3140 89
imp 3141 104
imp 3134 3142
all 3143
all 3144
all 3145
spec 774 112 1473
spec 3146 17 3147
spec 3127 666 3148
spec 3096 127 3149
spec 3066 1 3150
mp 3037 3151 1473
= 169 572
imp 3153 89
all 3154
imp 3155 89
* 1 572
+ 3157 17
= 519 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3156 3163
imp 3164 89
subst 3165 5 666 1473 1473
mp 3025 3152 3166
subst 3010 127 1 3167 1473
subst 2937 666 5 2941 3168
mp 1310 1473 3169
intro 3170
mp 2551 2866 3171
intro 3172
dne 3173
intro 3174
intro 3175
gen 3176
gen 3177
mp 2403 2549 3178
intro 3179
mp 2547 2548 3180
intro 3181
intro 3182
mp 2432 1473 1473
intro 3184
intro 3185
mp 2434 1473 3186
intro 3187
dne 3188
mp 2432 3183 3189
intro 3190
mp 2424 1473 1473
intro 3192
intro 3193
mp 2434 1473 3194
intro 3195
dne 3196
mp 2424 3191 3197
intro 3198
mp 2435 3199 1473
mp 2533 1473 3200
intro 3201
gen 3202
mp 2437 1473 3203
intro 3204
dne 3205
mp 2520 1473 3206
intro 3207
gen 3208
mp 2440 2507 3209
intro 3210
dne 3211
mp 2409 1473 3212
intro 3213
gen 3214
mp 2384 2396 3215
intro 3216
dne 3217
mp 2313 1473 3218
intro 3219
gen 3220
mp 1322 1473 3221
intro 3222
dne 3223
mp 2300 1473 3224
intro 3225
gen 3226
mp 1325 2287 3227
intro 3228
dne 3229
intro 3230
intro 3231
gen 3232
mp 2165 2266 3233
mp 1328 2143 3234
intro 3235
imp 2870 89
spec 225 1 1473
spec 224 1133 3238
mp 3237 3239 1473
imp 2638 89
all 3241
imp 3242 89
= 7 1104
imp 3244 89
all 3245
imp 3246 89
* 1104 5
+ 3248 1
= 3249 17
imp 3250 89
imp 3247 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
= 287 1104
imp 3259 89
all 3260
imp 3261 89
spec 404 1 1473
spec 403 1104 3263
+ 51 51
= 3265 1104
spec 3260 51 1473
= 1 1104
= 1 3265
= 3265 1
+ 51 0
s 3271
= 3272 193
add0 51
law 3274
refl 3272
law 3276
subst 3273 3271 51 3275 3277
addS 51 0
law 3279
subst 3270 3272 1104 3278 3280
refl 3265
law 3282
subst 3269 3265 1104 3281 3283
refl 1104
law 3285
subst 3268 1104 3265 3284 3286
mp 3266 3267 3287
intro 3288
mp 3262 3264 3289
imp 2384 89
= 946 1133
imp 3292 89
all 3293
imp 3294 89
imp 3295 191
= 1225 519
imp 3297 89
all 3298
imp 3299 89
= 1149 2324
= 946 2686
imp 3302 89
all 3303
imp 3304 89
= 7 2686
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 2690 3310
imp 3311 89
imp 3312 89
imp 3305 3313
imp 3314 89
imp 3315 89
imp 1252 3316
imp 3317 89
imp 3318 89
imp 1131 3319
imp 3320 89
imp 3321 89
imp 1124 3322
imp 3323 89
imp 3324 89
imp 1114 3325
imp 3326 89
imp 3327 89
imp 3301 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3300 3351
imp 3352 89
imp 3296 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
= 3249 112
imp 3359 89
imp 3247 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
= 392 127
imp 3368 89
imp 391 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 362 3377
spec 404 5 1473
spec 3378 1104 3379
mp 3262 3380 3289
= 1232 1133
imp 3382 89
all 3383
imp 3384 89
imp 3385 191
= 1225 659
imp 3387 89
all 3388
imp 3389 89
= 1149 2686
= 946 2744
imp 3392 89
all 3393
imp 3394 89
= 169 2744
imp 3396 89
all 3397
imp 3398 89
= 7 2744
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3399 3404
imp 3405 89
imp 3406 89
imp 3395 3407
imp 3408 89
imp 3409 89
imp 1252 3410
imp 3411 89
imp 3412 89
imp 1131 3413
imp 3414 89
imp 3415 89
imp 1124 3416
imp 3417 89
imp 3418 89
imp 1114 3419
imp 3420 89
imp 3421 89
imp 3391 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3390 3445
imp 3446 89
imp 3386 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
= 1337 1133
imp 3453 89
all 3454
imp 3455 89
imp 3456 191
= 1225 666
imp 3458 89
all 3459
imp 3460 89
= 1149 2744
= 946 2784
imp 3463 89
all 3464
imp 3465 89
= 169 2784
imp 3467 89
all 3468
imp 3469 89
= 7 2784
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
imp 3470 3475
imp 3476 89
imp 3477 89
imp 3466 3478
imp 3479 89
imp 3480 89
imp 1252 3481
imp 3482 89
imp 3483 89
imp 1131 3484
imp 3485 89
imp 3486 89
imp 1124 3487
imp 3488 89
imp 3489 89
imp 1114 3490
imp 3491 89
imp 3492 89
imp 3462 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3461 3516
imp 3517 89
imp 3457 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
= 112 1082
imp 186 3524
= 112 1086
imp 204 3526
imp 3527 89
imp 3525 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
spec 1213 5 1473
= 1475 1133
imp 3537 89
all 3538
imp 3539 89
imp 3540 191
= 1225 833
imp 3542 89
all 3543
imp 3544 89
= 1149 2784
= 946 2805
imp 3547 89
all 3548
imp 3549 89
= 169 2805
imp 3551 89
all 3552
imp 3553 89
= 7 2805
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3554 3559
imp 3560 89
imp 3561 89
imp 3550 3562
imp 3563 89
imp 3564 89
imp 1252 3565
imp 3566 89
imp 3567 89
imp 1131 3568
imp 3569 89
imp 3570 89
imp 1124 3571
imp 3572 89
imp 3573 89
imp 1114 3574
imp 3575 89
imp 3576 89
imp 3546 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3545 3600
imp 3601 89
imp 3541 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3010 89
all 3608
imp 3609 89
= 1337 519
imp 3611 89
all 3612
imp 3613 89
+ 958 659
= 1 3615
imp 3614 3616
= 1240 666
imp 3618 89
all 3619
imp 3620 89
+ 1351 127
= 1 3622
imp 3621 3623
imp 3624 89
imp 3617 3625
imp 3626 89
imp 3627 89
all 3628
= 1475 17
imp 3630 89
all 3631
imp 3632 89
+ 233 666
= 1 3634
imp 3633 3635
+ 1489 5
= 1 3637
imp 2847 3638
imp 3639 89
imp 3636 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
spec 1218 519 1473
spec 3645 112 3646
= 1895 1133
imp 3648 89
all 3649
imp 3650 89
imp 3651 191
= 1225 1889
imp 3653 89
all 3654
imp 3655 89
= 1149 2952
v n17
= 946 3658
imp 3659 89
all 3660
imp 3661 89
= 169 3658
imp 3663 89
all 3664
imp 3665 89
= 7 3658
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3666 3671
imp 3672 89
imp 3673 89
imp 3662 3674
imp 3675 89
imp 3676 89
imp 1252 3677
imp 3678 89
imp 3679 89
imp 1131 3680
imp 3681 89
imp 3682 89
imp 1124 3683
imp 3684 89
imp 3685 89
imp 1114 3686
imp 3687 89
imp 3688 89
imp 3657 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3656 3712
imp 3713 89
imp 3652 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
spec 3717 1 1473
mp 2945 1473 1473
intro 3721
dne 3722
intro 3723
mp 2946 1473 3724
+ 2744 1133
= 3726 2784
= 1110 2744
imp 3728 89
imp 1108 3729
imp 3730 89
imp 1646 3565
imp 3732 89
imp 3733 89
imp 1131 3734
imp 3735 89
imp 3736 89
imp 1124 3737
imp 3738 89
imp 3739 89
imp 3731 3740
imp 3741 89
imp 3742 89
imp 3727 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
spec 3004 666 1473
+ 2686 1133
= 3765 2744
* 1104 2324
+ 3767 112
= 3768 2686
imp 3769 89
imp 1108 3770
imp 3771 89
= 1120 2324
imp 3773 89
imp 1118 3774
imp 3775 89
s 2686
+ 3777 1
= 3778 519
imp 3779 89
all 3780
imp 3781 89
+ 958 2324
= 519 3783
imp 3782 3784
= 1240 2686
imp 3786 89
all 3787
imp 3788 89
* 2324 2324
+ 3790 2324
+ 3791 127
= 519 3792
imp 3789 3793
imp 3794 89
imp 3785 3795
imp 3796 89
imp 3797 3481
imp 3798 89
imp 3799 89
imp 1131 3800
imp 3801 89
imp 3802 89
imp 3776 3803
imp 3804 89
imp 3805 89
imp 3772 3806
imp 3807 89
imp 3808 89
imp 3766 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
spec 3761 659 1473
+ 2324 1133
= 3828 2686
* 1104 1889
+ 3830 112
= 3831 2324
imp 3832 89
imp 1108 3833
imp 3834 89
* 1104 833
+ 3836 17
= 3837 1889
imp 3838 89
imp 1118 3839
imp 3840 89
= 833 1082
imp 186 3842
= 833 1086
imp 204 3844
imp 3845 89
imp 3843 3846
imp 3847 89
s 2324
+ 3849 1
= 3850 866
imp 3851 89
all 3852
imp 3853 89
+ 1522 1889
= 127 3855
imp 3854 3856
+ 866 1
= 3858 2324
imp 3859 89
all 3860
imp 3861 89
* 1889 1889
+ 3863 1889
+ 3864 833
= 127 3865
imp 3862 3866
imp 3867 89
imp 3857 3868
imp 3869 89
= 1510 2744
imp 3871 89
all 3872
imp 3873 89
imp 3874 3407
imp 3875 89
imp 3876 89
imp 3870 3877
imp 3878 89
imp 3879 89
imp 3848 3880
imp 3881 89
imp 3882 89
imp 3841 3883
imp 3884 89
imp 3885 89
imp 3835 3886
imp 3887 89
imp 3888 89
imp 3829 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
spec 3824 127 1473
+ 1889 1133
= 3905 2324
= 1510 1104
imp 3907 89
all 3908
imp 3909 89
* 1104 866
+ 3911 833
= 3912 1889
imp 3913 89
imp 3910 3914
imp 3915 89
* 1104 666
+ 3917 17
= 3918 866
imp 3919 89
imp 1118 3920
imp 3921 89
= 666 1082
imp 186 3923
= 666 1086
imp 204 3925
imp 3926 89
imp 3924 3927
imp 3928 89
= 1895 833
imp 3930 89
all 3931
imp 3932 89
+ 1488 866
= 112 3934
imp 3933 3935
+ 833 1
= 3937 1889
imp 3938 89
all 3939
imp 3940 89
* 866 866
+ 3942 866
+ 3943 666
= 112 3944
imp 3941 3945
imp 3946 89
imp 3936 3947
imp 3948 89
= 1475 2686
imp 3950 89
all 3951
imp 3952 89
imp 3953 3313
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3958 89
imp 3929 3959
imp 3960 89
imp 3961 89
imp 3922 3962
imp 3963 89
imp 3964 89
imp 3916 3965
imp 3966 89
imp 3967 89
imp 3906 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
spec 3901 519 1473
+ 866 1133
= 3981 1889
= 1475 1104
imp 3983 89
all 3984
imp 3985 89
+ 3836 666
= 3987 866
imp 3988 89
imp 3986 3989
imp 3990 89
= 1232 1104
imp 3992 89
all 3993
imp 3994 89
* 1104 659
+ 3996 519
= 3997 833
imp 3998 89
imp 3995 3999
imp 4000 89
= 659 1082
imp 186 4002
= 659 1086
imp 204 4004
imp 4005 89
imp 4003 4006
imp 4007 89
= 1510 666
imp 4009 89
all 4010
imp 4011 89
+ 1350 833
= 17 4013
imp 4012 4014
= 1483 866
imp 4016 89
all 4017
imp 4018 89
+ 1523 659
= 17 4020
imp 4019 4021
imp 4022 89
imp 4015 4023
imp 4024 89
= 1337 2324
imp 4026 89
all 4027
imp 4028 89
imp 4029 2340
imp 4030 89
imp 4031 89
imp 4025 4032
imp 4033 89
imp 4034 89
imp 4008 4035
imp 4036 89
imp 4037 89
imp 4001 4038
imp 4039 89
imp 4040 89
imp 3991 4041
imp 4042 89
imp 4043 89
imp 3982 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
spec 3977 112 1473
+ 833 1133
= 4054 866
= 1337 1104
imp 4056 89
all 4057
imp 4058 89
+ 3917 659
= 4060 833
imp 4061 89
imp 4059 4062
imp 4063 89
= 946 1104
imp 4065 89
all 4066
imp 4067 89
+ 1109 127
= 4069 666
imp 4070 89
imp 4068 4071
imp 4072 89
+ 1081 112
= 519 4074
imp 2244 4075
+ 1021 1
= 519 4077
imp 518 4078
imp 4079 89
imp 4076 4080
imp 4081 89
= 1475 659
imp 4083 89
all 4084
imp 4085 89
+ 1245 666
= 5 4087
imp 4086 4088
= 1345 833
imp 4090 89
all 4091
imp 4092 89
+ 1489 519
= 5 4094
imp 4093 4095
imp 4096 89
imp 4089 4097
imp 4098 89
= 1232 1889
imp 4100 89
all 4101
imp 4102 89
= 706 1889
imp 4104 89
all 4105
imp 4106 89
imp 4107 2593
imp 4108 89
imp 4109 89
imp 4103 4110
imp 4111 89
imp 4112 89
imp 4099 4113
imp 4114 89
imp 4115 89
imp 4082 4116
imp 4117 89
imp 4118 89
imp 4073 4119
imp 4120 89
imp 4121 89
imp 4064 4122
imp 4123 89
imp 4124 89
imp 4055 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
spec 4050 17 1473
= 1134 833
= 3997 666
imp 4133 89
imp 3995 4134
imp 4135 89
+ 1119 112
= 4137 659
imp 4138 89
imp 1108 4139
imp 4140 89
= 127 901
imp 354 4142
= 127 905
imp 530 4144
imp 4145 89
imp 4143 4146
imp 4147 89
imp 1260 89
imp 2555 4149
imp 4150 89
imp 4151 89
imp 1256 4152
imp 4153 89
imp 4154 89
imp 3627 4155
imp 4156 89
imp 4157 89
imp 4148 4158
imp 4159 89
imp 4160 89
imp 4141 4161
imp 4162 89
imp 4163 89
imp 4136 4164
imp 4165 89
imp 4166 89
imp 4132 4167
imp 4168 89
spec 4128 5 1473
= 4054 1
+ 1133 666
+ 51 666
+ 51 4173
+ 51 4174
+ 51 4175
+ 1133 833
= 1 4177
= 4177 1
+ 51 3265
+ 51 4180
+ 4181 666
+ 4181 833
= 4183 1
+ 4180 666
+ 51 4185
+ 4180 833
+ 51 4187
= 4188 287
= 4187 1
+ 3265 666
+ 51 4191
+ 3265 833
+ 51 4193
= 4194 287
+ 3265 1
+ 51 287
= 4196 4197
+ 51 5
+ 4199 1
+ 51 8
= 4200 4201
all 4202
spec 23 51 1473
spec 4203 51 4204
spec 4198 666 4205
refl 4192
law 4207
subst 4195 4191 4174 4206 4208
+ 4180 1
+ 51 4196
= 4210 4211
spec 4203 3265 4204
spec 4212 666 4213
subst 4190 4192 4175 4209 4214
refl 4186
law 4216
subst 4189 4185 4175 4215 4217
+ 4181 1
+ 51 4210
= 4219 4220
spec 4203 4180 4204
spec 4221 666 4222
subst 4184 4186 4176 4218 4223
+ 1 833
= 4177 4225
= 1133 1
+ 4180 51
= 4228 1
+ 3265 51
+ 51 4230
= 4231 287
spec 4198 51 4205
refl 4231
law 4234
subst 4232 4230 4180 4233 4235
spec 4212 51 4213
subst 4229 4231 4181 4236 4237
s 4180
= 1 4228
+ 4180 0
s 4241
= 4242 193
add0 4180
law 4244
refl 4242
law 4246
subst 4243 4241 4180 4245 4247
addS 4180 0
law 4249
subst 4229 4242 4239 4248 4250
refl 4228
law 4252
subst 4240 4228 4239 4251 4253
= 1133 193
= 1132 1
s 3265
= 1 4230
= 4230 1
+ 3265 0
s 4260
= 4261 193
add0 3265
law 4263
refl 4261
law 4265
subst 4262 4260 3265 4264 4266
addS 3265 0
law 4268
subst 4259 4261 4257 4267 4269
refl 4230
law 4271
subst 4258 4230 4257 4270 4272
= 1132 193
refl 1132
law 4275
subst 4274 1104 3265 3284 4276
subst 4256 4257 4230 4273 4277
subst 4256 4230 4180 4233 4278
refl 1133
law 4280
subst 4255 1132 4180 4279 4281
subst 4227 4239 4228 4254 4282
subst 4227 4228 4181 4238 4283
refl 4172
law 4285
subst 4226 1133 4181 4284 4286
subst 4179 4182 4176 4224 4287
subst 4178 4172 4176 4288 4286
+ 666 4181
+ 833 4181
= 4291 1
+ 666 4180
+ 51 4293
+ 833 4180
+ 51 4295
= 4296 287
= 4295 1
+ 666 3265
+ 51 4299
+ 833 3265
+ 51 4301
= 4302 287
= 4301 1
+ 666 51
+ 51 4305
+ 833 51
+ 51 4307
= 4308 287
= 3937 4225
spec 15 666 1473
spec 4310 51 4311
refl 4306
law 4313
subst 4309 4305 4173 4312 4314
+ 833 287
+ 51 3937
= 4316 4317
+ 866 8
+ 5 3858
= 4319 4320
all 4321
spec 34 666 1473
spec 4322 51 4323
spec 4318 51 4324
subst 4304 4306 4174 4315 4325
refl 4300
law 4327
subst 4303 4299 4174 4326 4328
spec 4318 3265 4324
subst 4298 4300 4175 4329 4330
refl 4294
law 4332
subst 4297 4293 4175 4331 4333
spec 4318 4180 4324
subst 4292 4294 4176 4334 4335
= 4054 3937
refl 1134
law 4338
subst 4337 1133 4181 4284 4339
subst 4171 4290 4176 4336 4340
subst 4171 4176 4172 4289 4341
subst 4171 4172 833 1473 4342
mp 4132 1473 4343
mp 4136 1473 1473
mp 4141 1473 1473
mp 4148 1473 1473
mp 3627 1473 1473
= 946 4054
imp 4349 89
all 4350
imp 4351 89
= 240 4054
imp 4353 89
all 4354
imp 4355 89
= 169 4054
imp 4357 89
all 4358
imp 4359 89
= 519 0
= 1134 1151
imp 1147 4362
imp 4361 4363
= 1134 1158
imp 1162 4365
imp 4361 4366
= 519 51
= 1134 1164
imp 1147 4369
imp 4368 4370
= 1134 1169
imp 1162 4372
imp 4368 4373
imp 4374 89
imp 4371 4375
imp 4376 89
imp 4377 89
imp 4367 4378
imp 4379 89
imp 4380 89
imp 4364 4381
imp 4382 89
imp 4383 89
imp 4360 4384
imp 4385 89
imp 4386 89
imp 4356 4387
imp 4388 89
imp 4389 89
imp 4352 4390
= 1232 3981
imp 4392 89
all 4393
imp 4394 89
= 706 3981
imp 4396 89
all 4397
imp 4398 89
= 7 3981
imp 4400 89
all 4401
imp 4402 89
= 659 0
* 1104 1109
+ 4405 1133
= 4054 4406
imp 1425 4407
imp 4404 4408
= 127 51
+ 1109 51
* 1104 4411
+ 4412 1133
= 4054 4413
imp 4410 4414
imp 4404 4415
= 659 51
+ 4405 51
+ 4418 1133
= 4054 4419
imp 1425 4420
imp 4417 4421
+ 4412 51
+ 4423 1133
= 4054 4424
imp 4410 4425
imp 4417 4426
imp 4427 89
imp 4422 4428
imp 4429 89
imp 4430 89
imp 4416 4431
imp 4432 89
imp 4433 89
imp 4409 4434
imp 4435 89
imp 4436 89
imp 4403 4437
imp 4438 89
imp 4439 89
imp 4399 4440
imp 4441 89
imp 4442 89
imp 4395 4443
imp 4444 89
imp 4082 4445
imp 4073 4446
imp 4064 4447
= 1337 3905
imp 4449 89
all 4450
imp 4451 89
= 169 3905
imp 4453 89
all 4454
imp 4455 89
= 7 3905
imp 4457 89
all 4458
imp 4459 89
= 666 0
* 1104 3996
+ 4462 1133
= 3981 4463
imp 4361 4464
imp 4461 4465
+ 3996 51
* 1104 4467
+ 4468 1133
= 3981 4469
imp 4368 4470
imp 4461 4471
= 666 51
+ 4462 51
+ 4474 1133
= 3981 4475
imp 4361 4476
imp 4473 4477
+ 4468 51
+ 4479 1133
= 3981 4480
imp 4368 4481
imp 4473 4482
imp 4483 89
imp 4478 4484
imp 4485 89
imp 4486 89
imp 4472 4487
imp 4488 89
imp 4489 89
imp 4466 4490
imp 4491 89
imp 4492 89
imp 4460 4493
imp 4494 89
imp 4495 89
imp 4456 4496
imp 4497 89
imp 4498 89
imp 4452 4499
imp 4500 89
imp 4008 4501
imp 4001 4502
imp 3991 4503
all 4504
= 1475 3828
imp 4506 89
all 4507
imp 4508 89
= 169 3828
imp 4510 89
all 4511
imp 4512 89
= 7 3828
imp 4514 89
all 4515
imp 4516 89
= 833 0
* 1104 3917
+ 4519 1133
= 3905 4520
imp 1148 4521
imp 4518 4522
+ 3917 51
* 1104 4524
+ 4525 1133
= 3905 4526
imp 1155 4527
imp 4518 4528
= 833 51
+ 4519 51
+ 4531 1133
= 3905 4532
imp 1148 4533
imp 4530 4534
+ 4525 51
+ 4536 1133
= 3905 4537
imp 1155 4538
imp 4530 4539
imp 4540 89
imp 4535 4541
imp 4542 89
imp 4543 89
imp 4529 4544
imp 4545 89
imp 4546 89
imp 4523 4547
imp 4548 89
imp 4549 89
imp 4517 4550
imp 4551 89
imp 4552 89
imp 4513 4553
imp 4554 89
imp 4555 89
imp 4509 4556
imp 4557 89
imp 3929 4558
imp 3922 4559
imp 3916 4560
all 4561
all 4562
= 1510 3765
imp 4564 89
all 4565
imp 4566 89
= 169 3765
imp 4568 89
all 4569
imp 4570 89
= 7 3765
imp 4572 89
all 4573
imp 4574 89
* 1104 3836
+ 4576 1133
= 3828 4577
imp 1148 4578
imp 1147 4579
+ 3836 51
* 1104 4581
+ 4582 1133
= 3828 4583
imp 1155 4584
imp 1147 4585
+ 4576 51
+ 4587 1133
= 3828 4588
imp 1148 4589
imp 1162 4590
+ 4582 51
+ 4592 1133
= 3828 4593
imp 1155 4594
imp 1162 4595
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 89
imp 4586 4600
imp 4601 89
imp 4602 89
imp 4580 4603
imp 4604 89
imp 4605 89
imp 4575 4606
imp 4607 89
imp 4608 89
imp 4571 4609
imp 4610 89
imp 4611 89
imp 4567 4612
imp 4613 89
imp 3848 4614
imp 3841 4615
imp 3835 4616
all 4617
all 4618
all 4619
= 946 3726
imp 4621 89
all 4622
imp 4623 89
= 169 3726
imp 4625 89
all 4626
imp 4627 89
= 7 3726
imp 4629 89
all 4630
imp 4631 89
= 3765 1151
imp 1148 4633
imp 1147 4634
= 3765 1158
imp 1155 4636
imp 1147 4637
= 3765 1164
imp 1148 4639
imp 1162 4640
= 3765 1169
imp 1155 4642
imp 1162 4643
imp 4644 89
imp 4641 4645
imp 4646 89
imp 4647 89
imp 4638 4648
imp 4649 89
imp 4650 89
imp 4635 4651
imp 4652 89
imp 4653 89
imp 4632 4654
imp 4655 89
imp 4656 89
imp 4628 4657
imp 4658 89
imp 4659 89
imp 4624 4660
imp 4661 89
imp 1131 4662
imp 3776 4663
imp 3772 4664
all 4665
all 4666
all 4667
all 4668
+ 2784 1133
= 946 4670
imp 4671 89
all 4672
imp 4673 89
= 169 4670
imp 4675 89
all 4676
imp 4677 89
= 7 4670
imp 4679 89
all 4680
imp 4681 89
= 3726 1151
imp 1148 4683
imp 1147 4684
= 3726 1158
imp 1155 4686
imp 1147 4687
= 3726 1164
imp 1148 4689
imp 1162 4690
= 3726 1169
imp 1155 4692
imp 1162 4693
imp 4694 89
imp 4691 4695
imp 4696 89
imp 4697 89
imp 4688 4698
imp 4699 89
imp 4700 89
imp 4685 4701
imp 4702 89
imp 4703 89
imp 4682 4704
imp 4705 89
imp 4706 89
imp 4678 4707
imp 4708 89
imp 4709 89
imp 4674 4710
imp 4711 89
imp 1131 4712
imp 1124 4713
imp 3731 4714
all 4715
all 4716
all 4717
all 4718
all 4719
spec 1199 666 1473
spec 4720 659 4721
spec 4669 127 4722
spec 4620 519 4723
spec 4563 112 4724
spec 4505 17 4725
spec 4448 5 4726
mp 4136 4727 1473
mp 4141 4728 1473
mp 4148 4729 1473
mp 4352 1473 1473
intro 4731
intro 4732
mp 4391 4730 4733
intro 4734
dne 4735
subst 2006 1134 833 4343 4736
mp 1256 1473 4737
mp 4389 1473 1473
intro 4739
intro 4740
mp 4391 4730 4741
intro 4742
dne 4743
mp 4356 1473 1473
intro 4745
intro 4746
mp 4388 4744 4747
intro 4748
dne 4749
subst 2244 1134 833 4343 4750
mp 2555 1473 4751
mp 4386 1473 1473
intro 4753
intro 4754
mp 4388 4744 4755
intro 4756
dne 4757
mp 4360 1473 1473
intro 4759
intro 4760
mp 4385 4758 4761
intro 4762
dne 4763
subst 1075 1134 833 4343 4764
mp 1260 4752 4765
intro 4766
mp 4151 4738 4767
intro 4768
mp 4154 4348 4769
intro 4770
mp 4157 4347 4771
intro 4772
mp 4160 4346 4773
intro 4774
mp 4163 4345 4775
intro 4776
mp 4166 4344 4777
intro 4778
mp 4169 4170 4779
intro 4780
mp 4130 4131 4781
intro 4782
mp 4052 4053 4783
intro 4784
mp 3979 3980 4785
intro 4786
mp 3903 3904 4787
intro 4788
mp 3826 3827 4789
intro 4790
mp 3763 3764 4791
intro 4792
intro 4793
mp 3007 3725 4794
intro 4795
mp 3010 3720 4796
intro 4797
mp 3719 1473 4798
intro 4799
gen 4800
mp 3629 3647 4801
intro 4802
dne 4803
mp 3610 1473 4804
intro 4805
gen 4806
mp 3532 1473 4807
intro 4808
dne 4809
mp 3607 1473 4810
intro 4811
gen 4812
mp 3535 3536 4813
intro 4814
dne 4815
mp 3523 1473 4816
intro 4817
gen 4818
mp 3364 1473 4819
intro 4820
dne 4821
mp 3452 1473 4822
intro 4823
gen 4824
mp 3367 3381 4825
intro 4826
dne 4827
mp 3358 1473 4828
intro 4829
gen 4830
mp 3255 1473 4831
intro 4832
dne 4833
mp 3291 1473 4834
intro 4835
gen 4836
mp 3258 3290 4837
intro 4838
dne 4839
mp 3243 1473 4840
intro 4841
gen 4842
mp 2874 3240 4843
intro 4844
dne 4845
mp 1313 1473 4846
intro 4847
= 0 0
imp 2870 4849
= 0 1237
imp 1236 4851
= 0 1247
imp 1244 4853
imp 4854 89
imp 4852 4855
imp 4856 89
imp 4857 2898
imp 4858 89
imp 4859 89
imp 1131 4860
imp 4861 89
imp 4862 89
imp 1124 4863
imp 4864 89
imp 4865 89
imp 1114 4866
imp 4867 89
imp 4868 89
imp 2876 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 2875 4892
imp 4893 89
imp 4850 4894
imp 4895 89
spec 1311 0 1473
refl 0
law 4898
intro 4899
mp 4850 1473 4900
spec 181 1 1473
imp 2875 186
imp 1223 4903
spec 2277 1133 2278
spec 4904 1 4905
mp 2870 4906 1473
mp 2875 4907 1473
mp 180 4902 4908
intro 4909
dne 4910
intro 4911
mp 4893 4901 4912
intro 4913
mp 4896 4897 4914
intro 4915
mp 1313 1473 4916
intro 4917
mp 3237 4848 4918
intro 4919
dne 4920
gen 4921
mp 1314 3236 4922
intro 4923
= 1086 1082
imp 186 4925
= 1086 1086
imp 204 4927
imp 4928 89
imp 4926 4929
imp 4930 89
spec 1215 1086 1473
mp 186 1473 1473
intro 4933
dne 4934
intro 4935
mp 4926 1473 4936
refl 1086
law 4938
intro 4939
mp 4928 4937 4940
intro 4941
mp 4931 4932 4942
intro 4943
mp 1217 1473 4944
intro 4945
= 1082 1082
imp 186 4947
= 1082 1086
imp 204 4949
imp 4950 89
imp 4948 4951
imp 4952 89
spec 1215 1082 1473
refl 1082
law 4955
intro 4956
mp 4948 1473 4957
spec 2247 1 2248
spec 2276 5 4959
mp 186 4960 1473
mp 204 4961 1473
mp 2225 2226 4962
intro 4963
dne 4964
intro 4965
mp 4950 4958 4966
intro 4967
mp 4953 4954 4968
intro 4969
mp 1217 1473 4970
intro 4971
mp 223 4946 4972
intro 4973
dne 4974
gen 4975
gen 4976
mp 1219 4924 4977
intro 4978
spec 343 1 1473
imp 3535 89
mp 314 1473 1473
intro 4982
intro 4983
mp 320 1473 4984
intro 4985
dne 4986
imp 1131 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 219 89
spec 224 5 3238
mp 4994 4995 1473
= 519 1082
imp 186 4997
= 519 1086
imp 204 4999
imp 5000 89
imp 4998 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
= 127 4074
imp 2244 5010
= 127 4077
imp 518 5012
imp 5013 89
imp 5011 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
spec 5007 17 1473
+ 1081 17
= 112 5021
imp 1075 5022
+ 904 1
= 112 5024
imp 441 5025
imp 5026 89
imp 5023 5027
imp 5028 89
spec 5017 1 1473
= 240 112
imp 5031 89
all 5032
imp 5033 89
spec 181 17 1473
imp 108 2000
imp 2066 5036
all 5037
spec 125 168 1473
spec 5038 1 5039
spec 2246 17 5040
mp 1075 5041 1473
mp 441 5042 1473
mp 5034 5035 5043
intro 5044
dne 5045
intro 5046
mp 5023 1473 5047
+ 1021 5
= 1 5049
= 5049 1
+ 227 25
+ 911 135
= 5053 1
+ 911 17
= 912 5055
= 1 135
refl 25
law 5058
subst 5057 25 5 1473 5059
refl 1383
law 5061
subst 5056 5 25 5060 5062
subst 5054 1383 112 1473 5063
+ 17 227
+ 1 5065
= 1 5053
+ 227 42
+ 5 112
+ 911 5069
= 5070 1
+ 1 904
+ 5 1021
= 5073 8
+ 1 911
= 912 5075
spec 15 227 1473
spec 5076 17 5077
refl 5072
law 5079
subst 5074 904 5065 5078 5080
+ 911 8
+ 5 912
= 5082 5083
+ 958 8
+ 5 1796
= 5085 5086
all 5087
spec 34 227 1473
spec 5088 1 5089
spec 5084 17 5090
subst 5071 5072 5066 5081 5091
= 5053 912
+ 1 112
= 113 5094
spec 15 17 1473
spec 5095 1 5096
refl 5052
law 5098
subst 5093 25 42 5097 5099
subst 5054 5068 5066 5092 5100
subst 5067 5052 5066 5101 5099
+ 5065 1
+ 112 911
+ 5104 5
= 5105 1
+ 1 227
+ 17 5107
+ 112 8
+ 5 113
= 5109 5110
+ 127 8
+ 5 128
= 5112 5113
all 5114
spec 34 17 1473
spec 5115 1 5116
spec 5111 227 5117
+ 17 228
+ 911 5
+ 112 5120
= 5121 113
spec 5076 1 5077
refl 5119
law 5124
subst 5122 228 5107 5123 5125
+ 5104 1
+ 112 912
= 5127 5128
+ 127 5
+ 5130 1
= 5131 5112
all 5132
spec 23 17 1473
spec 5133 227 5134
spec 5129 1 5135
subst 5106 5119 5108 5126 5136
subst 5106 5108 5066 5118 5137
= 5049 13
refl 5024
law 5140
subst 5139 904 5065 5078 5141
subst 5051 5103 5066 5138 5142
subst 5051 5066 5052 5102 5143
subst 5051 5052 112 5064 5144
subst 5050 5024 112 5145 5141
intro 5146
mp 5026 5048 5147
intro 5148
mp 5029 5030 5149
intro 5150
mp 5019 5020 5151
intro 5152
intro 5153
spec 268 1 1473
spec 267 17 5155
s 5073
+ 5157 1
+ 239 1021
= 5158 5159
imp 5160 89
all 5161
imp 5162 89
s 18
+ 5164 1
+ 705 5
= 5165 5166
imp 5167 89
all 5168
imp 5169 89
= 169 705
imp 5171 89
all 5172
imp 5173 89
imp 5170 5174
spec 357 1 1473
spec 356 168 5176
spec 5175 904 5177
= 706 5159
imp 5179 89
all 5180
imp 5181 89
= 5158 705
imp 5183 89
all 5184
imp 5185 89
+ 17 959
s 5187
+ 5188 1
= 5189 707
imp 5190 89
all 5191
imp 5192 89
= 5189 5
imp 5194 89
all 5195
imp 5196 89
imp 2000 5197
imp 5193 5198
+ 168 904
+ 112 1246
s 5201
+ 5202 1
= 5203 17
imp 5204 89
all 5205
imp 5206 89
= 5203 5
imp 5208 89
all 5209
imp 5210 89
imp 108 5211
imp 5207 5212
all 5213
s 5072
spec 125 5215 1473
spec 5214 239 5216
spec 5199 5200 5217
= 5215 239
= 5157 1
imp 5220 5197
spec 110 5215 1473
spec 5221 239 5222
s 5024
s 5049
= 5225 193
refl 5224
law 5227
subst 5226 5024 112 5145 5228
+ 51 5066
= 1 5225
= 5225 1
+ 5066 51
+ 5 5104
+ 5234 51
= 5235 1
+ 51 5065
+ 1 5237
+ 5 287
= 5239 4201
spec 34 1 1473
spec 33 51 5241
spec 5240 5065 5242
+ 5065 51
+ 1 5244
+ 5104 51
+ 5 5246
= 5247 8
= 5246 1
+ 51 227
+ 17 5250
+ 112 287
+ 51 113
= 5252 5253
spec 5115 51 5116
spec 5254 227 5255
+ 227 51
+ 17 5257
+ 911 51
+ 112 5259
= 5260 113
spec 5076 51 5077
refl 5258
law 5263
subst 5261 5257 5250 5262 5264
spec 5129 51 5135
subst 5249 5258 5251 5265 5266
subst 5249 5251 5237 5256 5267
refl 5245
law 5269
subst 5248 5244 5237 5268 5270
+ 5234 1
+ 5 5127
= 5272 5273
spec 23 1 1473
spec 22 5065 5275
spec 5274 51 5276
subst 5236 5245 5238 5271 5277
subst 5236 5238 5230 5243 5278
s 5066
= 1 5235
+ 5066 0
s 5282
+ 5234 0
s 5284
= 5285 193
add0 5066
law 5287
refl 5283
law 5289
subst 5286 5282 5066 5288 5290
addS 5066 0
law 5292
subst 5236 5283 5280 5291 5293
refl 5233
law 5295
subst 5281 5233 5280 5294 5296
subst 5226 5024 5066 5143 5228
subst 5232 5280 5233 5297 5298
subst 5232 5233 5230 5279 5299
subst 5231 5224 5230 5300 5228
= 5157 193
refl 5215
law 5303
subst 5302 5072 5066 5081 5304
subst 5220 5280 5233 5297 5305
subst 5220 5233 5230 5279 5306
subst 5220 5230 5224 5301 5307
subst 5220 5224 239 5229 5308
mp 5219 5223 5309
mp 5186 5218 5310
+ 917 1
= 5312 5159
imp 5313 89
all 5314
imp 5315 89
= 706 917
imp 5317 89
all 5318
imp 5319 89
= 946 1801
imp 5321 89
all 5322
imp 5323 89
+ 1801 1
= 5325 5
imp 5326 89
all 5327
imp 5328 89
imp 5329 2000
imp 5324 5330
imp 108 2006
imp 1944 5332
all 5333
spec 125 239 1473
spec 5334 254 5335
spec 5331 5200 5336
= 912 127
imp 5338 89
all 5339
imp 5340 89
imp 5320 89
imp 5341 5342
mp 5320 1473 1473
intro 5344
intro 5345
mp 5343 1473 5346
intro 5347
dne 5348
mp 5320 5337 5349
= 254 5200
= 917 1
imp 5352 5329
spec 110 254 1473
spec 5353 5200 5354
+ 17 5065
+ 51 5356
= 1 5159
= 5159 1
+ 51 17
+ 5360 5065
+ 51 112
+ 5362 1
= 5363 5253
spec 4203 17 4204
spec 5364 5065 5365
+ 5360 904
+ 5362 1021
= 5368 5363
refl 5367
law 5370
subst 5369 904 5065 5078 5371
+ 1 1021
= 5159 5373
= 239 1
+ 17 51
spec 5095 51 5096
+ 112 51
= 1 5378
= 5378 1
+ 17 0
s 5381
+ 112 0
s 5383
= 5384 193
add0 17
law 5386
refl 5382
law 5388
subst 5385 5381 17 5387 5389
addS 17 0
law 5391
subst 5380 5382 168 5390 5392
refl 5376
law 5394
subst 5379 5376 168 5393 5395
subst 5375 5376 5360 5377 5396
refl 5200
law 5398
subst 5374 168 5360 5397 5399
subst 5359 5367 5361 5372 5400
subst 5359 5361 5357 5366 5401
subst 5358 5200 5357 5402 5399
* 5360 5360
* 5362 5362
= 5405 1
* 51 5360
* 17 5360
+ 5407 5408
* 51 5362
* 112 5362
+ 5410 5411
= 5412 1
+ 5360 5408
+ 5362 5411
= 5415 5363
= 5411 1
* 17 51
+ 5418 227
* 112 51
+ 5420 911
= 5421 5075
spec 53 17 1473
refl 5419
law 5424
subst 5422 5418 17 5423 5425
* 112 287
+ 5420 418
= 5427 5428
* 127 8
* 127 5
* 127 1
+ 5431 5432
= 5430 5433
all 5434
spec 74 17 1473
spec 5435 51 5436
spec 5429 17 5437
subst 5417 5419 5065 5426 5438
refl 5414
law 5440
subst 5416 5408 5065 5439 5441
+ 1 5411
= 5412 5443
= 5410 1
* 51 17
+ 288 5446
* 51 112
+ 288 5448
= 5449 1
+ 51 5446
+ 51 5448
= 5452 287
spec 56 17 1473
refl 5451
law 5455
subst 5453 5446 17 5454 5456
+ 1 5448
= 5449 5458
spec 56 51 1473
refl 5447
law 5461
subst 5459 288 51 5460 5462
subst 5450 5451 5360 5457 5463
* 51 287
+ 288 55
= 5465 5466
* 51 8
* 51 5
+ 5469 55
= 5468 5470
all 5471
spec 74 51 1473
spec 5472 51 5473
spec 5467 17 5474
subst 5445 5447 5360 5464 5475
refl 5409
law 5477
subst 5444 5407 5360 5476 5478
subst 5413 5414 5361 5442 5479
* 5362 1
+ 55 418
= 5481 5482
* 4199 1
+ 55 59
= 5484 5485
all 5486
spec 80 51 1473
spec 5487 17 5488
spec 5483 5360 5489
subst 5406 5409 5361 5480 5490
subst 5406 5361 5357 5366 5491
* 5360 168
* 5362 239
= 5494 5481
refl 5493
law 5496
subst 5495 168 5360 5397 5497
* 1 239
= 917 5499
refl 254
law 5501
subst 5500 168 5360 5397 5502
subst 5352 5493 5404 5498 5503
subst 5352 5404 5357 5492 5504
subst 5352 5357 5200 5403 5505
mp 5351 5355 5506
mp 5316 5350 5507
mp 5182 5311 5508
mp 5163 5178 5509
mp 373 5156 5510
mp 441 5154 5511
mp 5009 1473 5512
intro 5513
gen 5514
mp 107 4996 5515
intro 5516
dne 5517
mp 4993 1473 5518
intro 5519
spec 4991 1 1473
= 17 234
imp 219 5522
+ 1081 1
+ 5524 5
= 17 5525
imp 108 5526
imp 5527 89
imp 5523 5528
imp 5529 89
spec 3531 5 1473
= 1 1383
refl 234
law 5533
subst 5532 234 17 1473 5534
intro 5535
mp 5523 1473 5536
spec 2274 1 2279
mp 219 5538 1473
mp 108 5539 1473
mp 180 4902 5540
intro 5541
dne 5542
intro 5543
mp 5527 5537 5544
intro 5545
mp 5530 5531 5546
intro 5547
mp 3533 5521 5548
intro 5549
mp 4993 1473 5550
intro 5551
mp 4994 5520 5552
intro 5553
dne 5554
mp 4993 1473 5555
intro 5556
gen 5557
mp 313 4987 5558
intro 5559
dne 5560
mp 4981 1473 5561
intro 5562
gen 5563
mp 342 4980 5564
intro 5565
dne 5566
gen 5567
mp 1214 4979 5568
intro 5569
+ 5 1133
= 1232 5571
imp 5572 89
all 5573
imp 5574 89
* 1133 127
* 1104 17
+ 5576 5577
+ 5578 112
= 1 666
* 1104 1
+ 5581 127
* 1133 519
* 1104 112
+ 5583 5584
+ 5585 127
= 5582 5586
= 1 659
= 1 1110
mp 1121 1473 1473
intro 5590
intro 5591
mp 1123 1473 5592
intro 5593
dne 5594
refl 1120
law 5596
subst 5589 1120 519 5595 5597
refl 519
law 5599
subst 5588 519 1120 5598 5600
* 1104 1110
+ 5602 127
= 5603 1
+ 127 127
+ 127 5605
+ 127 5606
+ 112 5607
+ 17 5608
+ 17 5609
= 1 5586
= 5586 1
+ 17 5607
+ 17 5613
+ 5614 112
+ 519 519
+ 519 5616
+ 519 5617
+ 112 5618
+ 112 5619
+ 5620 127
= 5621 1
+ 5613 112
+ 17 5623
+ 5619 127
+ 112 5625
= 5626 113
= 5625 1
+ 5607 112
+ 17 5629
+ 5618 127
+ 112 5631
= 5632 113
= 5631 1
+ 112 5606
+ 127 5635
+ 519 128
+ 127 1240
= 5637 5638
+ 659 8
+ 5 1345
= 5640 5641
all 5642
spec 34 127 1473
spec 5643 112 5644
spec 5639 5606 5645
+ 5606 112
+ 127 5647
+ 5617 127
+ 519 5649
= 5650 1240
= 5649 1
+ 112 5605
+ 127 5653
spec 5639 5605 5645
+ 5605 112
+ 127 5656
+ 5616 127
+ 519 5658
= 5659 1240
= 5658 1
+ 127 1819
spec 5639 127 5645
+ 127 1419
+ 519 1977
= 5665 1240
+ 1 519
= 1240 5667
spec 15 127 1473
spec 5668 112 5669
refl 5664
law 5671
subst 5666 1419 1819 5670 5672
+ 5616 1
+ 519 1240
= 5674 5675
+ 659 5
+ 5677 1
= 5678 5640
all 5679
spec 23 127 1473
spec 5680 127 5681
spec 5676 112 5682
subst 5661 5664 5662 5673 5683
subst 5661 5662 5653 5663 5684
refl 5657
law 5686
subst 5660 5656 5653 5685 5687
+ 5617 1
+ 519 5674
= 5689 5690
spec 5680 5605 5681
spec 5691 112 5692
subst 5652 5657 5654 5688 5693
subst 5652 5654 5635 5655 5694
refl 5648
law 5696
subst 5651 5647 5635 5695 5697
+ 5618 1
+ 519 5689
= 5699 5700
spec 5680 5606 5681
spec 5701 112 5702
subst 5634 5648 5636 5698 5703
subst 5634 5636 5608 5646 5704
refl 5630
law 5706
subst 5633 5629 5608 5705 5707
+ 5619 1
+ 112 5699
= 5709 5710
spec 5133 5607 5134
spec 5711 112 5712
subst 5628 5630 5609 5708 5713
refl 5624
law 5715
subst 5627 5623 5609 5714 5716
+ 5620 1
+ 112 5709
= 5718 5719
spec 5133 5613 5134
spec 5720 112 5721
subst 5622 5624 5610 5717 5722
+ 1 127
= 5586 5724
= 5585 1
+ 17 17
+ 5607 5727
+ 112 112
+ 5618 5729
= 5730 1
+ 17 5606
+ 17 5732
+ 127 5733
+ 112 5617
+ 112 5735
+ 519 5736
= 5737 1
+ 127 5732
+ 17 5739
+ 519 5735
+ 112 5741
= 5742 113
+ 519 113
+ 112 1240
= 5744 5745
spec 5643 17 5644
spec 5746 5606 5747
refl 5740
law 5749
subst 5743 5739 5613 5748 5750
spec 5746 5732 5747
subst 5738 5740 5614 5751 5752
+ 5606 5727
+ 127 5754
+ 5617 5729
+ 519 5756
= 5757 1240
= 5756 1
+ 17 5605
+ 17 5760
+ 127 5761
+ 112 5616
+ 112 5763
+ 519 5764
= 5765 1
+ 127 5760
+ 17 5767
+ 519 5763
+ 112 5769
= 5770 113
spec 5746 5605 5747
refl 5768
law 5773
subst 5771 5767 5732 5772 5774
spec 5746 5760 5747
subst 5766 5768 5733 5775 5776
+ 5605 5727
+ 127 5778
+ 5616 5729
+ 519 5780
= 5781 1240
= 5780 1
+ 17 127
+ 17 5784
+ 127 5785
+ 112 519
+ 112 5787
+ 519 5788
= 5789 1
+ 127 5784
+ 17 5791
+ 519 5787
+ 112 5793
= 5794 113
spec 5746 127 5747
refl 5792
law 5797
subst 5795 5791 5760 5796 5798
spec 5746 5784 5747
subst 5790 5792 5761 5799 5800
+ 127 5727
+ 127 5802
+ 519 5729
+ 519 5804
= 5805 1240
= 5804 1
+ 17 133
+ 519 112
+ 112 5809
= 5810 113
spec 5668 17 5669
refl 5808
law 5813
subst 5811 133 5784 5812 5814
spec 5746 17 5747
subst 5807 5808 5785 5815 5816
refl 5803
law 5818
subst 5806 5802 5785 5817 5819
spec 5676 5727 5682
subst 5783 5803 5786 5820 5821
subst 5783 5786 5761 5801 5822
refl 5779
law 5824
subst 5782 5778 5761 5823 5825
spec 5691 5727 5692
subst 5759 5779 5762 5826 5827
subst 5759 5762 5733 5777 5828
refl 5755
law 5830
subst 5758 5754 5733 5829 5831
spec 5701 5727 5702
subst 5731 5755 5734 5832 5833
subst 5731 5734 5614 5753 5834
+ 5607 5577
+ 5618 5584
= 5837 5699
= 5584 1
* 3265 17
* 3265 112
= 5841 1
+ 5446 5446
+ 5448 5448
= 5844 1
+ 17 5446
+ 112 5448
= 5847 113
refl 5846
law 5849
subst 5848 5446 17 5454 5850
= 5844 5458
refl 5843
law 5853
subst 5852 5446 17 5454 5854
subst 5845 5846 5727 5851 5855
* 3265 1
+ 55 55
= 5857 5858
spec 5487 51 5488
spec 5859 17 5860
subst 5842 5843 5727 5856 5861
* 1 112
= 5584 5863
refl 5577
law 5865
subst 5864 1104 3265 3284 5866
subst 5839 5840 5727 5862 5867
refl 5836
law 5869
subst 5838 5577 5727 5868 5870
+ 1 5584
= 5585 5872
= 5583 1
* 4181 127
* 4181 519
= 5876 1
* 51 127
* 4180 127
+ 5878 5879
* 51 519
* 4180 519
+ 5881 5882
= 5883 1
+ 127 5879
+ 519 5882
= 5886 1240
= 5882 1
* 3265 127
+ 5878 5889
* 3265 519
+ 5881 5891
= 5892 1
+ 127 5889
+ 519 5891
= 5895 1240
= 5891 1
+ 5878 5878
+ 5881 5881
= 5899 1
+ 127 5878
+ 519 5881
= 5902 1240
spec 56 127 1473
refl 5901
law 5905
subst 5903 5878 127 5904 5906
+ 1 5881
= 5899 5908
refl 5898
law 5910
subst 5909 5878 127 5904 5911
subst 5900 5901 5605 5907 5912
spec 5859 127 5860
subst 5897 5898 5605 5913 5914
refl 5894
law 5916
subst 5896 5889 5605 5915 5917
+ 1 5891
= 5892 5919
refl 5890
law 5921
subst 5920 5878 127 5904 5922
subst 5893 5894 5606 5918 5923
* 4180 1
+ 55 5857
= 5925 5926
spec 5487 3265 5488
spec 5927 127 5928
subst 5888 5890 5606 5924 5929
refl 5885
law 5931
subst 5887 5879 5606 5930 5932
+ 1 5882
= 5883 5934
refl 5880
law 5936
subst 5935 5878 127 5904 5937
subst 5884 5885 5607 5933 5938
* 4181 1
+ 55 5925
= 5940 5941
spec 5487 4180 5488
spec 5942 127 5943
subst 5877 5880 5607 5939 5944
* 1 519
= 5583 5946
refl 5576
law 5948
subst 5947 1133 4181 4284 5949
subst 5874 5875 5607 5945 5950
refl 5578
law 5952
subst 5873 5576 5607 5951 5953
subst 5726 5836 5728 5871 5954
subst 5726 5728 5614 5835 5955
refl 5579
law 5957
subst 5725 5578 5614 5956 5958
subst 5612 5615 5610 5723 5959
subst 5611 5579 5610 5960 5958
= 5603 5724
* 1104 1120
= 5602 1
* 3265 5760
* 3265 5763
= 5966 1
+ 5760 5760
+ 5763 5763
= 5969 1
+ 5605 5760
+ 17 5971
+ 5616 5763
+ 112 5973
= 5974 113
= 5973 1
+ 127 5767
+ 519 5769
= 5978 1240
refl 5977
law 5980
subst 5979 5767 5732 5772 5981
spec 5676 5760 5682
subst 5976 5977 5739 5982 5983
subst 5976 5739 5613 5748 5984
refl 5972
law 5986
subst 5975 5971 5613 5985 5987
+ 5763 1
+ 112 5674
= 5989 5990
spec 5133 5605 5134
spec 5991 5760 5992
subst 5970 5972 5614 5988 5993
* 51 5760
+ 5995 5995
* 51 5763
+ 5997 5997
= 5998 1
+ 5760 5995
+ 5763 5997
= 6001 5989
= 5997 1
* 51 5605
+ 5446 6004
* 51 5616
+ 5448 6006
= 6007 1
+ 17 6004
+ 112 6006
= 6010 113
= 6006 1
* 51 1240
+ 5881 55
= 6013 6014
spec 5472 127 5473
spec 6015 127 6016
subst 6012 5898 5605 5913 6017
refl 6009
law 6019
subst 6011 6004 5605 6018 6020
+ 1 6006
= 6007 6022
refl 6005
law 6024
subst 6023 5446 17 5454 6025
subst 6008 6009 5760 6021 6026
* 51 113
+ 5448 55
= 6028 6029
spec 5472 17 5473
spec 6030 5605 6031
subst 6003 6005 5760 6027 6032
refl 6000
law 6034
subst 6002 5995 5760 6033 6035
+ 1 5997
= 5998 6037
refl 5996
law 6039
subst 6038 5995 5760 6033 6040
subst 5999 6000 5968 6036 6041
spec 5859 5760 5860
subst 5967 5996 5968 6042 6043
subst 5967 5968 5614 5994 6044
* 3265 1120
* 3265 1110
= 6047 5857
= 1110 1
+ 5605 17
+ 5616 112
= 6051 1
+ 127 133
+ 519 5809
= 6054 1240
refl 6053
law 6056
subst 6055 133 5784 5812 6057
spec 5676 17 5682
subst 6052 6053 5791 6058 6059
subst 6052 5791 5760 5796 6060
= 1110 5094
= 1109 1
= 1109 5946
refl 1119
law 6065
subst 6064 1104 3265 3284 6066
subst 6063 5889 5605 5915 6067
subst 6062 1119 5605 6068 5597
subst 6049 6050 5760 6061 6069
refl 6046
law 6071
subst 6048 1120 5760 6070 6072
* 1 1110
= 5602 6074
refl 5963
law 6076
subst 6075 1104 3265 3284 6077
subst 5964 6046 5965 6073 6078
subst 5964 5965 5614 6045 6079
+ 5963 112
refl 6081
law 6082
subst 5962 5963 5614 6080 6083
subst 5604 5615 5610 5723 6084
subst 5604 5610 5579 5961 6085
subst 5587 1120 519 5601 6086
+ 3996 127
= 1 6088
mp 1111 1473 1473
intro 6090
intro 6091
mp 1113 1473 6092
intro 6093
dne 6094
refl 1110
law 6096
subst 6089 1110 659 6095 6097
subst 1862 1110 5579 6087 6098
refl 659
law 6100
subst 5580 659 5579 6099 6101
* 1132 127
+ 6103 5577
+ 112 1132
+ 6104 6105
+ 705 6106
+ 5579 1133
= 6107 6108
+ 5586 1133
= 946 6110
imp 6111 89
spec 6112 6106 1473
* 1132 519
+ 6114 5584
+ 127 1132
+ 6115 6116
+ 707 6117
= 6118 1
+ 51 5610
+ 51 6120
+ 51 6121
+ 51 6122
= 1 6110
= 6110 1
+ 5610 4181
+ 127 5618
+ 112 6127
+ 112 6128
+ 6129 4181
= 6130 1
+ 51 5609
+ 51 6132
+ 51 6133
+ 51 6134
+ 17 6135
+ 51 6128
+ 51 6137
+ 51 6138
+ 51 6139
+ 112 6140
= 6141 1
+ 17 6134
+ 51 6143
+ 112 6139
+ 51 6145
= 6146 287
= 6145 1
+ 17 6133
+ 51 6149
+ 112 6138
+ 51 6151
= 6152 287
= 6151 1
+ 17 6132
+ 51 6155
+ 112 6137
+ 51 6157
= 6158 287
spec 5254 5609 5255
refl 6156
law 6161
subst 6159 6155 6120 6160 6162
spec 5254 6132 5255
subst 6154 6156 6121 6163 6164
refl 6150
law 6166
subst 6153 6149 6121 6165 6167
spec 5254 6133 5255
subst 6148 6150 6122 6168 6169
refl 6144
law 6171
subst 6147 6143 6122 6170 6172
spec 5254 6134 5255
subst 6142 6144 6123 6173 6174
+ 5609 4181
+ 17 6176
+ 6128 4181
+ 112 6178
= 6179 113
= 6178 1
+ 51 5608
+ 51 6182
+ 51 6183
+ 51 6184
+ 17 6185
+ 51 6127
+ 51 6187
+ 51 6188
+ 51 6189
+ 112 6190
= 6191 1
+ 17 6184
+ 51 6193
+ 112 6189
+ 51 6195
= 6196 287
= 6195 1
+ 17 6183
+ 51 6199
+ 112 6188
+ 51 6201
= 6202 287
= 6201 1
+ 17 6182
+ 51 6205
+ 112 6187
+ 51 6207
= 6208 287
spec 5254 5608 5255
refl 6206
law 6211
subst 6209 6205 6132 6210 6212
spec 5254 6182 5255
subst 6204 6206 6133 6213 6214
refl 6200
law 6216
subst 6203 6199 6133 6215 6217
spec 5254 6183 5255
subst 6198 6200 6134 6218 6219
refl 6194
law 6221
subst 6197 6193 6134 6220 6222
spec 5254 6184 5255
subst 6192 6194 6135 6223 6224
+ 5608 4181
+ 17 6226
+ 6127 4181
+ 112 6228
= 6229 113
= 6228 1
+ 51 5607
+ 51 6232
+ 51 6233
+ 51 6234
+ 112 6235
+ 51 5618
+ 51 6237
+ 51 6238
+ 51 6239
+ 127 6240
= 6241 1
+ 112 6234
+ 51 6243
+ 127 6239
+ 51 6245
= 6246 287
= 6245 1
+ 112 6233
+ 51 6249
+ 127 6238
+ 51 6251
= 6252 287
= 6251 1
+ 112 6232
+ 51 6255
+ 127 6237
+ 51 6257
= 6258 287
+ 127 287
+ 51 128
= 6260 6261
+ 519 8
+ 5 1240
= 6263 6264
all 6265
spec 34 112 1473
spec 6266 51 6267
spec 6262 5607 6268
refl 6256
law 6270
subst 6259 6255 6182 6269 6271
spec 6262 6232 6268
subst 6254 6256 6183 6272 6273
refl 6250
law 6275
subst 6253 6249 6183 6274 6276
spec 6262 6233 6268
subst 6248 6250 6184 6277 6278
refl 6244
law 6280
subst 6247 6243 6184 6279 6281
spec 6262 6234 6268
subst 6242 6244 6185 6282 6283
+ 5607 4181
+ 112 6285
+ 5618 4181
+ 127 6287
= 6288 128
= 6287 1
+ 51 5606
+ 51 6291
+ 51 6292
+ 51 6293
+ 127 6294
+ 51 5617
+ 51 6296
+ 51 6297
+ 51 6298
+ 519 6299
= 6300 1
+ 127 6293
+ 51 6302
+ 519 6298
+ 51 6304
= 6305 287
= 6304 1
+ 127 6292
+ 51 6308
+ 519 6297
+ 51 6310
= 6311 287
= 6310 1
+ 127 6291
+ 51 6314
+ 519 6296
+ 51 6316
= 6317 287
+ 519 287
+ 51 1240
= 6319 6320
spec 5643 51 5644
spec 6321 5606 6322
refl 6315
law 6324
subst 6318 6314 6232 6323 6325
spec 6321 6291 6322
subst 6313 6315 6233 6326 6327
refl 6309
law 6329
subst 6312 6308 6233 6328 6330
spec 6321 6292 6322
subst 6307 6309 6234 6331 6332
refl 6303
law 6334
subst 6306 6302 6234 6333 6335
spec 6321 6293 6322
subst 6301 6303 6235 6336 6337
+ 5606 4181
+ 127 6339
+ 5617 4181
+ 519 6341
= 6342 1240
= 6341 1
+ 51 5605
+ 51 6345
+ 51 6346
+ 51 6347
+ 127 6348
+ 51 5616
+ 51 6350
+ 51 6351
+ 51 6352
+ 519 6353
= 6354 1
+ 127 6347
+ 51 6356
+ 519 6352
+ 51 6358
= 6359 287
= 6358 1
+ 127 6346
+ 51 6362
+ 519 6351
+ 51 6364
= 6365 287
= 6364 1
+ 127 6345
+ 51 6368
+ 519 6350
+ 51 6370
= 6371 287
spec 6321 5605 6322
refl 6369
law 6374
subst 6372 6368 6291 6373 6375
spec 6321 6345 6322
subst 6367 6369 6292 6376 6377
refl 6363
law 6379
subst 6366 6362 6292 6378 6380
spec 6321 6346 6322
subst 6361 6363 6293 6381 6382
refl 6357
law 6384
subst 6360 6356 6293 6383 6385
spec 6321 6347 6322
subst 6355 6357 6294 6386 6387
+ 5605 4181
+ 127 6389
+ 5616 4181
+ 519 6391
= 6392 1240
= 6391 1
+ 51 127
+ 51 6395
+ 51 6396
+ 51 6397
+ 127 6398
+ 51 519
+ 51 6400
+ 51 6401
+ 51 6402
+ 519 6403
= 6404 1
+ 127 6397
+ 51 6406
+ 519 6402
+ 51 6408
= 6409 287
= 6408 1
+ 127 6396
+ 51 6412
+ 519 6401
+ 51 6414
= 6415 287
= 6414 1
+ 127 6395
+ 51 6418
+ 519 6400
+ 51 6420
= 6421 287
spec 6321 127 6322
refl 6419
law 6424
subst 6422 6418 6345 6423 6425
spec 6321 6395 6322
subst 6417 6419 6346 6426 6427
refl 6413
law 6429
subst 6416 6412 6346 6428 6430
spec 6321 6396 6322
subst 6411 6413 6347 6431 6432
refl 6407
law 6434
subst 6410 6406 6347 6433 6435
spec 6321 6397 6322
subst 6405 6407 6348 6436 6437
+ 127 4181
+ 127 6439
+ 519 4181
+ 519 6441
= 6442 1240
= 6441 1
+ 127 4180
+ 51 6445
+ 519 4180
+ 51 6447
= 6448 287
= 6447 1
+ 127 3265
+ 51 6451
+ 519 3265
+ 51 6453
= 6454 287
= 6453 1
+ 127 51
+ 51 6457
+ 519 51
+ 51 6459
= 6460 287
spec 5668 51 5669
refl 6458
law 6463
subst 6461 6457 6395 6462 6464
spec 6321 51 6322
subst 6456 6458 6396 6465 6466
refl 6452
law 6468
subst 6455 6451 6396 6467 6469
spec 6321 3265 6322
subst 6450 6452 6397 6470 6471
refl 6446
law 6473
subst 6449 6445 6397 6472 6474
spec 6321 4180 6322
subst 6444 6446 6398 6475 6476
refl 6440
law 6478
subst 6443 6439 6398 6477 6479
spec 5676 4181 5682
subst 6394 6440 6399 6480 6481
subst 6394 6399 6348 6438 6482
refl 6390
law 6484
subst 6393 6389 6348 6483 6485
spec 5691 4181 5692
subst 6344 6390 6349 6486 6487
subst 6344 6349 6294 6388 6488
refl 6340
law 6490
subst 6343 6339 6294 6489 6491
spec 5701 4181 5702
subst 6290 6340 6295 6492 6493
subst 6290 6295 6235 6338 6494
refl 6286
law 6496
subst 6289 6285 6235 6495 6497
+ 6127 1
+ 127 5699
= 6499 6500
+ 622 1
= 6502 6263
all 6503
spec 23 112 1473
spec 6504 5607 6505
spec 6501 4181 6506
subst 6231 6286 6236 6498 6507
subst 6231 6236 6185 6284 6508
refl 6227
law 6510
subst 6230 6226 6185 6509 6511
+ 6128 1
+ 112 6499
= 6513 6514
spec 5133 5608 5134
spec 6515 4181 6516
subst 6181 6227 6186 6512 6517
subst 6181 6186 6135 6225 6518
refl 6177
law 6520
subst 6180 6176 6135 6519 6521
+ 6129 1
+ 112 6513
= 6523 6524
spec 5133 5609 5134
spec 6525 4181 6526
subst 6131 6177 6136 6522 6527
subst 6131 6136 6123 6175 6528
+ 5610 1133
+ 6129 1133
= 6531 6523
refl 6530
law 6533
subst 6532 1133 4181 4284 6534
+ 1 1133
= 6110 6536
refl 6108
law 6538
subst 6537 5579 5610 5960 6539
subst 6125 6530 6126 6535 6540
subst 6125 6126 6123 6529 6541
subst 6124 6108 6123 6542 6539
+ 17 5635
+ 17 6544
+ 51 6545
+ 51 6546
+ 51 6547
+ 6395 6548
+ 127 5617
+ 112 6550
+ 112 6551
+ 51 6552
+ 51 6553
+ 51 6554
+ 6400 6555
= 6556 1
+ 127 6548
+ 51 6558
+ 519 6555
+ 51 6560
= 6561 287
= 6560 1
+ 127 6547
+ 51 6564
+ 519 6554
+ 51 6566
= 6567 287
= 6566 1
+ 127 6546
+ 51 6570
+ 519 6553
+ 51 6572
= 6573 287
= 6572 1
+ 127 6545
+ 51 6576
+ 519 6552
+ 51 6578
= 6579 287
= 6578 1
+ 127 6544
+ 17 6582
+ 519 6551
+ 112 6584
= 6585 113
= 6584 1
+ 17 5636
+ 519 6550
+ 112 6589
= 6590 113
refl 6588
law 6592
subst 6591 5636 5608 5646 6593
spec 5746 5635 5747
subst 6587 6588 5609 6594 6595
refl 6583
law 6597
subst 6586 6582 5609 6596 6598
spec 5746 6544 5747
subst 6581 6583 5610 6599 6600
refl 6577
law 6602
subst 6580 6576 5610 6601 6603
spec 6321 6545 6322
subst 6575 6577 6120 6604 6605
refl 6571
law 6607
subst 6574 6570 6120 6606 6608
spec 6321 6546 6322
subst 6569 6571 6121 6609 6610
refl 6565
law 6612
subst 6568 6564 6121 6611 6613
spec 6321 6547 6322
subst 6563 6565 6122 6614 6615
refl 6559
law 6617
subst 6562 6558 6122 6616 6618
+ 6400 1
= 6620 6320
spec 4203 127 4204
spec 6621 6548 6622
subst 6557 6559 6123 6619 6623
+ 6395 6106
+ 6400 6117
= 6626 6620
= 6117 1
+ 51 5362
+ 51 6629
+ 5733 6630
+ 5736 6397
= 6632 1
+ 51 6544
+ 51 6634
+ 51 6635
+ 17 6636
+ 51 6551
+ 51 6638
+ 51 6639
+ 112 6640
= 6641 1
+ 17 6635
+ 51 6643
+ 112 6639
+ 51 6645
= 6646 287
= 6645 1
+ 17 6634
+ 51 6649
+ 112 6638
+ 51 6651
= 6652 287
spec 5254 6544 5255
refl 6650
law 6655
subst 6653 6649 6546 6654 6656
spec 5254 6634 5255
subst 6648 6650 6547 6657 6658
refl 6644
law 6660
subst 6647 6643 6547 6659 6661
spec 5254 6635 5255
subst 6642 6644 6548 6662 6663
+ 5732 6630
+ 17 6665
+ 5735 6397
+ 112 6667
= 6668 113
= 6667 1
+ 51 5635
+ 51 6671
+ 51 6672
+ 17 6673
+ 51 6550
+ 51 6675
+ 51 6676
+ 112 6677
= 6678 1
+ 17 6672
+ 51 6680
+ 112 6676
+ 51 6682
= 6683 287
= 6682 1
+ 17 6671
+ 51 6686
+ 112 6675
+ 51 6688
= 6689 287
spec 5254 5635 5255
refl 6687
law 6692
subst 6690 6686 6634 6691 6693
spec 5254 6671 5255
subst 6685 6687 6635 6694 6695
refl 6681
law 6697
subst 6684 6680 6635 6696 6698
spec 5254 6672 5255
subst 6679 6681 6636 6699 6700
+ 5606 6630
+ 17 6702
+ 5617 6397
+ 112 6704
= 6705 113
= 6704 1
+ 51 5653
+ 51 6708
+ 51 6709
+ 127 6710
+ 127 5616
+ 51 6712
+ 51 6713
+ 51 6714
+ 519 6715
= 6716 1
+ 127 6709
+ 51 6718
+ 519 6714
+ 51 6720
= 6721 287
= 6720 1
+ 127 6708
+ 51 6724
+ 519 6713
+ 51 6726
= 6727 287
= 6726 1
+ 51 5654
+ 519 6712
+ 51 6731
= 6732 287
refl 6730
law 6734
subst 6733 5654 5635 5655 6735
spec 6321 5653 6322
subst 6729 6730 6671 6736 6737
refl 6725
law 6739
subst 6728 6724 6671 6738 6740
spec 6321 6708 6322
subst 6723 6725 6672 6741 6742
refl 6719
law 6744
subst 6722 6718 6672 6743 6745
spec 6321 6709 6322
subst 6717 6719 6673 6746 6747
+ 5605 6630
+ 127 6749
+ 5616 6397
+ 519 6751
= 6752 1240
= 6751 1
+ 51 1819
+ 51 6755
+ 51 6756
+ 127 6757
+ 127 519
+ 51 6759
+ 51 6760
+ 51 6761
+ 519 6762
= 6763 1
+ 127 6756
+ 51 6765
+ 519 6761
+ 51 6767
= 6768 287
= 6767 1
+ 127 6755
+ 51 6771
+ 519 6760
+ 51 6773
= 6774 287
= 6773 1
+ 51 5662
+ 519 6759
+ 51 6778
= 6779 287
refl 6777
law 6781
subst 6780 5662 5653 5663 6782
spec 6321 1819 6322
subst 6776 6777 6708 6783 6784
refl 6772
law 6786
subst 6775 6771 6708 6785 6787
spec 6321 6755 6322
subst 6770 6772 6709 6788 6789
refl 6766
law 6791
subst 6769 6765 6709 6790 6792
spec 6321 6756 6322
subst 6764 6766 6710 6793 6794
+ 127 6630
+ 127 6796
+ 519 6397
+ 519 6798
= 6799 1240
= 6798 1
+ 127 6629
+ 51 6802
+ 519 6396
+ 51 6804
= 6805 287
= 6804 1
+ 127 5362
+ 51 6808
+ 519 6395
+ 51 6810
= 6811 287
= 6810 1
+ 51 1419
+ 51 1977
= 6815 287
refl 6814
law 6817
subst 6816 1419 1819 5670 6818
spec 6321 112 6322
subst 6813 6814 6755 6819 6820
refl 6809
law 6822
subst 6812 6808 6755 6821 6823
spec 6321 5362 6322
subst 6807 6809 6756 6824 6825
refl 6803
law 6827
subst 6806 6802 6756 6826 6828
spec 6321 6629 6322
subst 6801 6803 6757 6829 6830
refl 6797
law 6832
subst 6800 6796 6757 6831 6833
spec 5676 6630 5682
subst 6754 6797 6758 6834 6835
subst 6754 6758 6710 6795 6836
refl 6750
law 6838
subst 6753 6749 6710 6837 6839
spec 5691 6630 5692
subst 6707 6750 6711 6840 6841
subst 6707 6711 6673 6748 6842
refl 6703
law 6844
subst 6706 6702 6673 6843 6845
+ 5735 1
+ 112 5689
= 6847 6848
spec 5133 5606 5134
spec 6849 6630 6850
subst 6670 6703 6674 6846 6851
subst 6670 6674 6636 6701 6852
refl 6666
law 6854
subst 6669 6665 6636 6853 6855
+ 5736 1
+ 112 6847
= 6857 6858
spec 5133 5732 5134
spec 6859 6630 6860
subst 6633 6666 6637 6856 6861
subst 6633 6637 6548 6664 6862
+ 5733 6105
+ 5736 6116
= 6865 6857
= 6116 1
+ 112 4180
= 6445 1
+ 112 3265
+ 51 6870
= 6452 287
= 6451 1
+ 51 5378
= 6458 287
= 128 5724
spec 15 112 1473
spec 6876 51 6877
refl 6874
law 6879
subst 6875 5378 5362 6878 6880
spec 6262 51 6268
subst 6873 6874 6629 6881 6882
refl 6871
law 6884
subst 6872 6870 6629 6883 6885
spec 6262 3265 6268
subst 6869 6871 6630 6886 6887
= 6116 128
refl 6105
law 6890
subst 6889 1132 4180 4279 6891
subst 6867 6868 6630 6888 6892
refl 6864
law 6894
subst 6866 6105 6630 6893 6895
+ 1 6116
= 6117 6897
= 6115 1
+ 5606 5577
+ 5617 5584
= 6901 5689
refl 6900
law 6903
subst 6902 5577 5727 5868 6904
= 6115 5872
= 6114 1
= 6114 5946
refl 6103
law 6909
subst 6908 1132 4180 4279 6910
subst 6907 5879 5606 5930 6911
refl 6104
law 6913
subst 6906 6103 5606 6912 6914
subst 6899 6900 5754 6905 6915
subst 6899 5754 5733 5829 6916
refl 6106
law 6918
subst 6898 6104 5733 6917 6919
subst 6628 6864 6631 6896 6920
subst 6628 6631 6548 6863 6921
refl 6625
law 6923
subst 6627 6106 6548 6922 6924
+ 1 6117
= 6118 6926
= 707 1
= 1 6459
= 6459 1
+ 127 0
s 6931
+ 519 0
s 6933
= 6934 193
add0 127
law 6936
refl 6932
law 6938
subst 6935 6931 127 6937 6939
addS 127 0
law 6941
subst 6930 6932 705 6940 6942
refl 6457
law 6944
subst 6929 6457 705 6943 6945
subst 6928 6457 6395 6462 6946
refl 6107
law 6948
subst 6927 705 6395 6947 6949
subst 6119 6625 6549 6925 6950
subst 6119 6549 6123 6624 6951
subst 6119 6123 6108 6543 6952
mp 6109 6113 6953
intro 6954
subst 5575 5579 659 6102 6955
mp 1138 1473 6956
= 240 1231
imp 6958 89
all 6959
imp 6960 89
imp 2006 1075
imp 6961 6962
spec 2247 705 2248
spec 6963 1149 6964
imp 121 2857
spec 175 5 1473
spec 6966 127 6967
imp 2030 89
imp 2073 6969
+ 233 112
= 1 6971
imp 2240 6972
= 25 127
imp 6974 89
all 6975
imp 6976 89
imp 6977 5050
imp 6978 89
imp 6973 6979
imp 6980 89
imp 779 200
imp 6982 89
imp 6981 6983
all 6984
spec 1102 5 1473
spec 6985 1 6986
spec 1100 127 6987
mp 1131 6988 1473
mp 2073 1473 1473
intro 6990
intro 6991
mp 6970 6989 6992
intro 6993
dne 6994
mp 2073 6968 6995
mp 2153 6965 6996
mp 1138 6997 6956
mp 1142 1473 6998
= 7 707
imp 7000 89
all 7001
imp 7002 89
imp 2006 186
imp 2291 7004
spec 2277 705 2278
spec 7005 1149 7006
spec 175 1 1473
spec 174 127 7008
mp 2030 1473 1473
intro 7010
intro 7011
mp 6970 6989 7012
intro 7013
dne 7014
mp 2030 7009 7015
mp 7003 7007 7016
mp 1138 7017 6956
mp 1146 1473 7018
= 1134 1
+ 5585 1
+ 7021 1133
= 7022 4406
= 1 127
refl 112
law 7025
subst 7024 112 0 1473 7026
+ 5583 5581
+ 7028 0
+ 7029 1133
= 7030 4406
= 1 112
refl 17
law 7033
subst 7032 17 0 1473 7034
* 1104 0
+ 5583 7036
+ 7037 0
+ 7038 1133
= 7039 1
= 1 4406
= 4406 1
+ 5607 1133
+ 5618 1133
= 7044 5699
refl 7043
law 7046
subst 7045 1133 4181 4284 7047
= 4406 6536
= 4405 1
* 3265 5605
* 3265 5616
= 7052 1
+ 5605 5605
spec 5676 5605 5682
+ 6004 6004
+ 6006 6006
= 7057 1
+ 5605 6004
+ 5616 6006
= 7060 5674
refl 7059
law 7062
subst 7061 6004 5605 6018 7063
= 7057 6022
refl 7056
law 7066
subst 7065 6004 5605 6018 7067
subst 7058 7059 7054 7064 7068
spec 5859 5605 5860
subst 7053 7056 7054 7069 7070
subst 7053 7054 5607 7055 7071
* 3265 1119
* 3265 1109
= 7074 5857
refl 7073
law 7076
subst 7075 1119 5605 6068 7077
* 1 1109
= 4405 7079
refl 1150
law 7081
subst 7080 1104 3265 3284 7082
subst 7050 7073 7051 7078 7083
subst 7050 7051 5607 7072 7084
refl 1151
law 7086
subst 7049 1150 5607 7085 7087
subst 7042 7043 6285 7048 7088
subst 7042 6285 6235 6495 7089
subst 7041 1151 6235 7090 7087
= 7039 6536
+ 5576 7036
+ 7093 0
= 7038 1
+ 5607 0
add0 5607
law 7097
+ 1 0
= 7038 7099
= 7037 1
+ 5607 7036
+ 5618 7036
= 7103 5699
= 7036 1
* 3265 0
mul0 3265
law 7107
* 1 0
= 7036 7109
refl 7036
law 7111
subst 7110 1104 3265 3284 7112
subst 7105 7106 0 7108 7113
refl 7102
law 7115
subst 7104 7036 0 7114 7116
+ 1 7036
= 7037 7118
refl 7093
law 7120
subst 7119 5576 5607 5951 7121
subst 7101 7102 7096 7117 7122
subst 7101 7096 5607 7098 7123
refl 7094
law 7125
subst 7100 7093 5607 7124 7126
subst 7095 7096 5607 7098 7127
+ 7094 1133
refl 7129
law 7130
subst 7092 7094 5607 7128 7131
subst 7040 7043 6285 7048 7132
subst 7040 6285 6235 6495 7133
subst 7040 6235 1151 7091 7134
subst 7031 0 17 7035 7135
subst 7023 0 112 7027 7136
= 1134 6536
refl 1149
law 7139
subst 7138 659 5579 6099 7140
subst 7020 6108 1151 7137 7141
intro 7142
intro 7143
mp 1154 1473 7144
= 7022 4413
= 7030 4413
subst 7032 17 51 1473 7034
* 1104 51
+ 5583 7149
+ 7150 0
+ 7151 1133
= 7152 1
+ 51 6235
+ 51 7154
= 1 4413
= 4413 1
+ 6233 4181
+ 6238 4181
= 7159 1
+ 6232 4181
+ 51 7161
+ 6237 4181
+ 51 7163
= 7164 287
= 7163 1
+ 51 6285
+ 51 6287
= 7168 287
refl 7167
law 7170
subst 7169 6285 6235 6495 7171
+ 6237 1
+ 51 5699
= 7173 7174
spec 4203 5607 4204
spec 7175 4181 7176
subst 7166 7167 7154 7172 7177
refl 7162
law 7179
subst 7165 7161 7154 7178 7180
+ 6238 1
+ 51 7173
= 7182 7183
spec 4203 6232 4204
spec 7184 4181 7185
subst 7160 7162 7155 7181 7186
+ 6233 1133
+ 6238 1133
= 7189 7182
refl 7188
law 7191
subst 7190 1133 4181 4284 7192
= 4413 6536
= 4412 1
* 3265 6345
* 3265 6350
= 7197 1
+ 6345 6345
+ 6350 6350
= 7200 1
+ 5605 6345
+ 51 7202
+ 5616 6350
+ 51 7204
= 7205 287
= 7204 1
+ 127 6368
+ 519 6370
= 7209 1240
refl 7208
law 7211
subst 7210 6368 6291 6373 7212
spec 5676 6345 5682
subst 7207 7208 6314 7213 7214
subst 7207 6314 6232 6323 7215
refl 7203
law 7217
subst 7206 7202 6232 7216 7218
+ 6350 1
+ 51 5674
= 7220 7221
spec 4203 5605 4204
spec 7222 6345 7223
subst 7201 7203 6233 7219 7224
* 51 6345
+ 7226 7226
* 51 6350
+ 7228 7228
= 7229 1
+ 6345 7226
+ 6350 7228
= 7232 7220
= 7228 1
+ 288 6004
+ 288 6006
= 7236 1
+ 51 6004
+ 51 6006
= 7239 287
refl 7238
law 7241
subst 7240 6004 5605 6018 7242
= 7236 6022
refl 7235
law 7245
subst 7244 288 51 5460 7246
subst 7237 7238 6345 7243 7247
spec 5467 5605 5474
subst 7234 7235 6345 7248 7249
refl 7231
law 7251
subst 7233 7226 6345 7250 7252
+ 1 7228
= 7229 7254
refl 7227
law 7256
subst 7255 7226 6345 7250 7257
subst 7230 7231 7199 7253 7258
spec 5859 6345 5860
subst 7198 7227 7199 7259 7260
subst 7198 7199 6233 7225 7261
* 3265 1156
* 3265 4411
= 7264 5857
= 4411 1
+ 5605 51
+ 5616 51
= 7268 1
+ 127 6457
+ 519 6459
= 7271 1240
refl 7270
law 7273
subst 7272 6457 6395 6462 7274
spec 5676 51 5682
subst 7269 7270 6418 7275 7276
subst 7269 6418 6345 6423 7277
+ 1 51
= 4411 7279
refl 1156
law 7281
subst 7280 1119 5605 6068 7282
subst 7266 7267 6345 7278 7283
refl 7263
law 7285
subst 7265 1156 6345 7284 7286
* 1 4411
= 4412 7288
refl 1157
law 7290
subst 7289 1104 3265 3284 7291
subst 7195 7263 7196 7287 7292
subst 7195 7196 6233 7262 7293
refl 1158
law 7295
subst 7194 1157 6233 7294 7296
subst 7157 7188 7158 7193 7297
subst 7157 7158 7155 7187 7298
subst 7156 1158 7155 7299 7296
= 7152 6536
+ 5576 7149
+ 7302 0
= 7151 1
+ 6233 0
add0 6233
law 7306
= 7151 7099
= 7150 1
+ 5607 3265
+ 5618 3265
= 7311 1
+ 5606 3265
+ 127 7313
+ 5617 3265
+ 519 7315
= 7316 1240
= 7315 1
+ 5605 3265
+ 127 7319
+ 5616 3265
+ 519 7321
= 7322 1240
= 7321 1
+ 127 6451
+ 519 6453
= 7326 1240
refl 7325
law 7328
subst 7327 6451 6396 6467 7329
spec 5676 3265 5682
subst 7324 7325 6412 7330 7331
subst 7324 6412 6346 6428 7332
refl 7320
law 7334
subst 7323 7319 6346 7333 7335
spec 5691 3265 5692
subst 7318 7320 6362 7336 7337
subst 7318 6362 6292 6378 7338
refl 7314
law 7340
subst 7317 7313 6292 7339 7341
spec 5701 3265 5702
subst 7312 7314 6308 7342 7343
subst 7312 6308 6233 6328 7344
+ 5607 7149
+ 5618 7149
= 7347 5699
= 7149 1
* 3265 51
= 7350 1
+ 288 288
= 7352 1
+ 51 288
= 7354 287
refl 7354
law 7356
subst 7355 288 51 5460 7357
+ 1 288
= 7352 7359
refl 7352
law 7361
subst 7360 288 51 5460 7362
subst 7353 7354 3265 7358 7363
spec 5859 51 5860
subst 7351 7352 3265 7364 7365
= 7149 52
refl 7149
law 7368
subst 7367 1104 3265 3284 7369
subst 7349 7350 3265 7366 7370
refl 7346
law 7372
subst 7348 7149 3265 7371 7373
+ 1 7149
= 7150 7375
refl 7302
law 7377
subst 7376 5576 5607 5951 7378
subst 7309 7346 7310 7374 7379
subst 7309 7310 6233 7345 7380
refl 7303
law 7382
subst 7308 7302 6233 7381 7383
subst 7304 7305 6233 7307 7384
+ 7303 1133
refl 7386
law 7387
subst 7301 7303 6233 7385 7388
subst 7153 7188 7158 7193 7389
subst 7153 7158 7155 7187 7390
subst 7153 7155 1158 7300 7391
subst 7147 51 17 7148 7392
subst 7146 0 112 7027 7393
subst 7020 6108 1158 7394 7141
intro 7395
intro 7396
mp 1161 1473 7397
= 7022 4419
subst 7024 112 51 1473 7026
+ 7028 51
+ 7401 1133
= 7402 4419
+ 7037 51
+ 7404 1133
= 7405 1
= 1 4419
= 4419 1
+ 6232 1133
+ 6237 1133
= 7410 7173
refl 7409
law 7412
subst 7411 1133 4181 4284 7413
= 4419 6536
= 4418 1
+ 5607 51
+ 5618 51
= 7418 1
+ 5606 51
+ 127 7420
+ 5617 51
+ 519 7422
= 7423 1240
= 7422 1
+ 127 7267
+ 519 7268
= 7427 1240
refl 7426
law 7429
subst 7428 7267 6345 7278 7430
spec 5691 51 5692
subst 7425 7426 6368 7431 7432
subst 7425 6368 6291 6373 7433
refl 7421
law 7435
subst 7424 7420 6291 7434 7436
spec 5701 51 5702
subst 7419 7421 6314 7437 7438
subst 7419 6314 6232 6323 7439
= 4418 7279
refl 1163
law 7442
subst 7441 1150 5607 7085 7443
subst 7416 7417 6232 7440 7444
refl 1164
law 7446
subst 7415 1163 6232 7445 7447
subst 7408 7409 7161 7414 7448
subst 7408 7161 7154 7178 7449
subst 7407 1164 7154 7450 7447
= 7405 6536
+ 7093 51
= 7404 1
= 7404 7279
refl 7453
law 7456
subst 7455 7093 5607 7124 7457
subst 7454 7417 6232 7440 7458
+ 7453 1133
refl 7460
law 7461
subst 7452 7453 6232 7459 7462
subst 7406 7409 7161 7414 7463
subst 7406 7161 7154 7178 7464
subst 7406 7154 1164 7451 7465
subst 7403 0 17 7035 7466
subst 7399 51 112 7400 7467
subst 7020 6108 1164 7468 7141
intro 7469
intro 7470
mp 1167 1473 7471
= 7022 4424
= 7402 4424
+ 7150 51
+ 7475 1133
= 7476 1
+ 51 7155
= 1 4424
= 4424 1
+ 6234 4181
+ 6239 4181
= 7482 1
+ 51 7158
+ 51 7159
= 7485 287
refl 7484
law 7487
subst 7486 7158 7155 7187 7488
+ 6239 1
+ 51 7182
= 7490 7491
spec 4203 6233 4204
spec 7492 4181 7493
subst 7483 7484 7478 7489 7494
+ 6234 1133
+ 6239 1133
= 7497 7490
refl 7496
law 7499
subst 7498 1133 4181 4284 7500
= 4424 6536
= 4423 1
+ 6233 51
+ 6238 51
= 7505 1
+ 6232 51
+ 51 7507
+ 6237 51
+ 51 7509
= 7510 287
= 7509 1
+ 51 7417
+ 51 7418
= 7514 287
refl 7513
law 7516
subst 7515 7417 6232 7440 7517
spec 7175 51 7176
subst 7512 7513 6233 7518 7519
refl 7508
law 7521
subst 7511 7507 6233 7520 7522
spec 7184 51 7185
subst 7506 7508 6234 7523 7524
= 4423 7279
refl 1168
law 7527
subst 7526 1157 6233 7294 7528
subst 7503 7504 6234 7525 7529
refl 1169
law 7531
subst 7502 1168 6234 7530 7532
subst 7480 7496 7481 7501 7533
subst 7480 7481 7478 7495 7534
subst 7479 1169 7478 7535 7532
= 7476 6536
+ 7302 51
= 7475 1
= 7475 7279
refl 7538
law 7541
subst 7540 7302 6233 7381 7542
subst 7539 7504 6234 7525 7543
+ 7538 1133
refl 7545
law 7546
subst 7537 7538 6234 7544 7547
subst 7477 7496 7481 7501 7548
subst 7477 7481 7478 7495 7549
subst 7477 7478 1169 7536 7550
subst 7474 51 17 7148 7551
subst 7473 51 112 7400 7552
subst 7020 6108 1169 7553 7141
intro 7554
intro 7555
mp 1172 7472 7556
intro 7557
mp 1175 7398 7558
intro 7559
mp 1178 7145 7560
intro 7561
mp 1181 7019 7562
intro 7563
mp 1184 6999 7564
intro 7565
mp 1187 6957 7566
intro 7567
intro 7568
intro 7569
intro 7570
gen 7571
gen 7572
gen 7573
gen 7574
gen 7575
gen 7576
gen 7577
mp 1200 5570 7578
intro 7579
imp 354 89
= 1 5
mp 907 1473 1473
intro 7583
intro 7584
mp 909 1473 7585
intro 7586
dne 7587
imp 2244 89
imp 7589 518
spec 225 17 1473
spec 7590 5 7591
mp 7581 7592 1473
mp 530 7588 7593
refl 1
law 7595
subst 7582 1 905 7594 7596
+ 17 1383
= 7598 905
= 113 1022
imp 7600 89
spec 7601 1383 1473
+ 112 5055
= 7603 1
+ 5 5065
= 1022 1
+ 5065 5
+ 5104 17
= 7608 1
+ 5 227
+ 17 7610
+ 112 25
+ 17 113
= 7612 7613
spec 5115 5 5116
spec 7614 227 7615
= 7603 113
spec 5076 5 5077
refl 7598
law 7619
subst 7617 1383 7610 7618 7620
spec 5129 5 5135
subst 7609 7598 7611 7621 7622
subst 7609 7611 7605 7616 7623
= 1022 42
refl 905
law 7626
subst 7625 904 5065 5078 7627
subst 7606 7607 7605 7624 7628
subst 1043 905 7605 7629 7627
subst 7604 7611 7605 7616 7621
subst 7604 7605 905 7630 7631
mp 7599 7602 7632
intro 7633
subst 779 905 1 7597 7634
mp 121 1473 7635
+ 5 904
= 7637 905
= 25 1022
imp 7639 89
spec 7640 904 1473
+ 17 1021
= 7642 1
= 7642 25
refl 7637
law 7645
subst 7644 904 5065 5078 7646
subst 7643 7605 905 7630 7647
mp 7638 7641 7648
intro 7649
subst 121 905 1 7597 7650
mp 108 7636 7651
intro 7652
mp 1099 1473 7653
intro 7654
mp 903 1473 1473
intro 7656
intro 7657
mp 909 1473 7658
intro 7659
dne 7660
mp 354 7661 1473
subst 7582 1 901 7662 7596
+ 17 233
= 7664 901
= 113 1014
imp 7666 89
spec 7667 233 1473
spec 5095 233 5096
mp 7665 7668 7669
intro 7670
subst 779 901 1 7663 7671
mp 121 1473 7672
= 228 1014
imp 7674 89
all 7675
imp 7676 89
= 25 227
imp 7678 89
all 7679
imp 7680 89
= 113 911
imp 7682 89
all 7683
imp 7684 89
imp 916 121
imp 7685 7686
= 128 17
imp 7688 89
all 7689
imp 7690 89
imp 108 779
imp 7691 7692
all 7693
spec 125 5 1473
spec 7694 233 7695
spec 7687 901 7696
spec 273 5 1473
mp 7681 7697 7698
= 901 901
spec 7675 17 1473
refl 901
law 7702
mp 7700 7701 7703
intro 7704
mp 7677 7699 7705
subst 121 901 1 7663 7706
mp 108 7673 7707
intro 7708
mp 1099 1473 7709
intro 7710
mp 7581 7655 7711
intro 7712
dne 7713
intro 7714
gen 7715
gen 7716
gen 7717
mp 1103 7580 7718
intro 7719
= 25 0
imp 7721 89
all 7722
imp 7723 89
spec 279 5 1473
imp 6981 779
all 7726
spec 1056 5 1473
spec 7727 1 7728
spec 1054 0 7729
mp 1091 7730 1473
mp 7724 7725 7731
mp 1092 1473 7732
spec 279 1 1473
imp 6981 108
all 7735
spec 1060 5 1473
spec 7736 1 7737
spec 1058 0 7738
mp 1091 7739 1473
mp 278 7734 7740
mp 191 7733 7741
intro 7742
intro 7743
gen 7744
gen 7745
mp 1097 7720 7746
intro 7747
mp 530 7588 1473
subst 7582 1 905 7749 7596
= 5363 1022
imp 7751 89
all 7752
imp 7753 89
= 240 5362
imp 7755 89
all 7756
imp 7757 89
= 706 6395
imp 7759 89
all 7760
imp 7761 89
+ 6395 1
= 7763 5
imp 7764 89
all 7765
imp 7766 89
imp 7767 2244
imp 7762 7768
spec 5038 5360 5039
spec 7769 905 7770
= 168 5360
imp 5375 2244
spec 110 168 1473
spec 7773 5360 7774
mp 7772 7775 5397
mp 7758 7771 7776
+ 911 1062
+ 7778 1
= 7779 1022
imp 7780 89
all 7781
imp 7782 89
= 5363 7778
imp 7784 89
all 7785
imp 7786 89
+ 958 1419
= 7763 7788
imp 7789 89
all 7790
imp 7791 89
+ 7788 1
= 7793 5
imp 7794 89
all 7795
imp 7796 89
imp 7797 7767
imp 7792 7798
= 6620 17
imp 7800 89
all 7801
imp 7802 89
= 6620 5
imp 7804 89
all 7805
imp 7806 89
imp 108 7807
imp 7803 7808
all 7809
+ 227 18
spec 125 5360 1473
spec 7810 7811 7812
spec 7799 905 7813
= 113 1062
imp 7815 89
all 7816
imp 7817 89
= 287 911
imp 7819 89
all 7820
imp 7821 89
= 287 958
imp 7823 89
all 7824
imp 7825 89
+ 958 5
= 7763 7827
imp 7828 89
all 7829
imp 7830 89
imp 779 7831
imp 7826 7832
= 287 1245
imp 7834 89
all 7835
imp 7836 89
+ 5360 1
+ 1245 5
= 7838 7839
imp 7840 89
all 7841
imp 7842 89
imp 108 7843
imp 7837 7844
all 7845
= 7838 135
imp 7847 89
all 7848
imp 7849 89
imp 108 7850
imp 640 7851
all 7852
all 7853
spec 144 51 1473
spec 7854 227 7855
spec 7846 17 7856
spec 7833 18 7857
imp 779 362
imp 514 7859
imp 108 362
imp 409 7861
all 7862
spec 125 51 1473
spec 7863 17 7864
spec 7860 227 7865
= 0 17
imp 7867 89
= 2 112
imp 7869 89
all 7870
imp 7871 89
= 0 1
imp 7873 89
imp 7874 362
imp 97 7875
spec 210 0 1473
spec 7876 17 7877
spec 97 17 1473
mp 7872 7878 7879
+ 5524 17
= 7881 0
+ 281 0
+ 7883 1
= 7884 0
subst 121 17 0 1473 1473
mp 7724 7725 7886
subst 2938 5 0 7887 2940
+ 7883 0
= 7889 1
+ 0 0
add0 0
law 7892
= 7889 7099
= 7883 1
= 7883 7099
mul0 0
law 7897
refl 7883
law 7899
subst 7896 281 0 7898 7900
subst 7895 7891 0 7893 7901
refl 7889
law 7903
subst 7894 7883 0 7902 7904
subst 7890 7891 0 7893 7905
subst 7885 0 5 7888 7906
subst 7882 0 17 7035 7907
subst 104 905 0 7908 7749
mp 191 1473 7909
intro 7910
subst 191 0 17 1473 4899
mp 1148 7911 7912
intro 7913
mp 7868 7880 7914
mp 640 7866 7915
spec 273 17 1473
mp 7685 7916 7917
mp 7822 7858 7918
= 18 18
spec 7816 5 1473
refl 18
law 7922
mp 7920 7921 7923
intro 7924
mp 7818 7919 7925
mp 7787 7814 7926
= 7811 905
= 7778 1
imp 7929 7797
spec 110 7811 1473
spec 7930 905 7931
+ 227 995
+ 911 1391
= 7934 1
+ 911 25
+ 17 912
= 7936 7937
spec 5088 5 5089
spec 7938 17 7939
subst 7935 7637 7605 7647 7940
= 7778 912
spec 5095 5 5096
refl 7811
law 7944
subst 7942 18 995 7943 7945
subst 7929 7933 7605 7941 7946
subst 7929 7605 905 7630 7947
mp 7928 7932 7948
mp 7783 7927 7949
mp 7754 7777 7950
subst 2244 905 1 7750 7951
intro 7952
mp 530 7953 7593
mp 1075 1473 7954
intro 7955
= 5363 1014
imp 7957 89
all 7958
imp 7959 89
spec 7769 901 7770
mp 7758 7961 7776
+ 1014 1
= 7963 1014
imp 7964 89
all 7965
imp 7966 89
= 7763 951
imp 7968 89
all 7969
imp 7970 89
+ 951 1
= 7972 5
imp 7973 89
all 7974
imp 7975 89
imp 7976 7767
imp 7971 7977
spec 7810 901 7812
spec 7978 901 7979
= 113 112
imp 7981 89
all 7982
imp 7983 89
= 287 227
imp 7985 89
all 7986
imp 7987 89
= 7763 5120
imp 7989 89
all 7990
imp 7991 89
imp 779 7992
imp 7822 7993
= 7838 7827
imp 7995 89
all 7996
imp 7997 89
imp 108 7998
imp 7826 7999
all 8000
spec 7854 233 7855
spec 8001 17 8002
spec 7994 17 8003
imp 121 362
imp 640 8005
spec 7863 5 7864
spec 8006 233 8007
= 0 5
imp 8009 89
spec 7876 5 7877
mp 2230 8011 2252
imp 121 2244
imp 1013 8013
spec 5038 5 5039
spec 8014 17 8015
mp 354 8016 1473
subst 2938 5 0 1473 2940
subst 518 0 5 8018 7879
mp 530 8017 8019
mp 5034 5035 8020
intro 8021
subst 191 0 5 1473 4899
mp 1092 8022 8023
intro 8024
mp 8010 8012 8025
mp 409 8008 8026
mp 7681 8027 7698
mp 7988 8004 8028
spec 92 17 1473
mp 7984 8029 8030
mp 7960 7980 8031
= 1014 1
imp 8033 7976
spec 110 901 1473
spec 8034 901 8035
mp 7700 8036 7703
mp 7967 8032 8037
mp 7960 7962 8038
subst 2244 901 1 7663 8039
mp 1075 1473 8040
intro 8041
mp 7581 7956 8042
intro 8043
dne 8044
intro 8045
intro 8046
gen 8047
gen 8048
gen 8049
mp 1080 7748 8050
intro 8051
= 1063 1022
imp 8053 89
all 8054
imp 8055 89
= 1063 1062
imp 8057 89
all 8058
imp 8059 89
= 1420 1419
imp 8061 89
all 8062
imp 8063 89
imp 2098 2098
imp 8064 8065
= 1978 17
imp 8067 89
all 8068
imp 8069 89
imp 108 1982
imp 8070 8071
all 8072
spec 125 18 1473
spec 8073 18 8074
spec 8066 905 8075
= 1062 1
imp 8077 2098
spec 110 18 1473
spec 8078 18 8079
mp 7920 8080 7923
mp 8060 8076 8081
= 1063 7778
imp 8083 89
all 8084
imp 8085 89
= 1420 7788
imp 8087 89
all 8088
imp 8089 89
imp 7797 2098
imp 8090 8091
spec 8073 7811 8074
spec 8092 905 8093
+ 18 227
= 8095 7811
spec 8084 227 1473
+ 1062 911
= 8098 1
= 1 7778
subst 8100 7811 7605 7947 7945
+ 995 227
+ 1391 1
= 8103 7613
= 159 5109
all 8105
spec 23 5 1473
spec 8106 17 8107
spec 8104 227 8108
= 8098 5075
refl 8095
law 8111
subst 8110 18 995 7943 8112
subst 8099 8102 7605 8109 8113
subst 8099 7605 7811 8101 8114
mp 8096 8097 8115
intro 8116
mp 8086 8094 8117
mp 7783 8118 7949
mp 8056 8082 8119
subst 2098 905 1 7750 8120
intro 8121
mp 530 8122 7593
mp 1067 1473 8123
intro 8124
= 8103 1014
imp 8126 89
all 8127
imp 8128 89
= 1063 1391
imp 8130 89
all 8131
imp 8132 89
= 1420 1819
imp 8134 89
all 8135
imp 8136 89
+ 1819 1
= 8138 5
imp 8139 89
all 8140
imp 8141 89
imp 8142 2098
imp 8137 8143
spec 8073 995 8074
spec 8144 901 8145
= 18 995
spec 8078 995 8079
mp 8147 8148 7943
mp 8133 8146 8149
= 8138 951
imp 8151 89
all 8152
imp 8153 89
imp 7976 8142
imp 8154 8155
+ 6759 1
= 8157 17
imp 8158 89
all 8159
imp 8160 89
= 8157 5
imp 8162 89
all 8163
imp 8164 89
imp 108 8165
imp 8161 8166
all 8167
spec 125 995 1473
spec 8168 901 8169
spec 8156 901 8170
= 8138 5120
imp 8172 89
all 8173
imp 8174 89
imp 779 8175
imp 7685 8176
= 128 958
imp 8178 89
all 8179
imp 8180 89
= 134 7827
imp 8182 89
all 8183
imp 8184 89
imp 108 8185
imp 8181 8186
all 8187
= 1240 112
imp 8189 89
all 8190
imp 8191 89
= 2101 135
imp 8193 89
all 8194
imp 8195 89
imp 108 8196
imp 8192 8197
all 8198
all 8199
spec 144 5 1473
spec 8200 233 8201
spec 8188 17 8202
spec 8177 17 8203
mp 7681 8204 7698
mp 7984 8205 8030
mp 8129 8171 8206
mp 7967 8207 8037
mp 8129 8150 8208
subst 2098 901 1 7663 8209
mp 1067 1473 8210
intro 8211
mp 7581 8125 8212
intro 8213
dne 8214
intro 8215
gen 8216
gen 8217
gen 8218
mp 1071 8052 8219
intro 8220
subst 121 905 1 7750 7650
intro 8222
mp 530 8223 7593
mp 108 1473 8224
intro 8225
mp 108 1473 7707
intro 8227
mp 7581 8226 8228
intro 8229
dne 8230
intro 8231
gen 8232
gen 8233
gen 8234
mp 1061 8221 8235
intro 8236
= 4077 1022
imp 8238 89
all 8239
imp 8240 89
= 113 1021
imp 8242 89
all 8243
imp 8244 89
= 128 959
imp 8246 89
all 8247
imp 8248 89
= 2031 5
imp 8250 89
all 8251
imp 8252 89
imp 8253 779
imp 8249 8254
= 1240 17
imp 8256 89
all 8257
imp 8258 89
imp 108 1939
imp 8259 8260
all 8261
spec 125 17 1473
spec 8262 904 8263
spec 8255 905 8264
= 5065 904
spec 8243 227 1473
= 1 1021
refl 904
law 8269
subst 8268 904 5065 5078 8270
mp 8266 8267 8271
intro 8272
mp 8245 8265 8273
= 905 905
spec 8239 5 1473
mp 8275 8276 7627
intro 8277
mp 8241 8274 8278
subst 779 905 1 7750 8279
intro 8280
mp 530 8281 7593
mp 121 1473 8282
intro 8283
intro 7673
mp 7581 8284 8285
intro 8286
dne 8287
intro 8288
gen 8289
gen 8290
gen 8291
mp 1057 8237 8292
intro 8293
imp 1013 89
mp 1044 1473 1473
intro 8296
intro 8297
mp 1046 1473 8298
intro 8299
dne 8300
mp 1020 8301 1473
subst 7582 1 1022 8302 7596
mp 1037 1473 1473
intro 8304
intro 8305
mp 1039 1473 8306
intro 8307
dne 8308
mp 1020 8309 1473
subst 2848 1022 1 8303 8310
intro 8311
imp 2000 89
imp 8313 2030
spec 225 112 1473
spec 8314 17 8315
mp 8295 8316 1473
mp 1020 8312 8317
mp 104 1473 8318
intro 8319
mp 1042 1473 1473
intro 8321
intro 8322
mp 1046 1473 8323
intro 8324
dne 8325
mp 1013 8326 1473
subst 7582 1 1014 8327 7596
mp 1035 1473 1473
intro 8329
intro 8330
mp 1039 1473 8331
intro 8332
dne 8333
mp 1013 8334 1473
subst 2848 1014 1 8328 8335
mp 104 1473 8336
intro 8337
mp 8295 8320 8338
intro 8339
dne 8340
intro 8341
intro 8342
gen 8343
gen 8344
gen 8345
gen 8346
mp 1053 8294 8347
intro 8348
= 706 127
imp 8350 89
all 8351
imp 8352 89
spec 181 112 1473
imp 779 2000
imp 950 8355
spec 5334 17 5335
spec 8356 112 8357
mp 1013 8358 1473
mp 1020 8359 1473
mp 8353 8354 8360
intro 8361
dne 8362
intro 8363
mp 1016 1473 8364
= 1383 1
+ 233 995
+ 1081 5094
= 8368 960
subst 7024 112 5 1473 7026
subst 2938 5 112 8370 2940
= 7788 1
+ 17 5104
= 960 1
+ 127 958
+ 8375 112
= 8376 1
+ 17 911
+ 112 8378
+ 127 113
+ 112 128
= 8380 8381
spec 6266 17 6267
spec 8382 911 8383
+ 958 112
+ 127 8385
= 8386 128
+ 1 958
= 1796 8388
spec 15 911 1473
spec 8389 17 8390
refl 7603
law 8392
subst 8387 5055 8378 8391 8393
+ 8375 1
+ 127 1796
= 8395 8396
spec 6504 911 6505
spec 8397 17 8398
subst 8377 7603 8379 8394 8399
subst 8377 8379 8373 8384 8400
= 960 5094
spec 8389 112 8390
refl 1022
law 8404
subst 8402 1021 5104 8403 8405
subst 8374 7608 8373 8401 8406
subst 961 1022 8373 8407 8405
+ 958 1819
= 8409 1
+ 112 959
= 8411 113
refl 7642
law 8413
subst 8412 1021 5104 8403 8414
+ 958 113
+ 112 1796
= 8416 8417
+ 1245 8
+ 1245 1
+ 5 8420
= 8419 8421
all 8422
spec 34 911 1473
spec 8423 17 8424
spec 8418 112 8425
subst 8410 7642 8373 8415 8426
= 7788 1796
spec 6876 17 6877
refl 7778
law 8430
subst 8428 1062 1391 8429 8431
subst 8372 7934 8373 8427 8432
subst 8372 8373 1022 8408 8433
subst 8369 112 5 8371 8434
= 1383 228
= 1 1391
refl 995
law 8438
subst 8437 995 1 1473 8439
subst 8436 1 995 8440 5534
subst 8366 8367 1022 8435 8441
subst 5532 234 127 1473 5534
subst 1621 234 1022 8442 8443
intro 8444
mp 1024 8365 8445
intro 8446
intro 8447
= 1063 5727
imp 8449 89
all 8450
imp 8451 89
= 5131 135
imp 8453 89
all 8454
imp 8455 89
imp 8456 132
= 6502 18
imp 8458 89
all 8459
imp 8460 89
imp 8461 8259
all 8462
spec 166 17 1473
spec 8463 5 8464
spec 8457 5 8465
= 8 5727
imp 8467 89
all 8468
imp 8469 89
= 1420 17
imp 8471 89
all 8472
imp 8473 89
imp 108 2098
imp 8474 8475
+ 5 5
spec 8073 1 8074
spec 8476 8477 8478
= 18 1
spec 8078 1 8079
subst 8077 995 1 1473 7943
mp 8480 8481 8482
mp 1067 8479 8483
+ 5727 1
= 8485 5727
imp 8486 89
all 8487
imp 8488 89
= 25 5729
imp 8490 89
all 8491
imp 8492 89
+ 5729 1
= 8494 5
imp 8495 89
all 8496
imp 8497 89
imp 8498 108
imp 8493 8499
spec 125 1 1473
spec 124 8477 8501
spec 8500 8477 8502
+ 7610 1
+ 5727 227
= 8504 8505
imp 8506 89
all 8507
imp 8508 89
+ 5729 5
= 19 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 8493
spec 166 1 1473
spec 165 8477 8516
spec 8515 233 8517
= 1240 8505
imp 8519 89
all 8520
imp 8521 89
= 8504 519
imp 8523 89
all 8524
imp 8525 89
+ 8378 1
= 8527 659
imp 8528 89
all 8529
imp 8530 89
= 8527 5
imp 8532 89
all 8533
imp 8534 89
imp 1961 8535
imp 8531 8536
+ 8477 233
+ 112 958
+ 8539 1
= 8540 17
imp 8541 89
all 8542
imp 8543 89
= 8540 5
imp 8545 89
all 8546
imp 8547 89
imp 108 8548
imp 8544 8549
all 8550
+ 1 233
spec 125 8552 1473
spec 8551 127 8553
spec 8537 8538 8554
= 8552 127
= 7610 1
imp 8557 8535
spec 110 8552 1473
spec 8558 127 8559
= 228 5107
spec 15 233 1473
spec 8561 1 8562
subst 5532 234 8552 8563 5534
subst 8557 234 127 1473 8564
mp 8556 8560 8565
mp 8526 8555 8566
+ 8505 1
= 8568 8505
imp 8569 89
all 8570
imp 8571 89
+ 5729 911
= 1345 8573
imp 8574 89
all 8575
imp 8576 89
+ 8573 1
= 8578 5
imp 8579 89
all 8580
imp 8581 89
imp 8582 1961
imp 8577 8583
= 1483 17
imp 8585 89
all 8586
imp 8587 89
= 1483 5
imp 8589 89
all 8590
imp 8591 89
imp 108 8592
imp 8588 8593
all 8594
spec 125 127 1473
spec 8595 8538 8596
spec 8584 8538 8597
s 8505
= 946 8599
imp 8600 89
all 8601
imp 8602 89
= 1232 6
imp 8604 89
all 8605
imp 8606 89
imp 8607 1961
spec 268 127 1473
spec 8608 8538 8609
= 946 707
imp 8611 89
all 8612
imp 8613 89
= 1232 1231
imp 8615 89
all 8616
imp 8617 89
imp 2006 2006
imp 8618 8619
s 8538
= 1337 17
imp 8622 89
all 8623
imp 8624 89
= 1337 5
imp 8626 89
all 8627
imp 8628 89
imp 108 8629
imp 8625 8630
all 8631
spec 125 705 1473
spec 8632 705 8633
spec 8620 8621 8634
= 705 705
imp 6928 2006
spec 110 705 1473
spec 8637 705 8638
refl 705
law 8640
mp 8636 8639 8641
mp 8614 8635 8642
+ 254 1
= 8644 8599
imp 8645 89
all 8646
imp 8647 89
= 5312 5
imp 8649 89
all 8650
imp 8651 89
imp 8652 2006
imp 1379 8653
spec 8632 241 8633
spec 8654 8621 8655
mp 985 1473 1473
intro 8657
intro 8658
mp 987 1473 8659
intro 8660
dne 8661
mp 985 8656 8662
= 241 8621
= 254 1
imp 8665 8652
spec 110 241 1473
spec 8666 8621 8667
+ 5 233
+ 5 8669
+ 51 8670
= 1 8599
= 8599 1
+ 8670 51
+ 5356 51
= 8675 1
+ 51 8669
+ 5 8677
+ 17 287
+ 51 25
= 8679 8680
all 5111
spec 34 5 1473
spec 8682 51 8683
spec 8681 8669 8684
+ 8669 51
+ 5 8686
+ 17 5244
= 8688 25
= 5244 1
+ 51 233
+ 5 8691
spec 8681 233 8684
+ 233 51
+ 5 8694
= 5258 25
spec 8561 51 8562
refl 8695
law 8698
subst 8696 8694 8691 8697 8699
= 5103 5119
spec 8106 233 8107
spec 8701 51 8702
subst 8690 8695 8692 8700 8703
subst 8690 8692 8677 8693 8704
refl 8687
law 8706
subst 8689 8686 8677 8705 8707
+ 5356 1
+ 17 5103
= 8709 8710
spec 8106 8669 8107
spec 8711 51 8712
subst 8676 8687 8678 8708 8713
subst 8676 8678 8671 8685 8714
s 8670
= 1 8675
+ 8670 0
s 8718
+ 5356 0
s 8720
= 8721 193
add0 8670
law 8723
refl 8719
law 8725
subst 8722 8718 8670 8724 8726
addS 8670 0
law 8728
subst 8676 8719 8716 8727 8729
refl 8674
law 8731
subst 8717 8674 8716 8730 8732
= 8599 193
+ 17 25
= 8485 8735
spec 8106 5 8107
spec 8736 233 8737
refl 8621
law 8739
subst 8734 8538 8670 8738 8740
subst 8673 8716 8674 8733 8741
subst 8673 8674 8671 8715 8742
subst 8672 8621 8671 8743 8740
* 4199 4199
= 5404 1
+ 4199 8669
= 7838 8680
spec 4203 5 4204
spec 8748 8669 8749
* 51 4199
* 5 4199
+ 8751 8752
= 5409 1
+ 4199 8752
= 5414 7838
= 5408 1
* 5 51
+ 8758 233
= 5419 5107
spec 53 5 1473
refl 8759
law 8762
subst 8760 8758 5 8761 8763
* 17 287
+ 5418 70
= 8765 8766
* 112 8
+ 148 418
= 8768 8769
all 8770
spec 74 5 1473
spec 8771 51 8772
spec 8767 5 8773
subst 8757 8759 8669 8764 8774
refl 8755
law 8776
subst 8756 8752 8669 8775 8777
+ 1 5408
= 5409 8779
= 5407 1
+ 288 5469
= 5447 1
+ 51 5469
= 5451 287
spec 56 5 1473
refl 8784
law 8787
subst 8785 5469 5 8786 8788
+ 1 5446
= 5447 8790
refl 8782
law 8792
subst 8791 288 51 5460 8793
subst 8783 8784 4199 8789 8794
spec 5467 5 5474
subst 8781 8782 4199 8795 8796
refl 8753
law 8798
subst 8780 8751 4199 8797 8799
subst 8754 8755 8747 8778 8800
* 5360 1
+ 55 70
= 8802 8803
spec 5487 5 5488
spec 8804 4199 8805
subst 8746 8753 8747 8801 8806
subst 8746 8747 8671 8750 8807
* 4199 6
= 5493 8802
= 168 1
+ 5 51
= 25 42
spec 15 5 1473
spec 8813 51 8814
= 1 5376
= 5376 1
+ 5 0
s 8818
= 5382 193
add0 5
law 8821
refl 8819
law 8823
subst 8820 8818 5 8822 8824
addS 5 0
law 8826
subst 8817 8819 6 8825 8827
refl 8812
law 8829
subst 8816 8812 6 8828 8830
subst 8811 8812 4199 8815 8831
refl 8809
law 8833
subst 8810 6 4199 8832 8834
* 1 168
= 254 8836
refl 241
law 8838
subst 8837 6 4199 8832 8839
subst 8665 8809 8745 8835 8840
subst 8665 8745 8671 8808 8841
subst 8665 8671 8621 8744 8842
mp 8664 8668 8843
mp 8648 8663 8844
mp 8603 8643 8845
mp 8603 8610 8846
mp 8522 8598 8847
= 8538 8538
= 8505 1
imp 8850 8582
spec 110 8538 1473
spec 8851 8538 8852
refl 8538
law 8854
mp 8849 8853 8855
mp 8572 8848 8856
mp 8522 8567 8857
mp 8509 8518 8858
mp 8470 8503 8859
= 8477 8477
= 5727 1
imp 8862 8498
spec 110 8477 1473
spec 8863 8477 8864
refl 8477
law 8866
mp 8861 8865 8867
mp 8489 8860 8868
mp 8470 8484 8869
mp 8452 8466 8870
subst 779 5 112 8370 8871
mp 1020 8448 8872
intro 8873
mp 996 1473 1473
intro 8875
intro 8876
mp 998 1473 8877
intro 8878
dne 8879
mp 996 8874 8880
intro 8881
mp 967 1473 1473
intro 8883
intro 8884
mp 998 1473 8885
intro 8886
dne 8887
mp 967 8882 8888
intro 8889
mp 108 1473 1473
mp 999 8890 8891
intro 8892
mp 108 8893 4996
mp 1027 1473 8894
intro 8895
= 1082 951
subst 7032 17 5 1473 7034
subst 2938 5 17 8898 2940
= 912 951
subst 7024 112 1 1473 7026
subst 7582 1 112 8901 7596
refl 1014
law 8903
subst 8900 112 1 8902 8904
subst 8897 17 5 8899 8905
subst 1621 234 1014 8906 8443
intro 8907
mp 1016 1473 8908
mp 1024 8909 8364
intro 8910
intro 8911
subst 391 1 112 8901 1473
subst 2000 5 17 8898 8913
mp 1013 8912 8914
intro 8915
mp 37 1473 1473
intro 8917
intro 8918
mp 992 1473 8919
intro 8920
dne 8921
mp 37 8916 8922
intro 8923
mp 990 1473 1473
intro 8925
intro 8926
mp 992 1473 8927
intro 8928
dne 8929
mp 990 8924 8930
intro 8931
mp 219 1473 1473
mp 993 8932 8933
mp 1027 1473 8934
intro 8935
mp 4994 8896 8936
intro 8937
dne 8938
intro 8939
mp 1000 1473 1473
intro 8941
intro 8942
mp 1002 1473 8943
intro 8944
dne 8945
mp 1000 8940 8946
intro 8947
mp 994 1473 1473
intro 8949
intro 8950
mp 1002 1473 8951
intro 8952
dne 8953
mp 994 8948 8954
intro 8955
mp 1003 1473 1473
intro 8957
intro 8958
mp 1005 1473 8959
intro 8960
dne 8961
mp 1003 8956 8962
intro 8963
mp 989 1473 1473
intro 8965
intro 8966
mp 1005 1473 8967
intro 8968
dne 8969
mp 989 8964 8970
intro 8971
mp 1006 1473 1473
intro 8973
intro 8974
mp 1008 1473 8975
intro 8976
dne 8977
mp 1006 8972 8978
intro 8979
mp 988 1473 1473
intro 8981
intro 8982
mp 1008 1473 8983
intro 8984
dne 8985
mp 988 8980 8986
intro 8987
mp 1009 8988 1473
intro 8989
gen 8990
gen 8991
gen 8992
gen 8993
gen 8994
mp 1033 8349 8995
intro 8996
imp 950 89
mp 966 1473 1473
= 960 2074
= 5724 42
imp 9001 966
= 5667 13
imp 9003 1545
all 9004
spec 46 112 1473
spec 9005 5 9006
spec 9002 959 9007
= 1247 1
+ 1246 17
= 7881 9010
refl 127
law 9012
subst 1406 127 17 1473 9013
subst 7032 17 127 9014 7034
refl 2074
law 9016
subst 9011 127 17 9015 9017
subst 104 905 2074 9018 7749
mp 962 1473 1473
intro 9020
intro 9021
mp 964 1473 9022
intro 9023
dne 9024
mp 957 9025 1473
subst 7582 1 960 9026 7596
subst 9009 1 2074 9019 9027
mp 9000 9008 9028
mp 967 8999 9029
intro 9030
intro 9031
= 8420 5
imp 9033 89
all 9034
imp 9035 89
* 707 707
= 7 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9036 9042
imp 9043 89
+ 1350 1
= 9045 17
imp 9046 89
all 9047
imp 9048 89
* 1231 1231
= 169 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9049 9055
imp 9056 89
imp 321 1621
imp 9057 9058
spec 265 1 1473
spec 264 127 9060
spec 9059 17 9061
= 9045 5
imp 9063 89
all 9064
imp 9065 89
= 7 9050
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9066 9071
imp 9072 89
imp 1244 9073
imp 1508 9074
+ 233 659
= 1 9076
imp 8625 9077
= 25 666
imp 9079 89
all 9080
imp 9081 89
+ 1351 5
= 1 9083
imp 9082 9084
imp 9085 89
imp 9078 9086
imp 9087 89
+ 1488 1
= 9089 5
imp 9090 89
all 9091
imp 9092 89
* 1336 1336
= 7 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9093 9099
imp 9100 89
imp 9082 9101
imp 9088 9102
all 9103
spec 928 127 1473
spec 9104 112 9105
spec 9075 1 9106
mp 965 9107 1473
mp 957 9108 1473
mp 9044 9062 9109
= 1796 5
imp 9111 89
all 9112
imp 9113 89
= 7 1801
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9114 9119
imp 9120 89
imp 1020 9121
imp 1047 9122
imp 2073 9044
imp 2079 9124
all 9125
spec 928 17 1473
spec 9126 5 9127
spec 9123 1 9128
mp 910 9129 1473
mp 530 9130 1473
mp 924 9110 9131
mp 966 9032 9132
intro 9133
mp 530 9134 7593
mp 970 1473 9135
intro 9136
= 17 1419
subst 7032 17 1419 1473 7034
= 1419 1419
= 1240 1977
imp 9141 89
spec 9142 112 1473
refl 1419
law 9144
mp 9140 9143 9145
intro 9146
subst 1961 1419 17 9139 9147
subst 518 127 5 1473 9148
mp 530 8017 9149
mp 5034 5035 9150
intro 9151
dne 9152
intro 9153
+ 958 17
= 9155 7788
+ 1 1977
= 5094 9157
= 112 1977
imp 9158 9159
= 5724 13
imp 9161 1385
all 9162
spec 46 17 1473
spec 9163 1419 9164
spec 9160 958 9165
+ 1245 112
= 9167 1
+ 112 8375
+ 1245 1977
= 1 9170
= 9170 1
+ 1245 6759
= 9173 1
+ 127 1246
= 9175 128
+ 1 1245
= 8420 9177
spec 15 958 1473
spec 9178 127 9179
refl 8411
law 9181
subst 9176 959 8375 9180 9182
+ 1245 128
+ 127 8420
= 9184 9185
+ 1350 8
+ 5 9045
= 9187 9188
all 9189
spec 34 958 1473
spec 9190 112 9191
spec 9186 127 9192
subst 9174 8411 9169 9183 9193
= 9170 8420
refl 7788
law 9196
subst 9195 1419 1819 5670 9197
subst 9172 8409 9169 9194 9198
subst 9171 7788 9169 9199 9197
+ 519 1245
+ 9201 127
= 9202 1
+ 127 8539
spec 5639 958 5645
+ 1245 127
+ 519 9206
= 9207 1240
spec 9178 112 9179
refl 8386
law 9210
subst 9208 8385 8539 9209 9211
+ 9201 1
+ 519 8420
= 9213 9214
spec 5680 958 5681
spec 9215 112 9216
subst 9203 8386 9204 9212 9217
subst 9203 9204 9169 9205 9218
= 1247 5724
refl 960
law 9221
subst 9220 959 8375 9180 9222
subst 9009 8376 9169 9219 9223
subst 9009 9169 7788 9200 9224
subst 104 960 7788 9225 9026
subst 8033 1 7788 9226 7663
= 4074 1014
subst 1406 127 5 1473 9013
subst 9228 5 127 9229 7703
subst 9168 901 7788 9227 9230
mp 9156 9166 9231
mp 9138 9154 9232
intro 9233
spec 9059 5 9061
mp 9044 9235 9109
imp 1013 924
imp 1047 9237
imp 2066 940
imp 2079 9239
all 9240
spec 944 17 1473
spec 9241 5 9242
spec 9238 1 9243
mp 910 9244 1473
mp 354 9245 1473
mp 940 9236 9246
mp 1385 9234 9247
mp 970 1473 9248
intro 9249
mp 7581 9137 9250
intro 9251
dne 9252
intro 9253
imp 2006 89
= 8 659
imp 9256 89
all 9257
imp 9258 89
imp 9255 9259
spec 225 127 1473
spec 9260 112 9261
mp 8998 9262 1473
mp 957 9254 9263
mp 970 1473 9264
intro 9265
= 127 135
= 946 519
imp 9268 89
all 9269
imp 9270 89
spec 181 127 1473
imp 1939 2006
imp 1236 9273
spec 8632 112 8633
spec 9274 127 9275
mp 950 9276 1473
subst 1406 127 135 1473 9013
= 135 135
= 128 133
imp 9280 89
spec 9281 5 1473
refl 135
law 9283
mp 9279 9282 9284
intro 9285
subst 1939 135 127 9278 9286
mp 957 9277 9287
mp 9271 9272 9288
intro 9289
dne 9290
intro 9291
= 951 5053
+ 1 133
= 5667 9294
= 519 133
imp 9295 9296
+ 1 659
= 9298 13
imp 9299 1665
all 9300
spec 46 127 1473
spec 9301 135 9302
spec 9297 911 9303
= 1237 1
+ 958 133
= 7881 9306
subst 7024 112 17 1473 7026
subst 7032 17 112 9308 7034
+ 959 17
= 9310 1
= 1 9306
= 9306 1
+ 958 5784
= 9314 1
= 5187 25
refl 5073
law 9317
subst 9316 1021 5104 8403 9318
+ 958 25
+ 17 1796
= 9320 9321
spec 8423 5 8424
spec 9322 112 9323
subst 9315 5073 5234 9319 9324
= 9306 1796
spec 6876 5 6877
refl 5053
law 9328
subst 9326 135 5069 9327 9329
subst 9313 5070 5234 9325 9330
subst 9312 5053 5234 9331 9329
+ 8375 17
= 9333 1
+ 5 911
+ 112 9335
+ 127 25
+ 17 128
= 9337 9338
spec 6266 5 6267
spec 9339 911 9340
+ 127 9155
= 9342 128
spec 8389 5 8390
refl 5121
law 9345
subst 9343 5120 9335 9344 9346
spec 8397 5 8398
subst 9334 5121 9336 9347 9348
subst 9334 9336 5234 9341 9349
= 9310 42
refl 5049
law 9352
subst 9351 1021 5104 8403 9353
subst 9311 5105 5234 9350 9354
subst 9311 5234 5053 9332 9355
subst 9307 112 17 9309 9356
subst 104 905 5053 9357 7749
mp 953 1473 1473
intro 9359
intro 9360
mp 964 1473 9361
intro 9362
dne 9363
mp 950 9364 1473
subst 7582 1 951 9365 7596
subst 9305 1 5053 9358 9366
mp 9293 9304 9367
mp 9267 9292 9368
intro 9369
= 8420 17
imp 9371 89
all 9372
imp 9373 89
= 169 9037
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9374 9379
imp 9380 89
imp 321 1583
imp 9381 9382
spec 264 112 9060
spec 9383 17 9384
imp 1236 9044
imp 1508 9386
imp 8625 940
imp 9088 9388
all 9389
spec 944 127 1473
spec 9390 112 9391
spec 9387 1 9392
mp 965 9393 1473
mp 950 9394 1473
mp 9121 9385 9395
mp 924 9396 9131
mp 1386 9370 9397
intro 9398
mp 530 9399 7593
mp 970 1473 9400
intro 9401
= 951 5055
= 5667 5094
imp 9404 1818
spec 9301 17 9302
spec 9405 911 9406
= 4074 8385
refl 5055
law 9409
subst 9408 112 5 8371 9410
subst 104 901 5055 9411 7662
subst 9305 1 5055 9412 9366
mp 9403 9407 9413
mp 966 1473 9414
mp 967 9415 1473
intro 9416
intro 9417
spec 9383 5 9384
mp 9121 9419 9395
mp 940 9420 9246
mp 967 9418 9421
mp 970 1473 9422
intro 9423
mp 7581 9402 9424
intro 9425
dne 9426
mp 970 1473 9427
intro 9428
mp 8998 9266 9429
intro 9430
dne 9431
intro 9432
intro 9433
gen 9434
gen 9435
gen 9436
gen 9437
gen 9438
mp 977 8997 9439
intro 9440
subst 916 901 1 7663 7705
mp 933 1473 9442
+ 227 5727
s 9444
+ 9445 1
= 9446 254
imp 9447 89
all 9448
imp 9449 89
s 1014
+ 9451 1
= 9452 9445
imp 9453 89
all 9454
imp 9455 89
s 951
+ 9457 1
+ 911 5729
s 9459
= 9458 9460
imp 9461 89
all 9462
imp 9463 89
+ 9460 1
= 9465 5
imp 9466 89
all 9467
imp 9468 89
= 9458 5
imp 9470 89
all 9471
imp 9472 89
imp 9469 9473
imp 9464 9474
s 1237
+ 9476 1
= 9477 17
imp 9478 89
all 9479
imp 9480 89
= 9477 5
imp 9482 89
all 9483
imp 9484 89
imp 108 9485
imp 9481 9486
all 9487
+ 233 8477
s 9489
s 901
spec 125 9491 1473
spec 9488 9490 9492
spec 9475 241 9493
= 7963 9444
imp 9495 89
all 9496
imp 9497 89
= 9458 6
imp 9499 89
all 9500
imp 9501 89
imp 7976 9502
spec 175 901 1473
spec 9503 9489 9504
= 113 5727
imp 9506 89
all 9507
imp 9508 89
= 228 227
imp 9510 89
all 9511
imp 9512 89
= 912 911
imp 9514 89
all 9515
imp 9516 89
= 7972 5120
imp 9518 89
all 9519
imp 9520 89
imp 779 9521
imp 9517 9522
= 1796 958
imp 9524 89
all 9525
imp 9526 89
+ 9155 1
= 9528 7827
imp 9529 89
all 9530
imp 9531 89
imp 108 9532
imp 9527 9533
all 9534
= 8420 112
imp 9536 89
all 9537
imp 9538 89
+ 1245 17
+ 9540 1
= 9541 135
imp 9542 89
all 9543
imp 9544 89
imp 108 9545
imp 9539 9546
all 9547
all 9548
spec 144 233 1473
spec 9549 233 9550
spec 9535 17 9551
spec 9523 8477 9552
spec 92 233 1473
mp 9513 9553 9554
= 25 5727
imp 9556 89
all 9557
imp 9558 89
imp 121 779
imp 132 9560
spec 8262 5 8263
spec 9561 8477 9562
= 113 239
imp 9564 89
all 9565
imp 9566 89
= 128 705
imp 9568 89
all 9569
imp 9570 89
imp 2244 779
imp 9571 9572
spec 8262 168 8263
spec 9573 5 9574
spec 102 17 1473
mp 9567 9575 9576
mp 354 9577 1473
mp 117 9563 9578
spec 9557 5 1473
mp 8861 9580 8867
intro 9581
mp 9559 9579 9582
mp 9509 9555 9583
mp 9498 9505 9584
mp 9456 9494 9585
= 8644 254
imp 9587 89
all 9588
imp 9589 89
= 9465 917
imp 9591 89
all 9592
imp 9593 89
imp 8652 9469
imp 9594 9595
+ 958 5605
s 9597
+ 9598 1
= 9599 17
imp 9600 89
all 9601
imp 9602 89
= 9599 5
imp 9604 89
all 9605
imp 9606 89
imp 108 9607
imp 9603 9608
all 9609
spec 125 9490 1473
spec 9610 241 9611
spec 9596 241 9612
= 9490 241
= 9445 1
imp 9615 9469
spec 110 9490 1473
spec 9616 241 9617
= 1 254
subst 9619 241 8671 8842 8839
= 9445 193
= 9444 1
+ 5 1085
+ 17 904
= 9624 25
spec 8561 5 8562
refl 9623
law 9627
subst 9625 1085 8669 9626 9628
= 5052 5119
all 5084
spec 34 233 1473
spec 9631 5 9632
spec 9630 5 9633
subst 9622 9623 8670 9629 9634
refl 9490
law 9636
subst 9621 9489 8670 9635 9637
subst 9615 8716 8674 8733 9638
subst 9615 8674 8671 8715 9639
subst 9615 8671 241 9620 9640
mp 9614 9618 9641
mp 9450 9613 9642
= 5312 917
imp 9644 89
all 9645
imp 9646 89
imp 8652 8652
imp 9647 9648
= 5325 17
imp 9650 89
all 9651
imp 9652 89
imp 108 5329
imp 9653 9654
all 9655
spec 125 241 1473
spec 9656 241 9657
spec 9649 241 9658
spec 92 241 1473
mp 9590 9659 9660
= 241 241
spec 8666 241 8667
mp 9662 9663 8839
mp 9590 9661 9664
mp 9590 9643 9665
mp 9450 9586 9666
subst 921 901 1 7663 9667
mp 937 9443 9668
intro 9669
intro 9670
intro 9671
gen 9672
gen 9673
gen 9674
mp 945 9441 9675
intro 9676
= 912 1021
imp 9678 89
all 9679
imp 9680 89
= 1796 959
imp 9682 89
all 9683
imp 9684 89
imp 8253 9114
imp 9685 9686
imp 108 9036
imp 9374 9688
all 9689
spec 125 227 1473
spec 9690 904 9691
spec 9687 905 9692
= 904 904
spec 9679 17 1473
mp 9694 9695 8270
intro 9696
mp 9681 9693 9697
mp 8241 9698 8278
subst 9114 905 1 7750 9699
mp 916 1473 9700
s 1022
+ 9702 1
= 9703 9460
imp 9704 89
all 9705
imp 9706 89
s 960
+ 9708 1
= 9709 9598
imp 9710 89
all 9711
imp 9712 89
= 9709 5
imp 9714 89
all 9715
imp 9716 89
imp 9607 9717
imp 9713 9718
s 1247
+ 9720 1
= 9721 17
imp 9722 89
all 9723
imp 9724 89
= 9721 5
imp 9726 89
all 9727
imp 9728 89
imp 108 9729
imp 9725 9730
all 9731
s 905
spec 125 9733 1473
spec 9732 9445 9734
spec 9719 254 9735
+ 1022 1
= 9737 9459
imp 9738 89
all 9739
imp 9740 89
+ 960 1
= 9742 5
imp 9743 89
all 9744
imp 9745 89
= 9709 6
imp 9747 89
all 9748
imp 9749 89
imp 9746 9750
spec 175 905 1473
spec 9751 9444 9752
= 9737 1022
imp 9754 89
all 9755
imp 9756 89
= 9742 960
imp 9758 89
all 9759
imp 9760 89
imp 9746 9746
imp 9761 9762
+ 1247 1
= 9764 17
imp 9765 89
all 9766
imp 9767 89
= 9764 5
imp 9769 89
all 9770
imp 9771 89
imp 108 9772
imp 9768 9773
all 9774
spec 125 905 1473
spec 9775 905 9776
spec 9763 9444 9777
imp 7606 9746
spec 110 905 1473
spec 9779 905 9780
mp 8275 9781 7627
mp 9757 9778 9782
+ 1021 112
+ 9784 1
= 9785 9459
imp 9786 89
all 9787
imp 9788 89
= 9737 9784
imp 9790 89
all 9791
imp 9792 89
+ 959 127
= 9742 9794
imp 9795 89
all 9796
imp 9797 89
+ 9794 1
= 9799 5
imp 9800 89
all 9801
imp 9802 89
imp 9803 9746
imp 9798 9804
+ 904 17
spec 9775 9806 9776
spec 9805 9444 9807
= 4077 1021
imp 9809 89
all 9810
imp 9811 89
= 2031 959
imp 9813 89
all 9814
imp 9815 89
= 9742 2074
imp 9817 89
all 9818
imp 9819 89
imp 121 9820
imp 9816 9821
+ 1246 1
= 9823 1246
imp 9824 89
all 9825
imp 9826 89
+ 9010 1
= 9828 1952
imp 9829 89
all 9830
imp 9831 89
imp 108 9832
imp 9827 9833
all 9834
+ 1351 1
= 9836 112
imp 9837 89
all 9838
imp 9839 89
+ 1689 1
= 9841 135
imp 9842 89
all 9843
imp 9844 89
imp 108 9845
imp 9840 9846
all 9847
all 9848
spec 144 904 1473
spec 9849 904 9850
spec 9835 5 9851
spec 9822 17 9852
spec 92 904 1473
mp 9812 9853 9854
mp 530 9855 1473
mp 9793 9808 9856
= 9806 9444
= 9784 1
imp 9859 9803
spec 110 9806 1473
spec 9860 9444 9861
= 1 9459
= 9459 1
+ 112 1021
= 9865 113
refl 9624
law 9867
subst 9866 904 5065 5078 9868
+ 911 113
= 9870 5128
spec 5088 17 5089
spec 9871 17 9872
subst 9864 9624 5356 9869 9873
refl 9444
law 9875
subst 9863 9444 5356 9874 9876
+ 5065 17
+ 5104 112
= 9879 1
spec 5129 17 5135
subst 9880 9624 5356 9869 9881
= 9784 5094
refl 9806
law 9884
subst 9883 904 5065 5078 9885
subst 9859 9878 5356 9882 9886
subst 9859 5356 9444 9877 9887
mp 9858 9862 9888
mp 9789 9857 9889
mp 9741 9783 9890
mp 9741 9753 9891
mp 9707 9736 9892
= 9599 1801
imp 9894 89
all 9895
imp 9896 89
imp 5329 9607
imp 9897 9898
+ 1245 5616
s 9900
+ 9901 1
= 9902 17
imp 9903 89
all 9904
imp 9905 89
= 9902 5
imp 9907 89
all 9908
imp 9909 89
imp 108 9910
imp 9906 9911
all 9912
spec 125 9445 1473
spec 9913 254 9914
spec 9899 254 9915
= 9445 254
= 9460 1
imp 9918 9607
spec 110 9445 1473
spec 9919 254 9920
= 1 917
subst 9922 254 5357 5505 5502
+ 112 5104
+ 9924 51
= 9925 1
+ 17 5237
spec 5254 5065 5255
+ 112 5246
= 9929 113
refl 8688
law 9931
subst 9930 5244 5237 5268 9932
+ 9924 1
+ 112 5127
= 9934 9935
spec 5133 5065 5134
spec 9936 51 9937
subst 9926 8688 9927 9933 9938
subst 9926 9927 5357 9928 9939
s 5356
= 1 9925
+ 9924 0
s 9943
= 9944 193
add0 5356
law 9946
refl 8721
law 9948
subst 9945 8720 5356 9947 9949
addS 5356 0
law 9951
subst 9926 8721 9941 9950 9952
refl 8675
law 9954
subst 9942 8675 9941 9953 9955
= 9460 193
refl 9445
law 9958
subst 9957 9444 5356 9874 9959
subst 9918 9941 8675 9956 9960
subst 9918 8675 5357 9940 9961
subst 9918 5357 254 9923 9962
mp 9917 9921 9963
mp 9594 9916 9964
= 5325 1801
imp 9966 89
all 9967
imp 9968 89
imp 5329 5329
imp 9969 9970
+ 9037 1
= 9972 17
imp 9973 89
all 9974
imp 9975 89
= 9972 5
imp 9977 89
all 9978
imp 9979 89
imp 108 9980
imp 9976 9981
all 9982
spec 125 254 1473
spec 9983 254 9984
spec 9971 254 9985
spec 92 254 1473
mp 9647 9986 9987
= 254 254
spec 5353 254 5354
mp 9989 9990 5502
mp 9647 9988 9991
mp 9647 9965 9992
mp 9594 9893 9993
subst 9118 905 1 7750 9994
mp 921 9701 9995
intro 9996
intro 9997
intro 9998
gen 9999
gen 10000
gen 10001
mp 929 9677 10002
intro 10003
imp 2570 89
all 10005
imp 875 89
all 10007
imp 10008 89
= 1889 476
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 465 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
all 10019
spec 493 659 1473
spec 10020 519 10021
spec 10009 5 10022
= 169 2557
imp 10024 89
all 10025
imp 10026 89
+ 2562 17
= 833 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10027 10033
imp 10034 89
* 705 833
s 10036
= 7 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 5
= 866 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
= 169 535
imp 10051 89
all 10052
imp 10053 89
* 1 535
+ 10055 17
= 659 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10054 10061
imp 10062 89
= 7 535
imp 10064 89
all 10065
imp 10066 89
+ 10055 5
= 659 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10067 10073
imp 10074 89
* 705 659
s 10076
= 169 10077
imp 10078 89
all 10079
imp 10080 89
* 1 10077
+ 10082 17
= 666 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10081 10088
imp 10089 89
= 7 10077
imp 10091 89
all 10092
imp 10093 89
+ 10082 5
= 666 10095
imp 10096 89
all 10097
imp 10098 89
imp 10099 89
imp 10094 10100
imp 10101 89
imp 10102 104
imp 10090 10103
* 707 666
s 10105
= 169 10106
imp 10107 89
all 10108
imp 10109 89
* 1 10106
+ 10111 17
= 833 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 10110 10117
imp 10118 89
= 7 10106
imp 10120 89
all 10121
imp 10122 89
+ 10111 5
= 833 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10123 10129
imp 10130 89
imp 10131 104
imp 10119 10132
all 10133
* 239 833
s 10135
= 169 10136
imp 10137 89
all 10138
imp 10139 89
* 1 10136
+ 10141 17
= 866 10142
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 10140 10147
imp 10148 89
= 7 10136
imp 10150 89
all 10151
imp 10152 89
+ 10141 5
= 866 10154
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 10153 10159
imp 10160 89
imp 10161 104
imp 10149 10162
all 10163
all 10164
= 1889 609
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 607 10170
imp 10171 89
= 1889 761
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 760 10177
imp 10178 89
imp 10179 104
imp 10172 10180
all 10181
all 10182
all 10183
spec 774 519 1473
spec 10184 127 10185
spec 10165 17 10186
spec 10134 1 10187
spec 10104 5 10188
= 240 127
imp 10190 89
all 10191
imp 10192 89
imp 10050 10102
imp 1430 10194
imp 2678 842
imp 826 10196
all 10197
spec 10198 17 1473
spec 10195 1 10199
mp 10193 10200 1473
mp 2570 10201 1473
mp 10075 10189 10202
mp 10063 10203 1473
subst 10050 1 5 10204 1473
mp 10035 1473 10205
intro 10206
gen 10207
mp 10006 10023 10208
intro 10209
dne 10210
intro 10211
intro 10212
intro 10213
gen 10214
gen 10215
gen 10216
gen 10217
gen 10218
gen 10219
gen 10220
mp 900 10004 10221
intro 10222
imp 518 445
imp 362 10224
all 10225
imp 2105 89
imp 10226 10227
imp 10228 89
imp 10229 89
imp 362 10230
imp 10231 89
imp 10232 89
all 10233
+ 659 112
+ 10235 1
= 10236 5
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 448 10241
imp 10242 89
imp 10243 89
imp 362 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
spec 458 113 1473
spec 10249 5 10250
* 707 5
s 10252
= 706 10253
imp 10254 89
all 10255
imp 10256 89
* 1 10253
+ 10258 127
= 17 10259
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
imp 10257 10264
imp 10265 89
= 169 666
imp 10267 89
all 10268
imp 10269 89
imp 10270 2468
all 10271
all 10272
imp 10273 89
imp 10266 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 842 794
imp 826 10283
all 10284
all 10285
imp 10286 89
all 10287
imp 2030 445
imp 362 10289
all 10290
imp 875 794
imp 10270 10292
all 10293
all 10294
imp 10295 89
all 10296
imp 10297 89
imp 1961 10298
imp 10291 10299
imp 362 10300
imp 2678 794
imp 658 10302
all 10303
all 10304
imp 10305 89
all 10306
imp 10307 89
imp 8592 10308
imp 448 10309
imp 362 10310
all 10311
= 3937 5
imp 10313 89
all 10314
imp 10315 89
= 2324 668
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 665 10321
imp 10322 89
imp 10323 794
imp 658 10324
all 10325
all 10326
imp 10327 89
all 10328
imp 10329 89
imp 10316 10330
imp 448 10331
imp 362 10332
all 10333
all 10334
spec 807 127 1473
spec 10335 112 10336
spec 10312 17 10337
spec 10301 1 10338
mp 362 10339 1473
mp 10226 10340 1473
= 1240 2100
imp 10342 89
all 10343
imp 10344 89
= 1345 10235
imp 10346 89
all 10347
imp 10348 89
imp 10240 1961
imp 10349 10350
spec 8595 5130 8596
spec 10351 1 10352
= 5130 5130
spec 10343 5 1473
refl 5130
law 10356
mp 10354 10355 10357
intro 10358
mp 10345 10353 10359
mp 2105 10360 1473
mp 1939 10341 10361
= 946 2411
imp 10363 89
all 10364
imp 10365 89
+ 2416 519
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10366 10372
imp 10373 89
imp 2678 483
imp 2428 10375
all 10376
all 10377
imp 10378 89
imp 10374 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
* 707 112
s 10388
= 706 10389
imp 10390 89
all 10391
imp 10392 89
* 1 10389
+ 10394 127
= 5 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10393 10400
imp 10401 89
= 127 2652
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 2650 10407
imp 10408 89
= 112 2652
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 2650 10414
imp 10415 89
imp 10409 10416
imp 10270 10417
all 10418
all 10419
imp 10420 89
imp 10402 10421
imp 10422 89
imp 10423 89
all 10424
imp 2030 567
imp 362 10426
all 10427
imp 9259 644
imp 362 10429
all 10430
* 1231 127
s 10432
= 169 10433
imp 10434 89
all 10435
imp 10436 89
* 1 10433
+ 10438 17
= 5 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10437 10444
imp 10445 89
= 519 668
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
imp 665 10451
imp 10452 89
imp 10453 682
imp 2428 10454
all 10455
all 10456
imp 10457 89
imp 10446 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 441 10463
imp 10431 10464
imp 640 10465
imp 441 523
imp 362 10467
all 10468
= 5 10056
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10054 10474
imp 10475 89
= 659 835
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
imp 832 10481
imp 10482 89
= 112 835
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 832 10488
imp 10489 89
imp 10483 10490
imp 658 10491
all 10492
all 10493
imp 10494 89
imp 10476 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 518 10500
imp 10469 10501
imp 514 10502
all 10503
spec 698 1 1473
spec 697 5 10505
spec 10504 112 10506
spec 10466 17 10507
mp 409 10508 1473
mp 10428 10509 1473
= 10236 17
imp 10511 89
all 10512
imp 10513 89
= 113 10235
imp 10515 89
all 10516
imp 10517 89
+ 666 127
= 128 10519
imp 10520 89
all 10521
imp 10522 89
+ 10519 1
= 10524 5
imp 10525 89
all 10526
imp 10527 89
imp 10528 779
imp 10523 10529
spec 8262 2100 8263
spec 10530 5 10531
+ 17 519
= 10533 2100
spec 10516 519 1473
spec 5095 519 5096
mp 10534 10535 10536
intro 10537
mp 10518 10532 10538
mp 10514 10539 1473
mp 117 10510 10540
= 1232 2442
imp 10542 89
all 10543
imp 10544 89
+ 2447 659
= 17 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
imp 2705 483
imp 1260 10554
all 10555
all 10556
imp 10557 89
imp 10553 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
spec 10564 1 1473
imp 875 10416
imp 10270 10568
all 10569
all 10570
imp 10571 89
imp 10402 10572
imp 10573 89
spec 10382 17 1473
mp 10402 1473 1473
= 240 833
imp 10577 89
all 10578
imp 10579 89
= 519 3116
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 3115 10585
imp 10586 89
= 127 3116
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 3115 10592
imp 10593 89
imp 10587 10594
imp 10580 10595
= 519 835
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 832 10601
imp 10602 89
imp 10483 10603
imp 1260 10604
all 10605
spec 10606 5 1473
spec 10596 1 10607
mp 10270 10608 1473
* 239 866
s 10610
= 7 10611
imp 10612 89
all 10613
imp 10614 89
* 1 10611
+ 10616 5
= 1889 10617
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 10615 10622
imp 10623 89
imp 10624 10587
imp 10580 10625
imp 2705 10483
imp 1260 10627
all 10628
spec 10629 5 1473
spec 10626 1 10630
mp 10270 10631 1473
mp 875 10632 1473
mp 10409 10609 10633
intro 10634
intro 10635
gen 10636
gen 10637
mp 10571 10576 10638
intro 10639
mp 10574 10575 10640
intro 10641
mp 10384 10567 10642
intro 10643
intro 10644
mp 10420 1473 1473
intro 10646
intro 10647
mp 10422 1473 10648
intro 10649
dne 10650
mp 10420 10645 10651
intro 10652
intro 10576
intro 10654
mp 10422 1473 10655
intro 10656
dne 10657
mp 10402 10653 10658
intro 10659
mp 10423 10660 1473
mp 10566 1473 10661
intro 10662
gen 10663
mp 10425 10541 10664
intro 10665
dne 10666
mp 10387 1473 10667
intro 10668
gen 10669
mp 10288 10362 10670
intro 10671
dne 10672
intro 10673
mp 2105 1473 1473
intro 10675
intro 10676
mp 10228 1473 10677
intro 10678
dne 10679
mp 2105 10674 10680
intro 10681
mp 10226 1473 1473
intro 10683
intro 10684
mp 10228 1473 10685
intro 10686
dne 10687
mp 10226 10682 10688
intro 10689
mp 10229 1473 1473
intro 10691
intro 10692
mp 10231 1473 10693
intro 10694
dne 10695
mp 10229 10690 10696
intro 10697
mp 362 1473 1473
intro 10699
intro 10700
mp 10231 1473 10701
intro 10702
dne 10703
mp 362 10698 10704
intro 10705
mp 10232 10706 1473
mp 10282 1473 10707
intro 10708
gen 10709
mp 10234 10251 10710
intro 10711
dne 10712
gen 10713
gen 10714
gen 10715
gen 10716
mp 859 10223 10717
intro 10718
= 169 127
imp 10720 89
all 10721
imp 10722 89
imp 842 10416
imp 10723 10724
all 10725
all 10726
imp 10727 89
all 10728
imp 10729 89
imp 441 10730
all 10731
= 25 17
imp 10733 89
all 10734
imp 10735 89
spec 10731 5 1473
spec 92 5 1473
mp 10736 10737 10738
intro 10739
imp 5174 10724
all 10741
all 10742
imp 10743 89
all 10744
imp 10745 89
imp 391 10746
imp 10731 10747
all 10748
imp 2175 795
all 10750
all 10751
imp 10752 89
all 10753
imp 10754 89
imp 2230 10755
ind 10731
imp 2659 2193
imp 2175 10758
all 10759
all 10760
spec 10753 0 1473
mp 10761 10762 2260
intro 10763
intro 10764
mp 10756 10757 10765
mp 441 1473 1473
imp 875 682
imp 2153 10768
all 10769
all 10770
imp 10771 89
all 10772
imp 10773 89
imp 3123 89
all 10775
imp 842 89
all 10777
imp 10778 89
= 866 476
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 465 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
all 10789
spec 493 519 1473
spec 10790 127 10791
spec 10779 5 10792
imp 2678 10490
imp 2291 10794
all 10795
all 10796
imp 10797 89
all 10798
imp 10799 89
* 705 519
s 10801
= 169 10802
imp 10803 89
all 10804
imp 10805 89
* 1 10802
+ 10807 17
= 5 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10806 10813
imp 10814 89
imp 10603 10490
imp 826 10816
all 10817
all 10818
imp 10819 89
imp 10815 10820
imp 10821 89
imp 10822 89
all 10823
= 287 519
imp 10825 89
all 10826
imp 10827 89
= 59 659
imp 10829 89
all 10830
imp 10831 89
imp 2030 10832
imp 362 10833
all 10834
* 707 659
s 10836
= 169 10837
imp 10838 89
all 10839
imp 10840 89
* 1 10837
+ 10842 17
= 5 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10841 10848
imp 10849 89
= 659 868
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 865 10855
imp 10856 89
= 112 868
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 865 10862
imp 10863 89
imp 10857 10864
imp 10270 10865
all 10866
all 10867
imp 10868 89
imp 10850 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 2030 10874
imp 10835 10875
imp 10828 10876
= 287 659
imp 10878 89
all 10879
imp 10880 89
= 59 666
imp 10882 89
all 10883
imp 10884 89
imp 441 10885
imp 362 10886
all 10887
= 5 10028
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10027 10893
imp 10894 89
= 666 2671
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 2669 10900
imp 10901 89
= 112 2671
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 2669 10907
imp 10908 89
imp 10902 10909
imp 658 10910
all 10911
all 10912
imp 10913 89
imp 10895 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 9259 10919
imp 10888 10920
imp 10881 10921
all 10922
= 833 668
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 665 10928
imp 10929 89
imp 10930 682
imp 658 10931
all 10932
all 10933
imp 10934 89
imp 654 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 441 10940
imp 647 10941
imp 640 10942
all 10943
all 10944
spec 698 5 1473
spec 10945 112 10946
spec 10923 17 10947
spec 10877 1 10948
mp 514 10949 1473
= 8 666
imp 10951 89
all 10952
imp 10953 89
imp 10954 10832
imp 362 10955
spec 10956 1 1473
mp 362 10957 1473
= 128 659
imp 10959 89
all 10960
imp 10961 89
imp 1939 108
imp 2073 10963
spec 124 112 8501
spec 10964 519 10965
mp 518 10966 1473
mp 10962 10967 1473
mp 9259 10958 10968
intro 10969
intro 10970
gen 10971
mp 526 10950 10972
= 1483 127
imp 10974 89
all 10975
imp 10976 89
imp 10316 108
imp 2847 10978
spec 124 659 8501
spec 10979 112 10980
* 705 666
s 10982
= 7 10983
imp 10984 89
all 10985
imp 10986 89
* 1 10983
+ 10988 5
= 833 10989
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 10987 10994
imp 10995 89
= 8 833
imp 10997 89
all 10998
imp 10999 89
imp 10996 11000
= 8 866
imp 11002 89
all 11003
imp 11004 89
imp 875 11005
all 11006
= 8 1889
imp 11008 89
all 11009
imp 11010 89
imp 10016 11011
all 11012
all 11013
spec 703 659 1473
spec 11014 519 11015
spec 11007 17 11016
spec 11001 1 11017
mp 3123 11018 1473
mp 10954 10981 11019
mp 10977 11020 1473
mp 518 10973 11021
imp 2705 10864
imp 2304 11023
all 11024
all 11025
imp 11026 89
all 11027
imp 11028 89
spec 11027 1 1473
= 5 519
imp 11031 89
= 240 666
imp 11033 89
all 11034
imp 11035 89
= 659 10154
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 10153 11041
imp 11042 89
= 127 10154
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 10153 11048
imp 11049 89
imp 11043 11050
imp 11036 11051
= 519 2671
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 2669 11057
imp 11058 89
imp 10902 11059
imp 2428 11060
all 11061
spec 11062 5 1473
spec 11052 1 11063
mp 826 11064 1473
* 239 1889
s 11066
= 7 11067
imp 11068 89
all 11069
imp 11070 89
* 1 11067
+ 11072 5
= 2324 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11071 11078
imp 11079 89
imp 11080 11043
imp 11036 11081
imp 2728 10902
imp 2428 11083
all 11084
spec 11085 5 1473
spec 11082 1 11086
mp 826 11087 1473
mp 2678 11088 1473
mp 10603 11065 11089
intro 11090
spec 2851 519 2852
spec 2858 519 2859
mp 2291 11093 1473
mp 1951 11092 11094
mp 11032 11095 1473
mp 826 11091 11096
mp 10490 1473 11097
intro 11098
* 6 833
s 11100
= 169 11101
imp 11102 89
all 11103
imp 11104 89
* 1 11101
+ 11106 17
= 127 11107
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 11105 11112
imp 11113 89
subst 2938 5 519 1473 2940
* 1231 866
s 11116
= 7 11117
imp 11118 89
all 11119
imp 11120 89
* 1 11117
+ 11122 5
= 1889 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11121 11128
imp 11129 89
* 1336 833
s 11131
= 7 11132
imp 11133 89
all 11134
imp 11135 89
* 1 11132
+ 11137 5
= 127 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 11136 11143
imp 11144 89
= 706 11117
imp 11146 89
all 11147
imp 11148 89
+ 11122 127
= 1889 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11149 11155
imp 11156 89
* 1336 1889
s 11158
= 946 11159
imp 11160 89
all 11161
imp 11162 89
* 1 11159
+ 11164 519
= 2324 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11163 11170
imp 11171 89
= 7 11159
imp 11173 89
all 11174
imp 11175 89
+ 11164 5
= 2324 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11176 11182
imp 11183 89
imp 11184 1583
imp 11172 11185
* 1474 2324
s 11187
= 169 11188
imp 11189 89
all 11190
imp 11191 89
* 1 11188
+ 11193 17
= 2686 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11192 11199
imp 11200 89
= 7 11188
imp 11202 89
all 11203
imp 11204 89
+ 11193 5
= 2686 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
imp 11213 104
imp 11201 11214
all 11215
* 239 2686
s 11217
= 169 11218
imp 11219 89
all 11220
imp 11221 89
* 1 11218
+ 11223 17
= 2744 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11222 11229
imp 11230 89
= 7 11218
imp 11232 89
all 11233
imp 11234 89
+ 11223 5
= 2744 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11235 11241
imp 11242 89
imp 11243 104
imp 11231 11244
all 11245
all 11246
= 2784 609
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 607 11252
imp 11253 89
= 2784 761
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 760 11259
imp 11260 89
imp 11261 104
imp 11254 11262
all 11263
all 11264
all 11265
spec 774 866 1473
spec 11266 833 11267
spec 11247 519 11268
spec 11216 112 11269
spec 11186 1 11270
mp 11157 11271 1473
mp 11130 11272 1473
subst 11145 112 1 11273 1473
intro 11274
* 6 1889
s 11276
= 169 11277
imp 11278 89
all 11279
imp 11280 89
* 1 11277
+ 11282 17
= 2324 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11281 11288
imp 11289 89
subst 5588 519 5 11115 5600
subst 11290 5 519 11291 1473
mp 11130 11275 11292
subst 11114 519 5 11115 11293
mp 10490 1473 11294
intro 11295
mp 11032 11099 11296
intro 11297
dne 11298
intro 11299
intro 11300
gen 11301
gen 11302
mp 10797 11030 11303
intro 11304
intro 11305
mp 10819 1473 1473
intro 11307
intro 11308
mp 10821 1473 11309
intro 11310
dne 11311
mp 10819 11306 11312
intro 11313
mp 10815 1473 1473
intro 11315
intro 11316
mp 10821 1473 11317
intro 11318
dne 11319
mp 10815 11314 11320
intro 11321
mp 10822 11322 1473
mp 11029 1473 11323
intro 11324
gen 11325
mp 10824 11022 11326
intro 11327
dne 11328
mp 10800 1473 11329
intro 11330
gen 11331
mp 10776 10793 11332
intro 11333
dne 11334
mp 10774 1473 11335
intro 11336
gen 11337
mp 10729 10767 11338
intro 11339
dne 11340
intro 11341
imp 186 108
imp 2272 11343
spec 124 193 8501
spec 11344 17 11345
spec 102 1 1473
mp 102 11346 11347
mp 391 11348 1473
mp 441 11342 11349
intro 11350
intro 11351
gen 11352
mp 10749 10766 11353
mp 10732 10740 11354
intro 11355
intro 11356
intro 11357
gen 11358
gen 11359
gen 11360
gen 11361
mp 808 10719 11362
intro 11363
+ 617 5
= 11365 519
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 760 11370
imp 11371 89
+ 617 17
= 11373 519
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 607 11378
imp 11379 89
= 240 10802
imp 11381 89
all 11382
imp 11383 89
* 10802 1
+ 11385 112
= 11386 659
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 11384 11391
imp 11392 89
= 7 10802
imp 11394 89
all 11395
imp 11396 89
+ 11385 5
= 11398 659
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
imp 11405 2848
imp 11393 11406
* 10837 1
+ 11408 17
= 11409 666
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 10841 11414
imp 11415 89
= 7 10837
imp 11417 89
all 11418
imp 11419 89
+ 11408 5
= 11421 666
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11420 11426
imp 11427 89
imp 11428 104
imp 11416 11429
all 11430
= 731 833
imp 11432 89
all 11433
imp 11434 89
imp 11435 89
imp 730 11436
imp 11437 89
= 375 833
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 373 11443
imp 11444 89
imp 11445 104
imp 11438 11446
all 11447
all 11448
spec 750 127 1473
spec 11449 460 11450
spec 11431 5 11451
spec 11407 1 11452
+ 10807 5
= 659 11454
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 11397 11459
imp 11460 89
imp 11461 11405
* 661 1
+ 11463 5
= 11464 666
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 665 11469
imp 11470 89
imp 675 11471
all 11472
= 833 476
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 465 11478
imp 11479 89
= 467 833
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 465 11485
imp 11486 89
imp 11480 11487
all 11488
all 11489
spec 755 127 1473
spec 11490 112 11491
spec 11473 17 11492
spec 11462 5 11493
mp 616 11494 1473
mp 11380 11453 11495
spec 11462 1 11493
mp 768 11497 1473
mp 11372 11496 11498
intro 11499
intro 11500
gen 11501
gen 11502
gen 11503
gen 11504
gen 11505
mp 775 11364 11506
intro 11507
mp 465 1473 1473
intro 11509
intro 11510
mp 482 1473 11511
intro 11512
dne 11513
mp 465 1473 11514
mp 480 1473 1473
intro 11516
intro 11517
mp 482 1473 11518
intro 11519
dne 11520
spec 11375 1 1473
* 575 5
+ 11523 17
= 11524 1
subst 1406 127 476 1473 9013
= 11524 42
= 617 608
spec 66 461 1473
spec 11528 1 11529
refl 467
law 11531
subst 11527 466 475 11530 11532
subst 11525 476 127 11526 11533
mp 468 11522 11534
intro 11535
mp 11377 1473 11536
intro 11537
gen 11538
mp 479 11521 11539
intro 11540
dne 11541
mp 471 11515 11542
intro 11543
intro 11544
gen 11545
gen 11546
gen 11547
gen 11548
mp 756 11508 11549
intro 11550
imp 717 89
all 11552
+ 712 17
= 713 11554
= 5724 5094
imp 11556 1813
spec 9005 17 9006
spec 11557 712 11558
* 707 17
+ 11560 127
= 11561 1
* 707 1
+ 11563 112
+ 11560 112
= 11564 11565
imp 441 2848
imp 121 11567
spec 214 5 1473
spec 11568 1 11569
= 240 707
imp 11571 89
all 11572
imp 11573 89
= 706 1231
imp 11575 89
all 11576
imp 11577 89
+ 10252 112
= 11579 659
+ 11563 127
= 11581 659
imp 11582 204
imp 11580 11583
imp 11578 11584
= 946 1336
imp 11586 89
all 11587
imp 11588 89
+ 2410 127
= 11590 666
* 1231 1
+ 11592 519
= 11593 666
imp 11594 204
imp 11591 11595
imp 11589 11596
all 11597
= 1232 1474
imp 11599 89
all 11600
imp 11601 89
+ 2441 519
= 11603 833
* 1336 1
+ 11605 17
= 11606 833
imp 11607 204
imp 11604 11608
imp 11602 11609
all 11610
all 11611
= 706 1509
imp 11613 89
all 11614
imp 11615 89
* 1474 5
+ 11617 112
= 11618 866
* 1474 1
+ 11620 17
= 11621 866
imp 11622 204
imp 11619 11623
imp 11616 11624
all 11625
all 11626
all 11627
= 713 1889
= 716 1889
imp 11630 204
imp 11629 11631
imp 711 11632
all 11633
all 11634
all 11635
all 11636
spec 725 519 1473
spec 11637 127 11638
spec 11628 17 11639
spec 11612 112 11640
spec 11598 1 11641
spec 11585 5 11642
mp 11574 11643 1473
mp 717 11644 1473
mp 714 11645 1473
mp 108 11570 11646
= 946 1231
imp 11648 89
all 11649
imp 11650 89
= 11561 659
= 11564 659
imp 11653 441
imp 11652 11654
imp 11651 11655
= 1232 1336
imp 11657 89
all 11658
imp 11659 89
+ 2410 519
= 11661 666
+ 11592 127
= 11663 666
imp 11664 204
imp 11662 11665
imp 11660 11666
all 11667
= 1337 1474
imp 11669 89
all 11670
imp 11671 89
+ 2441 659
= 11673 833
imp 11674 11608
imp 11672 11675
all 11676
all 11677
spec 11628 112 11639
spec 11678 17 11679
spec 11668 5 11680
spec 11656 1 11681
mp 711 11682 1473
mp 714 11683 1473
mp 717 11684 1473
mp 204 11647 11685
subst 2938 5 1 11686 2940
subst 7582 1 5 11687 7596
refl 11554
law 11689
subst 11566 5 1 11688 11690
= 1 11579
refl 716
law 11693
subst 11692 716 519 1473 11694
subst 1661 716 11554 11691 11695
subst 11562 519 11554 11696 1473
mp 11555 11559 11697
mp 1386 1473 11698
intro 11699
gen 11700
mp 11553 1473 11701
intro 11702
dne 11703
mp 37 1473 11704
intro 11705
gen 11706
mp 734 1473 11707
intro 11708
dne 11709
intro 11710
mp 742 1473 1473
intro 11712
intro 11713
mp 744 1473 11714
intro 11715
dne 11716
mp 742 11711 11717
intro 11718
mp 373 1473 1473
intro 11720
intro 11721
mp 744 1473 11722
intro 11723
dne 11724
mp 373 11719 11725
intro 11726
mp 745 11727 1473
intro 11728
mp 735 1473 1473
intro 11730
intro 11731
mp 737 1473 11732
intro 11733
dne 11734
mp 735 11729 11735
intro 11736
mp 730 1473 1473
intro 11738
intro 11739
mp 737 1473 11740
intro 11741
dne 11742
mp 730 11737 11743
intro 11744
mp 738 11745 1473
intro 11746
intro 11747
gen 11748
gen 11749
gen 11750
gen 11751
mp 751 11551 11752
intro 11753
s 11561
+ 11755 1
= 11756 11561
imp 11757 89
all 11758
imp 11759 89
spec 181 713 1473
+ 11579 1
= 11762 11561
imp 11763 89
all 11764
imp 11765 89
= 11756 11579
imp 11767 89
all 11768
imp 11769 89
* 1231 112
+ 11771 519
s 11772
+ 11773 1
* 1231 17
+ 11775 127
= 11774 11776
imp 11777 89
all 11778
imp 11779 89
+ 11776 1
= 11781 5
imp 11782 89
all 11783
imp 11784 89
= 11774 5
imp 11786 89
all 11787
imp 11788 89
imp 11785 11789
imp 11780 11790
* 1336 127
+ 11792 659
s 11793
+ 11794 1
= 11795 17
imp 11796 89
all 11797
imp 11798 89
= 11795 5
imp 11800 89
all 11801
imp 11802 89
imp 108 11803
imp 11799 11804
all 11805
s 713
spec 125 11807 1473
spec 11806 716 11808
spec 11791 713 11809
+ 11560 707
+ 11811 1
= 11812 11579
imp 11813 89
all 11814
imp 11815 89
= 11756 11811
imp 11817 89
all 11818
imp 11819 89
+ 11771 1231
= 11774 11821
imp 11822 89
all 11823
imp 11824 89
+ 11821 1
= 11826 5
imp 11827 89
all 11828
imp 11829 89
imp 11830 11789
imp 11825 11831
+ 712 705
spec 11806 11833 11808
spec 11832 716 11834
+ 11560 705
+ 11836 1
= 11837 11811
imp 11838 89
all 11839
imp 11840 89
= 11756 11836
imp 11842 89
all 11843
imp 11844 89
+ 11771 707
= 11774 11846
imp 11847 89
all 11848
imp 11849 89
+ 11846 1
= 11851 5
imp 11852 89
all 11853
imp 11854 89
imp 11855 11789
imp 11850 11856
+ 712 239
spec 11806 11858 11808
spec 11857 11833 11859
= 11807 11858
= 11755 1
imp 11862 11789
spec 110 11807 1473
spec 11863 11858 11864
= 1 11836
addS 712 112
law 11867
refl 11858
law 11869
subst 11866 11858 11807 11868 11870
mp 11861 11865 11871
mp 11845 11860 11872
+ 11560 1
= 11874 11560
imp 11875 89
all 11876
imp 11877 89
+ 11771 1
= 11879 11771
imp 11880 89
all 11881
imp 11882 89
+ 11771 5
= 11851 11884
imp 11885 89
all 11886
imp 11887 89
imp 2000 11888
imp 11883 11889
+ 11792 1
= 11891 11792
imp 11892 89
all 11893
imp 11894 89
+ 11792 17
+ 11896 1
+ 11792 5
= 11897 11898
imp 11899 89
all 11900
imp 11901 89
imp 108 11902
imp 11895 11903
all 11904
* 1474 519
+ 11906 1
= 11907 112
imp 11908 89
all 11909
imp 11910 89
+ 11906 17
+ 11912 1
= 11913 135
imp 11914 89
all 11915
imp 11916 89
imp 108 11917
imp 11911 11918
all 11919
all 11920
spec 144 712 1473
spec 11921 712 11922
spec 11905 239 11923
spec 11890 705 11924
spec 92 712 1473
mp 11878 11925 11926
mp 711 11927 1473
mp 11841 11873 11928
mp 11820 11835 11929
+ 10252 1
= 11931 11579
imp 11932 89
all 11933
imp 11934 89
= 11812 10252
imp 11936 89
all 11937
imp 11938 89
= 11826 11775
imp 11940 89
all 11941
imp 11942 89
+ 11775 1
= 11944 5
imp 11945 89
all 11946
imp 11947 89
imp 11948 11830
imp 11943 11949
+ 11792 1336
+ 11951 1
= 11952 17
imp 11953 89
all 11954
imp 11955 89
= 11952 5
imp 11957 89
all 11958
imp 11959 89
imp 108 11960
imp 11956 11961
all 11962
spec 125 11833 1473
spec 11963 715 11964
spec 11950 716 11965
* 707 168
+ 11967 1
= 11968 10252
imp 11969 89
all 11970
imp 11971 89
= 11812 11967
imp 11973 89
all 11974
imp 11975 89
* 1231 239
= 11826 11977
imp 11978 89
all 11979
imp 11980 89
+ 11977 1
= 11982 5
imp 11983 89
all 11984
imp 11985 89
imp 11986 11830
imp 11981 11987
* 705 6
spec 11963 11989 11964
spec 11988 715 11990
= 11833 11989
= 11811 1
imp 11993 11830
spec 110 11833 1473
spec 11994 11989 11995
= 1 11967
mulS 705 5
law 11998
refl 11989
law 12000
subst 11997 11989 11833 11999 12001
mp 11992 11996 12002
mp 11976 11991 12003
= 11982 2410
imp 12005 89
all 12006
imp 12007 89
imp 1075 12008
imp 8618 12009
= 1337 1336
imp 12011 89
all 12012
imp 12013 89
* 1336 17
+ 12015 1
= 12016 2441
imp 12017 89
all 12018
imp 12019 89
imp 108 12020
imp 12014 12021
all 12022
* 1474 17
+ 12024 1
= 12025 148
imp 12026 89
all 12027
imp 12028 89
imp 108 12029
imp 1766 12030
all 12031
all 12032
spec 157 705 1473
spec 12033 705 12034
spec 12023 6 12035
spec 12010 1 12036
spec 92 705 1473
mp 8614 12037 12038
mp 186 12039 1473
mp 11972 12004 12040
mp 11939 11966 12041
= 716 716
spec 11933 17 1473
mp 12043 12044 11694
intro 12045
mp 11935 12042 12046
mp 11816 11930 12047
mp 11770 11810 12048
= 716 713
= 11579 1
imp 12051 11785
spec 110 716 1473
spec 12052 713 12053
= 1 11561
refl 713
law 12056
subst 12055 713 519 1473 12057
subst 12051 519 713 12058 1473
mp 12050 12054 12059
mp 11766 12049 12060
mp 11760 11761 12061
intro 12062
imp 204 89
spec 221 1 1473
spec 220 5 12065
mp 12064 12066 1473
mp 186 12063 12067
intro 12068
dne 12069
intro 12070
intro 12071
intro 12072
gen 12073
gen 12074
gen 12075
gen 12076
gen 12077
gen 12078
mp 726 11754 12079
intro 12080
+ 5 475
= 12082 127
spec 2071 475 1473
* 5 575
+ 17 12085
= 12086 1
spec 8813 475 8814
subst 12087 476 127 11526 12088
mp 12083 12084 12089
intro 12090
mp 2073 1473 12091
intro 12092
gen 12093
mp 479 11521 12094
intro 12095
dne 12096
intro 12097
gen 12098
gen 12099
gen 12100
gen 12101
mp 704 12081 12102
intro 12103
* 6 519
s 12105
* 12106 1
* 10802 17
s 12108
= 12107 12109
imp 12110 89
all 12111
imp 12112 89
imp 1812 12113
all 12114
imp 12115 89
all 12116
imp 204 523
imp 362 12118
all 12119
* 6 659
s 12121
* 12122 1
* 3098 17
s 12124
= 12123 12125
imp 12126 89
all 12127
imp 12128 89
imp 391 12129
all 12130
imp 12131 89
all 12132
imp 12133 89
imp 12120 12134
imp 514 12135
spec 589 17 1473
spec 12136 5 12137
mp 640 12138 1473
mp 647 12139 1473
+ 10807 112
= 5 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 11384 12146
imp 12147 89
imp 842 10490
imp 826 12149
all 12150
all 12151
imp 12152 89
imp 12148 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
s 11523
* 574 519
+ 12160 17
* 12159 12161
+ 519 12162
= 12163 609
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 607 12168
imp 12169 89
* 10837 112
s 12171
* 10836 666
+ 12173 127
* 12172 12174
+ 666 12175
= 12176 668
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 665 12181
imp 12182 89
imp 675 12183
imp 658 12184
all 12185
all 12186
imp 12187 89
imp 12170 12188
imp 12189 89
s 466
* 460 127
+ 12192 5
* 12191 12193
+ 127 12194
spec 12156 12195 1473
= 25 574
imp 12197 89
all 12198
imp 12199 89
spec 6966 460 6967
= 128 574
imp 12202 89
all 12203
imp 12204 89
imp 1939 121
imp 1418 12206
spec 7694 112 7695
spec 12207 460 12208
mp 6977 12209 1473
+ 5878 1
= 12211 574
imp 12212 89
all 12213
imp 12214 89
= 128 5878
imp 12216 89
all 12217
imp 12218 89
= 1240 5881
imp 12220 89
all 12221
imp 12222 89
+ 5881 1
= 12224 5
imp 12225 89
all 12226
imp 12227 89
imp 12228 1939
imp 12223 12229
= 1345 17
imp 12231 89
all 12232
imp 12233 89
imp 108 1961
imp 12234 12235
all 12236
spec 125 112 1473
spec 12237 5448 12238
spec 12230 460 12239
= 112 5448
imp 1583 1939
spec 110 112 1473
spec 12242 5448 12243
= 1 5878
spec 56 112 1473
refl 5448
law 12247
subst 12245 5448 112 12246 12248
mp 12241 12244 12249
mp 12219 12240 12250
= 128 127
imp 12252 89
all 12253
imp 12254 89
= 287 239
imp 12256 89
all 12257
imp 12258 89
= 287 705
imp 12260 89
all 12261
imp 12262 89
= 12224 712
imp 12264 89
all 12265
imp 12266 89
imp 1939 12267
imp 12263 12268
= 287 707
imp 12270 89
all 12271
imp 12272 89
+ 5446 1
= 12274 10252
imp 12275 89
all 12276
imp 12277 89
imp 108 12278
imp 12273 12279
all 12280
= 12274 148
imp 12282 89
all 12283
imp 12284 89
imp 108 12285
imp 640 12286
all 12287
all 12288
spec 157 51 1473
spec 12289 168 12290
spec 12281 112 12291
spec 12269 112 12292
spec 368 17 1473
mp 12259 12293 12294
spec 92 112 1473
mp 12255 12295 12296
mp 12215 12251 12297
mp 12205 12210 12298
mp 12200 12201 12299
mp 607 1473 12300
* 1 12193
+ 12302 127
* 12303 461
+ 12304 5
= 12195 12305
spec 12165 12303 1473
s 617
* 12308 12161
+ 519 12309
* 1 12161
+ 12311 519
* 12312 575
+ 12313 17
= 12310 12314
s 11385
* 10801 659
+ 12317 5
* 12316 12318
+ 659 12319
* 1 12318
+ 12321 659
* 12322 10802
+ 12323 5
= 12320 12324
all 12325
s 11408
* 10836 17
+ 12328 5
* 12327 12329
+ 17 12330
* 1 12329
+ 12332 17
* 12333 10837
+ 12334 5
= 12331 12335
all 12336
all 12337
spec 602 460 1473
spec 12338 127 12339
spec 12326 5 12340
spec 12315 1 12341
mp 12306 12307 12342
intro 12343
mp 12167 12301 12344
intro 12345
mp 12170 1473 12346
= 11463 12175
imp 12348 89
all 12349
imp 12350 89
* 2557 1
= 12352 5
imp 12353 89
all 12354
imp 12355 89
+ 833 5
= 12357 10028
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 10027 12362
imp 12363 89
imp 12356 12364
imp 10035 12365
+ 12317 112
* 12109 12367
= 169 10037
imp 12369 89
all 12370
imp 12371 89
+ 10042 17
= 866 12373
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 12372 12378
imp 12379 89
* 10037 1
= 12381 5
imp 12382 89
all 12383
imp 12384 89
+ 866 5
= 12386 12373
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 12372 12391
imp 12392 89
imp 12385 12393
imp 12380 12394
all 12395
= 169 10611
imp 12397 89
all 12398
imp 12399 89
+ 10616 17
= 1889 12401
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
imp 12400 12406
imp 12407 89
* 10611 1
= 12409 5
imp 12410 89
all 12411
imp 12412 89
+ 1889 5
= 12414 12401
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12400 12419
imp 12420 89
imp 12413 12421
imp 12408 12422
all 12423
all 12424
= 2324 609
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 607 12430
imp 12431 89
+ 2324 5
= 12433 609
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 607 12438
imp 12439 89
imp 621 12440
imp 12432 12441
all 12442
all 12443
all 12444
spec 635 659 1473
spec 12445 519 12446
spec 12425 5 12447
spec 12396 1 12448
spec 12366 12368 12449
mp 675 12450 1473
= 11463 12172
imp 12452 89
all 12453
imp 12454 89
* 1231 666
s 12456
* 12457 127
s 12458
= 12352 12459
imp 12460 89
all 12461
imp 12462 89
* 12459 5
= 12352 12464
imp 12465 89
all 12466
imp 12467 89
imp 12463 12468
= 12381 17
imp 12470 89
all 12471
imp 12472 89
= 12381 69
imp 12474 89
all 12475
imp 12476 89
imp 12473 12477
all 12478
spec 429 12106 1473
spec 12479 12109 12480
spec 12469 12367 12481
= 7 659
imp 12483 89
all 12484
imp 12485 89
* 6 666
s 12487
* 12488 1
= 12489 12459
imp 12490 89
all 12491
imp 12492 89
imp 12486 12493
spec 12494 5 1473
mp 658 12495 1473
mp 12455 12482 12496
mp 12351 12451 12497
intro 12498
intro 12499
gen 12500
gen 12501
mp 12187 12347 12502
intro 12503
mp 12190 12196 12504
intro 12505
mp 12158 1473 12506
intro 12507
gen 12508
mp 12117 12140 12509
intro 12510
dne 12511
intro 12512
intro 12513
intro 12514
gen 12515
gen 12516
gen 12517
gen 12518
mp 699 12104 12519
intro 12520
mp 607 1473 1473
intro 12522
intro 12523
mp 615 1473 12524
intro 12525
dne 12526
mp 607 1473 12527
mp 613 1473 1473
intro 12529
intro 12530
mp 615 1473 12531
intro 12532
dne 12533
= 1984 12141
imp 12535 89
all 12536
imp 12537 89
= 11385 17
imp 12539 89
all 12540
+ 666 112
+ 10842 127
= 12542 12543
imp 12544 89
all 12545
imp 12546 89
* 8 10802
+ 12548 112
= 1984 12549
spec 12545 8 1473
* 18 10837
+ 12552 127
= 5094 12553
* 5 10802
+ 12555 112
subst 5580 659 12556 1473 6101
* 17 10837
+ 12558 127
+ 12559 1
= 12560 12553
* 10837 5
= 1 12562
refl 11385
law 12564
subst 12563 11385 17 1473 12565
subst 7032 17 11385 12566 7034
+ 12559 12562
= 12568 1
* 127 519
* 1 12570
* 5 12570
* 5 519
+ 12573 112
+ 12572 12574
+ 5 12575
+ 5946 12576
+ 12571 12577
+ 1 12578
= 1 12553
= 12553 1
+ 12572 12573
+ 5 12582
+ 5946 12583
+ 12571 12584
+ 1 12585
+ 12586 112
* 519 659
* 5 12588
* 5 659
* 17 12588
* 17 659
+ 12591 12592
+ 17 12593
+ 12590 12594
+ 12589 12595
+ 5 12596
+ 12597 127
= 12598 1
+ 12585 112
+ 1 12600
+ 12596 127
+ 5 12602
= 12603 8
= 12602 1
+ 12584 112
+ 12571 12606
+ 12595 127
+ 12589 12608
+ 12589 1
= 12609 12610
= 12608 1
+ 12583 112
+ 5946 12613
+ 12594 127
+ 12590 12615
+ 12590 1
= 12616 12617
= 12615 1
+ 12582 112
+ 5 12620
+ 12593 127
+ 17 12622
= 12623 25
+ 12593 1
+ 12592 1
+ 12591 12626
= 12625 12627
* 659 666
* 112 12629
+ 12630 5
+ 12631 1
+ 12630 8
= 12632 12633
all 12634
spec 23 12572 1473
spec 12635 12573 12636
spec 12628 112 12637
refl 12621
law 12639
subst 12624 12620 12575 12638 12640
+ 12594 1
+ 17 12625
= 12642 12643
spec 8106 12582 8107
spec 12644 112 12645
subst 12619 12621 12576 12641 12646
refl 12614
law 12648
subst 12618 12613 12576 12647 12649
+ 12595 1
+ 12590 12642
= 12651 12652
* 17 666
+ 12654 5
+ 12655 1
+ 12654 8
= 12656 12657
all 12658
spec 23 5946 1473
spec 12659 12583 12660
spec 12653 112 12661
subst 12612 12614 12577 12650 12662
refl 12607
law 12664
subst 12611 12606 12577 12663 12665
+ 12596 1
+ 12589 12651
= 12667 12668
* 17 12629
+ 12670 5
+ 12671 1
+ 12670 8
= 12672 12673
all 12674
spec 23 12571 1473
spec 12675 12584 12676
spec 12669 112 12677
subst 12605 12607 12578 12666 12678
refl 12601
law 12680
subst 12604 12600 12578 12679 12681
+ 12597 1
+ 5 12667
= 12683 12684
spec 22 12585 5275
spec 12685 112 12686
subst 12599 12601 12579 12682 12687
= 12553 5724
= 12552 1
+ 12570 519
+ 51 12691
* 13 12692
+ 12588 659
+ 51 12694
* 995 12695
= 12696 1
+ 12571 5946
+ 1 12698
+ 12699 12583
+ 12589 12590
+ 5 12701
+ 12702 12594
= 12703 1
+ 12698 12583
+ 1 12705
+ 12701 12594
+ 5 12707
= 12708 8
+ 12701 1
+ 12589 12617
= 12710 12711
spec 12675 5946 12676
spec 12712 12583 12713
refl 12706
law 12715
subst 12709 12705 12585 12714 12716
+ 12702 1
+ 5 12710
= 12718 12719
spec 22 12698 5275
spec 12720 12583 12721
subst 12704 12706 12586 12717 12722
* 1 12692
* 5 12692
+ 12724 12725
* 5 12695
* 17 12695
+ 12727 12728
= 12729 1
+ 12699 12725
+ 12702 12728
= 12732 12718
= 12728 1
* 5 12691
+ 8758 12735
* 17 12694
+ 5418 12737
= 12738 1
+ 5 12735
+ 17 12737
= 12741 25
+ 12588 1
* 17 12743
+ 12591 70
= 12744 12745
spec 8771 12570 8772
spec 12746 519 12747
refl 12740
law 12749
subst 12742 12735 12582 12748 12750
+ 1 12737
= 12738 12752
refl 12736
law 12754
subst 12753 8758 5 8761 12755
subst 12739 12740 12583 12751 12756
spec 8767 12691 8773
subst 12734 12736 12583 12757 12758
refl 12731
law 12760
subst 12733 12725 12583 12759 12761
+ 1 12728
= 12729 12763
= 12727 1
* 1 12691
+ 52 12766
* 5 12694
+ 8758 12768
= 12769 1
+ 1 12766
+ 5 12768
= 12772 8
* 5 12743
+ 12589 59
= 12774 12775
spec 74 1 1473
spec 73 12570 12777
spec 12776 519 12778
refl 12771
law 12780
subst 12773 12766 12698 12779 12781
+ 1 12768
= 12769 12783
spec 53 1 1473
refl 12767
law 12786
subst 12784 52 1 12785 12787
subst 12770 12771 12699 12782 12788
* 5 287
+ 8758 59
= 12790 12791
spec 73 51 12777
spec 12792 12691 12793
subst 12765 12767 12699 12789 12794
refl 12726
law 12796
subst 12764 12724 12699 12795 12797
subst 12730 12731 12700 12762 12798
* 995 1
+ 59 70
= 12800 12801
spec 80 1 1473
spec 79 5 12803
spec 12802 12692 12804
subst 12697 12726 12700 12799 12805
subst 12697 12700 12586 12723 12806
* 13 10802
* 995 10837
= 12809 12800
= 10837 1
+ 12691 51
+ 12694 51
= 12813 1
+ 12570 6400
+ 12588 287
+ 51 12743
= 12816 12817
+ 12629 8
+ 12629 1
+ 5 12820
= 12819 12821
all 12822
spec 34 12570 1473
spec 12823 51 12824
spec 12818 519 12825
+ 12570 6459
+ 659 51
+ 12588 12828
= 12829 12743
= 1345 9298
spec 15 519 1473
spec 12831 51 12832
refl 12827
law 12834
subst 12830 6459 6400 12833 12835
+ 12694 1
+ 12588 1345
= 12837 12838
+ 12629 5
+ 12840 1
= 12841 12819
all 12842
spec 23 12570 1473
spec 12843 519 12844
spec 12839 51 12845
subst 12814 12827 12815 12836 12846
subst 12814 12815 12692 12826 12847
s 12691
= 1 12813
+ 12691 0
s 12851
+ 12694 0
s 12853
= 12854 193
add0 12691
law 12856
refl 12852
law 12858
subst 12855 12851 12691 12857 12859
addS 12691 0
law 12861
subst 12814 12852 12849 12860 12862
refl 12812
law 12864
subst 12850 12812 12849 12863 12865
= 10837 193
= 10836 1
* 6395 519
* 6400 659
= 12870 1
+ 519 12570
spec 12831 12570 12832
+ 5881 12570
* 51 659
+ 12875 12588
+ 1 12588
= 12876 12877
spec 56 519 1473
refl 12874
law 12880
subst 12878 5881 519 12879 12881
* 6400 1
* 519 1
+ 55 12884
= 12883 12885
spec 5487 127 5488
spec 12886 519 12887
subst 12871 12874 12872 12882 12888
subst 12871 12872 12691 12873 12889
* 1 659
= 10836 12891
refl 10801
law 12893
subst 12892 705 6395 6947 12894
subst 12868 12869 12691 12890 12895
refl 10802
law 12897
subst 12867 10801 12691 12896 12898
subst 12811 12849 12812 12866 12899
subst 12811 12812 12692 12848 12900
refl 12808
law 12902
subst 12810 10802 12692 12901 12903
= 12552 10842
spec 8813 1 8814
refl 12548
law 12907
subst 12905 8 13 12906 12908
subst 12690 12808 12693 12904 12909
subst 12690 12693 12586 12807 12910
refl 12549
law 12912
subst 12689 12548 12586 12911 12913
subst 12581 12587 12579 12688 12914
subst 12580 12549 12579 12915 12913
+ 12576 12699
+ 12592 127
+ 12591 12918
+ 17 12919
+ 12920 12702
= 12921 1
+ 5946 12575
+ 12571 12923
+ 1 12924
+ 5 12925
+ 12590 12919
+ 12589 12927
+ 5 12928
+ 17 12929
= 12930 1
+ 5 12924
+ 1 12932
+ 17 12928
+ 5 12934
= 12935 8
= 12934 1
+ 5 12923
+ 12571 12938
+ 17 12927
+ 12589 12940
= 12941 12610
+ 17 12617
+ 12590 25
= 12943 12944
spec 8682 5946 8683
spec 12945 12575 12946
refl 12939
law 12948
subst 12942 12938 12577 12947 12949
+ 17 12610
+ 12589 25
= 12951 12952
spec 8682 12571 8683
spec 12953 12923 12954
subst 12937 12939 12578 12950 12955
refl 12933
law 12957
subst 12936 12932 12578 12956 12958
spec 8682 1 8683
spec 32 12924 12960
subst 12931 12933 12579 12959 12961
+ 12575 12699
+ 5 12963
+ 12919 12702
+ 17 12965
= 12966 25
= 12965 1
+ 5946 12574
+ 12571 12969
+ 1 12970
+ 12572 12971
+ 12590 12918
+ 12589 12973
+ 5 12974
+ 12591 12975
= 12976 1
+ 12572 12970
+ 1 12978
+ 12591 12974
+ 5 12980
= 12981 8
= 12980 1
+ 12572 12969
+ 12571 12984
+ 12591 12973
+ 12589 12986
= 12987 12610
+ 12591 12617
+ 12591 1
+ 12590 12990
= 12989 12991
+ 12630 1
+ 5 12993
= 12633 12994
all 12995
spec 34 12572 1473
spec 12996 5946 12997
spec 12992 12574 12998
refl 12985
law 13000
subst 12988 12984 12923 12999 13001
+ 12591 12610
+ 12589 12990
= 13003 13004
spec 12996 12571 12997
spec 13005 12969 13006
subst 12983 12985 12924 13002 13007
refl 12979
law 13009
subst 12982 12978 12924 13008 13010
+ 12591 8
+ 5 12990
= 13012 13013
spec 12996 1 12997
spec 13014 12970 13015
subst 12977 12979 12925 13011 13016
+ 12574 12699
+ 12572 13018
+ 12918 12702
+ 12591 13020
= 13021 12990
= 13020 1
+ 5946 112
+ 12571 13024
+ 1 13025
+ 12573 13026
+ 12590 127
+ 12589 13028
+ 5 13029
+ 12592 13030
= 13031 1
+ 12573 13025
+ 1 13033
+ 12592 13029
+ 5 13035
= 13036 8
= 13035 1
+ 12573 13024
+ 12571 13039
+ 12592 13028
+ 12589 13041
= 13042 12610
+ 12592 12617
+ 12590 12626
= 13044 13045
* 112 666
+ 13047 8
+ 13047 1
+ 5 13049
= 13048 13050
all 13051
spec 34 12573 1473
spec 13052 5946 13053
spec 13046 112 13054
refl 13040
law 13056
subst 13043 13039 12969 13055 13057
+ 12592 12610
+ 12589 12626
= 13059 13060
spec 13052 12571 13053
spec 13061 13024 13062
subst 13038 13040 12970 13058 13063
refl 13034
law 13065
subst 13037 13033 12970 13064 13066
+ 12592 8
+ 5 12626
= 13068 13069
spec 13052 1 13053
spec 13070 13025 13071
subst 13032 13034 12971 13067 13072
+ 112 12699
+ 12573 13074
+ 127 12702
+ 12592 13076
= 13077 12626
= 13076 1
+ 112 12698
+ 1 13080
+ 127 12701
+ 5 13082
= 13083 8
= 13082 1
+ 112 5946
+ 12571 13086
+ 127 12590
+ 12589 13088
= 13089 12610
spec 6876 5946 6877
refl 13087
law 13092
subst 13090 13086 13024 13091 13093
+ 127 12610
+ 12589 128
= 13095 13096
spec 6266 12571 6267
spec 13097 5946 13098
subst 13085 13087 13025 13094 13099
refl 13081
law 13101
subst 13084 13080 13025 13100 13102
spec 6266 1 6267
spec 5114 12698 13104
subst 13079 13081 13026 13103 13105
refl 13075
law 13107
subst 13078 13074 13026 13106 13108
+ 12918 1
+ 12592 128
= 13110 13111
+ 13047 5
+ 13113 1
= 13114 13048
all 13115
spec 23 12573 1473
spec 13116 112 13117
spec 13112 12699 13118
subst 13023 13075 13027 13109 13119
subst 13023 13027 12971 13073 13120
refl 13019
law 13122
subst 13022 13018 12971 13121 13123
+ 12919 1
+ 12591 13110
= 13125 13126
spec 12635 12574 12636
spec 13127 12699 13128
subst 12968 13019 12972 13124 13129
subst 12968 12972 12925 13017 13130
refl 12964
law 13132
subst 12967 12963 12925 13131 13133
+ 12920 1
+ 17 13125
= 13135 13136
spec 8106 12575 8107
spec 13137 12699 13138
subst 12922 12964 12926 13134 13139
subst 12922 12926 12579 12962 13140
+ 12576 11385
+ 12920 12562
= 13143 13135
= 12562 1
* 12692 1
* 12695 5
= 13147 1
* 12691 1
+ 55 13149
* 12694 5
+ 5469 13151
= 13152 1
+ 1 13149
+ 5 13151
= 13155 8
= 13151 1
* 12570 1
+ 13158 12884
* 12588 5
* 659 5
+ 13160 13161
= 13162 1
+ 12571 12884
+ 12589 13161
= 13165 12610
* 659 1
= 13167 12891
spec 66 519 1473
spec 13168 1 13169
refl 13164
law 13171
subst 13166 12884 5946 13170 13172
+ 1 13161
= 13162 13174
= 13160 1
* 127 5946
* 519 12590
= 13178 1
* 1 127
* 13180 519
* 12573 1
* 5 12884
= 13182 13183
spec 86 1 1473
spec 85 127 13185
spec 13184 519 13186
* 5432 519
* 519 5
* 13189 659
= 13190 12891
= 12884 5946
spec 66 127 1473
spec 13192 1 13193
refl 13188
law 13195
subst 13191 5432 13180 13194 13196
= 1 13190
* 13189 1
* 519 59
= 13199 13200
* 13161 1
* 659 59
= 13202 13203
all 13204
spec 86 127 1473
spec 13205 1 13206
spec 13201 519 13207
subst 13198 13188 13177 13208 13196
subst 13179 13188 13181 13197 13209
subst 13179 13181 12571 13187 13210
* 127 12884
* 519 13161
= 13213 12884
refl 13212
law 13215
subst 13214 12884 5946 13170 13216
* 12588 1
* 519 13167
= 13218 13219
spec 13205 519 13206
spec 13220 1 13221
subst 13176 13212 13177 13217 13222
subst 13176 13177 12571 13211 13223
refl 13159
law 13225
subst 13175 13158 12571 13224 13226
subst 13163 13164 12698 13173 13227
* 12694 1
+ 13218 13167
= 13229 13230
* 12840 1
* 12629 1
+ 13233 59
= 13232 13234
all 13235
spec 80 12570 1473
spec 13236 519 13237
spec 13231 1 13238
subst 13157 13159 12698 13228 13239
refl 13154
law 13241
subst 13156 13149 12698 13240 13242
+ 1 13151
= 13152 13244
spec 56 1 1473
refl 13150
law 13247
subst 13245 55 1 13246 13248
subst 13153 13154 12699 13243 13249
* 12695 1
+ 55 13229
= 13251 13252
spec 5487 12691 5488
spec 13253 1 13254
subst 13148 13150 12699 13250 13255
= 12562 64
subst 13257 10802 12692 12901 12565
subst 13145 13146 12699 13256 13258
refl 13142
law 13260
subst 13144 11385 12699 13259 13261
+ 1 12562
= 12568 13263
= 12559 1
= 12559 5724
= 12558 1
= 12558 70
refl 12555
law 13269
subst 13268 10802 12692 12901 13270
subst 13267 12725 12583 12759 13271
refl 12556
law 13273
subst 13266 12555 12583 13272 13274
subst 13265 12613 12576 12647 13275
+ 12556 11385
refl 13277
law 13278
subst 13264 12556 12576 13276 13279
subst 12569 13142 12917 13262 13280
subst 12569 12917 12579 13141 13281
subst 12569 12579 12549 12916 13282
subst 12561 11385 17 12567 13283
subst 12554 12556 659 12557 13284
mp 12550 12551 13285
intro 13286
mp 12547 1473 13287
intro 13288
gen 13289
mp 12541 1473 13290
intro 13291
dne 13292
mp 12538 1473 13293
intro 13294
gen 13295
mp 612 12534 13296
intro 13297
dne 13298
mp 626 12528 13299
intro 13300
intro 13301
intro 13302
gen 13303
gen 13304
gen 13305
gen 13306
gen 13307
mp 636 12521 13308
intro 13309
* 127 112
+ 13311 17
* 809 13312
+ 112 13313
= 13314 1
* 5 112
* 1 13316
* 17 112
* 1 13318
* 17 911
* 1 13320
+ 17 13318
+ 5 13322
+ 13321 13323
+ 13319 13324
+ 13317 13325
+ 64 13326
* 5 13312
+ 13328 112
* 13329 705
+ 13330 17
= 1 13331
= 13331 1
+ 13321 13322
+ 13319 13334
+ 13317 13335
+ 64 13336
+ 13337 5
* 5 17
* 17 127
* 5 13340
* 112 127
* 5 13342
* 112 958
* 5 13344
+ 112 13342
+ 13345 13346
+ 13343 13347
+ 13341 13348
+ 13339 13349
+ 13350 17
= 13351 1
+ 13336 5
+ 64 13353
+ 13349 17
+ 13339 13355
+ 13339 1
= 13356 13357
= 13355 1
+ 13335 5
+ 13317 13360
+ 13348 17
+ 13341 13362
+ 13341 1
= 13363 13364
= 13362 1
+ 13334 5
+ 13319 13367
+ 13347 17
+ 13343 13369
+ 13343 1
= 13370 13371
= 13369 1
+ 13322 5
+ 13321 13374
+ 13346 17
+ 13345 13376
+ 13345 1
= 13377 13378
= 13376 1
+ 5 13318
+ 17 13381
spec 7614 13318 7615
+ 13318 5
+ 17 13384
+ 13342 17
+ 112 13386
= 13387 113
+ 13342 1
+ 1 13342
= 13389 13390
spec 15 13318 1473
spec 13391 5 13392
refl 13385
law 13394
subst 13388 13384 13381 13393 13395
+ 13346 1
+ 112 13389
= 13397 13398
spec 5133 13318 5134
spec 13399 5 13400
subst 13380 13385 13382 13396 13401
subst 13380 13382 13323 13383 13402
refl 13375
law 13404
subst 13379 13374 13323 13403 13405
+ 13347 1
+ 13345 13397
= 13407 13408
* 127 1245
* 17 13410
+ 13411 5
+ 13412 1
+ 13411 8
= 13413 13414
all 13415
spec 23 13321 1473
spec 13416 13322 13417
spec 13409 5 13418
subst 13373 13375 13324 13406 13419
refl 13368
law 13421
subst 13372 13367 13324 13420 13422
+ 13348 1
+ 13343 13407
= 13424 13425
* 17 12570
+ 13427 5
+ 13428 1
+ 13427 8
= 13429 13430
all 13431
spec 23 13319 1473
spec 13432 13334 13433
spec 13426 5 13434
subst 13366 13368 13325 13423 13435
refl 13361
law 13437
subst 13365 13360 13325 13436 13438
+ 13349 1
+ 13341 13424
= 13440 13441
* 112 519
* 17 13443
+ 13444 5
+ 13445 1
+ 13444 8
= 13446 13447
all 13448
spec 23 13317 1473
spec 13449 13335 13450
spec 13442 5 13451
subst 13359 13361 13326 13439 13452
refl 13354
law 13454
subst 13358 13353 13326 13453 13455
+ 13350 1
+ 13339 13440
= 13457 13458
+ 13384 1
+ 13318 8
= 13460 13461
all 13462
spec 23 64 1473
spec 13463 13336 13464
spec 13459 5 13465
subst 13352 13354 13327 13456 13466
= 13331 42
= 13330 1
+ 13319 17
+ 64 13470
* 13471 5362
+ 13343 112
+ 13339 13473
* 13474 6395
= 13475 1
+ 64 13317
+ 13477 13335
+ 13339 13341
+ 13479 1
+ 13339 13364
= 13480 13481
spec 13463 13317 13464
spec 13482 13335 13483
* 64 5362
* 13470 5362
+ 13485 13486
* 13339 6395
* 13473 6395
+ 13488 13489
= 13490 1
+ 13477 13486
+ 13479 13489
= 13493 13480
= 13489 1
+ 13319 13321
+ 13496 13322
+ 13343 13345
+ 13498 1
+ 13343 13378
= 13499 13500
spec 13432 13321 13433
spec 13501 13322 13502
* 13319 5362
* 17 5362
+ 13504 13505
* 13343 6395
* 112 6395
+ 13507 13508
= 13509 1
+ 13496 13505
+ 13498 13508
= 13512 13499
= 13508 1
+ 5418 13318
+ 5420 13342
= 13516 13390
refl 13515
law 13518
subst 13517 5418 17 5423 13519
spec 5429 112 5437
subst 13514 13515 13322 13520 13521
refl 13511
law 13523
subst 13513 13505 13322 13522 13524
+ 1 13508
= 13509 13526
= 13507 1
* 13319 51
* 13319 112
+ 13529 13530
* 13343 51
* 13343 127
+ 13532 13533
= 13534 1
+ 13319 13530
+ 13343 13533
= 13537 13371
= 13533 1
* 13318 112
* 1 13540
* 13342 127
* 5 13542
= 13543 59
* 13342 1
* 112 5432
= 13545 13546
* 5431 1
* 127 59
= 13548 13549
all 13550
spec 86 17 1473
spec 13551 112 13552
spec 13547 112 13553
refl 13541
law 13555
subst 13544 13540 13320 13554 13556
* 13343 1
* 5 13545
= 13558 13559
spec 85 13318 13185
spec 13560 112 13561
subst 13539 13541 13321 13557 13562
refl 13536
law 13564
subst 13538 13530 13321 13563 13565
+ 1 13533
= 13534 13567
spec 53 13319 1473
refl 13531
law 13570
subst 13568 13529 13319 13569 13571
subst 13535 13536 13496 13566 13572
* 13343 287
+ 13532 13558
= 13574 13575
* 13427 8
* 13427 5
* 13427 1
+ 13578 13579
= 13577 13580
all 13581
spec 74 13319 1473
spec 13582 51 13583
spec 13576 112 13584
subst 13528 13531 13496 13573 13585
refl 13506
law 13587
subst 13527 13504 13496 13586 13588
subst 13510 13511 13497 13525 13589
* 13473 1
+ 13558 418
= 13591 13592
* 13428 1
+ 13579 59
= 13594 13595
all 13596
spec 80 13319 1473
spec 13597 17 13598
spec 13593 5362 13599
subst 13495 13506 13497 13590 13600
subst 13495 13497 13335 13503 13601
refl 13492
law 13603
subst 13494 13486 13335 13602 13604
+ 1 13489
= 13490 13606
= 13488 1
* 64 51
* 64 112
+ 13609 13610
* 13339 51
* 13339 127
+ 13612 13613
= 13614 1
+ 64 13610
+ 13339 13613
= 13617 13357
* 13339 1
* 5 70
= 13619 13620
spec 85 5 13185
spec 13621 112 13622
refl 13616
law 13624
subst 13618 13610 13317 13623 13625
+ 1 13613
= 13614 13627
spec 53 64 1473
refl 13611
law 13630
subst 13628 13609 64 13629 13631
subst 13615 13616 13477 13626 13632
* 13339 287
+ 13612 13619
= 13634 13635
* 13318 8
* 13318 5
* 13318 1
+ 13638 13639
= 13637 13640
all 13641
spec 74 64 1473
spec 13642 51 13643
spec 13636 112 13644
subst 13608 13611 13477 13633 13645
refl 13487
law 13647
subst 13607 13485 13477 13646 13648
subst 13491 13492 13478 13605 13649
* 13474 1
+ 13619 13591
= 13651 13652
* 13384 1
+ 13639 59
= 13654 13655
all 13656
spec 80 64 1473
spec 13657 13470 13658
spec 13653 5362 13659
subst 13476 13487 13478 13650 13660
subst 13476 13478 13337 13484 13661
* 13471 239
* 13474 705
= 13664 13651
= 705 1
= 1 6457
= 6457 1
= 6932 193
add0 112
law 13670
refl 5384
law 13672
subst 13669 5383 112 13671 13673
addS 112 0
law 13675
subst 13668 5384 239 13674 13676
refl 5378
law 13678
subst 13667 5378 239 13677 13679
subst 13666 5378 5362 6878 13680
refl 13663
law 13682
subst 13665 239 5362 13681 13683
* 1 705
= 13330 13685
= 13329 1
+ 64 13319
+ 13688 17
+ 13339 13343
+ 13690 1
+ 13339 13371
= 13691 13692
spec 13463 13319 13464
spec 13693 17 13694
= 13329 5094
= 13328 1
* 1 13381
* 5 25
+ 13339 59
= 13699 13700
spec 73 5 12777
spec 13701 13318 13702
= 13328 59
= 13312 1
= 13312 42
= 5432 13180
spec 66 112 1473
spec 13707 17 13708
refl 592
law 13710
subst 13706 503 13318 13709 13711
subst 13705 13384 13381 13393 13712
refl 595
law 13714
subst 13704 592 13381 13713 13715
subst 13697 13698 13688 13703 13716
refl 596
law 13718
subst 13696 595 13688 13717 13719
subst 13687 13689 13471 13695 13720
refl 597
law 13722
subst 13686 596 13471 13721 13723
subst 13469 13663 13472 13684 13724
subst 13469 13472 13337 13662 13725
refl 598
law 13727
subst 13468 597 13337 13726 13728
subst 13333 13338 13327 13467 13729
subst 13332 598 13327 13730 13728
+ 13321 13381
+ 13319 13732
+ 13317 13733
+ 64 13734
+ 17 13735
+ 17 13342
+ 13345 13737
+ 13343 13738
+ 13341 13739
+ 13339 13740
+ 112 13741
= 13742 1
+ 17 13734
+ 64 13744
+ 112 13740
+ 13339 13746
= 13747 13357
= 13746 1
+ 17 13733
+ 13317 13750
+ 112 13739
+ 13341 13752
= 13753 13364
= 13752 1
+ 17 13732
+ 13319 13756
+ 112 13738
+ 13343 13758
= 13759 13371
= 13758 1
+ 13321 13382
+ 112 13737
+ 13345 13763
= 13764 13378
refl 13762
law 13766
subst 13765 13382 13323 13383 13767
+ 112 13378
+ 13345 113
= 13769 13770
spec 5115 13321 5116
spec 13771 13381 13772
subst 13761 13762 13324 13768 13773
refl 13757
law 13775
subst 13760 13756 13324 13774 13776
+ 112 13371
+ 13343 113
= 13778 13779
spec 5115 13319 5116
spec 13780 13732 13781
subst 13755 13757 13325 13777 13782
refl 13751
law 13784
subst 13754 13750 13325 13783 13785
+ 112 13364
+ 13341 113
= 13787 13788
spec 5115 13317 5116
spec 13789 13733 13790
subst 13749 13751 13326 13786 13791
refl 13745
law 13793
subst 13748 13744 13326 13792 13794
+ 112 13357
+ 13339 113
= 13796 13797
spec 5115 64 5116
spec 13798 13734 13799
subst 13743 13745 13327 13795 13800
= 13314 113
= 13313 1
+ 1 5863
+ 51 13804
* 13805 13381
* 5 127
+ 5 13807
+ 51 13808
* 13809 13737
= 13810 1
+ 13317 13496
+ 64 13812
+ 13381 13813
+ 13341 13498
+ 13339 13815
+ 13737 13816
= 13817 1
+ 13321 13318
+ 13319 13819
+ 13317 13820
+ 64 13821
+ 5 13822
+ 13345 13342
+ 13343 13824
+ 13341 13825
+ 13339 13826
+ 17 13827
= 13828 1
+ 5 13821
+ 64 13830
+ 17 13826
+ 13339 13832
= 13833 13357
= 13832 1
+ 5 13820
+ 13317 13836
+ 17 13825
+ 13341 13838
= 13839 13364
= 13838 1
+ 5 13819
+ 13319 13842
+ 17 13824
+ 13343 13844
= 13845 13371
+ 17 13378
+ 13345 25
= 13847 13848
spec 8682 13321 8683
spec 13849 13318 13850
refl 13843
law 13852
subst 13846 13842 13732 13851 13853
+ 17 13371
+ 13343 25
= 13855 13856
spec 8682 13319 8683
spec 13857 13819 13858
subst 13841 13843 13733 13854 13859
refl 13837
law 13861
subst 13840 13836 13733 13860 13862
+ 17 13364
+ 13341 25
= 13864 13865
spec 8682 13317 8683
spec 13866 13820 13867
subst 13835 13837 13734 13863 13868
refl 13831
law 13870
subst 13834 13830 13734 13869 13871
+ 17 13357
+ 13339 25
= 13873 13874
spec 8682 64 8683
spec 13875 13821 13876
subst 13829 13831 13735 13872 13877
+ 13318 13813
+ 5 13879
+ 13342 13816
+ 17 13881
= 13882 25
= 13881 1
+ 13318 13812
+ 64 13885
+ 13342 13815
+ 13339 13887
= 13888 13357
= 13887 1
+ 13318 13496
+ 13317 13891
+ 13342 13498
+ 13341 13893
= 13894 13364
= 13893 1
+ 13318 13321
+ 13319 13897
+ 13342 13345
+ 13343 13899
= 13900 13371
spec 13391 13321 13392
refl 13898
law 13903
subst 13901 13897 13819 13902 13904
+ 13342 13371
+ 13343 13389
= 13906 13907
+ 12570 8
+ 12570 1
+ 5 13910
= 13909 13911
all 13912
spec 34 13318 1473
spec 13913 13319 13914
spec 13908 13321 13915
subst 13896 13898 13820 13905 13916
refl 13892
law 13918
subst 13895 13891 13820 13917 13919
+ 13342 13364
+ 13341 13389
= 13921 13922
spec 13913 13317 13914
spec 13923 13496 13924
subst 13890 13892 13821 13920 13925
refl 13886
law 13927
subst 13889 13885 13821 13926 13928
+ 13342 13357
+ 13339 13389
= 13930 13931
spec 13913 64 13914
spec 13932 13812 13933
subst 13884 13886 13822 13929 13934
refl 13880
law 13936
subst 13883 13879 13822 13935 13937
+ 13737 1
+ 17 13389
= 13939 13940
spec 8106 13318 8107
spec 13941 13813 13942
subst 13818 13880 13823 13938 13943
subst 13818 13823 13735 13878 13944
* 51 13381
* 13804 13381
+ 13946 13947
* 51 13737
* 13808 13737
+ 13949 13950
= 13951 1
+ 13381 13947
+ 13737 13950
= 13954 13939
= 13950 1
+ 13317 13321
+ 13688 13957
+ 13341 13345
+ 13690 13959
= 13960 1
+ 13319 13957
+ 64 13962
+ 13343 13959
+ 13339 13964
= 13965 13357
+ 13343 13364
+ 13341 13371
= 13967 13968
+ 13427 1
+ 5 13970
= 13430 13971
all 13972
spec 34 13319 1473
spec 13973 13317 13974
spec 13969 13321 13975
refl 13963
law 13977
subst 13966 13962 13812 13976 13978
spec 13693 13957 13694
subst 13961 13963 13813 13979 13980
* 5863 13381
+ 13698 13982
* 5 13737
* 13807 13737
+ 13984 13985
= 13986 1
+ 13688 13982
+ 13690 13985
= 13989 13691
= 13985 1
* 5863 5
* 5863 13318
+ 13992 13993
* 13807 17
* 13807 13342
+ 13995 13996
= 13997 1
+ 13317 13993
+ 13341 13996
= 14000 13364
= 13996 1
* 112 13318
* 1 14003
* 127 13342
* 5 14005
= 14006 59
= 14005 1
* 503 112
* 13311 127
= 14010 13180
refl 14009
law 14012
subst 14011 503 13318 13709 14013
= 1 14010
* 13311 1
* 127 418
= 14016 14017
all 13201
spec 86 112 1473
spec 14019 17 14020
spec 14018 112 14021
subst 14015 14009 14003 14022 14013
subst 14008 14009 13540 14014 14023
subst 14008 13540 13320 13554 14024
refl 14004
law 14026
subst 14007 14003 13320 14025 14027
* 13807 1
* 5 5432
= 14029 14030
spec 85 112 13185
spec 14031 13318 14032
subst 14002 14004 13321 14028 14033
refl 13999
law 14035
subst 14001 13993 13321 14034 14036
+ 1 13996
= 13997 14038
= 13995 1
* 1 148
* 5 146
= 14042 59
spec 13707 5 13708
refl 14041
law 14045
subst 14043 148 13316 14044 14046
spec 14031 5 14032
subst 14040 14041 13317 14047 14048
refl 13994
law 14050
subst 14039 13992 13317 14049 14051
subst 13998 13999 13957 14037 14052
* 13807 25
+ 13995 14029
= 14054 14055
* 17 519
* 14057 8
* 14057 5
* 14057 1
+ 14059 14060
= 14058 14061
all 14062
spec 74 5863 1473
spec 14063 5 14064
spec 14056 13318 14065
subst 13991 13994 13957 14053 14066
refl 13988
law 14068
subst 13990 13982 13957 14067 14069
+ 1 13985
= 13986 14071
refl 13983
law 14073
subst 14072 13698 13688 13703 14074
subst 13987 13988 13958 14070 14075
* 13808 1
+ 59 14029
= 14077 14078
spec 79 5863 12803
spec 14079 13381 14080
subst 13956 13983 13958 14076 14081
subst 13956 13958 13813 13981 14082
refl 13953
law 14084
subst 13955 13947 13813 14083 14085
+ 1 13950
= 13951 14087
= 13949 1
* 51 13318
+ 5469 14090
* 51 13342
+ 5446 14092
= 14093 1
+ 5 14090
+ 17 14092
= 14096 25
spec 56 13318 1473
refl 14095
law 14099
subst 14097 14090 13318 14098 14100
+ 1 14092
= 14093 14102
refl 14091
law 14104
subst 14103 5469 5 8786 14105
subst 14094 14095 13381 14101 14106
* 51 25
+ 5446 55
= 14108 14109
spec 5472 5 5473
spec 14110 13318 14111
subst 14089 14091 13381 14107 14112
refl 13948
law 14114
subst 14088 13946 13381 14113 14115
subst 13952 13953 13814 14086 14116
* 13809 1
+ 55 14077
= 14118 14119
spec 5487 13804 5488
spec 14120 13381 14121
subst 13811 13948 13814 14117 14122
subst 13811 13814 13735 13945 14123
* 13805 592
* 13809 13312
= 14126 14118
refl 14125
law 14128
subst 14127 592 13381 13713 14129
* 1 13312
= 13313 14131
= 809 1
+ 13804 51
+ 13808 51
= 14135 1
+ 51 5863
+ 1 14137
spec 5240 5863 5242
+ 5863 51
+ 1 14140
+ 13807 51
+ 5 14142
= 14143 8
+ 13807 1
+ 1 13807
= 14145 14146
spec 15 5863 1473
spec 14147 51 14148
refl 14141
law 14150
subst 14144 14140 14137 14149 14151
+ 13808 1
+ 5 14145
= 14153 14154
spec 22 5863 5275
spec 14155 51 14156
subst 14136 14141 14138 14152 14157
subst 14136 14138 13805 14139 14158
s 13804
= 1 14135
+ 13804 0
s 14162
+ 13808 0
s 14164
= 14165 193
add0 13804
law 14167
refl 14163
law 14169
subst 14166 14162 13804 14168 14170
addS 13804 0
law 14172
subst 14136 14163 14160 14171 14173
refl 14134
law 14175
subst 14161 14134 14160 14174 14176
= 809 193
= 712 1
* 6395 5
= 14180 1
+ 5469 5431
= 14182 1
+ 1 418
+ 5 5431
= 14185 8
spec 13707 1 13708
refl 14184
law 14188
subst 14186 418 5863 14187 14189
+ 1 5431
= 14182 14191
refl 5482
law 14193
subst 14192 55 1 13246 14194
subst 14183 14184 13804 14190 14195
* 6395 1
+ 55 5432
= 14197 14198
spec 5487 112 5488
spec 14199 1 14200
subst 14181 5482 13804 14196 14201
= 712 64
refl 374
law 14204
subst 14203 239 5362 13681 14205
subst 14179 5481 13804 14202 14206
refl 591
law 14208
subst 14178 374 13804 14207 14209
subst 14133 14160 14134 14177 14210
subst 14133 14134 13805 14159 14211
refl 593
law 14213
subst 14132 591 13805 14212 14214
subst 13803 14125 13806 14130 14215
subst 13803 13806 13735 14124 14216
refl 594
law 14218
subst 13802 593 13735 14217 14219
subst 13315 13736 13327 13801 14220
subst 13315 13327 598 13731 14221
gen 14222
gen 14223
gen 14224
gen 14225
mp 603 13310 14226
intro 14227
imp 391 12113
all 14229
imp 14230 89
all 14231
imp 14232 89
imp 204 14233
all 14234
spec 14234 1 1473
spec 92 1 1473
mp 92 14236 14237
intro 14238
imp 373 12113
all 14240
imp 14241 89
all 14242
imp 14243 89
imp 219 14244
imp 14234 14245
all 14246
imp 2169 581
all 14248
imp 14249 89
all 14250
imp 14251 89
imp 97 14252
ind 14234
* 6 112
s 14255
* 14256 1
* 461 0
s 14258
= 14257 14259
imp 14260 89
all 14261
imp 14262 89
imp 2169 14263
all 14264
spec 14250 0 1473
imp 97 186
imp 2175 14267
spec 2277 0 2278
spec 14268 1 14269
mp 2169 14270 1473
spec 97 1 1473
mp 97 14271 14272
mp 180 4902 14273
intro 14274
dne 14275
intro 14276
gen 14277
mp 14265 14266 14278
intro 14279
intro 14280
mp 14253 14254 14281
spec 11344 5 11345
mp 102 14283 11347
mp 219 14284 1473
mp 204 1473 14285
* 10837 17
s 14287
= 12123 14288
imp 14289 89
all 14290
imp 14291 89
imp 2392 14292
all 14293
imp 14294 89
all 14295
imp 14296 89
* 535 5
= 14298 12316
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
* 661 5
= 14305 12327
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 1812 14312
imp 12255 14313
imp 10835 14314
imp 10828 14315
imp 9259 10885
imp 362 14317
all 14318
* 828 5
s 12352
= 14320 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 219 14328
imp 2073 14329
imp 14319 14330
imp 10881 14331
all 14332
= 287 666
imp 14334 89
all 14335
imp 14336 89
= 59 833
imp 14338 89
all 14339
imp 14340 89
imp 518 14341
imp 362 14342
all 14343
* 861 5
* 10136 1
s 14346
= 14345 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
all 14352
imp 14353 89
imp 219 14354
imp 530 14355
imp 14344 14356
imp 14337 14357
all 14358
all 14359
spec 551 112 1473
spec 14360 17 14361
spec 14333 17 14362
spec 14316 5 14363
mp 514 14364 1473
mp 526 14365 1473
mp 7984 14366 8030
mp 883 14367 1473
* 12457 17
s 14369
= 12489 14370
imp 14371 89
all 14372
imp 14373 89
imp 7003 14374
all 14375
imp 14376 89
all 14377
imp 14378 89
= 7 1231
imp 14380 89
all 14381
imp 14382 89
* 11101 1
* 11132 17
s 14385
= 14384 14386
imp 14387 89
all 14388
imp 14389 89
imp 14383 14390
all 14391
imp 14392 89
all 14393
imp 14394 89
* 127 14370
+ 14396 17
* 12457 14397
s 14398
= 12489 14399
imp 14400 89
all 14401
imp 14402 89
imp 7003 14403
all 14404
* 17 12316
+ 14406 1
spec 14393 14407 1473
* 861 1
= 14409 5
imp 14410 89
all 14411
imp 14412 89
s 12562
* 12172 14414
* 112 14414
+ 14416 5
* 10837 14417
s 14418
= 1 14399
* 12457 1
s 14421
* 127 14422
+ 14423 1
* 12457 14424
s 14425
* 12459 14422
= 14426 14427
* 11132 1
s 14429
* 5 14430
+ 14431 1
* 11132 14432
s 14433
* 11132 5
s 14435
* 14436 14430
= 14434 14437
all 14438
spec 562 10837 1473
spec 14439 112 14440
spec 14428 5 14441
refl 14419
law 14443
subst 14420 14419 14415 14442 14444
imp 7024 89
* 12459 14370
= 12489 14447
imp 14448 89
all 14449
imp 14450 89
* 11132 519
s 14452
= 14409 14453
imp 14454 89
all 14455
imp 14456 89
* 14453 5
= 14409 14458
imp 14459 89
all 14460
imp 14461 89
imp 14457 14462
= 12409 17
imp 14464 89
all 14465
imp 14466 89
= 12409 69
imp 14468 89
all 14469
imp 14470 89
imp 14467 14471
all 14472
* 193 659
s 14474
spec 429 14475 1473
spec 14473 12172 14476
spec 14463 14414 14477
= 7 519
imp 14479 89
all 14480
imp 14481 89
= 14384 14453
imp 14483 89
all 14484
imp 14485 89
imp 12486 14486
spec 14487 1 1473
spec 210 1 1473
spec 209 127 14489
spec 267 127 5155
mp 7003 14491 1473
mp 2030 14490 14492
mp 14446 14493 1473
mp 14482 14488 14494
mp 12493 14478 14495
mp 14451 1473 14496
intro 14497
* 11132 112
s 14499
* 14453 14500
= 14384 14501
imp 14502 89
all 14503
imp 14504 89
subst 7582 1 127 1473 7596
* 1231 833
s 14507
* 14508 1
= 14509 5
imp 14510 89
all 14511
imp 14512 89
* 14414 12172
= 1 14447
* 12459 1
* 1 12459
= 14516 14517
spec 66 12172 1473
spec 14518 14414 14519
refl 14415
law 14521
subst 14515 14415 14514 14520 14522
* 10106 1
= 14524 14370
imp 14525 89
all 14526
imp 14527 89
= 14509 14500
imp 14529 89
all 14530
imp 14531 89
* 14500 5
= 14509 14533
imp 14534 89
all 14535
imp 14536 89
imp 14532 14537
* 1336 866
s 14539
* 14540 1
= 14541 17
imp 14542 89
all 14543
imp 14544 89
= 14541 69
imp 14546 89
all 14547
imp 14548 89
imp 14545 14549
all 14550
spec 429 10077 1473
spec 14551 14414 14552
spec 14538 12172 14553
* 10077 17
= 14555 14414
spec 14526 17 1473
mp 14556 14557 1473
intro 14558
mp 14528 14554 14559
subst 14513 14514 14415 14523 14560
subst 14505 127 1 14506 14561
mp 14451 1473 14562
intro 14563
mp 14446 14498 14564
intro 14565
dne 14566
subst 14413 14415 14419 14445 14567
intro 14568
gen 14569
mp 14405 14408 14570
intro 14571
mp 14395 1473 14572
intro 14573
gen 14574
mp 14301 1473 14575
intro 14576
dne 14577
mp 14379 1473 14578
intro 14579
gen 14580
mp 14304 14368 14581
intro 14582
dne 14583
mp 14297 1473 14584
intro 14585
gen 14586
mp 14232 14286 14587
intro 14588
dne 14589
intro 14590
intro 14591
gen 14592
mp 14247 14282 14593
mp 14235 14239 14594
intro 14595
intro 14596
gen 14597
gen 14598
mp 590 14228 14599
intro 14600
s 148
* 17 14602
+ 14603 5
* 112 14604
s 14605
= 14606 1
* 5 227
* 1 14608
* 1 17
+ 14610 13339
+ 14609 14611
+ 51 14612
s 503
* 14614 14602
= 1 14615
= 14615 1
+ 51 13339
+ 51 14610
* 14618 14619
+ 51 13318
+ 51 13316
* 14621 14622
= 14623 1
+ 14609 13339
+ 14619 14625
* 5 13320
+ 14627 13318
+ 14622 14628
= 14629 1
+ 14610 14625
+ 51 14631
+ 13316 14628
+ 51 14633
= 14634 287
+ 14627 1
+ 13316 14636
+ 13316 1
+ 14627 14638
= 14637 14639
+ 13340 8
+ 13340 1
+ 5 14642
= 14641 14643
all 14644
spec 34 14610 1473
spec 14645 14609 14646
spec 14640 13339 14647
refl 14632
law 14649
subst 14635 14631 14612 14648 14650
+ 14622 1
+ 51 14638
= 14652 14653
spec 4203 14610 4204
spec 14654 14625 14655
subst 14630 14632 14613 14651 14656
* 51 14619
* 13339 14619
+ 14658 14659
* 51 14622
* 13318 14622
+ 14661 14662
= 14663 1
+ 14619 14659
+ 14622 14662
= 14666 14652
= 14662 1
+ 13339 14609
+ 13318 1
+ 1 13318
= 14670 14671
spec 15 13339 1473
spec 14672 14609 14673
* 13339 14610
+ 13612 14675
* 13318 51
* 13318 13316
+ 14677 14678
= 14679 1
+ 13339 14675
+ 13318 14678
= 14682 14670
= 14678 1
* 1 227
* 5 14685
* 5 911
* 17 14687
= 14688 1
* 64 227
spec 13621 227 13622
* 59 227
* 69 911
* 1 911
= 14693 14694
= 70 14610
spec 66 5 1473
spec 14696 1 14697
refl 14692
law 14699
subst 14695 59 64 14698 14700
= 1 14693
* 148 1
* 112 59
= 14703 14704
all 14705
spec 86 5 1473
spec 14706 1 14707
spec 84 227 14708
subst 14702 14692 14686 14709 14700
subst 14689 14692 14690 14701 14710
subst 14689 14690 14609 14691 14711
* 17 14610
* 5 14713
* 112 13316
* 17 14715
= 14716 70
= 14715 1
* 14610 17
* 13316 1
* 5 418
= 14720 14721
spec 85 17 13185
spec 14722 17 14723
* 70 17
* 148 112
= 14726 5863
= 418 5863
spec 66 17 1473
spec 14728 1 14729
refl 14725
law 14731
subst 14727 70 14610 14730 14732
= 1 14726
spec 13551 1 13552
spec 14705 17 14735
subst 14734 14725 14713 14736 14732
subst 14718 14725 14719 14733 14737
subst 14718 14719 14685 14724 14738
refl 14714
law 14740
subst 14717 14713 14685 14739 14741
* 17 418
= 13639 14743
spec 14706 17 14707
spec 14744 14610 14745
subst 14684 14714 14686 14742 14746
subst 14684 14686 14609 14712 14747
refl 14681
law 14749
subst 14683 14675 14609 14748 14750
+ 1 14678
= 14679 14752
spec 53 13339 1473
refl 14676
law 14755
subst 14753 13612 13339 14754 14756
subst 14680 14681 14669 14751 14757
* 13318 287
+ 14677 13639
= 14759 14760
* 13342 8
* 13342 5
+ 14763 13545
= 14762 14764
all 14765
spec 74 13339 1473
spec 14766 51 14767
spec 14761 14610 14768
subst 14668 14676 14669 14758 14769
subst 14668 14669 14625 14674 14770
refl 14665
law 14772
subst 14667 14659 14625 14771 14773
+ 1 14662
= 14663 14775
= 14661 1
* 51 14610
+ 288 14778
* 51 13316
+ 288 14780
= 14781 1
+ 51 14778
+ 51 14780
= 14784 287
spec 56 14610 1473
refl 14783
law 14787
subst 14785 14778 14610 14786 14788
+ 1 14780
= 14781 14790
refl 14779
law 14792
subst 14791 288 51 5460 14793
subst 14782 14783 14619 14789 14794
spec 5467 14610 5474
subst 14777 14779 14619 14795 14796
refl 14660
law 14798
subst 14776 14658 14619 14797 14799
subst 14664 14665 14626 14774 14800
* 14621 1
+ 55 13639
= 14802 14803
spec 5487 13339 5488
spec 14804 14619 14805
subst 14624 14660 14626 14801 14806
subst 14624 14626 14613 14657 14807
* 14618 553
* 14621 14602
= 14810 14802
= 14602 1
+ 14610 51
+ 1 13316
= 14638 14814
spec 15 14610 1473
spec 14815 51 14816
s 14610
+ 13316 51
= 1 14819
= 14819 1
+ 14610 0
s 14822
+ 13316 0
s 14824
= 14825 193
add0 14610
law 14827
refl 14823
law 14829
subst 14826 14822 14610 14828 14830
addS 14610 0
law 14832
subst 14821 14823 14818 14831 14833
refl 14813
law 14835
subst 14820 14813 14818 14834 14836
= 14602 193
refl 553
law 14839
subst 14838 70 14610 14730 14840
subst 14812 14818 14813 14837 14841
subst 14812 14813 14619 14817 14842
refl 14809
law 14844
subst 14811 553 14619 14843 14845
* 1 14602
= 14615 14847
= 14614 1
+ 13339 51
spec 14672 51 14673
s 13339
+ 13318 51
= 1 14853
= 14853 1
+ 13339 0
s 14856
+ 13318 0
s 14858
= 14859 193
add0 13339
law 14861
refl 14857
law 14863
subst 14860 14856 13339 14862 14864
addS 13339 0
law 14866
subst 14855 14857 14852 14865 14867
refl 14850
law 14869
subst 14854 14850 14852 14868 14870
= 14614 193
spec 14728 5 14729
refl 558
law 14874
subst 14872 69 13339 14873 14875
subst 14849 14852 14850 14871 14876
subst 14849 14850 14618 14851 14877
refl 559
law 14879
subst 14848 558 14618 14878 14880
subst 14617 14809 14620 14846 14881
subst 14617 14620 14613 14808 14882
subst 14616 559 14613 14883 14880
+ 14612 51
+ 13316 13318
+ 14627 14886
+ 14887 51
= 14888 1
+ 51 14611
+ 14609 14890
+ 14627 287
+ 51 14636
= 14892 14893
* 17 13344
+ 14895 8
+ 14895 1
+ 5 14897
= 14896 14898
all 14899
spec 34 14609 1473
spec 14900 51 14901
spec 14894 14611 14902
+ 14611 51
+ 14609 14904
+ 14886 51
+ 14627 14906
= 14907 14636
= 14906 1
+ 14610 14618
+ 13316 287
= 14911 14653
spec 14645 51 14646
spec 14912 13339 14913
+ 14610 14850
+ 13316 14853
= 14916 14638
refl 14915
law 14918
subst 14917 14850 14618 14851 14919
+ 14886 1
+ 13316 14670
= 14921 14922
+ 13340 5
+ 14924 1
= 14925 14641
all 14926
spec 23 14610 1473
spec 14927 13339 14928
spec 14923 51 14929
subst 14909 14915 14910 14920 14930
subst 14909 14910 14890 14914 14931
refl 14905
law 14933
subst 14908 14904 14890 14932 14934
+ 14887 1
+ 14627 14921
= 14936 14937
+ 14895 5
+ 14939 1
= 14940 14896
all 14941
spec 23 14609 1473
spec 14942 14611 14943
spec 14938 51 14944
subst 14889 14905 14891 14935 14945
subst 14889 14891 14613 14903 14946
s 14612
= 1 14888
+ 14612 0
s 14950
+ 14887 0
s 14952
= 14953 193
add0 14612
law 14955
refl 14951
law 14957
subst 14954 14950 14612 14956 14958
addS 14612 0
law 14960
subst 14889 14951 14948 14959 14961
refl 14885
law 14963
subst 14949 14885 14948 14962 14964
= 14606 193
= 14605 1
* 1 13339
+ 14968 5
+ 1 14969
* 17 14970
* 5 13318
+ 14972 17
+ 5 14973
* 112 14974
= 14975 1
* 17 14969
+ 70 14977
* 112 14973
+ 148 14979
= 14980 1
+ 14610 14977
+ 13316 14979
= 14983 14638
= 14979 1
* 17 14968
+ 14986 69
* 112 14972
+ 14988 503
= 14989 1
+ 14609 69
+ 14627 503
= 14992 14636
refl 14991
law 14994
subst 14993 69 13339 14873 14995
+ 1 503
= 14989 14997
= 14988 1
* 17 13339
* 1 15000
* 5 14003
= 15002 59
= 14003 1
* 13339 17
spec 14744 17 14745
* 69 17
= 14009 5863
refl 15007
law 15009
subst 15008 69 13339 14873 15010
= 1 14009
* 503 1
* 112 70
= 15013 15014
spec 13551 5 13552
spec 15015 17 15016
subst 15012 15007 15000 15017 15010
subst 15004 15007 15005 15011 15018
subst 15004 15005 14608 15006 15019
refl 15001
law 15021
subst 15003 15000 14608 15020 15022
* 14610 13339
spec 14722 13339 14723
* 70 13339
* 148 13318
= 15027 13319
refl 15026
law 15029
subst 15028 70 14610 14730 15030
= 1 15027
spec 14705 13339 14735
subst 15032 15026 14986 15033 15030
subst 14999 15026 15024 15031 15034
subst 14999 15024 15001 15025 15035
subst 14999 15001 14609 15023 15036
refl 14987
law 15038
subst 14998 14986 14609 15037 15039
subst 14990 14991 14625 14996 15040
+ 14972 1
* 112 15042
+ 14988 418
= 15043 15044
spec 5435 14968 5436
spec 15045 5 15046
subst 14985 14987 14625 15041 15047
refl 14982
law 15049
subst 14984 14977 14625 15048 15050
+ 1 14979
= 14980 15052
refl 14978
law 15054
subst 15053 70 14610 14730 15055
subst 14981 14982 14631 15051 15056
spec 5435 1 5436
spec 8770 14969 15058
subst 14976 14978 14631 15057 15059
subst 14976 14631 14612 14648 15060
= 14605 418
= 14604 1
+ 14969 1
+ 14973 5
= 15065 1
+ 14968 13
+ 14972 8
+ 5 15042
= 15068 15069
* 17 13342
+ 15071 8
+ 15071 1
+ 5 15073
= 15072 15074
all 15075
spec 34 14968 1473
spec 15076 1 15077
spec 15070 5 15078
+ 14968 8
+ 14972 18
= 15081 15042
refl 15080
law 15083
subst 15082 8 13 12906 15084
+ 14973 1
+ 14972 25
= 15086 15087
+ 15071 5
+ 15089 1
= 15090 15072
all 15091
spec 23 14968 1473
spec 15092 5 15093
spec 15088 1 15094
subst 15066 15080 15067 15085 15095
subst 15066 15067 14970 15079 15096
= 14604 13
= 14603 1
* 5 14619
* 17 14622
= 15101 1
+ 5 14968
spec 8813 14968 8814
* 5 14610
+ 8758 15105
* 17 13316
+ 5418 15107
= 15108 1
+ 5 15105
+ 17 15107
= 15111 25
= 15107 1
* 64 17
spec 13621 17 13622
* 59 17
* 69 112
= 15117 5863
refl 15116
law 15119
subst 15118 59 64 14698 15120
= 1 15117
spec 84 17 14708
subst 15122 15116 15105 15123 15120
subst 15113 15116 15114 15121 15124
subst 15113 15114 14968 15115 15125
refl 15110
law 15127
subst 15112 15105 14968 15126 15128
+ 1 15107
= 15108 15130
refl 15106
law 15132
subst 15131 8758 5 8761 15133
subst 15109 15110 15103 15129 15134
spec 8767 14610 8773
subst 15102 15106 15103 15135 15136
subst 15102 15103 14969 15104 15137
= 14603 70
refl 554
law 15140
subst 15139 553 14619 14843 15141
subst 15099 15100 14969 15138 15142
refl 555
law 15144
subst 15098 554 14969 15143 15145
subst 15063 15064 14970 15097 15146
refl 556
law 15148
subst 15062 555 14970 15147 15149
subst 14967 14971 14612 15061 15150
refl 557
law 15152
subst 14966 556 14612 15151 15153
subst 14607 14948 14885 14965 15154
subst 14607 14885 14613 14947 15155
subst 14607 14613 559 14884 15156
gen 15157
gen 15158
gen 15159
mp 563 14601 15160
intro 15161
* 3098 5
* 10077 1
s 15164
= 15163 15165
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
all 15170
imp 15171 89
= 58 519
imp 15173 89
all 15174
spec 10834 193 1473
spec 368 1 1473
mp 368 15176 15177
imp 779 186
imp 10723 15179
spec 2277 17 2278
spec 15180 112 15181
+ 193 5
= 15183 17
spec 389 5 1473
+ 6 17
= 15186 1
+ 51 13
+ 168 5
= 1 15189
= 15189 1
+ 5360 5
= 15192 1
+ 51 18
= 15194 287
refl 4201
law 15196
subst 15195 8 13 12906 15197
spec 8748 1 8749
subst 15193 4201 15188 15198 15199
= 15189 13
refl 7
law 15202
subst 15201 6 4199 8832 15203
subst 15191 4200 15188 15200 15204
subst 15190 7 15188 15205 15203
+ 287 5
spec 4203 1 4204
spec 4202 5 15208
= 15186 42
= 6 1
spec 15 1 1473
spec 14 51 15212
= 1 8812
= 8812 1
s 7099
= 8819 193
add0 1
law 15218
refl 15216
law 15220
subst 15217 7099 1 15219 15221
addS 1 0
law 15223
subst 15215 15216 193 15222 15224
refl 7279
law 15226
subst 15214 7279 193 15225 15227
subst 15211 7279 287 15213 15228
refl 15183
law 15230
subst 15210 193 287 15229 15231
subst 15187 15207 15188 15209 15232
subst 15187 15188 7 15206 15233
subst 15187 7 17 1473 15234
mp 15184 15185 15235
intro 15236
mp 391 15182 15237
mp 1020 15238 1473
mp 1812 15178 15239
* 10983 5
s 14524
= 15241 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
all 15247
imp 15248 89
* 3098 1
* 3097 3097
* 3097 15251
s 15252
= 15250 15253
imp 15254 89
all 15255
= 287 3097
imp 15257 89
all 15258
imp 15259 89
spec 501 531 1473
= 287 712
imp 15262 89
all 15263
imp 15264 89
imp 362 15265
imp 12263 15266
spec 416 168 1473
spec 15267 519 15268
mp 12259 15269 12294
mp 10881 15270 1473
mp 15260 15261 15271
* 707 833
s 15273
* 15274 5
s 14509
= 15275 15276
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
* 705 17
* 705 10982
* 15284 15285
+ 15286 5
* 10983 15287
= 15288 15242
imp 15289 89
all 15290
imp 15291 89
* 239 5
* 239 3097
* 15293 15294
+ 15295 1
spec 15281 15296 1473
* 3098 15296
* 10077 15295
s 15299
= 15298 15300
spec 15290 15295 1473
= 15288 1
* 3098 15295
+ 15304 15250
* 10983 15286
+ 15306 15241
= 15307 1
+ 15304 15253
* 10982 10982
* 10982 15310
s 15311
+ 15306 15312
= 15313 1
* 660 15295
s 15315
+ 15304 15316
* 2556 15286
s 15318
+ 15306 15319
= 15320 1
+ 3098 660
* 15322 15295
s 15323
+ 10983 2556
* 15325 15286
s 15326
* 1 15286
s 15328
= 15327 15329
= 1 10106
= 10106 1
+ 239 168
* 15333 659
s 15334
+ 705 239
* 15336 666
s 15337
= 15338 1
+ 3097 660
s 15340
= 1 15325
+ 10983 1
+ 10982 1
s 15344
= 15343 15345
spec 11 3097 1473
spec 15346 660 15347
refl 15322
law 15349
subst 15342 15322 15341 15348 15350
= 15338 193
* 15336 1
+ 715 374
= 15353 15354
+ 707 5
* 15356 1
+ 11563 59
= 15357 15358
all 15359
spec 80 239 1473
spec 15360 168 15361
spec 15355 659 15362
refl 15335
law 15364
subst 15352 15334 15340 15363 15365
subst 15339 15341 15322 15351 15366
* 1 666
s 15368
= 10106 15369
+ 239 17
s 15371
= 1 15336
addS 239 17
law 15374
refl 15333
law 15376
subst 15373 15333 15372 15375 15377
= 707 193
+ 705 112
= 1 15380
refl 15371
law 15382
subst 15381 15371 127 1473 15383
subst 15379 127 15371 15384 8641
subst 6928 15372 15333 15378 15385
refl 10077
law 15387
subst 15370 705 15333 15386 15388
subst 15332 15335 15322 15367 15389
subst 15331 10077 15322 15390 15388
refl 15324
law 15392
subst 15330 15322 10077 15391 15393
+ 15304 15315
s 15395
+ 15306 15318
s 15397
= 15398 193
= 1 15326
* 15325 1
* 10983 1
* 2556 1
+ 15402 15403
= 15401 15404
+ 15274 5
* 15406 1
* 15274 1
+ 15408 59
= 15407 15409
all 15410
spec 80 3098 1473
spec 15411 660 15412
spec 15405 15295 15413
refl 15323
law 15415
subst 15400 15323 15395 15414 15416
refl 15396
law 15418
subst 15399 15395 15323 15417 15419
addS 15304 15315
law 15421
subst 15321 15396 15324 15420 15422
subst 15321 15324 15300 15394 15423
+ 15306 193
= 15313 15425
= 1 15318
= 15318 1
* 168 15293
* 659 15294
* 15429 15430
* 666 15285
* 1 15432
= 15433 15311
* 239 15284
= 1 15435
= 15435 1
* 168 5
* 239 15438
* 239 17
* 705 15440
= 15441 715
refl 15439
law 15443
subst 15442 15438 659 1473 15444
+ 14972 13316
+ 13339 15446
+ 5 15447
= 1 15441
= 15441 1
+ 5 13339
* 5362 15451
* 6395 13322
= 15453 1
+ 15451 15446
+ 13322 1
+ 17 14670
= 15456 15457
spec 8106 13339 8107
spec 15458 15446 15459
* 51 15451
* 112 15451
+ 15461 15462
* 51 13322
* 127 13322
+ 15464 15465
= 15466 1
+ 15451 15462
+ 13322 15465
= 15469 15456
= 15465 1
+ 13316 14972
+ 1 13340
= 14642 15473
spec 15 13316 1473
spec 15474 14972 15475
* 112 13339
+ 148 15477
* 127 13318
+ 146 15479
= 15480 1
+ 13316 15477
+ 13340 15479
= 15483 14642
= 15479 1
* 5 503
* 17 13311
= 15487 70
refl 15486
law 15489
subst 15488 503 13318 13709 15490
* 13316 17
* 13340 1
* 17 5432
= 15493 15494
spec 14706 112 14707
spec 15495 17 15496
* 148 17
* 146 112
= 15499 5863
refl 15498
law 15501
subst 15500 148 13316 14044 15502
= 1 15499
* 146 1
* 127 70
= 15505 15506
spec 14019 5 14020
spec 15507 17 15508
subst 15504 15498 15477 15509 15502
subst 15485 15498 15492 15503 15510
subst 15485 15492 15486 15497 15511
subst 15485 15486 14972 15491 15512
refl 15482
law 15514
subst 15484 15477 14972 15513 15515
+ 1 15479
= 15480 15517
refl 15478
law 15519
subst 15518 148 13316 14044 15520
subst 15481 15482 15472 15516 15521
* 127 25
+ 146 5432
= 15523 15524
* 519 8
+ 13189 12884
= 15526 15527
all 15528
spec 74 112 1473
spec 15529 5 15530
spec 15525 13339 15531
subst 15471 15478 15472 15522 15532
subst 15471 15472 15446 15476 15533
refl 15468
law 15535
subst 15470 15462 15446 15534 15536
+ 1 15465
= 15466 15538
= 15464 1
* 51 13339
+ 5469 15541
+ 5446 14090
= 15543 1
+ 5 15541
+ 17 14090
= 15546 25
spec 56 13339 1473
refl 15545
law 15549
subst 15547 15541 13339 15548 15550
+ 1 14090
= 15543 15552
refl 15542
law 15554
subst 15553 5469 5 8786 15555
subst 15544 15545 15451 15551 15556
spec 14110 13339 14111
subst 15540 15542 15451 15557 15558
refl 15463
law 15560
subst 15539 15461 15451 15559 15561
subst 15467 15468 15455 15537 15562
spec 14199 15451 14200
subst 15454 15463 15455 15563 15564
subst 15454 15455 15448 15460 15565
* 5362 15438
* 6395 15440
= 15568 14197
= 15440 1
* 5360 5
* 5362 17
= 15572 1
+ 5469 69
+ 5446 503
= 15575 1
+ 5 69
+ 17 503
= 15578 25
refl 15577
law 15580
subst 15579 69 13339 14873 15581
= 15575 14997
refl 15574
law 15584
subst 15583 5469 5 8786 15585
subst 15576 15577 15451 15582 15586
spec 5483 5 5489
subst 15573 15574 15451 15587 15588
= 15440 14610
refl 15438
law 15591
subst 15590 168 5360 5397 15592
subst 15570 15571 15451 15589 15593
refl 15567
law 15595
subst 15569 15438 15451 15594 15596
* 1 15440
= 15441 15598
subst 15599 239 5362 13681 15444
subst 15450 15567 15452 15597 15600
subst 15450 15452 15448 15566 15601
subst 15449 15439 15448 15602 15444
+ 5 13316
* 5360 15604
+ 17 13340
* 5362 15606
= 15607 1
+ 13339 14972
+ 15604 15609
+ 13318 15071
+ 15606 15611
= 15612 1
+ 13316 15609
+ 5 15614
+ 13340 15611
+ 17 15616
= 15617 25
= 15616 1
+ 13339 15472
+ 13340 15071
+ 13318 15621
= 15622 14670
refl 15620
law 15624
subst 15623 15472 15446 15476 15625
+ 13340 14670
+ 13318 14642
= 15627 15628
+ 13443 8
+ 13443 1
+ 5 15631
= 15630 15632
all 15633
spec 34 13316 1473
spec 15634 13339 15635
spec 15629 14972 15636
subst 15619 15620 15447 15626 15637
refl 15615
law 15639
subst 15618 15614 15447 15638 15640
+ 15606 1
+ 17 14642
= 15642 15643
spec 8106 13316 8107
spec 15644 15609 15645
subst 15613 15615 15448 15641 15646
* 51 15604
* 17 15604
+ 15648 15649
* 51 15606
* 112 15606
+ 15651 15652
= 15653 1
+ 15604 15649
+ 15606 15652
= 15656 15642
= 15652 1
+ 69 15107
* 112 13340
+ 503 15660
= 15661 1
+ 13339 15107
+ 13318 15660
= 15664 14670
= 15660 1
* 13339 112
spec 14744 112 14745
* 503 127
= 15669 13180
refl 15117
law 15671
subst 15670 69 13339 14873 15672
= 1 15669
spec 15015 112 15016
subst 15674 15117 15107 15675 15672
subst 15666 15117 15667 15673 15676
subst 15666 15667 14972 15668 15677
refl 15663
law 15679
subst 15665 15107 14972 15678 15680
+ 1 15660
= 15661 15682
refl 15659
law 15684
subst 15683 69 13339 14873 15685
subst 15662 15663 15609 15681 15686
* 112 25
+ 503 418
= 15688 15689
spec 5435 5 5436
spec 15690 13316 15691
subst 15658 15659 15609 15687 15692
refl 15655
law 15694
subst 15657 15649 15609 15693 15695
+ 1 15652
= 15653 15697
= 15651 1
+ 5469 14780
* 51 13340
+ 5446 15701
= 15702 1
+ 5 14780
+ 17 15701
= 15705 25
spec 56 13316 1473
refl 15704
law 15708
subst 15706 14780 13316 15707 15709
+ 1 15701
= 15702 15711
refl 15700
law 15713
subst 15712 5469 5 8786 15714
subst 15703 15704 15604 15710 15715
spec 14110 13316 14111
subst 15699 15700 15604 15716 15717
refl 15650
law 15719
subst 15698 15648 15604 15718 15720
subst 15654 15655 15610 15696 15721
spec 5483 15604 5489
subst 15608 15650 15610 15722 15723
subst 15608 15610 15448 15647 15724
* 5360 15293
* 5362 15284
= 15727 5481
= 15284 1
* 5362 5
* 6395 17
= 15731 1
+ 5469 148
+ 5446 146
= 15734 1
+ 5 148
+ 17 146
= 15737 25
refl 15736
law 15739
subst 15738 148 13316 14044 15740
+ 1 146
= 15734 15742
refl 15733
law 15744
subst 15743 5469 5 8786 15745
subst 15735 15736 15604 15741 15746
spec 14199 5 14200
subst 15732 15733 15604 15747 15748
= 15284 14610
refl 15293
law 15751
subst 15750 239 5362 13681 15752
subst 15729 15730 15604 15749 15753
refl 15726
law 15755
subst 15728 15293 15604 15754 15756
* 1 15284
= 15435 15758
refl 15429
law 15760
subst 15759 168 5360 5397 15761
subst 15437 15726 15605 15757 15762
subst 15437 15605 15448 15725 15763
subst 15437 15448 15439 15603 15764
subst 15437 15439 3097 15445 15765
subst 15436 15429 3097 15766 15761
* 10982 1
= 15768 15311
= 1 15432
= 15432 1
* 659 239
* 15772 3097
* 666 705
* 15774 10982
* 1 10982
= 15775 15776
* 666 1
= 15778 15368
spec 66 659 1473
spec 15779 239 15780
refl 15773
law 15782
subst 15777 15772 3097 15781 15783
= 1 15775
* 15774 1
* 666 715
= 15786 15787
* 833 5
* 15789 1
* 833 59
= 15790 15791
all 15792
spec 86 659 1473
spec 15793 239 15794
spec 15788 3097 15795
subst 15785 15773 15430 15796 15783
subst 15771 15773 15251 15784 15797
refl 15430
law 15799
subst 15770 15430 15251 15798 15800
refl 15252
law 15802
subst 15769 15251 15430 15801 15803
subst 15434 3097 15429 15767 15804
* 15284 1
* 2556 15806
* 15435 15778
= 15807 15808
* 10036 59
* 833 1
* 712 15811
= 15810 15812
all 15813
* 11560 59
* 10252 70
= 15815 15816
all 15817
all 15818
spec 509 168 1473
spec 15819 659 15820
spec 15814 15293 15821
spec 15809 15294 15822
subst 15428 15431 15252 15805 15823
refl 15315
law 15825
subst 15427 15315 15252 15824 15826
refl 15309
law 15828
subst 15426 15252 15315 15827 15829
subst 15314 15317 15300 15424 15830
+ 15306 1
= 15307 15832
refl 15305
law 15834
subst 15833 15250 15253 1473 15835
subst 15308 15309 15300 15831 15836
+ 15286 1
* 10983 15838
+ 15306 15402
= 15839 15840
* 15274 8
+ 15275 15408
= 15842 15843
all 15844
spec 74 3098 1473
spec 15845 15295 15846
spec 15841 1 15847
subst 15303 15305 15300 15837 15848
mp 15301 15302 15849
intro 15850
mp 15292 15297 15851
intro 15852
mp 15283 1473 15853
intro 15854
gen 15855
mp 15256 15272 15856
intro 15857
dne 15858
mp 15249 1473 15859
intro 15860
gen 15861
mp 15175 15240 15862
intro 15863
dne 15864
mp 15172 1473 15865
intro 15866
gen 15867
mp 218 1473 15868
intro 15869
dne 15870
intro 15871
intro 15872
intro 15873
intro 15874
gen 15875
gen 15876
gen 15877
gen 15878
mp 552 15162 15879
intro 15880
* 13311 69
= 15882 1
* 112 83
* 112 69
* 127 15885
= 15886 1
* 112 13620
* 146 148
= 1 15889
spec 15507 70 15508
refl 505
law 15892
subst 15890 505 15888 15891 15893
= 15886 5432
= 15885 1
* 17 148
= 1 15897
= 15897 1
= 15897 70
refl 13620
law 15901
subst 15900 70 14610 14730 15902
subst 15899 15105 14968 15126 15903
subst 15898 13620 14968 15904 15902
* 17 64
= 15477 1
* 1 69
= 15486 59
refl 15908
law 15910
subst 15909 69 13339 14873 15911
* 14610 5
spec 14722 5 14723
* 70 5
= 15498 14610
refl 15915
law 15917
subst 15916 70 14610 14730 15918
= 1 15498
spec 14705 5 14735
subst 15920 15915 15906 15921 15918
subst 15907 15915 15913 15919 15922
subst 15907 15913 15908 15914 15923
subst 15907 15908 14968 15912 15924
= 15885 418
refl 83
law 15927
subst 15926 59 64 14698 15928
subst 15896 15906 14968 15925 15929
subst 15896 14968 13620 15905 15930
refl 15884
law 15932
subst 15895 83 13620 15931 15933
subst 15887 15888 505 15894 15934
spec 14018 59 14021
subst 15883 15884 505 15935 15936
gen 15937
gen 15938
gen 15939
gen 15940
mp 510 15881 15941
intro 15942
spec 363 1 1473
mp 362 15944 1473
* 168 1
* 17 227
s 15947
= 15946 15948
imp 15949 89
all 15950
imp 15951 89
s 59
* 6 15953
= 15954 496
spec 15950 15953 1473
s 64
* 193 15957
* 1 1081
s 15959
= 15958 15960
subst 2938 5 193 1473 2940
s 6
* 6 5
s 15964
* 15963 15965
= 15966 1
+ 1081 15959
+ 1081 15968
+ 1081 15969
+ 1 15970
+ 1 15971
+ 1 15972
+ 51 15973
+ 51 15974
* 193 193
* 193 15976
s 15977
* 6 241
s 15979
= 1 15980
= 15980 1
+ 15974 51
+ 233 495
+ 233 15984
+ 233 15985
+ 5 15986
+ 5 15987
+ 5 15988
+ 51 15989
+ 15990 51
= 15991 1
+ 15973 51
+ 51 15993
+ 15989 51
+ 51 15995
= 15996 287
= 15995 1
+ 51 15972
+ 1 15999
spec 5240 15972 5242
+ 15972 51
+ 1 16002
+ 15988 51
+ 5 16004
= 16005 8
= 16004 1
+ 51 15971
+ 1 16008
spec 5240 15971 5242
+ 15971 51
+ 1 16011
+ 15987 51
+ 5 16013
= 16014 8
= 16013 1
+ 51 15970
+ 1 16017
spec 5240 15970 5242
+ 15970 51
+ 1 16020
+ 15986 51
+ 5 16022
= 16023 8
= 16022 1
+ 51 15969
+ 1081 16026
+ 233 287
+ 51 234
= 16028 16029
+ 227 8
+ 5 228
= 16031 16032
all 16033
spec 34 1081 1473
spec 16034 51 16035
spec 16030 15969 16036
+ 15969 51
+ 1081 16038
+ 15985 51
+ 233 16040
= 16041 234
= 16040 1
+ 51 15968
+ 1081 16044
spec 16030 15968 16036
+ 15968 51
+ 1081 16047
+ 15984 51
+ 233 16049
= 16050 234
= 16049 1
+ 51 15959
+ 1081 16053
spec 16030 15959 16036
+ 15959 51
+ 1081 16056
+ 495 51
+ 233 16058
= 16059 234
+ 495 1
+ 1 495
= 16061 16062
spec 15 15959 1473
spec 16063 51 16064
refl 16057
law 16066
subst 16060 16056 16053 16065 16067
+ 15984 1
+ 233 16061
= 16069 16070
+ 1383 1
= 16072 16031
all 16073
spec 23 1081 1473
spec 16074 15959 16075
spec 16071 51 16076
subst 16052 16057 16054 16068 16077
subst 16052 16054 16044 16055 16078
refl 16048
law 16080
subst 16051 16047 16044 16079 16081
+ 15985 1
+ 233 16069
= 16083 16084
spec 16074 15968 16075
spec 16085 51 16086
subst 16043 16048 16045 16082 16087
subst 16043 16045 16026 16046 16088
refl 16039
law 16090
subst 16042 16038 16026 16089 16091
+ 15986 1
+ 233 16083
= 16093 16094
spec 16074 15969 16075
spec 16095 51 16096
subst 16025 16039 16027 16092 16097
subst 16025 16027 16017 16037 16098
refl 16021
law 16100
subst 16024 16020 16017 16099 16101
+ 15987 1
+ 5 16093
= 16103 16104
spec 22 15970 5275
spec 16105 51 16106
subst 16016 16021 16018 16102 16107
subst 16016 16018 16008 16019 16108
refl 16012
law 16110
subst 16015 16011 16008 16109 16111
+ 15988 1
+ 5 16103
= 16113 16114
spec 22 15971 5275
spec 16115 51 16116
subst 16007 16012 16009 16112 16117
subst 16007 16009 15999 16010 16118
refl 16003
law 16120
subst 16006 16002 15999 16119 16121
+ 15989 1
+ 5 16113
= 16123 16124
spec 22 15972 5275
spec 16125 51 16126
subst 15998 16003 16000 16122 16127
subst 15998 16000 15974 16001 16128
refl 15994
law 16130
subst 15997 15993 15974 16129 16131
+ 15990 1
+ 51 16123
= 16133 16134
spec 4203 15973 4204
spec 16135 51 16136
subst 15992 15994 15975 16132 16137
s 15974
= 1 15991
+ 15974 0
s 16141
+ 15990 0
s 16143
= 16144 193
add0 15974
law 16146
refl 16142
law 16148
subst 16145 16141 15974 16147 16149
addS 15974 0
law 16151
subst 15992 16142 16139 16150 16152
refl 15983
law 16154
subst 16140 15983 16139 16153 16155
= 15980 193
= 15979 1
+ 1 1081
+ 1 16159
+ 51 16160
* 287 16161
* 4199 8671
= 16163 1
+ 1 15969
+ 16161 16165
+ 5 15985
+ 8671 16167
= 16168 1
+ 16160 16165
+ 51 16170
+ 8670 16167
+ 51 16172
= 16173 287
= 16172 1
+ 16159 16165
+ 1 16176
+ 8669 16167
+ 5 16178
= 16179 8
= 16178 1
+ 1081 16165
+ 1 16182
+ 233 16167
+ 5 16184
= 16185 8
+ 233 8
+ 5 234
= 16187 16188
spec 16034 1 16035
spec 16189 15969 16190
refl 16183
law 16192
subst 16186 16182 15971 16191 16193
+ 8669 1
= 16195 16188
spec 22 1081 5275
spec 16196 16165 16197
subst 16181 16183 15972 16194 16198
refl 16177
law 16200
subst 16180 16176 15972 16199 16201
+ 8670 1
+ 5 16195
= 16203 16204
spec 22 16159 5275
spec 16205 16165 16206
subst 16175 16177 15973 16202 16207
refl 16171
law 16209
subst 16174 16170 15973 16208 16210
+ 8671 1
+ 51 16203
= 16212 16213
spec 4203 16160 4204
spec 16214 16165 16215
subst 16169 16171 15974 16211 16216
* 51 16161
* 1 16161
+ 16218 16219
* 51 8671
* 5 8671
+ 16221 16222
= 16223 1
+ 16161 16219
+ 8671 16222
= 16226 16212
= 16222 1
* 1 16160
+ 52 16229
* 5 8670
+ 8758 16231
= 16232 1
+ 1 16229
+ 5 16231
= 16235 8
= 16231 1
* 1 16159
+ 1081 16238
* 5 8669
+ 233 16240
= 16241 234
* 5 8
+ 233 59
= 16243 16244
spec 73 1 12777
spec 16245 1081 16246
refl 16239
law 16248
subst 16242 16238 15968 16247 16249
spec 16245 16159 16246
subst 16237 16239 15969 16250 16251
refl 16234
law 16253
subst 16236 16229 15969 16252 16254
+ 1 16231
= 16232 16256
refl 16230
law 16258
subst 16257 52 1 12785 16259
subst 16233 16234 16165 16255 16260
spec 12792 16160 12793
subst 16228 16230 16165 16261 16262
refl 16225
law 16264
subst 16227 16219 16165 16263 16265
+ 1 16222
= 16223 16267
= 16221 1
* 51 16160
+ 288 16270
* 51 8670
+ 288 16272
= 16273 1
+ 51 16270
+ 51 16272
= 16276 287
= 16272 1
* 51 16159
+ 55 16279
* 51 8669
+ 5469 16281
= 16282 1
+ 1 16279
+ 5 16281
= 16285 8
= 16281 1
* 51 1081
+ 55 16288
* 51 233
+ 5469 16290
= 16291 1
+ 1 16288
+ 5 16290
= 16294 8
spec 56 1081 1473
refl 16293
law 16297
subst 16295 16288 1081 16296 16298
+ 1 16290
= 16291 16300
refl 16289
law 16302
subst 16301 55 1 13246 16303
subst 16292 16293 16159 16299 16304
spec 5472 1 5473
spec 5471 1081 16306
subst 16287 16289 16159 16305 16307
refl 16284
law 16309
subst 16286 16279 16159 16308 16310
+ 1 16281
= 16282 16312
refl 16280
law 16314
subst 16313 55 1 13246 16315
subst 16283 16284 16160 16311 16316
spec 5471 16159 16306
subst 16278 16280 16160 16317 16318
refl 16275
law 16320
subst 16277 16270 16160 16319 16321
+ 1 16272
= 16273 16323
refl 16271
law 16325
subst 16324 288 51 5460 16326
subst 16274 16275 16161 16322 16327
spec 5467 16160 5474
subst 16269 16271 16161 16328 16329
refl 16220
law 16331
subst 16268 16218 16161 16330 16332
subst 16224 16225 16166 16266 16333
spec 5487 1 5488
spec 5486 16161 16335
subst 16164 16220 16166 16334 16336
subst 16164 16166 15974 16217 16337
* 287 15976
* 4199 241
= 16340 5484
= 241 1
* 287 287
= 8745 1
+ 287 16159
spec 4202 16159 15208
* 1 287
+ 5465 16347
= 8753 1
+ 287 16347
= 8755 4200
= 8752 1
+ 52 1081
= 8759 8552
refl 16353
law 16355
subst 16354 52 1 12785 16356
spec 12792 1 12793
subst 16352 16353 16159 16357 16358
refl 16350
law 16360
subst 16351 16347 16159 16359 16361
+ 1 8752
= 8753 16363
= 8751 1
= 8782 1
+ 51 55
= 8784 287
refl 16367
law 16369
subst 16368 55 1 13246 16370
+ 1 5469
= 8782 16372
refl 5466
law 16374
subst 16373 288 51 5460 16375
subst 16366 16367 287 16371 16376
spec 5467 1 5474
subst 16365 5466 287 16377 16378
refl 16348
law 16380
subst 16364 5465 287 16379 16381
subst 16349 16350 16345 16362 16382
spec 5486 287 16335
subst 16344 16348 16345 16383 16384
subst 16344 16345 16161 16346 16385
* 287 193
= 8809 5484
refl 16387
law 16389
subst 16388 193 287 15229 16390
* 1 6
= 241 16392
refl 15976
law 16394
subst 16393 193 287 15229 16395
subst 16342 16387 16343 16391 16396
subst 16342 16343 16161 16386 16397
refl 16339
law 16399
subst 16341 15976 16161 16398 16400
* 1 241
= 15979 16402
refl 15977
law 16404
subst 16403 193 287 15229 16405
subst 16158 16339 16162 16401 16406
subst 16158 16162 15974 16338 16407
refl 15978
law 16409
subst 16157 15977 15974 16408 16410
subst 15982 16139 15983 16156 16411
subst 15982 15983 15975 16138 16412
subst 15981 15978 15975 16413 16410
+ 51 16159
* 4197 16415
+ 51 4199
* 16417 8677
= 16418 1
+ 1 16165
+ 51 16420
+ 16415 16421
+ 5 16167
+ 51 16423
+ 8677 16424
= 16425 1
+ 16159 16421
+ 51 16427
+ 8669 16424
+ 51 16429
= 16430 287
= 16429 1
+ 1081 16421
+ 1 16433
+ 233 16424
+ 5 16435
= 16436 8
= 16435 1
+ 1081 16420
+ 51 16439
+ 233 16423
+ 51 16441
= 16442 287
= 16441 1
spec 16189 16165 16190
subst 16444 16183 15972 16194 16445
refl 16440
law 16447
subst 16443 16439 15972 16446 16448
spec 16030 16420 16036
subst 16438 16440 15999 16449 16450
refl 16434
law 16452
subst 16437 16433 15999 16451 16453
spec 16196 16421 16197
subst 16432 16434 16000 16454 16455
subst 16432 16000 15974 16001 16456
refl 16428
law 16458
subst 16431 16427 15974 16457 16459
+ 8677 1
+ 51 16195
= 16461 16462
spec 4203 16159 4204
spec 16463 16421 16464
subst 16426 16428 15975 16460 16465
* 51 16415
* 287 16415
+ 16467 16468
* 51 8677
* 4199 8677
+ 16470 16471
= 16472 1
+ 16415 16468
+ 8677 16471
= 16475 16461
= 16471 1
+ 1 15968
+ 16415 16478
+ 5 15984
+ 8677 16480
= 16481 1
+ 16159 16478
+ 51 16483
+ 8669 16480
+ 51 16485
= 16486 287
= 16485 1
+ 1081 16478
+ 1 16489
+ 233 16480
+ 5 16491
= 16492 8
spec 16189 15968 16190
refl 16490
law 16495
subst 16493 16489 16165 16494 16496
spec 16196 16478 16197
subst 16488 16490 16420 16497 16498
refl 16484
law 16500
subst 16487 16483 16420 16499 16501
spec 16463 16478 16464
subst 16482 16484 16421 16502 16503
* 1 16415
+ 16467 16505
* 5 8677
+ 16470 16507
= 16508 1
+ 16415 16505
+ 8677 16507
= 16511 16461
= 16507 1
+ 52 16238
+ 8758 16240
= 16515 1
+ 1 16238
+ 5 16240
= 16518 8
refl 16517
law 16520
subst 16519 16238 15968 16247 16521
+ 1 16240
= 16515 16523
refl 16514
law 16525
subst 16524 52 1 12785 16526
subst 16516 16517 16478 16522 16527
spec 12792 16159 12793
subst 16513 16514 16478 16528 16529
refl 16510
law 16531
subst 16512 16505 16478 16530 16532
+ 1 16507
= 16508 16534
= 16470 1
+ 288 16279
+ 288 16281
= 16538 1
+ 51 16279
+ 51 16281
= 16541 287
refl 16540
law 16543
subst 16542 16279 16159 16308 16544
= 16538 16312
refl 16537
law 16547
subst 16546 288 51 5460 16548
subst 16539 16540 16415 16545 16549
spec 5467 16159 5474
subst 16536 16537 16415 16550 16551
refl 16506
law 16553
subst 16535 16467 16415 16552 16554
subst 16509 16510 16479 16533 16555
spec 5486 16415 16335
subst 16477 16506 16479 16556 16557
subst 16477 16479 16421 16504 16558
refl 16474
law 16560
subst 16476 16468 16421 16559 16561
+ 1 16471
= 16472 16563
refl 16469
law 16565
subst 16564 16467 16415 16552 16566
subst 16473 16474 16422 16562 16567
* 16417 1
+ 55 5484
= 16569 16570
spec 5487 287 5488
spec 16571 16415 16572
subst 16419 16469 16422 16568 16573
subst 16419 16422 15975 16466 16574
* 193 1
s 16576
* 4197 16577
* 16417 15965
= 16579 16569
= 15965 1
+ 16159 51
= 8686 1
+ 51 1081
+ 1 16584
spec 5240 1081 5242
+ 1081 51
+ 1 16587
= 8695 8
= 234 8552
spec 15 1081 1473
spec 16590 51 16591
refl 16588
law 16593
subst 16589 16587 16584 16592 16594
spec 16196 51 16197
subst 16583 16588 16585 16595 16596
subst 16583 16585 16415 16586 16597
s 16159
= 1 8686
+ 16159 0
s 16601
+ 8669 0
s 16603
= 16604 193
add0 16159
law 16606
refl 16602
law 16608
subst 16605 16601 16159 16607 16609
addS 16159 0
law 16611
subst 16583 16602 16599 16610 16612
refl 16582
law 16614
subst 16600 16582 16599 16613 16615
= 15965 193
= 15964 1
* 287 1
* 4199 5
= 16620 1
+ 55 1081
+ 5469 233
= 16623 8552
refl 16622
law 16625
subst 16624 55 1 13246 16626
spec 5486 1 16335
subst 16621 16622 16159 16627 16628
= 15964 64
refl 16576
law 16631
subst 16630 193 287 15229 16632
subst 16618 16619 16159 16629 16633
refl 16577
law 16635
subst 16617 16576 16159 16634 16636
subst 16581 16599 16582 16616 16637
subst 16581 16582 16415 16598 16638
refl 16578
law 16640
subst 16580 16577 16415 16639 16641
* 1 15965
= 15966 16643
s 193
= 15963 1
+ 287 51
+ 4199 51
= 16648 1
+ 51 7279
+ 51 8812
= 16651 287
refl 16650
law 16653
subst 16652 7279 287 15213 16654
spec 4202 51 15208
subst 16649 16650 4197 16655 16656
s 287
= 1 16648
+ 287 0
s 16660
+ 4199 0
s 16662
= 16663 193
add0 287
law 16665
refl 16661
law 16667
subst 16664 16660 287 16666 16668
addS 287 0
law 16670
subst 16649 16661 16658 16669 16671
refl 16647
law 16673
subst 16659 16647 16658 16672 16674
= 15963 193
refl 16645
law 16677
subst 16676 193 287 15229 16678
subst 16646 16658 16647 16675 16679
subst 16646 16647 4197 16657 16680
* 16645 16577
refl 16682
law 16683
subst 16644 16645 4197 16681 16684
subst 15967 16578 16416 16642 16685
subst 15967 16416 15975 16575 16686
subst 15967 15975 15978 16414 16687
subst 15961 193 5 15962 16688
mp 15955 15956 16689
intro 16690
mp 15952 1473 16691
intro 16692
gen 16693
mp 196 15945 16694
intro 16695
dne 16696
intro 16697
gen 16698
mp 502 15943 16699
intro 16700
imp 474 89
all 16702
= 11365 17
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 760 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
* 193 5
spec 386 16714 1473
spec 16713 17 16715
imp 768 89
all 16717
imp 16718 89
spec 16717 1 1473
imp 11372 768
* 532 1
+ 16722 5
= 16723 659
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 2650 16728
imp 16729 89
imp 16730 2659
all 16731
= 467 666
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 465 16737
imp 16738 89
= 666 476
imp 16740 89
all 16741
imp 16742 89
imp 16743 89
imp 465 16744
imp 16745 89
imp 16739 16746
all 16747
all 16748
spec 487 112 1473
spec 16749 17 16750
spec 16732 5 16751
spec 16721 1 16752
mp 474 16753 1473
mp 483 16720 16754
intro 16755
mp 16719 1473 16756
intro 16757
gen 16758
mp 16703 16716 16759
intro 16760
dne 16761
gen 16762
gen 16763
gen 16764
mp 494 16701 16765
intro 16766
mp 473 1473 11511
intro 16768
dne 16769
mp 465 1473 16770
mp 471 1473 1473
intro 16772
intro 16773
mp 473 1473 16774
intro 16775
dne 16776
spec 611 1 1473
= 1 11524
subst 16779 467 127 1473 11532
subst 1621 467 476 11533 16780
mp 477 16778 16781
intro 16782
mp 613 1473 16783
intro 16784
gen 16785
mp 470 16777 16786
intro 16787
dne 16788
mp 480 16771 16789
intro 16790
intro 16791
gen 16792
gen 16793
gen 16794
gen 16795
mp 488 16767 16796
intro 16797
= 8 239
imp 16799 89
all 16800
imp 16801 89
imp 16802 445
imp 362 16803
all 16804
imp 16805 449
imp 16806 89
imp 16807 89
imp 362 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 457 16813
all 16814
imp 278 445
imp 362 16816
all 16817
imp 16818 200
imp 16819 89
imp 16820 89
imp 362 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
ind 457
= 59 168
imp 16828 89
all 16829
imp 16830 89
imp 278 16831
imp 362 16832
all 16833
imp 102 89
imp 16834 16835
imp 16836 89
imp 16837 89
imp 368 16838
imp 16839 89
spec 16824 193 1473
mp 368 1473 15177
= 287 0
imp 16843 89
all 16844
imp 16845 89
spec 181 0 1473
spec 7863 1 7864
spec 7862 0 16848
mp 362 16849 1473
mp 278 16850 1473
mp 16846 16847 16851
intro 16852
dne 16853
intro 16854
intro 16855
gen 16856
mp 16834 1473 16857
mp 102 16858 11347
intro 16859
mp 16837 16842 16860
intro 16861
mp 16840 16841 16862
intro 16863
mp 16826 16827 16864
= 8 705
imp 16866 89
all 16867
imp 16868 89
imp 16869 445
imp 362 16870
all 16871
imp 779 89
imp 16872 16873
imp 16874 89
imp 16875 89
imp 362 16876
imp 16877 89
imp 16878 89
all 16879
imp 16880 89
* 5 168
= 287 16882
imp 16883 89
all 16884
imp 16885 89
* 17 239
= 59 16887
imp 16888 89
all 16889
imp 16890 89
imp 16802 16891
imp 362 16892
all 16893
= 113 16882
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
imp 16894 16899
imp 16900 89
imp 16901 89
imp 16886 16902
imp 16903 89
spec 16879 16392 1473
= 287 168
imp 16906 89
all 16907
imp 16908 89
spec 416 1 1473
spec 415 6 16910
mp 362 16911 1473
spec 368 5 1473
mp 16909 16912 16913
mp 16886 1473 16914
= 1 168
imp 16916 89
= 70 112
imp 16918 89
all 16919
imp 16920 89
= 70 148
imp 16922 89
all 16923
imp 16924 89
imp 16921 16925
spec 429 1 1473
spec 428 5 16927
spec 16926 168 16928
imp 518 567
imp 362 16930
spec 16931 1 1473
mp 362 16932 1473
spec 209 168 14489
mp 16802 16934 1473
mp 16917 16935 1473
mp 373 5156 16936
mp 441 16933 16937
mp 445 16929 16938
mp 16891 1473 16939
intro 16940
= 64 16882
spec 16889 5 1473
= 14610 16887
subst 7582 1 168 1473 7596
= 374 5499
spec 66 168 1473
spec 16946 5 16947
subst 16944 168 1 16945 16948
mp 16942 16943 16949
intro 16950
mp 16891 1473 16951
intro 16952
mp 16917 16941 16953
intro 16954
dne 16955
intro 16956
intro 16957
gen 16958
mp 16894 1473 16959
= 8 16882
imp 16961 89
all 16962
imp 16963 89
spec 8262 1 8263
spec 7693 16392 16965
mp 121 16966 1473
spec 436 1 1473
spec 435 6 16968
mp 16909 16969 16913
mp 16964 16967 16970
mp 16898 16960 16971
intro 16972
mp 16901 16915 16973
intro 16974
mp 16904 16905 16975
intro 16976
intro 16977
mp 121 1473 1473
intro 16979
intro 16980
mp 450 1473 16981
intro 16982
dne 16983
mp 121 16978 16984
intro 16985
mp 448 1473 1473
intro 16987
intro 16988
mp 450 1473 16989
intro 16990
dne 16991
mp 448 16986 16992
intro 16993
mp 451 1473 1473
intro 16995
intro 16996
mp 453 1473 16997
intro 16998
dne 16999
mp 451 16994 17000
intro 17001
mp 453 1473 10701
intro 17003
dne 17004
mp 362 17002 17005
intro 17006
mp 454 17007 1473
mp 16881 1473 17008
intro 17009
gen 17010
mp 456 1473 17011
intro 17012
dne 17013
intro 17014
gen 17015
mp 16815 16865 17016
gen 17017
mp 459 16798 17018
intro 17019
+ 5418 1
= 17021 69
imp 17022 89
all 17023
imp 17024 89
= 25 5418
imp 17026 89
all 17027
imp 17028 89
= 113 5420
imp 17030 89
all 17031
imp 17032 89
+ 5420 1
= 17034 5
imp 17035 89
all 17036
imp 17037 89
imp 17038 121
imp 17033 17039
spec 7694 8758 7695
spec 17040 59 17041
= 5 8758
imp 2848 121
spec 110 5 1473
spec 17044 8758 17045
= 1 5418
refl 8758
law 17048
subst 17047 8758 5 8761 17049
mp 17043 17046 17050
mp 17029 17042 17051
= 17034 148
imp 17053 89
all 17054
imp 17055 89
imp 362 17056
imp 7984 17057
= 147 5431
imp 17059 89
all 17060
imp 17061 89
imp 108 17062
imp 12255 17063
all 17064
* 519 17
+ 17066 1
= 17067 148
imp 17068 89
all 17069
imp 17070 89
imp 108 17071
imp 8192 17072
all 17073
all 17074
spec 157 5 1473
spec 17075 5 17076
spec 17065 51 17077
spec 17058 1 17078
mp 10736 17079 10738
mp 362 17080 1473
mp 17025 17052 17081
intro 17082
gen 17083
gen 17084
mp 437 17020 17085
intro 17086
= 5432 503
imp 17088 89
all 17089
imp 17090 89
* 112 64
= 17092 69
spec 17089 64 1473
* 127 13339
= 17095 1
* 418 5
* 5431 17
= 17098 14610
refl 17097
law 17100
subst 17099 418 17 1473 17101
= 1 17098
spec 14019 1 14020
spec 13550 5 17104
subst 17103 17097 17092 17105 17101
subst 17096 17097 69 17102 17106
mp 17093 17094 17107
intro 17108
mp 17091 1473 17109
intro 17110
gen 17111
mp 421 1473 17112
intro 17113
dne 17114
intro 17115
gen 17116
gen 17117
gen 17118
mp 430 17087 17119
intro 17120
+ 288 1
= 17122 69
imp 17123 89
all 17124
imp 17125 89
= 17122 5
imp 17127 89
all 17128
imp 17129 89
imp 17130 362
imp 292 17131
spec 7863 288 7864
spec 17132 59 17133
= 51 288
= 51 1
imp 17136 362
spec 110 51 1473
spec 17137 288 17138
= 1 288
refl 288
law 17141
subst 17140 288 51 5460 17142
mp 17135 17139 17143
mp 292 17134 17144
= 17122 148
imp 17146 89
all 17147
imp 17148 89
imp 362 17149
imp 640 17150
= 12274 5431
imp 17152 89
all 17153
imp 17154 89
imp 108 17155
imp 514 17156
all 17157
spec 12289 5 12290
spec 17158 51 17159
spec 17151 1 17160
mp 409 17161 1473
mp 362 17162 1473
mp 17126 17145 17163
intro 17164
intro 17165
gen 17166
gen 17167
mp 417 17121 17168
intro 17169
+ 148 1
= 17171 127
imp 17172 89
imp 1812 17173
imp 17174 89
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
= 392 519
imp 17182 89
imp 391 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
+ 15946 5
= 17192 127
imp 17193 89
all 17194
imp 17195 89
imp 17196 89
imp 2147 17197
imp 17198 89
imp 17199 89
all 17200
spec 386 1 1473
spec 385 17 17202
+ 15293 1
= 17204 519
imp 17205 89
imp 2392 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
+ 712 1
= 17215 659
imp 17216 89
imp 7003 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 17222 89
all 17223
imp 17224 89
spec 17223 1 1473
imp 730 17194
imp 17227 89
spec 17209 5 1473
mp 17193 11738 1473
intro 17230
mp 17228 17229 17231
intro 17232
mp 17211 17226 17233
intro 17234
mp 17225 1473 17235
intro 17236
gen 17237
mp 17195 1473 17238
intro 17239
dne 17240
intro 17241
mp 17196 1473 1473
intro 17243
intro 17244
mp 17198 1473 17245
intro 17246
dne 17247
mp 17196 17242 17248
intro 17249
mp 2147 1473 1473
intro 17251
intro 17252
mp 17198 1473 17253
intro 17254
dne 17255
mp 2147 17250 17256
intro 17257
mp 17199 17258 1473
mp 17214 1473 17259
intro 17260
gen 17261
mp 17201 17203 17262
intro 17263
dne 17264
subst 17191 193 5 15962 17265
mp 17181 1473 17266
intro 17267
gen 17268
mp 196 15945 17269
intro 17270
dne 17271
intro 17272
gen 17273
gen 17274
mp 405 17170 17275
intro 17276
= 375 168
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 373 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 385 17287
all 17288
= 17192 0
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
imp 2147 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
ind 385
+ 58 0
= 17301 0
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 368 17306
imp 17307 89
spec 17297 0 1473
* 193 0
+ 17310 0
= 17311 0
spec 17303 0 1473
* 6 0
+ 17314 0
= 17315 1
mul0 193
law 17317
add0 17310
law 17319
subst 17316 17310 0 17318 17320
mp 17312 17313 17321
intro 17322
mp 17305 16842 17323
intro 17324
mp 17308 17309 17325
intro 17326
mp 17299 17300 17327
+ 715 5
= 17329 239
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 2392 17334
imp 17335 89
imp 17336 89
all 17337
imp 17338 89
mp 379 1473 1473
intro 17340
intro 17341
mp 381 1473 17342
intro 17343
dne 17344
+ 11563 5
= 17346 705
imp 17347 89
all 17348
imp 17349 89
imp 17350 89
imp 7003 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
= 6 239
imp 17357 89
s 168
+ 17359 1
= 17360 705
imp 17361 89
all 17362
imp 17363 89
+ 715 168
= 17365 239
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
imp 17364 17370
imp 17371 89
spec 17354 6 1473
imp 8811 89
= 327 5
imp 17375 89
all 17376
imp 17377 89
imp 17374 17378
imp 1075 17379
spec 210 6 1473
spec 17380 239 17381
mp 5174 17382 1473
mp 17358 17383 1473
mp 17364 1473 17384
+ 374 6
= 17386 168
spec 17367 1 1473
+ 712 168
= 17389 1
s 375
s 11554
= 17392 193
refl 17391
law 17394
subst 17393 375 17 1473 17395
addS 374 5
law 17397
subst 17390 17391 168 17396 17398
mp 17387 17388 17399
intro 17400
mp 17369 17385 17401
intro 17402
mp 17372 17373 17403
intro 17404
mp 17356 1473 17405
intro 17406
+ 715 0
= 17408 239
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 12263 17413
imp 17414 89
spec 17354 0 1473
spec 368 112 1473
mp 12263 1473 17417
* 239 193
+ 17419 0
= 17420 168
spec 17410 193 1473
+ 11989 0
= 17423 1
+ 374 239
= 11833 1
+ 64 1
+ 64 168
= 17427 17428
= 1 705
refl 6
law 17431
subst 16916 6 239 1473 17432
refl 239
law 17434
subst 17430 239 6 17433 17435
+ 58 6
refl 17437
law 17438
subst 17429 6 239 17436 17439
subst 17426 17386 168 17399 17440
mulS 239 1
law 17442
add0 17419
law 17444
subst 17424 17419 17425 17443 17445
subst 17424 17425 168 17441 17446
mp 17421 17422 17447
intro 17448
mp 17412 17418 17449
intro 17450
mp 17415 17416 17451
intro 17452
mp 17356 1473 17453
intro 17454
mp 17358 17407 17455
intro 17456
dne 17457
mp 17356 1473 17458
intro 17459
gen 17460
mp 378 17345 17461
intro 17462
dne 17463
intro 17464
mp 381 1473 11722
intro 17466
dne 17467
mp 373 17465 17468
mp 17339 1473 17469
intro 17470
gen 17471
mp 384 1473 17472
intro 17473
dne 17474
intro 17475
gen 17476
mp 17289 17328 17477
gen 17478
mp 387 17277 17479
intro 17480
imp 97 368
spec 175 0 1473
spec 17482 1 17483
mp 97 17484 14272
gen 17485
mp 369 17481 17486
intro 17487
spec 198 1 1473
imp 362 7874
spec 189 0 1473
spec 17490 1 17491
mp 362 17492 1473
subst 7582 1 0 1473 7596
mp 7873 17493 17494
intro 17495
mp 192 17489 17496
intro 17497
gen 17498
mp 364 17488 17499
intro 17500
+ 239 5
+ 17502 1
= 17503 18
imp 17504 89
all 17505
imp 17506 89
+ 5166 1
= 17508 135
imp 17509 89
all 17510
imp 17511 89
imp 17512 1013
+ 15356 1
= 17514 18
imp 17515 89
all 17516
imp 17517 89
imp 17518 2066
all 17519
spec 166 168 1473
spec 17520 5 17521
spec 17513 1 17522
= 17503 345
imp 17524 89
all 17525
imp 17526 89
+ 705 17
+ 17528 1
s 133
= 17529 17530
imp 17531 89
all 17532
imp 17533 89
+ 17530 1
= 17535 5
imp 17536 89
all 17537
imp 17538 89
= 17529 5
imp 17540 89
all 17541
imp 17542 89
imp 17539 17543
imp 17534 17544
+ 707 112
+ 17546 1
= 17547 17
imp 17548 89
all 17549
imp 17550 89
= 17547 5
imp 17552 89
all 17553
imp 17554 89
imp 108 17555
imp 17551 17556
all 17557
s 25
spec 125 169 1473
spec 17558 17559 17560
spec 17545 8 17561
= 169 17559
= 17502 1
imp 17564 17543
spec 110 169 1473
spec 17565 17559 17566
s 113
= 240 17568
spec 11 17 1473
spec 17569 1 17570
mp 17563 17567 17571
mp 17527 17562 17572
mp 350 17573 1473
mp 17507 17523 17574
intro 17575
gen 17576
gen 17577
gen 17578
mp 358 17501 17579
intro 17580
= 234 168
imp 17582 89
all 17583
imp 17584 89
= 17360 241
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 17585 17590
imp 17591 89
imp 17592 89
all 17593
imp 17594 89
imp 343 17595
all 17596
= 234 0
imp 17598 89
all 17599
imp 17600 89
= 287 241
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
imp 17601 17606
imp 17607 89
imp 17608 89
all 17609
imp 17610 89
ind 343
spec 17609 0 1473
mp 295 17613 1473
intro 17614
mp 17611 17612 17615
= 234 705
imp 17617 89
all 17618
imp 17619 89
s 705
+ 17621 1
= 17622 241
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 17620 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 248 17632
spec 339 5 1473
spec 17633 1 17634
mp 321 17635 1473
mp 337 1473 17636
intro 17637
gen 17638
mp 342 1473 17639
intro 17640
dne 17641
intro 17642
gen 17643
mp 17597 17616 17644
mp 344 17581 17645
intro 17646
+ 241 1
= 17648 168
imp 17649 89
all 17650
imp 17651 89
* 15963 15963
= 17360 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17652 17658
imp 17659 89
spec 335 193 1473
= 8644 5
imp 17662 89
all 17663
imp 17664 89
* 17359 17359
= 7 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
= 8 254
imp 17674 89
all 17675
imp 17676 89
imp 17677 16342
imp 17665 17678
spec 214 15976 1473
spec 17679 6 17680
imp 17378 89
imp 17682 16802
spec 225 6 1473
spec 17683 15976 17684
mp 17590 17685 1473
mp 17652 17681 17686
mp 318 1473 1473
intro 17688
intro 17689
mp 320 1473 17690
intro 17691
dne 17692
mp 318 17687 17693
spec 309 193 1473
subst 17673 15976 6 17694 17695
mp 17660 17661 17696
intro 17697
mp 337 1473 17698
intro 17699
spec 335 1 1473
imp 121 933
imp 232 17702
= 912 17
imp 17704 89
all 17705
imp 17706 89
imp 108 916
imp 17707 17708
all 17709
spec 125 1081 1473
spec 17710 5 17711
spec 17703 6 17712
mp 314 17713 4987
mp 2272 17714 2282
mp 17585 1473 17715
mp 17589 17716 1473
intro 17717
mp 17592 17701 17718
intro 17719
mp 337 1473 17720
intro 17721
mp 17590 17700 17722
intro 17723
dne 17724
intro 17725
gen 17726
gen 17727
mp 340 17647 17728
intro 17729
spec 92 1081 1473
mp 306 1473 17731
spec 301 1 1473
mp 301 17732 17733
intro 17734
gen 17735
mp 310 17730 17736
intro 17737
s 1081
+ 1 1
+ 17739 17740
= 17741 15976
spec 299 17740 1473
+ 296 8477
= 17744 1
= 1 241
subst 17746 15976 16161 16398 16395
+ 16584 17740
+ 8691 8477
= 17749 1
+ 1081 17740
+ 51 17751
+ 51 9489
= 17753 287
= 9489 1
+ 1 5524
= 9623 8
spec 16590 1 16591
refl 17756
law 17759
subst 17757 5524 16159 17758 17760
spec 16189 1 16190
subst 17755 17756 16160 17761 17762
refl 17752
law 17764
subst 17754 17751 16160 17763 17765
+ 8691 1
= 17767 16029
spec 4203 1081 4204
spec 17768 17740 17769
subst 17750 17752 16161 17766 17770
+ 1 8477
= 17744 17772
= 296 1
= 1 8694
= 8694 1
+ 1081 0
s 17777
+ 233 0
s 17779
= 17780 193
add0 1081
law 17782
refl 17778
law 17784
subst 17781 17777 1081 17783 17785
addS 1081 0
law 17787
subst 17776 17778 17739 17786 17788
refl 16587
law 17790
subst 17775 16587 17739 17789 17791
subst 17774 16587 16584 16592 17792
refl 17741
law 17794
subst 17773 17739 16584 17793 17795
subst 17745 17748 16161 17771 17796
subst 17745 16161 15976 17747 17797
mp 17742 17743 17798
intro 17799
gen 17800
mp 302 17738 17801
intro 17802
= 7883 0
spec 284 0 1473
mp 17804 17805 7902
intro 17806
mp 286 1473 17807
= 3271 288
spec 290 0 1473
= 3271 1
subst 17811 51 288 17143 3275
mp 17809 17810 17812
intro 17813
mp 292 17808 17814
intro 17815
mp 295 17803 17816
intro 17817
spec 214 1 1473
spec 213 0 17819
mp 278 17820 1473
mp 97 17821 14272
intro 17822
gen 17823
mp 280 17818 17824
intro 17825
+ 8758 1
= 17827 233
imp 17828 89
all 17829
imp 17830 89
= 8 8758
imp 17832 89
all 17833
imp 17834 89
= 17021 5
imp 17836 89
all 17837
imp 17838 89
imp 17839 108
imp 17029 17840
spec 124 52 8501
spec 17841 1081 17842
= 1 52
spec 110 1 1473
spec 109 52 17845
= 1 8758
refl 52
law 17848
subst 17847 52 1 12785 17849
mp 17844 17846 17850
mp 17835 17843 17851
= 17021 227
imp 17853 89
all 17854
imp 17855 89
imp 933 17839
imp 17856 17857
= 17034 17
imp 17859 89
all 17860
imp 17861 89
imp 108 17038
imp 17862 17863
all 17864
spec 125 52 1473
spec 17865 1081 17866
spec 17858 1081 17867
imp 362 17025
imp 10736 17869
+ 503 1
= 17871 148
imp 17872 89
all 17873
imp 17874 89
imp 108 17875
imp 7984 17876
all 17877
spec 157 1 1473
spec 156 1 17879
spec 17878 51 17880
spec 17870 1 17881
mp 92 17882 14237
spec 7876 1 7877
mp 97 17884 14272
subst 191 0 1 1473 4899
mp 191 1473 17886
intro 17887
mp 7874 17885 17888
mp 362 17883 17889
mp 17831 17868 17890
= 1081 1081
= 233 1
imp 17893 933
spec 110 1081 1473
spec 17894 1081 17895
refl 1081
law 17897
mp 17892 17896 17898
mp 306 17891 17899
mp 17831 17852 17900
mp 273 1473 17901
intro 17902
= 1 1081
spec 109 1081 17845
= 1 281
refl 281
law 17907
subst 17906 281 0 7898 17908
subst 17904 0 1 17494 17909
mp 17904 17905 17910
mp 273 1473 17911
intro 17912
mp 192 17903 17913
intro 17914
dne 17915
gen 17916
mp 274 17826 17917
intro 17918
+ 5376 1
= 17920 8812
imp 17921 89
all 17922
imp 17923 89
= 5131 18
imp 17925 89
all 17926
imp 17927 89
imp 17928 7691
all 17929
spec 166 5 1473
spec 17930 1 17931
spec 164 51 17932
= 169 8812
imp 17934 89
all 17935
imp 17936 89
= 17920 168
imp 17938 89
all 17939
imp 17940 89
+ 5378 1
= 17942 239
imp 17943 89
all 17944
imp 17945 89
= 17942 5
imp 17947 89
all 17948
imp 17949 89
imp 1075 17950
imp 17946 17951
+ 6457 1
= 17953 17
imp 17954 89
all 17955
imp 17956 89
= 17953 5
imp 17958 89
all 17959
imp 17960 89
imp 108 17961
imp 17957 17962
all 17963
spec 125 8812 1473
spec 17964 6 17965
spec 17952 7279 17966
= 8812 6
imp 8817 17950
spec 110 8812 1473
spec 17969 6 17970
subst 16916 6 4199 8832 17432
subst 8817 4199 6 17972 8815
mp 17968 17971 17973
mp 17941 17967 17974
= 7 8812
imp 17976 89
all 17977
imp 17978 89
= 240 168
imp 17980 89
all 17981
imp 17982 89
imp 186 1075
imp 17983 17984
spec 2247 193 2248
spec 17985 7279 17986
mp 173 17987 1473
= 193 7279
imp 15211 186
spec 110 193 1473
spec 17990 7279 17991
subst 15214 7279 287 15213 15227
subst 15211 287 7279 17993 15229
mp 17989 17992 17994
mp 17979 17988 17995
mp 17937 17975 17996
mp 17924 17933 17997
intro 17998
gen 17999
gen 18000
mp 269 17919 18001
intro 18002
imp 989 89
all 18004
imp 18005 89
= 706 241
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 18006 18011
imp 18012 89
imp 18013 121
imp 5341 18014
= 234 519
imp 18016 89
all 18017
imp 18018 89
= 946 241
imp 18020 89
all 18021
imp 18022 89
imp 18023 89
imp 18019 18024
imp 18025 89
imp 18026 108
imp 981 18027
all 18028
spec 252 17 1473
spec 18029 5 18030
spec 18015 1 18031
mp 232 1473 1473
intro 18033
intro 18034
mp 260 1473 18035
intro 18036
dne 18037
mp 232 18032 18038
mp 248 18039 1473
mp 108 11570 18040
= 228 127
imp 18042 89
all 18043
imp 18044 89
imp 18013 108
imp 18045 18046
spec 18029 1 18030
spec 18047 5 18048
mp 238 1473 1473
intro 18050
intro 18051
mp 247 1473 18052
intro 18053
dne 18054
mp 238 18049 18055
mp 261 18056 1473
mp 204 18041 18057
intro 18058
intro 18059
gen 18060
gen 18061
gen 18062
mp 266 18003 18063
intro 18064
= 17648 112
imp 18066 89
all 18067
imp 18068 89
= 706 254
imp 18070 89
all 18071
imp 18072 89
imp 17665 2244
imp 18073 18074
spec 5038 15976 5039
spec 18075 17 18076
mp 245 1473 1473
intro 18078
intro 18079
mp 247 1473 18080
intro 18081
dne 18082
mp 245 18077 18083
= 17648 227
imp 18085 89
all 18086
imp 18087 89
= 8644 911
imp 18089 89
all 18090
imp 18091 89
imp 916 17665
imp 18092 18093
= 5312 17
imp 18095 89
all 18096
imp 18097 89
imp 108 8652
imp 18098 18099
all 18100
spec 125 15976 1473
spec 18101 233 18102
spec 18094 17 18103
= 8644 148
imp 18105 89
all 18106
imp 18107 89
imp 186 18108
imp 883 18109
+ 15440 1
= 18111 5431
imp 18112 89
all 18113
imp 18114 89
imp 108 18115
imp 10193 18116
all 18117
+ 15284 1
= 18119 148
imp 18120 89
all 18121
imp 18122 89
imp 108 18123
imp 1013 18124
all 18125
all 18126
spec 157 193 1473
spec 18127 5 18128
spec 18118 193 18129
spec 18110 5 18130
mp 219 18131 1473
mp 219 18132 1473
mp 18088 18104 18133
mp 232 18134 1473
mp 18069 18084 18135
mp 5034 5035 18136
intro 18137
mp 4994 4995 18138
intro 18139
intro 18140
gen 18141
gen 18142
gen 18143
mp 253 18065 18144
intro 18145
mp 186 1473 12067
intro 18147
dne 18148
intro 18149
gen 18150
gen 18151
mp 226 18146 18152
intro 18153
imp 7582 89
spec 209 5 14489
imp 449 441
spec 206 5 1473
spec 18157 1 18158
mp 200 18159 1473
mp 204 18156 18160
spec 17044 1 17045
subst 7582 1 5 1473 7596
mp 104 18162 18163
mp 108 1473 18164
intro 18165
mp 18155 18161 18166
intro 18167
gen 18168
gen 18169
mp 222 18154 18170
intro 18171
spec 2851 1 2852
mp 108 18173 1473
mp 187 18174 1473
mp 186 4960 18175
mp 204 18176 1473
mp 2225 2226 18177
intro 18178
dne 18179
intro 18180
intro 18181
gen 18182
gen 18183
mp 215 18172 18184
intro 18185
mp 192 17489 1473
spec 1011 1 1473
= 5166 1
= 1 133
subst 18190 135 17 1473 9284
subst 7032 17 135 18191 7034
= 5166 128
+ 51 5094
+ 112 193
+ 127 6
= 1 18196
= 18196 1
+ 127 4199
= 18199 1
+ 51 5130
= 18201 287
spec 6876 1 6877
refl 5253
law 18204
subst 18202 113 5094 18203 18205
spec 6262 1 6268
subst 18200 5253 18194 18206 18207
= 18196 128
refl 18195
law 18210
subst 18209 193 287 15229 18211
subst 18198 5252 18194 18208 18212
subst 18197 18195 18194 18213 18211
+ 6395 5
= 18215 1
= 7763 6261
spec 4203 112 4204
spec 18217 1 18218
subst 18216 5253 18194 18206 18219
= 5166 13
refl 240
law 18222
subst 18221 239 5362 13681 18223
subst 18189 5363 18194 18220 18224
subst 18189 18194 18195 18214 18225
subst 18193 193 5 15962 18226
subst 18189 135 17 18192 18227
mp 351 18188 18228
intro 18229
mp 1013 1473 18230
intro 18231
gen 18232
mp 196 18187 18233
intro 18234
dne 18235
mp 354 1473 18236
intro 18237
= 112 113
= 1 5383
refl 5381
law 18241
subst 18240 5381 17 5387 18242
subst 18239 0 1 17494 18243
subst 990 25 5 1473 18244
mp 37 1473 18245
intro 18246
dne 18247
mp 354 1473 18248
intro 18249
mp 192 18238 18250
intro 18251
dne 18252
mp 354 1473 18253
intro 18254
gen 18255
mp 107 1473 18256
intro 18257
dne 18258
intro 18259
intro 18260
gen 18261
gen 18262
mp 211 18186 18263
intro 18264
= 8 168
imp 18266 89
all 18267
imp 18268 89
imp 223 18269
all 18270
imp 206 18271
all 18272
imp 97 89
imp 18274 278
all 18275
ind 206
mp 97 1473 14272
intro 18278
dne 18279
intro 18280
gen 18281
mp 18276 18277 18282
= 25 239
imp 18284 89
all 18285
imp 18286 89
spec 174 17 7008
imp 16873 518
spec 18289 1 1473
= 706 6
imp 18291 89
all 18292
imp 18293 89
imp 779 18294
spec 175 17 1473
spec 18295 1 18296
mp 121 18297 1473
subst 2244 193 5 15962 18298
mp 354 1473 18299
intro 18300
mp 449 18290 18301
mp 441 18288 18302
subst 16869 193 5 15962 18303
mp 18287 1473 18304
intro 18305
gen 18306
mp 196 18187 18307
intro 18308
dne 18309
mp 18269 1473 18310
intro 18311
spec 97 6 1473
subst 16802 0 1 17494 18313
mp 18269 1473 18314
intro 18315
mp 192 18312 18316
intro 18317
dne 18318
intro 18319
gen 18320
intro 18321
gen 18322
mp 18273 18283 18323
mp 207 18265 18324
intro 18325
= 193 0
imp 18327 89
= 6 193
imp 18329 89
all 18330
imp 18331 89
imp 18328 18332
imp 198 18333
all 18334
imp 4849 89
= 0 193
imp 18337 89
all 18338
imp 18339 89
imp 18336 18340
ind 198
mp 4849 1473 4899
intro 18343
dne 18344
intro 18345
mp 18341 18342 18346
= 193 193
spec 18330 1 1473
refl 193
law 18350
mp 18348 18349 18351
intro 18352
intro 18353
intro 18354
gen 18355
mp 18335 18347 18356
mp 199 18326 18357
intro 18358
spec 109 5 17845
subst 2938 5 1 1473 2940
mp 7582 18360 18361
mp 204 4961 18362
mp 2225 2226 18363
intro 18364
intro 18365
gen 18366
gen 18367
mp 190 18359 18368
intro 18369
nz 1
law 18371
+ 5 193
= 18373 8818
+ 1 6
= 18375 7099
= 6 0
imp 18376 18377
+ 1 168
= 18379 13
= 168 5
imp 18380 18381
all 18382
spec 46 193 1473
spec 18383 0 18384
spec 18378 5 18385
+ 17 6
= 18387 1
= 1 5381
refl 8818
law 18390
subst 18389 8818 5 8822 18391
subst 15191 5 8818 18392 1473
+ 17 4199
= 18394 1
spec 8681 1 8684
subst 18395 4201 15188 15198 18396
= 18387 25
refl 18373
law 18399
subst 18398 193 287 15229 18400
subst 18388 5239 15188 18397 18401
subst 18388 15188 7 15206 18402
subst 18388 7 8818 18393 18403
mp 18374 18386 18404
mp 18327 18372 18405
mp 89 1473 18406
intro 18407
gen 18408
mp 179 1473 18409
intro 18410
dne 18411
intro 18412
gen 18413
mp 182 18370 18414
intro 18415
spec 17981 1 1473
= 17502 193
subst 2938 5 25 5060 2940
+ 51 42
= 1 345
= 345 1
+ 42 51
+ 5069 51
= 18424 1
+ 1 5360
spec 5240 17 5242
+ 1 5376
+ 5 5378
= 18429 8
refl 18428
law 18431
subst 18430 5376 5360 5377 18432
+ 5069 1
= 18434 5110
spec 22 17 5275
spec 18435 51 18436
subst 18425 18428 18426 18433 18437
subst 18425 18426 18420 18427 18438
s 42
= 1 18424
+ 42 0
s 18442
+ 5069 0
s 18444
= 18445 193
add0 42
law 18447
refl 18443
law 18449
subst 18446 18442 42 18448 18450
addS 42 0
law 18452
subst 18425 18443 18440 18451 18453
refl 18423
law 18455
subst 18441 18423 18440 18454 18456
= 345 193
refl 17559
law 18459
subst 18458 25 42 5097 18460
subst 18422 18440 18423 18457 18461
subst 18422 18423 18420 18439 18462
subst 18421 17559 18420 18463 18460
+ 5362 5
= 18465 1
+ 51 135
= 18467 287
refl 8680
law 18469
subst 18468 25 42 5097 18470
spec 5364 1 5365
subst 18466 8680 18420 18471 18472
= 17502 13
refl 169
law 18475
subst 18474 168 5360 5397 18476
subst 17564 7838 18420 18473 18477
subst 17564 18420 17559 18464 18478
subst 18418 25 5 18419 18479
mp 170 18417 18480
intro 18481
mp 17983 1473 18482
intro 18483
gen 18484
mp 107 1473 18485
intro 18486
dne 18487
intro 18488
gen 18489
gen 18490
mp 176 18416 18491
intro 18492
spec 130 1 1473
+ 113 5
= 18495 18
= 5131 113
= 5130 112
imp 18497 18498
= 2101 8
= 2100 5
imp 18500 18501
all 18502
spec 40 113 1473
spec 18503 17 18504
spec 18499 5 18505
+ 5130 17
= 18507 1
+ 1 5069
+ 133 5
= 1 18510
= 18510 1
+ 5784 5
= 18513 1
+ 5 5094
spec 32 112 12960
+ 17 5130
= 18517 25
refl 5110
law 18519
subst 18518 113 5094 18203 18520
+ 5784 1
= 18522 9338
spec 8106 112 8107
spec 18523 1 18524
subst 18514 5110 18515 18521 18525
subst 18514 18515 18509 18516 18526
= 18510 13
refl 159
law 18529
subst 18528 135 5069 9327 18530
subst 18512 18434 18509 18527 18531
subst 18511 159 18509 18532 18530
+ 5094 5
+ 1625 17
= 18535 1
+ 1 135
+ 5 133
= 18538 8
refl 18537
law 18540
subst 18539 135 5069 9327 18541
+ 1625 1
= 18543 5113
spec 22 112 5275
spec 18544 5 18545
subst 18536 18537 18509 18542 18546
= 18507 42
refl 18495
law 18549
subst 18548 113 5094 18203 18550
subst 18508 18534 18509 18547 18551
subst 18508 18509 159 18533 18552
subst 18508 159 18 1473 18553
mp 18496 18506 18554
mp 114 18494 18555
intro 18556
mp 132 1473 18557
intro 18558
gen 18559
mp 162 1473 18560
intro 18561
dne 18562
intro 18563
gen 18564
gen 18565
gen 18566
mp 167 18493 18567
intro 18568
* 519 112
+ 18570 1
= 18571 146
imp 18572 89
all 18573
imp 18574 89
* 659 127
+ 18576 1
= 18577 18570
imp 18578 89
all 18579
imp 18580 89
+ 13316 5432
+ 18570 18582
= 18583 146
spec 18579 18582 1473
+ 13340 64
+ 18576 18586
= 18587 5863
= 1 1984
refl 622
law 18590
subst 18589 622 127 1473 18591
subst 1406 127 622 18592 9013
* 1984 5
+ 13340 18594
+ 18576 18595
* 1984 1
= 18596 18597
= 1 5130
refl 113
law 18600
subst 18599 113 17 1473 18601
subst 7032 17 113 18602 7034
= 18596 1
+ 13316 13443
+ 5946 18605
+ 64 18606
* 622 113
* 1984 5130
= 1 18609
= 18609 1
* 1838 5094
+ 17 659
* 18613 1625
= 18614 1
+ 64 13316
+ 5946 13443
+ 18616 18617
+ 13339 13340
* 127 659
+ 12590 18620
+ 18619 18621
= 18622 1
+ 13316 18617
+ 64 18624
+ 13340 18621
+ 13339 18626
= 18627 13357
+ 13340 12617
+ 12590 14642
= 18629 18630
spec 15634 5946 15635
spec 18631 13443 18632
refl 18625
law 18634
subst 18628 18624 18606 18633 18635
+ 18619 1
+ 13339 14642
= 18637 18638
spec 13463 13316 13464
spec 18639 18617 18640
subst 18623 18625 18607 18636 18641
* 5 5094
* 519 5094
+ 18643 18644
* 17 1625
* 659 1625
+ 18646 18647
= 18648 1
+ 18616 18644
+ 18619 18647
= 18651 18637
= 18647 1
+ 12884 18570
+ 13161 18576
= 18655 1
+ 5946 18570
+ 12590 18576
= 18658 12617
spec 13168 112 13169
refl 18657
law 18661
subst 18659 18570 13443 18660 18662
+ 1 18576
= 18655 18664
refl 18654
law 18666
subst 18665 12884 5946 13170 18667
subst 18656 18657 18617 18663 18668
* 659 8
+ 13161 13167
= 18670 18671
* 666 8
* 666 5
+ 18674 15778
= 18673 18675
all 18676
spec 74 519 1473
spec 18677 1 18678
spec 18672 112 18679
subst 18653 18654 18617 18669 18680
refl 18650
law 18682
subst 18652 18644 18617 18681 18683
+ 1 18647
= 18648 18685
= 18646 1
+ 59 13316
+ 69 13340
= 18689 15473
refl 18688
law 18691
subst 18690 59 64 14698 18692
spec 8771 1 8772
spec 72 112 18694
subst 18687 18688 18616 18693 18695
refl 18645
law 18697
subst 18686 18643 18616 18696 18698
subst 18649 18650 18618 18684 18699
* 18613 1
+ 70 13167
= 18701 18702
* 135 1
+ 418 59
= 18704 18705
all 18706
spec 80 5 1473
spec 18707 519 18708
spec 18703 5094 18709
subst 18615 18645 18618 18700 18710
subst 18615 18618 18607 18642 18711
* 1838 113
* 18613 5130
= 18714 18701
refl 18713
law 18716
subst 18715 113 5094 18203 18717
* 1 5130
= 18609 18719
spec 12831 5 12832
refl 18608
law 18722
subst 18720 622 1838 18721 18723
subst 18611 18713 18612 18718 18724
subst 18611 18612 18607 18712 18725
subst 18610 18608 18607 18726 18723
+ 5946 13316
+ 64 18728
+ 13443 18729
+ 12590 13340
+ 13339 18731
+ 18620 18732
= 18733 1
+ 13443 18728
+ 64 18735
+ 18620 18731
+ 13339 18737
= 18738 13357
= 18737 1
+ 13443 13316
+ 5946 18741
+ 18620 13340
+ 12590 18743
= 18744 12617
+ 18620 1
+ 1 18620
= 18746 18747
spec 15 13443 1473
spec 18748 13316 18749
refl 18742
law 18751
subst 18745 18741 18605 18750 18752
+ 18620 12617
+ 12590 18746
= 18754 18755
* 519 666
+ 18757 8
+ 18757 1
+ 5 18759
= 18758 18760
all 18761
spec 34 13443 1473
spec 18762 5946 18763
spec 18756 13316 18764
subst 18740 18742 18606 18753 18765
refl 18736
law 18767
subst 18739 18735 18606 18766 18768
+ 18620 13357
+ 13339 18746
= 18770 18771
spec 18762 64 18763
spec 18772 18728 18773
subst 18734 18736 18607 18769 18774
* 622 1
+ 13316 18776
+ 13443 18777
+ 18620 18595
= 18779 18746
= 18595 1
+ 64 5946
+ 13316 18782
+ 13339 12590
+ 13340 18784
= 18785 1
+ 13316 5946
+ 64 18787
+ 13340 12590
+ 13339 18789
= 18790 13357
spec 15474 5946 15475
refl 18788
law 18793
subst 18791 18787 18728 18792 18794
+ 13340 13357
= 18796 18638
spec 15634 64 15635
spec 18797 5946 18798
subst 18786 18788 18729 18795 18799
= 18595 14642
= 18594 1
* 1838 1
* 18613 5
= 18804 1
+ 59 12884
+ 69 13161
= 18807 1
+ 64 12884
+ 13339 13161
= 18810 13357
refl 18809
law 18812
subst 18811 12884 5946 13170 18813
= 18807 13174
refl 18806
law 18816
subst 18815 59 64 14698 18817
subst 18808 18809 18782 18814 18818
spec 18703 1 18709
subst 18805 18806 18782 18819 18820
= 18594 64
refl 18776
law 18823
subst 18822 622 1838 18721 18824
subst 18802 18803 18782 18821 18825
refl 18777
law 18827
subst 18801 18776 18782 18826 18828
subst 18781 18783 18729 18800 18829
refl 18778
law 18831
subst 18780 18777 18729 18830 18832
+ 1 18595
= 18596 18834
+ 18570 18777
refl 18836
law 18837
subst 18835 18570 13443 18660 18838
subst 18604 18778 18730 18833 18839
subst 18604 18730 18607 18775 18840
subst 18604 18607 18608 18727 18841
subst 18598 113 17 18603 18842
subst 18588 622 127 18593 18843
mp 18584 18585 18844
intro 18845
mp 18581 1473 18846
intro 18847
gen 18848
mp 116 1473 18849
intro 18850
dne 18851
mp 18575 1473 18852
intro 18853
gen 18854
mp 131 1473 18855
intro 18856
dne 18857
intro 18858
intro 18859
gen 18860
gen 18861
gen 18862
gen 18863
mp 158 18569 18864
intro 18865
+ 5809 1
= 18867 133
imp 18868 89
all 18869
imp 18870 89
+ 659 127
+ 18872 1
= 18873 5809
imp 18874 89
all 18875
imp 18876 89
+ 5809 8
= 18878 133
spec 18875 8 1473
+ 18872 18
= 18881 5094
= 18881 1985
= 18881 1
+ 5 5787
+ 1 18885
+ 622 113
+ 1984 5130
= 1 18888
= 18888 1
+ 1838 5094
+ 18613 1625
= 18892 1
+ 1 5787
+ 5 18894
spec 32 5787 12960
+ 519 5094
+ 5 18897
+ 659 1625
+ 17 18899
= 18900 25
= 18899 1
+ 1 5809
+ 5 18872
= 18904 8
spec 12831 112 12832
refl 18903
law 18907
subst 18905 5809 5787 18906 18908
+ 666 8
+ 5 1483
= 18910 18911
all 18912
spec 34 519 1473
spec 18913 1 18914
spec 5642 112 18915
subst 18902 18903 18894 18909 18916
refl 18898
law 18918
subst 18901 18897 18894 18917 18919
+ 18613 1
+ 17 1345
= 18921 18922
spec 8106 519 8107
spec 18923 5094 18924
subst 18893 18898 18895 18920 18925
subst 18893 18895 18886 18896 18926
+ 1838 113
+ 18613 5130
= 18929 18921
refl 18928
law 18931
subst 18930 113 5094 18203 18932
+ 1 5130
= 18888 18934
refl 18887
law 18936
subst 18935 622 1838 18721 18937
subst 18890 18928 18891 18933 18938
subst 18890 18891 18886 18927 18939
subst 18889 18887 18886 18940 18937
+ 5787 13
+ 127 659
+ 18943 995
= 18944 1
+ 1 1838
+ 112 18946
+ 5 18613
+ 127 18948
= 18949 1
+ 112 1838
+ 1 18951
+ 127 18613
+ 5 18953
= 18954 8
spec 9339 519 9340
refl 18952
law 18957
subst 18955 18951 18885 18956 18958
spec 5114 1838 13104
subst 18950 18952 18886 18959 18960
+ 519 13
+ 112 18962
+ 659 995
+ 127 18964
= 18965 128
= 18964 1
+ 1 622
+ 5 1984
= 18969 8
refl 18968
law 18971
subst 18970 622 1838 18721 18972
spec 5642 5 18915
subst 18967 18968 18946 18973 18974
refl 18963
law 18976
subst 18966 18962 18946 18975 18977
+ 18943 1
+ 127 1345
= 18979 18980
spec 6504 519 6505
spec 18981 13 18982
subst 18945 18963 18947 18978 18983
subst 18945 18947 18886 18961 18984
+ 5787 8
+ 18943 18
= 18987 18979
refl 18986
law 18989
subst 18988 8 13 12906 18990
+ 1 18
= 18881 18992
refl 18878
law 18994
subst 18993 5809 5787 18906 18995
subst 18884 18986 18942 18991 18996
subst 18884 18942 18886 18985 18997
subst 18884 18886 18887 18941 18998
subst 18883 113 17 18603 18999
subst 18882 622 127 18593 19000
mp 18879 18880 19001
intro 19002
mp 18877 1473 19003
intro 19004
gen 19005
mp 116 1473 19006
intro 19007
dne 19008
mp 18871 1473 19009
intro 19010
gen 19011
mp 131 1473 19012
intro 19013
dne 19014
intro 19015
intro 19016
gen 19017
gen 19018
gen 19019
gen 19020
mp 145 18866 19021
intro 19022
= 5112 17
spec 8190 8 1473
+ 519 18
= 19026 1
= 19026 13
= 1 2100
subst 19029 5130 112 1473 10357
subst 7024 112 5130 19030 7026
+ 1 1625
+ 2100 5
= 1 19033
= 19033 1
+ 10533 5
= 19036 1
+ 5 5724
spec 32 127 12960
+ 17 622
= 19040 25
spec 5668 1 5669
refl 5113
law 19043
subst 19041 128 5724 19042 19044
+ 10533 1
+ 17 1240
= 19046 19047
spec 8106 127 8107
spec 19048 1 19049
subst 19037 5113 19038 19045 19050
subst 19037 19038 19032 19039 19051
= 19033 13
spec 5668 5 5669
refl 5131
law 19055
subst 19053 5130 1625 19054 19056
subst 19035 18543 19032 19052 19057
subst 19034 5131 19032 19058 19056
+ 127 13
+ 519 995
= 19061 1
+ 5 2100
= 19063 8
refl 18934
law 19065
subst 19064 5130 1625 19054 19066
spec 5643 1 5644
spec 6265 5 19068
subst 19062 18934 19032 19067 19069
= 19026 1240
refl 5112
law 19072
subst 19071 8 13 12906 19073
subst 19027 19060 19032 19070 19074
subst 19027 19032 5131 19059 19075
subst 19028 5130 112 19031 19076
subst 19027 113 17 18603 19077
mp 19024 19025 19078
intro 19079
mp 8192 1473 19080
intro 19081
gen 19082
mp 116 1473 19083
intro 19084
dne 19085
mp 7691 1473 19086
intro 19087
gen 19088
mp 116 1473 19089
intro 19090
dne 19091
intro 19092
intro 19093
gen 19094
gen 19095
gen 19096
mp 126 19023 19097
intro 19098
= 8818 1
spec 106 0 1473
= 5381 1
subst 19102 5 1 1473 8822
mp 19100 19101 19103
intro 19104
intro 19105
gen 19106
gen 19107
mp 111 19099 19108
intro 19109
= 7279 193
spec 100 51 1473
= 1 6
subst 19113 193 287 15229 18351
subst 15215 287 193 19114 15213
mp 19111 19112 19115
intro 19116
gen 19117
mp 103 19110 19118
intro 19119
spec 95 1 1473
spec 3 1 1473
mp 3 19121 19122
intro 19123
gen 19124
mp 98 19120 19125
intro 19126
= 7099 1
spec 90 0 1473
mp 19128 19129 15219
intro 19130
gen 19131
mp 93 19127 19132
intro 19133
* 69 193
* 5 193
* 17 19136
= 19135 19137
imp 84 19138
all 19139
* 59 0
* 5 7109
= 19141 19142
ind 84
* 69 0
= 19145 1
* 5 0
* 17 0
= 19148 70
= 1 19147
mul0 1
law 19151
refl 7109
law 19153
subst 19150 7109 0 19152 19154
refl 19147
law 19156
subst 19149 0 7109 19155 19157
= 1 19148
mul0 5
law 19160
subst 19159 19147 0 19161 19157
subst 7873 19147 19142 19158 19162
mul0 59
law 19164
subst 19146 0 19142 19163 19165
mp 19143 19144 19166
* 503 6
= 19168 1
+ 82 69
* 503 5
+ 19171 503
= 19172 1
+ 83 69
+ 15885 503
= 19175 1
+ 59 5
* 17 19177
+ 69 17
* 112 19179
= 19180 418
* 17 6
= 1 19182
mulS 5 1
law 19184
refl 19136
law 19186
subst 19183 19136 19177 19185 19187
refl 19178
law 19189
subst 19181 19177 19136 19188 19190
= 1 19180
* 112 392
+ 15885 418
= 19193 19194
spec 5435 59 5436
spec 19195 5 19196
subst 19192 19178 19174 19197 19190
subst 19176 19178 19137 19191 19198
= 19172 14997
refl 19170
law 19201
subst 19200 82 83 1473 19202
subst 19173 19174 19137 19199 19203
mulS 69 1
law 19205
subst 19169 19170 19137 19204 19206
intro 19207
gen 19208
mp 19140 19167 19209
gen 19210
gen 19211
mp 87 19134 19212
intro 19213
* 1062 5
= 19215 1
* 1 18
* 5 1062
= 19218 1
+ 14610 64
+ 13316 13339
= 19221 1
+ 70 64
+ 148 13339
= 19224 17171
spec 66 1 1473
spec 65 5 19226
refl 19223
law 19228
subst 19225 64 59 19227 19229
+ 1 13339
= 19221 19231
spec 65 17 19226
refl 19220
law 19234
subst 19232 14610 70 19233 19235
subst 19222 19223 77 19230 19236
* 5 113
+ 13316 59
= 19238 19239
spec 73 17 12777
spec 19240 5 19241
subst 19219 19220 77 19237 19242
* 1062 1
* 1 1062
= 19244 19245
spec 66 18 1473
spec 19246 1 19247
subst 19216 19217 77 19243 19248
gen 19249
gen 19250
gen 19251
mp 81 19214 19252
intro 19253
* 17 18373
* 17 193
+ 69 19256
= 19255 19257
imp 72 19258
all 19259
* 5 7099
+ 59 19147
= 19261 19262
ind 72
* 17 8818
= 19265 1
= 69 1
+ 59 0
+ 69 0
= 19269 392
refl 19268
law 19271
subst 19270 0 19147 19162 19272
= 1 19269
add0 59
law 19275
subst 19274 19268 59 19276 19272
subst 19267 19268 19262 19273 19277
= 19265 70
refl 19261
law 19280
subst 19279 7099 1 15219 19281
subst 19266 59 19262 19278 19282
mp 19263 19264 19283
* 112 18387
= 19285 1
* 17 9
* 112 5164
= 19288 1
+ 68 17
* 112 18
+ 19291 112
= 19292 1
+ 71 17
+ 503 148
+ 19295 112
= 19296 1
+ 70 17
+ 69 19298
+ 148 112
+ 503 19300
= 19301 17871
* 112 6
= 1 19303
mulS 17 1
law 19305
refl 19256
law 19307
subst 19304 19256 19298 19306 19308
refl 19299
law 19310
subst 19302 19298 19256 19309 19311
+ 19295 1
+ 503 17171
= 19313 19314
+ 13311 5
+ 19316 1
+ 13311 8
= 19317 19318
all 19319
spec 23 69 1473
spec 19320 70 19321
spec 19315 17 19322
subst 19297 19299 19257 19312 19323
= 19292 5094
refl 19290
law 19326
subst 19325 68 71 1473 19327
subst 19293 19294 19257 19324 19328
mulS 17 8
law 19330
subst 19289 19290 19257 19329 19331
= 19285 418
addS 5 1
law 19334
refl 19255
law 19336
subst 19333 18373 9 19335 19337
subst 19286 19287 19257 19332 19338
intro 19339
gen 19340
mp 19260 19284 19341
gen 19342
gen 19343
mp 75 19254 19344
intro 19345
= 19136 16714
imp 65 19347
all 19348
= 7109 48
ind 65
= 19147 1
* 0 5
= 1 19353
spec 49 1 1473
refl 48
law 19356
subst 19354 48 0 19355 19357
subst 19352 0 48 19358 19152
mp 19350 19351 19359
= 19182 1
= 19179 1
+ 64 5
* 6 17
= 1 19364
spec 62 1 1473
spec 61 5 19366
refl 16714
law 19368
subst 19365 16714 19363 19367 19369
= 19179 42
refl 19177
law 19372
subst 19371 59 64 1473 19373
subst 19362 19363 16714 19370 19374
subst 19361 19177 16714 19375 19185
intro 19376
gen 19377
mp 19349 19360 19378
gen 19379
mp 67 19346 19380
intro 19381
* 6 193
+ 19136 193
= 19383 19384
imp 61 19385
all 19386
+ 7109 0
= 17310 19388
ind 61
= 17314 1
+ 19147 0
= 1 19392
add0 7109
law 19394
refl 19388
law 19396
subst 19393 19388 7109 19395 19397
subst 7873 7109 19388 19398 19155
subst 19391 0 19388 19399 17318
mp 19389 19390 19400
* 168 6
= 19402 1
+ 15438 168
= 19404 1
+ 60 6
+ 69 5
+ 19407 168
= 19408 1
+ 60 5
s 19410
+ 19407 17
s 19412
= 19413 1
+ 19177 1
s 19415
+ 19179 5
s 19417
= 19418 1
+ 19177 193
+ 19179 6
= 19421 18375
refl 19420
law 19423
subst 19422 19177 19136 19188 19424
= 1 19421
addS 19177 1
law 19427
subst 19426 19420 19416 19428 19424
subst 19419 19420 19384 19425 19429
= 19413 193
+ 19407 1
+ 392 5
= 19432 19433
+ 592 1
+ 17871 5
= 19435 19436
all 19437
spec 29 59 1473
spec 19438 1 19439
spec 19434 5 19440
refl 19411
law 19442
subst 19431 19410 19415 19441 19443
subst 19414 19416 19384 19430 19444
addS 60 5
law 19446
subst 19409 19411 19384 19445 19447
= 19404 18379
subst 19449 58 60 1473 17439
subst 19405 19406 19384 19448 19450
mulS 6 1
law 19452
subst 19403 17437 19384 19451 19453
intro 19454
gen 19455
mp 19387 19401 19456
gen 19457
mp 63 19382 19458
intro 19459
* 51 193
= 19461 193
imp 56 19462
all 19463
* 51 0
= 19465 0
ind 56
mul0 51
law 19468
mp 19466 19467 19469
* 51 6
= 19471 1
+ 55 51
+ 5469 51
= 19474 1
+ 55 0
s 19476
+ 5469 0
s 19478
= 19479 1
s 55
s 5469
= 19482 193
refl 19481
law 19484
subst 19483 55 1 1473 19485
= 19479 193
add0 55
law 19488
refl 19477
law 19490
subst 19487 19476 55 19489 19491
subst 19480 19481 193 19486 19492
addS 55 0
law 19494
subst 19475 19477 193 19493 19495
mulS 51 1
law 19497
subst 19472 19473 193 19496 19498
intro 19499
gen 19500
mp 19464 19470 19501
mp 57 19460 19502
intro 19503
= 8758 1
+ 7109 1
+ 19147 5
= 19507 1
= 19507 13
refl 19506
law 19510
subst 19509 7109 0 19152 19511
subst 19508 2 1 19122 19512
mulS 1 0
law 19514
subst 19505 19506 1 19513 19515
gen 19516
mp 54 19504 19517
intro 19518
* 0 193
= 19520 0
imp 49 19521
all 19522
= 281 0
ind 49
mp 19524 19525 7898
* 0 6
= 19527 1
+ 48 0
+ 19353 0
= 19530 1
add0 48
law 19532
subst 19531 48 0 1473 19533
mulS 0 1
law 19535
subst 19528 19529 0 19534 19536
intro 19537
gen 19538
mp 19523 19526 19539
mp 50 19519 19540
intro 19541
= 113 25
imp 19543 1386
= 128 8
imp 19545 1385
all 19546
spec 40 17 1473
spec 19547 5 19548
spec 19544 1 19549
= 135 1
= 5069 1
spec 14 5 15212
subst 19552 13 8 19553 1473
subst 19551 42 8 19554 5097
mp 36 19550 19555
intro 19556
gen 19557
gen 19558
gen 19559
mp 47 19542 19560
intro 19561
+ 17 193
= 19563 18373
imp 19564 37
imp 38 19565
all 19566
= 8818 7099
imp 19568 104
ind 38
subst 19102 7099 1 15219 1473
subst 2848 8818 1 19571 18392
intro 19572
mp 19569 19570 19573
= 17559 9
inj 25 8
law 19576
+ 112 6
= 19578 1
subst 19579 18373 9 19335 1473
= 1 19578
addS 17 1
law 19582
refl 19563
law 19584
subst 19581 19563 17559 19583 19585
subst 18422 19563 9 19580 19586
mp 19575 19577 19587
mp 36 1473 19588
intro 19589
intro 19590
gen 19591
mp 19567 19574 19592
gen 19593
gen 19594
mp 41 19562 19595
intro 19596
+ 112 18
= 19598 1
+ 1062 5
= 19600 1
+ 995 1
spec 8104 1 8108
= 19600 13
refl 19
law 19605
subst 19604 18 995 7943 19606
subst 19601 19602 31 19603 19607
= 1 19600
= 1063 7612
spec 5133 5 5134
spec 19610 1 19611
subst 19609 19 20 19612 19606
subst 19599 19 31 19608 19613
gen 19614
gen 19615
gen 19616
mp 35 19597 19617
intro 19618
+ 17 13
+ 135 17
= 1 19621
spec 5133 1 5134
spec 8105 5 19623
refl 26
law 19625
subst 19622 26 19620 19624 19626
= 19598 113
refl 20
law 19629
subst 19628 8 13 12906 19630
subst 19599 19620 26 19627 19631
subst 19601 20 26 19632 19612
gen 19633
gen 19634
gen 19635
mp 30 19619 19636
intro 19637
+ 18 193
+ 17 18373
= 19639 19640
imp 21 19641
all 19642
+ 8 0
+ 5 7099
= 19644 19645
ind 21
+ 18 0
= 19648 1
= 18 25
= 1 8818
refl 7099
law 19652
subst 19651 7099 1 15219 19653
refl 8
law 19655
subst 19650 1 7099 19654 19656
add0 8
law 19658
subst 19649 8 19645 19657 19659
mp 19646 19647 19660
+ 1062 6
= 19662 1
s 19
s 19600
= 19665 1
s 20
s 19598
= 19668 1
+ 17 9
+ 112 5164
= 19671 113
= 1 18387
subst 19673 18373 9 19335 18400
refl 19670
law 19675
subst 19672 9 18373 19674 19676
= 1 19671
addS 17 8
law 19679
subst 19678 19670 19667 19680 19676
subst 19669 19670 19640 19677 19681
= 19665 193
refl 19664
law 19684
subst 19683 19 20 1473 19685
subst 19666 19667 19640 19682 19686
addS 18 1
law 19688
subst 19663 19664 19640 19687 19689
intro 19690
gen 19691
mp 19643 19661 19692
gen 19693
gen 19694
mp 24 19638 19695
intro 19696
= 18373 15183
imp 14 19698
all 19699
= 7099 2
ind 14
+ 0 5
= 1 19703
refl 2
law 19705
subst 19704 2 1 19122 19706
subst 19100 1 2 19707 15219
mp 19701 19702 19708
= 5164 1
s 13
= 1 15186
spec 11 1 1473
spec 10 5 19713
subst 19712 15183 19711 19714 15231
= 5164 193
refl 9
law 19717
subst 19716 8 13 1473 19718
subst 19710 19711 15183 19715 19719
subst 18388 9 15183 19720 19335
intro 19721
gen 19722
mp 19700 19709 19723
gen 19724
mp 16 19697 19725
intro 19726
+ 6 193
s 18373
= 19728 19729
imp 10 19730
all 19731
+ 193 0
= 19733 15216
ind 10
+ 6 0
= 19736 1
subst 18329 1 7099 19654 18351
add0 193
law 19739
subst 19737 193 15216 19738 19740
mp 19734 19735 19741
+ 168 6
= 19743 1
s 7
s 15189
= 19746 1
s 9
s 5164
= 19749 193
refl 19748
law 19751
subst 19750 9 18373 19674 19752
= 19746 193
refl 19745
law 19755
subst 19754 7 9 1473 19756
subst 19747 19748 19729 19753 19757
addS 6 1
law 19759
subst 19744 19745 19729 19758 19760
intro 19761
gen 19762
mp 19732 19742 19763
gen 19764
mp 12 19727 19765
intro 19766
+ 0 193
= 19768 193
imp 3 19769
all 19770
= 7891 0
ind 3
mp 19772 19773 7893
+ 0 6
= 19775 1
s 2
s 19703
= 19778 193
refl 19777
law 19780
subst 19779 2 1 1473 19781
addS 0 1
law 19783
subst 19776 19777 193 19782 19784
intro 19785
gen 19786
mp 19771 19774 19787
mp 4 19767 19788"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → (((((((∀ n7 : Nat, ((((n5 * n5) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n2) + n7) = ((Nat.succ n5) * (Nat.succ n5))) → False)) → False) → False)) → False) → ((((((n5 * n5) + n6) = n2) → ((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n5) → False)) → False) → (((n3 = n6) → ((n4 = n5) → False)) → False)) → ((((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False) → (((n3 = n5) → (((n5 + n4) = n6) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((n3 = n0) → ((n4 = n1) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((∀ n6 : Nat, ((((n3 * n3) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((((((n3 * n3) + n4) = n0) → ((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n3) → False)) → False) → (((n1 = n4) → ((n2 = n3) → False)) → False)) → ((((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → (((n1 = n3) → (((n3 + n2) = n4) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → (n5 = ((n2 * n2) + n1))) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n5 = (((n1 * n1) + n1) + n2))) → False)) → False) → (n5 = n0))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((((∀ n5 : Nat, ((((n3 * n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → ((((((n3 * n3) + n4) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((n1 = n4) → ((n2 = n3) → False)) → False)) → ((((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False) → (((n1 = n3) → (((n3 + n2) = n4) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((n1 + n2) + n5) = n0) → False)) → False) → ((((((n0 = 0) → False) → ((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False)) → (((n0 = 0) → (((n1 = 0) → ((n2 = 0) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = ((n1 * n1) + n0))) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = (((n0 * n0) + n0) + n1))) → False)) → False) → ((((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((n0 + n1) + n3) = n2) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n6) → False)) → False) → (n2 = ((n6 * n6) + n5))) → ((((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → (n2 = (((n5 * n5) + n5) + n6))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((n3 = 0) → ((n4 = 0) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = (((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (((((n3 = (Nat.succ 0)) → ((n4 = 0) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = ((((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (((n3 = (Nat.succ 0)) → ((n4 = (Nat.succ 0)) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = ((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n0) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n2) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n4) + n6) = n3) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n8) → False)) → False) → (n4 = ((n8 * n8) + n7))) → ((((∀ n9 : Nat, (((n8 + n9) = n7) → False)) → False) → (n4 = (((n7 * n7) + n7) + n8))) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n4) → False)) → False) → (n1 = ((n4 * n4) + n3))) → ((((∀ n9 : Nat, (((n4 + n9) = n3) → False)) → False) → (n1 = (((n3 * n3) + n3) + n4))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n5 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n3) → (((((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n6) + n8) = n5) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n7) + n9) = n6) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n11) → False)) → False) → (n7 = ((n11 * n11) + n10))) → ((((∀ n12 : Nat, (((n11 + n12) = n10) → False)) → False) → (n7 = (((n10 * n10) + n10) + n11))) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = n7) → False)) → False) → (n4 = ((n7 * n7) + n6))) → ((((∀ n12 : Nat, (((n7 + n12) = n6) → False)) → False) → (n4 = (((n6 * n6) + n6) + n7))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((((∃ n7 : Nat, (((n5 * n5) + n7) = n2)) ∧ (∃ n7 : Nat, (((Nat.succ n2) + n7) = ((Nat.succ n5) * (Nat.succ n5))))) ∧ ((((n5 * n5) + n6) = n2) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = n5)) → ((n3 = n6) ∧ (n4 = n5))) ∧ ((∃ n7 : Nat, ((n5 + n7) = n6)) → ((n3 = n5) ∧ ((n5 + n4) = n6)))))) → ((n3 = n0) ∧ (n4 = n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((n3 * n3) + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = ((Nat.succ n3) * (Nat.succ n3))))) ∧ ((((n3 * n3) + n4) = n0) ∧ (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n3)) → ((n1 = n4) ∧ (n2 = n3))) ∧ ((∃ n6 : Nat, ((n3 + n6) = n4)) → ((n1 = n3) ∧ ((n3 + n2) = n4)))))) → ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (n5 = ((n2 * n2) + n1))) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n5 = (((n1 * n1) + n1) + n2)))) → (n5 = n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n3 * n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((Nat.succ n0) + n5) = ((Nat.succ n3) * (Nat.succ n3))))) ∧ ((((n3 * n3) + n4) = n0) ∧ (((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((n1 = n4) ∧ (n2 = n3))) ∧ ((∃ n5 : Nat, ((n3 + n5) = n4)) → ((n1 = n3) ∧ ((n3 + n2) = n4)))))) → ((∃ n5 : Nat, ((n1 + n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) ∧ ((∃ n5 : Nat, (((n1 + n2) + n5) = n0)) ∧ ((((n0 = 0) → False) → (∃ n5 : Nat, (((Nat.succ n1) + n5) = n0))) ∧ ((n0 = 0) → ((n1 = 0) ∧ (n2 = 0))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = ((n1 * n1) + n0))) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = (((n0 * n0) + n0) + n1)))) → ((∃ n3 : Nat, ((n0 + n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n2)) ∧ (∃ n3 : Nat, (((n0 + n1) + n3) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0)) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1)) → ((((∃ n7 : Nat, (((Nat.succ n5) + n7) = n6)) → (n2 = ((n6 * n6) + n5))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n5)) → (n2 = (((n5 * n5) + n5) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) ∧ (((n3 = 0) → ((n4 = 0) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = (((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ (((n3 = 0) → ((n4 = (Nat.succ 0)) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ (((n3 = (Nat.succ 0)) → ((n4 = 0) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = ((((Nat.succ (Nat.succ 0)) * ((Nat.succ (Nat.succ 0)) * n2)) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ ((n3 = (Nat.succ 0)) → ((n4 = (Nat.succ 0)) → ((n0 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = ((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) + (Nat.succ 0)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n0) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n2)) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n4) + n6) = n3)) ∧ ((((∃ n9 : Nat, (((Nat.succ n7) + n9) = n8)) → (n4 = ((n8 * n8) + n7))) ∧ ((∃ n9 : Nat, ((n8 + n9) = n7)) → (n4 = (((n7 * n7) + n7) + n8)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n3) + n9) = n4)) → (n1 = ((n4 * n4) + n3))) ∧ ((∃ n9 : Nat, ((n4 + n9) = n3)) → (n1 = (((n3 * n3) + n3) + n4)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = n0)) ∧ ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ (∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)))))))))))))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n5) = n3)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n5 + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) = n3) ∧ (((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n6) + n8) = n5)) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n7) + n9) = n6)) ∧ ((((∃ n12 : Nat, (((Nat.succ n10) + n12) = n11)) → (n7 = ((n11 * n11) + n10))) ∧ ((∃ n12 : Nat, ((n11 + n12) = n10)) → (n7 = (((n10 * n10) + n10) + n11)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n6) + n12) = n7)) → (n4 = ((n7 * n7) + n6))) ∧ ((∃ n12 : Nat, ((n7 + n12) = n6)) → (n4 = (((n6 * n6) + n6) + n7)))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = n3)) ∧ ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n3)))))))))))))))))))))))))))) :=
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
