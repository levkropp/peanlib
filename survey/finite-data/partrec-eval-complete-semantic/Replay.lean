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
imp 512 6
* 192 47
s 514
= 223 515
imp 516 6
all 517
imp 518 6
* 2 515
+ 520 57
= 29 521
imp 522 6
all 523
imp 524 6
imp 525 6
imp 519 526
imp 527 6
= 118 4
imp 529 6
all 530
imp 531 6
* 38 0
s 533
= 52 534
imp 535 6
all 536
imp 537 6
* 2 534
+ 539 47
= 391 540
imp 541 6
all 542
imp 543 6
imp 544 6
imp 538 545
imp 546 6
imp 547 493
imp 532 548
all 549
all 550
imp 551 6
imp 528 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 557 6
all 558
imp 559 6
all 560
all 561
all 562
all 563
+ 271 2
* 51 391
s 566
= 565 567
imp 568 6
all 569
imp 570 6
* 2 567
+ 572 189
= 412 573
imp 574 6
all 575
imp 576 6
imp 577 6
imp 571 578
imp 579 6
v n12
s 581
+ 582 2
* 51 4
s 584
= 583 585
imp 586 6
all 587
imp 588 6
* 2 585
+ 590 581
= 0 591
imp 592 6
all 593
imp 594 6
imp 595 6
imp 589 596
imp 597 6
v n11
s 599
+ 600 2
* 51 10
s 602
= 601 603
imp 604 6
all 605
imp 606 6
* 2 603
+ 608 599
= 11 609
imp 610 6
all 611
imp 612 6
imp 613 6
imp 607 614
imp 615 6
v n10
s 617
+ 618 2
* 51 29
s 620
= 619 621
imp 622 6
all 623
imp 624 6
* 2 621
+ 626 617
= 57 627
imp 628 6
all 629
imp 630 6
imp 631 6
imp 625 632
imp 633 6
imp 634 6
imp 616 635
imp 636 6
imp 637 6
imp 598 638
imp 639 6
imp 640 6
imp 580 641
imp 642 6
v n13
* 36 644
s 645
= 193 646
imp 647 6
all 648
imp 649 6
v n14
* 2 646
+ 652 10
= 651 653
imp 654 6
all 655
imp 656 6
imp 657 6
imp 650 658
imp 659 6
* 36 599
s 661
= 223 662
imp 663 6
all 664
imp 665 6
* 2 662
+ 667 57
= 581 668
imp 669 6
all 670
imp 671 6
imp 672 6
imp 666 673
imp 674 6
* 36 412
s 676
= 118 677
imp 678 6
all 679
imp 680 6
* 2 677
+ 682 29
= 617 683
imp 684 6
all 685
imp 686 6
imp 687 6
imp 681 688
imp 689 6
* 36 0
s 691
= 52 692
imp 693 6
all 694
imp 695 6
* 2 692
+ 697 47
= 391 698
imp 699 6
all 700
imp 701 6
imp 702 6
imp 696 703
imp 704 6
imp 705 6
imp 690 706
imp 707 6
imp 708 6
imp 675 709
imp 710 6
imp 711 6
imp 660 712
imp 713 6
+ 29 10
s 715
+ 716 2
v n18
= 717 718
imp 719 6
all 720
imp 721 6
imp 384 6
imp 200 723
imp 724 6
imp 725 6
= 2 51
imp 727 6
imp 334 728
imp 729 6
imp 730 6
= 10 272
= 57 298
imp 296 733
= 57 307
imp 305 735
imp 736 6
imp 734 737
imp 738 6
imp 739 60
imp 740 6
imp 741 6
imp 732 742
imp 743 6
imp 744 6
all 745
imp 746 6
imp 747 6
all 748
imp 749 6
imp 750 6
= 10 313
= 29 2
imp 753 6
imp 739 754
imp 755 6
imp 756 6
imp 752 757
imp 758 6
imp 759 6
all 760
imp 761 6
imp 762 6
all 763
imp 764 6
imp 765 6
= 29 154
imp 153 767
= 29 164
imp 161 769
imp 770 6
imp 768 771
imp 772 6
* 272 29
* 272 774
+ 775 314
= 0 776
= 52 599
imp 778 6
all 779
imp 780 6
v n19
* 51 782
s 783
= 619 784
imp 785 6
all 786
imp 787 6
v n20
* 2 784
+ 790 617
= 789 791
imp 792 6
all 793
imp 794 6
imp 795 6
imp 788 796
imp 797 6
v n17
* 51 799
s 800
= 106 801
imp 802 6
all 803
imp 804 6
* 2 801
+ 806 4
= 718 807
imp 808 6
all 809
imp 810 6
imp 811 6
imp 805 812
imp 813 6
s 391
+ 815 2
v n15
* 51 817
s 818
= 816 819
imp 820 6
all 821
imp 822 6
v n16
* 2 819
+ 825 391
= 824 826
imp 827 6
all 828
imp 829 6
imp 830 6
imp 823 831
imp 832 6
* 51 644
s 834
= 223 835
imp 836 6
all 837
imp 838 6
* 2 835
+ 840 57
= 651 841
imp 842 6
all 843
imp 844 6
imp 845 6
imp 839 846
imp 847 6
imp 848 6
imp 833 849
imp 850 6
imp 851 6
imp 814 852
imp 853 6
imp 854 6
imp 798 855
imp 856 6
imp 857 6
imp 781 858
imp 859 6
imp 860 6
all 861
imp 862 6
= 37 801
imp 864 6
all 865
imp 866 6
+ 806 11
= 718 868
imp 869 6
all 870
imp 871 6
imp 872 6
imp 867 873
imp 874 6
= 118 835
imp 876 6
all 877
imp 878 6
+ 840 29
= 651 880
imp 881 6
all 882
imp 883 6
imp 884 6
imp 879 885
imp 886 6
imp 887 6
imp 833 888
imp 889 6
imp 890 6
imp 875 891
imp 892 6
imp 893 6
imp 798 894
imp 895 6
imp 896 6
imp 781 897
imp 898 6
imp 899 6
all 900
imp 901 6
= 11 298
imp 296 903
= 11 307
imp 305 905
imp 906 6
imp 904 907
imp 908 6
imp 909 6
imp 902 910
imp 911 6
imp 912 6
imp 863 913
imp 914 6
imp 915 6
imp 777 916
imp 917 6
imp 918 6
imp 773 919
imp 920 6
imp 921 6
all 922
imp 923 6
imp 924 6
all 925
imp 926 6
imp 927 6
all 928
imp 929 6
imp 930 6
all 931
imp 932 6
imp 933 6
all 934
imp 935 6
imp 936 6
= 193 57
imp 938 6
all 939
imp 940 6
+ 30 57
= 47 942
imp 941 943
= 129 10
imp 945 6
all 946
imp 947 6
+ 99 57
+ 949 29
= 47 950
imp 948 951
imp 952 6
imp 944 953
imp 954 6
* 272 47
+ 956 271
* 272 957
+ 958 314
= 4 959
= 52 617
imp 961 6
all 962
imp 963 6
s 412
+ 965 2
* 51 718
s 967
= 966 968
imp 969 6
all 970
imp 971 6
* 2 968
+ 973 412
= 782 974
imp 975 6
all 976
imp 977 6
imp 978 6
imp 972 979
imp 980 6
* 51 824
s 982
= 193 983
imp 984 6
all 985
imp 986 6
* 2 983
+ 988 10
= 799 989
imp 990 6
all 991
imp 992 6
imp 993 6
imp 987 994
imp 995 6
* 51 651
s 997
= 3 998
imp 999 6
all 1000
imp 1001 6
* 2 998
+ 1003 0
= 817 1004
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
imp 1002 1009
imp 1010 6
* 51 581
s 1012
= 118 1013
imp 1014 6
all 1015
imp 1016 6
* 2 1013
+ 1018 29
= 644 1019
imp 1020 6
all 1021
imp 1022 6
imp 1023 6
imp 1017 1024
imp 1025 6
imp 1026 6
imp 1011 1027
imp 1028 6
imp 1029 6
imp 996 1030
imp 1031 6
imp 1032 6
imp 981 1033
imp 1034 6
imp 1035 6
imp 964 1036
imp 1037 6
imp 1038 6
all 1039
imp 1040 6
= 37 983
imp 1042 6
all 1043
imp 1044 6
+ 988 11
= 799 1046
imp 1047 6
all 1048
imp 1049 6
imp 1050 6
imp 1045 1051
imp 1052 6
= 118 998
imp 1054 6
all 1055
imp 1056 6
+ 1003 29
= 817 1058
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
imp 1057 1063
imp 1064 6
= 106 1013
imp 1066 6
all 1067
imp 1068 6
+ 1018 4
= 644 1070
imp 1071 6
all 1072
imp 1073 6
imp 1074 6
imp 1069 1075
imp 1076 6
imp 1077 6
imp 1065 1078
imp 1079 6
imp 1080 6
imp 1053 1081
imp 1082 6
imp 1083 6
imp 981 1084
imp 1085 6
imp 1086 6
imp 964 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
imp 1041 1093
imp 1094 6
imp 1095 6
imp 960 1096
imp 1097 6
imp 1098 6
imp 955 1099
imp 1100 6
imp 1101 6
all 1102
imp 1103 6
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
all 1108
imp 1109 6
imp 1110 6
all 1111
imp 1112 6
imp 1113 6
* 272 956
+ 1115 271
+ 1116 314
= 4 1117
= 52 189
imp 1119 6
all 1120
imp 1121 6
* 189 189
+ 1123 2
= 11 1124
imp 1122 1125
+ 189 2
= 1127 47
imp 1128 6
all 1129
imp 1130 6
+ 297 2
+ 1132 189
= 11 1133
imp 1131 1134
imp 1135 6
imp 1126 1136
imp 1137 6
imp 1138 1093
imp 1139 6
imp 1140 6
imp 1118 1141
imp 1142 6
imp 1143 6
imp 955 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 1149 6
all 1150
imp 1151 6
imp 1152 6
all 1153
imp 1154 6
imp 1155 6
all 1156
imp 1157 6
imp 1158 6
= 966 391
imp 1160 6
all 1161
imp 1162 6
* 0 0
+ 1164 391
= 4 1165
imp 1163 1166
+ 391 2
= 1168 412
imp 1169 6
all 1170
imp 1171 6
* 391 391
+ 1173 391
+ 1174 0
= 4 1175
imp 1172 1176
imp 1177 6
imp 1167 1178
imp 1179 6
* 272 4
* 272 1181
+ 1182 271
+ 1183 314
= 599 1184
= 106 36
imp 1186 6
all 1187
imp 1188 6
* 192 192
+ 1190 11
= 617 1191
imp 1189 1192
= 37 4
imp 1194 6
all 1195
imp 1196 6
+ 405 192
= 617 1198
imp 1197 1199
imp 1200 6
imp 1193 1201
imp 1202 6
= 57 397
imp 396 1204
= 57 406
imp 404 1206
imp 1207 6
imp 1205 1208
imp 1209 6
= 52 817
imp 1211 6
all 1212
imp 1213 6
s 651
s 1215
+ 1216 2
v n23
* 51 1218
s 1219
= 1217 1220
imp 1221 6
all 1222
imp 1223 6
v n24
* 2 1220
+ 1226 1215
= 1225 1227
imp 1228 6
all 1229
imp 1230 6
imp 1231 6
imp 1224 1232
imp 1233 6
s 644
+ 1235 2
v n21
* 51 1237
s 1238
= 1236 1239
imp 1240 6
all 1241
imp 1242 6
v n22
* 2 1239
+ 1245 644
= 1244 1246
imp 1247 6
all 1248
imp 1249 6
imp 1250 6
imp 1243 1251
imp 1252 6
= 37 784
imp 1254 6
all 1255
imp 1256 6
+ 790 11
= 789 1258
imp 1259 6
all 1260
imp 1261 6
imp 1262 6
imp 1257 1263
imp 1264 6
= 193 801
imp 1266 6
all 1267
imp 1268 6
+ 806 10
= 718 1270
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
imp 1269 1275
imp 1276 6
imp 1277 6
imp 1265 1278
imp 1279 6
imp 1280 6
imp 1253 1281
imp 1282 6
imp 1283 6
imp 1234 1284
imp 1285 6
imp 1286 6
imp 1214 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
= 37 57
imp 1293 6
all 1294
imp 1295 6
+ 30 10
= 47 1297
imp 1296 1298
+ 163 29
= 47 1300
imp 182 1301
imp 1302 6
imp 1299 1303
imp 1304 6
= 106 29
imp 1306 6
all 1307
imp 1308 6
+ 48 11
= 2 1310
imp 1309 1311
= 64 4
imp 1313 6
all 1314
imp 1315 6
+ 405 47
= 2 1317
imp 1316 1318
imp 1319 6
imp 1312 1320
imp 1321 6
+ 1215 2
= 1323 1220
imp 1324 6
all 1325
imp 1326 6
+ 1226 651
= 1225 1328
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
imp 1327 1333
imp 1334 6
= 966 1239
imp 1336 6
all 1337
imp 1338 6
+ 1245 412
= 1244 1340
imp 1341 6
all 1342
imp 1343 6
imp 1344 6
imp 1339 1345
imp 1346 6
= 118 784
imp 1348 6
all 1349
imp 1350 6
+ 790 29
= 789 1352
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
imp 1351 1357
imp 1358 6
= 601 801
imp 1360 6
all 1361
imp 1362 6
+ 806 599
= 718 1364
imp 1365 6
all 1366
imp 1367 6
imp 1368 6
imp 1363 1369
imp 1370 6
imp 1371 6
imp 1359 1372
imp 1373 6
imp 1374 6
imp 1347 1375
imp 1376 6
imp 1377 6
imp 1335 1378
imp 1379 6
imp 1380 6
imp 1214 1381
imp 1382 6
imp 1383 6
all 1384
imp 1385 6
imp 1386 6
imp 1322 1387
imp 1388 6
imp 1389 6
imp 1305 1390
imp 1391 6
imp 1392 6
imp 1292 1393
imp 1394 6
imp 1395 6
imp 1210 1396
imp 1397 6
imp 1398 6
imp 1203 1399
imp 1400 6
imp 1401 6
imp 1185 1402
imp 1403 6
imp 1404 6
imp 1180 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
imp 1434 6
+ 774 271
* 272 1436
+ 1437 271
+ 1438 314
= 11 1439
= 816 801
imp 1441 6
all 1442
imp 1443 6
+ 806 391
= 718 1445
imp 1446 6
all 1447
imp 1448 6
imp 1449 6
imp 1444 1450
imp 1451 6
= 193 819
imp 1453 6
all 1454
imp 1455 6
+ 825 10
= 824 1457
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
imp 1456 1462
imp 1463 6
= 106 835
imp 1465 6
all 1466
imp 1467 6
+ 840 4
= 651 1469
imp 1470 6
all 1471
imp 1472 6
imp 1473 6
imp 1468 1474
imp 1475 6
* 51 599
s 1477
= 565 1478
imp 1479 6
all 1480
imp 1481 6
* 2 1478
+ 1483 189
= 581 1484
imp 1485 6
all 1486
imp 1487 6
imp 1488 6
imp 1482 1489
imp 1490 6
imp 1491 6
imp 1476 1492
imp 1493 6
imp 1494 6
imp 1464 1495
imp 1496 6
imp 1497 6
imp 1452 1498
imp 1499 6
imp 1500 6
imp 424 1501
imp 1502 6
imp 1503 6
all 1504
imp 1505 6
imp 58 6
imp 1506 1507
imp 1508 6
imp 1509 6
imp 312 1510
imp 1511 6
imp 1512 6
imp 1440 1513
imp 1514 6
imp 1515 6
all 1516
imp 1517 6
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
all 1522
imp 1523 6
imp 1524 6
= 0 348
= 4 942
imp 941 1527
= 4 950
imp 948 1529
imp 1530 6
imp 1528 1531
imp 1532 6
= 47 189
imp 1534 6
= 193 107
imp 1536 6
all 1537
imp 1538 6
+ 39 57
= 2 1540
imp 1539 1541
= 223 10
imp 1543 6
all 1544
imp 1545 6
+ 949 38
= 2 1547
imp 1546 1548
imp 1549 6
imp 1542 1550
imp 1551 6
s 618
+ 1553 2
= 1554 784
imp 1555 6
all 1556
imp 1557 6
+ 790 618
= 789 1559
imp 1560 6
all 1561
imp 1562 6
imp 1563 6
imp 1558 1564
imp 1565 6
= 966 801
imp 1567 6
all 1568
imp 1569 6
+ 806 412
= 718 1571
imp 1572 6
all 1573
imp 1574 6
imp 1575 6
imp 1570 1576
imp 1577 6
= 118 819
imp 1579 6
all 1580
imp 1581 6
+ 825 29
= 824 1583
imp 1584 6
all 1585
imp 1586 6
imp 1587 6
imp 1582 1588
imp 1589 6
= 3 835
imp 1591 6
all 1592
imp 1593 6
+ 840 0
= 651 1595
imp 1596 6
all 1597
imp 1598 6
imp 1599 6
imp 1594 1600
imp 1601 6
imp 1602 6
imp 1590 1603
imp 1604 6
imp 1605 6
imp 1578 1606
imp 1607 6
imp 1608 6
imp 1566 1609
imp 1610 6
imp 1611 6
imp 781 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
imp 1617 6
imp 1552 1618
imp 1619 6
imp 1620 6
imp 1535 1621
imp 1622 6
imp 1623 6
imp 863 1624
imp 1625 6
imp 1626 6
imp 1533 1627
imp 1628 6
imp 1629 6
imp 1526 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
imp 1638 6
all 1639
imp 1640 6
imp 1641 6
all 1642
imp 1643 6
imp 1644 6
all 1645
imp 1646 6
imp 1525 1647
imp 1435 1648
imp 1159 1649
imp 1114 1650
imp 937 1651
imp 766 1652
imp 751 1653
imp 731 1654
imp 726 1655
imp 1656 6
imp 722 1657
imp 1658 6
imp 714 1659
imp 404 1660
all 1661
all 1662
all 1663
all 1664
all 1665
imp 1666 6
imp 643 1667
imp 1668 6
imp 1669 6
all 1670
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 6
all 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
imp 1684 6
all 1685
imp 1686 6
imp 1687 6
all 1688
imp 1689 6
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
= 118 10
imp 1697 6
all 1698
imp 1699 6
imp 1696 1700
all 1701
all 1702
all 1703
all 1704
= 400 10
imp 1706 6
all 1707
imp 1708 6
= 717 782
imp 1710 6
all 1711
imp 1712 6
imp 1713 1657
imp 1714 6
imp 714 1715
imp 404 1716
all 1717
all 1718
all 1719
all 1720
all 1721
imp 1722 6
imp 643 1723
imp 1724 6
imp 1725 6
all 1726
imp 1727 6
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
all 1735
imp 1736 6
imp 1737 6
all 1738
imp 1739 6
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
all 1747
imp 1748 6
imp 1749 6
all 1750
imp 1751 6
imp 1752 1696
imp 1709 1753
all 1754
all 1755
all 1756
all 1757
all 1758
imp 1759 6
imp 1705 1760
imp 1761 6
imp 1762 6
imp 564 1763
imp 1764 6
imp 1765 6
imp 513 1766
imp 1767 6
imp 714 1656
imp 404 1769
all 1770
all 1771
all 1772
all 1773
all 1774
imp 1775 6
imp 643 1776
imp 1777 6
imp 1778 6
all 1779
imp 1780 6
imp 1781 6
all 1782
imp 1783 6
imp 1784 6
all 1785
imp 1786 6
imp 1787 6
all 1788
imp 1789 6
imp 1790 6
all 1791
imp 1792 6
imp 1793 6
all 1794
imp 1795 6
imp 1796 6
all 1797
imp 1798 6
imp 1799 6
all 1800
imp 1801 6
imp 1802 6
all 1803
imp 1804 6
imp 1696 1805
all 1806
all 1807
all 1808
all 1809
= 1236 585
imp 1811 6
all 1812
imp 1813 6
+ 590 644
= 0 1815
imp 1816 6
all 1817
imp 1818 6
imp 1819 6
imp 1814 1820
imp 1821 6
= 583 603
imp 1823 6
all 1824
imp 1825 6
+ 608 581
= 11 1827
imp 1828 6
all 1829
imp 1830 6
imp 1831 6
imp 1826 1832
imp 1833 6
= 601 621
imp 1835 6
all 1836
imp 1837 6
+ 626 599
= 57 1839
imp 1840 6
all 1841
imp 1842 6
imp 1843 6
imp 1838 1844
imp 1845 6
imp 1846 6
imp 1834 1847
imp 1848 6
imp 1849 6
imp 1822 1850
imp 1851 6
imp 1852 6
imp 580 1853
imp 1854 6
= 717 817
imp 1856 6
all 1857
imp 1858 6
imp 1859 1657
imp 1860 6
imp 714 1861
imp 404 1862
all 1863
all 1864
all 1865
all 1866
all 1867
imp 1868 6
imp 1855 1869
imp 1870 6
imp 1871 6
all 1872
imp 1873 6
imp 1874 6
all 1875
imp 1876 6
imp 1877 6
all 1878
imp 1879 6
imp 1880 6
all 1881
imp 1882 6
imp 1883 6
all 1884
imp 1885 6
imp 1886 6
all 1887
imp 1888 6
imp 1889 6
all 1890
imp 1891 6
imp 1892 6
all 1893
imp 1894 6
imp 1895 6
all 1896
imp 1897 6
imp 1898 6
all 1899
imp 1900 6
imp 1805 1901
all 1902
all 1903
all 1904
imp 1905 6
imp 1810 1906
imp 1907 6
imp 1908 6
imp 1768 1909
imp 1910 6"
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
= 706 112
imp 901 89
all 902
imp 903 89
s 133
+ 905 1
= 906 135
imp 907 89
all 908
imp 909 89
imp 108 910
imp 904 911
all 912
all 913
all 914
all 915
+ 233 17
= 1 917
imp 354 918
+ 227 17
+ 920 5
= 1 921
imp 530 922
imp 923 89
imp 919 924
imp 925 89
* 112 112
+ 927 1
= 928 5
imp 929 89
all 930
imp 931 89
* 239 239
= 7 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 932 938
imp 939 89
imp 530 940
imp 926 941
all 942
all 943
all 944
= 228 5
imp 946 89
all 947
imp 948 89
= 7 254
imp 950 89
all 951
imp 952 89
imp 953 89
imp 949 954
imp 955 89
imp 354 956
imp 926 957
all 958
all 959
all 960
+ 707 1
= 962 127
imp 963 89
all 964
imp 965 89
+ 927 127
= 1 967
imp 966 968
= 128 519
imp 970 89
all 971
imp 972 89
* 127 127
+ 974 127
+ 975 112
= 1 976
imp 973 977
imp 978 89
imp 969 979
imp 980 89
= 127 17
= 112 5
imp 983 89
imp 982 984
imp 985 89
imp 926 986
imp 981 987
all 988
all 989
all 990
all 991
all 992
= 228 519
imp 994 89
all 995
imp 996 89
= 962 254
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 997 1002
imp 1003 89
= 234 127
= 112 1
imp 37 89
imp 1006 1007
imp 1008 89
imp 219 1009
+ 5 17
= 1011 1
imp 1012 89
imp 983 1013
imp 1014 89
imp 108 1015
imp 1016 89
imp 1010 1017
imp 1018 89
imp 1019 89
imp 1005 1020
imp 1021 89
imp 1022 89
imp 1004 1023
imp 1024 89
+ 227 112
= 127 1026
imp 904 1027
= 113 127
imp 1029 89
all 1030
imp 1031 89
+ 927 112
+ 1033 17
= 127 1034
imp 1032 1035
imp 1036 89
imp 1028 1037
imp 1038 89
imp 1025 1039
all 1040
all 1041
all 1042
all 1043
all 1044
= 5 1026
imp 904 1046
= 5 1034
imp 1032 1048
imp 1049 89
imp 1047 1050
imp 1051 89
= 1 1026
imp 904 1053
= 1 1034
imp 1032 1055
imp 1056 89
imp 1054 1057
imp 1058 89
imp 1059 104
imp 1052 1060
all 1061
all 1062
all 1063
all 1064
imp 926 121
all 1066
all 1067
all 1068
imp 926 108
all 1070
all 1071
all 1072
+ 112 17
+ 1074 1
= 1075 5
imp 1076 89
all 1077
imp 1078 89
imp 926 1079
all 1080
all 1081
all 1082
= 240 5
imp 1084 89
all 1085
imp 1086 89
imp 192 1087
imp 926 1088
all 1089
all 1090
all 1091
* 1 1
+ 1093 5
= 0 1094
imp 186 1095
+ 233 5
+ 1097 1
= 0 1098
imp 204 1099
imp 1100 89
imp 1096 1101
imp 1102 89
= 5 0
imp 1104 192
imp 1105 89
imp 1103 1106
all 1107
all 1108
imp 121 200
imp 1110 89
imp 926 1111
all 1112
all 1113
all 1114
s 51
= 706 1116
imp 1117 89
all 1118
imp 1119 89
* 1116 519
+ 1121 112
= 1122 659
imp 1123 89
imp 1120 1124
imp 1125 89
= 240 1116
imp 1127 89
all 1128
imp 1129 89
* 1116 127
+ 1131 17
= 1132 519
imp 1133 89
imp 1130 1134
imp 1135 89
= 127 1094
imp 186 1137
= 127 1098
imp 204 1139
imp 1140 89
imp 1138 1141
imp 1142 89
s 1116
s 1144
+ 666 1145
= 962 1146
imp 1147 89
all 1148
imp 1149 89
= 169 1146
imp 1151 89
all 1152
imp 1153 89
= 7 1146
imp 1155 89
all 1156
imp 1157 89
= 112 0
= 17 0
+ 659 1145
* 1116 1131
+ 1162 1145
= 1161 1163
imp 1160 1164
imp 1159 1165
= 17 51
+ 1131 51
* 1116 1168
+ 1169 1145
= 1161 1170
imp 1167 1171
imp 1159 1172
= 112 51
+ 1162 51
+ 1175 1145
= 1161 1176
imp 1160 1177
imp 1174 1178
+ 1169 51
+ 1180 1145
= 1161 1181
imp 1167 1182
imp 1174 1183
imp 1184 89
imp 1179 1185
imp 1186 89
imp 1187 89
imp 1173 1188
imp 1189 89
imp 1190 89
imp 1166 1191
imp 1192 89
imp 1193 89
imp 1158 1194
imp 1195 89
imp 1196 89
imp 1154 1197
imp 1198 89
imp 1199 89
imp 1150 1200
imp 1201 89
imp 1143 1202
imp 1136 1203
imp 1126 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
= 17 1094
imp 186 1213
= 17 1098
imp 204 1215
imp 1216 89
imp 1214 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
all 1225
imp 926 89
all 1227
imp 1228 89
all 1229
all 1230
= 169 1145
imp 1232 89
all 1233
imp 1234 89
imp 1235 191
+ 1145 1
= 1237 17
imp 1238 89
all 1239
imp 1240 89
= 1161 833
s 659
+ 1243 1
= 1244 519
imp 1245 89
all 1246
imp 1247 89
+ 974 519
= 666 1249
imp 1248 1250
+ 519 1
= 1252 659
imp 1253 89
all 1254
imp 1255 89
* 519 519
+ 1257 519
+ 1258 127
= 666 1259
imp 1256 1260
imp 1261 89
imp 1251 1262
imp 1263 89
= 962 866
imp 1265 89
all 1266
imp 1267 89
= 169 866
imp 1269 89
all 1270
imp 1271 89
= 7 866
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1272 1277
imp 1278 89
imp 1279 89
imp 1268 1280
imp 1281 89
imp 1282 89
imp 1264 1283
imp 1284 89
imp 1285 89
imp 1143 1286
imp 1287 89
imp 1288 89
imp 1136 1289
imp 1290 89
imp 1291 89
imp 1126 1292
imp 1293 89
imp 1294 89
imp 1242 1295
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
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1241 1318
imp 1319 89
imp 1236 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
all 1325
imp 219 1325
all 1327
imp 483 1322
imp 658 1329
all 1330
all 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1328 1338
all 1339
all 1338
* 6 833
s 1342
= 287 1343
imp 1344 89
all 1345
imp 1346 89
* 1 1343
+ 1348 0
= 866 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1347 1354
imp 1355 89
v n12
s 1357
+ 1358 1
* 6 659
s 1360
= 1359 1361
imp 1362 89
all 1363
imp 1364 89
* 1 1361
+ 1366 1357
= 666 1367
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
v n11
s 1375
+ 1376 1
= 1377 572
imp 1378 89
all 1379
imp 1380 89
* 1 572
+ 1382 1375
= 519 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
v n10
s 1391
+ 1392 1
* 6 17
s 1394
= 1393 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 1391
= 112 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1408 89
imp 1390 1409
imp 1410 89
imp 1411 89
imp 1374 1412
imp 1413 89
imp 1414 89
imp 1356 1415
imp 1416 89
v n13
* 707 1418
s 1419
= 706 1420
imp 1421 89
all 1422
imp 1423 89
v n14
* 1 1420
+ 1426 127
= 1425 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1424 1432
imp 1433 89
* 707 1375
s 1435
= 240 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 1357 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
* 707 866
s 1450
= 169 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 17
= 1391 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
* 707 666
s 1465
= 7 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 5
= 833 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1479 89
imp 1464 1480
imp 1481 89
imp 1482 89
imp 1449 1483
imp 1484 89
imp 1485 89
imp 1434 1486
imp 1487 89
+ 17 127
s 1489
+ 1490 1
v n18
= 1491 1492
imp 1493 89
all 1494
imp 1495 89
imp 1160 192
imp 1497 89
imp 1498 89
= 1 6
imp 1500 89
imp 1167 1501
imp 1502 89
imp 1503 89
= 127 1116
= 112 1094
imp 186 1506
= 112 1098
imp 204 1508
imp 1509 89
imp 1507 1510
imp 1511 89
imp 1512 1007
imp 1513 89
imp 1514 89
imp 1505 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
= 127 1144
= 17 1
imp 1526 89
imp 1512 1527
imp 1528 89
imp 1529 89
imp 1525 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
= 17 967
imp 966 1540
= 17 976
imp 973 1542
imp 1543 89
imp 1541 1544
imp 1545 89
* 1116 17
* 1116 1547
+ 1548 1145
= 666 1549
= 7 1375
imp 1551 89
all 1552
imp 1553 89
v n19
* 6 1555
s 1556
= 1393 1557
imp 1558 89
all 1559
imp 1560 89
v n20
* 1 1557
+ 1563 1391
= 1562 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1561 1569
imp 1570 89
v n17
* 6 1572
s 1573
= 1244 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 659
= 1492 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
s 833
+ 1588 1
v n15
* 6 1590
s 1591
= 1589 1592
imp 1593 89
all 1594
imp 1595 89
v n16
* 1 1592
+ 1598 833
= 1597 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1596 1604
imp 1605 89
* 6 1418
s 1607
= 240 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 112
= 1425 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1606 1622
imp 1623 89
imp 1624 89
imp 1587 1625
imp 1626 89
imp 1627 89
imp 1571 1628
imp 1629 89
imp 1630 89
imp 1554 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
= 962 1574
imp 1637 89
all 1638
imp 1639 89
+ 1579 519
= 1492 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
= 169 1608
imp 1649 89
all 1650
imp 1651 89
+ 1613 17
= 1425 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1606 1661
imp 1662 89
imp 1663 89
imp 1648 1664
imp 1665 89
imp 1666 89
imp 1571 1667
imp 1668 89
imp 1669 89
imp 1554 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 519 1094
imp 186 1676
= 519 1098
imp 204 1678
imp 1679 89
imp 1677 1680
imp 1681 89
imp 1682 89
imp 1675 1683
imp 1684 89
imp 1685 89
imp 1636 1686
imp 1687 89
imp 1688 89
imp 1550 1689
imp 1690 89
imp 1691 89
imp 1546 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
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
* 1116 5
+ 1711 51
* 1116 1712
+ 1713 1145
= 659 1714
= 7 1391
imp 1716 89
all 1717
imp 1718 89
s 866
+ 1720 1
* 6 1492
s 1722
= 1721 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 866
= 1555 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
* 6 1597
s 1737
= 706 1738
imp 1739 89
all 1740
imp 1741 89
* 1 1738
+ 1743 127
= 1572 1744
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
imp 1742 1749
imp 1750 89
s 666
+ 1752 1
* 6 1425
s 1754
= 1753 1755
imp 1756 89
all 1757
imp 1758 89
* 1 1755
+ 1760 666
= 1590 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1759 1766
imp 1767 89
* 6 1357
s 1769
= 169 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 17
= 1418 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1768 1784
imp 1785 89
imp 1786 89
imp 1751 1787
imp 1788 89
imp 1789 89
imp 1736 1790
imp 1791 89
imp 1792 89
imp 1719 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
= 962 1738
imp 1799 89
all 1800
imp 1801 89
+ 1743 519
= 1572 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1802 1808
imp 1809 89
= 169 1755
imp 1811 89
all 1812
imp 1813 89
+ 1760 17
= 1590 1815
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1814 1820
imp 1821 89
= 1244 1770
imp 1823 89
all 1824
imp 1825 89
+ 1775 659
= 1418 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1834 89
imp 1822 1835
imp 1836 89
imp 1837 89
imp 1810 1838
imp 1839 89
imp 1840 89
imp 1736 1841
imp 1842 89
imp 1843 89
imp 1719 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1798 1850
imp 1851 89
imp 1852 89
imp 1715 1853
imp 1854 89
imp 1855 89
imp 1052 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
* 1116 1711
+ 1872 51
+ 1873 1145
= 659 1874
= 7 0
imp 1876 89
all 1877
imp 1878 89
= 519 282
imp 1879 1880
+ 1093 1
+ 1882 0
= 519 1883
imp 97 1884
imp 1885 89
imp 1881 1886
imp 1887 89
imp 1888 1850
imp 1889 89
imp 1890 89
imp 1875 1891
imp 1892 89
imp 1893 89
imp 1052 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
= 1721 833
imp 1910 89
all 1911
imp 1912 89
* 666 666
+ 1914 833
= 659 1915
imp 1913 1916
+ 833 1
= 1918 866
imp 1919 89
all 1920
imp 1921 89
* 833 833
+ 1923 833
+ 1924 666
= 659 1925
imp 1922 1926
imp 1927 89
imp 1917 1928
imp 1929 89
* 1116 659
* 1116 1931
+ 1932 51
+ 1933 1145
= 1375 1934
= 1244 707
imp 1936 89
all 1937
imp 1938 89
* 705 705
+ 1940 519
= 1391 1941
imp 1939 1942
= 962 659
imp 1944 89
all 1945
imp 1946 89
+ 1258 705
= 1391 1948
imp 1947 1949
imp 1950 89
imp 1943 1951
imp 1952 89
= 112 1249
imp 1248 1954
= 112 1259
imp 1256 1956
imp 1957 89
imp 1955 1958
imp 1959 89
= 7 1590
imp 1961 89
all 1962
imp 1963 89
s 1425
s 1965
+ 1966 1
v n23
* 6 1968
s 1969
= 1967 1970
imp 1971 89
all 1972
imp 1973 89
v n24
* 1 1970
+ 1976 1965
= 1975 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1974 1982
imp 1983 89
s 1418
+ 1985 1
v n21
* 6 1987
s 1988
= 1986 1989
imp 1990 89
all 1991
imp 1992 89
v n22
* 1 1989
+ 1995 1418
= 1994 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1993 2001
imp 2002 89
= 962 1557
imp 2004 89
all 2005
imp 2006 89
+ 1563 519
= 1562 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
= 706 1574
imp 2016 89
all 2017
imp 2018 89
+ 1579 127
= 1492 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2019 2025
imp 2026 89
imp 2027 89
imp 2015 2028
imp 2029 89
imp 2030 89
imp 2003 2031
imp 2032 89
imp 2033 89
imp 1984 2034
imp 2035 89
imp 2036 89
imp 1964 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 962 112
imp 2043 89
all 2044
imp 2045 89
+ 227 127
= 5 2047
imp 2046 2048
= 113 519
imp 2050 89
all 2051
imp 2052 89
+ 975 17
= 5 2054
imp 2053 2055
imp 2056 89
imp 2049 2057
imp 2058 89
= 1244 17
imp 2060 89
all 2061
imp 2062 89
+ 233 519
= 1 2064
imp 2063 2065
= 25 659
imp 2067 89
all 2068
imp 2069 89
+ 1258 5
= 1 2071
imp 2070 2072
imp 2073 89
imp 2066 2074
imp 2075 89
+ 1965 1
= 2077 1970
imp 2078 89
all 2079
imp 2080 89
+ 1976 1425
= 1975 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2081 2087
imp 2088 89
= 1721 1989
imp 2090 89
all 2091
imp 2092 89
+ 1995 866
= 1994 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
= 169 1557
imp 2102 89
all 2103
imp 2104 89
+ 1563 17
= 1562 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
= 1377 1574
imp 2114 89
all 2115
imp 2116 89
+ 1579 1375
= 1492 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 2125 89
imp 2113 2126
imp 2127 89
imp 2128 89
imp 2101 2129
imp 2130 89
imp 2131 89
imp 2089 2132
imp 2133 89
imp 2134 89
imp 1964 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2076 2141
imp 2142 89
imp 2143 89
imp 2059 2144
imp 2145 89
imp 2146 89
imp 2042 2147
imp 2148 89
imp 2149 89
imp 1960 2150
imp 2151 89
imp 2152 89
imp 1953 2153
imp 2154 89
imp 2155 89
imp 1935 2156
imp 2157 89
imp 2158 89
imp 1930 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
+ 1547 51
* 1116 2190
+ 2191 51
+ 2192 1145
= 519 2193
= 1589 1574
imp 2195 89
all 2196
imp 2197 89
+ 1579 833
= 1492 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
= 706 1592
imp 2207 89
all 2208
imp 2209 89
+ 1598 127
= 1597 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
= 1244 1608
imp 2219 89
all 2220
imp 2221 89
+ 1613 659
= 1425 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 2222 2228
imp 2229 89
* 6 1375
s 2231
= 287 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 0
= 1357 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2230 2246
imp 2247 89
imp 2248 89
imp 2218 2249
imp 2250 89
imp 2251 89
imp 2206 2252
imp 2253 89
imp 2254 89
imp 1276 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 1006 89
imp 2260 2261
imp 2262 89
imp 2263 89
imp 1143 2264
imp 2265 89
imp 2266 89
imp 2194 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
= 666 1181
= 659 1026
imp 904 2281
= 659 1034
imp 1032 2283
imp 2284 89
imp 2282 2285
imp 2286 89
imp 1104 89
= 706 239
imp 2289 89
all 2290
imp 2291 89
+ 254 112
= 1 2293
imp 2292 2294
= 240 127
imp 2296 89
all 2297
imp 2298 89
+ 1033 168
= 1 2300
imp 2299 2301
imp 2302 89
imp 2295 2303
imp 2304 89
s 1392
+ 2306 1
= 2307 1557
imp 2308 89
all 2309
imp 2310 89
+ 1563 1392
= 1562 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
= 1721 1574
imp 2320 89
all 2321
imp 2322 89
+ 1579 866
= 1492 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
= 169 1592
imp 2332 89
all 2333
imp 2334 89
+ 1598 17
= 1597 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
= 1753 1608
imp 2344 89
all 2345
imp 2346 89
+ 1613 666
= 1425 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 89
imp 2343 2356
imp 2357 89
imp 2358 89
imp 2331 2359
imp 2360 89
imp 2361 89
imp 2319 2362
imp 2363 89
imp 2364 89
imp 1554 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2305 2371
imp 2372 89
imp 2373 89
imp 2288 2374
imp 2375 89
imp 2376 89
imp 1636 2377
imp 2378 89
imp 2379 89
imp 2287 2380
imp 2381 89
imp 2382 89
imp 2280 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2279 2400
imp 2189 2401
imp 1909 2402
imp 1871 2403
imp 1710 2404
imp 1539 2405
imp 1524 2406
imp 1504 2407
imp 1499 2408
imp 2409 89
imp 1496 2410
imp 2411 89
imp 1488 2412
imp 1256 2413
all 2414
all 2415
all 2416
all 2417
all 2418
imp 2419 89
imp 1417 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
= 169 127
imp 2450 89
all 2451
imp 2452 89
imp 2449 2453
all 2454
all 2455
all 2456
all 2457
= 1252 127
imp 2459 89
all 2460
imp 2461 89
= 1491 1555
imp 2463 89
all 2464
imp 2465 89
imp 2466 2410
imp 2467 89
imp 1488 2468
imp 1256 2469
all 2470
all 2471
all 2472
all 2473
all 2474
imp 2475 89
imp 1417 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 2449
imp 2462 2506
all 2507
all 2508
all 2509
all 2510
all 2511
imp 1488 2409
imp 1256 2513
all 2514
all 2515
all 2516
all 2517
all 2518
imp 2519 89
imp 1417 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2449 2549
all 2550
all 2551
all 2552
all 2553
imp 483 465
all 2555
all 2556
all 2557
all 2558
= 1986 1361
imp 2560 89
all 2561
imp 2562 89
+ 1366 1418
= 666 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
= 1359 572
imp 2572 89
all 2573
imp 2574 89
+ 1382 1357
= 519 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2575 2581
imp 2582 89
= 1377 1395
imp 2584 89
all 2585
imp 2586 89
+ 1400 1375
= 112 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 89
imp 2583 2596
imp 2597 89
imp 2598 89
imp 2571 2599
imp 2600 89
imp 2601 89
imp 1356 2602
imp 2603 89
= 1491 1590
imp 2605 89
all 2606
imp 2607 89
imp 2608 2410
imp 2609 89
imp 1488 2610
imp 1256 2611
all 2612
all 2613
all 2614
all 2615
all 2616
imp 2617 89
imp 2604 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2549 2650
all 2651
all 2652
all 2653
imp 2654 89
imp 2554 2655
imp 2656 89
= 1753 659
imp 2658 89
all 2659
imp 2660 89
+ 1257 659
= 127 2662
imp 2661 2663
+ 659 1
= 2665 666
imp 2666 89
all 2667
imp 2668 89
* 659 659
+ 2670 659
+ 2671 519
= 127 2672
imp 2669 2673
imp 2674 89
imp 2664 2675
imp 2676 89
= 112 659
= 17 519
imp 2679 89
imp 2678 2680
imp 2681 89
imp 1025 2682
imp 2677 2683
all 2684
all 2685
all 2686
all 2687
all 2688
all 2689
all 2690
= 928 659
imp 2692 89
all 2693
imp 2694 89
= 1244 933
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2695 2700
imp 2701 89
+ 227 5
= 2703 519
= 127 5
= 112 17
imp 2706 89
imp 2705 2707
imp 2708 89
imp 883 2709
+ 17 112
= 2711 5
imp 2712 89
imp 982 2713
imp 2714 89
imp 117 2715
imp 2716 89
imp 2710 2717
imp 2718 89
imp 2719 89
imp 2704 2720
imp 2721 89
imp 2722 89
imp 2702 2723
imp 2724 89
= 1 519
imp 981 2726
imp 2725 2727
all 2728
all 2729
all 2730
all 2731
all 2732
all 2733
+ 127 112
+ 2735 1
= 2736 519
imp 2737 89
all 2738
imp 2739 89
= 127 0
imp 2741 89
= 706 519
imp 2743 89
all 2744
imp 2745 89
imp 2742 2746
imp 1160 89
imp 1159 2748
imp 2749 89
imp 2741 2750
imp 2751 89
imp 2747 2752
imp 2753 89
imp 2754 89
imp 2740 2755
imp 2756 89
imp 2757 89
imp 2053 2758
imp 2759 89
imp 2760 89
imp 973 2761
imp 2762 89
imp 1025 2763
all 2764
all 2765
all 2766
all 2767
all 2768
imp 1079 89
imp 108 2770
imp 2771 89
imp 2772 89
imp 121 2773
imp 2774 89
imp 926 2775
all 2776
all 2777
all 2778
imp 2779 89
imp 2769 2780
imp 2781 89
imp 2782 89
imp 2734 2783
imp 2784 89
imp 2785 89
imp 2691 2786
imp 2787 89
imp 1341 89
imp 1326 2789
imp 2790 89
imp 2791 89
imp 1212 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 2512 89
imp 2458 2798
imp 2799 89
imp 2800 89
imp 859 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
hyp
= 1589 666
imp 2808 89
all 2809
imp 2810 89
+ 2670 666
= 1 2812
imp 2811 2813
+ 666 1
= 2815 833
imp 2816 89
all 2817
imp 2818 89
+ 1914 666
+ 2820 659
= 1 2821
imp 2819 2822
imp 2823 89
imp 2814 2824
imp 2825 89
= 127 666
imp 2678 89
imp 2827 2828
imp 2829 89
imp 2826 2830
imp 981 2831
= 1 1249
imp 1248 2833
= 1 1259
imp 1256 2835
imp 2836 89
imp 2834 2837
imp 2838 89
= 1721 17
imp 2840 89
all 2841
imp 2842 89
+ 233 833
= 1 2844
imp 2843 2845
= 25 866
imp 2847 89
all 2848
imp 2849 89
+ 1924 5
= 1 2851
imp 2850 2852
imp 2853 89
imp 2846 2854
imp 2855 89
= 519 833
imp 2705 89
imp 2857 2858
imp 2859 89
imp 2856 2860
imp 2839 2861
all 2862
= 1 2662
imp 2661 2864
= 1 2672
imp 2669 2866
imp 2867 89
imp 2865 2868
imp 2869 89
= 659 17
= 519 5
imp 2872 89
imp 2871 2873
imp 2874 89
imp 926 2875
imp 2870 2876
all 2877
all 2878
= 1589 127
imp 2880 89
all 2881
imp 2882 89
+ 927 666
= 1 2884
imp 2883 2885
= 128 833
imp 2887 89
all 2888
imp 2889 89
+ 2820 112
= 1 2891
imp 2890 2892
imp 2893 89
imp 2886 2894
imp 2895 89
= 666 17
imp 2897 984
imp 2898 89
imp 926 2899
imp 2896 2900
all 2901
all 2902
all 2903
spec 992 112 2807
spec 2904 17 2905
spec 2879 659 2906
spec 2863 519 2907
spec 2832 127 2908
= 127 1
imp 2910 2707
imp 2911 89
imp 391 2912
= 2711 1
imp 2914 89
imp 982 2915
imp 2916 89
imp 121 2917
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 994 2922
imp 2923 89
imp 2924 89
imp 2702 2925
imp 2926 89
= 519 967
imp 966 2928
= 519 976
imp 973 2930
imp 2931 89
imp 2929 2932
imp 2933 89
imp 2927 2934
= 228 666
imp 2936 89
all 2937
imp 2938 89
= 1753 254
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 2939 2944
imp 2945 89
= 234 659
= 519 1
imp 2948 2858
imp 2949 89
imp 219 2950
+ 5 127
= 2952 1
imp 2953 89
imp 2872 2954
imp 2955 89
imp 108 2956
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 89
imp 2947 2961
imp 2962 89
imp 2963 89
imp 2946 2964
imp 2965 89
= 659 1249
imp 1248 2967
= 659 1259
imp 1256 2969
imp 2970 89
imp 2968 2971
imp 2972 89
imp 2966 2973
all 2974
= 228 833
imp 2976 89
all 2977
imp 2978 89
= 1589 254
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2979 2984
imp 2985 89
= 234 666
= 659 1
imp 2988 1007
imp 2989 89
imp 219 2990
= 659 5
imp 2992 1013
imp 2993 89
imp 108 2994
imp 2995 89
imp 2991 2996
imp 2997 89
imp 2998 89
imp 2987 2999
imp 3000 89
imp 3001 89
imp 2986 3002
imp 3003 89
= 1753 112
imp 3005 89
all 3006
imp 3007 89
+ 227 659
= 666 3009
imp 3008 3010
= 113 666
imp 3012 89
all 3013
imp 3014 89
+ 2671 17
= 666 3016
imp 3015 3017
imp 3018 89
imp 3011 3019
imp 3020 89
imp 3004 3021
all 3022
all 3023
= 228 866
imp 3025 89
all 3026
imp 3027 89
= 1721 254
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3028 3033
imp 3034 89
= 234 833
imp 3036 1020
imp 3037 89
imp 3038 89
imp 3035 3039
imp 3040 89
= 833 1026
imp 904 3042
= 833 1034
imp 1032 3044
imp 3045 89
imp 3043 3046
imp 3047 89
imp 3041 3048
all 3049
all 3050
all 3051
spec 1044 127 2807
spec 3052 112 3053
spec 3024 17 3054
spec 2975 5 3055
spec 2935 1 3056
mp 1025 3057 2807
mp 1039 2909 3058
mp 2677 3059 2807
intro 3060
intro 3061
gen 3062
gen 3063
gen 3064
gen 3065
gen 3066
gen 3067
gen 3068
mp 2691 2807 3069
= 5 1249
imp 1248 3071
= 5 1259
imp 1256 3073
imp 3074 89
imp 3072 3075
imp 3076 89
imp 2839 104
imp 3077 3078
= 5 2662
imp 2661 3080
= 5 2672
imp 2669 3082
imp 3083 89
imp 3081 3084
imp 3085 89
imp 2870 104
imp 3086 3087
all 3088
= 1589 112
imp 3090 89
all 3091
imp 3092 89
+ 227 666
= 5 3094
imp 3093 3095
= 113 833
imp 3097 89
all 3098
imp 3099 89
+ 2820 17
= 5 3101
imp 3100 3102
imp 3103 89
imp 3096 3104
imp 3105 89
= 1 3094
imp 3093 3107
= 1 3101
imp 3100 3109
imp 3110 89
imp 3108 3111
imp 3112 89
imp 3113 104
imp 3106 3114
all 3115
all 3116
spec 1064 127 2807
spec 3117 112 3118
spec 3089 1 3119
spec 3079 519 3120
mp 981 3121 2807
+ 974 1
= 3123 666
imp 3124 89
all 3125
imp 3126 89
= 1753 1940
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3127 3132
imp 3133 89
= 7 127
imp 3135 89
all 3136
imp 3137 89
= 127 112
imp 3139 89
imp 2948 3140
imp 3141 89
imp 3138 3142
= 519 112
+ 112 127
= 3145 1
imp 3146 89
imp 3144 3147
imp 3148 89
imp 779 3149
imp 3150 89
imp 3143 3151
imp 3152 89
imp 3153 89
imp 2692 3154
imp 3155 89
imp 3156 89
imp 3134 3157
imp 3158 89
imp 3159 2973
imp 2988 2873
imp 3161 89
imp 219 3162
+ 5 519
= 3164 1
imp 3165 89
imp 2992 3166
imp 3167 89
imp 108 3168
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 2987 3173
imp 3174 89
imp 3175 89
imp 2986 3176
imp 3177 89
= 666 2662
imp 2661 3179
= 666 2672
imp 2669 3181
imp 3182 89
imp 3180 3183
imp 3184 89
imp 3178 3185
all 3186
= 666 1
imp 3188 1007
imp 3189 89
imp 219 3190
= 666 5
imp 3192 1013
imp 3193 89
imp 108 3194
imp 3195 89
imp 3191 3196
imp 3197 89
imp 3198 89
imp 3036 3199
imp 3200 89
imp 3201 89
imp 3035 3202
imp 3203 89
= 833 3094
imp 3093 3205
= 833 3101
imp 3100 3207
imp 3208 89
imp 3206 3209
imp 3210 89
imp 3204 3211
all 3212
all 3213
= 228 1391
imp 3215 89
all 3216
imp 3217 89
= 1393 254
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3218 3223
imp 3224 89
= 234 866
imp 3226 1020
imp 3227 89
imp 3228 89
imp 3225 3229
imp 3230 89
= 866 1026
imp 904 3232
= 866 1034
imp 1032 3234
imp 3235 89
imp 3233 3236
imp 3237 89
imp 3231 3238
all 3239
all 3240
all 3241
spec 1044 519 2807
spec 3242 127 3243
spec 3214 112 3244
spec 3187 17 3245
spec 3160 5 3246
mp 2725 3247 2807
mp 2934 3122 3248
intro 3249
intro 3250
gen 3251
gen 3252
gen 3253
gen 3254
gen 3255
gen 3256
mp 2734 2807 3257
= 1252 5
imp 3259 89
all 3260
imp 3261 89
imp 981 3262
= 2665 5
imp 3264 89
all 3265
imp 3266 89
imp 2076 3267
all 3268
spec 1068 112 2807
spec 3269 17 3270
spec 3263 127 3271
mp 1039 3272 2807
mp 973 2807 3273
imp 981 779
imp 2076 108
all 3276
spec 1072 112 2807
spec 3277 17 3278
spec 3275 127 3279
mp 1039 3280 2807
mp 2053 2807 3281
+ 519 127
+ 3283 1
= 3284 5
imp 3285 89
all 3286
imp 3287 89
imp 981 3288
+ 659 17
+ 3290 1
= 3291 5
imp 3292 89
all 3293
imp 3294 89
imp 2076 3295
all 3296
spec 1082 112 2807
spec 3297 17 3298
spec 3289 127 3299
mp 1039 3300 2807
mp 2740 2807 3301
= 962 5
imp 3303 89
all 3304
imp 3305 89
imp 192 3306
imp 981 3307
= 1244 5
imp 3309 89
all 3310
imp 3311 89
imp 192 3312
imp 2076 3313
all 3314
spec 1091 112 2807
spec 3315 17 3316
spec 3308 127 3317
mp 1039 3318 2807
mp 2742 3319 2807
intro 3320
mp 2747 2807 3321
= 0 1026
imp 904 3323
= 0 1034
imp 1032 3325
imp 3326 89
imp 3324 3327
imp 3328 89
+ 1093 127
= 0 3330
imp 3306 3331
= 8 519
imp 3333 89
all 3334
imp 3335 89
+ 975 1
= 0 3337
imp 3336 3338
imp 3339 89
imp 3332 3340
imp 3341 89
imp 2741 192
imp 3343 89
imp 3342 3344
spec 1108 112 2807
spec 3345 17 3346
subst 981 127 0 2807 2807
mp 3329 3347 3348
intro 3349
mp 2751 3322 3350
intro 3351
mp 2754 3302 3352
intro 3353
mp 2757 3282 3354
intro 3355
mp 2760 3274 3356
intro 3357
intro 3358
mp 1039 3359 3058
intro 3360
gen 3361
gen 3362
gen 3363
gen 3364
gen 3365
mp 2769 2807 3366
imp 1059 779
= 962 17
imp 3369 89
all 3370
imp 3371 89
+ 233 127
= 1 3373
imp 3372 3374
= 25 519
imp 3376 89
all 3377
imp 3378 89
+ 975 5
= 1 3380
imp 3379 3381
imp 3382 89
imp 3375 3383
imp 3384 89
imp 3385 3262
all 3386
spec 1068 17 2807
spec 3387 5 3388
spec 3368 1 3389
mp 926 3390 2807
mp 121 2807 3391
imp 1059 121
imp 3385 108
all 3394
spec 1072 17 2807
spec 3395 5 3396
spec 3393 1 3397
mp 926 3398 2807
mp 108 2807 3399
= 2736 5
imp 3401 89
all 3402
imp 3403 89
imp 1059 3404
+ 519 17
+ 3406 1
= 3407 5
imp 3408 89
all 3409
imp 3410 89
imp 3385 3411
all 3412
spec 1082 17 2807
spec 3413 5 3414
spec 3405 1 3415
mp 926 3416 2807
mp 1079 3400 3417
intro 3418
mp 2772 3392 3419
intro 3420
intro 3421
gen 3422
gen 3423
gen 3424
mp 2779 3367 3425
intro 3426
mp 2782 3258 3427
intro 3428
mp 2785 3070 3429
intro 3430
mp 2788 2807 3431
mp 1212 2807 2807
mp 1326 2807 2807
mp 1341 3434 2807
intro 3435
mp 2791 3433 3436
intro 3437
mp 2794 3432 3438
intro 3439
mp 2797 2807 3440
mp 859 2807 2807
mp 2458 2807 2807
mp 2512 3443 2807
intro 3444
mp 2800 3442 3445
intro 3446
mp 2803 3441 3447
intro 3448
mp 2806 2807 3449
mp 2554 2807 2807
mp 2654 3451 2807
intro 3452
mp 2657 3450 3453
intro 3454
intro 3455
= 2077 1361
imp 3457 89
all 3458
imp 3459 89
+ 1366 1425
= 666 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3460 3466
imp 3467 89
= 1986 572
imp 3469 89
all 3470
imp 3471 89
+ 1382 1418
= 519 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
= 1359 1395
imp 3481 89
all 3482
imp 3483 89
+ 1400 1357
= 112 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3484 3490
imp 3491 89
imp 3492 89
imp 3480 3493
imp 3494 89
imp 3495 89
imp 3468 3496
imp 3497 89
imp 3498 89
imp 1356 3499
imp 3500 89
imp 3501 2618
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
s 1590
+ 3534 1
= 3535 1361
imp 3536 89
all 3537
imp 3538 89
+ 1366 1590
= 666 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
= 2077 572
imp 3548 89
all 3549
imp 3550 89
+ 1382 1425
= 519 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
= 1986 1395
imp 3560 89
all 3561
imp 3562 89
+ 1400 1418
= 112 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3563 3569
imp 3570 89
imp 3571 89
imp 3559 3572
imp 3573 89
imp 3574 89
imp 3547 3575
imp 3576 89
imp 3577 89
imp 1356 3578
imp 3579 89
imp 3580 2618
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
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
s 1597
+ 3613 1
= 3614 1361
imp 3615 89
all 3616
imp 3617 89
+ 1366 1597
= 666 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3618 3624
imp 3625 89
= 3535 572
imp 3627 89
all 3628
imp 3629 89
+ 1382 1590
= 519 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3630 3636
imp 3637 89
= 2077 1395
imp 3639 89
all 3640
imp 3641 89
+ 1400 1425
= 112 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 3638 3651
imp 3652 89
imp 3653 89
imp 3626 3654
imp 3655 89
imp 3656 89
imp 1356 3657
imp 3658 89
imp 3659 2618
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
s 1572
+ 3692 1
= 3693 1361
imp 3694 89
all 3695
imp 3696 89
+ 1366 1572
= 666 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3697 3703
imp 3704 89
= 3614 572
imp 3706 89
all 3707
imp 3708 89
+ 1382 1597
= 519 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
imp 3709 3715
imp 3716 89
= 3535 1395
imp 3718 89
all 3719
imp 3720 89
+ 1400 1590
= 112 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
imp 3729 89
imp 3717 3730
imp 3731 89
imp 3732 89
imp 3705 3733
imp 3734 89
imp 3735 89
imp 1356 3736
imp 3737 89
imp 3738 2618
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
s 1492
+ 3771 1
= 3772 1361
imp 3773 89
all 3774
imp 3775 89
+ 1366 1492
= 666 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
imp 3776 3782
imp 3783 89
= 3693 572
imp 3785 89
all 3786
imp 3787 89
+ 1382 1572
= 519 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
= 3614 1395
imp 3797 89
all 3798
imp 3799 89
+ 1400 1597
= 112 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3800 3806
imp 3807 89
imp 3808 89
imp 3796 3809
imp 3810 89
imp 3811 89
imp 3784 3812
imp 3813 89
imp 3814 89
imp 1356 3815
imp 3816 89
imp 3817 2618
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
s 1555
+ 3850 1
= 3851 1361
imp 3852 89
all 3853
imp 3854 89
+ 1366 1555
= 666 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3855 3861
imp 3862 89
= 3772 572
imp 3864 89
all 3865
imp 3866 89
+ 1382 1492
= 519 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3867 3873
imp 3874 89
= 3693 1395
imp 3876 89
all 3877
imp 3878 89
+ 1400 1572
= 112 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3879 3885
imp 3886 89
imp 3887 89
imp 3875 3888
imp 3889 89
imp 3890 89
imp 3863 3891
imp 3892 89
imp 3893 89
imp 1356 3894
imp 3895 89
imp 3896 2618
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
s 1562
+ 3929 1
= 3930 1361
imp 3931 89
all 3932
imp 3933 89
+ 1366 1562
= 666 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
= 3851 572
imp 3943 89
all 3944
imp 3945 89
+ 1382 1555
= 519 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3946 3952
imp 3953 89
= 3772 1395
imp 3955 89
all 3956
imp 3957 89
+ 1400 1492
= 112 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
imp 3958 3964
imp 3965 89
imp 3966 89
imp 3954 3967
imp 3968 89
imp 3969 89
imp 3942 3970
imp 3971 89
imp 3972 89
imp 1356 3973
imp 3974 89
imp 3975 2618
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
s 1987
+ 4008 1
= 4009 1361
imp 4010 89
all 4011
imp 4012 89
+ 1366 1987
= 666 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
= 3930 572
imp 4022 89
all 4023
imp 4024 89
+ 1382 1562
= 519 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4025 4031
imp 4032 89
= 3851 1395
imp 4034 89
all 4035
imp 4036 89
+ 1400 1555
= 112 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4037 4043
imp 4044 89
imp 4045 89
imp 4033 4046
imp 4047 89
imp 4048 89
imp 4021 4049
imp 4050 89
imp 4051 89
imp 1356 4052
imp 4053 89
imp 4054 2618
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
s 1994
+ 4087 1
= 4088 1361
imp 4089 89
all 4090
imp 4091 89
+ 1366 1994
= 666 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
= 4009 572
imp 4101 89
all 4102
imp 4103 89
+ 1382 1987
= 519 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
= 3930 1395
imp 4113 89
all 4114
imp 4115 89
+ 1400 1562
= 112 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4116 4122
imp 4123 89
imp 4124 89
imp 4112 4125
imp 4126 89
imp 4127 89
imp 4100 4128
imp 4129 89
imp 4130 89
imp 1356 4131
imp 4132 89
imp 4133 2618
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
* 3534 1492
s 4166
* 3534 1994
s 4168
+ 4167 4169
= 1491 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 2410
imp 4175 89
imp 1488 4176
imp 1256 4177
all 4178
all 4179
all 4180
all 4181
all 4182
imp 4183 89
imp 4054 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
* 193 112
s 4214
* 193 666
s 4216
+ 4215 4217
spec 4163 4218 2807
= 1572 1349
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 1347 4224
imp 4225 89
imp 4226 3973
imp 4227 89
= 1994 1427
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 1424 4233
imp 4234 89
imp 4235 1486
imp 4236 89
* 1965 1572
s 4238
* 1965 1987
s 4240
+ 4239 4241
= 1491 4242
imp 4243 89
all 4244
imp 4245 89
v n28
= 4247 1564
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 1561 4252
imp 4253 89
imp 4254 1628
imp 4255 89
imp 4256 89
imp 1554 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4254 1667
imp 4263 89
imp 4264 89
imp 1554 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 1683
imp 4271 89
imp 4272 89
imp 4262 4273
imp 4274 89
imp 4275 89
imp 1550 4276
imp 4277 89
imp 4278 89
imp 1546 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
v n27
= 4298 1729
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 1727 4303
imp 4304 89
imp 4305 1790
imp 4306 89
imp 4307 89
imp 1719 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4305 1841
imp 4314 89
imp 4315 89
imp 1719 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4313 4322
imp 4323 89
imp 4324 89
imp 1715 4325
imp 4326 89
imp 4327 89
imp 1052 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 1888 4322
imp 4344 89
imp 4345 89
imp 1875 4346
imp 4347 89
imp 4348 89
imp 1052 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
v n32
= 4365 1977
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 1974 4370
imp 4371 89
imp 4372 2034
imp 4373 89
imp 4374 89
imp 1964 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 4365 2082
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 2081 4385
imp 4386 89
imp 4387 2132
imp 4388 89
imp 4389 89
imp 1964 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 2076 4396
imp 4397 89
imp 4398 89
imp 2059 4399
imp 4400 89
imp 4401 89
imp 4380 4402
imp 4403 89
imp 4404 89
imp 1960 4405
imp 4406 89
imp 4407 89
imp 1953 4408
imp 4409 89
imp 4410 89
imp 1935 4411
imp 4412 89
imp 4413 89
imp 1930 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
v n26
= 4445 2199
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 2198 4450
imp 4451 89
imp 4452 2252
imp 4453 89
imp 4454 89
imp 1276 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 2261
imp 4461 89
imp 4462 89
imp 1143 4463
imp 4464 89
imp 4465 89
imp 2194 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
= 4247 2312
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 2311 4483
imp 4484 89
imp 4485 2362
imp 4486 89
imp 4487 89
imp 1554 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 2305 4494
imp 4495 89
imp 4496 89
imp 2288 4497
imp 4498 89
imp 4499 89
imp 4262 4500
imp 4501 89
imp 4502 89
imp 2287 4503
imp 4504 89
imp 4505 89
imp 2280 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4478 4523
imp 4444 4524
imp 4364 4525
imp 4343 4526
imp 4297 4527
imp 1539 4528
imp 1524 4529
imp 1504 4530
imp 1499 4531
imp 4532 89
imp 4246 4533
imp 4534 89
imp 4237 4535
imp 1256 4536
all 4537
all 4538
all 4539
all 4540
all 4541
imp 4542 89
imp 4228 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
spec 4211 833 2807
= 287 1592
imp 4571 89
all 4572
imp 4573 89
+ 1598 0
= 1597 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 3894
imp 4583 89
* 707 1562
s 4585
= 706 4586
imp 4587 89
all 4588
imp 4589 89
* 1 4586
+ 4591 127
= 1987 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4590 4597
imp 4598 89
imp 4599 1486
imp 4600 89
* 1985 1597
s 4602
* 1985 1562
s 4604
+ 4603 4605
= 1491 4606
imp 4607 89
all 4608
imp 4609 89
* 6 4445
s 4611
= 1393 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 1391
= 4298 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 1628
imp 4626 89
imp 4627 89
imp 1554 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4625 1667
imp 4634 89
imp 4635 89
imp 1554 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 1683
imp 4642 89
imp 4643 89
imp 4633 4644
imp 4645 89
imp 4646 89
imp 1550 4647
imp 4648 89
imp 4649 89
imp 1546 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
v n25
* 6 4669
s 4670
= 1721 4671
imp 4672 89
all 4673
imp 4674 89
* 1 4671
+ 4676 866
= 4445 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 4675 4682
imp 4683 89
imp 4684 1790
imp 4685 89
imp 4686 89
imp 1719 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4684 1841
imp 4693 89
imp 4694 89
imp 1719 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4692 4701
imp 4702 89
imp 4703 89
imp 1715 4704
imp 4705 89
imp 4706 89
imp 1052 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 1888 4701
imp 4723 89
imp 4724 89
imp 1875 4725
imp 4726 89
imp 4727 89
imp 1052 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
v n30
* 6 4744
s 4745
= 1967 4746
imp 4747 89
all 4748
imp 4749 89
v n31
* 1 4746
+ 4752 1965
= 4751 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4750 4758
imp 4759 89
imp 4760 2034
imp 4761 89
imp 4762 89
imp 1964 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
= 2077 4746
imp 4769 89
all 4770
imp 4771 89
+ 4752 1425
= 4751 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 2132
imp 4781 89
imp 4782 89
imp 1964 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 2076 4789
imp 4790 89
imp 4791 89
imp 2059 4792
imp 4793 89
imp 4794 89
imp 4768 4795
imp 4796 89
imp 4797 89
imp 1960 4798
imp 4799 89
imp 4800 89
imp 1953 4801
imp 4802 89
imp 4803 89
imp 1935 4804
imp 4805 89
imp 4806 89
imp 1930 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
* 6 1975
s 4838
= 1589 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 833
= 4669 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 2252
imp 4853 89
imp 4854 89
imp 1276 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 2261
imp 4861 89
imp 4862 89
imp 1143 4863
imp 4864 89
imp 4865 89
imp 2194 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
= 2307 4612
imp 4879 89
all 4880
imp 4881 89
+ 4617 1392
= 4298 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4890 2362
imp 4891 89
imp 4892 89
imp 1554 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 2305 4899
imp 4900 89
imp 4901 89
imp 2288 4902
imp 4903 89
imp 4904 89
imp 4633 4905
imp 4906 89
imp 4907 89
imp 2287 4908
imp 4909 89
imp 4910 89
imp 2280 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4878 4928
imp 4837 4929
imp 4743 4930
imp 4722 4931
imp 4668 4932
imp 1539 4933
imp 1524 4934
imp 1504 4935
imp 1499 4936
imp 4937 89
imp 4610 4938
imp 4939 89
imp 4601 4940
imp 1256 4941
all 4942
all 4943
all 4944
all 4945
all 4946
imp 4947 89
imp 4584 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
spec 4567 666 2807
= 287 1755
imp 4973 89
all 4974
imp 4975 89
+ 1760 0
= 1590 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
= 1418 3777
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 3776 4989
imp 4990 89
imp 4991 3812
imp 4992 89
imp 4993 89
imp 4984 4994
imp 4995 89
* 707 1555
s 4997
= 706 4998
imp 4999 89
all 5000
imp 5001 89
* 1 4998
+ 5003 127
= 1562 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5002 5009
imp 5010 89
= 1492 1442
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 1440 5016
imp 5017 89
imp 5018 1483
imp 5019 89
imp 5020 89
imp 5011 5021
imp 5022 89
* 1358 1590
s 5024
* 1358 1555
s 5026
+ 5025 5027
= 1491 5028
imp 5029 89
all 5030
imp 5031 89
= 1393 4671
imp 5033 89
all 5034
imp 5035 89
+ 4676 1391
= 4445 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
= 1975 1580
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 1578 5049
imp 5050 89
imp 5051 1625
imp 5052 89
imp 5053 89
imp 5044 5054
imp 5055 89
imp 5056 89
imp 1554 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
= 1975 1641
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 1640 5067
imp 5068 89
imp 5069 1664
imp 5070 89
imp 5071 89
imp 5044 5072
imp 5073 89
imp 5074 89
imp 1554 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 1683
imp 5081 89
imp 5082 89
imp 5062 5083
imp 5084 89
imp 5085 89
imp 1550 5086
imp 5087 89
imp 5088 89
imp 1546 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
= 1721 4839
imp 5108 89
all 5109
imp 5110 89
+ 4844 866
= 4669 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
= 1968 1744
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 1742 5124
imp 5125 89
imp 5126 1787
imp 5127 89
imp 5128 89
imp 5119 5129
imp 5130 89
imp 5131 89
imp 1719 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
= 1968 1803
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 1802 5142
imp 5143 89
imp 5144 1838
imp 5145 89
imp 5146 89
imp 5119 5147
imp 5148 89
imp 5149 89
imp 1719 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5137 5156
imp 5157 89
imp 5158 89
imp 1715 5159
imp 5160 89
imp 5161 89
imp 1052 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 1888 5156
imp 5178 89
imp 5179 89
imp 1875 5180
imp 5181 89
imp 5182 89
imp 1052 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
v n29
* 6 5199
s 5200
= 1967 5201
imp 5202 89
all 5203
imp 5204 89
* 1 5201
+ 5206 1965
= 4744 5207
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 5205 5212
imp 5213 89
= 4247 1996
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 1993 5219
imp 5220 89
imp 5221 2031
imp 5222 89
imp 5223 89
imp 5214 5224
imp 5225 89
imp 5226 89
imp 1964 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
= 2077 5201
imp 5233 89
all 5234
imp 5235 89
+ 5206 1425
= 4744 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
= 4247 2094
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 2093 5249
imp 5250 89
imp 5251 2129
imp 5252 89
imp 5253 89
imp 5244 5254
imp 5255 89
imp 5256 89
imp 1964 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 2076 5263
imp 5264 89
imp 5265 89
imp 2059 5266
imp 5267 89
imp 5268 89
imp 5232 5269
imp 5270 89
imp 5271 89
imp 1960 5272
imp 5273 89
imp 5274 89
imp 1953 5275
imp 5276 89
imp 5277 89
imp 1935 5278
imp 5279 89
imp 5280 89
imp 1930 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
= 1589 1970
imp 5312 89
all 5313
imp 5314 89
+ 1976 833
= 1975 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
= 1994 2211
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 2210 5328
imp 5329 89
imp 5330 2249
imp 5331 89
imp 5332 89
imp 5323 5333
imp 5334 89
imp 5335 89
imp 1276 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 2261
imp 5342 89
imp 5343 89
imp 1143 5344
imp 5345 89
imp 5346 89
imp 2194 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
= 2307 4671
imp 5360 89
all 5361
imp 5362 89
+ 4676 1392
= 4445 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5363 5369
imp 5370 89
= 1975 2324
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 2323 5376
imp 5377 89
imp 5378 2359
imp 5379 89
imp 5380 89
imp 5371 5381
imp 5382 89
imp 5383 89
imp 1554 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 2305 5390
imp 5391 89
imp 5392 89
imp 2288 5393
imp 5394 89
imp 5395 89
imp 5062 5396
imp 5397 89
imp 5398 89
imp 2287 5399
imp 5400 89
imp 5401 89
imp 2280 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5359 5419
imp 5311 5420
imp 5198 5421
imp 5177 5422
imp 5107 5423
imp 1539 5424
imp 1524 5425
imp 1504 5426
imp 1499 5427
imp 5428 89
imp 5032 5429
imp 5430 89
imp 5023 5431
imp 1256 5432
all 5433
all 5434
all 5435
all 5436
all 5437
imp 5438 89
imp 4996 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
spec 4969 659 2807
= 287 1608
imp 5461 89
all 5462
imp 5463 89
+ 1613 0
= 1425 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 5464 5470
imp 5471 89
= 3693 2232
imp 5473 89
all 5474
imp 5475 89
+ 2237 1572
= 1357 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5476 5482
imp 5483 89
imp 5484 3733
imp 5485 89
imp 5486 89
imp 5472 5487
imp 5488 89
* 707 1492
s 5490
= 706 5491
imp 5492 89
all 5493
imp 5494 89
* 1 5491
+ 5496 127
= 1555 5497
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
* 707 1597
s 5505
= 240 5506
imp 5507 89
all 5508
imp 5509 89
* 1 5506
+ 5511 112
= 1572 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 5510 5517
imp 5518 89
imp 5519 1483
imp 5520 89
imp 5521 89
imp 5504 5522
imp 5523 89
* 1376 1425
s 5525
* 1376 1492
s 5527
+ 5526 5528
= 1491 5529
imp 5530 89
all 5531
imp 5532 89
= 1393 4839
imp 5534 89
all 5535
imp 5536 89
+ 4844 1391
= 4669 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5537 5543
imp 5544 89
* 6 1994
s 5546
= 1244 5547
imp 5548 89
all 5549
imp 5550 89
* 1 5547
+ 5552 659
= 1968 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5551 5558
imp 5559 89
imp 5560 1625
imp 5561 89
imp 5562 89
imp 5545 5563
imp 5564 89
imp 5565 89
imp 1554 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
= 962 5547
imp 5572 89
all 5573
imp 5574 89
+ 5552 519
= 1968 5576
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
imp 5575 5581
imp 5582 89
imp 5583 1664
imp 5584 89
imp 5585 89
imp 5545 5586
imp 5587 89
imp 5588 89
imp 1554 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 1683
imp 5595 89
imp 5596 89
imp 5571 5597
imp 5598 89
imp 5599 89
imp 1550 5600
imp 5601 89
imp 5602 89
imp 1546 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
= 1721 1970
imp 5622 89
all 5623
imp 5624 89
+ 1976 866
= 1975 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
= 706 1989
imp 5634 89
all 5635
imp 5636 89
+ 1995 127
= 1994 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 5637 5643
imp 5644 89
imp 5645 1787
imp 5646 89
imp 5647 89
imp 5633 5648
imp 5649 89
imp 5650 89
imp 1719 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
= 962 1989
imp 5657 89
all 5658
imp 5659 89
+ 1995 519
= 1994 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 5668 1838
imp 5669 89
imp 5670 89
imp 5633 5671
imp 5672 89
imp 5673 89
imp 1719 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5656 5680
imp 5681 89
imp 5682 89
imp 1715 5683
imp 5684 89
imp 5685 89
imp 1052 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 1888 5680
imp 5702 89
imp 5703 89
imp 1875 5704
imp 5705 89
imp 5706 89
imp 1052 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
* 6 4247
s 5723
= 1967 5724
imp 5725 89
all 5726
imp 5727 89
* 1 5724
+ 5729 1965
= 5199 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
= 1986 4612
imp 5738 89
all 5739
imp 5740 89
+ 4617 1418
= 4298 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 2031
imp 5750 89
imp 5751 89
imp 5737 5752
imp 5753 89
imp 5754 89
imp 1964 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
= 2077 5724
imp 5761 89
all 5762
imp 5763 89
+ 5729 1425
= 5199 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
= 1721 4612
imp 5773 89
all 5774
imp 5775 89
+ 4617 866
= 4298 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 2129
imp 5785 89
imp 5786 89
imp 5772 5787
imp 5788 89
imp 5789 89
imp 1964 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 2076 5796
imp 5797 89
imp 5798 89
imp 2059 5799
imp 5800 89
imp 5801 89
imp 5760 5802
imp 5803 89
imp 5804 89
imp 1960 5805
imp 5806 89
imp 5807 89
imp 1953 5808
imp 5809 89
imp 5810 89
imp 1935 5811
imp 5812 89
imp 5813 89
imp 1930 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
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
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
= 1589 5547
imp 5845 89
all 5846
imp 5847 89
+ 5552 833
= 1968 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
* 6 1562
s 5857
= 706 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 127
= 1987 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 2249
imp 5872 89
imp 5873 89
imp 5856 5874
imp 5875 89
imp 5876 89
imp 1276 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 2261
imp 5883 89
imp 5884 89
imp 1143 5885
imp 5886 89
imp 5887 89
imp 2194 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
= 2307 4839
imp 5901 89
all 5902
imp 5903 89
+ 4844 1392
= 4669 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
= 1721 5547
imp 5913 89
all 5914
imp 5915 89
+ 5552 866
= 1968 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 2359
imp 5925 89
imp 5926 89
imp 5912 5927
imp 5928 89
imp 5929 89
imp 1554 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 2305 5936
imp 5937 89
imp 5938 89
imp 2288 5939
imp 5940 89
imp 5941 89
imp 5571 5942
imp 5943 89
imp 5944 89
imp 2287 5945
imp 5946 89
imp 5947 89
imp 2280 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5900 5965
imp 5844 5966
imp 5722 5967
imp 5701 5968
imp 5621 5969
imp 1539 5970
imp 1524 5971
imp 1504 5972
imp 1499 5973
imp 5974 89
imp 5533 5975
imp 5976 89
imp 5524 5977
imp 1256 5978
all 5979
all 5980
all 5981
all 5982
all 5983
imp 5984 89
imp 5489 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
spec 5457 519 2807
= 287 1770
imp 6004 89
all 6005
imp 6006 89
+ 1775 0
= 1418 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
* 6 1391
s 6016
= 3614 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 1597
= 1375 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
= 866 3631
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 3630 6035
imp 6036 89
imp 6037 3651
imp 6038 89
imp 6039 89
imp 6030 6040
imp 6041 89
imp 6042 89
imp 6015 6043
imp 6044 89
* 707 1572
s 6046
= 706 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 127
= 1492 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
* 707 1590
s 6061
= 240 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 112
= 1597 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
= 1425 1457
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 1455 6080
imp 6081 89
imp 6082 1480
imp 6083 89
imp 6084 89
imp 6075 6085
imp 6086 89
imp 6087 89
imp 6060 6088
imp 6089 89
* 1392 1418
s 6091
* 1392 1572
s 6093
+ 6092 6094
= 1491 6095
imp 6096 89
all 6097
imp 6098 89
= 1393 1970
imp 6100 89
all 6101
imp 6102 89
+ 1976 1391
= 1975 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6103 6109
imp 6110 89
= 1244 1989
imp 6112 89
all 6113
imp 6114 89
+ 1995 659
= 1994 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
= 1562 1599
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 1596 6128
imp 6129 89
imp 6130 1622
imp 6131 89
imp 6132 89
imp 6123 6133
imp 6134 89
imp 6135 89
imp 6111 6136
imp 6137 89
imp 6138 89
imp 1554 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6130 1661
imp 6145 89
imp 6146 89
imp 5668 6147
imp 6148 89
imp 6149 89
imp 6111 6150
imp 6151 89
imp 6152 89
imp 1554 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 1683
imp 6159 89
imp 6160 89
imp 6144 6161
imp 6162 89
imp 6163 89
imp 1550 6164
imp 6165 89
imp 6166 89
imp 1546 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
= 1555 1761
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 1759 6190
imp 6191 89
imp 6192 1784
imp 6193 89
imp 6194 89
imp 5871 6195
imp 6196 89
imp 6197 89
imp 5924 6198
imp 6199 89
imp 6200 89
imp 1719 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
= 962 5858
imp 6207 89
all 6208
imp 6209 89
+ 5863 519
= 1987 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
= 1555 1815
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 1814 6223
imp 6224 89
imp 6225 1835
imp 6226 89
imp 6227 89
imp 6218 6228
imp 6229 89
imp 6230 89
imp 5924 6231
imp 6232 89
imp 6233 89
imp 1719 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6206 6240
imp 6241 89
imp 6242 89
imp 1715 6243
imp 6244 89
imp 6245 89
imp 1052 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 1888 6240
imp 6262 89
imp 6263 89
imp 1875 6264
imp 6265 89
imp 6266 89
imp 1052 6267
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
imp 6281 89
* 6 4298
s 6283
= 1967 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 1965
= 4247 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
= 1986 4671
imp 6298 89
all 6299
imp 6300 89
+ 4676 1418
= 4445 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6301 6307
imp 6308 89
= 1975 2008
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 2007 6314
imp 6315 89
imp 6316 2028
imp 6317 89
imp 6318 89
imp 6309 6319
imp 6320 89
imp 6321 89
imp 6297 6322
imp 6323 89
imp 6324 89
imp 1964 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
= 2077 6284
imp 6331 89
all 6332
imp 6333 89
+ 6289 1425
= 4247 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
= 1975 2106
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 2105 6347
imp 6348 89
imp 6349 2126
imp 6350 89
imp 6351 89
imp 4684 6352
imp 6353 89
imp 6354 89
imp 6342 6355
imp 6356 89
imp 6357 89
imp 1964 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 2076 6364
imp 6365 89
imp 6366 89
imp 2059 6367
imp 6368 89
imp 6369 89
imp 6330 6370
imp 6371 89
imp 6372 89
imp 1960 6373
imp 6374 89
imp 6375 89
imp 1953 6376
imp 6377 89
imp 6378 89
imp 1935 6379
imp 6380 89
imp 6381 89
imp 1930 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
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
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
= 1589 1989
imp 6413 89
all 6414
imp 6415 89
+ 1995 833
= 1994 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
= 706 1557
imp 6425 89
all 6426
imp 6427 89
+ 1563 127
= 1562 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
= 1492 2223
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 2222 6441
imp 6442 89
imp 6443 2246
imp 6444 89
imp 6445 89
imp 6436 6446
imp 6447 89
imp 6448 89
imp 6424 6449
imp 6450 89
imp 6451 89
imp 1276 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 2261
imp 6458 89
imp 6459 89
imp 1143 6460
imp 6461 89
imp 6462 89
imp 2194 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
= 2307 1970
imp 6476 89
all 6477
imp 6478 89
+ 1976 1392
= 1975 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6479 6485
imp 6486 89
= 1562 2336
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 2335 6492
imp 6493 89
imp 6494 2356
imp 6495 89
imp 6496 89
imp 2101 6497
imp 6498 89
imp 6499 89
imp 6487 6500
imp 6501 89
imp 6502 89
imp 1554 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 2305 6509
imp 6510 89
imp 6511 89
imp 2288 6512
imp 6513 89
imp 6514 89
imp 6144 6515
imp 6516 89
imp 6517 89
imp 2287 6518
imp 6519 89
imp 6520 89
imp 2280 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6475 6538
imp 6412 6539
imp 6282 6540
imp 6261 6541
imp 6185 6542
imp 1539 6543
imp 1524 6544
imp 1504 6545
imp 1499 6546
imp 6547 89
imp 6099 6548
imp 6549 89
imp 6090 6550
imp 1256 6551
all 6552
all 6553
all 6554
all 6555
all 6556
imp 6557 89
imp 6045 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
spec 6000 127 2807
* 6 866
s 6574
= 3535 6575
imp 6576 89
all 6577
imp 6578 89
* 1 6575
+ 6580 1590
= 1391 6581
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
imp 6579 6586
imp 6587 89
* 6 666
s 6589
= 2077 6590
imp 6591 89
all 6592
imp 6593 89
* 1 6590
+ 6595 1425
= 833 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
imp 6603 3572
imp 6604 89
imp 6605 89
imp 6588 6606
imp 6607 89
imp 6608 89
imp 2245 6609
imp 6610 89
= 706 5506
imp 6612 89
all 6613
imp 6614 89
+ 5511 127
= 1572 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
* 707 1425
s 6624
= 240 6625
imp 6626 89
all 6627
imp 6628 89
* 1 6625
+ 6630 112
= 1590 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6629 6636
imp 6637 89
* 707 1357
s 6639
= 169 6640
imp 6641 89
all 6642
imp 6643 89
* 1 6640
+ 6645 17
= 1418 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6644 6651
imp 6652 89
imp 6653 1480
imp 6654 89
imp 6655 89
imp 6638 6656
imp 6657 89
imp 6658 89
imp 6623 6659
imp 6660 89
* 1720 1357
s 6662
* 1720 1597
s 6664
+ 6663 6665
= 1491 6666
imp 6667 89
all 6668
imp 6669 89
= 1393 5547
imp 6671 89
all 6672
imp 6673 89
+ 5552 1391
= 1968 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
= 1244 5858
imp 6683 89
all 6684
imp 6685 89
+ 5863 659
= 1987 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
= 1589 1723
imp 6695 89
all 6696
imp 6697 89
+ 1728 833
= 1555 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 1622
imp 6707 89
imp 6708 89
imp 6694 6709
imp 6710 89
imp 6711 89
imp 6682 6712
imp 6713 89
imp 6714 89
imp 1554 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6706 1661
imp 6721 89
imp 6722 89
imp 6218 6723
imp 6724 89
imp 6725 89
imp 6682 6726
imp 6727 89
imp 6728 89
imp 1554 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6734 1683
imp 6735 89
imp 6736 89
imp 6720 6737
imp 6738 89
imp 6739 89
imp 1550 6740
imp 6741 89
imp 6742 89
imp 1546 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
= 1753 1574
imp 6762 89
all 6763
imp 6764 89
+ 1579 666
= 1492 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6765 6771
imp 6772 89
imp 6773 1784
imp 6774 89
imp 6775 89
imp 6436 6776
imp 6777 89
imp 6778 89
imp 2101 6779
imp 6780 89
imp 6781 89
imp 1719 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
= 169 1574
imp 6788 89
all 6789
imp 6790 89
+ 1579 17
= 1492 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6799 1835
imp 6800 89
imp 6801 89
imp 2015 6802
imp 6803 89
imp 6804 89
imp 2101 6805
imp 6806 89
imp 6807 89
imp 1719 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6787 6814
imp 6815 89
imp 6816 89
imp 1715 6817
imp 6818 89
imp 6819 89
imp 1052 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 1888 6814
imp 6836 89
imp 6837 89
imp 1875 6838
imp 6839 89
imp 6840 89
imp 1052 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
= 1967 4612
imp 6857 89
all 6858
imp 6859 89
+ 4617 1965
= 4298 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6860 6866
imp 6867 89
= 1986 4839
imp 6869 89
all 6870
imp 6871 89
+ 4844 1418
= 4669 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 5583 2028
imp 6881 89
imp 6882 89
imp 6880 6883
imp 6884 89
imp 6885 89
imp 6868 6886
imp 6887 89
imp 6888 89
imp 1964 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
= 2077 4612
imp 6895 89
all 6896
imp 6897 89
+ 4617 1425
= 4298 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6898 6904
imp 6905 89
= 169 5547
imp 6907 89
all 6908
imp 6909 89
+ 5552 17
= 1968 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6910 6916
imp 6917 89
imp 6918 2126
imp 6919 89
imp 6920 89
imp 5119 6921
imp 6922 89
imp 6923 89
imp 6906 6924
imp 6925 89
imp 6926 89
imp 1964 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 2076 6933
imp 6934 89
imp 6935 89
imp 2059 6936
imp 6937 89
imp 6938 89
imp 6894 6939
imp 6940 89
imp 6941 89
imp 1960 6942
imp 6943 89
imp 6944 89
imp 1953 6945
imp 6946 89
imp 6947 89
imp 1935 6948
imp 6949 89
imp 6950 89
imp 1930 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
= 1589 5858
imp 6982 89
all 6983
imp 6984 89
+ 5863 833
= 1987 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6985 6991
imp 6992 89
= 706 1723
imp 6994 89
all 6995
imp 6996 89
+ 1728 127
= 1555 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6997 7003
imp 7004 89
= 1244 1738
imp 7006 89
all 7007
imp 7008 89
+ 1743 659
= 1572 7010
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 7009 7015
imp 7016 89
imp 7017 2246
imp 7018 89
imp 7019 89
imp 7005 7020
imp 7021 89
imp 7022 89
imp 6993 7023
imp 7024 89
imp 7025 89
imp 1276 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 2261
imp 7032 89
imp 7033 89
imp 1143 7034
imp 7035 89
imp 7036 89
imp 2194 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
= 2307 5547
imp 7050 89
all 7051
imp 7052 89
+ 5552 1392
= 1968 7054
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 7053 7059
imp 7060 89
= 1721 5858
imp 7062 89
all 7063
imp 7064 89
+ 5863 866
= 1987 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7065 7071
imp 7072 89
= 169 1723
imp 7074 89
all 7075
imp 7076 89
+ 1728 17
= 1555 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7077 7083
imp 7084 89
imp 7085 2356
imp 7086 89
imp 7087 89
imp 7073 7088
imp 7089 89
imp 7090 89
imp 7061 7091
imp 7092 89
imp 7093 89
imp 1554 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 2305 7100
imp 7101 89
imp 7102 89
imp 2288 7103
imp 7104 89
imp 7105 89
imp 6720 7106
imp 7107 89
imp 7108 89
imp 2287 7109
imp 7110 89
imp 7111 89
imp 2280 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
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
imp 7049 7129
imp 6981 7130
imp 6856 7131
imp 6835 7132
imp 6761 7133
imp 1539 7134
imp 1524 7135
imp 1504 7136
imp 1499 7137
imp 7138 89
imp 6670 7139
imp 7140 89
imp 6661 7141
imp 1256 7142
all 7143
all 7144
all 7145
all 7146
all 7147
imp 7148 89
imp 6611 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
spec 6570 112 2807
= 287 6017
imp 7162 89
all 7163
imp 7164 89
+ 6022 0
= 1375 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7165 7171
imp 7172 89
= 2077 1343
imp 7174 89
all 7175
imp 7176 89
+ 1348 1425
= 866 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
= 519 3485
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 3484 7190
imp 7191 89
imp 7192 89
imp 2571 7193
imp 7194 89
imp 7195 89
imp 7185 7196
imp 7197 89
imp 7198 89
imp 7173 7199
imp 7200 89
= 706 6062
imp 7202 89
all 7203
imp 7204 89
+ 6067 127
= 1597 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7205 7211
imp 7212 89
= 240 1420
imp 7214 89
all 7215
imp 7216 89
+ 1426 112
= 1425 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
= 169 1436
imp 7226 89
all 7227
imp 7228 89
+ 1441 17
= 1357 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7229 7235
imp 7236 89
= 1391 1472
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 1470 7242
imp 7243 89
imp 7244 89
imp 7237 7245
imp 7246 89
imp 7247 89
imp 7225 7248
imp 7249 89
imp 7250 89
imp 7213 7251
imp 7252 89
* 1588 1375
s 7254
* 1588 1590
s 7256
+ 7255 7257
= 1491 7258
imp 7259 89
all 7260
imp 7261 89
= 1393 1989
imp 7263 89
all 7264
imp 7265 89
+ 1995 1391
= 1994 7267
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
imp 7266 7272
imp 7273 89
= 1244 1557
imp 7275 89
all 7276
imp 7277 89
+ 1563 659
= 1562 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 7278 7284
imp 7285 89
= 1597 1614
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 1612 7291
imp 7292 89
imp 7293 89
imp 2206 7294
imp 7295 89
imp 7296 89
imp 7286 7297
imp 7298 89
imp 7299 89
imp 7274 7300
imp 7301 89
imp 7302 89
imp 1554 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
= 1597 1653
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 1652 7313
imp 7314 89
imp 7315 89
imp 2206 7316
imp 7317 89
imp 7318 89
imp 2015 7319
imp 7320 89
imp 7321 89
imp 7274 7322
imp 7323 89
imp 7324 89
imp 1554 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 1683
imp 7331 89
imp 7332 89
imp 7308 7333
imp 7334 89
imp 7335 89
imp 1550 7336
imp 7337 89
imp 7338 89
imp 1546 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
= 1753 1738
imp 7358 89
all 7359
imp 7360 89
+ 1743 666
= 1572 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7361 7367
imp 7368 89
= 1590 1776
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 1774 7374
imp 7375 89
imp 7376 89
imp 7369 7377
imp 7378 89
imp 7379 89
imp 7005 7380
imp 7381 89
imp 7382 89
imp 7073 7383
imp 7384 89
imp 7385 89
imp 1719 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
= 962 1723
imp 7392 89
all 7393
imp 7394 89
+ 1728 519
= 1555 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
= 169 1738
imp 7404 89
all 7405
imp 7406 89
+ 1743 17
= 1572 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7407 7413
imp 7414 89
= 1590 1827
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 1826 7420
imp 7421 89
imp 7422 89
imp 7415 7423
imp 7424 89
imp 7425 89
imp 7403 7426
imp 7427 89
imp 7428 89
imp 7073 7429
imp 7430 89
imp 7431 89
imp 1719 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7391 7438
imp 7439 89
imp 7440 89
imp 1715 7441
imp 7442 89
imp 7443 89
imp 1052 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 1888 7438
imp 7460 89
imp 7461 89
imp 1875 7462
imp 7463 89
imp 7464 89
imp 1052 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
= 1967 4671
imp 7481 89
all 7482
imp 7483 89
+ 4676 1965
= 4445 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7484 7490
imp 7491 89
= 1986 1970
imp 7493 89
all 7494
imp 7495 89
+ 1976 1418
= 1975 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
= 1562 2020
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 2019 7509
imp 7510 89
imp 7511 89
imp 5668 7512
imp 7513 89
imp 7514 89
imp 7504 7515
imp 7516 89
imp 7517 89
imp 7492 7518
imp 7519 89
imp 7520 89
imp 1964 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
= 2077 4671
imp 7527 89
all 7528
imp 7529 89
+ 4676 1425
= 4445 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
imp 7530 7536
imp 7537 89
= 169 1989
imp 7539 89
all 7540
imp 7541 89
+ 1995 17
= 1994 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7542 7548
imp 7549 89
= 1562 2118
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 2117 7555
imp 7556 89
imp 7557 89
imp 7550 7558
imp 7559 89
imp 7560 89
imp 5633 7561
imp 7562 89
imp 7563 89
imp 7538 7564
imp 7565 89
imp 7566 89
imp 1964 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 2076 7573
imp 7574 89
imp 7575 89
imp 2059 7576
imp 7577 89
imp 7578 89
imp 7526 7579
imp 7580 89
imp 7581 89
imp 1960 7582
imp 7583 89
imp 7584 89
imp 1953 7585
imp 7586 89
imp 7587 89
imp 1935 7588
imp 7589 89
imp 7590 89
imp 1930 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
= 1589 1557
imp 7622 89
all 7623
imp 7624 89
+ 1563 833
= 1562 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
= 1244 1592
imp 7634 89
all 7635
imp 7636 89
+ 1598 659
= 1597 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
= 1425 2238
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 2236 7650
imp 7651 89
imp 7652 89
imp 7645 7653
imp 7654 89
imp 7655 89
imp 2027 7656
imp 7657 89
imp 7658 89
imp 7633 7659
imp 7660 89
imp 7661 89
imp 1276 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 2261
imp 7668 89
imp 7669 89
imp 1143 7670
imp 7671 89
imp 7672 89
imp 2194 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
= 2307 1989
imp 7686 89
all 7687
imp 7688 89
+ 1995 1392
= 1994 7690
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 7689 7695
imp 7696 89
= 1721 1557
imp 7698 89
all 7699
imp 7700 89
+ 1563 866
= 1562 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7701 7707
imp 7708 89
= 1597 2348
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 2347 7714
imp 7715 89
imp 7716 89
imp 6799 7717
imp 7718 89
imp 7719 89
imp 7709 7720
imp 7721 89
imp 7722 89
imp 7697 7723
imp 7724 89
imp 7725 89
imp 1554 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 2305 7732
imp 7733 89
imp 7734 89
imp 2288 7735
imp 7736 89
imp 7737 89
imp 7308 7738
imp 7739 89
imp 7740 89
imp 2287 7741
imp 7742 89
imp 7743 89
imp 2280 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7685 7761
imp 7621 7762
imp 7480 7763
imp 7459 7764
imp 7357 7765
imp 1539 7766
imp 1524 7767
imp 1504 7768
imp 1499 7769
imp 7770 89
imp 7262 7771
imp 7772 89
imp 7253 7773
imp 1256 7774
all 7775
all 7776
all 7777
all 7778
all 7779
imp 7780 89
imp 7201 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
spec 7158 17 2807
= 287 6575
imp 7791 89
all 7792
imp 7793 89
+ 6580 0
= 1391 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7794 7800
imp 7801 89
= 1986 6590
imp 7803 89
all 7804
imp 7805 89
+ 6595 1418
= 833 7807
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
imp 7806 7812
imp 7813 89
* 6 519
s 7815
= 1359 7816
imp 7817 89
all 7818
imp 7819 89
* 1 7816
+ 7821 1357
= 659 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7820 7827
imp 7828 89
* 6 112
s 7830
= 1377 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 1375
= 127 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
imp 7844 89
imp 7829 7845
imp 7846 89
imp 7847 89
imp 7814 7848
imp 7849 89
imp 7850 89
imp 7802 7851
imp 7852 89
= 706 6625
imp 7854 89
all 7855
imp 7856 89
+ 6630 127
= 1590 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
= 240 6640
imp 7866 89
all 7867
imp 7868 89
+ 6645 112
= 1418 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7869 7875
imp 7876 89
* 707 1391
s 7878
= 169 7879
imp 7880 89
all 7881
imp 7882 89
* 1 7879
+ 7884 17
= 1375 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7883 7890
imp 7891 89
* 707 833
s 7893
= 7 7894
imp 7895 89
all 7896
imp 7897 89
* 1 7894
+ 7899 5
= 866 7900
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
imp 7907 89
imp 7892 7908
imp 7909 89
imp 7910 89
imp 7877 7911
imp 7912 89
imp 7913 89
imp 7865 7914
imp 7915 89
* 1752 1391
s 7917
* 1752 1425
s 7919
+ 7918 7920
= 1491 7921
imp 7922 89
all 7923
imp 7924 89
= 1393 5858
imp 7926 89
all 7927
imp 7928 89
+ 5863 1391
= 1987 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
= 1244 1723
imp 7938 89
all 7939
imp 7940 89
+ 1728 659
= 1555 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
= 1589 1738
imp 7950 89
all 7951
imp 7952 89
+ 1743 833
= 1572 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
= 240 1755
imp 7962 89
all 7963
imp 7964 89
+ 1760 112
= 1590 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7965 7971
imp 7972 89
imp 7973 89
imp 7961 7974
imp 7975 89
imp 7976 89
imp 7949 7977
imp 7978 89
imp 7979 89
imp 7937 7980
imp 7981 89
imp 7982 89
imp 1554 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 1822 89
imp 7961 7989
imp 7990 89
imp 7991 89
imp 7403 7992
imp 7993 89
imp 7994 89
imp 7937 7995
imp 7996 89
imp 7997 89
imp 1554 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 1683
imp 8004 89
imp 8005 89
imp 7988 8006
imp 8007 89
imp 8008 89
imp 1550 8009
imp 8010 89
imp 8011 89
imp 1546 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
= 1753 1592
imp 8031 89
all 8032
imp 8033 89
+ 1598 666
= 1597 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 8042 1661
imp 8043 89
imp 8044 89
imp 2027 8045
imp 8046 89
imp 8047 89
imp 7709 8048
imp 8049 89
imp 8050 89
imp 1719 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 2230 89
imp 2343 8057
imp 8058 89
imp 8059 89
imp 1648 8060
imp 8061 89
imp 8062 89
imp 7709 8063
imp 8064 89
imp 8065 89
imp 1719 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8056 8072
imp 8073 89
imp 8074 89
imp 1715 8075
imp 8076 89
imp 8077 89
imp 1052 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 1888 8072
imp 8094 89
imp 8095 89
imp 1875 8096
imp 8097 89
imp 8098 89
imp 1052 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
= 1967 4839
imp 8115 89
all 8116
imp 8117 89
+ 4844 1965
= 4669 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8118 8124
imp 8125 89
= 1986 5547
imp 8127 89
all 8128
imp 8129 89
+ 5552 1418
= 1968 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8130 8136
imp 8137 89
imp 7005 89
imp 6218 8139
imp 8140 89
imp 8141 89
imp 8138 8142
imp 8143 89
imp 8144 89
imp 8126 8145
imp 8146 89
imp 8147 89
imp 1964 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
= 2077 4839
imp 8154 89
all 8155
imp 8156 89
+ 4844 1425
= 4669 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 8157 8163
imp 8164 89
= 169 5858
imp 8166 89
all 8167
imp 8168 89
+ 5863 17
= 1987 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
= 1377 1723
imp 8178 89
all 8179
imp 8180 89
+ 1728 1375
= 1555 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8181 8187
imp 8188 89
imp 8189 89
imp 8177 8190
imp 8191 89
imp 8192 89
imp 5924 8193
imp 8194 89
imp 8195 89
imp 8165 8196
imp 8197 89
imp 8198 89
imp 1964 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 2076 8205
imp 8206 89
imp 8207 89
imp 2059 8208
imp 8209 89
imp 8210 89
imp 8153 8211
imp 8212 89
imp 8213 89
imp 1960 8214
imp 8215 89
imp 8216 89
imp 1953 8217
imp 8218 89
imp 8219 89
imp 1935 8220
imp 8221 89
imp 8222 89
imp 1930 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
= 1244 1755
imp 8254 89
all 8255
imp 8256 89
+ 1760 659
= 1590 8258
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 8257 8263
imp 8264 89
imp 6015 89
imp 8265 8266
imp 8267 89
imp 8268 89
imp 1751 8269
imp 8270 89
imp 8271 89
imp 6706 8272
imp 8273 89
imp 8274 89
imp 1276 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 8280 2261
imp 8281 89
imp 8282 89
imp 1143 8283
imp 8284 89
imp 8285 89
imp 2194 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
= 2307 5858
imp 8299 89
all 8300
imp 8301 89
+ 5863 1392
= 1987 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 1768 89
imp 7415 8311
imp 8312 89
imp 8313 89
imp 1736 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
imp 8319 89
imp 1554 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 2305 8326
imp 8327 89
imp 8328 89
imp 2288 8329
imp 8330 89
imp 8331 89
imp 7988 8332
imp 8333 89
imp 8334 89
imp 2287 8335
imp 8336 89
imp 8337 89
imp 2280 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8298 8355
imp 8253 8356
imp 8114 8357
imp 8093 8358
imp 8030 8359
imp 1539 8360
imp 1524 8361
imp 1504 8362
imp 1499 8363
imp 8364 89
imp 7925 8365
imp 8366 89
imp 7916 8367
imp 1256 8368
all 8369
all 8370
all 8371
all 8372
all 8373
imp 8374 89
imp 7853 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
spec 7787 5 2807
* 1243 866
s 8382
* 1243 1418
s 8384
+ 8383 8385
= 1491 8386
imp 8387 89
all 8388
imp 8389 89
imp 8390 2410
imp 8391 89
imp 1488 8392
imp 1256 8393
all 8394
all 8395
all 8396
all 8397
all 8398
imp 8399 89
imp 1417 8400
imp 8401 89
spec 8378 1 2807
mp 1417 2807 2807
= 128 8385
imp 8405 89
all 8406
imp 8407 89
= 169 8383
imp 8409 89
all 8410
imp 8411 89
= 240 7918
imp 8413 89
all 8414
imp 8415 89
+ 112 519
s 8417
+ 8418 1
+ 7918 5
= 8419 8420
imp 8421 89
all 8422
imp 8423 89
imp 3262 8424
imp 8416 8425
= 706 7255
imp 8427 89
all 8428
imp 8429 89
+ 7255 5
= 906 8431
imp 8432 89
all 8433
imp 8434 89
imp 108 8435
imp 8430 8436
all 8437
s 3406
+ 8439 1
= 8440 135
imp 8441 89
all 8442
imp 8443 89
imp 108 8444
imp 2046 8445
all 8446
all 8447
spec 915 5 2807
spec 8448 7894 8449
spec 8438 112 8450
spec 8426 6640 8451
+ 1451 1
= 8453 8383
imp 8454 89
all 8455
imp 8456 89
* 1243 1391
s 8458
= 240 8459
imp 8460 89
all 8461
imp 8462 89
+ 8459 1
= 8464 5
imp 8465 89
all 8466
imp 8467 89
imp 8468 1087
imp 8463 8469
= 706 17
imp 8471 89
all 8472
imp 8473 89
= 706 5
imp 8475 89
all 8476
imp 8477 89
imp 108 8478
imp 8474 8479
all 8480
* 705 833
s 8482
spec 125 6 2807
spec 8481 8483 8484
spec 8470 7894 8485
= 7 8459
imp 8487 89
all 8488
imp 8489 89
* 1 8459
+ 8491 5
= 1375 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 8490 8497
imp 8498 89
imp 8499 8490
* 168 1375
s 8501
= 7 8502
imp 8503 89
all 8504
imp 8505 89
* 1 8502
+ 8507 5
= 1357 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8506 8513
imp 8514 89
imp 8515 8506
all 8516
= 1418 476
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 465 8522
imp 8523 89
imp 8524 465
all 8525
all 8526
spec 2558 866 2807
spec 8527 833 8528
spec 8517 127 8529
spec 8500 5 8530
mp 1485 2807 2807
intro 8532
intro 8533
mp 1487 2807 8534
intro 8535
dne 8536
mp 1482 2807 2807
intro 8538
intro 8539
mp 1484 8537 8540
intro 8541
dne 8542
mp 1464 2807 2807
intro 8544
intro 8545
mp 1481 8543 8546
intro 8547
dne 8548
mp 1464 8531 8549
mp 1455 8486 8550
+ 1450 1
= 8552 8382
imp 8553 89
all 8554
imp 8555 89
+ 8458 1
= 8557 5
imp 8558 89
all 8559
imp 8560 89
= 8464 6
imp 8562 89
all 8563
imp 8564 89
imp 8561 8565
spec 175 8482 2807
spec 8566 7893 8567
+ 866 1
= 8569 866
imp 8570 89
all 8571
imp 8572 89
= 962 1243
imp 8574 89
all 8575
imp 8576 89
= 1244 1752
imp 8578 89
all 8579
imp 8580 89
+ 1391 1
= 8582 5
imp 8583 89
all 8584
imp 8585 89
* 1752 5
= 8557 8587
imp 8588 89
all 8589
imp 8590 89
imp 8586 8591
imp 8581 8592
= 1753 1588
imp 8594 89
all 8595
imp 8596 89
* 1752 17
+ 8598 1
* 1588 5
= 8599 8600
imp 8601 89
all 8602
imp 8603 89
imp 108 8604
imp 8597 8605
all 8606
* 1588 17
+ 8608 1
= 8609 148
imp 8610 89
all 8611
imp 8612 89
imp 108 8613
imp 3093 8614
all 8615
all 8616
spec 157 705 2807
spec 8617 707 8618
spec 8607 833 8619
spec 8593 833 8620
= 1244 6
imp 8622 89
all 8623
imp 8624 89
imp 3267 8625
spec 175 127 2807
spec 8626 519 8627
mp 1256 8628 2807
mp 8577 8621 8629
spec 92 833 2807
mp 8573 8630 8631
mp 8556 8568 8632
mp 8457 8551 8633
mp 8412 8452 8634
= 706 8385
imp 8636 89
all 8637
imp 8638 89
= 128 705
imp 8640 89
all 8641
imp 8642 89
= 1252 707
imp 8644 89
all 8645
imp 8646 89
imp 3306 3262
imp 8647 8648
= 2665 17
imp 8650 89
all 8651
imp 8652 89
imp 108 3267
imp 8653 8654
all 8655
spec 125 112 2807
spec 8656 239 8657
spec 8649 6640 8658
spec 102 112 2807
mp 8643 8659 8660
+ 1420 1
= 8662 8385
imp 8663 89
all 8664
imp 8665 89
* 1243 1425
s 8667
= 962 8668
imp 8669 89
all 8670
imp 8671 89
+ 8668 1
= 8673 5
imp 8674 89
all 8675
imp 8676 89
imp 8677 3306
imp 8672 8678
imp 108 3312
imp 2063 8680
all 8681
* 705 1357
s 8683
spec 125 239 2807
spec 8682 8684 8685
spec 8679 6640 8686
= 7 8668
imp 8688 89
all 8689
imp 8690 89
* 1 8668
+ 8692 5
= 1590 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
imp 8691 8698
imp 8699 89
imp 8700 8691
* 168 1590
s 8702
= 7 8703
imp 8704 89
all 8705
imp 8706 89
* 1 8703
+ 8708 5
= 1597 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8707 8714
imp 8715 89
imp 8716 8707
all 8717
= 1572 476
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 465 8723
imp 8724 89
imp 8725 465
all 8726
all 8727
spec 2558 1418 2807
spec 8728 1357 8729
spec 8718 127 8730
spec 8701 112 8731
mp 1434 2807 2807
intro 8733
intro 8734
mp 1487 2807 8735
intro 8736
dne 8737
mp 1434 8732 8738
mp 1424 8687 8739
+ 1419 1
= 8741 8384
imp 8742 89
all 8743
imp 8744 89
+ 8667 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
= 8673 6
imp 8751 89
all 8752
imp 8753 89
imp 8750 8754
spec 175 8683 2807
spec 8755 6639 8756
+ 1418 1
= 8758 1418
imp 8759 89
all 8760
imp 8761 89
+ 1425 1
= 8763 5
imp 8764 89
all 8765
imp 8766 89
= 8746 8587
imp 8768 89
all 8769
imp 8770 89
imp 8767 8771
imp 8581 8772
spec 8607 1357 8619
spec 8773 1357 8774
mp 8577 8775 8629
spec 92 1357 2807
mp 8762 8776 8777
mp 8745 8757 8778
mp 8666 8740 8779
mp 8639 8661 8780
mp 8408 8635 8781
mp 8390 2807 8782
+ 8692 519
= 1590 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8672 8789
imp 8790 89
* 1243 1357
s 8792
= 706 8793
imp 8794 89
all 8795
imp 8796 89
* 1 8793
+ 8798 127
= 1418 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8797 8804
imp 8805 89
+ 8491 112
= 1375 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8463 8812
imp 8813 89
* 1243 833
s 8815
= 7 8816
imp 8817 89
all 8818
imp 8819 89
* 1 8816
+ 8821 5
= 866 8822
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 8820 8827
imp 8828 89
imp 8829 89
imp 8814 8830
imp 8831 89
imp 8832 89
imp 8806 8833
imp 8834 89
imp 8835 89
imp 8791 8836
imp 8837 89
imp 1159 192
imp 8839 89
imp 8840 89
= 1 168
imp 8842 89
imp 1174 8843
imp 8844 89
imp 8845 89
= 519 1116
imp 1143 1007
imp 8848 89
imp 8849 89
imp 8847 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
= 519 1144
imp 1143 1527
imp 8861 89
imp 8862 89
imp 8860 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
= 833 1549
= 7 1357
imp 8874 89
all 8875
imp 8876 89
= 1377 5858
imp 8878 89
all 8879
imp 8880 89
+ 5863 1375
= 1987 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8881 8887
imp 8888 89
= 1721 1738
imp 8890 89
all 8891
imp 8892 89
+ 1743 866
= 1572 8894
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8893 8899
imp 8900 89
imp 8901 7974
imp 8902 89
imp 8903 89
imp 7949 8904
imp 8905 89
imp 8906 89
imp 8889 8907
imp 8908 89
imp 8909 89
imp 8877 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8901 7989
imp 8916 89
imp 8917 89
imp 7403 8918
imp 8919 89
imp 8920 89
imp 8889 8921
imp 8922 89
imp 8923 89
imp 8877 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 1683
imp 8930 89
imp 8931 89
imp 8915 8932
imp 8933 89
imp 8934 89
imp 8873 8935
imp 8936 89
imp 8937 89
imp 1546 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
= 666 1714
imp 2027 1664
imp 8958 89
imp 8959 89
imp 1571 8960
imp 8961 89
imp 8962 89
imp 1554 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 1571 8063
imp 8969 89
imp 8970 89
imp 1554 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8968 8977
imp 8978 89
imp 8979 89
imp 8957 8980
imp 8981 89
imp 8982 89
imp 1052 8983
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
imp 8997 89
= 666 1874
= 659 282
imp 1879 9000
= 659 1883
imp 97 9002
imp 9003 89
imp 9001 9004
imp 9005 89
imp 9006 8977
imp 9007 89
imp 9008 89
imp 8999 9009
imp 9010 89
imp 9011 89
imp 1052 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
= 1357 1934
= 1375 1941
imp 1939 9029
= 1375 1948
imp 1947 9031
imp 9032 89
imp 9030 9033
imp 9034 89
= 7 1597
imp 9036 89
all 9037
imp 9038 89
s 3534
+ 9040 1
= 9041 4839
imp 9042 89
all 9043
imp 9044 89
+ 4844 3534
= 4669 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
= 2077 5547
imp 9054 89
all 9055
imp 9056 89
+ 5552 1425
= 1968 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9057 9063
imp 9064 89
imp 9065 8142
imp 9066 89
imp 9067 89
imp 9053 9068
imp 9069 89
imp 9070 89
imp 9039 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
= 3535 4839
imp 9077 89
all 9078
imp 9079 89
+ 4844 1590
= 4669 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
imp 9088 8196
imp 9089 89
imp 9090 89
imp 9039 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 2076 9097
imp 9098 89
imp 9099 89
imp 2059 9100
imp 9101 89
imp 9102 89
imp 9076 9103
imp 9104 89
imp 9105 89
imp 1960 9106
imp 9107 89
imp 9108 89
imp 9035 9109
imp 9110 89
imp 9111 89
imp 9028 9112
imp 9113 89
imp 9114 89
imp 1930 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
= 659 2193
imp 1768 8266
imp 9147 89
imp 9148 89
imp 1751 9149
imp 9150 89
imp 9151 89
imp 1736 9152
imp 9153 89
imp 9154 89
imp 1719 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 2261
imp 9161 89
imp 9162 89
imp 1682 9163
imp 9164 89
imp 9165 89
imp 9146 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
= 833 1181
= 666 1026
imp 904 9180
= 666 1034
imp 1032 9182
imp 9183 89
imp 9181 9184
imp 9185 89
s 1376
+ 9187 1
= 9188 5858
imp 9189 89
all 9190
imp 9191 89
+ 5863 1376
= 1987 9193
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 9192 9198
imp 9199 89
= 1393 1723
imp 9201 89
all 9202
imp 9203 89
+ 1728 1391
= 1555 9205
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 9204 9210
imp 9211 89
imp 9212 8314
imp 9213 89
imp 9214 89
imp 9200 9215
imp 9216 89
imp 9217 89
imp 8877 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 2305 9224
imp 9225 89
imp 9226 89
imp 2288 9227
imp 9228 89
imp 9229 89
imp 8915 9230
imp 9231 89
imp 9232 89
imp 9186 9233
imp 9234 89
imp 9235 89
imp 9179 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9178 9253
imp 9145 9254
imp 9027 9255
imp 8998 9256
imp 8956 9257
imp 8872 9258
imp 8859 9259
imp 8846 9260
imp 8841 9261
imp 8838 9262
imp 2669 9263
* 1752 1590
s 9265
= 1244 9266
imp 9267 89
all 9268
imp 9269 89
* 1 9266
+ 9271 659
= 1597 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9270 9277
imp 9278 89
* 1752 1418
s 9280
= 962 9281
imp 9282 89
all 9283
imp 9284 89
* 1 9281
+ 9286 519
= 1425 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9285 9292
imp 9293 89
* 1752 1375
s 9295
= 169 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 17
= 1357 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
* 1752 866
s 9310
= 7 9311
imp 9312 89
all 9313
imp 9314 89
* 1 9311
+ 9316 5
= 1391 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9315 9322
imp 9323 89
imp 9324 89
imp 9309 9325
imp 9326 89
imp 9327 89
imp 9294 9328
imp 9329 89
imp 9330 89
imp 9279 9331
imp 9332 89
imp 3344 89
= 127 51
imp 9335 1501
imp 9336 89
imp 9337 89
= 659 1116
imp 9339 1515
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
= 659 1144
imp 9349 1530
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
= 866 1549
= 7 1418
imp 9360 89
all 9361
imp 9362 89
= 1359 1989
imp 9364 89
all 9365
imp 9366 89
+ 1995 1357
= 1994 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9367 9373
imp 9374 89
= 240 1592
imp 9376 89
all 9377
imp 9378 89
+ 1598 112
= 1597 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9379 9385
imp 9386 89
imp 9387 89
imp 2206 9388
imp 9389 89
imp 9390 89
imp 7286 9391
imp 9392 89
imp 9393 89
imp 9375 9394
imp 9395 89
imp 9396 89
imp 9363 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
imp 2343 89
imp 2206 9403
imp 9404 89
imp 9405 89
imp 2015 9406
imp 9407 89
imp 9408 89
imp 9375 9409
imp 9410 89
imp 9411 89
imp 9363 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 1683
imp 9418 89
imp 9419 89
imp 9402 9420
imp 9421 89
imp 9422 89
imp 9359 9423
imp 9424 89
imp 9425 89
imp 1546 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
= 833 1714
imp 7369 7989
imp 9446 89
imp 9447 89
imp 7005 9448
imp 9449 89
imp 9450 89
imp 8889 9451
imp 9452 89
imp 9453 89
imp 8877 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 8265 89
imp 7415 9460
imp 9461 89
imp 9462 89
imp 7403 9463
imp 9464 89
imp 9465 89
imp 8889 9466
imp 9467 89
imp 9468 89
imp 8877 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
imp 9459 9475
imp 9476 89
imp 9477 89
imp 9445 9478
imp 9479 89
imp 9480 89
imp 1052 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
= 833 1874
imp 1888 9475
imp 9498 89
imp 9499 89
imp 9497 9500
imp 9501 89
imp 9502 89
imp 1052 9503
imp 9504 89
imp 9505 89
all 9506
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
= 1418 1934
= 7 1572
imp 9520 89
all 9521
imp 9522 89
s 3613
+ 9524 1
= 9525 4671
imp 9526 89
all 9527
imp 9528 89
+ 4676 3613
= 4445 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
imp 9529 9535
imp 9536 89
= 3535 1970
imp 9538 89
all 9539
imp 9540 89
+ 1976 1590
= 1975 9542
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 9541 9547
imp 9548 89
imp 6436 89
imp 5668 9550
imp 9551 89
imp 9552 89
imp 9549 9553
imp 9554 89
imp 9555 89
imp 9537 9556
imp 9557 89
imp 9558 89
imp 9523 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
= 3614 4671
imp 9565 89
all 9566
imp 9567 89
+ 4676 1597
= 4445 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9568 9574
imp 9575 89
= 1377 1557
imp 9577 89
all 9578
imp 9579 89
+ 1563 1375
= 1562 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9580 9586
imp 9587 89
imp 9588 89
imp 7550 9589
imp 9590 89
imp 9591 89
imp 5633 9592
imp 9593 89
imp 9594 89
imp 9576 9595
imp 9596 89
imp 9597 89
imp 9523 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 2076 9604
imp 9605 89
imp 9606 89
imp 2059 9607
imp 9608 89
imp 9609 89
imp 9564 9610
imp 9611 89
imp 9612 89
imp 1960 9613
imp 9614 89
imp 9615 89
imp 1953 9616
imp 9617 89
imp 9618 89
imp 9519 9619
imp 9620 89
imp 9621 89
imp 1930 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
= 666 2193
imp 5472 89
imp 7645 9654
imp 9655 89
imp 9656 89
imp 2027 9657
imp 9658 89
imp 9659 89
imp 1571 9660
imp 9661 89
imp 9662 89
imp 1554 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 9668 2261
imp 9669 89
imp 9670 89
imp 1143 9671
imp 9672 89
imp 9673 89
imp 9653 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
= 866 1181
s 1358
+ 9688 1
= 9689 1989
imp 9690 89
all 9691
imp 9692 89
+ 1995 1358
= 1994 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9693 9699
imp 9700 89
imp 8042 89
imp 6799 9702
imp 9703 89
imp 9704 89
imp 9588 9705
imp 9706 89
imp 9707 89
imp 9701 9708
imp 9709 89
imp 9710 89
imp 9363 9711
imp 9712 89
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 2305 9717
imp 9718 89
imp 9719 89
imp 2288 9720
imp 9721 89
imp 9722 89
imp 9402 9723
imp 9724 89
imp 9725 89
imp 2287 9726
imp 9727 89
imp 9728 89
imp 9687 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 9686 9746
imp 9652 9747
imp 9518 9748
imp 9496 9749
imp 9444 9750
imp 9358 9751
imp 9348 9752
imp 9338 9753
imp 9334 9754
imp 9333 9755
imp 2819 9756
all 9757
* 1588 1597
s 9759
= 1753 9760
imp 9761 89
all 9762
imp 9763 89
* 1 9760
+ 9765 666
= 1572 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9764 9771
imp 9772 89
* 1588 1425
s 9774
= 240 9775
imp 9776 89
all 9777
imp 9778 89
* 1 9775
+ 9780 112
= 1590 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9779 9786
imp 9787 89
* 1588 1357
s 9789
= 169 9790
imp 9791 89
all 9792
imp 9793 89
* 1 9790
+ 9795 17
= 1418 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9794 9801
imp 9802 89
* 1588 1391
s 9804
= 7 9805
imp 9806 89
all 9807
imp 9808 89
* 1 9805
+ 9810 5
= 1375 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9809 9816
imp 9817 89
imp 9818 89
imp 9803 9819
imp 9820 89
imp 9821 89
imp 9788 9822
imp 9823 89
imp 9824 89
imp 9773 9825
imp 9826 89
= 7 1425
imp 9828 89
all 9829
imp 9830 89
= 240 1738
imp 9832 89
all 9833
imp 9834 89
+ 1743 112
= 1572 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 89
imp 6706 9844
imp 9845 89
imp 9846 89
imp 6694 9847
imp 9848 89
imp 9849 89
imp 8138 9850
imp 9851 89
imp 9852 89
imp 9831 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 7415 89
imp 6706 9859
imp 9860 89
imp 9861 89
imp 6218 9862
imp 9863 89
imp 9864 89
imp 8138 9865
imp 9866 89
imp 9867 89
imp 9831 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 9873 1683
imp 9874 89
imp 9875 89
imp 9858 9876
imp 9877 89
imp 9878 89
imp 1550 9879
imp 9880 89
imp 9881 89
imp 1546 9882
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
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 6773 9403
imp 9901 89
imp 9902 89
imp 6436 9903
imp 9904 89
imp 9905 89
imp 9375 9906
imp 9907 89
imp 9908 89
imp 9363 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 7645 89
imp 6799 9915
imp 9916 89
imp 9917 89
imp 2015 9918
imp 9919 89
imp 9920 89
imp 9375 9921
imp 9922 89
imp 9923 89
imp 9363 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9914 9930
imp 9931 89
imp 9932 89
imp 1715 9933
imp 9934 89
imp 9935 89
imp 1052 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 1888 9930
imp 9952 89
imp 9953 89
imp 1875 9954
imp 9955 89
imp 9956 89
imp 1052 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
= 7 1492
imp 9973 89
all 9974
imp 9975 89
s 3692
+ 9977 1
= 9978 4612
imp 9979 89
all 9980
imp 9981 89
+ 4617 3692
= 4298 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9982 9988
imp 9989 89
imp 5871 89
imp 5583 9991
imp 9992 89
imp 9993 89
imp 6880 9994
imp 9995 89
imp 9996 89
imp 9990 9997
imp 9998 89
imp 9999 89
imp 9976 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
= 3693 4612
imp 10006 89
all 10007
imp 10008 89
+ 4617 1572
= 4298 10010
imp 10011 89
all 10012
imp 10013 89
imp 10014 89
imp 10009 10015
imp 10016 89
imp 8889 89
imp 6918 10018
imp 10019 89
imp 10020 89
imp 5119 10021
imp 10022 89
imp 10023 89
imp 10017 10024
imp 10025 89
imp 10026 89
imp 9976 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 2076 10033
imp 10034 89
imp 10035 89
imp 2059 10036
imp 10037 89
imp 10038 89
imp 10005 10039
imp 10040 89
imp 10041 89
imp 1960 10042
imp 10043 89
imp 10044 89
imp 1953 10045
imp 10046 89
imp 10047 89
imp 1935 10048
imp 10049 89
imp 10050 89
imp 1930 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 4984 89
imp 7017 10082
imp 10083 89
imp 10084 89
imp 7005 10085
imp 10086 89
imp 10087 89
imp 8889 10088
imp 10089 89
imp 10090 89
imp 8877 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 2261
imp 10097 89
imp 10098 89
imp 1143 10099
imp 10100 89
imp 10101 89
imp 2194 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
s 1985
+ 10115 1
= 10116 5547
imp 10117 89
all 10118
imp 10119 89
+ 5552 1985
= 1968 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10120 10126
imp 10127 89
imp 7369 89
imp 7085 10129
imp 10130 89
imp 10131 89
imp 7073 10132
imp 10133 89
imp 10134 89
imp 10128 10135
imp 10136 89
imp 10137 89
imp 9831 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
imp 2305 10144
imp 10145 89
imp 10146 89
imp 2288 10147
imp 10148 89
imp 10149 89
imp 9858 10150
imp 10151 89
imp 10152 89
imp 2287 10153
imp 10154 89
imp 10155 89
imp 2280 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10114 10173
imp 10081 10174
imp 9972 10175
imp 9951 10176
imp 9900 10177
imp 1539 10178
imp 1524 10179
imp 1504 10180
imp 1499 10181
imp 9827 10182
imp 1922 10183
all 10184
all 10185
= 8569 1391
imp 10187 89
all 10188
imp 10189 89
* 1720 1572
s 10191
= 706 10192
imp 10193 89
all 10194
imp 10195 89
* 1 10192
+ 10197 127
= 1492 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 10196 10203
imp 10204 89
* 1720 1590
s 10206
= 240 10207
imp 10208 89
all 10209
imp 10210 89
* 1 10207
+ 10212 112
= 1597 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10211 10218
imp 10219 89
* 1720 1418
s 10221
= 169 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 17
= 1425 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
* 1720 1375
s 10236
= 7 10237
imp 10238 89
all 10239
imp 10240 89
* 1 10237
+ 10242 5
= 1357 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10241 10248
imp 10249 89
imp 10250 89
imp 10235 10251
imp 10252 89
imp 10253 89
imp 10220 10254
imp 10255 89
imp 10256 89
imp 10205 10257
imp 10258 89
= 240 1574
imp 10260 89
all 10261
imp 10262 89
+ 1579 112
= 1492 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
imp 10271 89
imp 7633 10272
imp 10273 89
imp 10274 89
imp 6123 10275
imp 10276 89
imp 10277 89
imp 6111 10278
imp 10279 89
imp 10280 89
imp 1964 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 6799 89
imp 7633 10287
imp 10288 89
imp 10289 89
imp 5668 10290
imp 10291 89
imp 10292 89
imp 6111 10293
imp 10294 89
imp 10295 89
imp 1964 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 10301 1683
imp 10302 89
imp 10303 89
imp 10286 10304
imp 10305 89
imp 10306 89
imp 1550 10307
imp 10308 89
imp 10309 89
imp 1546 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
= 1753 1723
imp 10329 89
all 10330
imp 10331 89
+ 1728 666
= 1555 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10332 10338
imp 10339 89
imp 10340 9859
imp 10341 89
imp 10342 89
imp 5871 10343
imp 10344 89
imp 10345 89
imp 5924 10346
imp 10347 89
imp 10348 89
imp 9831 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 7017 89
imp 7085 10355
imp 10356 89
imp 10357 89
imp 6218 10358
imp 10359 89
imp 10360 89
imp 5924 10361
imp 10362 89
imp 10363 89
imp 9831 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 10354 10370
imp 10371 89
imp 10372 89
imp 1715 10373
imp 10374 89
imp 10375 89
imp 1052 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 1888 10370
imp 10392 89
imp 10393 89
imp 1875 10394
imp 10395 89
imp 10396 89
imp 1052 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
= 7 1555
imp 10413 89
all 10414
imp 10415 89
= 962 1970
imp 10417 89
all 10418
imp 10419 89
+ 1976 519
= 1975 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 10420 10426
imp 10427 89
imp 5645 89
imp 10428 10429
imp 10430 89
imp 10431 89
imp 6309 10432
imp 10433 89
imp 10434 89
imp 6297 10435
imp 10436 89
imp 10437 89
imp 10416 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
= 169 1970
imp 10444 89
all 10445
imp 10446 89
+ 1976 17
= 1975 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10447 10453
imp 10454 89
= 1377 1989
imp 10456 89
all 10457
imp 10458 89
+ 1995 1375
= 1994 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10459 10465
imp 10466 89
imp 10467 89
imp 10455 10468
imp 10469 89
imp 10470 89
imp 4684 10471
imp 10472 89
imp 10473 89
imp 6342 10474
imp 10475 89
imp 10476 89
imp 10416 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 2076 10483
imp 10484 89
imp 10485 89
imp 2059 10486
imp 10487 89
imp 10488 89
imp 10443 10489
imp 10490 89
imp 10491 89
imp 1960 10492
imp 10493 89
imp 10494 89
imp 1953 10495
imp 10496 89
imp 10497 89
imp 1935 10498
imp 10499 89
imp 10500 89
imp 1930 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
imp 4582 89
imp 1587 10532
imp 10533 89
imp 10534 89
imp 6436 10535
imp 10536 89
imp 10537 89
imp 6424 10538
imp 10539 89
imp 10540 89
imp 9363 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 2261
imp 10547 89
imp 10548 89
imp 1143 10549
imp 10550 89
imp 10551 89
imp 2194 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 6773 89
imp 2113 10565
imp 10566 89
imp 10567 89
imp 2101 10568
imp 10569 89
imp 10570 89
imp 6487 10571
imp 10572 89
imp 10573 89
imp 1964 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 2305 10580
imp 10581 89
imp 10582 89
imp 2288 10583
imp 10584 89
imp 10585 89
imp 10286 10586
imp 10587 89
imp 10588 89
imp 2287 10589
imp 10590 89
imp 10591 89
imp 2280 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10564 10609
imp 10531 10610
imp 10412 10611
imp 10391 10612
imp 10328 10613
imp 1539 10614
imp 1524 10615
imp 1504 10616
imp 1499 10617
imp 10259 10618
imp 10190 10619
all 10620
all 10621
all 10622
= 1252 1375
imp 10624 89
all 10625
imp 10626 89
= 169 6625
imp 10628 89
all 10629
imp 10630 89
+ 6630 17
= 1590 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
= 7 6640
imp 10640 89
all 10641
imp 10642 89
+ 6645 5
= 1418 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 10643 10649
imp 10650 89
imp 10651 89
imp 10639 10652
imp 10653 89
imp 10654 89
imp 5519 10655
imp 10656 89
imp 10657 89
imp 5504 10658
imp 10659 89
= 240 1723
imp 10661 89
all 10662
imp 10663 89
+ 1728 112
= 1555 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
imp 10672 89
imp 6993 10673
imp 10674 89
imp 10675 89
imp 5560 10676
imp 10677 89
imp 10678 89
imp 5545 10679
imp 10680 89
imp 10681 89
imp 1554 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 7085 89
imp 6993 10688
imp 10689 89
imp 10690 89
imp 5583 10691
imp 10692 89
imp 10693 89
imp 5545 10694
imp 10695 89
imp 10696 89
imp 1554 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 1683
imp 10703 89
imp 10704 89
imp 10687 10705
imp 10706 89
imp 10707 89
imp 1550 10708
imp 10709 89
imp 10710 89
imp 1546 10711
imp 10712 89
imp 10713 89
all 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
= 1753 1557
imp 10730 89
all 10731
imp 10732 89
+ 1563 666
= 1562 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 10741 10287
imp 10742 89
imp 10743 89
imp 5645 10744
imp 10745 89
imp 10746 89
imp 5633 10747
imp 10748 89
imp 10749 89
imp 1719 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 1587 89
imp 2113 10756
imp 10757 89
imp 10758 89
imp 5668 10759
imp 10760 89
imp 10761 89
imp 5633 10762
imp 10763 89
imp 10764 89
imp 1719 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10755 10771
imp 10772 89
imp 10773 89
imp 1715 10774
imp 10775 89
imp 10776 89
imp 1052 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
imp 1888 10771
imp 10793 89
imp 10794 89
imp 1875 10795
imp 10796 89
imp 10797 89
imp 1052 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
= 962 4839
imp 10814 89
all 10815
imp 10816 89
+ 4844 519
= 4669 10818
imp 10819 89
all 10820
imp 10821 89
imp 10822 89
imp 10817 10823
imp 10824 89
= 706 5547
imp 10826 89
all 10827
imp 10828 89
+ 5552 127
= 1968 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10829 10835
imp 10836 89
imp 10837 89
imp 10825 10838
imp 10839 89
imp 10840 89
imp 5749 10841
imp 10842 89
imp 10843 89
imp 5737 10844
imp 10845 89
imp 10846 89
imp 1964 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
= 169 4839
imp 10853 89
all 10854
imp 10855 89
+ 4844 17
= 4669 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10856 10862
imp 10863 89
= 1377 5547
imp 10865 89
all 10866
imp 10867 89
+ 5552 1375
= 1968 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
imp 10876 89
imp 10864 10877
imp 10878 89
imp 10879 89
imp 5784 10880
imp 10881 89
imp 10882 89
imp 5772 10883
imp 10884 89
imp 10885 89
imp 1964 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 2076 10892
imp 10893 89
imp 10894 89
imp 2059 10895
imp 10896 89
imp 10897 89
imp 10852 10898
imp 10899 89
imp 10900 89
imp 1960 10901
imp 10902 89
imp 10903 89
imp 1953 10904
imp 10905 89
imp 10906 89
imp 1935 10907
imp 10908 89
imp 10909 89
imp 1930 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
= 287 1738
imp 10941 89
all 10942
imp 10943 89
+ 1743 0
= 1572 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10944 10950
imp 10951 89
imp 10952 89
imp 7949 10953
imp 10954 89
imp 10955 89
imp 5871 10956
imp 10957 89
imp 10958 89
imp 5856 10959
imp 10960 89
imp 10961 89
imp 1276 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 2261
imp 10968 89
imp 10969 89
imp 1143 10970
imp 10971 89
imp 10972 89
imp 2194 10973
imp 10974 89
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10340 89
imp 8177 10986
imp 10987 89
imp 10988 89
imp 5924 10989
imp 10990 89
imp 10991 89
imp 5912 10992
imp 10993 89
imp 10994 89
imp 1554 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 2305 11001
imp 11002 89
imp 11003 89
imp 2288 11004
imp 11005 89
imp 11006 89
imp 10687 11007
imp 11008 89
imp 11009 89
imp 2287 11010
imp 11011 89
imp 11012 89
imp 2280 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 10985 11030
imp 10940 11031
imp 10813 11032
imp 10792 11033
imp 10729 11034
imp 1539 11035
imp 1524 11036
imp 1504 11037
imp 1499 11038
imp 10660 11039
imp 10627 11040
all 11041
all 11042
all 11043
all 11044
spec 11045 127 2807
spec 10623 112 11046
spec 10186 17 11047
spec 9758 5 11048
spec 9264 1 11049
mp 1256 11050 2807
mp 1488 11051 2807
mp 2409 8783 11052
intro 11053
intro 11054
intro 11055
gen 11056
gen 11057
gen 11058
gen 11059
gen 11060
mp 8399 8404 11061
intro 11062
mp 8402 8403 11063
intro 11064
mp 8380 8381 11065
intro 11066
mp 7789 7790 11067
intro 11068
mp 7160 7161 11069
intro 11070
mp 6572 6573 11071
intro 11072
mp 6002 6003 11073
intro 11074
mp 5459 5460 11075
intro 11076
mp 4971 4972 11077
intro 11078
mp 4569 4570 11079
intro 11080
mp 4213 4219 11081
intro 11082
intro 11083
mp 2519 2807 2807
intro 11085
intro 11086
mp 2521 2807 11087
intro 11088
dne 11089
mp 2519 11084 11090
intro 11091
intro 8404
intro 11093
mp 2521 2807 11094
intro 11095
dne 11096
mp 1417 11092 11097
intro 11098
mp 2522 11099 2807
mp 4165 2807 11100
intro 11101
gen 11102
mp 2524 2807 11103
intro 11104
dne 11105
mp 4086 2807 11106
intro 11107
gen 11108
mp 2527 2807 11109
intro 11110
dne 11111
mp 4007 2807 11112
intro 11113
gen 11114
mp 2530 2807 11115
intro 11116
dne 11117
mp 3928 2807 11118
intro 11119
gen 11120
mp 2533 2807 11121
intro 11122
dne 11123
mp 3849 2807 11124
intro 11125
gen 11126
mp 2536 2807 11127
intro 11128
dne 11129
mp 3770 2807 11130
intro 11131
gen 11132
mp 2539 2807 11133
intro 11134
dne 11135
mp 3691 2807 11136
intro 11137
gen 11138
mp 2542 2807 11139
intro 11140
dne 11141
mp 3612 2807 11142
intro 11143
gen 11144
mp 2545 2807 11145
intro 11146
dne 11147
mp 3533 2807 11148
intro 11149
gen 11150
mp 2548 2807 11151
intro 11152
dne 11153
intro 11154
gen 11155
gen 11156
gen 11157
mp 2654 3456 11158
intro 11159
mp 465 2807 2807
intro 11161
intro 11162
mp 482 2807 11163
intro 11164
dne 11165
intro 11166
gen 11167
gen 11168
gen 11169
gen 11170
mp 2559 11160 11171
intro 11172
imp 2604 2520
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 3501 2520
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
all 11229
imp 11230 89
imp 3580 2520
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 3659 2520
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 3738 2520
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
imp 3817 2520
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 3896 2520
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 3975 2520
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
imp 4054 2520
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 4237 4532
imp 1256 11435
all 11436
all 11437
all 11438
all 11439
all 11440
imp 11441 89
imp 4228 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
spec 11432 833 2807
imp 4601 4937
imp 1256 11470
all 11471
all 11472
all 11473
all 11474
all 11475
imp 11476 89
imp 4584 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
spec 11466 666 2807
imp 5023 5428
imp 1256 11502
all 11503
all 11504
all 11505
all 11506
all 11507
imp 11508 89
imp 4996 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
spec 11498 659 2807
imp 5524 5974
imp 1256 11531
all 11532
all 11533
all 11534
all 11535
all 11536
imp 11537 89
imp 5489 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
spec 11527 519 2807
imp 6090 6547
imp 1256 11557
all 11558
all 11559
all 11560
all 11561
all 11562
imp 11563 89
imp 6045 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
spec 11553 127 2807
imp 6661 7138
imp 1256 11580
all 11581
all 11582
all 11583
all 11584
all 11585
imp 11586 89
imp 6611 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
spec 11576 112 2807
imp 7253 7770
imp 1256 11600
all 11601
all 11602
all 11603
all 11604
all 11605
imp 11606 89
imp 7201 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
spec 11596 17 2807
imp 7916 8364
imp 1256 11617
all 11618
all 11619
all 11620
all 11621
all 11622
imp 11623 89
imp 7853 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
spec 11613 5 2807
spec 11627 1 2807
= 8419 1555
imp 11632 89
all 11633
imp 11634 89
imp 9262 89
imp 11635 11636
imp 11637 89
imp 8838 11638
imp 2669 11639
+ 17 659
s 11641
+ 11642 1
= 11643 1562
imp 11644 89
all 11645
imp 11646 89
imp 9755 89
imp 11647 11648
imp 11649 89
imp 9333 11650
imp 2819 11651
all 11652
+ 17 666
s 11654
+ 11655 1
= 11656 1987
imp 11657 89
all 11658
imp 11659 89
imp 10182 89
imp 11660 11661
imp 11662 89
imp 9827 11663
imp 1922 11664
all 11665
all 11666
= 1491 1994
imp 11668 89
all 11669
imp 11670 89
imp 10618 89
imp 11671 11672
imp 11673 89
imp 10259 11674
imp 10190 11675
all 11676
all 11677
all 11678
= 1491 1968
imp 11680 89
all 11681
imp 11682 89
imp 11039 89
imp 11683 11684
imp 11685 89
imp 10660 11686
imp 10627 11687
all 11688
all 11689
all 11690
all 11691
spec 11692 127 2807
spec 11679 112 11693
spec 11667 17 11694
spec 11653 5 11695
spec 11640 1 11696
mp 1256 11697 2807
mp 1488 11698 2807
mp 2409 2807 2807
intro 11700
intro 11701
mp 2411 11699 11702
intro 11703
dne 11704
intro 11705
intro 11706
gen 11707
gen 11708
gen 11709
gen 11710
gen 11711
mp 2519 8404 11712
intro 11713
mp 2522 11631 11714
intro 11715
mp 11629 11630 11716
intro 11717
mp 11615 11616 11718
intro 11719
mp 11598 11599 11720
intro 11721
mp 11578 11579 11722
intro 11723
mp 11555 11556 11724
intro 11725
mp 11529 11530 11726
intro 11727
mp 11500 11501 11728
intro 11729
mp 11468 11469 11730
intro 11731
intro 11732
mp 2419 2807 2807
intro 11734
intro 11735
mp 2421 2807 11736
intro 11737
dne 11738
mp 2419 11733 11739
intro 11740
mp 2421 2807 11094
intro 11742
dne 11743
mp 1417 11741 11744
intro 11745
mp 2422 11746 2807
mp 11434 2807 11747
intro 11748
gen 11749
mp 2424 2807 11750
intro 11751
dne 11752
mp 11405 2807 11753
intro 11754
gen 11755
mp 2427 2807 11756
intro 11757
dne 11758
mp 11376 2807 11759
intro 11760
gen 11761
mp 2430 2807 11762
intro 11763
dne 11764
mp 11347 2807 11765
intro 11766
gen 11767
mp 2433 2807 11768
intro 11769
dne 11770
mp 11318 2807 11771
intro 11772
gen 11773
mp 2436 2807 11774
intro 11775
dne 11776
mp 11289 2807 11777
intro 11778
gen 11779
mp 2439 2807 11780
intro 11781
dne 11782
mp 11260 2807 11783
intro 11784
gen 11785
mp 2442 2807 11786
intro 11787
dne 11788
mp 11231 2807 11789
intro 11790
gen 11791
mp 2445 2807 11792
intro 11793
dne 11794
mp 11202 2807 11795
intro 11796
gen 11797
mp 2448 2807 11798
intro 11799
dne 11800
intro 11801
gen 11802
gen 11803
gen 11804
gen 11805
mp 2554 11173 11806
intro 11807
imp 2604 2476
imp 11809 89
imp 11810 89
all 11811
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
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
= 1491 1562
imp 11838 89
all 11839
imp 11840 89
imp 11841 2410
imp 11842 89
imp 1488 11843
imp 1256 11844
all 11845
all 11846
all 11847
all 11848
all 11849
imp 11850 89
imp 3501 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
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
= 1491 1987
imp 11881 89
all 11882
imp 11883 89
imp 11884 2410
imp 11885 89
imp 1488 11886
imp 1256 11887
all 11888
all 11889
all 11890
all 11891
all 11892
imp 11893 89
imp 3580 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11671 2410
imp 11924 89
imp 1488 11925
imp 1256 11926
all 11927
all 11928
all 11929
all 11930
all 11931
imp 11932 89
imp 3659 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11683 2410
imp 11963 89
imp 1488 11964
imp 1256 11965
all 11966
all 11967
all 11968
all 11969
all 11970
imp 11971 89
imp 3738 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
= 1491 1975
imp 12002 89
all 12003
imp 12004 89
imp 12005 2410
imp 12006 89
imp 1488 12007
imp 1256 12008
all 12009
all 12010
all 12011
all 12012
all 12013
imp 12014 89
imp 3817 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
all 12027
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
imp 12041 89
all 12042
imp 12043 89
= 1491 4669
imp 12045 89
all 12046
imp 12047 89
imp 12048 2410
imp 12049 89
imp 1488 12050
imp 1256 12051
all 12052
all 12053
all 12054
all 12055
all 12056
imp 12057 89
imp 3896 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
= 1491 4445
imp 12088 89
all 12089
imp 12090 89
imp 12091 2410
imp 12092 89
imp 1488 12093
imp 1256 12094
all 12095
all 12096
all 12097
all 12098
all 12099
imp 12100 89
imp 3975 12101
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
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
= 1491 4298
imp 12131 89
all 12132
imp 12133 89
imp 12134 2410
imp 12135 89
imp 1488 12136
imp 1256 12137
all 12138
all 12139
all 12140
all 12141
all 12142
imp 12143 89
imp 4054 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12091 4533
imp 12174 89
imp 4237 12175
imp 1256 12176
all 12177
all 12178
all 12179
all 12180
all 12181
imp 12182 89
imp 4228 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
spec 12171 833 2807
imp 12048 4938
imp 12211 89
imp 4601 12212
imp 1256 12213
all 12214
all 12215
all 12216
all 12217
all 12218
imp 12219 89
imp 4584 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
spec 12207 666 2807
imp 12005 5429
imp 12245 89
imp 5023 12246
imp 1256 12247
all 12248
all 12249
all 12250
all 12251
all 12252
imp 12253 89
imp 4996 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
spec 12241 659 2807
imp 11683 5975
imp 12276 89
imp 5524 12277
imp 1256 12278
all 12279
all 12280
all 12281
all 12282
all 12283
imp 12284 89
imp 5489 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
spec 12272 519 2807
imp 11671 6548
imp 12304 89
imp 6090 12305
imp 1256 12306
all 12307
all 12308
all 12309
all 12310
all 12311
imp 12312 89
imp 6045 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
imp 12324 89
all 12325
imp 12326 89
spec 12300 127 2807
imp 11884 7139
imp 12329 89
imp 6661 12330
imp 1256 12331
all 12332
all 12333
all 12334
all 12335
all 12336
imp 12337 89
imp 6611 12338
imp 12339 89
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
spec 12325 112 2807
imp 11841 7771
imp 12351 89
imp 7253 12352
imp 1256 12353
all 12354
all 12355
all 12356
all 12357
all 12358
imp 12359 89
imp 7201 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
spec 12347 17 2807
imp 2466 8365
imp 12370 89
imp 7916 12371
imp 1256 12372
all 12373
all 12374
all 12375
all 12376
all 12377
imp 12378 89
imp 7853 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
spec 12366 5 2807
spec 12382 1 2807
+ 1555 1
= 12387 1492
imp 12388 89
all 12389
imp 12390 89
= 8419 1562
imp 12392 89
all 12393
imp 12394 89
+ 1562 1
= 12396 5
imp 12397 89
all 12398
imp 12399 89
= 8419 5
imp 12401 89
all 12402
imp 12403 89
imp 12400 12404
imp 12395 12405
+ 127 659
s 12407
+ 12408 1
= 12409 17
imp 12410 89
all 12411
imp 12412 89
= 12409 5
imp 12414 89
all 12415
imp 12416 89
imp 108 12417
imp 12413 12418
all 12419
+ 5 112
s 12421
spec 125 12422 2807
spec 12420 1492 12423
spec 12406 1572 12424
imp 12395 11636
imp 12426 89
imp 8838 12427
imp 2669 12428
= 11643 1987
imp 12430 89
all 12431
imp 12432 89
imp 12433 11648
imp 12434 89
imp 9333 12435
imp 2819 12436
all 12437
= 11656 1994
imp 12439 89
all 12440
imp 12441 89
imp 12442 11661
imp 12443 89
imp 9827 12444
imp 1922 12445
all 12446
all 12447
imp 11683 11672
imp 12449 89
imp 10259 12450
imp 10190 12451
all 12452
all 12453
all 12454
imp 12005 11684
imp 12456 89
imp 10660 12457
imp 10627 12458
all 12459
all 12460
all 12461
all 12462
spec 12463 127 2807
spec 12455 112 12464
spec 12448 17 12465
spec 12438 5 12466
spec 12429 1 12467
mp 1256 12468 2807
mp 1488 12469 2807
mp 2466 2807 2807
intro 12471
intro 12472
mp 2467 12470 12473
intro 12474
dne 12475
mp 2466 12425 12476
mp 12391 12477 2807
mp 1496 2807 12478
mp 2467 12470 11702
intro 12480
dne 12481
mp 2409 12479 12482
intro 12483
intro 12484
intro 12485
gen 12486
gen 12487
gen 12488
gen 12489
gen 12490
mp 2419 8404 12491
intro 12492
mp 2422 12386 12493
intro 12494
mp 12384 12385 12495
intro 12496
mp 12368 12369 12497
intro 12498
mp 12349 12350 12499
intro 12500
mp 12327 12328 12501
intro 12502
mp 12302 12303 12503
intro 12504
mp 12274 12275 12505
intro 12506
mp 12243 12244 12507
intro 12508
mp 12209 12210 12509
intro 12510
intro 12511
mp 2475 2807 2807
intro 12513
intro 12514
mp 2477 2807 12515
intro 12516
dne 12517
mp 2475 12512 12518
intro 12519
mp 2477 2807 11094
intro 12521
dne 12522
mp 1417 12520 12523
intro 12524
mp 2478 12525 2807
mp 12173 2807 12526
intro 12527
gen 12528
mp 2480 2807 12529
intro 12530
dne 12531
mp 12130 2807 12532
intro 12533
gen 12534
mp 2483 2807 12535
intro 12536
dne 12537
mp 12087 2807 12538
intro 12539
gen 12540
mp 2486 2807 12541
intro 12542
dne 12543
mp 12044 2807 12544
intro 12545
gen 12546
mp 2489 2807 12547
intro 12548
dne 12549
mp 12001 2807 12550
intro 12551
gen 12552
mp 2492 2807 12553
intro 12554
dne 12555
mp 11962 2807 12556
intro 12557
gen 12558
mp 2495 2807 12559
intro 12560
dne 12561
mp 11923 2807 12562
intro 12563
gen 12564
mp 2498 2807 12565
intro 12566
dne 12567
mp 11880 2807 12568
intro 12569
gen 12570
mp 2501 2807 12571
intro 12572
dne 12573
mp 11837 2807 12574
intro 12575
gen 12576
mp 2504 2807 12577
intro 12578
dne 12579
intro 12580
intro 12581
gen 12582
gen 12583
gen 12584
gen 12585
gen 12586
mp 2512 11808 12587
intro 12588
= 240 519
imp 12590 89
all 12591
imp 12592 89
= 706 659
imp 12594 89
all 12595
imp 12596 89
= 962 666
imp 12598 89
all 12599
imp 12600 89
= 1244 833
imp 12602 89
all 12603
imp 12604 89
= 1753 866
imp 12606 89
all 12607
imp 12608 89
= 1589 1391
imp 12610 89
all 12611
imp 12612 89
= 1721 1375
imp 12614 89
all 12615
imp 12616 89
= 1393 1357
imp 12618 89
all 12619
imp 12620 89
= 1377 1418
imp 12622 89
all 12623
imp 12624 89
+ 1391 0
add0 1391
law 12627
+ 1375 0
s 12629
+ 12630 1
= 12631 1418
imp 12632 89
all 12633
imp 12634 89
= 1375 0
= 866 0
imp 12637 89
imp 12636 12638
imp 12639 89
imp 12640 89
= 1375 51
= 866 1392
imp 12643 89
imp 12642 12644
imp 12645 89
imp 12646 89
= 1418 1116
= 1357 1094
imp 186 12649
= 1357 1098
imp 204 12651
imp 12652 89
imp 12650 12653
imp 12654 89
= 1375 5
imp 12656 89
imp 12655 12657
imp 12658 89
imp 12659 89
imp 12648 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
= 1418 1144
= 1375 1
imp 12671 89
imp 12655 12672
imp 12673 89
imp 12674 89
imp 12670 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
= 1597 1549
= 7 666
imp 12686 89
all 12687
imp 12688 89
= 3693 6017
imp 12690 89
all 12691
imp 12692 89
+ 6022 1572
= 1375 12694
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 12693 12699
imp 12700 89
= 240 1343
imp 12702 89
all 12703
imp 12704 89
+ 1348 112
= 866 12706
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
imp 12705 12711
imp 12712 89
imp 12713 89
imp 12701 12714
imp 12715 89
imp 12716 89
imp 1834 12717
imp 12718 89
imp 12719 89
imp 4984 12720
imp 12721 89
imp 12722 89
imp 12689 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
= 962 1770
imp 12729 89
all 12730
imp 12731 89
+ 1775 519
= 1418 12733
imp 12734 89
all 12735
imp 12736 89
imp 12737 89
imp 12732 12738
imp 12739 89
= 169 1343
imp 12741 89
all 12742
imp 12743 89
+ 1348 17
= 866 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 12744 12750
imp 12751 89
imp 12752 89
imp 12701 12753
imp 12754 89
imp 12755 89
imp 12740 12756
imp 12757 89
imp 12758 89
imp 4984 12759
imp 12760 89
imp 12761 89
imp 12689 12762
imp 12763 89
imp 12764 89
all 12765
imp 12766 89
= 1425 1094
imp 186 12768
= 1425 1098
imp 204 12770
imp 12771 89
imp 12769 12772
imp 12773 89
imp 12774 89
imp 12767 12775
imp 12776 89
imp 12777 89
imp 12728 12778
imp 12779 89
imp 12780 89
imp 12685 12781
imp 12782 89
imp 12783 89
imp 1546 12784
imp 12785 89
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
= 1590 1714
= 7 659
imp 12804 89
all 12805
imp 12806 89
= 706 2232
imp 12808 89
all 12809
imp 12810 89
+ 2237 127
= 1357 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12811 12817
imp 12818 89
= 3614 6575
imp 12820 89
all 12821
imp 12822 89
+ 6580 1597
= 1391 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12823 12829
imp 12830 89
= 169 6590
imp 12832 89
all 12833
imp 12834 89
+ 6595 17
= 833 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12835 12841
imp 12842 89
imp 12843 89
imp 12831 12844
imp 12845 89
imp 12846 89
imp 12819 12847
imp 12848 89
imp 12849 89
imp 5472 12850
imp 12851 89
imp 12852 89
imp 12807 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
= 962 2232
imp 12859 89
all 12860
imp 12861 89
+ 2237 519
= 1357 12863
imp 12864 89
all 12865
imp 12866 89
imp 12867 89
imp 12862 12868
imp 12869 89
= 169 6575
imp 12871 89
all 12872
imp 12873 89
+ 6580 17
= 1391 12875
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
imp 12874 12880
imp 12881 89
= 3535 6590
imp 12883 89
all 12884
imp 12885 89
+ 6595 1590
= 833 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12886 12892
imp 12893 89
imp 12894 89
imp 12882 12895
imp 12896 89
imp 12897 89
imp 12870 12898
imp 12899 89
imp 12900 89
imp 5472 12901
imp 12902 89
imp 12903 89
imp 12807 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 12858 12910
imp 12911 89
imp 12912 89
imp 12803 12913
imp 12914 89
imp 12915 89
imp 1052 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
= 1590 1874
= 1425 282
imp 1879 12933
= 1425 1883
imp 97 12935
imp 12936 89
imp 12934 12937
imp 12938 89
imp 12939 12910
imp 12940 89
imp 12941 89
imp 12932 12942
imp 12943 89
imp 12944 89
imp 1052 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
= 1562 1934
= 1555 1941
imp 1939 12962
= 1555 1948
imp 1947 12964
imp 12965 89
imp 12963 12966
imp 12967 89
+ 1116 1
= 12969 1723
imp 12970 89
all 12971
imp 12972 89
+ 1728 51
= 1555 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12973 12979
imp 12980 89
= 4088 1738
imp 12982 89
all 12983
imp 12984 89
+ 1743 1994
= 1572 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12985 12991
imp 12992 89
= 962 1755
imp 12994 89
all 12995
imp 12996 89
+ 1760 519
= 1590 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12997 13003
imp 13004 89
= 706 1770
imp 13006 89
all 13007
imp 13008 89
+ 1775 127
= 1418 13010
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
imp 13009 13015
imp 13016 89
imp 13017 89
imp 13005 13018
imp 13019 89
imp 13020 89
imp 12993 13021
imp 13022 89
imp 13023 89
imp 12981 13024
imp 13025 89
imp 13026 89
imp 1554 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
= 287 1723
imp 13033 89
all 13034
imp 13035 89
+ 1728 0
= 1555 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 13036 13042
imp 13043 89
= 3930 1770
imp 13045 89
all 13046
imp 13047 89
+ 1775 1562
= 1418 13049
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 13048 13054
imp 13055 89
imp 13056 89
imp 1822 13057
imp 13058 89
imp 13059 89
imp 8901 13060
imp 13061 89
imp 13062 89
imp 13044 13063
imp 13064 89
imp 13065 89
imp 1554 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 2076 13072
imp 13073 89
imp 13074 89
imp 2059 13075
imp 13076 89
imp 13077 89
imp 13032 13078
imp 13079 89
imp 13080 89
imp 1960 13081
imp 13082 89
imp 13083 89
imp 12968 13084
imp 13085 89
imp 13086 89
imp 12961 13087
imp 13088 89
imp 13089 89
imp 1930 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
= 1425 2193
= 1418 1094
imp 186 13122
= 1418 1098
imp 204 13124
imp 13125 89
imp 13123 13126
imp 13127 89
= 7 519
imp 13129 89
all 13130
imp 13131 89
= 706 6017
imp 13133 89
all 13134
imp 13135 89
+ 6022 127
= 1375 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
= 3535 1343
imp 13145 89
all 13146
imp 13147 89
+ 1348 1590
= 866 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
= 287 1361
imp 13157 89
all 13158
imp 13159 89
+ 1366 0
= 666 13161
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 13160 13166
imp 13167 89
imp 13168 89
imp 13156 13169
imp 13170 89
imp 13171 89
imp 13144 13172
imp 13173 89
imp 13174 89
imp 6015 13175
imp 13176 89
imp 13177 89
imp 13132 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
= 1357 1
imp 13184 89
imp 13183 13185
imp 13186 89
imp 13187 89
imp 13128 13188
imp 13189 89
imp 13190 89
imp 13121 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
= 1597 1181
= 1590 1026
imp 904 13205
= 1590 1034
imp 1032 13207
imp 13208 89
imp 13206 13209
imp 13210 89
= 12969 1755
imp 13212 89
all 13213
imp 13214 89
+ 1760 51
= 1590 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 13215 13221
imp 13222 89
= 3772 1770
imp 13224 89
all 13225
imp 13226 89
+ 1775 1492
= 1418 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13227 13233
imp 13234 89
= 169 6017
imp 13236 89
all 13237
imp 13238 89
+ 6022 17
= 1375 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13239 13245
imp 13246 89
= 3614 1343
imp 13248 89
all 13249
imp 13250 89
+ 1348 1597
= 866 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13251 13257
imp 13258 89
imp 13259 89
imp 13247 13260
imp 13261 89
imp 13262 89
imp 13235 13263
imp 13264 89
imp 13265 89
imp 13223 13266
imp 13267 89
imp 13268 89
imp 12689 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 2305 13275
imp 13276 89
imp 13277 89
imp 2288 13278
imp 13279 89
imp 13280 89
imp 12728 13281
imp 13282 89
imp 13283 89
imp 13211 13284
imp 13285 89
imp 13286 89
imp 13204 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13203 13304
imp 13120 13305
imp 12960 13306
imp 12931 13307
imp 12802 13308
imp 12684 13309
imp 12669 13310
imp 12647 13311
imp 12641 13312
imp 13313 89
imp 12635 13314
= 25 17
imp 13316 89
all 13317
imp 13318 89
* 168 866
s 13320
= 287 13321
imp 13322 89
all 13323
imp 13324 89
* 1 13321
+ 13326 0
= 1391 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13325 13332
imp 13333 89
= 1986 828
imp 13335 89
all 13336
imp 13337 89
+ 834 1418
= 833 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13338 13344
imp 13345 89
= 1359 532
imp 13347 89
all 13348
imp 13349 89
* 1 532
+ 13351 1357
= 659 13352
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 13350 13357
imp 13358 89
imp 13359 489
imp 13360 89
imp 13361 89
imp 13346 13362
imp 13363 89
imp 13364 89
imp 13334 13365
imp 13366 89
+ 1357 0
s 13368
+ 13369 1
= 13370 1425
imp 13371 89
all 13372
imp 13373 89
= 1357 0
imp 13375 192
imp 13376 89
imp 13377 89
= 1357 51
= 1 1376
imp 13380 89
imp 13379 13381
imp 13382 89
imp 13383 89
= 1425 1116
imp 13128 1007
imp 13386 89
imp 13387 89
imp 13385 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
= 1425 1144
imp 13128 1527
imp 13399 89
imp 13400 89
imp 13398 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
= 1572 1549
= 7 833
imp 13412 89
all 13413
imp 13414 89
= 3772 2232
imp 13416 89
all 13417
imp 13418 89
+ 2237 1492
= 1357 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 89
imp 13419 13425
imp 13426 89
= 240 6575
imp 13428 89
all 13429
imp 13430 89
+ 6580 112
= 1391 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
imp 13439 89
imp 13427 13440
imp 13441 89
imp 13442 89
imp 2230 13443
imp 13444 89
imp 13445 89
imp 4582 13446
imp 13447 89
imp 13448 89
imp 13415 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
= 962 1608
imp 13455 89
all 13456
imp 13457 89
+ 1613 519
= 1425 13459
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 13458 13464
imp 13465 89
imp 12882 89
imp 13427 13467
imp 13468 89
imp 13469 89
imp 13466 13470
imp 13471 89
imp 13472 89
imp 4582 13473
imp 13474 89
imp 13475 89
imp 13415 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 1683
imp 13482 89
imp 13483 89
imp 13454 13484
imp 13485 89
imp 13486 89
imp 13411 13487
imp 13488 89
imp 13489 89
imp 1546 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
= 1597 1714
imp 13017 12756
imp 13510 89
imp 13511 89
imp 4984 13512
imp 13513 89
imp 13514 89
imp 12689 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
= 1244 1343
imp 13521 89
all 13522
imp 13523 89
+ 1348 659
= 866 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13524 13530
imp 13531 89
imp 13532 89
imp 13247 13533
imp 13534 89
imp 13535 89
imp 12740 13536
imp 13537 89
imp 13538 89
imp 4984 13539
imp 13540 89
imp 13541 89
imp 12689 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
imp 13520 13548
imp 13549 89
imp 13550 89
imp 13509 13551
imp 13552 89
imp 13553 89
imp 1052 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
= 1597 1874
= 1590 282
imp 1879 13571
= 1590 1883
imp 97 13573
imp 13574 89
imp 13572 13575
imp 13576 89
imp 13577 13548
imp 13578 89
imp 13579 89
imp 13570 13580
imp 13581 89
imp 13582 89
imp 1052 13583
imp 13584 89
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
= 1987 1934
= 1562 1941
imp 1939 13600
= 1562 1948
imp 1947 13602
imp 13603 89
imp 13601 13604
imp 13605 89
= 12969 1557
imp 13607 89
all 13608
imp 13609 89
+ 1563 51
= 1562 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 13610 13616
imp 13617 89
s 1968
+ 13619 1
= 13620 1574
imp 13621 89
all 13622
imp 13623 89
+ 1579 1968
= 1492 13625
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13624 13630
imp 13631 89
= 962 1592
imp 13633 89
all 13634
imp 13635 89
+ 1598 519
= 1597 13637
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 13636 13642
imp 13643 89
= 706 1608
imp 13645 89
all 13646
imp 13647 89
+ 1613 127
= 1425 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13648 13654
imp 13655 89
imp 13656 89
imp 13644 13657
imp 13658 89
imp 13659 89
imp 13632 13660
imp 13661 89
imp 13662 89
imp 13618 13663
imp 13664 89
imp 13665 89
imp 8877 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
= 287 1557
imp 13672 89
all 13673
imp 13674 89
+ 1563 0
= 1562 13676
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 13675 13681
imp 13682 89
= 1377 1608
imp 13684 89
all 13685
imp 13686 89
+ 1613 1375
= 1425 13688
imp 13689 89
all 13690
imp 13691 89
imp 13692 89
imp 13687 13693
imp 13694 89
imp 13695 89
imp 2343 13696
imp 13697 89
imp 13698 89
imp 2331 13699
imp 13700 89
imp 13701 89
imp 13683 13702
imp 13703 89
imp 13704 89
imp 8877 13705
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 2076 13711
imp 13712 89
imp 13713 89
imp 2059 13714
imp 13715 89
imp 13716 89
imp 13671 13717
imp 13718 89
imp 13719 89
imp 1960 13720
imp 13721 89
imp 13722 89
imp 13606 13723
imp 13724 89
imp 13725 89
imp 13599 13726
imp 13727 89
imp 13728 89
imp 1930 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
= 1590 2193
= 287 6590
imp 13761 89
all 13762
imp 13763 89
+ 6595 0
= 833 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13764 13770
imp 13771 89
imp 13772 89
imp 12831 13773
imp 13774 89
imp 13775 89
imp 12819 13776
imp 13777 89
imp 13778 89
imp 5472 13779
imp 13780 89
imp 13781 89
imp 12807 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 2261
imp 13788 89
imp 13789 89
imp 12774 13790
imp 13791 89
imp 13792 89
imp 13760 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
= 1572 1181
= 1597 1026
imp 904 13807
= 1597 1034
imp 1032 13809
imp 13810 89
imp 13808 13811
imp 13812 89
= 12969 1592
imp 13814 89
all 13815
imp 13816 89
+ 1598 51
= 1597 13818
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 13817 13823
imp 13824 89
= 3851 1608
imp 13826 89
all 13827
imp 13828 89
+ 1613 1555
= 1425 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13829 13835
imp 13836 89
= 169 2232
imp 13838 89
all 13839
imp 13840 89
+ 2237 17
= 1357 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13841 13847
imp 13848 89
= 1753 6575
imp 13850 89
all 13851
imp 13852 89
+ 6580 666
= 1391 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13853 13859
imp 13860 89
imp 13861 89
imp 13849 13862
imp 13863 89
imp 13864 89
imp 13837 13865
imp 13866 89
imp 13867 89
imp 13825 13868
imp 13869 89
imp 13870 89
imp 13415 13871
imp 13872 89
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 2305 13877
imp 13878 89
imp 13879 89
imp 2288 13880
imp 13881 89
imp 13882 89
imp 13454 13883
imp 13884 89
imp 13885 89
imp 13813 13886
imp 13887 89
imp 13888 89
imp 13806 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
all 13901
imp 13902 89
imp 13903 89
all 13904
imp 13905 89
imp 13805 13906
imp 13759 13907
imp 13598 13908
imp 13569 13909
imp 13508 13910
imp 13410 13911
imp 13397 13912
imp 13384 13913
imp 13378 13914
imp 13915 89
imp 13374 13916
imp 13917 89
imp 13367 13918
imp 13319 13919
= 113 112
imp 13921 89
all 13922
imp 13923 89
* 239 1391
s 13925
= 287 13926
imp 13927 89
all 13928
imp 13929 89
* 1 13926
+ 13931 0
= 1375 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13930 13937
imp 13938 89
* 239 833
s 13940
= 2077 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 1425
= 866 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
* 239 659
s 13955
= 169 13956
imp 13957 89
all 13958
imp 13959 89
* 1 13956
+ 13961 17
= 666 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
imp 768 89
imp 13969 13970
imp 13971 89
imp 13972 89
imp 13954 13973
imp 13974 89
imp 13975 89
imp 13939 13976
imp 13977 89
+ 17 0
s 13979
+ 13980 1
= 13981 1590
imp 13982 89
all 13983
imp 13984 89
= 1418 0
imp 13986 192
imp 13987 89
imp 13988 89
= 1418 51
imp 13990 1501
imp 13991 89
imp 13992 89
= 1590 1116
imp 13994 1515
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
= 1590 1144
imp 14004 1530
imp 14005 89
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
= 1492 1549
= 1589 1770
imp 14015 89
all 14016
imp 14017 89
+ 1775 833
= 1418 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14018 14024
imp 14025 89
= 240 6017
imp 14027 89
all 14028
imp 14029 89
+ 6022 112
= 1375 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
imp 14038 89
imp 14026 14039
imp 14040 89
imp 14041 89
imp 8265 14042
imp 14043 89
imp 14044 89
imp 10952 14045
imp 14046 89
imp 14047 89
imp 1276 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 13247 89
imp 14026 14054
imp 14055 89
imp 14056 89
imp 13005 14057
imp 14058 89
imp 14059 89
imp 10952 14060
imp 14061 89
imp 14062 89
imp 1276 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 1683
imp 14069 89
imp 14070 89
imp 14053 14071
imp 14072 89
imp 14073 89
imp 14014 14074
imp 14075 89
imp 14076 89
imp 1546 14077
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
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
= 1572 1714
= 1753 2232
imp 14097 89
all 14098
imp 14099 89
+ 2237 666
= 1357 14101
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 14100 14106
imp 14107 89
imp 14108 13467
imp 14109 89
imp 14110 89
imp 13656 14111
imp 14112 89
imp 14113 89
imp 4582 14114
imp 14115 89
imp 14116 89
imp 13415 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
= 1244 6575
imp 14123 89
all 14124
imp 14125 89
+ 6580 659
= 1391 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14126 14132
imp 14133 89
imp 14134 89
imp 13849 14135
imp 14136 89
imp 14137 89
imp 13466 14138
imp 14139 89
imp 14140 89
imp 4582 14141
imp 14142 89
imp 14143 89
imp 13415 14144
imp 14145 89
imp 14146 89
all 14147
imp 14148 89
imp 14149 89
imp 14122 14150
imp 14151 89
imp 14152 89
imp 14096 14153
imp 14154 89
imp 14155 89
imp 1052 14156
imp 14157 89
imp 14158 89
all 14159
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
= 1572 1874
imp 1888 14150
imp 14173 89
imp 14174 89
imp 14172 14175
imp 14176 89
imp 14177 89
imp 1052 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
= 1994 1934
= 12969 5858
imp 14195 89
all 14196
imp 14197 89
+ 5863 51
= 1987 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14198 14204
imp 14205 89
s 1975
+ 14207 1
= 14208 1723
imp 14209 89
all 14210
imp 14211 89
+ 1728 1975
= 1555 14213
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 14212 14218
imp 14219 89
= 706 1755
imp 14221 89
all 14222
imp 14223 89
+ 1760 127
= 1590 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14224 14230
imp 14231 89
imp 14232 89
imp 1810 14233
imp 14234 89
imp 14235 89
imp 14220 14236
imp 14237 89
imp 14238 89
imp 14206 14239
imp 14240 89
imp 14241 89
imp 9363 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
= 287 5858
imp 14248 89
all 14249
imp 14250 89
+ 5863 0
= 1987 14252
imp 14253 89
all 14254
imp 14255 89
imp 14256 89
imp 14251 14257
imp 14258 89
= 1377 1755
imp 14260 89
all 14261
imp 14262 89
+ 1760 1375
= 1590 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14263 14269
imp 14270 89
imp 14271 89
imp 7415 14272
imp 14273 89
imp 14274 89
imp 1736 14275
imp 14276 89
imp 14277 89
imp 14259 14278
imp 14279 89
imp 14280 89
imp 9363 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 2076 14287
imp 14288 89
imp 14289 89
imp 2059 14290
imp 14291 89
imp 14292 89
imp 14247 14293
imp 14294 89
imp 14295 89
imp 1960 14296
imp 14297 89
imp 14298 89
imp 1953 14299
imp 14300 89
imp 14301 89
imp 14194 14302
imp 14303 89
imp 14304 89
imp 1930 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
= 1597 2193
= 1244 6017
imp 14337 89
all 14338
imp 14339 89
+ 6022 659
= 1375 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14340 14346
imp 14347 89
imp 1356 89
imp 14348 14349
imp 14350 89
imp 14351 89
imp 13017 14352
imp 14353 89
imp 14354 89
imp 4984 14355
imp 14356 89
imp 14357 89
imp 12689 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 2261
imp 14364 89
imp 14365 89
imp 1143 14366
imp 14367 89
imp 14368 89
imp 14336 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
= 1492 1181
= 12969 1738
imp 14383 89
all 14384
imp 14385 89
+ 1743 51
= 1572 14387
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
imp 14386 14392
imp 14393 89
= 3930 1755
imp 14395 89
all 14396
imp 14397 89
+ 1760 1562
= 1590 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
= 1753 6017
imp 14407 89
all 14408
imp 14409 89
+ 6022 666
= 1375 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
imp 14410 14416
imp 14417 89
imp 14418 89
imp 1783 14419
imp 14420 89
imp 14421 89
imp 14406 14422
imp 14423 89
imp 14424 89
imp 14394 14425
imp 14426 89
imp 14427 89
imp 1276 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
imp 2305 14434
imp 14435 89
imp 14436 89
imp 2288 14437
imp 14438 89
imp 14439 89
imp 14053 14440
imp 14441 89
imp 14442 89
imp 2287 14443
imp 14444 89
imp 14445 89
imp 14382 14446
imp 14447 89
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
all 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
all 14461
imp 14462 89
imp 14381 14463
imp 14335 14464
imp 14193 14465
imp 14171 14466
imp 14095 14467
imp 14013 14468
imp 14003 14469
imp 13993 14470
imp 13989 14471
imp 14472 89
imp 13985 14473
imp 14474 89
imp 13978 14475
imp 13924 14476
all 14477
= 128 127
imp 14479 89
all 14480
imp 14481 89
* 705 1375
s 14483
= 287 14484
imp 14485 89
all 14486
imp 14487 89
* 1 14484
+ 14489 0
= 1357 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14488 14495
imp 14496 89
* 705 866
s 14498
= 240 14499
imp 14500 89
all 14501
imp 14502 89
* 1 14499
+ 14504 112
= 1391 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14503 14510
imp 14511 89
* 705 666
s 14513
= 169 14514
imp 14515 89
all 14516
imp 14517 89
* 1 14514
+ 14519 17
= 833 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14518 14525
imp 14526 89
* 705 519
s 14528
= 7 14529
imp 14530 89
all 14531
imp 14532 89
* 1 14529
+ 14534 5
= 659 14535
imp 14536 89
all 14537
imp 14538 89
imp 14539 89
imp 14533 14540
imp 14541 89
imp 14542 89
imp 14527 14543
imp 14544 89
imp 14545 89
imp 14512 14546
imp 14547 89
imp 14548 89
imp 14497 14549
imp 14550 89
= 13981 1597
imp 14552 89
all 14553
imp 14554 89
= 287 1574
imp 14556 89
all 14557
imp 14558 89
+ 1579 0
= 1492 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14559 14565
imp 14566 89
= 1589 1608
imp 14568 89
all 14569
imp 14570 89
+ 1613 833
= 1425 14572
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 14571 14577
imp 14578 89
= 240 2232
imp 14580 89
all 14581
imp 14582 89
+ 2237 112
= 1357 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14583 14589
imp 14590 89
imp 14591 89
imp 14579 14592
imp 14593 89
imp 14594 89
imp 7645 14595
imp 14596 89
imp 14597 89
imp 14567 14598
imp 14599 89
imp 14600 89
imp 1719 14601
imp 14602 89
imp 14603 89
all 14604
imp 14605 89
imp 13849 89
imp 14579 14607
imp 14608 89
imp 14609 89
imp 13644 14610
imp 14611 89
imp 14612 89
imp 14567 14613
imp 14614 89
imp 14615 89
imp 1719 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 1683
imp 14622 89
imp 14623 89
imp 14606 14624
imp 14625 89
imp 14626 89
imp 1550 14627
imp 14628 89
imp 14629 89
imp 1546 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
imp 14647 89
= 1753 1770
imp 14649 89
all 14650
imp 14651 89
+ 1775 666
= 1418 14653
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 14652 14658
imp 14659 89
imp 14660 14054
imp 14661 89
imp 14662 89
imp 14232 14663
imp 14664 89
imp 14665 89
imp 10952 14666
imp 14667 89
imp 14668 89
imp 1276 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14348 89
imp 1783 14675
imp 14676 89
imp 14677 89
imp 13005 14678
imp 14679 89
imp 14680 89
imp 10952 14681
imp 14682 89
imp 14683 89
imp 1276 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
imp 14674 14690
imp 14691 89
imp 14692 89
imp 1715 14693
imp 14694 89
imp 14695 89
imp 1052 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 1888 14690
imp 14712 89
imp 14713 89
imp 1875 14714
imp 14715 89
imp 14716 89
imp 1052 14717
imp 14718 89
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
= 12969 1989
imp 14733 89
all 14734
imp 14735 89
+ 1995 51
= 1994 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14736 14742
imp 14743 89
= 1986 1557
imp 14745 89
all 14746
imp 14747 89
+ 1563 1418
= 1562 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14748 14754
imp 14755 89
imp 2218 89
imp 1648 14757
imp 14758 89
imp 14759 89
imp 14756 14760
imp 14761 89
imp 14762 89
imp 14744 14763
imp 14764 89
imp 14765 89
imp 9831 14766
imp 14767 89
imp 14768 89
all 14769
imp 14770 89
= 287 1989
imp 14772 89
all 14773
imp 14774 89
+ 1995 0
= 1994 14776
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 14775 14781
imp 14782 89
= 1377 1592
imp 14784 89
all 14785
imp 14786 89
+ 1598 1375
= 1597 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
imp 14787 14793
imp 14794 89
imp 14795 89
imp 6799 14796
imp 14797 89
imp 14798 89
imp 7709 14799
imp 14800 89
imp 14801 89
imp 14783 14802
imp 14803 89
imp 14804 89
imp 9831 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 2076 14811
imp 14812 89
imp 14813 89
imp 2059 14814
imp 14815 89
imp 14816 89
imp 14771 14817
imp 14818 89
imp 14819 89
imp 1960 14820
imp 14821 89
imp 14822 89
imp 1953 14823
imp 14824 89
imp 14825 89
imp 1935 14826
imp 14827 89
imp 14828 89
imp 1930 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
= 1244 2232
imp 14860 89
all 14861
imp 14862 89
+ 2237 659
= 1357 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14863 14869
imp 14870 89
imp 7802 89
imp 14871 14872
imp 14873 89
imp 14874 89
imp 13656 14875
imp 14876 89
imp 14877 89
imp 4582 14878
imp 14879 89
imp 14880 89
imp 13415 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 2261
imp 14887 89
imp 14888 89
imp 1143 14889
imp 14890 89
imp 14891 89
imp 2194 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
= 12969 1574
imp 14905 89
all 14906
imp 14907 89
+ 1579 51
= 1492 14909
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
imp 14908 14914
imp 14915 89
= 1721 1592
imp 14917 89
all 14918
imp 14919 89
+ 1598 866
= 1597 14921
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 14920 14926
imp 14927 89
imp 14108 89
imp 1660 14929
imp 14930 89
imp 14931 89
imp 14928 14932
imp 14933 89
imp 14934 89
imp 14916 14935
imp 14936 89
imp 14937 89
imp 1719 14938
imp 14939 89
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 2305 14944
imp 14945 89
imp 14946 89
imp 2288 14947
imp 14948 89
imp 14949 89
imp 14606 14950
imp 14951 89
imp 14952 89
imp 2287 14953
imp 14954 89
imp 14955 89
imp 2280 14956
imp 14957 89
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
all 14962
imp 14963 89
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14904 14973
imp 14859 14974
imp 14732 14975
imp 14711 14976
imp 14648 14977
imp 1539 14978
imp 1524 14979
imp 1504 14980
imp 1499 14981
imp 14982 89
imp 14555 14983
imp 14984 89
imp 14551 14985
imp 14482 14986
all 14987
all 14988
= 1252 519
imp 14990 89
all 14991
imp 14992 89
= 706 6640
imp 14994 89
all 14995
imp 14996 89
+ 6645 127
= 1418 14998
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14997 15003
imp 15004 89
= 240 7879
imp 15006 89
all 15007
imp 15008 89
+ 7884 112
= 1375 15010
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
= 169 7894
imp 15018 89
all 15019
imp 15020 89
+ 7899 17
= 866 15022
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 15021 15027
imp 15028 89
* 707 659
s 15030
= 7 15031
imp 15032 89
all 15033
imp 15034 89
* 1 15031
+ 15036 5
= 666 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15035 15042
imp 15043 89
imp 15044 89
imp 15029 15045
imp 15046 89
imp 15047 89
imp 15017 15048
imp 15049 89
imp 15050 89
imp 15005 15051
imp 15052 89
= 1491 1572
imp 15054 89
all 15055
imp 15056 89
= 1589 1755
imp 15058 89
all 15059
imp 15060 89
+ 1760 833
= 1590 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
imp 15061 15067
imp 15068 89
= 240 1770
imp 15070 89
all 15071
imp 15072 89
+ 1775 112
= 1418 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
imp 15081 89
imp 15069 15082
imp 15083 89
imp 15084 89
imp 7017 15085
imp 15086 89
imp 15087 89
imp 9212 15088
imp 15089 89
imp 15090 89
imp 1554 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15069 1784
imp 15097 89
imp 15098 89
imp 1810 15099
imp 15100 89
imp 15101 89
imp 9212 15102
imp 15103 89
imp 15104 89
imp 1554 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
imp 15110 1683
imp 15111 89
imp 15112 89
imp 15096 15113
imp 15114 89
imp 15115 89
imp 1550 15116
imp 15117 89
imp 15118 89
imp 1546 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
all 15131
imp 15132 89
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 2355 14607
imp 15138 89
imp 15139 89
imp 2218 15140
imp 15141 89
imp 15142 89
imp 2331 15143
imp 15144 89
imp 15145 89
imp 1719 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
imp 14871 89
imp 1660 15152
imp 15153 89
imp 15154 89
imp 13644 15155
imp 15156 89
imp 15157 89
imp 2331 15158
imp 15159 89
imp 15160 89
imp 1719 15161
imp 15162 89
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 15151 15167
imp 15168 89
imp 15169 89
imp 1715 15170
imp 15171 89
imp 15172 89
imp 1052 15173
imp 15174 89
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 1888 15167
imp 15189 89
imp 15190 89
imp 1875 15191
imp 15192 89
imp 15193 89
imp 1052 15194
imp 15195 89
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
= 1967 5547
imp 15210 89
all 15211
imp 15212 89
+ 5552 1965
= 1968 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15213 15219
imp 15220 89
= 1986 5858
imp 15222 89
all 15223
imp 15224 89
+ 5863 1418
= 1987 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15225 15231
imp 15232 89
imp 1751 89
imp 7403 15234
imp 15235 89
imp 15236 89
imp 15233 15237
imp 15238 89
imp 15239 89
imp 15221 15240
imp 15241 89
imp 15242 89
imp 1964 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
= 1377 1738
imp 15249 89
all 15250
imp 15251 89
+ 1743 1375
= 1572 15253
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 15252 15258
imp 15259 89
imp 15260 89
imp 7085 15261
imp 15262 89
imp 15263 89
imp 7073 15264
imp 15265 89
imp 15266 89
imp 9065 15267
imp 15268 89
imp 15269 89
imp 1964 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
imp 2076 15276
imp 15277 89
imp 15278 89
imp 2059 15279
imp 15280 89
imp 15281 89
imp 15248 15282
imp 15283 89
imp 15284 89
imp 1960 15285
imp 15286 89
imp 15287 89
imp 1953 15288
imp 15289 89
imp 15290 89
imp 1935 15291
imp 15292 89
imp 15293 89
imp 1930 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
all 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 7173 89
imp 1834 15325
imp 15326 89
imp 15327 89
imp 14232 15328
imp 15329 89
imp 15330 89
imp 7961 15331
imp 15332 89
imp 15333 89
imp 1276 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
imp 15339 2261
imp 15340 89
imp 15341 89
imp 1143 15342
imp 15343 89
imp 15344 89
imp 2194 15345
imp 15346 89
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
= 2307 1723
imp 15358 89
all 15359
imp 15360 89
+ 1728 1392
= 1555 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15361 15367
imp 15368 89
imp 14660 89
imp 1822 15370
imp 15371 89
imp 15372 89
imp 8901 15373
imp 15374 89
imp 15375 89
imp 15369 15376
imp 15377 89
imp 15378 89
imp 1554 15379
imp 15380 89
imp 15381 89
all 15382
imp 15383 89
imp 15384 89
imp 2305 15385
imp 15386 89
imp 15387 89
imp 2288 15388
imp 15389 89
imp 15390 89
imp 15096 15391
imp 15392 89
imp 15393 89
imp 2287 15394
imp 15395 89
imp 15396 89
imp 2280 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
all 15412
imp 15413 89
imp 15357 15414
imp 15324 15415
imp 15209 15416
imp 15188 15417
imp 15137 15418
imp 1539 15419
imp 1524 15420
imp 1504 15421
imp 1499 15422
imp 15423 89
imp 15057 15424
imp 15425 89
imp 15053 15426
imp 14993 15427
all 15428
all 15429
all 15430
spec 2418 1 2807
spec 15431 0 15432
spec 14989 1375 15433
spec 14478 1391 15434
spec 13920 866 15435
spec 92 1 2807
mp 92 15436 15437
mp 1417 15438 2807
mp 12635 2807 2807
intro 15440
intro 15441
mp 13315 15439 15442
intro 15443
dne 15444
subst 9831 12626 1391 12628 15445
intro 15446
mp 2419 15447 11739
intro 15448
mp 1417 15449 11744
intro 15450
mp 2422 15451 2807
mp 12625 2807 15452
intro 15453
gen 15454
mp 2424 2807 15455
intro 15456
dne 15457
mp 12621 2807 15458
intro 15459
gen 15460
mp 2427 2807 15461
intro 15462
dne 15463
mp 12617 2807 15464
intro 15465
gen 15466
mp 2430 2807 15467
intro 15468
dne 15469
mp 12613 2807 15470
intro 15471
gen 15472
mp 2433 2807 15473
intro 15474
dne 15475
mp 12609 2807 15476
intro 15477
gen 15478
mp 2436 2807 15479
intro 15480
dne 15481
mp 12605 2807 15482
intro 15483
gen 15484
mp 2439 2807 15485
intro 15486
dne 15487
mp 12601 2807 15488
intro 15489
gen 15490
mp 2442 2807 15491
intro 15492
dne 15493
mp 12597 2807 15494
intro 15495
gen 15496
mp 2445 2807 15497
intro 15498
dne 15499
mp 12593 2807 15500
intro 15501
gen 15502
mp 2448 2807 15503
intro 15504
dne 15505
intro 15506
gen 15507
gen 15508
gen 15509
gen 15510
mp 2458 12589 15511
intro 15512
spec 1339 1 2807
spec 1325 1 2807
intro 15515
gen 15516
mp 1328 15514 15517
gen 15518
mp 1341 15513 15519
intro 15520
= 7 168
imp 15522 89
all 15523
imp 15524 89
imp 15525 1325
all 15526
= 169 707
imp 15528 89
all 15529
imp 15530 89
imp 15531 1329
all 15532
all 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
all 15538
imp 15539 89
imp 15527 15540
imp 1339 15541
all 15542
imp 1879 1325
all 15544
= 169 0
imp 15546 89
all 15547
imp 15548 89
imp 15549 1329
all 15550
all 15551
imp 15552 89
all 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15545 15558
ind 1339
= 0 476
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 465 15565
imp 15566 89
imp 15567 1322
imp 15549 15568
all 15569
all 15570
imp 15571 89
all 15572
imp 15573 89
spec 15556 0 2807
* 168 0
s 15576
= 7 15577
imp 15578 89
all 15579
imp 15580 89
* 1 15577
+ 15582 5
= 0 15583
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
imp 15581 15588
imp 15589 89
imp 15590 1322
imp 15549 15591
all 15592
all 15593
spec 15572 0 2807
= 169 17
imp 15596 89
all 15597
imp 15598 89
spec 181 5 2807
= 2 17
imp 15601 89
all 15602
imp 15603 89
= 240 0
imp 15605 89
all 15606
imp 15607 89
imp 97 1087
imp 15608 15609
spec 8481 0 8484
spec 15610 5 15611
mp 15549 15612 2807
spec 97 5 2807
mp 15604 15613 15614
mp 15599 15600 15615
intro 15616
dne 15617
intro 15618
intro 15619
gen 15620
gen 15621
mp 15594 15595 15622
intro 15623
mp 15574 15575 15624
intro 15625
intro 15626
mp 15559 15560 15627
imp 373 1325
spec 15629 1 2807
= 25 168
imp 15631 89
all 15632
imp 15633 89
imp 121 186
imp 883 15635
imp 108 1087
imp 354 15637
all 15638
spec 125 193 2807
spec 15639 5 15640
spec 15636 6 15641
mp 219 15642 2807
spec 102 5 2807
mp 15634 15643 15644
mp 15525 15630 15645
intro 15646
gen 15647
mp 1328 2807 15648
= 169 1243
imp 15650 89
all 15651
imp 15652 89
imp 15653 1329
all 15654
all 15655
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
= 169 1752
imp 15663 89
all 15664
imp 15665 89
imp 15666 1329
all 15667
all 15668
imp 15669 89
all 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
= 706 1145
imp 15676 89
all 15677
imp 15678 89
imp 15679 191
= 1237 127
imp 15681 89
all 15682
imp 15683 89
= 1161 1391
= 962 1375
imp 15686 89
all 15687
imp 15688 89
= 169 1375
imp 15690 89
all 15691
imp 15692 89
imp 1554 89
imp 15693 15694
imp 15695 89
imp 15696 89
imp 15689 15697
imp 15698 89
imp 15699 89
imp 1264 15700
imp 15701 89
imp 15702 89
imp 1143 15703
imp 15704 89
imp 15705 89
imp 1136 15706
imp 15707 89
imp 15708 89
imp 1126 15709
imp 15710 89
imp 15711 89
imp 15685 15712
imp 15713 89
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15684 15735
imp 15736 89
imp 15680 15737
imp 15738 89
imp 15739 89
all 15740
= 240 239
imp 15742 89
all 15743
imp 15744 89
= 7 705
imp 15746 89
all 15747
imp 15748 89
imp 15749 1325
spec 15750 17 2807
spec 92 168 2807
mp 15745 15751 15752
= 169 1588
imp 15754 89
all 15755
imp 15756 89
imp 15757 1329
all 15758
all 15759
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
all 15764
imp 15765 89
* 1243 5
s 15767
= 240 15768
imp 15769 89
all 15770
imp 15771 89
* 1 15768
+ 15773 112
= 17 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15772 15779
imp 15780 89
= 169 833
imp 15782 89
all 15783
imp 15784 89
imp 675 483
imp 15785 15786
all 15787
all 15788
imp 15789 89
imp 15781 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
s 8587
= 240 15798
imp 15799 89
all 15800
imp 15801 89
* 1 15798
+ 15803 112
= 17 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15802 15809
imp 15810 89
imp 1272 843
all 15812
all 15813
imp 15814 89
imp 15811 15815
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 875 483
imp 826 15824
all 15825
all 15826
imp 15827 89
imp 822 15828
imp 15829 89
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
all 15834
imp 15835 89
all 15836
= 1391 835
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 832 15842
imp 15843 89
imp 15844 483
imp 826 15845
all 15846
all 15847
imp 15848 89
imp 822 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
all 15857
all 15858
spec 858 17 2807
spec 15859 5 15860
spec 15837 112 15861
spec 15823 1 15862
= 169 1720
imp 15864 89
all 15865
imp 15866 89
imp 15867 1329
all 15868
all 15869
imp 15870 89
all 15871
imp 15872 89
imp 15873 89
all 15874
imp 15875 89
= 169 1392
imp 15877 89
all 15878
imp 15879 89
imp 15880 1329
all 15881
all 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
= 519 476
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 465 15894
imp 15895 89
imp 15896 1322
imp 15867 15897
all 15898
all 15899
imp 15900 89
all 15901
imp 15902 89
spec 15887 5 2807
spec 15901 1 2807
= 5 666
imp 15906 89
= 240 866
imp 15908 89
all 15909
imp 15910 89
* 239 666
s 15912
= 7 15913
imp 15914 89
all 15915
imp 15916 89
* 1 15913
+ 15918 5
= 833 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
imp 15917 15924
imp 15925 89
= 240 1145
imp 15927 89
all 15928
imp 15929 89
imp 15930 191
= 1237 112
imp 15932 89
all 15933
imp 15934 89
= 1161 866
= 962 1391
imp 15937 89
all 15938
imp 15939 89
= 169 1391
imp 15941 89
all 15942
imp 15943 89
imp 1719 89
imp 15944 15945
imp 15946 89
imp 15947 89
imp 15940 15948
imp 15949 89
imp 15950 89
imp 1264 15951
imp 15952 89
imp 15953 89
imp 1143 15954
imp 15955 89
imp 15956 89
imp 1136 15957
imp 15958 89
imp 15959 89
imp 1126 15960
imp 15961 89
imp 15962 89
imp 15936 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15935 15986
imp 15987 89
imp 15931 15988
imp 15989 89
imp 15926 15990
imp 15911 15991
imp 875 1322
imp 15944 15993
all 15994
spec 15995 5 2807
spec 15992 1 15996
mp 15785 15997 2807
= 7 532
imp 15999 89
all 16000
imp 16001 89
+ 13351 5
= 659 16003
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
imp 16002 16008
imp 16009 89
imp 875 16010
imp 15944 16011
all 16012
all 16013
= 7 13321
imp 16015 89
all 16016
imp 16017 89
+ 13326 5
= 1391 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 16018 16024
imp 16025 89
imp 16026 675
imp 15693 16027
all 16028
all 16029
imp 768 15926
imp 15911 16031
imp 16030 16032
= 169 1357
imp 16034 89
all 16035
imp 16036 89
* 168 1391
s 16038
= 7 16039
imp 16040 89
all 16041
imp 16042 89
* 1 16039
+ 16044 5
= 1375 16045
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
imp 16043 16050
imp 16051 89
imp 16052 842
imp 16037 16053
all 16054
all 16055
imp 16010 875
imp 15944 16057
imp 16056 16058
all 16059
imp 8515 875
imp 658 16061
all 16062
all 16063
imp 675 16026
imp 883 16065
imp 16064 16066
all 16067
all 16068
* 168 1357
s 16070
= 7 16071
imp 16072 89
all 16073
imp 16074 89
* 1 16071
+ 16076 5
= 1418 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16075 16082
imp 16083 89
= 1391 668
imp 16085 89
all 16086
imp 16087 89
imp 16088 89
imp 665 16089
imp 16090 89
imp 16084 16091
imp 658 16092
all 16093
all 16094
= 833 787
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 785 16100
imp 16101 89
imp 16102 16052
imp 883 16103
imp 16095 16104
all 16105
all 16106
all 16107
* 168 1418
s 16109
= 7 16110
imp 16111 89
all 16112
imp 16113 89
* 1 16110
+ 16115 5
= 1425 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16114 16121
imp 16122 89
imp 16123 675
imp 658 16124
all 16125
all 16126
imp 890 8515
imp 883 16128
imp 16127 16129
all 16130
all 16131
all 16132
all 16133
= 1590 868
imp 16135 89
all 16136
imp 16137 89
imp 16138 89
imp 865 16139
imp 16140 89
imp 16141 675
imp 658 16142
all 16143
all 16144
= 1418 668
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 665 16150
imp 16151 89
imp 890 16152
imp 883 16153
imp 16145 16154
all 16155
all 16156
all 16157
all 16158
all 16159
spec 899 659 2807
spec 16160 519 16161
spec 16134 112 16162
spec 16108 17 16163
spec 16069 666 16164
spec 16060 5 16165
spec 16033 1 16166
mp 16014 16167 2807
mp 15785 16168 2807
mp 483 16169 2807
mp 675 15998 16170
intro 16171
= 25 833
imp 16173 89
all 16174
imp 16175 89
imp 1527 1087
imp 121 16177
spec 210 5 2807
spec 16178 666 16179
= 240 6
imp 16181 89
all 16182
imp 16183 89
imp 16184 121
spec 268 5 2807
spec 16185 666 16186
mp 15757 16187 2807
mp 16176 16180 16188
mp 15907 16189 2807
mp 15785 16172 16190
mp 1322 2807 16191
intro 16192
= 7 1145
imp 16194 89
all 16195
imp 16196 89
imp 16197 1104
= 1237 5
imp 16199 89
all 16200
imp 16201 89
= 1161 666
= 833 1249
imp 1248 16204
= 833 1259
imp 1256 16206
imp 16207 89
imp 16205 16208
imp 16209 89
= 962 833
imp 16211 89
all 16212
imp 16213 89
imp 13415 89
imp 15785 16215
imp 16216 89
imp 16217 89
imp 16214 16218
imp 16219 89
imp 16220 89
imp 16210 16221
imp 16222 89
imp 16223 89
imp 1143 16224
imp 16225 89
imp 16226 89
imp 1136 16227
imp 16228 89
imp 16229 89
imp 1126 16230
imp 16231 89
imp 16232 89
imp 16203 16233
imp 16234 89
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16202 16256
imp 16257 89
imp 16198 16258
imp 16259 89
= 1 17
refl 5
law 16262
subst 16261 5 666 2807 16263
= 1721 1145
imp 16265 89
all 16266
imp 16267 89
imp 16268 191
= 1237 866
imp 16270 89
all 16271
imp 16272 89
= 1161 1590
= 962 1597
imp 16275 89
all 16276
imp 16277 89
= 169 1597
imp 16279 89
all 16280
imp 16281 89
imp 9039 89
imp 16282 16283
imp 16284 89
imp 16285 89
imp 16278 16286
imp 16287 89
imp 16288 89
imp 1264 16289
imp 16290 89
imp 16291 89
imp 1143 16292
imp 16293 89
imp 16294 89
imp 1136 16295
imp 16296 89
imp 16297 89
imp 1126 16298
imp 16299 89
imp 16300 89
imp 16274 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
all 16322
imp 16323 89
imp 16273 16324
imp 16325 89
imp 16269 16326
imp 16327 89
* 1588 112
s 16329
= 7 16330
imp 16331 89
all 16332
imp 16333 89
* 1 16330
+ 16335 5
= 127 16336
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16334 16341
imp 16342 89
= 962 16330
imp 16344 89
all 16345
imp 16346 89
+ 16335 519
= 127 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 16347 16353
imp 16354 89
* 1720 127
s 16356
= 1244 16357
imp 16358 89
all 16359
imp 16360 89
* 1 16357
+ 16362 659
= 519 16363
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 16361 16368
imp 16369 89
= 7 16357
imp 16371 89
all 16372
imp 16373 89
+ 16362 5
= 519 16375
imp 16376 89
all 16377
imp 16378 89
imp 16379 89
imp 16374 16380
imp 16381 89
imp 16382 2948
imp 16370 16383
* 1392 519
s 16385
= 169 16386
imp 16387 89
all 16388
imp 16389 89
* 1 16386
+ 16391 17
= 659 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16390 16397
imp 16398 89
= 7 16386
imp 16400 89
all 16401
imp 16402 89
+ 16391 5
= 659 16404
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
imp 16403 16409
imp 16410 89
imp 16411 104
imp 16399 16412
all 16413
= 7 13956
imp 16415 89
all 16416
imp 16417 89
+ 13961 5
= 666 16419
imp 16420 89
all 16421
imp 16422 89
imp 16423 89
imp 16418 16424
imp 16425 89
imp 16426 104
imp 13969 16427
all 16428
all 16429
= 833 609
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
imp 607 16435
imp 16436 89
= 833 761
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 760 16442
imp 16443 89
imp 16444 104
imp 16437 16445
all 16446
all 16447
all 16448
spec 774 112 2807
spec 16449 17 16450
spec 16430 666 16451
spec 16414 127 16452
spec 16384 1 16453
mp 16355 16454 2807
= 169 572
imp 16456 89
all 16457
imp 16458 89
+ 1382 17
= 519 16460
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 16459 16465
imp 16466 89
subst 16467 5 666 2807 2807
mp 16343 16455 16468
subst 16328 127 1 16469 2807
subst 16260 666 5 16264 16470
mp 1322 2807 16471
intro 16472
mp 15907 16193 16473
intro 16474
dne 16475
intro 16476
intro 16477
gen 16478
gen 16479
mp 15760 15905 16480
intro 16481
mp 15903 15904 16482
intro 16483
intro 16484
mp 15789 2807 2807
intro 16486
intro 16487
mp 15791 2807 16488
intro 16489
dne 16490
mp 15789 16485 16491
intro 16492
mp 15781 2807 2807
intro 16494
intro 16495
mp 15791 2807 16496
intro 16497
dne 16498
mp 15781 16493 16499
intro 16500
mp 15792 16501 2807
mp 15889 2807 16502
intro 16503
gen 16504
mp 15794 2807 16505
intro 16506
dne 16507
mp 15876 2807 16508
intro 16509
gen 16510
mp 15797 15863 16511
intro 16512
dne 16513
mp 15766 2807 16514
intro 16515
gen 16516
mp 15741 15753 16517
intro 16518
dne 16519
mp 15675 2807 16520
intro 16521
gen 16522
mp 1334 2807 16523
intro 16524
dne 16525
mp 15662 2807 16526
intro 16527
gen 16528
mp 1337 15649 16529
intro 16530
dne 16531
intro 16532
intro 16533
gen 16534
mp 15543 15628 16535
mp 1340 15521 16536
intro 16537
imp 16197 89
spec 225 1 2807
spec 224 1145 16540
mp 16539 16541 2807
imp 15990 89
all 16543
imp 16544 89
= 7 1116
imp 16546 89
all 16547
imp 16548 89
+ 1711 1
= 16550 17
imp 16551 89
imp 16549 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
all 16558
= 287 1116
imp 16560 89
all 16561
imp 16562 89
spec 404 1 2807
spec 403 1116 16564
+ 51 51
= 16566 1116
spec 16561 51 2807
= 1 1116
= 1 16566
= 16566 1
+ 51 0
s 16572
= 16573 193
add0 51
law 16575
refl 16573
law 16577
subst 16574 16572 51 16576 16578
addS 51 0
law 16580
subst 16571 16573 1116 16579 16581
refl 16566
law 16583
subst 16570 16566 1116 16582 16584
refl 1116
law 16586
subst 16569 1116 16566 16585 16587
mp 16567 16568 16588
intro 16589
mp 16563 16565 16590
imp 15741 89
= 962 1145
imp 16593 89
all 16594
imp 16595 89
imp 16596 191
= 1237 519
imp 16598 89
all 16599
imp 16600 89
= 1161 1375
= 962 1357
imp 16603 89
all 16604
imp 16605 89
imp 8877 89
imp 16037 16607
imp 16608 89
imp 16609 89
imp 16606 16610
imp 16611 89
imp 16612 89
imp 1264 16613
imp 16614 89
imp 16615 89
imp 1143 16616
imp 16617 89
imp 16618 89
imp 1136 16619
imp 16620 89
imp 16621 89
imp 1126 16622
imp 16623 89
imp 16624 89
imp 16602 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16601 16648
imp 16649 89
imp 16597 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
= 16550 112
imp 16656 89
imp 16549 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
= 392 127
imp 16665 89
imp 391 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 362 16674
spec 404 5 2807
spec 16675 1116 16676
mp 16563 16677 16590
= 1244 1145
imp 16679 89
all 16680
imp 16681 89
imp 16682 191
= 1237 659
imp 16684 89
all 16685
imp 16686 89
= 1161 1357
= 962 1418
imp 16689 89
all 16690
imp 16691 89
= 169 1418
imp 16693 89
all 16694
imp 16695 89
imp 9363 89
imp 16696 16697
imp 16698 89
imp 16699 89
imp 16692 16700
imp 16701 89
imp 16702 89
imp 1264 16703
imp 16704 89
imp 16705 89
imp 1143 16706
imp 16707 89
imp 16708 89
imp 1136 16709
imp 16710 89
imp 16711 89
imp 1126 16712
imp 16713 89
imp 16714 89
imp 16688 16715
imp 16716 89
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
all 16736
imp 16737 89
imp 16687 16738
imp 16739 89
imp 16683 16740
imp 16741 89
imp 16742 89
all 16743
imp 16744 89
= 1753 1145
imp 16746 89
all 16747
imp 16748 89
imp 16749 191
= 1237 666
imp 16751 89
all 16752
imp 16753 89
= 1161 1418
= 962 1425
imp 16756 89
all 16757
imp 16758 89
= 169 1425
imp 16760 89
all 16761
imp 16762 89
imp 9831 89
imp 16763 16764
imp 16765 89
imp 16766 89
imp 16759 16767
imp 16768 89
imp 16769 89
imp 1264 16770
imp 16771 89
imp 16772 89
imp 1143 16773
imp 16774 89
imp 16775 89
imp 1136 16776
imp 16777 89
imp 16778 89
imp 1126 16779
imp 16780 89
imp 16781 89
imp 16755 16782
imp 16783 89
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16754 16805
imp 16806 89
imp 16750 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 1512 89
all 16813
imp 16814 89
imp 16815 89
all 16816
spec 1225 5 2807
= 1589 1145
imp 16819 89
all 16820
imp 16821 89
imp 16822 191
= 1237 833
imp 16824 89
all 16825
imp 16826 89
= 1161 1425
= 962 1590
imp 16829 89
all 16830
imp 16831 89
= 169 1590
imp 16833 89
all 16834
imp 16835 89
imp 1964 89
imp 16836 16837
imp 16838 89
imp 16839 89
imp 16832 16840
imp 16841 89
imp 16842 89
imp 1264 16843
imp 16844 89
imp 16845 89
imp 1143 16846
imp 16847 89
imp 16848 89
imp 1136 16849
imp 16850 89
imp 16851 89
imp 1126 16852
imp 16853 89
imp 16854 89
imp 16828 16855
imp 16856 89
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
all 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16875 89
all 16876
imp 16877 89
imp 16827 16878
imp 16879 89
imp 16823 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 16328 89
all 16886
imp 16887 89
= 1753 519
imp 16889 89
all 16890
imp 16891 89
+ 974 659
= 1 16893
imp 16892 16894
= 1252 666
imp 16896 89
all 16897
imp 16898 89
+ 2671 127
= 1 16900
imp 16899 16901
imp 16902 89
imp 16895 16903
imp 16904 89
imp 16905 89
all 16906
= 1589 17
imp 16908 89
all 16909
imp 16910 89
+ 233 666
= 1 16912
imp 16911 16913
+ 2820 5
= 1 16915
imp 16176 16916
imp 16917 89
imp 16914 16918
imp 16919 89
imp 16920 89
all 16921
imp 16922 89
spec 1230 519 2807
spec 16923 112 16924
= 1393 1145
imp 16926 89
all 16927
imp 16928 89
imp 16929 191
= 1237 1391
imp 16931 89
all 16932
imp 16933 89
= 1161 1597
= 962 1572
imp 16936 89
all 16937
imp 16938 89
= 169 1572
imp 16940 89
all 16941
imp 16942 89
imp 9523 89
imp 16943 16944
imp 16945 89
imp 16946 89
imp 16939 16947
imp 16948 89
imp 16949 89
imp 1264 16950
imp 16951 89
imp 16952 89
imp 1143 16953
imp 16954 89
imp 16955 89
imp 1136 16956
imp 16957 89
imp 16958 89
imp 1126 16959
imp 16960 89
imp 16961 89
imp 16935 16962
imp 16963 89
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16934 16985
imp 16986 89
imp 16930 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
spec 16990 1 2807
mp 16268 2807 2807
intro 16994
dne 16995
intro 16996
mp 16269 2807 16997
+ 1418 1145
= 16999 1425
= 1122 1418
imp 17001 89
imp 1120 17002
imp 17003 89
imp 2973 16843
imp 17005 89
imp 17006 89
imp 1143 17007
imp 17008 89
imp 17009 89
imp 1136 17010
imp 17011 89
imp 17012 89
imp 17004 17013
imp 17014 89
imp 17015 89
imp 17000 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
all 17034
imp 17035 89
spec 16322 666 2807
+ 1357 1145
= 17038 1418
* 1116 1375
+ 17040 112
= 17041 1357
imp 17042 89
imp 1120 17043
imp 17044 89
= 1132 1375
imp 17046 89
imp 1130 17047
imp 17048 89
= 1359 519
imp 17050 89
all 17051
imp 17052 89
+ 974 1375
= 519 17054
imp 17053 17055
= 1252 1357
imp 17057 89
all 17058
imp 17059 89
* 1375 1375
+ 17061 1375
+ 17062 127
= 519 17063
imp 17060 17064
imp 17065 89
imp 17056 17066
imp 17067 89
imp 17068 16770
imp 17069 89
imp 17070 89
imp 1143 17071
imp 17072 89
imp 17073 89
imp 17049 17074
imp 17075 89
imp 17076 89
imp 17045 17077
imp 17078 89
imp 17079 89
imp 17039 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
spec 17034 659 2807
+ 1375 1145
= 17099 1357
* 1116 1391
+ 17101 112
= 17102 1375
imp 17103 89
imp 1120 17104
imp 17105 89
* 1116 833
+ 17107 17
= 17108 1391
imp 17109 89
imp 1130 17110
imp 17111 89
= 833 1094
imp 186 17113
= 833 1098
imp 204 17115
imp 17116 89
imp 17114 17117
imp 17118 89
= 1377 866
imp 17120 89
all 17121
imp 17122 89
+ 1923 1391
= 127 17124
imp 17123 17125
= 8569 1375
imp 17127 89
all 17128
imp 17129 89
* 1391 1391
+ 17131 1391
+ 17132 833
= 127 17133
imp 17130 17134
imp 17135 89
imp 17126 17136
imp 17137 89
= 1721 1418
imp 17139 89
all 17140
imp 17141 89
imp 17142 16700
imp 17143 89
imp 17144 89
imp 17138 17145
imp 17146 89
imp 17147 89
imp 17119 17148
imp 17149 89
imp 17150 89
imp 17112 17151
imp 17152 89
imp 17153 89
imp 17106 17154
imp 17155 89
imp 17156 89
imp 17100 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
spec 17095 127 2807
+ 1391 1145
= 17173 1375
= 1721 1116
imp 17175 89
all 17176
imp 17177 89
* 1116 866
+ 17179 833
= 17180 1391
imp 17181 89
imp 17178 17182
imp 17183 89
* 1116 666
+ 17185 17
= 17186 866
imp 17187 89
imp 1130 17188
imp 17189 89
= 666 1094
imp 186 17191
= 666 1098
imp 204 17193
imp 17194 89
imp 17192 17195
imp 17196 89
= 1393 833
imp 17198 89
all 17199
imp 17200 89
+ 1914 866
= 112 17202
imp 17201 17203
= 1918 1391
imp 17205 89
all 17206
imp 17207 89
* 866 866
+ 17209 866
+ 17210 666
= 112 17211
imp 17208 17212
imp 17213 89
imp 17204 17214
imp 17215 89
= 1589 1357
imp 17217 89
all 17218
imp 17219 89
imp 17220 16610
imp 17221 89
imp 17222 89
imp 17216 17223
imp 17224 89
imp 17225 89
imp 17197 17226
imp 17227 89
imp 17228 89
imp 17190 17229
imp 17230 89
imp 17231 89
imp 17184 17232
imp 17233 89
imp 17234 89
imp 17174 17235
imp 17236 89
imp 17237 89
all 17238
imp 17239 89
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
spec 17169 519 2807
+ 866 1145
= 17248 1391
= 1589 1116
imp 17250 89
all 17251
imp 17252 89
+ 17107 666
= 17254 866
imp 17255 89
imp 17253 17256
imp 17257 89
= 1244 1116
imp 17259 89
all 17260
imp 17261 89
+ 1931 519
= 17263 833
imp 17264 89
imp 17262 17265
imp 17266 89
= 659 1094
imp 186 17268
= 659 1098
imp 204 17270
imp 17271 89
imp 17269 17272
imp 17273 89
= 1721 666
imp 17275 89
all 17276
imp 17277 89
+ 2670 833
= 17 17279
imp 17278 17280
= 2815 866
imp 17282 89
all 17283
imp 17284 89
+ 1924 659
= 17 17286
imp 17285 17287
imp 17288 89
imp 17281 17289
imp 17290 89
= 1753 1375
imp 17292 89
all 17293
imp 17294 89
imp 17295 15697
imp 17296 89
imp 17297 89
imp 17291 17298
imp 17299 89
imp 17300 89
imp 17274 17301
imp 17302 89
imp 17303 89
imp 17267 17304
imp 17305 89
imp 17306 89
imp 17258 17307
imp 17308 89
imp 17309 89
imp 17249 17310
imp 17311 89
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
spec 17244 112 2807
+ 833 1145
= 17320 866
= 1753 1116
imp 17322 89
all 17323
imp 17324 89
+ 17185 659
= 17326 833
imp 17327 89
imp 17325 17328
imp 17329 89
= 962 1116
imp 17331 89
all 17332
imp 17333 89
+ 1121 127
= 17335 666
imp 17336 89
imp 17334 17337
imp 17338 89
+ 1093 112
= 519 17340
imp 8478 17341
+ 1033 1
= 519 17343
imp 518 17344
imp 17345 89
imp 17342 17346
imp 17347 89
= 1589 659
imp 17349 89
all 17350
imp 17351 89
+ 1257 666
= 5 17353
imp 17352 17354
= 2665 833
imp 17356 89
all 17357
imp 17358 89
+ 2820 519
= 5 17360
imp 17359 17361
imp 17362 89
imp 17355 17363
imp 17364 89
= 1244 1391
imp 17366 89
all 17367
imp 17368 89
= 706 1391
imp 17370 89
all 17371
imp 17372 89
imp 17373 15945
imp 17374 89
imp 17375 89
imp 17369 17376
imp 17377 89
imp 17378 89
imp 17365 17379
imp 17380 89
imp 17381 89
imp 17348 17382
imp 17383 89
imp 17384 89
imp 17339 17385
imp 17386 89
imp 17387 89
imp 17330 17388
imp 17389 89
imp 17390 89
imp 17321 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
spec 17316 17 2807
= 1146 833
= 17263 666
imp 17399 89
imp 17262 17400
imp 17401 89
+ 1131 112
= 17403 659
imp 17404 89
imp 1120 17405
imp 17406 89
= 127 917
imp 354 17408
= 127 921
imp 530 17410
imp 17411 89
imp 17409 17412
imp 17413 89
imp 1272 89
imp 15911 17415
imp 17416 89
imp 17417 89
imp 1268 17418
imp 17419 89
imp 17420 89
imp 16905 17421
imp 17422 89
imp 17423 89
imp 17414 17424
imp 17425 89
imp 17426 89
imp 17407 17427
imp 17428 89
imp 17429 89
imp 17402 17430
imp 17431 89
imp 17432 89
imp 17398 17433
imp 17434 89
spec 17394 5 2807
= 17320 1
+ 1145 666
+ 51 666
+ 51 17439
+ 51 17440
+ 51 17441
+ 1145 833
= 1 17443
= 17443 1
+ 51 16566
+ 51 17446
+ 17447 666
+ 17447 833
= 17449 1
+ 17446 666
+ 51 17451
+ 17446 833
+ 51 17453
= 17454 287
= 17453 1
+ 16566 666
+ 51 17457
+ 16566 833
+ 51 17459
= 17460 287
+ 16566 1
+ 51 287
= 17462 17463
+ 51 5
+ 17465 1
+ 51 8
= 17466 17467
all 17468
spec 23 51 2807
spec 17469 51 17470
spec 17464 666 17471
refl 17458
law 17473
subst 17461 17457 17440 17472 17474
+ 17446 1
+ 51 17462
= 17476 17477
spec 17469 16566 17470
spec 17478 666 17479
subst 17456 17458 17441 17475 17480
refl 17452
law 17482
subst 17455 17451 17441 17481 17483
+ 17447 1
+ 51 17476
= 17485 17486
spec 17469 17446 17470
spec 17487 666 17488
subst 17450 17452 17442 17484 17489
+ 1 833
= 17443 17491
= 1145 1
+ 17446 51
= 17494 1
+ 16566 51
+ 51 17496
= 17497 287
spec 17464 51 17471
refl 17497
law 17500
subst 17498 17496 17446 17499 17501
spec 17478 51 17479
subst 17495 17497 17447 17502 17503
s 17446
= 1 17494
+ 17446 0
s 17507
= 17508 193
add0 17446
law 17510
refl 17508
law 17512
subst 17509 17507 17446 17511 17513
addS 17446 0
law 17515
subst 17495 17508 17505 17514 17516
refl 17494
law 17518
subst 17506 17494 17505 17517 17519
= 1145 193
= 1144 1
s 16566
= 1 17496
= 17496 1
+ 16566 0
s 17526
= 17527 193
add0 16566
law 17529
refl 17527
law 17531
subst 17528 17526 16566 17530 17532
addS 16566 0
law 17534
subst 17525 17527 17523 17533 17535
refl 17496
law 17537
subst 17524 17496 17523 17536 17538
= 1144 193
refl 1144
law 17541
subst 17540 1116 16566 16585 17542
subst 17522 17523 17496 17539 17543
subst 17522 17496 17446 17499 17544
refl 1145
law 17546
subst 17521 1144 17446 17545 17547
subst 17493 17505 17494 17520 17548
subst 17493 17494 17447 17504 17549
refl 17438
law 17551
subst 17492 1145 17447 17550 17552
subst 17445 17448 17442 17490 17553
subst 17444 17438 17442 17554 17552
+ 666 17447
+ 833 17447
= 17557 1
+ 666 17446
+ 51 17559
+ 833 17446
+ 51 17561
= 17562 287
= 17561 1
+ 666 16566
+ 51 17565
+ 833 16566
+ 51 17567
= 17568 287
= 17567 1
+ 666 51
+ 51 17571
+ 833 51
+ 51 17573
= 17574 287
= 1918 17491
spec 15 666 2807
spec 17576 51 17577
refl 17572
law 17579
subst 17575 17571 17439 17578 17580
+ 833 287
+ 51 1918
= 17582 17583
+ 866 8
+ 5 8569
= 17585 17586
all 17587
spec 34 666 2807
spec 17588 51 17589
spec 17584 51 17590
subst 17570 17572 17440 17581 17591
refl 17566
law 17593
subst 17569 17565 17440 17592 17594
spec 17584 16566 17590
subst 17564 17566 17441 17595 17596
refl 17560
law 17598
subst 17563 17559 17441 17597 17599
spec 17584 17446 17590
subst 17558 17560 17442 17600 17601
= 17320 1918
refl 1146
law 17604
subst 17603 1145 17447 17550 17605
subst 17437 17556 17442 17602 17606
subst 17437 17442 17438 17555 17607
subst 17437 17438 833 2807 17608
mp 17398 2807 17609
mp 17402 2807 2807
mp 17407 2807 2807
mp 17414 2807 2807
mp 16905 2807 2807
= 962 17320
imp 17615 89
all 17616
imp 17617 89
= 240 17320
imp 17619 89
all 17620
imp 17621 89
= 169 17320
imp 17623 89
all 17624
imp 17625 89
= 519 0
= 1146 1163
imp 1159 17628
imp 17627 17629
= 1146 1170
imp 1174 17631
imp 17627 17632
= 519 51
= 1146 1176
imp 1159 17635
imp 17634 17636
= 1146 1181
imp 1174 17638
imp 17634 17639
imp 17640 89
imp 17637 17641
imp 17642 89
imp 17643 89
imp 17633 17644
imp 17645 89
imp 17646 89
imp 17630 17647
imp 17648 89
imp 17649 89
imp 17626 17650
imp 17651 89
imp 17652 89
imp 17622 17653
imp 17654 89
imp 17655 89
imp 17618 17656
= 1244 17248
imp 17658 89
all 17659
imp 17660 89
= 706 17248
imp 17662 89
all 17663
imp 17664 89
= 7 17248
imp 17666 89
all 17667
imp 17668 89
= 659 0
* 1116 1121
+ 17671 1145
= 17320 17672
imp 2741 17673
imp 17670 17674
+ 1121 51
* 1116 17676
+ 17677 1145
= 17320 17678
imp 9335 17679
imp 17670 17680
= 659 51
+ 17671 51
+ 17683 1145
= 17320 17684
imp 2741 17685
imp 17682 17686
+ 17677 51
+ 17688 1145
= 17320 17689
imp 9335 17690
imp 17682 17691
imp 17692 89
imp 17687 17693
imp 17694 89
imp 17695 89
imp 17681 17696
imp 17697 89
imp 17698 89
imp 17675 17699
imp 17700 89
imp 17701 89
imp 17669 17702
imp 17703 89
imp 17704 89
imp 17665 17705
imp 17706 89
imp 17707 89
imp 17661 17708
imp 17709 89
imp 17348 17710
imp 17339 17711
imp 17330 17712
= 1753 17173
imp 17714 89
all 17715
imp 17716 89
= 169 17173
imp 17718 89
all 17719
imp 17720 89
= 7 17173
imp 17722 89
all 17723
imp 17724 89
= 666 0
+ 1932 1145
= 17248 17727
imp 17627 17728
imp 17726 17729
+ 1931 51
* 1116 17731
+ 17732 1145
= 17248 17733
imp 17634 17734
imp 17726 17735
= 666 51
= 17248 1934
imp 17627 17738
imp 17737 17739
+ 17732 51
+ 17741 1145
= 17248 17742
imp 17634 17743
imp 17737 17744
imp 17745 89
imp 17740 17746
imp 17747 89
imp 17748 89
imp 17736 17749
imp 17750 89
imp 17751 89
imp 17730 17752
imp 17753 89
imp 17754 89
imp 17725 17755
imp 17756 89
imp 17757 89
imp 17721 17758
imp 17759 89
imp 17760 89
imp 17717 17761
imp 17762 89
imp 17274 17763
imp 17267 17764
imp 17258 17765
all 17766
= 1589 17099
imp 17768 89
all 17769
imp 17770 89
= 169 17099
imp 17772 89
all 17773
imp 17774 89
= 7 17099
imp 17776 89
all 17777
imp 17778 89
= 833 0
* 1116 17185
+ 17781 1145
= 17173 17782
imp 1160 17783
imp 17780 17784
+ 17185 51
* 1116 17786
+ 17787 1145
= 17173 17788
imp 1167 17789
imp 17780 17790
= 833 51
+ 17781 51
+ 17793 1145
= 17173 17794
imp 1160 17795
imp 17792 17796
+ 17787 51
+ 17798 1145
= 17173 17799
imp 1167 17800
imp 17792 17801
imp 17802 89
imp 17797 17803
imp 17804 89
imp 17805 89
imp 17791 17806
imp 17807 89
imp 17808 89
imp 17785 17809
imp 17810 89
imp 17811 89
imp 17779 17812
imp 17813 89
imp 17814 89
imp 17775 17815
imp 17816 89
imp 17817 89
imp 17771 17818
imp 17819 89
imp 17197 17820
imp 17190 17821
imp 17184 17822
all 17823
all 17824
= 1721 17038
imp 17826 89
all 17827
imp 17828 89
= 169 17038
imp 17830 89
all 17831
imp 17832 89
= 7 17038
imp 17834 89
all 17835
imp 17836 89
* 1116 17107
+ 17838 1145
= 17099 17839
imp 1160 17840
imp 1159 17841
+ 17107 51
* 1116 17843
+ 17844 1145
= 17099 17845
imp 1167 17846
imp 1159 17847
+ 17838 51
+ 17849 1145
= 17099 17850
imp 1160 17851
imp 1174 17852
+ 17844 51
+ 17854 1145
= 17099 17855
imp 1167 17856
imp 1174 17857
imp 17858 89
imp 17853 17859
imp 17860 89
imp 17861 89
imp 17848 17862
imp 17863 89
imp 17864 89
imp 17842 17865
imp 17866 89
imp 17867 89
imp 17837 17868
imp 17869 89
imp 17870 89
imp 17833 17871
imp 17872 89
imp 17873 89
imp 17829 17874
imp 17875 89
imp 17119 17876
imp 17112 17877
imp 17106 17878
all 17879
all 17880
all 17881
= 962 16999
imp 17883 89
all 17884
imp 17885 89
= 169 16999
imp 17887 89
all 17888
imp 17889 89
= 7 16999
imp 17891 89
all 17892
imp 17893 89
= 17038 1163
imp 1160 17895
imp 1159 17896
= 17038 1170
imp 1167 17898
imp 1159 17899
= 17038 1176
imp 1160 17901
imp 1174 17902
= 17038 1181
imp 1167 17904
imp 1174 17905
imp 17906 89
imp 17903 17907
imp 17908 89
imp 17909 89
imp 17900 17910
imp 17911 89
imp 17912 89
imp 17897 17913
imp 17914 89
imp 17915 89
imp 17894 17916
imp 17917 89
imp 17918 89
imp 17890 17919
imp 17920 89
imp 17921 89
imp 17886 17922
imp 17923 89
imp 1143 17924
imp 17049 17925
imp 17045 17926
all 17927
all 17928
all 17929
all 17930
+ 1425 1145
= 962 17932
imp 17933 89
all 17934
imp 17935 89
= 169 17932
imp 17937 89
all 17938
imp 17939 89
= 7 17932
imp 17941 89
all 17942
imp 17943 89
= 16999 1163
imp 1160 17945
imp 1159 17946
= 16999 1170
imp 1167 17948
imp 1159 17949
= 16999 1176
imp 1160 17951
imp 1174 17952
= 16999 1181
imp 1167 17954
imp 1174 17955
imp 17956 89
imp 17953 17957
imp 17958 89
imp 17959 89
imp 17950 17960
imp 17961 89
imp 17962 89
imp 17947 17963
imp 17964 89
imp 17965 89
imp 17944 17966
imp 17967 89
imp 17968 89
imp 17940 17969
imp 17970 89
imp 17971 89
imp 17936 17972
imp 17973 89
imp 1143 17974
imp 1136 17975
imp 17004 17976
all 17977
all 17978
all 17979
all 17980
all 17981
spec 1211 666 2807
spec 17982 659 17983
spec 17931 127 17984
spec 17882 519 17985
spec 17825 112 17986
spec 17767 17 17987
spec 17713 5 17988
mp 17402 17989 2807
mp 17407 17990 2807
mp 17414 17991 2807
mp 17618 2807 2807
intro 17993
intro 17994
mp 17657 17992 17995
intro 17996
dne 17997
subst 3312 1146 833 17609 17998
mp 1268 2807 17999
mp 17655 2807 2807
intro 18001
intro 18002
mp 17657 17992 18003
intro 18004
dne 18005
mp 17622 2807 2807
intro 18007
intro 18008
mp 17654 18006 18009
intro 18010
dne 18011
subst 8478 1146 833 17609 18012
mp 15911 2807 18013
mp 17652 2807 2807
intro 18015
intro 18016
mp 17654 18006 18017
intro 18018
dne 18019
mp 17626 2807 2807
intro 18021
intro 18022
mp 17651 18020 18023
intro 18024
dne 18025
subst 1087 1146 833 17609 18026
mp 1272 18014 18027
intro 18028
mp 17417 18000 18029
intro 18030
mp 17420 17614 18031
intro 18032
mp 17423 17613 18033
intro 18034
mp 17426 17612 18035
intro 18036
mp 17429 17611 18037
intro 18038
mp 17432 17610 18039
intro 18040
mp 17435 17436 18041
intro 18042
mp 17396 17397 18043
intro 18044
mp 17318 17319 18045
intro 18046
mp 17246 17247 18047
intro 18048
mp 17171 17172 18049
intro 18050
mp 17097 17098 18051
intro 18052
mp 17036 17037 18053
intro 18054
intro 18055
mp 16325 16998 18056
intro 18057
mp 16328 16993 18058
intro 18059
mp 16992 2807 18060
intro 18061
gen 18062
mp 16907 16925 18063
intro 18064
dne 18065
mp 16888 2807 18066
intro 18067
gen 18068
mp 16814 2807 18069
intro 18070
dne 18071
mp 16885 2807 18072
intro 18073
gen 18074
mp 16817 16818 18075
intro 18076
dne 18077
mp 16812 2807 18078
intro 18079
gen 18080
mp 16661 2807 18081
intro 18082
dne 18083
mp 16745 2807 18084
intro 18085
gen 18086
mp 16664 16678 18087
intro 18088
dne 18089
mp 16655 2807 18090
intro 18091
gen 18092
mp 16556 2807 18093
intro 18094
dne 18095
mp 16592 2807 18096
intro 18097
gen 18098
mp 16559 16591 18099
intro 18100
dne 18101
mp 16545 2807 18102
intro 18103
gen 18104
mp 16201 16542 18105
intro 18106
dne 18107
mp 1325 2807 18108
intro 18109
= 0 0
imp 16197 18111
= 0 1249
imp 1248 18113
= 0 1259
imp 1256 18115
imp 18116 89
imp 18114 18117
imp 18118 89
imp 18119 16221
imp 18120 89
imp 18121 89
imp 1143 18122
imp 18123 89
imp 18124 89
imp 1136 18125
imp 18126 89
imp 18127 89
imp 1126 18128
imp 18129 89
imp 18130 89
imp 16203 18131
imp 18132 89
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
all 18140
imp 18141 89
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
all 18152
imp 18153 89
imp 16202 18154
imp 18155 89
imp 18112 18156
imp 18157 89
spec 1323 0 2807
refl 0
law 18160
intro 18161
mp 18112 2807 18162
spec 181 1 2807
imp 16202 186
imp 1235 18165
spec 15639 1145 15640
spec 18166 1 18167
mp 16197 18168 2807
mp 16202 18169 2807
mp 180 18164 18170
intro 18171
dne 18172
intro 18173
mp 18155 18163 18174
intro 18175
mp 18158 18159 18176
intro 18177
mp 1325 2807 18178
intro 18179
mp 16539 18110 18180
intro 18181
dne 18182
gen 18183
mp 1326 16538 18184
intro 18185
= 1098 1094
imp 186 18187
= 1098 1098
imp 204 18189
imp 18190 89
imp 18188 18191
imp 18192 89
spec 1227 1098 2807
mp 186 2807 2807
intro 18195
dne 18196
intro 18197
mp 18188 2807 18198
refl 1098
law 18200
intro 18201
mp 18190 18199 18202
intro 18203
mp 18193 18194 18204
intro 18205
mp 1229 2807 18206
intro 18207
= 1094 1094
imp 186 18209
= 1094 1098
imp 204 18211
imp 18212 89
imp 18210 18213
imp 18214 89
spec 1227 1094 2807
refl 1094
law 18217
intro 18218
mp 18210 2807 18219
spec 8481 1 8484
spec 15638 5 18221
mp 186 18222 2807
mp 204 18223 2807
mp 15599 15600 18224
intro 18225
dne 18226
intro 18227
mp 18212 18220 18228
intro 18229
mp 18215 18216 18230
intro 18231
mp 1229 2807 18232
intro 18233
mp 223 18208 18234
intro 18235
dne 18236
gen 18237
gen 18238
mp 1231 18186 18239
intro 18240
spec 343 1 2807
imp 16817 89
mp 314 2807 2807
intro 18244
intro 18245
mp 320 2807 18246
intro 18247
dne 18248
imp 1143 89
all 18250
imp 18251 89
imp 18252 89
all 18253
imp 18254 89
imp 219 89
spec 224 5 16540
mp 18256 18257 2807
all 1683
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
= 127 17340
imp 8478 18264
= 127 17343
imp 518 18266
imp 18267 89
imp 18265 18268
imp 18269 89
imp 18270 89
all 18271
imp 18272 89
spec 18261 17 2807
+ 1093 17
= 112 18275
imp 1087 18276
+ 920 1
= 112 18278
imp 441 18279
imp 18280 89
imp 18277 18281
imp 18282 89
spec 18271 1 2807
= 240 112
imp 18285 89
all 18286
imp 18287 89
spec 181 17 2807
imp 108 3306
imp 3372 18290
all 18291
spec 125 168 2807
spec 18292 1 18293
spec 8480 17 18294
mp 1087 18295 2807
mp 441 18296 2807
mp 18288 18289 18297
intro 18298
dne 18299
intro 18300
mp 18277 2807 18301
+ 1033 5
= 1 18303
= 18303 1
+ 227 25
+ 927 135
= 18307 1
+ 927 17
= 928 18309
= 1 135
refl 25
law 18312
subst 18311 25 5 2807 18313
refl 2703
law 18315
subst 18310 5 25 18314 18316
subst 18308 2703 112 2807 18317
+ 17 227
+ 1 18319
= 1 18307
+ 227 42
+ 927 12421
= 18323 1
+ 1 920
+ 5 1033
= 18326 8
+ 1 927
= 928 18328
spec 15 227 2807
spec 18329 17 18330
refl 18325
law 18332
subst 18327 920 18319 18331 18333
+ 927 8
+ 5 928
= 18335 18336
+ 974 8
+ 5 3123
= 18338 18339
all 18340
spec 34 227 2807
spec 18341 1 18342
spec 18337 17 18343
subst 18324 18325 18320 18334 18344
= 18307 928
+ 1 112
= 113 18347
spec 15 17 2807
spec 18348 1 18349
refl 18306
law 18351
subst 18346 25 42 18350 18352
subst 18308 18322 18320 18345 18353
subst 18321 18306 18320 18354 18352
+ 18319 1
+ 112 927
+ 18357 5
= 18358 1
+ 1 227
+ 17 18360
+ 112 8
+ 5 113
= 18362 18363
+ 127 8
+ 5 128
= 18365 18366
all 18367
spec 34 17 2807
spec 18368 1 18369
spec 18364 227 18370
+ 17 228
+ 927 5
+ 112 18373
= 18374 113
spec 18329 1 18330
refl 18372
law 18377
subst 18375 228 18360 18376 18378
+ 18357 1
+ 112 928
= 18380 18381
+ 127 5
+ 18383 1
= 18384 18365
all 18385
spec 23 17 2807
spec 18386 227 18387
spec 18382 1 18388
subst 18359 18372 18361 18379 18389
subst 18359 18361 18320 18371 18390
= 18303 13
refl 18278
law 18393
subst 18392 920 18319 18331 18394
subst 18305 18356 18320 18391 18395
subst 18305 18320 18306 18355 18396
subst 18305 18306 112 18318 18397
subst 18304 18278 112 18398 18394
intro 18399
mp 18280 18302 18400
intro 18401
mp 18283 18284 18402
intro 18403
mp 18273 18274 18404
intro 18405
intro 18406
spec 268 1 2807
spec 267 17 18408
s 18326
+ 18410 1
+ 239 1033
= 18411 18412
imp 18413 89
all 18414
imp 18415 89
s 18
+ 18417 1
+ 705 5
= 18418 18419
imp 18420 89
all 18421
imp 18422 89
= 169 705
imp 18424 89
all 18425
imp 18426 89
imp 18423 18427
spec 357 1 2807
spec 356 168 18429
spec 18428 920 18430
= 706 18412
imp 18432 89
all 18433
imp 18434 89
= 18411 705
imp 18436 89
all 18437
imp 18438 89
+ 17 975
s 18440
+ 18441 1
= 18442 707
imp 18443 89
all 18444
imp 18445 89
= 18442 5
imp 18447 89
all 18448
imp 18449 89
imp 3306 18450
imp 18446 18451
+ 168 920
+ 112 1258
s 18454
+ 18455 1
= 18456 17
imp 18457 89
all 18458
imp 18459 89
= 18456 5
imp 18461 89
all 18462
imp 18463 89
imp 108 18464
imp 18460 18465
all 18466
s 18325
spec 125 18468 2807
spec 18467 239 18469
spec 18452 18453 18470
= 18468 239
= 18410 1
imp 18473 18450
spec 110 18468 2807
spec 18474 239 18475
s 18278
s 18303
= 18478 193
refl 18477
law 18480
subst 18479 18278 112 18398 18481
+ 51 18320
= 1 18478
= 18478 1
+ 18320 51
+ 5 18357
+ 18487 51
= 18488 1
+ 51 18319
+ 1 18490
+ 5 287
= 18492 17467
spec 34 1 2807
spec 33 51 18494
spec 18493 18319 18495
+ 18319 51
+ 1 18497
+ 18357 51
+ 5 18499
= 18500 8
= 18499 1
+ 51 227
+ 17 18503
+ 112 287
+ 51 113
= 18505 18506
spec 18368 51 18369
spec 18507 227 18508
+ 227 51
+ 17 18510
+ 927 51
+ 112 18512
= 18513 113
spec 18329 51 18330
refl 18511
law 18516
subst 18514 18510 18503 18515 18517
spec 18382 51 18388
subst 18502 18511 18504 18518 18519
subst 18502 18504 18490 18509 18520
refl 18498
law 18522
subst 18501 18497 18490 18521 18523
+ 18487 1
+ 5 18380
= 18525 18526
spec 23 1 2807
spec 22 18319 18528
spec 18527 51 18529
subst 18489 18498 18491 18524 18530
subst 18489 18491 18483 18496 18531
s 18320
= 1 18488
+ 18320 0
s 18535
+ 18487 0
s 18537
= 18538 193
add0 18320
law 18540
refl 18536
law 18542
subst 18539 18535 18320 18541 18543
addS 18320 0
law 18545
subst 18489 18536 18533 18544 18546
refl 18486
law 18548
subst 18534 18486 18533 18547 18549
subst 18479 18278 18320 18396 18481
subst 18485 18533 18486 18550 18551
subst 18485 18486 18483 18532 18552
subst 18484 18477 18483 18553 18481
= 18410 193
refl 18468
law 18556
subst 18555 18325 18320 18334 18557
subst 18473 18533 18486 18550 18558
subst 18473 18486 18483 18532 18559
subst 18473 18483 18477 18554 18560
subst 18473 18477 239 18482 18561
mp 18472 18476 18562
mp 18439 18471 18563
+ 933 1
= 18565 18412
imp 18566 89
all 18567
imp 18568 89
= 706 933
imp 18570 89
all 18571
imp 18572 89
= 962 1940
imp 18574 89
all 18575
imp 18576 89
+ 1940 1
= 18578 5
imp 18579 89
all 18580
imp 18581 89
imp 18582 3306
imp 18577 18583
spec 8682 254 8685
spec 18584 18453 18585
= 928 127
imp 18587 89
all 18588
imp 18589 89
imp 18573 89
imp 18590 18591
mp 18573 2807 2807
intro 18593
intro 18594
mp 18592 2807 18595
intro 18596
dne 18597
mp 18573 18586 18598
= 254 18453
= 933 1
imp 18601 18582
spec 110 254 2807
spec 18602 18453 18603
+ 17 18319
+ 51 18605
= 1 18412
= 18412 1
+ 51 17
+ 18609 18319
+ 51 112
+ 18611 1
= 18612 18506
spec 17469 17 17470
spec 18613 18319 18614
+ 18609 920
+ 18611 1033
= 18617 18612
refl 18616
law 18619
subst 18618 920 18319 18331 18620
+ 1 1033
= 18412 18622
= 239 1
+ 17 51
spec 18348 51 18349
+ 112 51
= 1 18627
= 18627 1
+ 112 0
s 18630
= 18631 193
add0 17
law 18633
refl 13980
law 18635
subst 18632 13979 17 18634 18636
addS 17 0
law 18638
subst 18629 13980 168 18637 18639
refl 18625
law 18641
subst 18628 18625 168 18640 18642
subst 18624 18625 18609 18626 18643
refl 18453
law 18645
subst 18623 168 18609 18644 18646
subst 18608 18616 18610 18621 18647
subst 18608 18610 18606 18615 18648
subst 18607 18453 18606 18649 18646
* 18609 18609
* 18611 18611
= 18652 1
* 51 18609
* 17 18609
+ 18654 18655
* 51 18611
* 112 18611
+ 18657 18658
= 18659 1
+ 18609 18655
+ 18611 18658
= 18662 18612
= 18658 1
* 17 51
+ 18665 227
* 112 51
+ 18667 927
= 18668 18328
spec 53 17 2807
refl 18666
law 18671
subst 18669 18665 17 18670 18672
* 112 287
+ 18667 418
= 18674 18675
* 127 8
* 127 5
* 127 1
+ 18678 18679
= 18677 18680
all 18681
spec 74 17 2807
spec 18682 51 18683
spec 18676 17 18684
subst 18664 18666 18319 18673 18685
refl 18661
law 18687
subst 18663 18655 18319 18686 18688
+ 1 18658
= 18659 18690
= 18657 1
* 51 17
+ 288 18693
* 51 112
+ 288 18695
= 18696 1
+ 51 18693
+ 51 18695
= 18699 287
spec 56 17 2807
refl 18698
law 18702
subst 18700 18693 17 18701 18703
+ 1 18695
= 18696 18705
spec 56 51 2807
refl 18694
law 18708
subst 18706 288 51 18707 18709
subst 18697 18698 18609 18704 18710
* 51 287
+ 288 55
= 18712 18713
* 51 8
* 51 5
+ 18716 55
= 18715 18717
all 18718
spec 74 51 2807
spec 18719 51 18720
spec 18714 17 18721
subst 18692 18694 18609 18711 18722
refl 18656
law 18724
subst 18691 18654 18609 18723 18725
subst 18660 18661 18610 18689 18726
* 18611 1
+ 55 418
= 18728 18729
* 17465 1
+ 55 59
= 18731 18732
all 18733
spec 80 51 2807
spec 18734 17 18735
spec 18730 18609 18736
subst 18653 18656 18610 18727 18737
subst 18653 18610 18606 18615 18738
* 18609 168
* 18611 239
= 18741 18728
refl 18740
law 18743
subst 18742 168 18609 18644 18744
* 1 239
= 933 18746
refl 254
law 18748
subst 18747 168 18609 18644 18749
subst 18601 18740 18651 18745 18750
subst 18601 18651 18606 18739 18751
subst 18601 18606 18453 18650 18752
mp 18600 18604 18753
mp 18569 18599 18754
mp 18435 18564 18755
mp 18416 18431 18756
mp 373 18409 18757
mp 441 18407 18758
mp 18263 2807 18759
intro 18760
gen 18761
mp 107 18258 18762
intro 18763
dne 18764
mp 18255 2807 18765
intro 18766
spec 18253 1 2807
= 17 234
imp 219 18769
+ 1882 5
= 17 18771
imp 108 18772
imp 18773 89
imp 18770 18774
imp 18775 89
spec 16813 5 2807
= 1 2703
refl 234
law 18779
subst 18778 234 17 2807 18780
intro 18781
mp 18770 2807 18782
spec 15636 1 15641
mp 219 18784 2807
mp 108 18785 2807
mp 180 18164 18786
intro 18787
dne 18788
intro 18789
mp 18773 18783 18790
intro 18791
mp 18776 18777 18792
intro 18793
mp 16815 18768 18794
intro 18795
mp 18255 2807 18796
intro 18797
mp 18256 18767 18798
intro 18799
dne 18800
mp 18255 2807 18801
intro 18802
gen 18803
mp 313 18249 18804
intro 18805
dne 18806
mp 18243 2807 18807
intro 18808
gen 18809
mp 342 18242 18810
intro 18811
dne 18812
gen 18813
mp 1226 18241 18814
intro 18815
+ 5 1145
= 1244 18817
imp 18818 89
all 18819
imp 18820 89
* 1145 127
+ 18822 1547
+ 18823 112
= 1 666
* 1116 1
+ 18826 127
* 1145 519
* 1116 112
+ 18828 18829
+ 18830 127
= 18827 18831
= 1 659
= 1 1122
mp 1133 2807 2807
intro 18835
intro 18836
mp 1135 2807 18837
intro 18838
dne 18839
refl 1132
law 18841
subst 18834 1132 519 18840 18842
refl 519
law 18844
subst 18833 519 1132 18843 18845
* 1116 1122
+ 18847 127
= 18848 1
+ 127 127
+ 127 18850
+ 127 18851
+ 112 18852
+ 17 18853
+ 17 18854
= 1 18831
= 18831 1
+ 17 18852
+ 17 18858
+ 18859 112
+ 519 519
+ 519 18861
+ 519 18862
+ 112 18863
+ 112 18864
+ 18865 127
= 18866 1
+ 18858 112
+ 17 18868
+ 18864 127
+ 112 18870
= 18871 113
= 18870 1
+ 18852 112
+ 17 18874
+ 18863 127
+ 112 18876
= 18877 113
= 18876 1
+ 112 18851
+ 127 18880
+ 519 128
+ 127 1252
= 18882 18883
+ 659 8
+ 5 2665
= 18885 18886
all 18887
spec 34 127 2807
spec 18888 112 18889
spec 18884 18851 18890
+ 18851 112
+ 127 18892
+ 18862 127
+ 519 18894
= 18895 1252
= 18894 1
+ 112 18850
+ 127 18898
spec 18884 18850 18890
+ 18850 112
+ 127 18901
+ 18861 127
+ 519 18903
= 18904 1252
= 18903 1
+ 127 3145
spec 18884 127 18890
+ 127 2735
+ 519 3283
= 18910 1252
+ 1 519
= 1252 18912
spec 15 127 2807
spec 18913 112 18914
refl 18909
law 18916
subst 18911 2735 3145 18915 18917
+ 18861 1
+ 519 1252
= 18919 18920
+ 659 5
+ 18922 1
= 18923 18885
all 18924
spec 23 127 2807
spec 18925 127 18926
spec 18921 112 18927
subst 18906 18909 18907 18918 18928
subst 18906 18907 18898 18908 18929
refl 18902
law 18931
subst 18905 18901 18898 18930 18932
+ 18862 1
+ 519 18919
= 18934 18935
spec 18925 18850 18926
spec 18936 112 18937
subst 18897 18902 18899 18933 18938
subst 18897 18899 18880 18900 18939
refl 18893
law 18941
subst 18896 18892 18880 18940 18942
+ 18863 1
+ 519 18934
= 18944 18945
spec 18925 18851 18926
spec 18946 112 18947
subst 18879 18893 18881 18943 18948
subst 18879 18881 18853 18891 18949
refl 18875
law 18951
subst 18878 18874 18853 18950 18952
+ 18864 1
+ 112 18944
= 18954 18955
spec 18386 18852 18387
spec 18956 112 18957
subst 18873 18875 18854 18953 18958
refl 18869
law 18960
subst 18872 18868 18854 18959 18961
+ 18865 1
+ 112 18954
= 18963 18964
spec 18386 18858 18387
spec 18965 112 18966
subst 18867 18869 18855 18962 18967
+ 1 127
= 18831 18969
= 18830 1
+ 17 17
+ 18852 18972
+ 112 112
+ 18863 18974
= 18975 1
+ 17 18851
+ 17 18977
+ 127 18978
+ 112 18862
+ 112 18980
+ 519 18981
= 18982 1
+ 127 18977
+ 17 18984
+ 519 18980
+ 112 18986
= 18987 113
+ 519 113
+ 112 1252
= 18989 18990
spec 18888 17 18889
spec 18991 18851 18992
refl 18985
law 18994
subst 18988 18984 18858 18993 18995
spec 18991 18977 18992
subst 18983 18985 18859 18996 18997
+ 18851 18972
+ 127 18999
+ 18862 18974
+ 519 19001
= 19002 1252
= 19001 1
+ 17 18850
+ 17 19005
+ 127 19006
+ 112 18861
+ 112 19008
+ 519 19009
= 19010 1
+ 127 19005
+ 17 19012
+ 519 19008
+ 112 19014
= 19015 113
spec 18991 18850 18992
refl 19013
law 19018
subst 19016 19012 18977 19017 19019
spec 18991 19005 18992
subst 19011 19013 18978 19020 19021
+ 18850 18972
+ 127 19023
+ 18861 18974
+ 519 19025
= 19026 1252
= 19025 1
+ 17 1489
+ 127 19029
+ 112 8417
+ 519 19031
= 19032 1
+ 127 1489
+ 17 19034
+ 519 8417
+ 112 19036
= 19037 113
spec 18991 127 18992
refl 19035
law 19040
subst 19038 19034 19005 19039 19041
spec 18991 1489 18992
subst 19033 19035 19006 19042 19043
+ 127 18972
+ 127 19045
+ 519 18974
+ 519 19047
= 19048 1252
= 19047 1
+ 17 133
+ 519 112
+ 112 19052
= 19053 113
spec 18913 17 18914
refl 19051
law 19056
subst 19054 133 1489 19055 19057
spec 18991 17 18992
subst 19050 19051 19029 19058 19059
refl 19046
law 19061
subst 19049 19045 19029 19060 19062
spec 18921 18972 18927
subst 19028 19046 19030 19063 19064
subst 19028 19030 19006 19044 19065
refl 19024
law 19067
subst 19027 19023 19006 19066 19068
spec 18936 18972 18937
subst 19004 19024 19007 19069 19070
subst 19004 19007 18978 19022 19071
refl 19000
law 19073
subst 19003 18999 18978 19072 19074
spec 18946 18972 18947
subst 18976 19000 18979 19075 19076
subst 18976 18979 18859 18998 19077
+ 18852 1547
+ 18863 18829
= 19080 18944
= 18829 1
* 16566 17
* 16566 112
= 19084 1
+ 18693 18693
+ 18695 18695
= 19087 1
+ 17 18693
+ 112 18695
= 19090 113
refl 19089
law 19092
subst 19091 18693 17 18701 19093
= 19087 18705
refl 19086
law 19096
subst 19095 18693 17 18701 19097
subst 19088 19089 18972 19094 19098
* 16566 1
+ 55 55
= 19100 19101
spec 18734 51 18735
spec 19102 17 19103
subst 19085 19086 18972 19099 19104
* 1 112
= 18829 19106
refl 1547
law 19108
subst 19107 1116 16566 16585 19109
subst 19082 19083 18972 19105 19110
refl 19079
law 19112
subst 19081 1547 18972 19111 19113
+ 1 18829
= 18830 19115
= 18828 1
* 17447 127
* 17447 519
= 19119 1
* 51 127
* 17446 127
+ 19121 19122
* 51 519
* 17446 519
+ 19124 19125
= 19126 1
+ 127 19122
+ 519 19125
= 19129 1252
= 19125 1
* 16566 127
+ 19121 19132
* 16566 519
+ 19124 19134
= 19135 1
+ 127 19132
+ 519 19134
= 19138 1252
= 19134 1
+ 19121 19121
+ 19124 19124
= 19142 1
+ 127 19121
+ 519 19124
= 19145 1252
spec 56 127 2807
refl 19144
law 19148
subst 19146 19121 127 19147 19149
+ 1 19124
= 19142 19151
refl 19141
law 19153
subst 19152 19121 127 19147 19154
subst 19143 19144 18850 19150 19155
spec 19102 127 19103
subst 19140 19141 18850 19156 19157
refl 19137
law 19159
subst 19139 19132 18850 19158 19160
+ 1 19134
= 19135 19162
refl 19133
law 19164
subst 19163 19121 127 19147 19165
subst 19136 19137 18851 19161 19166
* 17446 1
+ 55 19100
= 19168 19169
spec 18734 16566 18735
spec 19170 127 19171
subst 19131 19133 18851 19167 19172
refl 19128
law 19174
subst 19130 19122 18851 19173 19175
+ 1 19125
= 19126 19177
refl 19123
law 19179
subst 19178 19121 127 19147 19180
subst 19127 19128 18852 19176 19181
* 17447 1
+ 55 19168
= 19183 19184
spec 18734 17446 18735
spec 19185 127 19186
subst 19120 19123 18852 19182 19187
* 1 519
= 18828 19189
refl 18822
law 19191
subst 19190 1145 17447 17550 19192
subst 19117 19118 18852 19188 19193
refl 18823
law 19195
subst 19116 18822 18852 19194 19196
subst 18971 19079 18973 19114 19197
subst 18971 18973 18859 19078 19198
refl 18824
law 19200
subst 18970 18823 18859 19199 19201
subst 18857 18860 18855 18968 19202
subst 18856 18824 18855 19203 19201
= 18848 18969
* 1116 1132
= 18847 1
* 16566 19005
* 16566 19008
= 19209 1
+ 19005 19005
+ 19008 19008
= 19212 1
+ 18850 19005
+ 17 19214
+ 18861 19008
+ 112 19216
= 19217 113
= 19216 1
+ 127 19012
+ 519 19014
= 19221 1252
refl 19220
law 19223
subst 19222 19012 18977 19017 19224
spec 18921 19005 18927
subst 19219 19220 18984 19225 19226
subst 19219 18984 18858 18993 19227
refl 19215
law 19229
subst 19218 19214 18858 19228 19230
+ 19008 1
+ 112 18919
= 19232 19233
spec 18386 18850 18387
spec 19234 19005 19235
subst 19213 19215 18859 19231 19236
* 51 19005
+ 19238 19238
* 51 19008
+ 19240 19240
= 19241 1
+ 19005 19238
+ 19008 19240
= 19244 19232
= 19240 1
* 51 18850
+ 18693 19247
* 51 18861
+ 18695 19249
= 19250 1
+ 17 19247
+ 112 19249
= 19253 113
= 19249 1
* 51 1252
+ 19124 55
= 19256 19257
spec 18719 127 18720
spec 19258 127 19259
subst 19255 19141 18850 19156 19260
refl 19252
law 19262
subst 19254 19247 18850 19261 19263
+ 1 19249
= 19250 19265
refl 19248
law 19267
subst 19266 18693 17 18701 19268
subst 19251 19252 19005 19264 19269
* 51 113
+ 18695 55
= 19271 19272
spec 18719 17 18720
spec 19273 18850 19274
subst 19246 19248 19005 19270 19275
refl 19243
law 19277
subst 19245 19238 19005 19276 19278
+ 1 19240
= 19241 19280
refl 19239
law 19282
subst 19281 19238 19005 19276 19283
subst 19242 19243 19211 19279 19284
spec 19102 19005 19103
subst 19210 19239 19211 19285 19286
subst 19210 19211 18859 19237 19287
* 16566 1132
* 16566 1122
= 19290 19100
= 1122 1
+ 18850 17
+ 18861 112
= 19294 1
+ 127 133
+ 519 19052
= 19297 1252
refl 19296
law 19299
subst 19298 133 1489 19055 19300
spec 18921 17 18927
subst 19295 19296 19034 19301 19302
subst 19295 19034 19005 19039 19303
= 1122 18347
= 1121 1
= 1121 19189
refl 1131
law 19308
subst 19307 1116 16566 16585 19309
subst 19306 19132 18850 19158 19310
subst 19305 1131 18850 19311 18842
subst 19292 19293 19005 19304 19312
refl 19289
law 19314
subst 19291 1132 19005 19313 19315
* 1 1122
= 18847 19317
refl 19206
law 19319
subst 19318 1116 16566 16585 19320
subst 19207 19289 19208 19316 19321
subst 19207 19208 18859 19288 19322
+ 19206 112
refl 19324
law 19325
subst 19205 19206 18859 19323 19326
subst 18849 18860 18855 18968 19327
subst 18849 18855 18824 19204 19328
subst 18832 1132 519 18846 19329
+ 1931 127
= 1 19331
mp 1123 2807 2807
intro 19333
intro 19334
mp 1125 2807 19335
intro 19336
dne 19337
refl 1122
law 19339
subst 19332 1122 659 19338 19340
subst 3188 1122 18824 19330 19341
refl 659
law 19343
subst 18825 659 18824 19342 19344
* 1144 127
+ 19346 1547
+ 112 1144
+ 19347 19348
+ 705 19349
+ 18824 1145
= 19350 19351
+ 18831 1145
= 962 19353
imp 19354 89
spec 19355 19349 2807
* 1144 519
+ 19357 18829
+ 127 1144
+ 19358 19359
+ 707 19360
= 19361 1
+ 51 18855
+ 51 19363
+ 51 19364
+ 51 19365
= 1 19353
= 19353 1
+ 18855 17447
+ 127 18863
+ 112 19370
+ 112 19371
+ 19372 17447
= 19373 1
+ 51 18854
+ 51 19375
+ 51 19376
+ 51 19377
+ 17 19378
+ 51 19371
+ 51 19380
+ 51 19381
+ 51 19382
+ 112 19383
= 19384 1
+ 17 19377
+ 51 19386
+ 112 19382
+ 51 19388
= 19389 287
= 19388 1
+ 17 19376
+ 51 19392
+ 112 19381
+ 51 19394
= 19395 287
= 19394 1
+ 17 19375
+ 51 19398
+ 112 19380
+ 51 19400
= 19401 287
spec 18507 18854 18508
refl 19399
law 19404
subst 19402 19398 19363 19403 19405
spec 18507 19375 18508
subst 19397 19399 19364 19406 19407
refl 19393
law 19409
subst 19396 19392 19364 19408 19410
spec 18507 19376 18508
subst 19391 19393 19365 19411 19412
refl 19387
law 19414
subst 19390 19386 19365 19413 19415
spec 18507 19377 18508
subst 19385 19387 19366 19416 19417
+ 18854 17447
+ 17 19419
+ 19371 17447
+ 112 19421
= 19422 113
= 19421 1
+ 51 18853
+ 51 19425
+ 51 19426
+ 51 19427
+ 17 19428
+ 51 19370
+ 51 19430
+ 51 19431
+ 51 19432
+ 112 19433
= 19434 1
+ 17 19427
+ 51 19436
+ 112 19432
+ 51 19438
= 19439 287
= 19438 1
+ 17 19426
+ 51 19442
+ 112 19431
+ 51 19444
= 19445 287
= 19444 1
+ 17 19425
+ 51 19448
+ 112 19430
+ 51 19450
= 19451 287
spec 18507 18853 18508
refl 19449
law 19454
subst 19452 19448 19375 19453 19455
spec 18507 19425 18508
subst 19447 19449 19376 19456 19457
refl 19443
law 19459
subst 19446 19442 19376 19458 19460
spec 18507 19426 18508
subst 19441 19443 19377 19461 19462
refl 19437
law 19464
subst 19440 19436 19377 19463 19465
spec 18507 19427 18508
subst 19435 19437 19378 19466 19467
+ 18853 17447
+ 17 19469
+ 19370 17447
+ 112 19471
= 19472 113
= 19471 1
+ 51 18852
+ 51 19475
+ 51 19476
+ 51 19477
+ 112 19478
+ 51 18863
+ 51 19480
+ 51 19481
+ 51 19482
+ 127 19483
= 19484 1
+ 112 19477
+ 51 19486
+ 127 19482
+ 51 19488
= 19489 287
= 19488 1
+ 112 19476
+ 51 19492
+ 127 19481
+ 51 19494
= 19495 287
= 19494 1
+ 112 19475
+ 51 19498
+ 127 19480
+ 51 19500
= 19501 287
+ 127 287
+ 51 128
= 19503 19504
+ 519 8
+ 5 1252
= 19506 19507
all 19508
spec 34 112 2807
spec 19509 51 19510
spec 19505 18852 19511
refl 19499
law 19513
subst 19502 19498 19425 19512 19514
spec 19505 19475 19511
subst 19497 19499 19426 19515 19516
refl 19493
law 19518
subst 19496 19492 19426 19517 19519
spec 19505 19476 19511
subst 19491 19493 19427 19520 19521
refl 19487
law 19523
subst 19490 19486 19427 19522 19524
spec 19505 19477 19511
subst 19485 19487 19428 19525 19526
+ 18852 17447
+ 112 19528
+ 18863 17447
+ 127 19530
= 19531 128
= 19530 1
+ 51 18851
+ 51 19534
+ 51 19535
+ 51 19536
+ 127 19537
+ 51 18862
+ 51 19539
+ 51 19540
+ 51 19541
+ 519 19542
= 19543 1
+ 127 19536
+ 51 19545
+ 519 19541
+ 51 19547
= 19548 287
= 19547 1
+ 127 19535
+ 51 19551
+ 519 19540
+ 51 19553
= 19554 287
= 19553 1
+ 127 19534
+ 51 19557
+ 519 19539
+ 51 19559
= 19560 287
+ 519 287
+ 51 1252
= 19562 19563
spec 18888 51 18889
spec 19564 18851 19565
refl 19558
law 19567
subst 19561 19557 19475 19566 19568
spec 19564 19534 19565
subst 19556 19558 19476 19569 19570
refl 19552
law 19572
subst 19555 19551 19476 19571 19573
spec 19564 19535 19565
subst 19550 19552 19477 19574 19575
refl 19546
law 19577
subst 19549 19545 19477 19576 19578
spec 19564 19536 19565
subst 19544 19546 19478 19579 19580
+ 18851 17447
+ 127 19582
+ 18862 17447
+ 519 19584
= 19585 1252
= 19584 1
+ 51 18850
+ 51 19588
+ 51 19589
+ 51 19590
+ 127 19591
+ 51 18861
+ 51 19593
+ 51 19594
+ 51 19595
+ 519 19596
= 19597 1
+ 127 19590
+ 51 19599
+ 519 19595
+ 51 19601
= 19602 287
= 19601 1
+ 127 19589
+ 51 19605
+ 519 19594
+ 51 19607
= 19608 287
= 19607 1
+ 127 19588
+ 51 19611
+ 519 19593
+ 51 19613
= 19614 287
spec 19564 18850 19565
refl 19612
law 19617
subst 19615 19611 19534 19616 19618
spec 19564 19588 19565
subst 19610 19612 19535 19619 19620
refl 19606
law 19622
subst 19609 19605 19535 19621 19623
spec 19564 19589 19565
subst 19604 19606 19536 19624 19625
refl 19600
law 19627
subst 19603 19599 19536 19626 19628
spec 19564 19590 19565
subst 19598 19600 19537 19629 19630
+ 18850 17447
+ 127 19632
+ 18861 17447
+ 519 19634
= 19635 1252
= 19634 1
+ 51 127
+ 51 19638
+ 51 19639
+ 51 19640
+ 127 19641
+ 51 519
+ 51 19643
+ 51 19644
+ 51 19645
+ 519 19646
= 19647 1
+ 127 19640
+ 51 19649
+ 519 19645
+ 51 19651
= 19652 287
= 19651 1
+ 127 19639
+ 51 19655
+ 519 19644
+ 51 19657
= 19658 287
= 19657 1
+ 127 19638
+ 51 19661
+ 519 19643
+ 51 19663
= 19664 287
spec 19564 127 19565
refl 19662
law 19667
subst 19665 19661 19588 19666 19668
spec 19564 19638 19565
subst 19660 19662 19589 19669 19670
refl 19656
law 19672
subst 19659 19655 19589 19671 19673
spec 19564 19639 19565
subst 19654 19656 19590 19674 19675
refl 19650
law 19677
subst 19653 19649 19590 19676 19678
spec 19564 19640 19565
subst 19648 19650 19591 19679 19680
+ 127 17447
+ 127 19682
+ 519 17447
+ 519 19684
= 19685 1252
= 19684 1
+ 127 17446
+ 51 19688
+ 519 17446
+ 51 19690
= 19691 287
= 19690 1
+ 127 16566
+ 51 19694
+ 519 16566
+ 51 19696
= 19697 287
= 19696 1
+ 127 51
+ 51 19700
+ 519 51
+ 51 19702
= 19703 287
spec 18913 51 18914
refl 19701
law 19706
subst 19704 19700 19638 19705 19707
spec 19564 51 19565
subst 19699 19701 19639 19708 19709
refl 19695
law 19711
subst 19698 19694 19639 19710 19712
spec 19564 16566 19565
subst 19693 19695 19640 19713 19714
refl 19689
law 19716
subst 19692 19688 19640 19715 19717
spec 19564 17446 19565
subst 19687 19689 19641 19718 19719
refl 19683
law 19721
subst 19686 19682 19641 19720 19722
spec 18921 17447 18927
subst 19637 19683 19642 19723 19724
subst 19637 19642 19591 19681 19725
refl 19633
law 19727
subst 19636 19632 19591 19726 19728
spec 18936 17447 18937
subst 19587 19633 19592 19729 19730
subst 19587 19592 19537 19631 19731
refl 19583
law 19733
subst 19586 19582 19537 19732 19734
spec 18946 17447 18947
subst 19533 19583 19538 19735 19736
subst 19533 19538 19478 19581 19737
refl 19529
law 19739
subst 19532 19528 19478 19738 19740
+ 19370 1
+ 127 18944
= 19742 19743
+ 622 1
= 19745 19506
all 19746
spec 23 112 2807
spec 19747 18852 19748
spec 19744 17447 19749
subst 19474 19529 19479 19741 19750
subst 19474 19479 19428 19527 19751
refl 19470
law 19753
subst 19473 19469 19428 19752 19754
+ 19371 1
+ 112 19742
= 19756 19757
spec 18386 18853 18387
spec 19758 17447 19759
subst 19424 19470 19429 19755 19760
subst 19424 19429 19378 19468 19761
refl 19420
law 19763
subst 19423 19419 19378 19762 19764
+ 19372 1
+ 112 19756
= 19766 19767
spec 18386 18854 18387
spec 19768 17447 19769
subst 19374 19420 19379 19765 19770
subst 19374 19379 19366 19418 19771
+ 18855 1145
+ 19372 1145
= 19774 19766
refl 19773
law 19776
subst 19775 1145 17447 17550 19777
+ 1 1145
= 19353 19779
refl 19351
law 19781
subst 19780 18824 18855 19203 19782
subst 19368 19773 19369 19778 19783
subst 19368 19369 19366 19772 19784
subst 19367 19351 19366 19785 19782
+ 17 18880
+ 17 19787
+ 51 19788
+ 51 19789
+ 51 19790
+ 19638 19791
+ 127 18862
+ 112 19793
+ 112 19794
+ 51 19795
+ 51 19796
+ 51 19797
+ 19643 19798
= 19799 1
+ 127 19791
+ 51 19801
+ 519 19798
+ 51 19803
= 19804 287
= 19803 1
+ 127 19790
+ 51 19807
+ 519 19797
+ 51 19809
= 19810 287
= 19809 1
+ 127 19789
+ 51 19813
+ 519 19796
+ 51 19815
= 19816 287
= 19815 1
+ 127 19788
+ 51 19819
+ 519 19795
+ 51 19821
= 19822 287
= 19821 1
+ 127 19787
+ 17 19825
+ 519 19794
+ 112 19827
= 19828 113
= 19827 1
+ 17 18881
+ 519 19793
+ 112 19832
= 19833 113
refl 19831
law 19835
subst 19834 18881 18853 18891 19836
spec 18991 18880 18992
subst 19830 19831 18854 19837 19838
refl 19826
law 19840
subst 19829 19825 18854 19839 19841
spec 18991 19787 18992
subst 19824 19826 18855 19842 19843
refl 19820
law 19845
subst 19823 19819 18855 19844 19846
spec 19564 19788 19565
subst 19818 19820 19363 19847 19848
refl 19814
law 19850
subst 19817 19813 19363 19849 19851
spec 19564 19789 19565
subst 19812 19814 19364 19852 19853
refl 19808
law 19855
subst 19811 19807 19364 19854 19856
spec 19564 19790 19565
subst 19806 19808 19365 19857 19858
refl 19802
law 19860
subst 19805 19801 19365 19859 19861
+ 19643 1
= 19863 19563
spec 17469 127 17470
spec 19864 19791 19865
subst 19800 19802 19366 19862 19866
+ 19638 19349
+ 19643 19360
= 19869 19863
= 19360 1
+ 51 18611
+ 51 19872
+ 18978 19873
+ 18981 19640
= 19875 1
+ 51 19787
+ 51 19877
+ 51 19878
+ 17 19879
+ 51 19794
+ 51 19881
+ 51 19882
+ 112 19883
= 19884 1
+ 17 19878
+ 51 19886
+ 112 19882
+ 51 19888
= 19889 287
= 19888 1
+ 17 19877
+ 51 19892
+ 112 19881
+ 51 19894
= 19895 287
spec 18507 19787 18508
refl 19893
law 19898
subst 19896 19892 19789 19897 19899
spec 18507 19877 18508
subst 19891 19893 19790 19900 19901
refl 19887
law 19903
subst 19890 19886 19790 19902 19904
spec 18507 19878 18508
subst 19885 19887 19791 19905 19906
+ 18977 19873
+ 17 19908
+ 18980 19640
+ 112 19910
= 19911 113
= 19910 1
+ 51 18880
+ 51 19914
+ 51 19915
+ 17 19916
+ 51 19793
+ 51 19918
+ 51 19919
+ 112 19920
= 19921 1
+ 17 19915
+ 51 19923
+ 112 19919
+ 51 19925
= 19926 287
= 19925 1
+ 17 19914
+ 51 19929
+ 112 19918
+ 51 19931
= 19932 287
spec 18507 18880 18508
refl 19930
law 19935
subst 19933 19929 19877 19934 19936
spec 18507 19914 18508
subst 19928 19930 19878 19937 19938
refl 19924
law 19940
subst 19927 19923 19878 19939 19941
spec 18507 19915 18508
subst 19922 19924 19879 19942 19943
+ 18851 19873
+ 17 19945
+ 18862 19640
+ 112 19947
= 19948 113
= 19947 1
+ 51 18898
+ 51 19951
+ 51 19952
+ 127 19953
+ 127 18861
+ 51 19955
+ 51 19956
+ 51 19957
+ 519 19958
= 19959 1
+ 127 19952
+ 51 19961
+ 519 19957
+ 51 19963
= 19964 287
= 19963 1
+ 127 19951
+ 51 19967
+ 519 19956
+ 51 19969
= 19970 287
= 19969 1
+ 51 18899
+ 519 19955
+ 51 19974
= 19975 287
refl 19973
law 19977
subst 19976 18899 18880 18900 19978
spec 19564 18898 19565
subst 19972 19973 19914 19979 19980
refl 19968
law 19982
subst 19971 19967 19914 19981 19983
spec 19564 19951 19565
subst 19966 19968 19915 19984 19985
refl 19962
law 19987
subst 19965 19961 19915 19986 19988
spec 19564 19952 19565
subst 19960 19962 19916 19989 19990
+ 18850 19873
+ 127 19992
+ 18861 19640
+ 519 19994
= 19995 1252
= 19994 1
+ 51 3145
+ 51 19998
+ 51 19999
+ 127 20000
+ 127 519
+ 51 20002
+ 51 20003
+ 51 20004
+ 519 20005
= 20006 1
+ 127 19999
+ 51 20008
+ 519 20004
+ 51 20010
= 20011 287
= 20010 1
+ 127 19998
+ 51 20014
+ 519 20003
+ 51 20016
= 20017 287
= 20016 1
+ 51 18907
+ 519 20002
+ 51 20021
= 20022 287
refl 20020
law 20024
subst 20023 18907 18898 18908 20025
spec 19564 3145 19565
subst 20019 20020 19951 20026 20027
refl 20015
law 20029
subst 20018 20014 19951 20028 20030
spec 19564 19998 19565
subst 20013 20015 19952 20031 20032
refl 20009
law 20034
subst 20012 20008 19952 20033 20035
spec 19564 19999 19565
subst 20007 20009 19953 20036 20037
+ 127 19873
+ 127 20039
+ 519 19640
+ 519 20041
= 20042 1252
= 20041 1
+ 127 19872
+ 51 20045
+ 519 19639
+ 51 20047
= 20048 287
= 20047 1
+ 127 18611
+ 51 20051
+ 519 19638
+ 51 20053
= 20054 287
= 20053 1
+ 51 2735
+ 51 3283
= 20058 287
refl 20057
law 20060
subst 20059 2735 3145 18915 20061
spec 19564 112 19565
subst 20056 20057 19998 20062 20063
refl 20052
law 20065
subst 20055 20051 19998 20064 20066
spec 19564 18611 19565
subst 20050 20052 19999 20067 20068
refl 20046
law 20070
subst 20049 20045 19999 20069 20071
spec 19564 19872 19565
subst 20044 20046 20000 20072 20073
refl 20040
law 20075
subst 20043 20039 20000 20074 20076
spec 18921 19873 18927
subst 19997 20040 20001 20077 20078
subst 19997 20001 19953 20038 20079
refl 19993
law 20081
subst 19996 19992 19953 20080 20082
spec 18936 19873 18937
subst 19950 19993 19954 20083 20084
subst 19950 19954 19916 19991 20085
refl 19946
law 20087
subst 19949 19945 19916 20086 20088
+ 18980 1
+ 112 18934
= 20090 20091
spec 18386 18851 18387
spec 20092 19873 20093
subst 19913 19946 19917 20089 20094
subst 19913 19917 19879 19944 20095
refl 19909
law 20097
subst 19912 19908 19879 20096 20098
+ 18981 1
+ 112 20090
= 20100 20101
spec 18386 18977 18387
spec 20102 19873 20103
subst 19876 19909 19880 20099 20104
subst 19876 19880 19791 19907 20105
+ 18978 19348
+ 18981 19359
= 20108 20100
= 19359 1
+ 112 17446
= 19688 1
+ 112 16566
+ 51 20113
= 19695 287
= 19694 1
+ 51 18627
= 19701 287
= 128 18969
spec 15 112 2807
spec 20119 51 20120
refl 20117
law 20122
subst 20118 18627 18611 20121 20123
spec 19505 51 19511
subst 20116 20117 19872 20124 20125
refl 20114
law 20127
subst 20115 20113 19872 20126 20128
spec 19505 16566 19511
subst 20112 20114 19873 20129 20130
= 19359 128
refl 19348
law 20133
subst 20132 1144 17446 17545 20134
subst 20110 20111 19873 20131 20135
refl 20107
law 20137
subst 20109 19348 19873 20136 20138
+ 1 19359
= 19360 20140
= 19358 1
+ 18851 1547
+ 18862 18829
= 20144 18934
refl 20143
law 20146
subst 20145 1547 18972 19111 20147
= 19358 19115
= 19357 1
= 19357 19189
refl 19346
law 20152
subst 20151 1144 17446 17545 20153
subst 20150 19122 18851 19173 20154
refl 19347
law 20156
subst 20149 19346 18851 20155 20157
subst 20142 20143 18999 20148 20158
subst 20142 18999 18978 19072 20159
refl 19349
law 20161
subst 20141 19347 18978 20160 20162
subst 19871 20107 19874 20139 20163
subst 19871 19874 19791 20106 20164
refl 19868
law 20166
subst 19870 19349 19791 20165 20167
+ 1 19360
= 19361 20169
= 707 1
= 1 19702
= 19702 1
+ 127 0
s 20174
+ 519 0
s 20176
= 20177 193
add0 127
law 20179
refl 20175
law 20181
subst 20178 20174 127 20180 20182
addS 127 0
law 20184
subst 20173 20175 705 20183 20185
refl 19700
law 20187
subst 20172 19700 705 20186 20188
subst 20171 19700 19638 19705 20189
refl 19350
law 20191
subst 20170 705 19638 20190 20192
subst 19362 19868 19792 20168 20193
subst 19362 19792 19366 19867 20194
subst 19362 19366 19351 19786 20195
mp 19352 19356 20196
intro 20197
subst 18821 18824 659 19345 20198
mp 1150 2807 20199
= 240 1243
imp 20201 89
all 20202
imp 20203 89
imp 3312 1087
imp 20204 20205
spec 8481 705 8484
spec 20206 1161 20207
imp 121 16184
spec 175 5 2807
spec 20209 127 20210
imp 3336 89
imp 3379 20212
+ 233 112
= 1 20214
imp 8474 20215
= 25 127
imp 20217 89
all 20218
imp 20219 89
imp 20220 18304
imp 20221 89
imp 20216 20222
imp 20223 89
imp 779 200
imp 20225 89
imp 20224 20226
all 20227
spec 1114 5 2807
spec 20228 1 20229
spec 1112 127 20230
mp 1143 20231 2807
mp 3379 2807 2807
intro 20233
intro 20234
mp 20213 20232 20235
intro 20236
dne 20237
mp 3379 20211 20238
mp 15531 20208 20239
mp 1150 20240 20199
mp 1154 2807 20241
= 7 707
imp 20243 89
all 20244
imp 20245 89
imp 3312 186
imp 15653 20247
spec 15639 705 15640
spec 20248 1161 20249
spec 175 1 2807
spec 174 127 20251
mp 3336 2807 2807
intro 20253
intro 20254
mp 20213 20232 20255
intro 20256
dne 20257
mp 3336 20252 20258
mp 20246 20250 20259
mp 1150 20260 20199
mp 1158 2807 20261
= 1146 1
+ 18830 1
+ 20264 1145
= 20265 17672
= 1 127
refl 112
law 20268
subst 20267 112 0 2807 20269
+ 18828 18826
+ 20271 0
+ 20272 1145
= 20273 17672
= 1 112
refl 17
law 20276
subst 20275 17 0 2807 20277
* 1116 0
+ 18828 20279
+ 20280 0
+ 20281 1145
= 20282 1
= 1 17672
= 17672 1
+ 18852 1145
+ 18863 1145
= 20287 18944
refl 20286
law 20289
subst 20288 1145 17447 17550 20290
= 17672 19779
= 17671 1
* 16566 18850
* 16566 18861
= 20295 1
+ 18850 18850
spec 18921 18850 18927
+ 19247 19247
+ 19249 19249
= 20300 1
+ 18850 19247
+ 18861 19249
= 20303 18919
refl 20302
law 20305
subst 20304 19247 18850 19261 20306
= 20300 19265
refl 20299
law 20309
subst 20308 19247 18850 19261 20310
subst 20301 20302 20297 20307 20311
spec 19102 18850 19103
subst 20296 20299 20297 20312 20313
subst 20296 20297 18852 20298 20314
* 16566 1131
* 16566 1121
= 20317 19100
refl 20316
law 20319
subst 20318 1131 18850 19311 20320
* 1 1121
= 17671 20322
refl 1162
law 20324
subst 20323 1116 16566 16585 20325
subst 20293 20316 20294 20321 20326
subst 20293 20294 18852 20315 20327
refl 1163
law 20329
subst 20292 1162 18852 20328 20330
subst 20285 20286 19528 20291 20331
subst 20285 19528 19478 19738 20332
subst 20284 1163 19478 20333 20330
= 20282 19779
+ 18822 20279
+ 20336 0
= 20281 1
+ 18852 0
add0 18852
law 20340
+ 1 0
= 20281 20342
= 20280 1
+ 18852 20279
+ 18863 20279
= 20346 18944
= 20279 1
* 16566 0
mul0 16566
law 20350
* 1 0
= 20279 20352
refl 20279
law 20354
subst 20353 1116 16566 16585 20355
subst 20348 20349 0 20351 20356
refl 20345
law 20358
subst 20347 20279 0 20357 20359
+ 1 20279
= 20280 20361
refl 20336
law 20363
subst 20362 18822 18852 19194 20364
subst 20344 20345 20339 20360 20365
subst 20344 20339 18852 20341 20366
refl 20337
law 20368
subst 20343 20336 18852 20367 20369
subst 20338 20339 18852 20341 20370
+ 20337 1145
refl 20372
law 20373
subst 20335 20337 18852 20371 20374
subst 20283 20286 19528 20291 20375
subst 20283 19528 19478 19738 20376
subst 20283 19478 1163 20334 20377
subst 20274 0 17 20278 20378
subst 20266 0 112 20270 20379
= 1146 19779
refl 1161
law 20382
subst 20381 659 18824 19342 20383
subst 20263 19351 1163 20380 20384
intro 20385
intro 20386
mp 1166 2807 20387
= 20265 17678
= 20273 17678
subst 20275 17 51 2807 20277
* 1116 51
+ 18828 20392
+ 20393 0
+ 20394 1145
= 20395 1
+ 51 19478
+ 51 20397
= 1 17678
= 17678 1
+ 19476 17447
+ 19481 17447
= 20402 1
+ 19475 17447
+ 51 20404
+ 19480 17447
+ 51 20406
= 20407 287
= 20406 1
+ 51 19528
+ 51 19530
= 20411 287
refl 20410
law 20413
subst 20412 19528 19478 19738 20414
+ 19480 1
+ 51 18944
= 20416 20417
spec 17469 18852 17470
spec 20418 17447 20419
subst 20409 20410 20397 20415 20420
refl 20405
law 20422
subst 20408 20404 20397 20421 20423
+ 19481 1
+ 51 20416
= 20425 20426
spec 17469 19475 17470
spec 20427 17447 20428
subst 20403 20405 20398 20424 20429
+ 19476 1145
+ 19481 1145
= 20432 20425
refl 20431
law 20434
subst 20433 1145 17447 17550 20435
= 17678 19779
= 17677 1
* 16566 19588
* 16566 19593
= 20440 1
+ 19588 19588
+ 19593 19593
= 20443 1
+ 18850 19588
+ 51 20445
+ 18861 19593
+ 51 20447
= 20448 287
= 20447 1
+ 127 19611
+ 519 19613
= 20452 1252
refl 20451
law 20454
subst 20453 19611 19534 19616 20455
spec 18921 19588 18927
subst 20450 20451 19557 20456 20457
subst 20450 19557 19475 19566 20458
refl 20446
law 20460
subst 20449 20445 19475 20459 20461
+ 19593 1
+ 51 18919
= 20463 20464
spec 17469 18850 17470
spec 20465 19588 20466
subst 20444 20446 19476 20462 20467
* 51 19588
+ 20469 20469
* 51 19593
+ 20471 20471
= 20472 1
+ 19588 20469
+ 19593 20471
= 20475 20463
= 20471 1
+ 288 19247
+ 288 19249
= 20479 1
+ 51 19247
+ 51 19249
= 20482 287
refl 20481
law 20484
subst 20483 19247 18850 19261 20485
= 20479 19265
refl 20478
law 20488
subst 20487 288 51 18707 20489
subst 20480 20481 19588 20486 20490
spec 18714 18850 18721
subst 20477 20478 19588 20491 20492
refl 20474
law 20494
subst 20476 20469 19588 20493 20495
+ 1 20471
= 20472 20497
refl 20470
law 20499
subst 20498 20469 19588 20493 20500
subst 20473 20474 20442 20496 20501
spec 19102 19588 19103
subst 20441 20470 20442 20502 20503
subst 20441 20442 19476 20468 20504
* 16566 1168
* 16566 17676
= 20507 19100
= 17676 1
+ 18850 51
+ 18861 51
= 20511 1
+ 127 19700
+ 519 19702
= 20514 1252
refl 20513
law 20516
subst 20515 19700 19638 19705 20517
spec 18921 51 18927
subst 20512 20513 19661 20518 20519
subst 20512 19661 19588 19666 20520
+ 1 51
= 17676 20522
refl 1168
law 20524
subst 20523 1131 18850 19311 20525
subst 20509 20510 19588 20521 20526
refl 20506
law 20528
subst 20508 1168 19588 20527 20529
* 1 17676
= 17677 20531
refl 1169
law 20533
subst 20532 1116 16566 16585 20534
subst 20438 20506 20439 20530 20535
subst 20438 20439 19476 20505 20536
refl 1170
law 20538
subst 20437 1169 19476 20537 20539
subst 20400 20431 20401 20436 20540
subst 20400 20401 20398 20430 20541
subst 20399 1170 20398 20542 20539
= 20395 19779
+ 18822 20392
+ 20545 0
= 20394 1
+ 19476 0
add0 19476
law 20549
= 20394 20342
= 20393 1
+ 18852 16566
+ 18863 16566
= 20554 1
+ 18851 16566
+ 127 20556
+ 18862 16566
+ 519 20558
= 20559 1252
= 20558 1
+ 18850 16566
+ 127 20562
+ 18861 16566
+ 519 20564
= 20565 1252
= 20564 1
+ 127 19694
+ 519 19696
= 20569 1252
refl 20568
law 20571
subst 20570 19694 19639 19710 20572
spec 18921 16566 18927
subst 20567 20568 19655 20573 20574
subst 20567 19655 19589 19671 20575
refl 20563
law 20577
subst 20566 20562 19589 20576 20578
spec 18936 16566 18937
subst 20561 20563 19605 20579 20580
subst 20561 19605 19535 19621 20581
refl 20557
law 20583
subst 20560 20556 19535 20582 20584
spec 18946 16566 18947
subst 20555 20557 19551 20585 20586
subst 20555 19551 19476 19571 20587
+ 18852 20392
+ 18863 20392
= 20590 18944
= 20392 1
* 16566 51
= 20593 1
+ 288 288
= 20595 1
+ 51 288
= 20597 287
refl 20597
law 20599
subst 20598 288 51 18707 20600
+ 1 288
= 20595 20602
refl 20595
law 20604
subst 20603 288 51 18707 20605
subst 20596 20597 16566 20601 20606
spec 19102 51 19103
subst 20594 20595 16566 20607 20608
= 20392 52
refl 20392
law 20611
subst 20610 1116 16566 16585 20612
subst 20592 20593 16566 20609 20613
refl 20589
law 20615
subst 20591 20392 16566 20614 20616
+ 1 20392
= 20393 20618
refl 20545
law 20620
subst 20619 18822 18852 19194 20621
subst 20552 20589 20553 20617 20622
subst 20552 20553 19476 20588 20623
refl 20546
law 20625
subst 20551 20545 19476 20624 20626
subst 20547 20548 19476 20550 20627
+ 20546 1145
refl 20629
law 20630
subst 20544 20546 19476 20628 20631
subst 20396 20431 20401 20436 20632
subst 20396 20401 20398 20430 20633
subst 20396 20398 1170 20543 20634
subst 20390 51 17 20391 20635
subst 20389 0 112 20270 20636
subst 20263 19351 1170 20637 20384
intro 20638
intro 20639
mp 1173 2807 20640
= 20265 17684
subst 20267 112 51 2807 20269
+ 20271 51
+ 20644 1145
= 20645 17684
+ 20280 51
+ 20647 1145
= 20648 1
= 1 17684
= 17684 1
+ 19475 1145
+ 19480 1145
= 20653 20416
refl 20652
law 20655
subst 20654 1145 17447 17550 20656
= 17684 19779
= 17683 1
+ 18852 51
+ 18863 51
= 20661 1
+ 18851 51
+ 127 20663
+ 18862 51
+ 519 20665
= 20666 1252
= 20665 1
+ 127 20510
+ 519 20511
= 20670 1252
refl 20669
law 20672
subst 20671 20510 19588 20521 20673
spec 18936 51 18937
subst 20668 20669 19611 20674 20675
subst 20668 19611 19534 19616 20676
refl 20664
law 20678
subst 20667 20663 19534 20677 20679
spec 18946 51 18947
subst 20662 20664 19557 20680 20681
subst 20662 19557 19475 19566 20682
= 17683 20522
refl 1175
law 20685
subst 20684 1162 18852 20328 20686
subst 20659 20660 19475 20683 20687
refl 1176
law 20689
subst 20658 1175 19475 20688 20690
subst 20651 20652 20404 20657 20691
subst 20651 20404 20397 20421 20692
subst 20650 1176 20397 20693 20690
= 20648 19779
+ 20336 51
= 20647 1
= 20647 20522
refl 20696
law 20699
subst 20698 20336 18852 20367 20700
subst 20697 20660 19475 20683 20701
+ 20696 1145
refl 20703
law 20704
subst 20695 20696 19475 20702 20705
subst 20649 20652 20404 20657 20706
subst 20649 20404 20397 20421 20707
subst 20649 20397 1176 20694 20708
subst 20646 0 17 20278 20709
subst 20642 51 112 20643 20710
subst 20263 19351 1176 20711 20384
intro 20712
intro 20713
mp 1179 2807 20714
= 20265 17689
= 20645 17689
+ 20393 51
+ 20718 1145
= 20719 1
+ 51 20398
= 1 17689
= 17689 1
+ 19477 17447
+ 19482 17447
= 20725 1
+ 51 20401
+ 51 20402
= 20728 287
refl 20727
law 20730
subst 20729 20401 20398 20430 20731
+ 19482 1
+ 51 20425
= 20733 20734
spec 17469 19476 17470
spec 20735 17447 20736
subst 20726 20727 20721 20732 20737
+ 19477 1145
+ 19482 1145
= 20740 20733
refl 20739
law 20742
subst 20741 1145 17447 17550 20743
= 17689 19779
= 17688 1
+ 19476 51
+ 19481 51
= 20748 1
+ 19475 51
+ 51 20750
+ 19480 51
+ 51 20752
= 20753 287
= 20752 1
+ 51 20660
+ 51 20661
= 20757 287
refl 20756
law 20759
subst 20758 20660 19475 20683 20760
spec 20418 51 20419
subst 20755 20756 19476 20761 20762
refl 20751
law 20764
subst 20754 20750 19476 20763 20765
spec 20427 51 20428
subst 20749 20751 19477 20766 20767
= 17688 20522
refl 1180
law 20770
subst 20769 1169 19476 20537 20771
subst 20746 20747 19477 20768 20772
refl 1181
law 20774
subst 20745 1180 19477 20773 20775
subst 20723 20739 20724 20744 20776
subst 20723 20724 20721 20738 20777
subst 20722 1181 20721 20778 20775
= 20719 19779
+ 20545 51
= 20718 1
= 20718 20522
refl 20781
law 20784
subst 20783 20545 19476 20624 20785
subst 20782 20747 19477 20768 20786
+ 20781 1145
refl 20788
law 20789
subst 20780 20781 19477 20787 20790
subst 20720 20739 20724 20744 20791
subst 20720 20724 20721 20738 20792
subst 20720 20721 1181 20779 20793
subst 20717 51 17 20391 20794
subst 20716 51 112 20643 20795
subst 20263 19351 1181 20796 20384
intro 20797
intro 20798
mp 1184 20715 20799
intro 20800
mp 1187 20641 20801
intro 20802
mp 1190 20388 20803
intro 20804
mp 1193 20262 20805
intro 20806
mp 1196 20242 20807
intro 20808
mp 1199 20200 20809
intro 20810
intro 20811
intro 20812
intro 20813
gen 20814
gen 20815
gen 20816
gen 20817
gen 20818
gen 20819
gen 20820
mp 1212 18816 20821
intro 20822
imp 354 89
= 1 5
mp 923 2807 2807
intro 20826
intro 20827
mp 925 2807 20828
intro 20829
dne 20830
imp 8478 89
imp 20832 518
spec 225 17 2807
spec 20833 5 20834
mp 20824 20835 2807
mp 530 20831 20836
refl 1
law 20838
subst 20825 1 921 20837 20839
+ 17 2703
= 20841 921
= 113 1034
imp 20843 89
spec 20844 2703 2807
+ 112 18309
= 20846 1
+ 5 18319
= 1034 1
+ 18319 5
+ 18357 17
= 20851 1
+ 5 227
+ 17 20853
+ 112 25
+ 17 113
= 20855 20856
spec 18368 5 18369
spec 20857 227 20858
= 20846 113
spec 18329 5 18330
refl 20841
law 20862
subst 20860 2703 20853 20861 20863
spec 18382 5 18388
subst 20852 20841 20854 20864 20865
subst 20852 20854 20848 20859 20866
= 1034 42
refl 921
law 20869
subst 20868 920 18319 18331 20870
subst 20849 20850 20848 20867 20871
subst 1055 921 20848 20872 20870
subst 20847 20854 20848 20859 20864
subst 20847 20848 921 20873 20874
mp 20842 20845 20875
intro 20876
subst 779 921 1 20840 20877
mp 121 2807 20878
+ 5 920
= 20880 921
= 25 1034
imp 20882 89
spec 20883 920 2807
+ 17 1033
= 20885 1
= 20885 25
refl 20880
law 20888
subst 20887 920 18319 18331 20889
subst 20886 20848 921 20873 20890
mp 20881 20884 20891
intro 20892
subst 121 921 1 20840 20893
mp 108 20879 20894
intro 20895
mp 1111 2807 20896
intro 20897
mp 919 2807 2807
intro 20899
intro 20900
mp 925 2807 20901
intro 20902
dne 20903
mp 354 20904 2807
subst 20825 1 917 20905 20839
+ 17 233
= 20907 917
= 113 1026
imp 20909 89
spec 20910 233 2807
spec 18348 233 18349
mp 20908 20911 20912
intro 20913
subst 779 917 1 20906 20914
mp 121 2807 20915
= 228 1026
imp 20917 89
all 20918
imp 20919 89
= 25 227
imp 20921 89
all 20922
imp 20923 89
= 113 927
imp 20925 89
all 20926
imp 20927 89
imp 932 121
imp 20928 20929
= 128 17
imp 20931 89
all 20932
imp 20933 89
imp 108 779
imp 20934 20935
all 20936
spec 125 5 2807
spec 20937 233 20938
spec 20930 917 20939
spec 273 5 2807
mp 20924 20940 20941
= 917 917
spec 20918 17 2807
refl 917
law 20945
mp 20943 20944 20946
intro 20947
mp 20920 20942 20948
subst 121 917 1 20906 20949
mp 108 20916 20950
intro 20951
mp 1111 2807 20952
intro 20953
mp 20824 20898 20954
intro 20955
dne 20956
intro 20957
gen 20958
gen 20959
gen 20960
mp 1115 20823 20961
intro 20962
= 25 0
imp 20964 89
all 20965
imp 20966 89
spec 279 5 2807
imp 20224 779
all 20969
spec 1068 5 2807
spec 20970 1 20971
spec 1066 0 20972
mp 1103 20973 2807
mp 20967 20968 20974
mp 1104 2807 20975
spec 279 1 2807
imp 20224 108
all 20978
spec 1072 5 2807
spec 20979 1 20980
spec 1070 0 20981
mp 1103 20982 2807
mp 278 20977 20983
mp 191 20976 20984
intro 20985
intro 20986
gen 20987
gen 20988
mp 1109 20963 20989
intro 20990
mp 530 20831 2807
subst 20825 1 921 20992 20839
= 18612 1034
imp 20994 89
all 20995
imp 20996 89
= 240 18611
imp 20998 89
all 20999
imp 21000 89
= 706 19638
imp 21002 89
all 21003
imp 21004 89
+ 19638 1
= 21006 5
imp 21007 89
all 21008
imp 21009 89
imp 21010 8478
imp 21005 21011
spec 18292 18609 18293
spec 21012 921 21013
= 168 18609
imp 18624 8478
spec 110 168 2807
spec 21016 18609 21017
mp 21015 21018 18644
mp 21001 21014 21019
+ 927 1074
+ 21021 1
= 21022 1034
imp 21023 89
all 21024
imp 21025 89
= 18612 21021
imp 21027 89
all 21028
imp 21029 89
+ 974 2735
= 21006 21031
imp 21032 89
all 21033
imp 21034 89
+ 21031 1
= 21036 5
imp 21037 89
all 21038
imp 21039 89
imp 21040 21010
imp 21035 21041
= 19863 17
imp 21043 89
all 21044
imp 21045 89
= 19863 5
imp 21047 89
all 21048
imp 21049 89
imp 108 21050
imp 21046 21051
all 21052
+ 227 18
spec 125 18609 2807
spec 21053 21054 21055
spec 21042 921 21056
= 113 1074
imp 21058 89
all 21059
imp 21060 89
= 287 927
imp 21062 89
all 21063
imp 21064 89
= 287 974
imp 21066 89
all 21067
imp 21068 89
+ 974 5
= 21006 21070
imp 21071 89
all 21072
imp 21073 89
imp 779 21074
imp 21069 21075
= 287 1257
imp 21077 89
all 21078
imp 21079 89
+ 18609 1
+ 1257 5
= 21081 21082
imp 21083 89
all 21084
imp 21085 89
imp 108 21086
imp 21080 21087
all 21088
= 21081 135
imp 21090 89
all 21091
imp 21092 89
imp 108 21093
imp 640 21094
all 21095
all 21096
spec 144 51 2807
spec 21097 227 21098
spec 21089 17 21099
spec 21076 18 21100
imp 779 362
imp 514 21102
imp 108 362
imp 409 21104
all 21105
spec 125 51 2807
spec 21106 17 21107
spec 21103 227 21108
= 0 17
imp 21110 89
= 2 112
imp 21112 89
all 21113
imp 21114 89
= 0 1
imp 21116 89
imp 21117 362
imp 97 21118
spec 210 0 2807
spec 21119 17 21120
spec 97 17 2807
mp 21115 21121 21122
+ 1882 17
= 21124 0
+ 281 0
+ 21126 1
= 21127 0
subst 121 17 0 2807 2807
mp 20967 20968 21129
subst 16261 5 0 21130 16263
+ 21126 0
= 21132 1
+ 0 0
add0 0
law 21135
= 21132 20342
= 21126 1
= 21126 20342
mul0 0
law 21140
refl 21126
law 21142
subst 21139 281 0 21141 21143
subst 21138 21134 0 21136 21144
refl 21132
law 21146
subst 21137 21126 0 21145 21147
subst 21133 21134 0 21136 21148
subst 21128 0 5 21131 21149
subst 21125 0 17 20278 21150
subst 104 921 0 21151 20992
mp 191 2807 21152
intro 21153
subst 191 0 17 2807 18161
mp 1160 21154 21155
intro 21156
mp 21111 21123 21157
mp 640 21109 21158
spec 273 17 2807
mp 20928 21159 21160
mp 21065 21101 21161
= 18 18
spec 21059 5 2807
refl 18
law 21165
mp 21163 21164 21166
intro 21167
mp 21061 21162 21168
mp 21030 21057 21169
= 21054 921
= 21021 1
imp 21172 21040
spec 110 21054 2807
spec 21173 921 21174
+ 227 1011
+ 927 2711
= 21177 1
+ 927 25
+ 17 928
= 21179 21180
spec 18341 5 18342
spec 21181 17 21182
subst 21178 20880 20848 20890 21183
= 21021 928
spec 18348 5 18349
refl 21054
law 21187
subst 21185 18 1011 21186 21188
subst 21172 21176 20848 21184 21189
subst 21172 20848 921 20873 21190
mp 21171 21175 21191
mp 21026 21170 21192
mp 20997 21020 21193
subst 8478 921 1 20993 21194
intro 21195
mp 530 21196 20836
mp 1087 2807 21197
intro 21198
= 18612 1026
imp 21200 89
all 21201
imp 21202 89
spec 21012 917 21013
mp 21001 21204 21019
+ 1026 1
= 21206 1026
imp 21207 89
all 21208
imp 21209 89
= 21006 967
imp 21211 89
all 21212
imp 21213 89
+ 967 1
= 21215 5
imp 21216 89
all 21217
imp 21218 89
imp 21219 21010
imp 21214 21220
spec 21053 917 21055
spec 21221 917 21222
= 287 227
imp 21224 89
all 21225
imp 21226 89
= 21006 18373
imp 21228 89
all 21229
imp 21230 89
imp 779 21231
imp 21065 21232
= 21081 21070
imp 21234 89
all 21235
imp 21236 89
imp 108 21237
imp 21069 21238
all 21239
spec 21097 233 21098
spec 21240 17 21241
spec 21233 17 21242
imp 121 362
imp 640 21244
spec 21106 5 21107
spec 21245 233 21246
= 0 5
imp 21248 89
spec 21119 5 21120
mp 15604 21250 15614
imp 121 8478
imp 904 21252
spec 18292 5 18293
spec 21253 17 21254
mp 354 21255 2807
subst 16261 5 0 2807 16263
subst 518 0 5 21257 21122
mp 530 21256 21258
mp 18288 18289 21259
intro 21260
subst 191 0 5 2807 18161
mp 1104 21261 21262
intro 21263
mp 21249 21251 21264
mp 409 21247 21265
mp 20924 21266 20941
mp 21227 21243 21267
spec 92 17 2807
mp 13924 21268 21269
mp 21203 21223 21270
= 1026 1
imp 21272 21219
spec 110 917 2807
spec 21273 917 21274
mp 20943 21275 20946
mp 21210 21271 21276
mp 21203 21205 21277
subst 8478 917 1 20906 21278
mp 1087 2807 21279
intro 21280
mp 20824 21199 21281
intro 21282
dne 21283
intro 21284
intro 21285
gen 21286
gen 21287
gen 21288
mp 1092 20991 21289
intro 21290
= 1075 1034
imp 21292 89
all 21293
imp 21294 89
= 1075 1074
imp 21296 89
all 21297
imp 21298 89
= 2736 2735
imp 21300 89
all 21301
imp 21302 89
imp 3404 3404
imp 21303 21304
= 3284 17
imp 21306 89
all 21307
imp 21308 89
imp 108 3288
imp 21309 21310
all 21311
spec 125 18 2807
spec 21312 18 21313
spec 21305 921 21314
= 1074 1
imp 21316 3404
spec 110 18 2807
spec 21317 18 21318
mp 21163 21319 21166
mp 21299 21315 21320
= 1075 21021
imp 21322 89
all 21323
imp 21324 89
= 2736 21031
imp 21326 89
all 21327
imp 21328 89
imp 21040 3404
imp 21329 21330
spec 21312 21054 21313
spec 21331 921 21332
+ 18 227
= 21334 21054
spec 21323 227 2807
+ 1074 927
= 21337 1
= 1 21021
subst 21339 21054 20848 21190 21188
+ 1011 227
+ 2711 1
= 21342 20856
= 159 18362
all 21344
spec 23 5 2807
spec 21345 17 21346
spec 21343 227 21347
= 21337 18328
refl 21334
law 21350
subst 21349 18 1011 21186 21351
subst 21338 21341 20848 21348 21352
subst 21338 20848 21054 21340 21353
mp 21335 21336 21354
intro 21355
mp 21325 21333 21356
mp 21026 21357 21192
mp 21295 21321 21358
subst 3404 921 1 20993 21359
intro 21360
mp 530 21361 20836
mp 1079 2807 21362
intro 21363
= 21342 1026
imp 21365 89
all 21366
imp 21367 89
= 1075 2711
imp 21369 89
all 21370
imp 21371 89
= 2736 3145
imp 21373 89
all 21374
imp 21375 89
+ 3145 1
= 21377 5
imp 21378 89
all 21379
imp 21380 89
imp 21381 3404
imp 21376 21382
spec 21312 1011 21313
spec 21383 917 21384
= 18 1011
spec 21317 1011 21318
mp 21386 21387 21186
mp 21372 21385 21388
= 21377 967
imp 21390 89
all 21391
imp 21392 89
imp 21219 21381
imp 21393 21394
+ 20002 1
= 21396 17
imp 21397 89
all 21398
imp 21399 89
= 21396 5
imp 21401 89
all 21402
imp 21403 89
imp 108 21404
imp 21400 21405
all 21406
spec 125 1011 2807
spec 21407 917 21408
spec 21395 917 21409
= 21377 18373
imp 21411 89
all 21412
imp 21413 89
imp 779 21414
imp 20928 21415
= 128 974
imp 21417 89
all 21418
imp 21419 89
= 134 21070
imp 21421 89
all 21422
imp 21423 89
imp 108 21424
imp 21420 21425
all 21426
= 1252 112
imp 21428 89
all 21429
imp 21430 89
= 3407 135
imp 21432 89
all 21433
imp 21434 89
imp 108 21435
imp 21431 21436
all 21437
all 21438
spec 144 5 2807
spec 21439 233 21440
spec 21427 17 21441
spec 21416 17 21442
mp 20924 21443 20941
mp 13924 21444 21269
mp 21368 21410 21445
mp 21210 21446 21276
mp 21368 21389 21447
subst 3404 917 1 20906 21448
mp 1079 2807 21449
intro 21450
mp 20824 21364 21451
intro 21452
dne 21453
intro 21454
gen 21455
gen 21456
gen 21457
mp 1083 21291 21458
intro 21459
subst 121 921 1 20993 20893
intro 21461
mp 530 21462 20836
mp 108 2807 21463
intro 21464
mp 108 2807 20950
intro 21466
mp 20824 21465 21467
intro 21468
dne 21469
intro 21470
gen 21471
gen 21472
gen 21473
mp 1073 21460 21474
intro 21475
= 17343 1034
imp 21477 89
all 21478
imp 21479 89
= 113 1033
imp 21481 89
all 21482
imp 21483 89
= 128 975
imp 21485 89
all 21486
imp 21487 89
= 3337 5
imp 21489 89
all 21490
imp 21491 89
imp 21492 779
imp 21488 21493
= 1252 17
imp 21495 89
all 21496
imp 21497 89
imp 108 3262
imp 21498 21499
all 21500
spec 125 17 2807
spec 21501 920 21502
spec 21494 921 21503
= 18319 920
spec 21482 227 2807
= 1 1033
refl 920
law 21508
subst 21507 920 18319 18331 21509
mp 21505 21506 21510
intro 21511
mp 21484 21504 21512
= 921 921
spec 21478 5 2807
mp 21514 21515 20870
intro 21516
mp 21480 21513 21517
subst 779 921 1 20993 21518
intro 21519
mp 530 21520 20836
mp 121 2807 21521
intro 21522
intro 20916
mp 20824 21523 21524
intro 21525
dne 21526
intro 21527
gen 21528
gen 21529
gen 21530
mp 1069 21476 21531
intro 21532
imp 904 89
mp 1056 2807 2807
intro 21535
intro 21536
mp 1058 2807 21537
intro 21538
dne 21539
mp 1032 21540 2807
subst 20825 1 1034 21541 20839
mp 1049 2807 2807
intro 21543
intro 21544
mp 1051 2807 21545
intro 21546
dne 21547
mp 1032 21548 2807
subst 1526 1034 1 21542 21549
intro 21550
imp 3306 89
imp 21552 3336
spec 225 112 2807
spec 21553 17 21554
mp 21534 21555 2807
mp 1032 21551 21556
mp 104 2807 21557
intro 21558
mp 1054 2807 2807
intro 21560
intro 21561
mp 1058 2807 21562
intro 21563
dne 21564
mp 904 21565 2807
subst 20825 1 1026 21566 20839
mp 1047 2807 2807
intro 21568
intro 21569
mp 1051 2807 21570
intro 21571
dne 21572
mp 904 21573 2807
subst 1526 1026 1 21567 21574
mp 104 2807 21575
intro 21576
mp 21534 21559 21577
intro 21578
dne 21579
intro 21580
intro 21581
gen 21582
gen 21583
gen 21584
gen 21585
mp 1065 21533 21586
intro 21587
= 706 127
imp 21589 89
all 21590
imp 21591 89
spec 181 112 2807
imp 779 3306
imp 966 21594
spec 8682 17 8685
spec 21595 112 21596
mp 904 21597 2807
mp 1032 21598 2807
mp 21592 21593 21599
intro 21600
dne 21601
intro 21602
mp 1028 2807 21603
= 2703 1
+ 233 1011
+ 1093 18347
= 21607 976
subst 20267 112 5 2807 20269
subst 16261 5 112 21609 16263
= 21031 1
+ 17 18357
= 976 1
+ 127 974
+ 21614 112
= 21615 1
+ 17 927
+ 112 21617
+ 127 113
+ 112 128
= 21619 21620
spec 19509 17 19510
spec 21621 927 21622
+ 974 112
+ 127 21624
= 21625 128
+ 1 974
= 3123 21627
spec 15 927 2807
spec 21628 17 21629
refl 20846
law 21631
subst 21626 18309 21617 21630 21632
+ 21614 1
+ 127 3123
= 21634 21635
spec 19747 927 19748
spec 21636 17 21637
subst 21616 20846 21618 21633 21638
subst 21616 21618 21612 21623 21639
= 976 18347
spec 21628 112 21629
refl 1034
law 21643
subst 21641 1033 18357 21642 21644
subst 21613 20851 21612 21640 21645
subst 977 1034 21612 21646 21644
+ 974 3145
= 21648 1
+ 112 975
= 21650 113
refl 20885
law 21652
subst 21651 1033 18357 21642 21653
+ 974 113
+ 112 3123
= 21655 21656
+ 1257 8
+ 1257 1
+ 5 21659
= 21658 21660
all 21661
spec 34 927 2807
spec 21662 17 21663
spec 21657 112 21664
subst 21649 20885 21612 21654 21665
= 21031 3123
spec 20119 17 20120
refl 21021
law 21669
subst 21667 1074 2711 21668 21670
subst 21611 21177 21612 21666 21671
subst 21611 21612 1034 21647 21672
subst 21608 112 5 21610 21673
= 2703 228
= 1 2711
refl 1011
law 21677
subst 21676 1011 1 2807 21678
subst 21675 1 1011 21679 18780
subst 21605 21606 1034 21674 21680
subst 18778 234 127 2807 18780
subst 2948 234 1034 21681 21682
intro 21683
mp 1036 21604 21684
intro 21685
intro 21686
= 1075 18972
imp 21688 89
all 21689
imp 21690 89
= 18384 135
imp 21692 89
all 21693
imp 21694 89
imp 21695 132
= 19745 18
imp 21697 89
all 21698
imp 21699 89
imp 21700 21498
all 21701
spec 166 17 2807
spec 21702 5 21703
spec 21696 5 21704
= 8 18972
imp 21706 89
all 21707
imp 21708 89
= 2736 17
imp 21710 89
all 21711
imp 21712 89
imp 108 3404
imp 21713 21714
+ 5 5
spec 21312 1 21313
spec 21715 21716 21717
= 18 1
spec 21317 1 21318
subst 21316 1011 1 2807 21186
mp 21719 21720 21721
mp 1079 21718 21722
+ 18972 1
= 21724 18972
imp 21725 89
all 21726
imp 21727 89
= 25 18974
imp 21729 89
all 21730
imp 21731 89
+ 18974 1
= 21733 5
imp 21734 89
all 21735
imp 21736 89
imp 21737 108
imp 21732 21738
spec 125 1 2807
spec 124 21716 21740
spec 21739 21716 21741
+ 20853 1
+ 18972 227
= 21743 21744
imp 21745 89
all 21746
imp 21747 89
+ 18974 5
= 19 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 21732
spec 166 1 2807
spec 165 21716 21755
spec 21754 233 21756
= 1252 21744
imp 21758 89
all 21759
imp 21760 89
= 21743 519
imp 21762 89
all 21763
imp 21764 89
+ 21617 1
= 21766 659
imp 21767 89
all 21768
imp 21769 89
= 21766 5
imp 21771 89
all 21772
imp 21773 89
imp 3267 21774
imp 21770 21775
+ 21716 233
+ 112 974
+ 21778 1
= 21779 17
imp 21780 89
all 21781
imp 21782 89
= 21779 5
imp 21784 89
all 21785
imp 21786 89
imp 108 21787
imp 21783 21788
all 21789
+ 1 233
spec 125 21791 2807
spec 21790 127 21792
spec 21776 21777 21793
= 21791 127
= 20853 1
imp 21796 21774
spec 110 21791 2807
spec 21797 127 21798
= 228 18360
spec 15 233 2807
spec 21800 1 21801
subst 18778 234 21791 21802 18780
subst 21796 234 127 2807 21803
mp 21795 21799 21804
mp 21765 21794 21805
+ 21744 1
= 21807 21744
imp 21808 89
all 21809
imp 21810 89
+ 18974 927
= 2665 21812
imp 21813 89
all 21814
imp 21815 89
+ 21812 1
= 21817 5
imp 21818 89
all 21819
imp 21820 89
imp 21821 3267
imp 21816 21822
= 2815 17
imp 21824 89
all 21825
imp 21826 89
= 2815 5
imp 21828 89
all 21829
imp 21830 89
imp 108 21831
imp 21827 21832
all 21833
spec 125 127 2807
spec 21834 21777 21835
spec 21823 21777 21836
s 21744
= 962 21838
imp 21839 89
all 21840
imp 21841 89
imp 8625 3267
spec 268 127 2807
spec 21843 21777 21844
= 962 707
imp 21846 89
all 21847
imp 21848 89
= 1244 1243
imp 21850 89
all 21851
imp 21852 89
imp 3312 3312
imp 21853 21854
s 21777
= 1753 17
imp 21857 89
all 21858
imp 21859 89
= 1753 5
imp 21861 89
all 21862
imp 21863 89
imp 108 21864
imp 21860 21865
all 21866
spec 125 705 2807
spec 21867 705 21868
spec 21855 21856 21869
= 705 705
imp 20171 3312
spec 110 705 2807
spec 21872 705 21873
refl 705
law 21875
mp 21871 21874 21876
mp 21849 21870 21877
+ 254 1
= 21879 21838
imp 21880 89
all 21881
imp 21882 89
= 18565 5
imp 21884 89
all 21885
imp 21886 89
imp 21887 3312
imp 2699 21888
spec 21867 241 21868
spec 21889 21856 21890
mp 1001 2807 2807
intro 21892
intro 21893
mp 1003 2807 21894
intro 21895
dne 21896
mp 1001 21891 21897
= 241 21856
= 254 1
imp 21900 21887
spec 110 241 2807
spec 21901 21856 21902
+ 5 233
+ 5 21904
+ 51 21905
= 1 21838
= 21838 1
+ 21905 51
+ 18605 51
= 21910 1
+ 51 21904
+ 5 21912
+ 17 287
+ 51 25
= 21914 21915
all 18364
spec 34 5 2807
spec 21917 51 21918
spec 21916 21904 21919
+ 21904 51
+ 5 21921
+ 17 18497
= 21923 25
= 18497 1
+ 51 233
+ 5 21926
spec 21916 233 21919
+ 233 51
+ 5 21929
= 18511 25
spec 21800 51 21801
refl 21930
law 21933
subst 21931 21929 21926 21932 21934
= 18356 18372
spec 21345 233 21346
spec 21936 51 21937
subst 21925 21930 21927 21935 21938
subst 21925 21927 21912 21928 21939
refl 21922
law 21941
subst 21924 21921 21912 21940 21942
+ 18605 1
+ 17 18356
= 21944 21945
spec 21345 21904 21346
spec 21946 51 21947
subst 21911 21922 21913 21943 21948
subst 21911 21913 21906 21920 21949
s 21905
= 1 21910
+ 21905 0
s 21953
+ 18605 0
s 21955
= 21956 193
add0 21905
law 21958
refl 21954
law 21960
subst 21957 21953 21905 21959 21961
addS 21905 0
law 21963
subst 21911 21954 21951 21962 21964
refl 21909
law 21966
subst 21952 21909 21951 21965 21967
= 21838 193
+ 17 25
= 21724 21970
spec 21345 5 21346
spec 21971 233 21972
refl 21856
law 21974
subst 21969 21777 21905 21973 21975
subst 21908 21951 21909 21968 21976
subst 21908 21909 21906 21950 21977
subst 21907 21856 21906 21978 21975
* 17465 17465
= 18651 1
+ 17465 21904
= 21081 21915
spec 17469 5 17470
spec 21983 21904 21984
* 51 17465
* 5 17465
+ 21986 21987
= 18656 1
+ 17465 21987
= 18661 21081
= 18655 1
* 5 51
+ 21993 233
= 18666 18360
spec 53 5 2807
refl 21994
law 21997
subst 21995 21993 5 21996 21998
* 17 287
+ 18665 70
= 22000 22001
* 112 8
+ 148 418
= 22003 22004
all 22005
spec 74 5 2807
spec 22006 51 22007
spec 22002 5 22008
subst 21992 21994 21904 21999 22009
refl 21990
law 22011
subst 21991 21987 21904 22010 22012
+ 1 18655
= 18656 22014
= 18654 1
+ 288 18716
= 18694 1
+ 51 18716
= 18698 287
spec 56 5 2807
refl 22019
law 22022
subst 22020 18716 5 22021 22023
+ 1 18693
= 18694 22025
refl 22017
law 22027
subst 22026 288 51 18707 22028
subst 22018 22019 17465 22024 22029
spec 18714 5 18721
subst 22016 22017 17465 22030 22031
refl 21988
law 22033
subst 22015 21986 17465 22032 22034
subst 21989 21990 21982 22013 22035
* 18609 1
+ 55 70
= 22037 22038
spec 18734 5 18735
spec 22039 17465 22040
subst 21981 21988 21982 22036 22041
subst 21981 21982 21906 21985 22042
* 17465 6
= 18740 22037
= 168 1
+ 5 51
= 25 42
spec 15 5 2807
spec 22048 51 22049
= 1 18625
= 18625 1
+ 5 0
s 22053
= 13980 193
add0 5
law 22056
refl 22054
law 22058
subst 22055 22053 5 22057 22059
addS 5 0
law 22061
subst 22052 22054 6 22060 22062
refl 22047
law 22064
subst 22051 22047 6 22063 22065
subst 22046 22047 17465 22050 22066
refl 22044
law 22068
subst 22045 6 17465 22067 22069
* 1 168
= 254 22071
refl 241
law 22073
subst 22072 6 17465 22067 22074
subst 21900 22044 21980 22070 22075
subst 21900 21980 21906 22043 22076
subst 21900 21906 21856 21979 22077
mp 21899 21903 22078
mp 21883 21898 22079
mp 21842 21878 22080
mp 21842 21845 22081
mp 21761 21837 22082
= 21777 21777
= 21744 1
imp 22085 21821
spec 110 21777 2807
spec 22086 21777 22087
refl 21777
law 22089
mp 22084 22088 22090
mp 21811 22083 22091
mp 21761 21806 22092
mp 21748 21757 22093
mp 21709 21742 22094
= 21716 21716
= 18972 1
imp 22097 21737
spec 110 21716 2807
spec 22098 21716 22099
refl 21716
law 22101
mp 22096 22100 22102
mp 21728 22095 22103
mp 21709 21723 22104
mp 21691 21705 22105
subst 779 5 112 21609 22106
mp 1032 21687 22107
intro 22108
mp 1012 2807 2807
intro 22110
intro 22111
mp 1014 2807 22112
intro 22113
dne 22114
mp 1012 22109 22115
intro 22116
mp 983 2807 2807
intro 22118
intro 22119
mp 1014 2807 22120
intro 22121
dne 22122
mp 983 22117 22123
intro 22124
mp 108 2807 2807
mp 1015 22125 22126
intro 22127
mp 108 22128 18258
mp 1039 2807 22129
intro 22130
= 1094 967
subst 20275 17 5 2807 20277
subst 16261 5 17 22133 16263
= 928 967
subst 20267 112 1 2807 20269
subst 20825 1 112 22136 20839
refl 1026
law 22138
subst 22135 112 1 22137 22139
subst 22132 17 5 22134 22140
subst 2948 234 1026 22141 21682
intro 22142
mp 1028 2807 22143
mp 1036 22144 21603
intro 22145
intro 22146
subst 391 1 112 22136 2807
subst 3306 5 17 22133 22148
mp 904 22147 22149
intro 22150
mp 37 2807 2807
intro 22152
intro 22153
mp 1008 2807 22154
intro 22155
dne 22156
mp 37 22151 22157
intro 22158
mp 1006 2807 2807
intro 22160
intro 22161
mp 1008 2807 22162
intro 22163
dne 22164
mp 1006 22159 22165
intro 22166
mp 219 2807 2807
mp 1009 22167 22168
mp 1039 2807 22169
intro 22170
mp 18256 22131 22171
intro 22172
dne 22173
intro 22174
mp 1016 2807 2807
intro 22176
intro 22177
mp 1018 2807 22178
intro 22179
dne 22180
mp 1016 22175 22181
intro 22182
mp 1010 2807 2807
intro 22184
intro 22185
mp 1018 2807 22186
intro 22187
dne 22188
mp 1010 22183 22189
intro 22190
mp 1019 2807 2807
intro 22192
intro 22193
mp 1021 2807 22194
intro 22195
dne 22196
mp 1019 22191 22197
intro 22198
mp 1005 2807 2807
intro 22200
intro 22201
mp 1021 2807 22202
intro 22203
dne 22204
mp 1005 22199 22205
intro 22206
mp 1022 2807 2807
intro 22208
intro 22209
mp 1024 2807 22210
intro 22211
dne 22212
mp 1022 22207 22213
intro 22214
mp 1004 2807 2807
intro 22216
intro 22217
mp 1024 2807 22218
intro 22219
dne 22220
mp 1004 22215 22221
intro 22222
mp 1025 22223 2807
intro 22224
gen 22225
gen 22226
gen 22227
gen 22228
gen 22229
mp 1045 21588 22230
intro 22231
imp 966 89
mp 982 2807 2807
= 976 3380
= 18969 42
imp 22236 982
= 18912 13
imp 22238 2872
all 22239
spec 46 112 2807
spec 22240 5 22241
spec 22237 975 22242
= 1259 1
+ 1258 17
= 21124 22245
refl 127
law 22247
subst 2726 127 17 2807 22248
subst 20275 17 127 22249 20277
refl 3380
law 22251
subst 22246 127 17 22250 22252
subst 104 921 3380 22253 20992
mp 978 2807 2807
intro 22255
intro 22256
mp 980 2807 22257
intro 22258
dne 22259
mp 973 22260 2807
subst 20825 1 976 22261 20839
subst 22244 1 3380 22254 22262
mp 22235 22243 22263
mp 983 22234 22264
intro 22265
intro 22266
= 21659 5
imp 22268 89
all 22269
imp 22270 89
* 707 707
= 7 22272
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 22271 22277
imp 22278 89
+ 2670 1
= 22280 17
imp 22281 89
all 22282
imp 22283 89
* 1243 1243
= 169 22285
imp 22286 89
all 22287
imp 22288 89
imp 22289 89
imp 22284 22290
imp 22291 89
imp 321 2948
imp 22292 22293
spec 265 1 2807
spec 264 127 22295
spec 22294 17 22296
= 22280 5
imp 22298 89
all 22299
imp 22300 89
= 7 22285
imp 22302 89
all 22303
imp 22304 89
imp 22305 89
imp 22301 22306
imp 22307 89
imp 1256 22308
imp 2839 22309
+ 233 659
= 1 22311
imp 21860 22312
= 25 666
imp 22314 89
all 22315
imp 22316 89
+ 2671 5
= 1 22318
imp 22317 22319
imp 22320 89
imp 22313 22321
imp 22322 89
+ 1914 1
= 22324 5
imp 22325 89
all 22326
imp 22327 89
* 1752 1752
= 7 22329
imp 22330 89
all 22331
imp 22332 89
imp 22333 89
imp 22328 22334
imp 22335 89
imp 22317 22336
imp 22323 22337
all 22338
spec 944 127 2807
spec 22339 112 22340
spec 22310 1 22341
mp 981 22342 2807
mp 973 22343 2807
mp 22279 22297 22344
= 3123 5
imp 22346 89
all 22347
imp 22348 89
= 7 1940
imp 22350 89
all 22351
imp 22352 89
imp 22353 89
imp 22349 22354
imp 22355 89
imp 1032 22356
imp 1059 22357
imp 3379 22279
imp 3385 22359
all 22360
spec 944 17 2807
spec 22361 5 22362
spec 22358 1 22363
mp 926 22364 2807
mp 530 22365 2807
mp 940 22345 22366
mp 982 22267 22367
intro 22368
mp 530 22369 20836
mp 986 2807 22370
intro 22371
= 17 2735
subst 20275 17 2735 2807 20277
= 2735 2735
= 1252 3283
imp 22376 89
spec 22377 112 2807
refl 2735
law 22379
mp 22375 22378 22380
intro 22381
subst 3267 2735 17 22374 22382
subst 518 127 5 2807 22383
mp 530 21256 22384
mp 18288 18289 22385
intro 22386
dne 22387
intro 22388
+ 974 17
= 22390 21031
+ 1 3283
= 18347 22392
= 112 3283
imp 22393 22394
= 18969 13
imp 22396 2705
all 22397
spec 46 17 2807
spec 22398 2735 22399
spec 22395 974 22400
+ 1257 112
= 22402 1
+ 112 21614
+ 1257 3283
= 1 22405
= 22405 1
+ 1257 20002
= 22408 1
+ 127 1258
= 22410 128
+ 1 1257
= 21659 22412
spec 15 974 2807
spec 22413 127 22414
refl 21650
law 22416
subst 22411 975 21614 22415 22417
+ 1257 128
+ 127 21659
= 22419 22420
+ 2670 8
+ 5 22280
= 22422 22423
all 22424
spec 34 974 2807
spec 22425 112 22426
spec 22421 127 22427
subst 22409 21650 22404 22418 22428
= 22405 21659
refl 21031
law 22431
subst 22430 2735 3145 18915 22432
subst 22407 21648 22404 22429 22433
subst 22406 21031 22404 22434 22432
+ 519 1257
+ 22436 127
= 22437 1
+ 127 21778
spec 18884 974 18890
+ 1257 127
+ 519 22441
= 22442 1252
spec 22413 112 22414
refl 21625
law 22445
subst 22443 21624 21778 22444 22446
+ 22436 1
+ 519 21659
= 22448 22449
spec 18925 974 18926
spec 22450 112 22451
subst 22438 21625 22439 22447 22452
subst 22438 22439 22404 22440 22453
= 1259 18969
refl 976
law 22456
subst 22455 975 21614 22415 22457
subst 22244 21615 22404 22454 22458
subst 22244 22404 21031 22435 22459
subst 104 976 21031 22460 22261
subst 21272 1 21031 22461 20906
= 17340 1026
subst 2726 127 5 2807 22248
subst 22463 5 127 22464 20946
subst 22403 917 21031 22462 22465
mp 22391 22401 22466
mp 22373 22389 22467
intro 22468
spec 22294 5 22296
mp 22279 22470 22344
imp 904 940
imp 1059 22472
imp 3372 956
imp 3385 22474
all 22475
spec 960 17 2807
spec 22476 5 22477
spec 22473 1 22478
mp 926 22479 2807
mp 354 22480 2807
mp 956 22471 22481
mp 2705 22469 22482
mp 986 2807 22483
intro 22484
mp 20824 22372 22485
intro 22486
dne 22487
intro 22488
imp 3312 89
= 8 659
imp 22491 89
all 22492
imp 22493 89
imp 22490 22494
spec 225 127 2807
spec 22495 112 22496
mp 22233 22497 2807
mp 973 22489 22498
mp 986 2807 22499
intro 22500
= 127 135
= 962 519
imp 22503 89
all 22504
imp 22505 89
spec 181 127 2807
imp 3262 3312
imp 1248 22508
spec 21867 112 21868
spec 22509 127 22510
mp 966 22511 2807
subst 2726 127 135 2807 22248
= 135 135
= 128 133
imp 22515 89
spec 22516 5 2807
refl 135
law 22518
mp 22514 22517 22519
intro 22520
subst 3262 135 127 22513 22521
mp 973 22512 22522
mp 22506 22507 22523
intro 22524
dne 22525
intro 22526
= 967 18307
+ 1 133
= 18912 22529
= 519 133
imp 22530 22531
+ 1 659
= 22533 13
imp 22534 2992
all 22535
spec 46 127 2807
spec 22536 135 22537
spec 22532 927 22538
= 1249 1
+ 974 133
= 21124 22541
subst 20267 112 17 2807 20269
subst 20275 17 112 22543 20277
= 2054 1
= 1 22541
= 22541 1
+ 974 1489
= 22548 1
= 18440 25
refl 18326
law 22551
subst 22550 1033 18357 21642 22552
+ 974 25
+ 17 3123
= 22554 22555
spec 21662 5 21663
spec 22556 112 22557
subst 22549 18326 18487 22553 22558
= 22541 3123
spec 20119 5 20120
refl 18307
law 22562
subst 22560 135 12421 22561 22563
subst 22547 18323 18487 22559 22564
subst 22546 18307 18487 22565 22563
+ 21614 17
= 22567 1
+ 5 927
+ 112 22569
+ 127 25
+ 17 128
= 22571 22572
spec 19509 5 19510
spec 22573 927 22574
+ 127 22390
= 22576 128
spec 21628 5 21629
refl 18374
law 22579
subst 22577 18373 22569 22578 22580
spec 21636 5 21637
subst 22568 18374 22570 22581 22582
subst 22568 22570 18487 22575 22583
= 2054 42
refl 18303
law 22586
subst 22585 1033 18357 21642 22587
subst 22545 18358 18487 22584 22588
subst 22545 18487 18307 22566 22589
subst 22542 112 17 22544 22590
subst 104 921 18307 22591 20992
mp 969 2807 2807
intro 22593
intro 22594
mp 980 2807 22595
intro 22596
dne 22597
mp 966 22598 2807
subst 20825 1 967 22599 20839
subst 22540 1 18307 22592 22600
mp 22528 22539 22601
mp 22502 22527 22602
intro 22603
= 21659 17
imp 22605 89
all 22606
imp 22607 89
= 169 22272
imp 22609 89
all 22610
imp 22611 89
imp 22612 89
imp 22608 22613
imp 22614 89
imp 321 2910
imp 22615 22616
spec 264 112 22295
spec 22617 17 22618
imp 1248 22279
imp 2839 22620
imp 21860 956
imp 22323 22622
all 22623
spec 960 127 2807
spec 22624 112 22625
spec 22621 1 22626
mp 981 22627 2807
mp 966 22628 2807
mp 22356 22619 22629
mp 940 22630 22366
mp 2706 22604 22631
intro 22632
mp 530 22633 20836
mp 986 2807 22634
intro 22635
= 967 18309
= 18912 18347
imp 22638 3144
spec 22536 17 22537
spec 22639 927 22640
= 17340 21624
refl 18309
law 22643
subst 22642 112 5 21610 22644
subst 104 917 18309 22645 20905
subst 22540 1 18309 22646 22600
mp 22637 22641 22647
mp 982 2807 22648
mp 983 22649 2807
intro 22650
intro 22651
spec 22617 5 22618
mp 22356 22653 22629
mp 956 22654 22481
mp 983 22652 22655
mp 986 2807 22656
intro 22657
mp 20824 22636 22658
intro 22659
dne 22660
mp 986 2807 22661
intro 22662
mp 22233 22501 22663
intro 22664
dne 22665
intro 22666
intro 22667
gen 22668
gen 22669
gen 22670
gen 22671
gen 22672
mp 993 22232 22673
intro 22674
subst 932 917 1 20906 20948
mp 949 2807 22676
+ 227 18972
s 22678
+ 22679 1
= 22680 254
imp 22681 89
all 22682
imp 22683 89
s 1026
+ 22685 1
= 22686 22679
imp 22687 89
all 22688
imp 22689 89
s 967
+ 22691 1
+ 927 18974
s 22693
= 22692 22694
imp 22695 89
all 22696
imp 22697 89
+ 22694 1
= 22699 5
imp 22700 89
all 22701
imp 22702 89
= 22692 5
imp 22704 89
all 22705
imp 22706 89
imp 22703 22707
imp 22698 22708
s 1249
+ 22710 1
= 22711 17
imp 22712 89
all 22713
imp 22714 89
= 22711 5
imp 22716 89
all 22717
imp 22718 89
imp 108 22719
imp 22715 22720
all 22721
+ 233 21716
s 22723
s 917
spec 125 22725 2807
spec 22722 22724 22726
spec 22709 241 22727
= 21206 22678
imp 22729 89
all 22730
imp 22731 89
= 22692 6
imp 22733 89
all 22734
imp 22735 89
imp 21219 22736
spec 175 917 2807
spec 22737 22723 22738
= 113 18972
imp 22740 89
all 22741
imp 22742 89
= 228 227
imp 22744 89
all 22745
imp 22746 89
= 928 927
imp 22748 89
all 22749
imp 22750 89
= 21215 18373
imp 22752 89
all 22753
imp 22754 89
imp 779 22755
imp 22751 22756
= 3123 974
imp 22758 89
all 22759
imp 22760 89
+ 22390 1
= 22762 21070
imp 22763 89
all 22764
imp 22765 89
imp 108 22766
imp 22761 22767
all 22768
= 21659 112
imp 22770 89
all 22771
imp 22772 89
+ 1257 17
+ 22774 1
= 22775 135
imp 22776 89
all 22777
imp 22778 89
imp 108 22779
imp 22773 22780
all 22781
all 22782
spec 144 233 2807
spec 22783 233 22784
spec 22769 17 22785
spec 22757 21716 22786
spec 92 233 2807
mp 22747 22787 22788
= 25 18972
imp 22790 89
all 22791
imp 22792 89
imp 121 779
imp 132 22794
spec 21501 5 21502
spec 22795 21716 22796
= 113 239
imp 22798 89
all 22799
imp 22800 89
imp 8478 779
imp 8643 22802
spec 21501 168 21502
spec 22803 5 22804
spec 102 17 2807
mp 22801 22805 22806
mp 354 22807 2807
mp 117 22797 22808
spec 22791 5 2807
mp 22096 22810 22102
intro 22811
mp 22793 22809 22812
mp 22743 22789 22813
mp 22732 22739 22814
mp 22690 22728 22815
= 21879 254
imp 22817 89
all 22818
imp 22819 89
= 22699 933
imp 22821 89
all 22822
imp 22823 89
imp 21887 22703
imp 22824 22825
+ 974 18850
s 22827
+ 22828 1
= 22829 17
imp 22830 89
all 22831
imp 22832 89
= 22829 5
imp 22834 89
all 22835
imp 22836 89
imp 108 22837
imp 22833 22838
all 22839
spec 125 22724 2807
spec 22840 241 22841
spec 22826 241 22842
= 22724 241
= 22679 1
imp 22845 22703
spec 110 22724 2807
spec 22846 241 22847
= 1 254
subst 22849 241 21906 22077 22074
= 22679 193
= 22678 1
+ 5 1097
+ 17 920
= 22854 25
spec 21800 5 21801
refl 22853
law 22857
subst 22855 1097 21904 22856 22858
= 18306 18372
all 18337
spec 34 233 2807
spec 22861 5 22862
spec 22860 5 22863
subst 22852 22853 21905 22859 22864
refl 22724
law 22866
subst 22851 22723 21905 22865 22867
subst 22845 21951 21909 21968 22868
subst 22845 21909 21906 21950 22869
subst 22845 21906 241 22850 22870
mp 22844 22848 22871
mp 22684 22843 22872
= 18565 933
imp 22874 89
all 22875
imp 22876 89
imp 21887 21887
imp 22877 22878
= 18578 17
imp 22880 89
all 22881
imp 22882 89
imp 108 18582
imp 22883 22884
all 22885
spec 125 241 2807
spec 22886 241 22887
spec 22879 241 22888
spec 92 241 2807
mp 22820 22889 22890
= 241 241
spec 21901 241 21902
mp 22892 22893 22074
mp 22820 22891 22894
mp 22820 22873 22895
mp 22684 22816 22896
subst 937 917 1 20906 22897
mp 953 22677 22898
intro 22899
intro 22900
intro 22901
gen 22902
gen 22903
gen 22904
mp 961 22675 22905
intro 22906
= 928 1033
imp 22908 89
all 22909
imp 22910 89
= 3123 975
imp 22912 89
all 22913
imp 22914 89
imp 21492 22349
imp 22915 22916
imp 108 22271
imp 22608 22918
all 22919
spec 125 227 2807
spec 22920 920 22921
spec 22917 921 22922
= 920 920
spec 22909 17 2807
mp 22924 22925 21509
intro 22926
mp 22911 22923 22927
mp 21480 22928 21517
subst 22349 921 1 20993 22929
mp 932 2807 22930
s 1034
+ 22932 1
= 22933 22694
imp 22934 89
all 22935
imp 22936 89
s 976
+ 22938 1
= 22939 22828
imp 22940 89
all 22941
imp 22942 89
= 22939 5
imp 22944 89
all 22945
imp 22946 89
imp 22837 22947
imp 22943 22948
s 1259
+ 22950 1
= 22951 17
imp 22952 89
all 22953
imp 22954 89
= 22951 5
imp 22956 89
all 22957
imp 22958 89
imp 108 22959
imp 22955 22960
all 22961
s 921
spec 125 22963 2807
spec 22962 22679 22964
spec 22949 254 22965
+ 1034 1
= 22967 22693
imp 22968 89
all 22969
imp 22970 89
+ 976 1
= 22972 5
imp 22973 89
all 22974
imp 22975 89
= 22939 6
imp 22977 89
all 22978
imp 22979 89
imp 22976 22980
spec 175 921 2807
spec 22981 22678 22982
= 22967 1034
imp 22984 89
all 22985
imp 22986 89
= 22972 976
imp 22988 89
all 22989
imp 22990 89
imp 22976 22976
imp 22991 22992
+ 1259 1
= 22994 17
imp 22995 89
all 22996
imp 22997 89
= 22994 5
imp 22999 89
all 23000
imp 23001 89
imp 108 23002
imp 22998 23003
all 23004
spec 125 921 2807
spec 23005 921 23006
spec 22993 22678 23007
imp 20849 22976
spec 110 921 2807
spec 23009 921 23010
mp 21514 23011 20870
mp 22987 23008 23012
+ 1033 112
+ 23014 1
= 23015 22693
imp 23016 89
all 23017
imp 23018 89
= 22967 23014
imp 23020 89
all 23021
imp 23022 89
+ 975 127
= 22972 23024
imp 23025 89
all 23026
imp 23027 89
+ 23024 1
= 23029 5
imp 23030 89
all 23031
imp 23032 89
imp 23033 22976
imp 23028 23034
+ 920 17
spec 23005 23036 23006
spec 23035 22678 23037
= 17343 1033
imp 23039 89
all 23040
imp 23041 89
= 3337 975
imp 23043 89
all 23044
imp 23045 89
= 22972 3380
imp 23047 89
all 23048
imp 23049 89
imp 121 23050
imp 23046 23051
+ 1258 1
= 23053 1258
imp 23054 89
all 23055
imp 23056 89
+ 22245 1
= 23058 2071
imp 23059 89
all 23060
imp 23061 89
imp 108 23062
imp 23057 23063
all 23064
+ 2671 1
= 23066 112
imp 23067 89
all 23068
imp 23069 89
+ 3016 1
= 23071 135
imp 23072 89
all 23073
imp 23074 89
imp 108 23075
imp 23070 23076
all 23077
all 23078
spec 144 920 2807
spec 23079 920 23080
spec 23065 5 23081
spec 23052 17 23082
spec 92 920 2807
mp 23042 23083 23084
mp 530 23085 2807
mp 23023 23038 23086
= 23036 22678
= 23014 1
imp 23089 23033
spec 110 23036 2807
spec 23090 22678 23091
= 1 22693
= 22693 1
+ 112 1033
= 23095 113
refl 22854
law 23097
subst 23096 920 18319 18331 23098
+ 927 113
= 23100 18381
spec 18341 17 18342
spec 23101 17 23102
subst 23094 22854 18605 23099 23103
refl 22678
law 23105
subst 23093 22678 18605 23104 23106
+ 18319 17
+ 18357 112
= 23109 1
spec 18382 17 18388
subst 23110 22854 18605 23099 23111
= 23014 18347
refl 23036
law 23114
subst 23113 920 18319 18331 23115
subst 23089 23108 18605 23112 23116
subst 23089 18605 22678 23107 23117
mp 23088 23092 23118
mp 23019 23087 23119
mp 22971 23013 23120
mp 22971 22983 23121
mp 22937 22966 23122
= 22829 1940
imp 23124 89
all 23125
imp 23126 89
imp 18582 22837
imp 23127 23128
+ 1257 18861
s 23130
+ 23131 1
= 23132 17
imp 23133 89
all 23134
imp 23135 89
= 23132 5
imp 23137 89
all 23138
imp 23139 89
imp 108 23140
imp 23136 23141
all 23142
spec 125 22679 2807
spec 23143 254 23144
spec 23129 254 23145
= 22679 254
= 22694 1
imp 23148 22837
spec 110 22679 2807
spec 23149 254 23150
= 1 933
subst 23152 254 18606 18752 18749
+ 112 18357
+ 23154 51
= 23155 1
+ 17 18490
spec 18507 18319 18508
+ 112 18499
= 23159 113
refl 21923
law 23161
subst 23160 18497 18490 18521 23162
+ 23154 1
+ 112 18380
= 23164 23165
spec 18386 18319 18387
spec 23166 51 23167
subst 23156 21923 23157 23163 23168
subst 23156 23157 18606 23158 23169
s 18605
= 1 23155
+ 23154 0
s 23173
= 23174 193
add0 18605
law 23176
refl 21956
law 23178
subst 23175 21955 18605 23177 23179
addS 18605 0
law 23181
subst 23156 21956 23171 23180 23182
refl 21910
law 23184
subst 23172 21910 23171 23183 23185
= 22694 193
refl 22679
law 23188
subst 23187 22678 18605 23104 23189
subst 23148 23171 21910 23186 23190
subst 23148 21910 18606 23170 23191
subst 23148 18606 254 23153 23192
mp 23147 23151 23193
mp 22824 23146 23194
= 18578 1940
imp 23196 89
all 23197
imp 23198 89
imp 18582 18582
imp 23199 23200
+ 22272 1
= 23202 17
imp 23203 89
all 23204
imp 23205 89
= 23202 5
imp 23207 89
all 23208
imp 23209 89
imp 108 23210
imp 23206 23211
all 23212
spec 125 254 2807
spec 23213 254 23214
spec 23201 254 23215
spec 92 254 2807
mp 22877 23216 23217
= 254 254
spec 18602 254 18603
mp 23219 23220 18749
mp 22877 23218 23221
mp 22877 23195 23222
mp 22824 23123 23223
subst 22353 921 1 20993 23224
mp 937 22931 23225
intro 23226
intro 23227
intro 23228
gen 23229
gen 23230
gen 23231
mp 945 22907 23232
intro 23233
+ 705 17
+ 23235 1
= 23236 135
imp 23237 89
all 23238
imp 23239 89
= 906 23235
imp 23241 89
all 23242
imp 23243 89
s 19052
+ 23245 1
+ 707 112
= 23246 23247
imp 23248 89
all 23249
imp 23250 89
+ 23247 1
= 23252 5
imp 23253 89
all 23254
imp 23255 89
= 23246 5
imp 23257 89
all 23258
imp 23259 89
imp 23256 23260
imp 23251 23261
+ 659 127
s 23263
+ 23264 1
= 23265 17
imp 23266 89
all 23267
imp 23268 89
= 23265 5
imp 23270 89
all 23271
imp 23272 89
imp 108 23273
imp 23269 23274
all 23275
+ 239 5
spec 125 345 2807
spec 23276 23277 23278
spec 23262 25 23279
= 345 23277
= 905 1
imp 23282 23260
spec 110 345 2807
spec 23283 23277 23284
= 1 23235
s 128
= 706 23287
spec 11 112 2807
spec 23288 5 23289
refl 23277
law 23291
subst 23286 23277 345 23290 23292
mp 23281 23285 23293
mp 23244 23280 23294
= 23252 18383
imp 23296 89
all 23297
imp 23298 89
imp 121 23299
imp 966 23300
+ 1243 17
+ 23302 1
= 23303 622
imp 23304 89
all 23305
imp 23306 89
imp 108 23307
imp 1248 23308
all 23309
+ 1752 17
+ 23311 1
= 23312 135
imp 23313 89
all 23314
imp 23315 89
imp 108 23316
imp 3008 23317
all 23318
all 23319
spec 144 239 2807
spec 23320 17 23321
spec 23310 5 23322
spec 23301 1 23323
mp 904 23324 2807
mp 108 23325 2807
mp 23240 23295 23326
intro 23327
intro 23328
gen 23329
gen 23330
gen 23331
gen 23332
mp 916 23234 23333
intro 23334
imp 15926 89
all 23336
imp 875 89
all 23338
imp 23339 89
= 1391 476
imp 23341 89
all 23342
imp 23343 89
imp 23344 89
imp 465 23345
imp 23346 89
imp 23347 89
all 23348
imp 23349 89
all 23350
spec 493 659 2807
spec 23351 519 23352
spec 23340 5 23353
= 169 15913
imp 23355 89
all 23356
imp 23357 89
+ 15918 17
= 833 23359
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 23358 23364
imp 23365 89
= 7 8483
imp 23367 89
all 23368
imp 23369 89
* 1 8483
+ 23371 5
= 866 23372
imp 23373 89
all 23374
imp 23375 89
imp 23376 89
imp 23370 23377
imp 23378 89
= 169 535
imp 23380 89
all 23381
imp 23382 89
* 1 535
+ 23384 17
= 659 23385
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
imp 23383 23390
imp 23391 89
= 7 535
imp 23393 89
all 23394
imp 23395 89
+ 23384 5
= 659 23397
imp 23398 89
all 23399
imp 23400 89
imp 23401 89
imp 23396 23402
imp 23403 89
* 705 659
s 23405
= 169 23406
imp 23407 89
all 23408
imp 23409 89
* 1 23406
+ 23411 17
= 666 23412
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
imp 23410 23417
imp 23418 89
= 7 23406
imp 23420 89
all 23421
imp 23422 89
+ 23411 5
= 666 23424
imp 23425 89
all 23426
imp 23427 89
imp 23428 89
imp 23423 23429
imp 23430 89
imp 23431 104
imp 23419 23432
= 169 1466
imp 23434 89
all 23435
imp 23436 89
+ 1471 17
= 833 23438
imp 23439 89
all 23440
imp 23441 89
imp 23442 89
imp 23437 23443
imp 23444 89
imp 1479 104
imp 23445 23446
all 23447
= 169 13941
imp 23449 89
all 23450
imp 23451 89
+ 13946 17
= 866 23453
imp 23454 89
all 23455
imp 23456 89
imp 23457 89
imp 23452 23458
imp 23459 89
= 7 13941
imp 23461 89
all 23462
imp 23463 89
+ 13946 5
= 866 23465
imp 23466 89
all 23467
imp 23468 89
imp 23469 89
imp 23464 23470
imp 23471 89
imp 23472 104
imp 23460 23473
all 23474
all 23475
= 1391 609
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
imp 607 23481
imp 23482 89
= 1391 761
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
imp 760 23488
imp 23489 89
imp 23490 104
imp 23483 23491
all 23492
all 23493
all 23494
spec 774 519 2807
spec 23495 127 23496
spec 23476 17 23497
spec 23448 1 23498
spec 23433 5 23499
imp 23379 23431
imp 2746 23501
imp 16026 842
imp 826 23503
all 23504
spec 23505 17 2807
spec 23502 1 23506
mp 2299 23507 2807
mp 15926 23508 2807
mp 23404 23500 23509
mp 23392 23510 2807
subst 23379 1 5 23511 2807
mp 23366 2807 23512
intro 23513
gen 23514
mp 23337 23354 23515
intro 23516
dne 23517
intro 23518
intro 23519
intro 23520
gen 23521
gen 23522
gen 23523
gen 23524
gen 23525
gen 23526
gen 23527
mp 900 23335 23528
intro 23529
imp 518 445
imp 362 23531
all 23532
imp 3411 89
imp 23533 23534
imp 23535 89
imp 23536 89
imp 362 23537
imp 23538 89
imp 23539 89
all 23540
+ 659 112
+ 23542 1
= 23543 5
imp 23544 89
all 23545
imp 23546 89
imp 23547 89
imp 448 23548
imp 23549 89
imp 23550 89
imp 362 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
spec 458 113 2807
spec 23556 5 23557
* 707 5
s 23559
= 706 23560
imp 23561 89
all 23562
imp 23563 89
* 1 23560
+ 23565 127
= 17 23566
imp 23567 89
all 23568
imp 23569 89
imp 23570 89
imp 23564 23571
imp 23572 89
= 169 666
imp 23574 89
all 23575
imp 23576 89
imp 23577 15824
all 23578
all 23579
imp 23580 89
imp 23573 23581
imp 23582 89
imp 23583 89
all 23584
imp 23585 89
imp 23586 89
all 23587
imp 23588 89
imp 842 794
imp 826 23590
all 23591
all 23592
imp 23593 89
all 23594
imp 3336 445
imp 362 23596
all 23597
imp 875 794
imp 23577 23599
all 23600
all 23601
imp 23602 89
all 23603
imp 23604 89
imp 3267 23605
imp 23598 23606
imp 362 23607
imp 16026 794
imp 658 23609
all 23610
all 23611
imp 23612 89
all 23613
imp 23614 89
imp 21831 23615
imp 448 23616
imp 362 23617
all 23618
= 1918 5
imp 23620 89
all 23621
imp 23622 89
= 1375 668
imp 23624 89
all 23625
imp 23626 89
imp 23627 89
imp 665 23628
imp 23629 89
imp 23630 794
imp 658 23631
all 23632
all 23633
imp 23634 89
all 23635
imp 23636 89
imp 23623 23637
imp 448 23638
imp 362 23639
all 23640
all 23641
spec 807 127 2807
spec 23642 112 23643
spec 23619 17 23644
spec 23608 1 23645
mp 362 23646 2807
mp 23533 23647 2807
= 1252 3406
imp 23649 89
all 23650
imp 23651 89
= 2665 23542
imp 23653 89
all 23654
imp 23655 89
imp 23547 3267
imp 23656 23657
spec 21834 18383 21835
spec 23658 1 23659
= 18383 18383
spec 23650 5 2807
refl 18383
law 23663
mp 23661 23662 23664
intro 23665
mp 23652 23660 23666
mp 3411 23667 2807
mp 3262 23648 23668
= 962 15768
imp 23670 89
all 23671
imp 23672 89
+ 15773 519
= 17 23674
imp 23675 89
all 23676
imp 23677 89
imp 23678 89
imp 23673 23679
imp 23680 89
imp 16026 483
imp 15785 23682
all 23683
all 23684
imp 23685 89
imp 23681 23686
imp 23687 89
imp 23688 89
all 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
* 707 112
s 23695
= 706 23696
imp 23697 89
all 23698
imp 23699 89
* 1 23696
+ 23701 127
= 5 23702
imp 23703 89
all 23704
imp 23705 89
imp 23706 89
imp 23700 23707
imp 23708 89
= 127 16003
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 16002 23714
imp 23715 89
= 112 16003
imp 23717 89
all 23718
imp 23719 89
imp 23720 89
imp 16002 23721
imp 23722 89
imp 23716 23723
imp 23577 23724
all 23725
all 23726
imp 23727 89
imp 23709 23728
imp 23729 89
imp 23730 89
all 23731
imp 3336 567
imp 362 23733
all 23734
imp 22494 644
imp 362 23736
all 23737
* 1243 127
s 23739
= 169 23740
imp 23741 89
all 23742
imp 23743 89
* 1 23740
+ 23745 17
= 5 23746
imp 23747 89
all 23748
imp 23749 89
imp 23750 89
imp 23744 23751
imp 23752 89
= 519 668
imp 23754 89
all 23755
imp 23756 89
imp 23757 89
imp 665 23758
imp 23759 89
imp 23760 682
imp 15785 23761
all 23762
all 23763
imp 23764 89
imp 23753 23765
imp 23766 89
imp 23767 89
all 23768
imp 23769 89
imp 441 23770
imp 23738 23771
imp 640 23772
imp 441 523
imp 362 23774
all 23775
= 5 23385
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
imp 23383 23781
imp 23782 89
= 659 835
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 832 23788
imp 23789 89
= 112 835
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
imp 832 23795
imp 23796 89
imp 23790 23797
imp 658 23798
all 23799
all 23800
imp 23801 89
imp 23783 23802
imp 23803 89
imp 23804 89
all 23805
imp 23806 89
imp 518 23807
imp 23776 23808
imp 514 23809
all 23810
spec 698 1 2807
spec 697 5 23812
spec 23811 112 23813
spec 23773 17 23814
mp 409 23815 2807
mp 23735 23816 2807
= 23543 17
imp 23818 89
all 23819
imp 23820 89
= 113 23542
imp 23822 89
all 23823
imp 23824 89
+ 666 127
= 128 23826
imp 23827 89
all 23828
imp 23829 89
+ 23826 1
= 23831 5
imp 23832 89
all 23833
imp 23834 89
imp 23835 779
imp 23830 23836
spec 21501 3406 21502
spec 23837 5 23838
+ 17 519
= 23840 3406
spec 23823 519 2807
spec 18348 519 18349
mp 23841 23842 23843
intro 23844
mp 23825 23839 23845
mp 23821 23846 2807
mp 117 23817 23847
= 1244 15798
imp 23849 89
all 23850
imp 23851 89
+ 15803 659
= 17 23853
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
imp 23852 23858
imp 23859 89
imp 16052 483
imp 1272 23861
all 23862
all 23863
imp 23864 89
imp 23860 23865
imp 23866 89
imp 23867 89
all 23868
imp 23869 89
imp 23870 89
all 23871
imp 23872 89
spec 23871 1 2807
imp 875 23723
imp 23577 23875
all 23876
all 23877
imp 23878 89
imp 23709 23879
imp 23880 89
spec 23689 17 2807
mp 23709 2807 2807
= 240 833
imp 23884 89
all 23885
imp 23886 89
= 519 16419
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
imp 16418 23892
imp 23893 89
= 127 16419
imp 23895 89
all 23896
imp 23897 89
imp 23898 89
imp 16418 23899
imp 23900 89
imp 23894 23901
imp 23887 23902
= 519 835
imp 23904 89
all 23905
imp 23906 89
imp 23907 89
imp 832 23908
imp 23909 89
imp 23790 23910
imp 1272 23911
all 23912
spec 23913 5 2807
spec 23903 1 23914
mp 23577 23915 2807
* 239 866
s 23917
= 7 23918
imp 23919 89
all 23920
imp 23921 89
* 1 23918
+ 23923 5
= 1391 23924
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
imp 23922 23929
imp 23930 89
imp 23931 23894
imp 23887 23932
imp 16052 23790
imp 1272 23934
all 23935
spec 23936 5 2807
spec 23933 1 23937
mp 23577 23938 2807
mp 875 23939 2807
mp 23716 23916 23940
intro 23941
intro 23942
gen 23943
gen 23944
mp 23878 23883 23945
intro 23946
mp 23881 23882 23947
intro 23948
mp 23691 23874 23949
intro 23950
intro 23951
mp 23727 2807 2807
intro 23953
intro 23954
mp 23729 2807 23955
intro 23956
dne 23957
mp 23727 23952 23958
intro 23959
intro 23883
intro 23961
mp 23729 2807 23962
intro 23963
dne 23964
mp 23709 23960 23965
intro 23966
mp 23730 23967 2807
mp 23873 2807 23968
intro 23969
gen 23970
mp 23732 23848 23971
intro 23972
dne 23973
mp 23694 2807 23974
intro 23975
gen 23976
mp 23595 23669 23977
intro 23978
dne 23979
intro 23980
mp 3411 2807 2807
intro 23982
intro 23983
mp 23535 2807 23984
intro 23985
dne 23986
mp 3411 23981 23987
intro 23988
mp 23533 2807 2807
intro 23990
intro 23991
mp 23535 2807 23992
intro 23993
dne 23994
mp 23533 23989 23995
intro 23996
mp 23536 2807 2807
intro 23998
intro 23999
mp 23538 2807 24000
intro 24001
dne 24002
mp 23536 23997 24003
intro 24004
mp 362 2807 2807
intro 24006
intro 24007
mp 23538 2807 24008
intro 24009
dne 24010
mp 362 24005 24011
intro 24012
mp 23539 24013 2807
mp 23589 2807 24014
intro 24015
gen 24016
mp 23541 23558 24017
intro 24018
dne 24019
gen 24020
gen 24021
gen 24022
gen 24023
mp 859 23530 24024
intro 24025
imp 842 23723
imp 2453 24027
all 24028
all 24029
imp 24030 89
all 24031
imp 24032 89
imp 441 24033
all 24034
spec 24034 5 2807
spec 92 5 2807
mp 13319 24036 24037
intro 24038
imp 18427 24027
all 24040
all 24041
imp 24042 89
all 24043
imp 24044 89
imp 391 24045
imp 24034 24046
all 24047
imp 15549 795
all 24049
all 24050
imp 24051 89
all 24052
imp 24053 89
imp 15604 24054
ind 24034
imp 16010 15567
imp 15549 24057
all 24058
all 24059
spec 24052 0 2807
mp 24060 24061 15622
intro 24062
intro 24063
mp 24055 24056 24064
mp 441 2807 2807
imp 875 682
imp 15531 24067
all 24068
all 24069
imp 24070 89
all 24071
imp 24072 89
imp 16426 89
all 24074
imp 842 89
all 24076
imp 24077 89
= 866 476
imp 24079 89
all 24080
imp 24081 89
imp 24082 89
imp 465 24083
imp 24084 89
imp 24085 89
all 24086
imp 24087 89
all 24088
spec 493 519 2807
spec 24089 127 24090
spec 24078 5 24091
imp 16026 23797
imp 15653 24093
all 24094
all 24095
imp 24096 89
all 24097
imp 24098 89
= 169 14529
imp 24100 89
all 24101
imp 24102 89
+ 14534 17
= 5 24104
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
imp 24103 24109
imp 24110 89
imp 23910 23797
imp 826 24112
all 24113
all 24114
imp 24115 89
imp 24111 24116
imp 24117 89
imp 24118 89
all 24119
= 287 519
imp 24121 89
all 24122
imp 24123 89
= 59 659
imp 24125 89
all 24126
imp 24127 89
imp 3336 24128
imp 362 24129
all 24130
= 169 15031
imp 24132 89
all 24133
imp 24134 89
+ 15036 17
= 5 24136
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
imp 24135 24141
imp 24142 89
= 659 868
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
imp 865 24148
imp 24149 89
= 112 868
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
imp 865 24155
imp 24156 89
imp 24150 24157
imp 23577 24158
all 24159
all 24160
imp 24161 89
imp 24143 24162
imp 24163 89
imp 24164 89
all 24165
imp 24166 89
imp 3336 24167
imp 24131 24168
imp 24124 24169
= 287 659
imp 24171 89
all 24172
imp 24173 89
= 59 666
imp 24175 89
all 24176
imp 24177 89
imp 441 24178
imp 362 24179
all 24180
= 5 23359
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
imp 23358 24186
imp 24187 89
= 666 16019
imp 24189 89
all 24190
imp 24191 89
imp 24192 89
imp 16018 24193
imp 24194 89
= 112 16019
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 16018 24200
imp 24201 89
imp 24195 24202
imp 658 24203
all 24204
all 24205
imp 24206 89
imp 24188 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 22494 24212
imp 24181 24213
imp 24174 24214
all 24215
= 833 668
imp 24217 89
all 24218
imp 24219 89
imp 24220 89
imp 665 24221
imp 24222 89
imp 24223 682
imp 658 24224
all 24225
all 24226
imp 24227 89
imp 654 24228
imp 24229 89
imp 24230 89
all 24231
imp 24232 89
imp 441 24233
imp 647 24234
imp 640 24235
all 24236
all 24237
spec 698 5 2807
spec 24238 112 24239
spec 24216 17 24240
spec 24170 1 24241
mp 514 24242 2807
= 8 666
imp 24244 89
all 24245
imp 24246 89
imp 24247 24128
imp 362 24248
spec 24249 1 2807
mp 362 24250 2807
= 128 659
imp 24252 89
all 24253
imp 24254 89
imp 3262 108
imp 3379 24256
spec 124 112 21740
spec 24257 519 24258
mp 518 24259 2807
mp 24255 24260 2807
mp 22494 24251 24261
intro 24262
intro 24263
gen 24264
mp 526 24243 24265
= 2815 127
imp 24267 89
all 24268
imp 24269 89
imp 23623 108
imp 16176 24271
spec 124 659 21740
spec 24272 112 24273
= 7 14514
imp 24275 89
all 24276
imp 24277 89
+ 14519 5
= 833 24279
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
imp 24278 24284
imp 24285 89
= 8 833
imp 24287 89
all 24288
imp 24289 89
imp 24286 24290
= 8 866
imp 24292 89
all 24293
imp 24294 89
imp 875 24295
all 24296
= 8 1391
imp 24298 89
all 24299
imp 24300 89
imp 23347 24301
all 24302
all 24303
spec 703 659 2807
spec 24304 519 24305
spec 24297 17 24306
spec 24291 1 24307
mp 16426 24308 2807
mp 24247 24274 24309
mp 24270 24310 2807
mp 518 24266 24311
imp 16052 24157
imp 15666 24313
all 24314
all 24315
imp 24316 89
all 24317
imp 24318 89
spec 24317 1 2807
= 5 519
imp 24321 89
= 240 666
imp 24323 89
all 24324
imp 24325 89
= 659 23465
imp 24327 89
all 24328
imp 24329 89
imp 24330 89
imp 23464 24331
imp 24332 89
= 127 23465
imp 24334 89
all 24335
imp 24336 89
imp 24337 89
imp 23464 24338
imp 24339 89
imp 24333 24340
imp 24326 24341
= 519 16019
imp 24343 89
all 24344
imp 24345 89
imp 24346 89
imp 16018 24347
imp 24348 89
imp 24195 24349
imp 15785 24350
all 24351
spec 24352 5 2807
spec 24342 1 24353
mp 826 24354 2807
= 7 13926
imp 24356 89
all 24357
imp 24358 89
+ 13931 5
= 1375 24360
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
imp 24359 24365
imp 24366 89
imp 24367 24333
imp 24326 24368
imp 8515 24195
imp 15785 24370
all 24371
spec 24372 5 2807
spec 24369 1 24373
mp 826 24374 2807
mp 16026 24375 2807
mp 23910 24355 24376
intro 24377
spec 16178 519 16179
spec 16185 519 16186
mp 15653 24380 2807
mp 2070 24379 24381
mp 24322 24382 2807
mp 826 24378 24383
mp 23797 2807 24384
intro 24385
= 127 12745
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 12744 24391
imp 24392 89
subst 16261 5 519 2807 16263
= 7 8383
imp 24395 89
all 24396
imp 24397 89
* 1 8383
+ 24399 5
= 1391 24400
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
imp 24398 24405
imp 24406 89
* 1752 833
s 24408
= 7 24409
imp 24410 89
all 24411
imp 24412 89
* 1 24409
+ 24414 5
= 127 24415
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
imp 24413 24420
imp 24421 89
= 706 8383
imp 24423 89
all 24424
imp 24425 89
+ 24399 127
= 1391 24427
imp 24428 89
all 24429
imp 24430 89
imp 24431 89
imp 24426 24432
imp 24433 89
= 962 7918
imp 24435 89
all 24436
imp 24437 89
* 1 7918
+ 24439 519
= 1375 24440
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
imp 24438 24445
imp 24446 89
= 7 7918
imp 24448 89
all 24449
imp 24450 89
+ 24439 5
= 1375 24452
imp 24453 89
all 24454
imp 24455 89
imp 24456 89
imp 24451 24457
imp 24458 89
imp 24459 2910
imp 24447 24460
= 169 7255
imp 24462 89
all 24463
imp 24464 89
* 1 7255
+ 24466 17
= 1357 24467
imp 24468 89
all 24469
imp 24470 89
imp 24471 89
imp 24465 24472
imp 24473 89
= 7 7255
imp 24475 89
all 24476
imp 24477 89
+ 24466 5
= 1357 24479
imp 24480 89
all 24481
imp 24482 89
imp 24483 89
imp 24478 24484
imp 24485 89
imp 24486 104
imp 24474 24487
all 24488
* 239 1357
s 24490
= 169 24491
imp 24492 89
all 24493
imp 24494 89
* 1 24491
+ 24496 17
= 1418 24497
imp 24498 89
all 24499
imp 24500 89
imp 24501 89
imp 24495 24502
imp 24503 89
= 7 24491
imp 24505 89
all 24506
imp 24507 89
+ 24496 5
= 1418 24509
imp 24510 89
all 24511
imp 24512 89
imp 24513 89
imp 24508 24514
imp 24515 89
imp 24516 104
imp 24504 24517
all 24518
all 24519
= 1425 609
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
imp 607 24525
imp 24526 89
= 1425 761
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 760 24532
imp 24533 89
imp 24534 104
imp 24527 24535
all 24536
all 24537
all 24538
spec 774 866 2807
spec 24539 833 24540
spec 24520 519 24541
spec 24489 112 24542
spec 24461 1 24543
mp 24434 24544 2807
mp 24407 24545 2807
subst 24422 112 1 24546 2807
intro 24547
subst 18833 519 5 24394 18845
subst 13247 5 519 24549 2807
mp 24407 24548 24550
subst 24393 519 5 24394 24551
mp 23797 2807 24552
intro 24553
mp 24322 24386 24554
intro 24555
dne 24556
intro 24557
intro 24558
gen 24559
gen 24560
mp 24096 24320 24561
intro 24562
intro 24563
mp 24115 2807 2807
intro 24565
intro 24566
mp 24117 2807 24567
intro 24568
dne 24569
mp 24115 24564 24570
intro 24571
mp 24111 2807 2807
intro 24573
intro 24574
mp 24117 2807 24575
intro 24576
dne 24577
mp 24111 24572 24578
intro 24579
mp 24118 24580 2807
mp 24319 2807 24581
intro 24582
gen 24583
mp 24120 24312 24584
intro 24585
dne 24586
mp 24099 2807 24587
intro 24588
gen 24589
mp 24075 24092 24590
intro 24591
dne 24592
mp 24073 2807 24593
intro 24594
gen 24595
mp 24032 24066 24596
intro 24597
dne 24598
intro 24599
imp 186 108
imp 15634 24601
spec 124 193 21740
spec 24602 17 24603
spec 102 1 2807
mp 102 24604 24605
mp 391 24606 2807
mp 441 24600 24607
intro 24608
intro 24609
gen 24610
mp 24048 24065 24611
mp 24035 24039 24612
intro 24613
intro 24614
intro 24615
gen 24616
gen 24617
gen 24618
gen 24619
mp 808 24026 24620
intro 24621
+ 617 5
= 24623 519
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
imp 760 24628
imp 24629 89
+ 617 17
= 24631 519
imp 24632 89
all 24633
imp 24634 89
imp 24635 89
imp 607 24636
imp 24637 89
= 240 14529
imp 24639 89
all 24640
imp 24641 89
* 14529 1
+ 24643 112
= 24644 659
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
imp 24642 24649
imp 24650 89
+ 24643 5
= 24652 659
imp 24653 89
all 24654
imp 24655 89
imp 24656 89
imp 14533 24657
imp 24658 89
imp 24659 1526
imp 24651 24660
* 15031 1
+ 24662 17
= 24663 666
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
imp 24135 24668
imp 24669 89
+ 24662 5
= 24671 666
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
imp 15035 24676
imp 24677 89
imp 24678 104
imp 24670 24679
all 24680
= 731 833
imp 24682 89
all 24683
imp 24684 89
imp 24685 89
imp 730 24686
imp 24687 89
= 375 833
imp 24689 89
all 24690
imp 24691 89
imp 24692 89
imp 373 24693
imp 24694 89
imp 24695 104
imp 24688 24696
all 24697
all 24698
spec 750 127 2807
spec 24699 460 24700
spec 24681 5 24701
spec 24661 1 24702
imp 14542 24659
* 661 1
+ 24705 5
= 24706 666
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
imp 665 24711
imp 24712 89
imp 675 24713
all 24714
= 833 476
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
imp 465 24720
imp 24721 89
= 467 833
imp 24723 89
all 24724
imp 24725 89
imp 24726 89
imp 465 24727
imp 24728 89
imp 24722 24729
all 24730
all 24731
spec 755 127 2807
spec 24732 112 24733
spec 24715 17 24734
spec 24704 5 24735
mp 616 24736 2807
mp 24638 24703 24737
spec 24704 1 24735
mp 768 24739 2807
mp 24630 24738 24740
intro 24741
intro 24742
gen 24743
gen 24744
gen 24745
gen 24746
gen 24747
mp 775 24622 24748
intro 24749
mp 465 2807 11166
mp 480 2807 2807
intro 24752
intro 24753
mp 482 2807 24754
intro 24755
dne 24756
spec 24633 1 2807
* 575 5
+ 24759 17
= 24760 1
subst 2726 127 476 2807 22248
= 24760 42
= 617 608
spec 66 461 2807
spec 24764 1 24765
refl 467
law 24767
subst 24763 466 475 24766 24768
subst 24761 476 127 24762 24769
mp 468 24758 24770
intro 24771
mp 24635 2807 24772
intro 24773
gen 24774
mp 479 24757 24775
intro 24776
dne 24777
mp 471 24751 24778
intro 24779
intro 24780
gen 24781
gen 24782
gen 24783
gen 24784
mp 756 24750 24785
intro 24786
imp 717 89
all 24788
+ 712 17
= 713 24790
= 18969 18347
imp 24792 3139
spec 22240 17 22241
spec 24793 712 24794
* 707 17
+ 24796 127
= 24797 1
* 707 1
+ 24799 112
+ 24796 112
= 24800 24801
imp 441 1526
imp 121 24803
spec 214 5 2807
spec 24804 1 24805
= 240 707
imp 24807 89
all 24808
imp 24809 89
= 706 1243
imp 24811 89
all 24812
imp 24813 89
+ 23559 112
= 24815 659
+ 24799 127
= 24817 659
imp 24818 204
imp 24816 24819
imp 24814 24820
= 962 1752
imp 24822 89
all 24823
imp 24824 89
+ 15767 127
= 24826 666
* 1243 1
+ 24828 519
= 24829 666
imp 24830 204
imp 24827 24831
imp 24825 24832
all 24833
= 1244 1588
imp 24835 89
all 24836
imp 24837 89
+ 8587 519
= 24839 833
* 1752 1
+ 24841 17
= 24842 833
imp 24843 204
imp 24840 24844
imp 24838 24845
all 24846
all 24847
= 706 1720
imp 24849 89
all 24850
imp 24851 89
+ 8600 112
= 24853 866
* 1588 1
+ 24855 17
= 24856 866
imp 24857 204
imp 24854 24858
imp 24852 24859
all 24860
all 24861
all 24862
= 713 1391
= 716 1391
imp 24865 204
imp 24864 24866
imp 711 24867
all 24868
all 24869
all 24870
all 24871
spec 725 519 2807
spec 24872 127 24873
spec 24863 17 24874
spec 24848 112 24875
spec 24834 1 24876
spec 24821 5 24877
mp 24810 24878 2807
mp 717 24879 2807
mp 714 24880 2807
mp 108 24806 24881
= 24797 659
= 24800 659
imp 24884 441
imp 24883 24885
imp 8577 24886
+ 15767 519
= 24888 666
+ 24828 127
= 24890 666
imp 24891 204
imp 24889 24892
imp 8581 24893
all 24894
+ 8587 659
= 24896 833
imp 24897 24844
imp 8597 24898
all 24899
all 24900
spec 24863 112 24874
spec 24901 17 24902
spec 24895 5 24903
spec 24887 1 24904
mp 711 24905 2807
mp 714 24906 2807
mp 717 24907 2807
mp 204 24882 24908
subst 16261 5 1 24909 16263
subst 20825 1 5 24910 20839
refl 24790
law 24912
subst 24802 5 1 24911 24913
= 1 24815
refl 716
law 24916
subst 24915 716 519 2807 24917
subst 2988 716 24790 24914 24918
subst 24798 519 24790 24919 2807
mp 24791 24795 24920
mp 2706 2807 24921
intro 24922
gen 24923
mp 24789 2807 24924
intro 24925
dne 24926
mp 37 2807 24927
intro 24928
gen 24929
mp 734 2807 24930
intro 24931
dne 24932
intro 24933
mp 742 2807 2807
intro 24935
intro 24936
mp 744 2807 24937
intro 24938
dne 24939
mp 742 24934 24940
intro 24941
mp 373 2807 2807
intro 24943
intro 24944
mp 744 2807 24945
intro 24946
dne 24947
mp 373 24942 24948
intro 24949
mp 745 24950 2807
intro 24951
mp 735 2807 2807
intro 24953
intro 24954
mp 737 2807 24955
intro 24956
dne 24957
mp 735 24952 24958
intro 24959
mp 730 2807 2807
intro 24961
intro 24962
mp 737 2807 24963
intro 24964
dne 24965
mp 730 24960 24966
intro 24967
mp 738 24968 2807
intro 24969
intro 24970
gen 24971
gen 24972
gen 24973
gen 24974
mp 751 24787 24975
intro 24976
s 24797
+ 24978 1
= 24979 24797
imp 24980 89
all 24981
imp 24982 89
spec 181 713 2807
+ 24815 1
= 24985 24797
imp 24986 89
all 24987
imp 24988 89
= 24979 24815
imp 24990 89
all 24991
imp 24992 89
* 1243 112
+ 24994 519
s 24995
+ 24996 1
* 1243 17
+ 24998 127
= 24997 24999
imp 25000 89
all 25001
imp 25002 89
+ 24999 1
= 25004 5
imp 25005 89
all 25006
imp 25007 89
= 24997 5
imp 25009 89
all 25010
imp 25011 89
imp 25008 25012
imp 25003 25013
* 1752 127
+ 25015 659
s 25016
+ 25017 1
= 25018 17
imp 25019 89
all 25020
imp 25021 89
= 25018 5
imp 25023 89
all 25024
imp 25025 89
imp 108 25026
imp 25022 25027
all 25028
s 713
spec 125 25030 2807
spec 25029 716 25031
spec 25014 713 25032
+ 24796 707
+ 25034 1
= 25035 24815
imp 25036 89
all 25037
imp 25038 89
= 24979 25034
imp 25040 89
all 25041
imp 25042 89
+ 24994 1243
= 24997 25044
imp 25045 89
all 25046
imp 25047 89
+ 25044 1
= 25049 5
imp 25050 89
all 25051
imp 25052 89
imp 25053 25012
imp 25048 25054
+ 712 705
spec 25029 25056 25031
spec 25055 716 25057
+ 24796 705
+ 25059 1
= 25060 25034
imp 25061 89
all 25062
imp 25063 89
= 24979 25059
imp 25065 89
all 25066
imp 25067 89
+ 24994 707
= 24997 25069
imp 25070 89
all 25071
imp 25072 89
+ 25069 1
= 25074 5
imp 25075 89
all 25076
imp 25077 89
imp 25078 25012
imp 25073 25079
+ 712 239
spec 25029 25081 25031
spec 25080 25056 25082
= 25030 25081
= 24978 1
imp 25085 25012
spec 110 25030 2807
spec 25086 25081 25087
= 1 25059
addS 712 112
law 25090
refl 25081
law 25092
subst 25089 25081 25030 25091 25093
mp 25084 25088 25094
mp 25068 25083 25095
+ 24796 1
= 25097 24796
imp 25098 89
all 25099
imp 25100 89
+ 24994 1
= 25102 24994
imp 25103 89
all 25104
imp 25105 89
+ 24994 5
= 25074 25107
imp 25108 89
all 25109
imp 25110 89
imp 3306 25111
imp 25106 25112
+ 25015 1
= 25114 25015
imp 25115 89
all 25116
imp 25117 89
+ 25015 17
+ 25119 1
+ 25015 5
= 25120 25121
imp 25122 89
all 25123
imp 25124 89
imp 108 25125
imp 25118 25126
all 25127
* 1588 519
+ 25129 1
= 25130 112
imp 25131 89
all 25132
imp 25133 89
+ 25129 17
+ 25135 1
= 25136 135
imp 25137 89
all 25138
imp 25139 89
imp 108 25140
imp 25134 25141
all 25142
all 25143
spec 144 712 2807
spec 25144 712 25145
spec 25128 239 25146
spec 25113 705 25147
spec 92 712 2807
mp 25101 25148 25149
mp 711 25150 2807
mp 25064 25096 25151
mp 25043 25058 25152
+ 23559 1
= 25154 24815
imp 25155 89
all 25156
imp 25157 89
= 25035 23559
imp 25159 89
all 25160
imp 25161 89
= 25049 24998
imp 25163 89
all 25164
imp 25165 89
+ 24998 1
= 25167 5
imp 25168 89
all 25169
imp 25170 89
imp 25171 25053
imp 25166 25172
+ 25015 1752
+ 25174 1
= 25175 17
imp 25176 89
all 25177
imp 25178 89
= 25175 5
imp 25180 89
all 25181
imp 25182 89
imp 108 25183
imp 25179 25184
all 25185
spec 125 25056 2807
spec 25186 715 25187
spec 25173 716 25188
* 707 168
+ 25190 1
= 25191 23559
imp 25192 89
all 25193
imp 25194 89
= 25035 25190
imp 25196 89
all 25197
imp 25198 89
* 1243 239
= 25049 25200
imp 25201 89
all 25202
imp 25203 89
+ 25200 1
= 25205 5
imp 25206 89
all 25207
imp 25208 89
imp 25209 25053
imp 25204 25210
* 705 6
spec 25186 25212 25187
spec 25211 715 25213
= 25056 25212
= 25034 1
imp 25216 25053
spec 110 25056 2807
spec 25217 25212 25218
= 1 25190
mulS 705 5
law 25221
refl 25212
law 25223
subst 25220 25212 25056 25222 25224
mp 25215 25219 25225
mp 25199 25214 25226
= 25205 15767
imp 25228 89
all 25229
imp 25230 89
imp 1087 25231
imp 21853 25232
= 1753 1752
imp 25234 89
all 25235
imp 25236 89
= 8599 8587
imp 25238 89
all 25239
imp 25240 89
imp 108 25241
imp 25237 25242
all 25243
spec 8617 705 8618
spec 25244 6 25245
spec 25233 1 25246
spec 92 705 2807
mp 21849 25247 25248
mp 186 25249 2807
mp 25195 25227 25250
mp 25162 25189 25251
= 716 716
spec 25156 17 2807
mp 25253 25254 24917
intro 25255
mp 25158 25252 25256
mp 25039 25153 25257
mp 24993 25033 25258
= 716 713
= 24815 1
imp 25261 25008
spec 110 716 2807
spec 25262 713 25263
= 1 24797
refl 713
law 25266
subst 25265 713 519 2807 25267
subst 25261 519 713 25268 2807
mp 25260 25264 25269
mp 24989 25259 25270
mp 24983 24984 25271
intro 25272
imp 204 89
spec 221 1 2807
spec 220 5 25275
mp 25274 25276 2807
mp 186 25273 25277
intro 25278
dne 25279
intro 25280
intro 25281
intro 25282
gen 25283
gen 25284
gen 25285
gen 25286
gen 25287
gen 25288
mp 726 24977 25289
intro 25290
+ 5 475
= 25292 127
spec 3377 475 2807
* 5 575
+ 17 25295
= 25296 1
spec 22048 475 22049
subst 25297 476 127 24762 25298
mp 25293 25294 25299
intro 25300
mp 3379 2807 25301
intro 25302
gen 25303
mp 479 24757 25304
intro 25305
dne 25306
intro 25307
gen 25308
gen 25309
gen 25310
gen 25311
mp 704 25291 25312
intro 25313
* 7816 1
* 14529 17
s 25316
= 25315 25317
imp 25318 89
all 25319
imp 25320 89
imp 3138 25321
all 25322
imp 25323 89
all 25324
imp 204 523
imp 362 25326
all 25327
* 1361 1
* 13956 17
s 25330
= 25329 25331
imp 25332 89
all 25333
imp 25334 89
imp 391 25335
all 25336
imp 25337 89
all 25338
imp 25339 89
imp 25328 25340
imp 514 25341
spec 589 17 2807
spec 25342 5 25343
mp 640 25344 2807
mp 647 25345 2807
+ 14534 112
= 5 25347
imp 25348 89
all 25349
imp 25350 89
imp 25351 89
imp 24642 25352
imp 25353 89
imp 842 23797
imp 826 25355
all 25356
all 25357
imp 25358 89
imp 25354 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
s 24759
* 574 519
+ 25366 17
* 25365 25367
+ 519 25368
= 25369 609
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
imp 607 25374
imp 25375 89
* 15031 112
s 25377
* 15030 666
+ 25379 127
* 25378 25380
+ 666 25381
= 25382 668
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
imp 665 25387
imp 25388 89
imp 675 25389
imp 658 25390
all 25391
all 25392
imp 25393 89
imp 25376 25394
imp 25395 89
s 466
* 460 127
+ 25398 5
* 25397 25399
+ 127 25400
spec 25362 25401 2807
= 25 574
imp 25403 89
all 25404
imp 25405 89
spec 20209 460 20210
= 128 574
imp 25408 89
all 25409
imp 25410 89
imp 3262 121
imp 2053 25412
spec 20937 112 20938
spec 25413 460 25414
mp 20220 25415 2807
+ 19121 1
= 25417 574
imp 25418 89
all 25419
imp 25420 89
= 128 19121
imp 25422 89
all 25423
imp 25424 89
= 1252 19124
imp 25426 89
all 25427
imp 25428 89
+ 19124 1
= 25430 5
imp 25431 89
all 25432
imp 25433 89
imp 25434 3262
imp 25429 25435
spec 8656 18695 8657
spec 25436 460 25437
= 112 18695
imp 2910 3262
spec 110 112 2807
spec 25440 18695 25441
= 1 19121
spec 56 112 2807
refl 18695
law 25445
subst 25443 18695 112 25444 25446
mp 25439 25442 25447
mp 25425 25438 25448
= 287 239
imp 25450 89
all 25451
imp 25452 89
= 287 705
imp 25454 89
all 25455
imp 25456 89
= 25430 712
imp 25458 89
all 25459
imp 25460 89
imp 3262 25461
imp 25457 25462
= 287 707
imp 25464 89
all 25465
imp 25466 89
+ 18693 1
= 25468 23559
imp 25469 89
all 25470
imp 25471 89
imp 108 25472
imp 25467 25473
all 25474
= 25468 148
imp 25476 89
all 25477
imp 25478 89
imp 108 25479
imp 640 25480
all 25481
all 25482
spec 157 51 2807
spec 25483 168 25484
spec 25475 112 25485
spec 25463 112 25486
spec 368 17 2807
mp 25453 25487 25488
spec 92 112 2807
mp 14482 25489 25490
mp 25421 25449 25491
mp 25411 25416 25492
mp 25406 25407 25493
mp 607 2807 25494
* 1 25399
+ 25496 127
* 25497 461
+ 25498 5
= 25401 25499
spec 25371 25497 2807
s 617
* 25502 25367
+ 519 25503
* 1 25367
+ 25505 519
* 25506 575
+ 25507 17
= 25504 25508
s 24643
* 14528 659
+ 25511 5
* 25510 25512
+ 659 25513
* 1 25512
+ 25515 659
* 25516 14529
+ 25517 5
= 25514 25518
all 25519
s 24662
* 15030 17
+ 25522 5
* 25521 25523
+ 17 25524
* 1 25523
+ 25526 17
* 25527 15031
+ 25528 5
= 25525 25529
all 25530
all 25531
spec 602 460 2807
spec 25532 127 25533
spec 25520 5 25534
spec 25509 1 25535
mp 25500 25501 25536
intro 25537
mp 25373 25495 25538
intro 25539
mp 25376 2807 25540
= 24705 25381
imp 25542 89
all 25543
imp 25544 89
* 15913 1
= 25546 5
imp 25547 89
all 25548
imp 25549 89
+ 833 5
= 25551 23359
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
imp 23358 25556
imp 25557 89
imp 25550 25558
imp 23366 25559
+ 25511 112
* 25317 25561
= 169 8483
imp 25563 89
all 25564
imp 25565 89
+ 23371 17
= 866 25567
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
imp 25566 25572
imp 25573 89
* 8483 1
= 25575 5
imp 25576 89
all 25577
imp 25578 89
+ 866 5
= 25580 25567
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
imp 25566 25585
imp 25586 89
imp 25579 25587
imp 25574 25588
all 25589
= 169 23918
imp 25591 89
all 25592
imp 25593 89
+ 23923 17
= 1391 25595
imp 25596 89
all 25597
imp 25598 89
imp 25599 89
imp 25594 25600
imp 25601 89
* 23918 1
= 25603 5
imp 25604 89
all 25605
imp 25606 89
+ 1391 5
= 25608 25595
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 25594 25613
imp 25614 89
imp 25607 25615
imp 25602 25616
all 25617
all 25618
= 1375 609
imp 25620 89
all 25621
imp 25622 89
imp 25623 89
imp 607 25624
imp 25625 89
+ 1375 5
= 25627 609
imp 25628 89
all 25629
imp 25630 89
imp 25631 89
imp 607 25632
imp 25633 89
imp 621 25634
imp 25626 25635
all 25636
all 25637
all 25638
spec 635 659 2807
spec 25639 519 25640
spec 25619 5 25641
spec 25590 1 25642
spec 25560 25562 25643
mp 675 25644 2807
= 24705 25378
imp 25646 89
all 25647
imp 25648 89
* 1243 666
s 25650
* 25651 127
s 25652
= 25546 25653
imp 25654 89
all 25655
imp 25656 89
* 25653 5
= 25546 25658
imp 25659 89
all 25660
imp 25661 89
imp 25657 25662
= 25575 17
imp 25664 89
all 25665
imp 25666 89
= 25575 69
imp 25668 89
all 25669
imp 25670 89
imp 25667 25671
all 25672
spec 429 7816 2807
spec 25673 25317 25674
spec 25663 25561 25675
* 6590 1
= 25677 25653
imp 25678 89
all 25679
imp 25680 89
imp 12807 25681
spec 25682 5 2807
mp 658 25683 2807
mp 25649 25676 25684
mp 25545 25645 25685
intro 25686
intro 25687
gen 25688
gen 25689
mp 25393 25541 25690
intro 25691
mp 25396 25402 25692
intro 25693
mp 25364 2807 25694
intro 25695
gen 25696
mp 25325 25346 25697
intro 25698
dne 25699
intro 25700
intro 25701
intro 25702
gen 25703
gen 25704
gen 25705
gen 25706
mp 699 25314 25707
intro 25708
mp 607 2807 2807
intro 25710
intro 25711
mp 615 2807 25712
intro 25713
dne 25714
mp 607 2807 25715
mp 613 2807 2807
intro 25717
intro 25718
mp 615 2807 25719
intro 25720
dne 25721
= 3290 25347
imp 25723 89
all 25724
imp 25725 89
= 24643 17
imp 25727 89
all 25728
+ 666 112
+ 15036 127
= 25730 25731
imp 25732 89
all 25733
imp 25734 89
* 8 14529
+ 25736 112
= 3290 25737
spec 25733 8 2807
* 18 15031
+ 25740 127
= 18347 25741
* 5 14529
+ 25743 112
subst 18825 659 25744 2807 19344
* 17 15031
+ 25746 127
+ 25747 1
= 25748 25741
* 15031 5
= 1 25750
refl 24643
law 25752
subst 25751 24643 17 2807 25753
subst 20275 17 24643 25754 20277
+ 25747 25750
= 25756 1
* 127 519
* 1 25758
* 5 25758
* 5 519
+ 25761 112
+ 25760 25762
+ 5 25763
+ 19189 25764
+ 25759 25765
+ 1 25766
= 1 25741
= 25741 1
+ 25760 25761
+ 5 25770
+ 19189 25771
+ 25759 25772
+ 1 25773
+ 25774 112
* 519 659
* 5 25776
* 5 659
* 17 25776
* 17 659
+ 25779 25780
+ 17 25781
+ 25778 25782
+ 25777 25783
+ 5 25784
+ 25785 127
= 25786 1
+ 25773 112
+ 1 25788
+ 25784 127
+ 5 25790
= 25791 8
= 25790 1
+ 25772 112
+ 25759 25794
+ 25783 127
+ 25777 25796
+ 25777 1
= 25797 25798
= 25796 1
+ 25771 112
+ 19189 25801
+ 25782 127
+ 25778 25803
+ 25778 1
= 25804 25805
= 25803 1
+ 25770 112
+ 5 25808
+ 25781 127
+ 17 25810
= 25811 25
+ 25781 1
+ 25780 1
+ 25779 25814
= 25813 25815
* 659 666
* 112 25817
+ 25818 5
+ 25819 1
+ 25818 8
= 25820 25821
all 25822
spec 23 25760 2807
spec 25823 25761 25824
spec 25816 112 25825
refl 25809
law 25827
subst 25812 25808 25763 25826 25828
+ 25782 1
+ 17 25813
= 25830 25831
spec 21345 25770 21346
spec 25832 112 25833
subst 25807 25809 25764 25829 25834
refl 25802
law 25836
subst 25806 25801 25764 25835 25837
+ 25783 1
+ 25778 25830
= 25839 25840
* 17 666
+ 25842 5
+ 25843 1
+ 25842 8
= 25844 25845
all 25846
spec 23 19189 2807
spec 25847 25771 25848
spec 25841 112 25849
subst 25800 25802 25765 25838 25850
refl 25795
law 25852
subst 25799 25794 25765 25851 25853
+ 25784 1
+ 25777 25839
= 25855 25856
* 17 25817
+ 25858 5
+ 25859 1
+ 25858 8
= 25860 25861
all 25862
spec 23 25759 2807
spec 25863 25772 25864
spec 25857 112 25865
subst 25793 25795 25766 25854 25866
refl 25789
law 25868
subst 25792 25788 25766 25867 25869
+ 25785 1
+ 5 25855
= 25871 25872
spec 22 25773 18528
spec 25873 112 25874
subst 25787 25789 25767 25870 25875
= 25741 18969
= 25740 1
+ 25758 519
+ 51 25879
* 13 25880
+ 25776 659
+ 51 25882
* 1011 25883
= 25884 1
+ 25759 19189
+ 1 25886
+ 25887 25771
+ 25777 25778
+ 5 25889
+ 25890 25782
= 25891 1
+ 25886 25771
+ 1 25893
+ 25889 25782
+ 5 25895
= 25896 8
+ 25889 1
+ 25777 25805
= 25898 25899
spec 25863 19189 25864
spec 25900 25771 25901
refl 25894
law 25903
subst 25897 25893 25773 25902 25904
+ 25890 1
+ 5 25898
= 25906 25907
spec 22 25886 18528
spec 25908 25771 25909
subst 25892 25894 25774 25905 25910
* 1 25880
* 5 25880
+ 25912 25913
* 5 25883
* 17 25883
+ 25915 25916
= 25917 1
+ 25887 25913
+ 25890 25916
= 25920 25906
= 25916 1
* 5 25879
+ 21993 25923
* 17 25882
+ 18665 25925
= 25926 1
+ 5 25923
+ 17 25925
= 25929 25
+ 25776 1
* 17 25931
+ 25779 70
= 25932 25933
spec 22006 25758 22007
spec 25934 519 25935
refl 25928
law 25937
subst 25930 25923 25770 25936 25938
+ 1 25925
= 25926 25940
refl 25924
law 25942
subst 25941 21993 5 21996 25943
subst 25927 25928 25771 25939 25944
spec 22002 25879 22008
subst 25922 25924 25771 25945 25946
refl 25919
law 25948
subst 25921 25913 25771 25947 25949
+ 1 25916
= 25917 25951
= 25915 1
* 1 25879
+ 52 25954
* 5 25882
+ 21993 25956
= 25957 1
+ 1 25954
+ 5 25956
= 25960 8
* 5 25931
+ 25777 59
= 25962 25963
spec 74 1 2807
spec 73 25758 25965
spec 25964 519 25966
refl 25959
law 25968
subst 25961 25954 25886 25967 25969
+ 1 25956
= 25957 25971
spec 53 1 2807
refl 25955
law 25974
subst 25972 52 1 25973 25975
subst 25958 25959 25887 25970 25976
* 5 287
+ 21993 59
= 25978 25979
spec 73 51 25965
spec 25980 25879 25981
subst 25953 25955 25887 25977 25982
refl 25914
law 25984
subst 25952 25912 25887 25983 25985
subst 25918 25919 25888 25950 25986
* 1011 1
+ 59 70
= 25988 25989
spec 80 1 2807
spec 79 5 25991
spec 25990 25880 25992
subst 25885 25914 25888 25987 25993
subst 25885 25888 25774 25911 25994
* 13 14529
* 1011 15031
= 25997 25988
= 15031 1
+ 25879 51
+ 25882 51
= 26001 1
+ 25758 19643
+ 25776 287
+ 51 25931
= 26004 26005
+ 25817 8
+ 25817 1
+ 5 26008
= 26007 26009
all 26010
spec 34 25758 2807
spec 26011 51 26012
spec 26006 519 26013
+ 25758 19702
+ 659 51
+ 25776 26016
= 26017 25931
= 2665 22533
spec 15 519 2807
spec 26019 51 26020
refl 26015
law 26022
subst 26018 19702 19643 26021 26023
+ 25882 1
+ 25776 2665
= 26025 26026
+ 25817 5
+ 26028 1
= 26029 26007
all 26030
spec 23 25758 2807
spec 26031 519 26032
spec 26027 51 26033
subst 26002 26015 26003 26024 26034
subst 26002 26003 25880 26014 26035
s 25879
= 1 26001
+ 25879 0
s 26039
+ 25882 0
s 26041
= 26042 193
add0 25879
law 26044
refl 26040
law 26046
subst 26043 26039 25879 26045 26047
addS 25879 0
law 26049
subst 26002 26040 26037 26048 26050
refl 26000
law 26052
subst 26038 26000 26037 26051 26053
= 15031 193
= 15030 1
* 19638 519
* 19643 659
= 26058 1
+ 519 25758
spec 26019 25758 26020
+ 19124 25758
* 51 659
+ 26063 25776
+ 1 25776
= 26064 26065
spec 56 519 2807
refl 26062
law 26068
subst 26066 19124 519 26067 26069
* 19643 1
* 519 1
+ 55 26072
= 26071 26073
spec 18734 127 18735
spec 26074 519 26075
subst 26059 26062 26060 26070 26076
subst 26059 26060 25879 26061 26077
* 1 659
= 15030 26079
refl 14528
law 26081
subst 26080 705 19638 20190 26082
subst 26056 26057 25879 26078 26083
refl 14529
law 26085
subst 26055 14528 25879 26084 26086
subst 25999 26037 26000 26054 26087
subst 25999 26000 25880 26036 26088
refl 25996
law 26090
subst 25998 14529 25880 26089 26091
= 25740 15036
spec 22048 1 22049
refl 25736
law 26095
subst 26093 8 13 26094 26096
subst 25878 25996 25881 26092 26097
subst 25878 25881 25774 25995 26098
refl 25737
law 26100
subst 25877 25736 25774 26099 26101
subst 25769 25775 25767 25876 26102
subst 25768 25737 25767 26103 26101
+ 25764 25887
+ 25780 127
+ 25779 26106
+ 17 26107
+ 26108 25890
= 26109 1
+ 19189 25763
+ 25759 26111
+ 1 26112
+ 5 26113
+ 25778 26107
+ 25777 26115
+ 5 26116
+ 17 26117
= 26118 1
+ 5 26112
+ 1 26120
+ 17 26116
+ 5 26122
= 26123 8
= 26122 1
+ 5 26111
+ 25759 26126
+ 17 26115
+ 25777 26128
= 26129 25798
+ 17 25805
+ 25778 25
= 26131 26132
spec 21917 19189 21918
spec 26133 25763 26134
refl 26127
law 26136
subst 26130 26126 25765 26135 26137
+ 17 25798
+ 25777 25
= 26139 26140
spec 21917 25759 21918
spec 26141 26111 26142
subst 26125 26127 25766 26138 26143
refl 26121
law 26145
subst 26124 26120 25766 26144 26146
spec 21917 1 21918
spec 32 26112 26148
subst 26119 26121 25767 26147 26149
+ 25763 25887
+ 5 26151
+ 26107 25890
+ 17 26153
= 26154 25
= 26153 1
+ 19189 25762
+ 25759 26157
+ 1 26158
+ 25760 26159
+ 25778 26106
+ 25777 26161
+ 5 26162
+ 25779 26163
= 26164 1
+ 25760 26158
+ 1 26166
+ 25779 26162
+ 5 26168
= 26169 8
= 26168 1
+ 25760 26157
+ 25759 26172
+ 25779 26161
+ 25777 26174
= 26175 25798
+ 25779 25805
+ 25779 1
+ 25778 26178
= 26177 26179
+ 25818 1
+ 5 26181
= 25821 26182
all 26183
spec 34 25760 2807
spec 26184 19189 26185
spec 26180 25762 26186
refl 26173
law 26188
subst 26176 26172 26111 26187 26189
+ 25779 25798
+ 25777 26178
= 26191 26192
spec 26184 25759 26185
spec 26193 26157 26194
subst 26171 26173 26112 26190 26195
refl 26167
law 26197
subst 26170 26166 26112 26196 26198
+ 25779 8
+ 5 26178
= 26200 26201
spec 26184 1 26185
spec 26202 26158 26203
subst 26165 26167 26113 26199 26204
+ 25762 25887
+ 25760 26206
+ 26106 25890
+ 25779 26208
= 26209 26178
= 26208 1
+ 19189 112
+ 25759 26212
+ 1 26213
+ 25761 26214
+ 25778 127
+ 25777 26216
+ 5 26217
+ 25780 26218
= 26219 1
+ 25761 26213
+ 1 26221
+ 25780 26217
+ 5 26223
= 26224 8
= 26223 1
+ 25761 26212
+ 25759 26227
+ 25780 26216
+ 25777 26229
= 26230 25798
+ 25780 25805
+ 25778 25814
= 26232 26233
* 112 666
+ 26235 8
+ 26235 1
+ 5 26237
= 26236 26238
all 26239
spec 34 25761 2807
spec 26240 19189 26241
spec 26234 112 26242
refl 26228
law 26244
subst 26231 26227 26157 26243 26245
+ 25780 25798
+ 25777 25814
= 26247 26248
spec 26240 25759 26241
spec 26249 26212 26250
subst 26226 26228 26158 26246 26251
refl 26222
law 26253
subst 26225 26221 26158 26252 26254
+ 25780 8
+ 5 25814
= 26256 26257
spec 26240 1 26241
spec 26258 26213 26259
subst 26220 26222 26159 26255 26260
+ 112 25887
+ 25761 26262
+ 127 25890
+ 25780 26264
= 26265 25814
= 26264 1
+ 112 25886
+ 1 26268
+ 127 25889
+ 5 26270
= 26271 8
= 26270 1
+ 112 19189
+ 25759 26274
+ 127 25778
+ 25777 26276
= 26277 25798
spec 20119 19189 20120
refl 26275
law 26280
subst 26278 26274 26212 26279 26281
+ 127 25798
+ 25777 128
= 26283 26284
spec 19509 25759 19510
spec 26285 19189 26286
subst 26273 26275 26213 26282 26287
refl 26269
law 26289
subst 26272 26268 26213 26288 26290
spec 19509 1 19510
spec 18367 25886 26292
subst 26267 26269 26214 26291 26293
refl 26263
law 26295
subst 26266 26262 26214 26294 26296
+ 26106 1
+ 25780 128
= 26298 26299
+ 26235 5
+ 26301 1
= 26302 26236
all 26303
spec 23 25761 2807
spec 26304 112 26305
spec 26300 25887 26306
subst 26211 26263 26215 26297 26307
subst 26211 26215 26159 26261 26308
refl 26207
law 26310
subst 26210 26206 26159 26309 26311
+ 26107 1
+ 25779 26298
= 26313 26314
spec 25823 25762 25824
spec 26315 25887 26316
subst 26156 26207 26160 26312 26317
subst 26156 26160 26113 26205 26318
refl 26152
law 26320
subst 26155 26151 26113 26319 26321
+ 26108 1
+ 17 26313
= 26323 26324
spec 21345 25763 21346
spec 26325 25887 26326
subst 26110 26152 26114 26322 26327
subst 26110 26114 25767 26150 26328
+ 25764 24643
+ 26108 25750
= 26331 26323
= 25750 1
* 25880 1
* 25883 5
= 26335 1
* 25879 1
+ 55 26337
* 25882 5
+ 18716 26339
= 26340 1
+ 1 26337
+ 5 26339
= 26343 8
= 26339 1
* 25758 1
+ 26346 26072
* 25776 5
* 659 5
+ 26348 26349
= 26350 1
+ 25759 26072
+ 25777 26349
= 26353 25798
* 659 1
= 26355 26079
spec 66 519 2807
spec 26356 1 26357
refl 26352
law 26359
subst 26354 26072 19189 26358 26360
+ 1 26349
= 26350 26362
= 26348 1
* 127 19189
* 519 25778
= 26366 1
* 1 127
* 26368 519
* 25761 1
* 5 26072
= 26370 26371
spec 86 1 2807
spec 85 127 26373
spec 26372 519 26374
* 18679 519
* 519 5
* 26377 659
= 26378 26079
= 26072 19189
spec 66 127 2807
spec 26380 1 26381
refl 26376
law 26383
subst 26379 18679 26368 26382 26384
= 1 26378
* 26377 1
* 519 59
= 26387 26388
* 26349 1
* 659 59
= 26390 26391
all 26392
spec 86 127 2807
spec 26393 1 26394
spec 26389 519 26395
subst 26386 26376 26365 26396 26384
subst 26367 26376 26369 26385 26397
subst 26367 26369 25759 26375 26398
* 127 26072
* 519 26349
= 26401 26072
refl 26400
law 26403
subst 26402 26072 19189 26358 26404
* 25776 1
* 519 26355
= 26406 26407
spec 26393 519 26394
spec 26408 1 26409
subst 26364 26400 26365 26405 26410
subst 26364 26365 25759 26399 26411
refl 26347
law 26413
subst 26363 26346 25759 26412 26414
subst 26351 26352 25886 26361 26415
* 25882 1
+ 26406 26355
= 26417 26418
* 26028 1
* 25817 1
+ 26421 59
= 26420 26422
all 26423
spec 80 25758 2807
spec 26424 519 26425
spec 26419 1 26426
subst 26345 26347 25886 26416 26427
refl 26342
law 26429
subst 26344 26337 25886 26428 26430
+ 1 26339
= 26340 26432
spec 56 1 2807
refl 26338
law 26435
subst 26433 55 1 26434 26436
subst 26341 26342 25887 26431 26437
* 25883 1
+ 55 26417
= 26439 26440
spec 18734 25879 18735
spec 26441 1 26442
subst 26336 26338 25887 26438 26443
= 25750 64
subst 26445 14529 25880 26089 25753
subst 26333 26334 25887 26444 26446
refl 26330
law 26448
subst 26332 24643 25887 26447 26449
+ 1 25750
= 25756 26451
= 25747 1
= 25747 18969
= 25746 1
= 25746 70
refl 25743
law 26457
subst 26456 14529 25880 26089 26458
subst 26455 25913 25771 25947 26459
refl 25744
law 26461
subst 26454 25743 25771 26460 26462
subst 26453 25801 25764 25835 26463
+ 25744 24643
refl 26465
law 26466
subst 26452 25744 25764 26464 26467
subst 25757 26330 26105 26450 26468
subst 25757 26105 25767 26329 26469
subst 25757 25767 25737 26104 26470
subst 25749 24643 17 25755 26471
subst 25742 25744 659 25745 26472
mp 25738 25739 26473
intro 26474
mp 25735 2807 26475
intro 26476
gen 26477
mp 25729 2807 26478
intro 26479
dne 26480
mp 25726 2807 26481
intro 26482
gen 26483
mp 612 25722 26484
intro 26485
dne 26486
mp 626 25716 26487
intro 26488
intro 26489
intro 26490
gen 26491
gen 26492
gen 26493
gen 26494
gen 26495
mp 636 25709 26496
intro 26497
* 127 112
+ 26499 17
* 809 26500
+ 112 26501
= 26502 1
* 5 112
* 1 26504
* 17 112
* 1 26506
* 17 927
* 1 26508
+ 17 26506
+ 5 26510
+ 26509 26511
+ 26507 26512
+ 26505 26513
+ 64 26514
* 5 26500
+ 26516 112
* 26517 705
+ 26518 17
= 1 26519
= 26519 1
+ 26509 26510
+ 26507 26522
+ 26505 26523
+ 64 26524
+ 26525 5
* 5 17
* 17 127
* 5 26528
* 112 127
* 5 26530
* 112 974
* 5 26532
+ 112 26530
+ 26533 26534
+ 26531 26535
+ 26529 26536
+ 26527 26537
+ 26538 17
= 26539 1
+ 26524 5
+ 64 26541
+ 26537 17
+ 26527 26543
+ 26527 1
= 26544 26545
= 26543 1
+ 26523 5
+ 26505 26548
+ 26536 17
+ 26529 26550
+ 26529 1
= 26551 26552
= 26550 1
+ 26522 5
+ 26507 26555
+ 26535 17
+ 26531 26557
+ 26531 1
= 26558 26559
= 26557 1
+ 26510 5
+ 26509 26562
+ 26534 17
+ 26533 26564
+ 26533 1
= 26565 26566
= 26564 1
+ 5 26506
+ 17 26569
spec 20857 26506 20858
+ 26506 5
+ 17 26572
+ 26530 17
+ 112 26574
= 26575 113
+ 26530 1
+ 1 26530
= 26577 26578
spec 15 26506 2807
spec 26579 5 26580
refl 26573
law 26582
subst 26576 26572 26569 26581 26583
+ 26534 1
+ 112 26577
= 26585 26586
spec 18386 26506 18387
spec 26587 5 26588
subst 26568 26573 26570 26584 26589
subst 26568 26570 26511 26571 26590
refl 26563
law 26592
subst 26567 26562 26511 26591 26593
+ 26535 1
+ 26533 26585
= 26595 26596
* 127 1257
* 17 26598
+ 26599 5
+ 26600 1
+ 26599 8
= 26601 26602
all 26603
spec 23 26509 2807
spec 26604 26510 26605
spec 26597 5 26606
subst 26561 26563 26512 26594 26607
refl 26556
law 26609
subst 26560 26555 26512 26608 26610
+ 26536 1
+ 26531 26595
= 26612 26613
* 17 25758
+ 26615 5
+ 26616 1
+ 26615 8
= 26617 26618
all 26619
spec 23 26507 2807
spec 26620 26522 26621
spec 26614 5 26622
subst 26554 26556 26513 26611 26623
refl 26549
law 26625
subst 26553 26548 26513 26624 26626
+ 26537 1
+ 26529 26612
= 26628 26629
* 112 519
* 17 26631
+ 26632 5
+ 26633 1
+ 26632 8
= 26634 26635
all 26636
spec 23 26505 2807
spec 26637 26523 26638
spec 26630 5 26639
subst 26547 26549 26514 26627 26640
refl 26542
law 26642
subst 26546 26541 26514 26641 26643
+ 26538 1
+ 26527 26628
= 26645 26646
+ 26572 1
+ 26506 8
= 26648 26649
all 26650
spec 23 64 2807
spec 26651 26524 26652
spec 26647 5 26653
subst 26540 26542 26515 26644 26654
= 26519 42
= 26518 1
+ 26507 17
+ 64 26658
* 26659 18611
+ 26531 112
+ 26527 26661
* 26662 19638
= 26663 1
+ 64 26505
+ 26665 26523
+ 26527 26529
+ 26667 1
+ 26527 26552
= 26668 26669
spec 26651 26505 26652
spec 26670 26523 26671
* 64 18611
* 26658 18611
+ 26673 26674
* 26527 19638
* 26661 19638
+ 26676 26677
= 26678 1
+ 26665 26674
+ 26667 26677
= 26681 26668
= 26677 1
+ 26507 26509
+ 26684 26510
+ 26531 26533
+ 26686 1
+ 26531 26566
= 26687 26688
spec 26620 26509 26621
spec 26689 26510 26690
* 26507 18611
* 17 18611
+ 26692 26693
* 26531 19638
* 112 19638
+ 26695 26696
= 26697 1
+ 26684 26693
+ 26686 26696
= 26700 26687
= 26696 1
+ 18665 26506
+ 18667 26530
= 26704 26578
refl 26703
law 26706
subst 26705 18665 17 18670 26707
spec 18676 112 18684
subst 26702 26703 26510 26708 26709
refl 26699
law 26711
subst 26701 26693 26510 26710 26712
+ 1 26696
= 26697 26714
= 26695 1
* 26507 51
* 26507 112
+ 26717 26718
* 26531 51
* 26531 127
+ 26720 26721
= 26722 1
+ 26507 26718
+ 26531 26721
= 26725 26559
= 26721 1
* 26506 112
* 1 26728
* 26530 127
* 5 26730
= 26731 59
* 26530 1
* 112 18679
= 26733 26734
* 18678 1
* 127 59
= 26736 26737
all 26738
spec 86 17 2807
spec 26739 112 26740
spec 26735 112 26741
refl 26729
law 26743
subst 26732 26728 26508 26742 26744
* 26531 1
* 5 26733
= 26746 26747
spec 85 26506 26373
spec 26748 112 26749
subst 26727 26729 26509 26745 26750
refl 26724
law 26752
subst 26726 26718 26509 26751 26753
+ 1 26721
= 26722 26755
spec 53 26507 2807
refl 26719
law 26758
subst 26756 26717 26507 26757 26759
subst 26723 26724 26684 26754 26760
* 26531 287
+ 26720 26746
= 26762 26763
* 26615 8
* 26615 5
* 26615 1
+ 26766 26767
= 26765 26768
all 26769
spec 74 26507 2807
spec 26770 51 26771
spec 26764 112 26772
subst 26716 26719 26684 26761 26773
refl 26694
law 26775
subst 26715 26692 26684 26774 26776
subst 26698 26699 26685 26713 26777
* 26661 1
+ 26746 418
= 26779 26780
* 26616 1
+ 26767 59
= 26782 26783
all 26784
spec 80 26507 2807
spec 26785 17 26786
spec 26781 18611 26787
subst 26683 26694 26685 26778 26788
subst 26683 26685 26523 26691 26789
refl 26680
law 26791
subst 26682 26674 26523 26790 26792
+ 1 26677
= 26678 26794
= 26676 1
* 64 51
* 64 112
+ 26797 26798
* 26527 51
* 26527 127
+ 26800 26801
= 26802 1
+ 64 26798
+ 26527 26801
= 26805 26545
* 26527 1
* 5 70
= 26807 26808
spec 85 5 26373
spec 26809 112 26810
refl 26804
law 26812
subst 26806 26798 26505 26811 26813
+ 1 26801
= 26802 26815
spec 53 64 2807
refl 26799
law 26818
subst 26816 26797 64 26817 26819
subst 26803 26804 26665 26814 26820
* 26527 287
+ 26800 26807
= 26822 26823
* 26506 8
* 26506 5
* 26506 1
+ 26826 26827
= 26825 26828
all 26829
spec 74 64 2807
spec 26830 51 26831
spec 26824 112 26832
subst 26796 26799 26665 26821 26833
refl 26675
law 26835
subst 26795 26673 26665 26834 26836
subst 26679 26680 26666 26793 26837
* 26662 1
+ 26807 26779
= 26839 26840
* 26572 1
+ 26827 59
= 26842 26843
all 26844
spec 80 64 2807
spec 26845 26658 26846
spec 26841 18611 26847
subst 26664 26675 26666 26838 26848
subst 26664 26666 26525 26672 26849
* 26659 239
* 26662 705
= 26852 26839
= 705 1
= 1 19700
= 19700 1
= 20175 193
add0 112
law 26858
refl 18631
law 26860
subst 26857 18630 112 26859 26861
addS 112 0
law 26863
subst 26856 18631 239 26862 26864
refl 18627
law 26866
subst 26855 18627 239 26865 26867
subst 26854 18627 18611 20121 26868
refl 26851
law 26870
subst 26853 239 18611 26869 26871
* 1 705
= 26518 26873
= 26517 1
+ 64 26507
+ 26876 17
+ 26527 26531
+ 26878 1
+ 26527 26559
= 26879 26880
spec 26651 26507 26652
spec 26881 17 26882
= 26517 18347
= 26516 1
* 1 26569
* 5 25
+ 26527 59
= 26887 26888
spec 73 5 25965
spec 26889 26506 26890
= 26516 59
= 26500 1
= 26500 42
= 18679 26368
spec 66 112 2807
spec 26895 17 26896
refl 592
law 26898
subst 26894 503 26506 26897 26899
subst 26893 26572 26569 26581 26900
refl 595
law 26902
subst 26892 592 26569 26901 26903
subst 26885 26886 26876 26891 26904
refl 596
law 26906
subst 26884 595 26876 26905 26907
subst 26875 26877 26659 26883 26908
refl 597
law 26910
subst 26874 596 26659 26909 26911
subst 26657 26851 26660 26872 26912
subst 26657 26660 26525 26850 26913
refl 598
law 26915
subst 26656 597 26525 26914 26916
subst 26521 26526 26515 26655 26917
subst 26520 598 26515 26918 26916
+ 26509 26569
+ 26507 26920
+ 26505 26921
+ 64 26922
+ 17 26923
+ 17 26530
+ 26533 26925
+ 26531 26926
+ 26529 26927
+ 26527 26928
+ 112 26929
= 26930 1
+ 17 26922
+ 64 26932
+ 112 26928
+ 26527 26934
= 26935 26545
= 26934 1
+ 17 26921
+ 26505 26938
+ 112 26927
+ 26529 26940
= 26941 26552
= 26940 1
+ 17 26920
+ 26507 26944
+ 112 26926
+ 26531 26946
= 26947 26559
= 26946 1
+ 26509 26570
+ 112 26925
+ 26533 26951
= 26952 26566
refl 26950
law 26954
subst 26953 26570 26511 26571 26955
+ 112 26566
+ 26533 113
= 26957 26958
spec 18368 26509 18369
spec 26959 26569 26960
subst 26949 26950 26512 26956 26961
refl 26945
law 26963
subst 26948 26944 26512 26962 26964
+ 112 26559
+ 26531 113
= 26966 26967
spec 18368 26507 18369
spec 26968 26920 26969
subst 26943 26945 26513 26965 26970
refl 26939
law 26972
subst 26942 26938 26513 26971 26973
+ 112 26552
+ 26529 113
= 26975 26976
spec 18368 26505 18369
spec 26977 26921 26978
subst 26937 26939 26514 26974 26979
refl 26933
law 26981
subst 26936 26932 26514 26980 26982
+ 112 26545
+ 26527 113
= 26984 26985
spec 18368 64 18369
spec 26986 26922 26987
subst 26931 26933 26515 26983 26988
= 26502 113
= 26501 1
+ 1 19106
+ 51 26992
* 26993 26569
* 5 127
+ 5 26995
+ 51 26996
* 26997 26925
= 26998 1
+ 26505 26684
+ 64 27000
+ 26569 27001
+ 26529 26686
+ 26527 27003
+ 26925 27004
= 27005 1
+ 26509 26506
+ 26507 27007
+ 26505 27008
+ 64 27009
+ 5 27010
+ 26533 26530
+ 26531 27012
+ 26529 27013
+ 26527 27014
+ 17 27015
= 27016 1
+ 5 27009
+ 64 27018
+ 17 27014
+ 26527 27020
= 27021 26545
= 27020 1
+ 5 27008
+ 26505 27024
+ 17 27013
+ 26529 27026
= 27027 26552
= 27026 1
+ 5 27007
+ 26507 27030
+ 17 27012
+ 26531 27032
= 27033 26559
+ 17 26566
+ 26533 25
= 27035 27036
spec 21917 26509 21918
spec 27037 26506 27038
refl 27031
law 27040
subst 27034 27030 26920 27039 27041
+ 17 26559
+ 26531 25
= 27043 27044
spec 21917 26507 21918
spec 27045 27007 27046
subst 27029 27031 26921 27042 27047
refl 27025
law 27049
subst 27028 27024 26921 27048 27050
+ 17 26552
+ 26529 25
= 27052 27053
spec 21917 26505 21918
spec 27054 27008 27055
subst 27023 27025 26922 27051 27056
refl 27019
law 27058
subst 27022 27018 26922 27057 27059
+ 17 26545
+ 26527 25
= 27061 27062
spec 21917 64 21918
spec 27063 27009 27064
subst 27017 27019 26923 27060 27065
+ 26506 27001
+ 5 27067
+ 26530 27004
+ 17 27069
= 27070 25
= 27069 1
+ 26506 27000
+ 64 27073
+ 26530 27003
+ 26527 27075
= 27076 26545
= 27075 1
+ 26506 26684
+ 26505 27079
+ 26530 26686
+ 26529 27081
= 27082 26552
= 27081 1
+ 26506 26509
+ 26507 27085
+ 26530 26533
+ 26531 27087
= 27088 26559
spec 26579 26509 26580
refl 27086
law 27091
subst 27089 27085 27007 27090 27092
+ 26530 26559
+ 26531 26577
= 27094 27095
+ 25758 8
+ 25758 1
+ 5 27098
= 27097 27099
all 27100
spec 34 26506 2807
spec 27101 26507 27102
spec 27096 26509 27103
subst 27084 27086 27008 27093 27104
refl 27080
law 27106
subst 27083 27079 27008 27105 27107
+ 26530 26552
+ 26529 26577
= 27109 27110
spec 27101 26505 27102
spec 27111 26684 27112
subst 27078 27080 27009 27108 27113
refl 27074
law 27115
subst 27077 27073 27009 27114 27116
+ 26530 26545
+ 26527 26577
= 27118 27119
spec 27101 64 27102
spec 27120 27000 27121
subst 27072 27074 27010 27117 27122
refl 27068
law 27124
subst 27071 27067 27010 27123 27125
+ 26925 1
+ 17 26577
= 27127 27128
spec 21345 26506 21346
spec 27129 27001 27130
subst 27006 27068 27011 27126 27131
subst 27006 27011 26923 27066 27132
* 51 26569
* 26992 26569
+ 27134 27135
* 51 26925
* 26996 26925
+ 27137 27138
= 27139 1
+ 26569 27135
+ 26925 27138
= 27142 27127
= 27138 1
+ 26505 26509
+ 26876 27145
+ 26529 26533
+ 26878 27147
= 27148 1
+ 26507 27145
+ 64 27150
+ 26531 27147
+ 26527 27152
= 27153 26545
+ 26531 26552
+ 26529 26559
= 27155 27156
+ 26615 1
+ 5 27158
= 26618 27159
all 27160
spec 34 26507 2807
spec 27161 26505 27162
spec 27157 26509 27163
refl 27151
law 27165
subst 27154 27150 27000 27164 27166
spec 26881 27145 26882
subst 27149 27151 27001 27167 27168
* 19106 26569
+ 26886 27170
* 5 26925
* 26995 26925
+ 27172 27173
= 27174 1
+ 26876 27170
+ 26878 27173
= 27177 26879
= 27173 1
* 19106 5
* 19106 26506
+ 27180 27181
* 26995 17
* 26995 26530
+ 27183 27184
= 27185 1
+ 26505 27181
+ 26529 27184
= 27188 26552
= 27184 1
* 112 26506
* 1 27191
* 127 26530
* 5 27193
= 27194 59
= 27193 1
* 503 112
* 26499 127
= 27198 26368
refl 27197
law 27200
subst 27199 503 26506 26897 27201
= 1 27198
* 26499 1
* 127 418
= 27204 27205
all 26389
spec 86 112 2807
spec 27207 17 27208
spec 27206 112 27209
subst 27203 27197 27191 27210 27201
subst 27196 27197 26728 27202 27211
subst 27196 26728 26508 26742 27212
refl 27192
law 27214
subst 27195 27191 26508 27213 27215
* 26995 1
* 5 18679
= 27217 27218
spec 85 112 26373
spec 27219 26506 27220
subst 27190 27192 26509 27216 27221
refl 27187
law 27223
subst 27189 27181 26509 27222 27224
+ 1 27184
= 27185 27226
= 27183 1
* 1 148
* 5 146
= 27230 59
spec 26895 5 26896
refl 27229
law 27233
subst 27231 148 26504 27232 27234
spec 27219 5 27220
subst 27228 27229 26505 27235 27236
refl 27182
law 27238
subst 27227 27180 26505 27237 27239
subst 27186 27187 27145 27225 27240
* 26995 25
+ 27183 27217
= 27242 27243
* 17 519
* 27245 8
* 27245 5
* 27245 1
+ 27247 27248
= 27246 27249
all 27250
spec 74 19106 2807
spec 27251 5 27252
spec 27244 26506 27253
subst 27179 27182 27145 27241 27254
refl 27176
law 27256
subst 27178 27170 27145 27255 27257
+ 1 27173
= 27174 27259
refl 27171
law 27261
subst 27260 26886 26876 26891 27262
subst 27175 27176 27146 27258 27263
* 26996 1
+ 59 27217
= 27265 27266
spec 79 19106 25991
spec 27267 26569 27268
subst 27144 27171 27146 27264 27269
subst 27144 27146 27001 27169 27270
refl 27141
law 27272
subst 27143 27135 27001 27271 27273
+ 1 27138
= 27139 27275
= 27137 1
* 51 26506
+ 18716 27278
* 51 26530
+ 18693 27280
= 27281 1
+ 5 27278
+ 17 27280
= 27284 25
spec 56 26506 2807
refl 27283
law 27287
subst 27285 27278 26506 27286 27288
+ 1 27280
= 27281 27290
refl 27279
law 27292
subst 27291 18716 5 22021 27293
subst 27282 27283 26569 27289 27294
* 51 25
+ 18693 55
= 27296 27297
spec 18719 5 18720
spec 27298 26506 27299
subst 27277 27279 26569 27295 27300
refl 27136
law 27302
subst 27276 27134 26569 27301 27303
subst 27140 27141 27002 27274 27304
* 26997 1
+ 55 27265
= 27306 27307
spec 18734 26992 18735
spec 27308 26569 27309
subst 26999 27136 27002 27305 27310
subst 26999 27002 26923 27133 27311
* 26993 592
* 26997 26500
= 27314 27306
refl 27313
law 27316
subst 27315 592 26569 26901 27317
* 1 26500
= 26501 27319
= 809 1
+ 26992 51
+ 26996 51
= 27323 1
+ 51 19106
+ 1 27325
spec 18493 19106 18495
+ 19106 51
+ 1 27328
+ 26995 51
+ 5 27330
= 27331 8
+ 26995 1
+ 1 26995
= 27333 27334
spec 15 19106 2807
spec 27335 51 27336
refl 27329
law 27338
subst 27332 27328 27325 27337 27339
+ 26996 1
+ 5 27333
= 27341 27342
spec 22 19106 18528
spec 27343 51 27344
subst 27324 27329 27326 27340 27345
subst 27324 27326 26993 27327 27346
s 26992
= 1 27323
+ 26992 0
s 27350
+ 26996 0
s 27352
= 27353 193
add0 26992
law 27355
refl 27351
law 27357
subst 27354 27350 26992 27356 27358
addS 26992 0
law 27360
subst 27324 27351 27348 27359 27361
refl 27322
law 27363
subst 27349 27322 27348 27362 27364
= 809 193
= 712 1
* 19638 5
= 27368 1
+ 18716 18678
= 27370 1
+ 1 418
+ 5 18678
= 27373 8
spec 26895 1 26896
refl 27372
law 27376
subst 27374 418 19106 27375 27377
+ 1 18678
= 27370 27379
refl 18729
law 27381
subst 27380 55 1 26434 27382
subst 27371 27372 26992 27378 27383
* 19638 1
+ 55 18679
= 27385 27386
spec 18734 112 18735
spec 27387 1 27388
subst 27369 18729 26992 27384 27389
= 712 64
refl 374
law 27392
subst 27391 239 18611 26869 27393
subst 27367 18728 26992 27390 27394
refl 591
law 27396
subst 27366 374 26992 27395 27397
subst 27321 27348 27322 27365 27398
subst 27321 27322 26993 27347 27399
refl 593
law 27401
subst 27320 591 26993 27400 27402
subst 26991 27313 26994 27318 27403
subst 26991 26994 26923 27312 27404
refl 594
law 27406
subst 26990 593 26923 27405 27407
subst 26503 26924 26515 26989 27408
subst 26503 26515 598 26919 27409
gen 27410
gen 27411
gen 27412
gen 27413
mp 603 26498 27414
intro 27415
imp 391 25321
all 27417
imp 27418 89
all 27419
imp 27420 89
imp 204 27421
all 27422
spec 27422 1 2807
mp 92 27424 15437
intro 27425
imp 373 25321
all 27427
imp 27428 89
all 27429
imp 27430 89
imp 219 27431
imp 27422 27432
all 27433
imp 1879 581
all 27435
imp 27436 89
all 27437
imp 27438 89
imp 97 27439
ind 27422
* 7831 1
* 461 0
s 27443
= 27442 27444
imp 27445 89
all 27446
imp 27447 89
imp 1879 27448
all 27449
spec 27437 0 2807
imp 97 186
imp 15549 27452
spec 15639 0 15640
spec 27453 1 27454
mp 1879 27455 2807
spec 97 1 2807
mp 97 27456 27457
mp 180 18164 27458
intro 27459
dne 27460
intro 27461
gen 27462
mp 27450 27451 27463
intro 27464
intro 27465
mp 27440 27441 27466
spec 24602 5 24603
mp 102 27468 24605
mp 219 27469 2807
mp 204 2807 27470
* 15031 17
s 27472
= 25329 27473
imp 27474 89
all 27475
imp 27476 89
imp 15749 27477
all 27478
imp 27479 89
all 27480
imp 27481 89
* 535 5
= 27483 25510
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
all 27488
* 661 5
= 27490 25521
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
all 27495
imp 27496 89
imp 3138 27497
imp 14482 27498
imp 24131 27499
imp 24124 27500
imp 22494 24178
imp 362 27502
all 27503
* 828 5
s 25546
= 27505 27506
imp 27507 89
all 27508
imp 27509 89
imp 27510 89
all 27511
imp 27512 89
imp 219 27513
imp 3379 27514
imp 27504 27515
imp 24174 27516
all 27517
= 287 666
imp 27519 89
all 27520
imp 27521 89
= 59 833
imp 27523 89
all 27524
imp 27525 89
imp 518 27526
imp 362 27527
all 27528
* 861 5
* 13941 1
s 27531
= 27530 27532
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 219 27539
imp 530 27540
imp 27529 27541
imp 27522 27542
all 27543
all 27544
spec 551 112 2807
spec 27545 17 27546
spec 27518 17 27547
spec 27501 5 27548
mp 514 27549 2807
mp 526 27550 2807
mp 13924 27551 21269
mp 883 27552 2807
* 25651 17
s 27554
= 25677 27555
imp 27556 89
all 27557
imp 27558 89
imp 20246 27559
all 27560
imp 27561 89
all 27562
imp 27563 89
= 7 1243
imp 27565 89
all 27566
imp 27567 89
* 1343 1
* 24409 17
s 27570
= 27569 27571
imp 27572 89
all 27573
imp 27574 89
imp 27568 27575
all 27576
imp 27577 89
all 27578
imp 27579 89
* 127 27555
+ 27581 17
* 25651 27582
s 27583
= 25677 27584
imp 27585 89
all 27586
imp 27587 89
imp 20246 27588
all 27589
* 17 25510
+ 27591 1
spec 27578 27592 2807
* 861 1
= 27594 5
imp 27595 89
all 27596
imp 27597 89
s 25750
* 25378 27599
* 112 27599
+ 27601 5
* 15031 27602
s 27603
= 1 27584
* 25651 1
s 27606
* 127 27607
+ 27608 1
* 25651 27609
s 27610
* 25653 27607
= 27611 27612
* 24409 1
s 27614
* 5 27615
+ 27616 1
* 24409 27617
s 27618
* 24409 5
s 27620
* 27621 27615
= 27619 27622
all 27623
spec 562 15031 2807
spec 27624 112 27625
spec 27613 5 27626
refl 27604
law 27628
subst 27605 27604 27600 27627 27629
imp 20267 89
* 25653 27555
= 25677 27632
imp 27633 89
all 27634
imp 27635 89
* 24409 519
s 27637
= 27594 27638
imp 27639 89
all 27640
imp 27641 89
* 27638 5
= 27594 27643
imp 27644 89
all 27645
imp 27646 89
imp 27642 27647
= 25603 17
imp 27649 89
all 27650
imp 27651 89
= 25603 69
imp 27653 89
all 27654
imp 27655 89
imp 27652 27656
all 27657
* 193 659
s 27659
spec 429 27660 2807
spec 27658 25378 27661
spec 27648 27599 27662
= 27569 27638
imp 27664 89
all 27665
imp 27666 89
imp 12807 27667
spec 27668 1 2807
spec 210 1 2807
spec 209 127 27670
spec 267 127 18408
mp 20246 27672 2807
mp 3336 27671 27673
mp 27631 27674 2807
mp 13132 27669 27675
mp 25681 27663 27676
mp 27636 2807 27677
intro 27678
* 24409 112
s 27680
* 27638 27681
= 27569 27682
imp 27683 89
all 27684
imp 27685 89
subst 20825 1 127 2807 20839
* 8816 1
= 27688 5
imp 27689 89
all 27690
imp 27691 89
* 27599 25378
= 1 27632
* 25653 1
* 1 25653
= 27695 27696
spec 66 25378 2807
spec 27697 27599 27698
refl 27600
law 27700
subst 27694 27600 27693 27699 27701
* 1466 1
= 27703 27555
imp 27704 89
all 27705
imp 27706 89
= 27688 27681
imp 27708 89
all 27709
imp 27710 89
* 27681 5
= 27688 27712
imp 27713 89
all 27714
imp 27715 89
imp 27711 27716
* 9311 1
= 27718 17
imp 27719 89
all 27720
imp 27721 89
= 27718 69
imp 27723 89
all 27724
imp 27725 89
imp 27722 27726
all 27727
spec 429 23406 2807
spec 27728 27599 27729
spec 27717 25378 27730
* 23406 17
= 27732 27599
spec 27705 17 2807
mp 27733 27734 2807
intro 27735
mp 27707 27731 27736
subst 27692 27693 27600 27702 27737
subst 27686 127 1 27687 27738
mp 27636 2807 27739
intro 27740
mp 27631 27679 27741
intro 27742
dne 27743
subst 27598 27600 27604 27630 27744
intro 27745
gen 27746
mp 27590 27593 27747
intro 27748
mp 27580 2807 27749
intro 27750
gen 27751
mp 27486 2807 27752
intro 27753
dne 27754
mp 27564 2807 27755
intro 27756
gen 27757
mp 27489 27553 27758
intro 27759
dne 27760
mp 27482 2807 27761
intro 27762
gen 27763
mp 27420 27471 27764
intro 27765
dne 27766
intro 27767
intro 27768
gen 27769
mp 27434 27467 27770
mp 27423 27426 27771
intro 27772
intro 27773
gen 27774
gen 27775
mp 590 27416 27776
intro 27777
s 148
* 17 27779
+ 27780 5
* 112 27781
s 27782
= 27783 1
* 5 227
* 1 27785
* 1 17
+ 27787 26527
+ 27786 27788
+ 51 27789
s 503
* 27791 27779
= 1 27792
= 27792 1
+ 51 26527
+ 51 27787
* 27795 27796
+ 51 26506
+ 51 26504
* 27798 27799
= 27800 1
+ 27786 26527
+ 27796 27802
* 5 26508
+ 27804 26506
+ 27799 27805
= 27806 1
+ 27787 27802
+ 51 27808
+ 26504 27805
+ 51 27810
= 27811 287
+ 27804 1
+ 26504 27813
+ 26504 1
+ 27804 27815
= 27814 27816
+ 26528 8
+ 26528 1
+ 5 27819
= 27818 27820
all 27821
spec 34 27787 2807
spec 27822 27786 27823
spec 27817 26527 27824
refl 27809
law 27826
subst 27812 27808 27789 27825 27827
+ 27799 1
+ 51 27815
= 27829 27830
spec 17469 27787 17470
spec 27831 27802 27832
subst 27807 27809 27790 27828 27833
* 51 27796
* 26527 27796
+ 27835 27836
* 51 27799
* 26506 27799
+ 27838 27839
= 27840 1
+ 27796 27836
+ 27799 27839
= 27843 27829
= 27839 1
+ 26527 27786
+ 26506 1
+ 1 26506
= 27847 27848
spec 15 26527 2807
spec 27849 27786 27850
* 26527 27787
+ 26800 27852
* 26506 51
* 26506 26504
+ 27854 27855
= 27856 1
+ 26527 27852
+ 26506 27855
= 27859 27847
= 27855 1
* 1 227
* 5 27862
* 5 927
* 17 27864
= 27865 1
* 64 227
spec 26809 227 26810
* 59 227
* 69 927
* 1 927
= 27870 27871
= 70 27787
spec 66 5 2807
spec 27873 1 27874
refl 27869
law 27876
subst 27872 59 64 27875 27877
= 1 27870
* 148 1
* 112 59
= 27880 27881
all 27882
spec 86 5 2807
spec 27883 1 27884
spec 84 227 27885
subst 27879 27869 27863 27886 27877
subst 27866 27869 27867 27878 27887
subst 27866 27867 27786 27868 27888
* 17 27787
* 5 27890
* 112 26504
* 17 27892
= 27893 70
= 27892 1
* 27787 17
* 26504 1
* 5 418
= 27897 27898
spec 85 17 26373
spec 27899 17 27900
* 70 17
* 148 112
= 27903 19106
= 418 19106
spec 66 17 2807
spec 27905 1 27906
refl 27902
law 27908
subst 27904 70 27787 27907 27909
= 1 27903
spec 26739 1 26740
spec 27882 17 27912
subst 27911 27902 27890 27913 27909
subst 27895 27902 27896 27910 27914
subst 27895 27896 27862 27901 27915
refl 27891
law 27917
subst 27894 27890 27862 27916 27918
* 17 418
= 26827 27920
spec 27883 17 27884
spec 27921 27787 27922
subst 27861 27891 27863 27919 27923
subst 27861 27863 27786 27889 27924
refl 27858
law 27926
subst 27860 27852 27786 27925 27927
+ 1 27855
= 27856 27929
spec 53 26527 2807
refl 27853
law 27932
subst 27930 26800 26527 27931 27933
subst 27857 27858 27846 27928 27934
* 26506 287
+ 27854 26827
= 27936 27937
* 26530 8
* 26530 5
+ 27940 26733
= 27939 27941
all 27942
spec 74 26527 2807
spec 27943 51 27944
spec 27938 27787 27945
subst 27845 27853 27846 27935 27946
subst 27845 27846 27802 27851 27947
refl 27842
law 27949
subst 27844 27836 27802 27948 27950
+ 1 27839
= 27840 27952
= 27838 1
* 51 27787
+ 288 27955
* 51 26504
+ 288 27957
= 27958 1
+ 51 27955
+ 51 27957
= 27961 287
spec 56 27787 2807
refl 27960
law 27964
subst 27962 27955 27787 27963 27965
+ 1 27957
= 27958 27967
refl 27956
law 27969
subst 27968 288 51 18707 27970
subst 27959 27960 27796 27966 27971
spec 18714 27787 18721
subst 27954 27956 27796 27972 27973
refl 27837
law 27975
subst 27953 27835 27796 27974 27976
subst 27841 27842 27803 27951 27977
* 27798 1
+ 55 26827
= 27979 27980
spec 18734 26527 18735
spec 27981 27796 27982
subst 27801 27837 27803 27978 27983
subst 27801 27803 27790 27834 27984
* 27795 553
* 27798 27779
= 27987 27979
= 27779 1
+ 27787 51
+ 1 26504
= 27815 27991
spec 15 27787 2807
spec 27992 51 27993
s 27787
+ 26504 51
= 1 27996
= 27996 1
+ 27787 0
s 27999
+ 26504 0
s 28001
= 28002 193
add0 27787
law 28004
refl 28000
law 28006
subst 28003 27999 27787 28005 28007
addS 27787 0
law 28009
subst 27998 28000 27995 28008 28010
refl 27990
law 28012
subst 27997 27990 27995 28011 28013
= 27779 193
refl 553
law 28016
subst 28015 70 27787 27907 28017
subst 27989 27995 27990 28014 28018
subst 27989 27990 27796 27994 28019
refl 27986
law 28021
subst 27988 553 27796 28020 28022
* 1 27779
= 27792 28024
= 27791 1
+ 26527 51
spec 27849 51 27850
s 26527
+ 26506 51
= 1 28030
= 28030 1
+ 26527 0
s 28033
+ 26506 0
s 28035
= 28036 193
add0 26527
law 28038
refl 28034
law 28040
subst 28037 28033 26527 28039 28041
addS 26527 0
law 28043
subst 28032 28034 28029 28042 28044
refl 28027
law 28046
subst 28031 28027 28029 28045 28047
= 27791 193
spec 27905 5 27906
refl 558
law 28051
subst 28049 69 26527 28050 28052
subst 28026 28029 28027 28048 28053
subst 28026 28027 27795 28028 28054
refl 559
law 28056
subst 28025 558 27795 28055 28057
subst 27794 27986 27797 28023 28058
subst 27794 27797 27790 27985 28059
subst 27793 559 27790 28060 28057
+ 27789 51
+ 26504 26506
+ 27804 28063
+ 28064 51
= 28065 1
+ 51 27788
+ 27786 28067
+ 27804 287
+ 51 27813
= 28069 28070
* 17 26532
+ 28072 8
+ 28072 1
+ 5 28074
= 28073 28075
all 28076
spec 34 27786 2807
spec 28077 51 28078
spec 28071 27788 28079
+ 27788 51
+ 27786 28081
+ 28063 51
+ 27804 28083
= 28084 27813
= 28083 1
+ 27787 27795
+ 26504 287
= 28088 27830
spec 27822 51 27823
spec 28089 26527 28090
+ 27787 28027
+ 26504 28030
= 28093 27815
refl 28092
law 28095
subst 28094 28027 27795 28028 28096
+ 28063 1
+ 26504 27847
= 28098 28099
+ 26528 5
+ 28101 1
= 28102 27818
all 28103
spec 23 27787 2807
spec 28104 26527 28105
spec 28100 51 28106
subst 28086 28092 28087 28097 28107
subst 28086 28087 28067 28091 28108
refl 28082
law 28110
subst 28085 28081 28067 28109 28111
+ 28064 1
+ 27804 28098
= 28113 28114
+ 28072 5
+ 28116 1
= 28117 28073
all 28118
spec 23 27786 2807
spec 28119 27788 28120
spec 28115 51 28121
subst 28066 28082 28068 28112 28122
subst 28066 28068 27790 28080 28123
s 27789
= 1 28065
+ 27789 0
s 28127
+ 28064 0
s 28129
= 28130 193
add0 27789
law 28132
refl 28128
law 28134
subst 28131 28127 27789 28133 28135
addS 27789 0
law 28137
subst 28066 28128 28125 28136 28138
refl 28062
law 28140
subst 28126 28062 28125 28139 28141
= 27783 193
= 27782 1
* 1 26527
+ 28145 5
+ 1 28146
* 17 28147
* 5 26506
+ 28149 17
+ 5 28150
* 112 28151
= 28152 1
* 17 28146
+ 70 28154
* 112 28150
+ 148 28156
= 28157 1
+ 27787 28154
+ 26504 28156
= 28160 27815
= 28156 1
* 17 28145
+ 28163 69
* 112 28149
+ 28165 503
= 28166 1
+ 27786 69
+ 27804 503
= 28169 27813
refl 28168
law 28171
subst 28170 69 26527 28050 28172
+ 1 503
= 28166 28174
= 28165 1
* 17 26527
* 1 28177
* 5 27191
= 28179 59
= 27191 1
* 26527 17
spec 27921 17 27922
* 69 17
= 27197 19106
refl 28184
law 28186
subst 28185 69 26527 28050 28187
= 1 27197
* 503 1
* 112 70
= 28190 28191
spec 26739 5 26740
spec 28192 17 28193
subst 28189 28184 28177 28194 28187
subst 28181 28184 28182 28188 28195
subst 28181 28182 27785 28183 28196
refl 28178
law 28198
subst 28180 28177 27785 28197 28199
* 27787 26527
spec 27899 26527 27900
* 70 26527
* 148 26506
= 28204 26507
refl 28203
law 28206
subst 28205 70 27787 27907 28207
= 1 28204
spec 27882 26527 27912
subst 28209 28203 28163 28210 28207
subst 28176 28203 28201 28208 28211
subst 28176 28201 28178 28202 28212
subst 28176 28178 27786 28200 28213
refl 28164
law 28215
subst 28175 28163 27786 28214 28216
subst 28167 28168 27802 28173 28217
+ 28149 1
* 112 28219
+ 28165 418
= 28220 28221
spec 18682 28145 18683
spec 28222 5 28223
subst 28162 28164 27802 28218 28224
refl 28159
law 28226
subst 28161 28154 27802 28225 28227
+ 1 28156
= 28157 28229
refl 28155
law 28231
subst 28230 70 27787 27907 28232
subst 28158 28159 27808 28228 28233
spec 18682 1 18683
spec 22005 28146 28235
subst 28153 28155 27808 28234 28236
subst 28153 27808 27789 27825 28237
= 27782 418
= 27781 1
+ 28146 1
+ 28150 5
= 28242 1
+ 28145 13
+ 28149 8
+ 5 28219
= 28245 28246
* 17 26530
+ 28248 8
+ 28248 1
+ 5 28250
= 28249 28251
all 28252
spec 34 28145 2807
spec 28253 1 28254
spec 28247 5 28255
+ 28145 8
+ 28149 18
= 28258 28219
refl 28257
law 28260
subst 28259 8 13 26094 28261
+ 28150 1
+ 28149 25
= 28263 28264
+ 28248 5
+ 28266 1
= 28267 28249
all 28268
spec 23 28145 2807
spec 28269 5 28270
spec 28265 1 28271
subst 28243 28257 28244 28262 28272
subst 28243 28244 28147 28256 28273
= 27781 13
= 27780 1
* 5 27796
* 17 27799
= 28278 1
+ 5 28145
spec 22048 28145 22049
* 5 27787
+ 21993 28282
* 17 26504
+ 18665 28284
= 28285 1
+ 5 28282
+ 17 28284
= 28288 25
= 28284 1
* 64 17
spec 26809 17 26810
* 59 17
* 69 112
= 28294 19106
refl 28293
law 28296
subst 28295 59 64 27875 28297
= 1 28294
spec 84 17 27885
subst 28299 28293 28282 28300 28297
subst 28290 28293 28291 28298 28301
subst 28290 28291 28145 28292 28302
refl 28287
law 28304
subst 28289 28282 28145 28303 28305
+ 1 28284
= 28285 28307
refl 28283
law 28309
subst 28308 21993 5 21996 28310
subst 28286 28287 28280 28306 28311
spec 22002 27787 22008
subst 28279 28283 28280 28312 28313
subst 28279 28280 28146 28281 28314
= 27780 70
refl 554
law 28317
subst 28316 553 27796 28020 28318
subst 28276 28277 28146 28315 28319
refl 555
law 28321
subst 28275 554 28146 28320 28322
subst 28240 28241 28147 28274 28323
refl 556
law 28325
subst 28239 555 28147 28324 28326
subst 28144 28148 27789 28238 28327
refl 557
law 28329
subst 28143 556 27789 28328 28330
subst 27784 28125 28062 28142 28331
subst 27784 28062 27790 28124 28332
subst 27784 27790 559 28061 28333
gen 28334
gen 28335
gen 28336
mp 563 27778 28337
intro 28338
* 13956 5
* 23406 1
s 28341
= 28340 28342
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
all 28347
imp 28348 89
= 58 519
imp 28350 89
all 28351
spec 24130 193 2807
spec 368 1 2807
mp 368 28353 28354
imp 779 186
imp 2453 28356
spec 15639 17 15640
spec 28357 112 28358
+ 193 5
= 28360 17
spec 389 5 2807
+ 6 17
= 28363 1
+ 51 13
+ 168 5
= 1 28366
= 28366 1
+ 18609 5
= 28369 1
+ 51 18
= 28371 287
refl 17467
law 28373
subst 28372 8 13 26094 28374
spec 21983 1 21984
subst 28370 17467 28365 28375 28376
= 28366 13
refl 7
law 28379
subst 28378 6 17465 22067 28380
subst 28368 17466 28365 28377 28381
subst 28367 7 28365 28382 28380
+ 287 5
spec 17469 1 17470
spec 17468 5 28385
= 28363 42
= 6 1
spec 15 1 2807
spec 14 51 28389
= 1 22047
= 22047 1
s 20342
= 22054 193
add0 1
law 28395
refl 28393
law 28397
subst 28394 20342 1 28396 28398
addS 1 0
law 28400
subst 28392 28393 193 28399 28401
refl 20522
law 28403
subst 28391 20522 193 28402 28404
subst 28388 20522 287 28390 28405
refl 28360
law 28407
subst 28387 193 287 28406 28408
subst 28364 28384 28365 28386 28409
subst 28364 28365 7 28383 28410
subst 28364 7 17 2807 28411
mp 28361 28362 28412
intro 28413
mp 391 28359 28414
mp 1032 28415 2807
mp 3138 28355 28416
* 14514 5
s 27703
= 28418 28419
imp 28420 89
all 28421
imp 28422 89
imp 28423 89
all 28424
imp 28425 89
* 13956 1
* 13955 13955
* 13955 28428
s 28429
= 28427 28430
imp 28431 89
all 28432
= 287 13955
imp 28434 89
all 28435
imp 28436 89
spec 501 531 2807
= 287 712
imp 28439 89
all 28440
imp 28441 89
imp 362 28442
imp 25457 28443
spec 416 168 2807
spec 28444 519 28445
mp 25453 28446 25488
mp 24174 28447 2807
mp 28437 28438 28448
* 7894 5
s 27688
= 28450 28451
imp 28452 89
all 28453
imp 28454 89
imp 28455 89
all 28456
imp 28457 89
* 705 17
* 705 14513
* 28459 28460
+ 28461 5
* 14514 28462
= 28463 28419
imp 28464 89
all 28465
imp 28466 89
* 239 5
* 239 13955
* 28468 28469
+ 28470 1
spec 28456 28471 2807
* 13956 28471
* 23406 28470
s 28474
= 28473 28475
spec 28465 28470 2807
= 28463 1
* 13956 28470
+ 28479 28427
* 14514 28461
+ 28481 28418
= 28482 1
+ 28479 28430
* 14513 14513
* 14513 28485
s 28486
+ 28481 28487
= 28488 1
* 660 28470
s 28490
+ 28479 28491
* 15912 28461
s 28493
+ 28481 28494
= 28495 1
+ 13956 660
* 28497 28470
s 28498
+ 14514 15912
* 28500 28461
s 28501
* 1 28461
s 28503
= 28502 28504
= 1 1466
= 1466 1
+ 239 168
* 28508 659
s 28509
+ 705 239
* 28511 666
s 28512
= 28513 1
+ 13955 660
s 28515
= 1 28500
+ 14514 1
+ 14513 1
s 28519
= 28518 28520
spec 11 13955 2807
spec 28521 660 28522
refl 28497
law 28524
subst 28517 28497 28516 28523 28525
= 28513 193
* 28511 1
+ 715 374
= 28528 28529
+ 707 5
* 28531 1
+ 24799 59
= 28532 28533
all 28534
spec 80 239 2807
spec 28535 168 28536
spec 28530 659 28537
refl 28510
law 28539
subst 28527 28509 28515 28538 28540
subst 28514 28516 28497 28526 28541
* 1 666
s 28543
= 1466 28544
+ 239 17
s 28546
= 1 28511
addS 239 17
law 28549
refl 28508
law 28551
subst 28548 28508 28547 28550 28552
= 707 193
+ 705 112
= 1 28555
refl 28546
law 28557
subst 28556 28546 127 2807 28558
subst 28554 127 28546 28559 21876
subst 20171 28547 28508 28553 28560
refl 23406
law 28562
subst 28545 705 28508 28561 28563
subst 28507 28510 28497 28542 28564
subst 28506 23406 28497 28565 28563
refl 28499
law 28567
subst 28505 28497 23406 28566 28568
+ 28479 28490
s 28570
+ 28481 28493
s 28572
= 28573 193
= 1 28501
* 28500 1
* 14514 1
* 15912 1
+ 28577 28578
= 28576 28579
+ 7894 5
* 28581 1
* 7894 1
+ 28583 59
= 28582 28584
all 28585
spec 80 13956 2807
spec 28586 660 28587
spec 28580 28470 28588
refl 28498
law 28590
subst 28575 28498 28570 28589 28591
refl 28571
law 28593
subst 28574 28570 28498 28592 28594
addS 28479 28490
law 28596
subst 28496 28571 28499 28595 28597
subst 28496 28499 28475 28569 28598
+ 28481 193
= 28488 28600
= 1 28493
= 28493 1
* 168 28468
* 659 28469
* 28604 28605
* 666 28460
* 1 28607
= 28608 28486
* 239 28459
= 1 28610
= 28610 1
* 168 5
* 239 28613
* 239 17
* 705 28615
= 28616 715
refl 28614
law 28618
subst 28617 28613 659 2807 28619
+ 28149 26504
+ 26527 28621
+ 5 28622
= 1 28616
= 28616 1
+ 5 26527
* 18611 28626
* 19638 26510
= 28628 1
+ 28626 28621
+ 26510 1
+ 17 27847
= 28631 28632
spec 21345 26527 21346
spec 28633 28621 28634
* 51 28626
* 112 28626
+ 28636 28637
* 51 26510
* 127 26510
+ 28639 28640
= 28641 1
+ 28626 28637
+ 26510 28640
= 28644 28631
= 28640 1
+ 26504 28149
+ 1 26528
= 27819 28648
spec 15 26504 2807
spec 28649 28149 28650
* 112 26527
+ 148 28652
* 127 26506
+ 146 28654
= 28655 1
+ 26504 28652
+ 26528 28654
= 28658 27819
= 28654 1
* 5 503
* 17 26499
= 28662 70
refl 28661
law 28664
subst 28663 503 26506 26897 28665
* 26504 17
* 26528 1
* 17 18679
= 28668 28669
spec 27883 112 27884
spec 28670 17 28671
* 148 17
* 146 112
= 28674 19106
refl 28673
law 28676
subst 28675 148 26504 27232 28677
= 1 28674
* 146 1
* 127 70
= 28680 28681
spec 27207 5 27208
spec 28682 17 28683
subst 28679 28673 28652 28684 28677
subst 28660 28673 28667 28678 28685
subst 28660 28667 28661 28672 28686
subst 28660 28661 28149 28666 28687
refl 28657
law 28689
subst 28659 28652 28149 28688 28690
+ 1 28654
= 28655 28692
refl 28653
law 28694
subst 28693 148 26504 27232 28695
subst 28656 28657 28647 28691 28696
* 127 25
+ 146 18679
= 28698 28699
* 519 8
+ 26377 26072
= 28701 28702
all 28703
spec 74 112 2807
spec 28704 5 28705
spec 28700 26527 28706
subst 28646 28653 28647 28697 28707
subst 28646 28647 28621 28651 28708
refl 28643
law 28710
subst 28645 28637 28621 28709 28711
+ 1 28640
= 28641 28713
= 28639 1
* 51 26527
+ 18716 28716
+ 18693 27278
= 28718 1
+ 5 28716
+ 17 27278
= 28721 25
spec 56 26527 2807
refl 28720
law 28724
subst 28722 28716 26527 28723 28725
+ 1 27278
= 28718 28727
refl 28717
law 28729
subst 28728 18716 5 22021 28730
subst 28719 28720 28626 28726 28731
spec 27298 26527 27299
subst 28715 28717 28626 28732 28733
refl 28638
law 28735
subst 28714 28636 28626 28734 28736
subst 28642 28643 28630 28712 28737
spec 27387 28626 27388
subst 28629 28638 28630 28738 28739
subst 28629 28630 28623 28635 28740
* 18611 28613
* 19638 28615
= 28743 27385
= 28615 1
* 18609 5
* 18611 17
= 28747 1
+ 18716 69
+ 18693 503
= 28750 1
+ 5 69
+ 17 503
= 28753 25
refl 28752
law 28755
subst 28754 69 26527 28050 28756
= 28750 28174
refl 28749
law 28759
subst 28758 18716 5 22021 28760
subst 28751 28752 28626 28757 28761
spec 18730 5 18736
subst 28748 28749 28626 28762 28763
= 28615 27787
refl 28613
law 28766
subst 28765 168 18609 18644 28767
subst 28745 28746 28626 28764 28768
refl 28742
law 28770
subst 28744 28613 28626 28769 28771
* 1 28615
= 28616 28773
subst 28774 239 18611 26869 28619
subst 28625 28742 28627 28772 28775
subst 28625 28627 28623 28741 28776
subst 28624 28614 28623 28777 28619
+ 5 26504
* 18609 28779
+ 17 26528
* 18611 28781
= 28782 1
+ 26527 28149
+ 28779 28784
+ 26506 28248
+ 28781 28786
= 28787 1
+ 26504 28784
+ 5 28789
+ 26528 28786
+ 17 28791
= 28792 25
= 28791 1
+ 26527 28647
+ 26528 28248
+ 26506 28796
= 28797 27847
refl 28795
law 28799
subst 28798 28647 28621 28651 28800
+ 26528 27847
+ 26506 27819
= 28802 28803
+ 26631 8
+ 26631 1
+ 5 28806
= 28805 28807
all 28808
spec 34 26504 2807
spec 28809 26527 28810
spec 28804 28149 28811
subst 28794 28795 28622 28801 28812
refl 28790
law 28814
subst 28793 28789 28622 28813 28815
+ 28781 1
+ 17 27819
= 28817 28818
spec 21345 26504 21346
spec 28819 28784 28820
subst 28788 28790 28623 28816 28821
* 51 28779
* 17 28779
+ 28823 28824
* 51 28781
* 112 28781
+ 28826 28827
= 28828 1
+ 28779 28824
+ 28781 28827
= 28831 28817
= 28827 1
+ 69 28284
* 112 26528
+ 503 28835
= 28836 1
+ 26527 28284
+ 26506 28835
= 28839 27847
= 28835 1
* 26527 112
spec 27921 112 27922
* 503 127
= 28844 26368
refl 28294
law 28846
subst 28845 69 26527 28050 28847
= 1 28844
spec 28192 112 28193
subst 28849 28294 28284 28850 28847
subst 28841 28294 28842 28848 28851
subst 28841 28842 28149 28843 28852
refl 28838
law 28854
subst 28840 28284 28149 28853 28855
+ 1 28835
= 28836 28857
refl 28834
law 28859
subst 28858 69 26527 28050 28860
subst 28837 28838 28784 28856 28861
* 112 25
+ 503 418
= 28863 28864
spec 18682 5 18683
spec 28865 26504 28866
subst 28833 28834 28784 28862 28867
refl 28830
law 28869
subst 28832 28824 28784 28868 28870
+ 1 28827
= 28828 28872
= 28826 1
+ 18716 27957
* 51 26528
+ 18693 28876
= 28877 1
+ 5 27957
+ 17 28876
= 28880 25
spec 56 26504 2807
refl 28879
law 28883
subst 28881 27957 26504 28882 28884
+ 1 28876
= 28877 28886
refl 28875
law 28888
subst 28887 18716 5 22021 28889
subst 28878 28879 28779 28885 28890
spec 27298 26504 27299
subst 28874 28875 28779 28891 28892
refl 28825
law 28894
subst 28873 28823 28779 28893 28895
subst 28829 28830 28785 28871 28896
spec 18730 28779 18736
subst 28783 28825 28785 28897 28898
subst 28783 28785 28623 28822 28899
* 18609 28468
* 18611 28459
= 28902 18728
= 28459 1
* 18611 5
* 19638 17
= 28906 1
+ 18716 148
+ 18693 146
= 28909 1
+ 5 148
+ 17 146
= 28912 25
refl 28911
law 28914
subst 28913 148 26504 27232 28915
+ 1 146
= 28909 28917
refl 28908
law 28919
subst 28918 18716 5 22021 28920
subst 28910 28911 28779 28916 28921
spec 27387 5 27388
subst 28907 28908 28779 28922 28923
= 28459 27787
refl 28468
law 28926
subst 28925 239 18611 26869 28927
subst 28904 28905 28779 28924 28928
refl 28901
law 28930
subst 28903 28468 28779 28929 28931
* 1 28459
= 28610 28933
refl 28604
law 28935
subst 28934 168 18609 18644 28936
subst 28612 28901 28780 28932 28937
subst 28612 28780 28623 28900 28938
subst 28612 28623 28614 28778 28939
subst 28612 28614 13955 28620 28940
subst 28611 28604 13955 28941 28936
* 14513 1
= 28943 28486
= 1 28607
= 28607 1
* 659 239
* 28947 13955
* 666 705
* 28949 14513
* 1 14513
= 28950 28951
* 666 1
= 28953 28543
spec 66 659 2807
spec 28954 239 28955
refl 28948
law 28957
subst 28952 28947 13955 28956 28958
= 1 28950
* 28949 1
* 666 715
= 28961 28962
* 833 5
* 28964 1
* 833 59
= 28965 28966
all 28967
spec 86 659 2807
spec 28968 239 28969
spec 28963 13955 28970
subst 28960 28948 28605 28971 28958
subst 28946 28948 28428 28959 28972
refl 28605
law 28974
subst 28945 28605 28428 28973 28975
refl 28429
law 28977
subst 28944 28428 28605 28976 28978
subst 28609 13955 28604 28942 28979
* 28459 1
* 15912 28981
* 28610 28953
= 28982 28983
* 8482 59
* 833 1
* 712 28986
= 28985 28987
all 28988
* 24796 59
* 23559 70
= 28990 28991
all 28992
all 28993
spec 509 168 2807
spec 28994 659 28995
spec 28989 28468 28996
spec 28984 28469 28997
subst 28603 28606 28429 28980 28998
refl 28490
law 29000
subst 28602 28490 28429 28999 29001
refl 28484
law 29003
subst 28601 28429 28490 29002 29004
subst 28489 28492 28475 28599 29005
+ 28481 1
= 28482 29007
refl 28480
law 29009
subst 29008 28427 28430 2807 29010
subst 28483 28484 28475 29006 29011
+ 28461 1
* 14514 29013
+ 28481 28577
= 29014 29015
* 7894 8
+ 28450 28583
= 29017 29018
all 29019
spec 74 13956 2807
spec 29020 28470 29021
spec 29016 1 29022
subst 28478 28480 28475 29012 29023
mp 28476 28477 29024
intro 29025
mp 28467 28472 29026
intro 29027
mp 28458 2807 29028
intro 29029
gen 29030
mp 28433 28449 29031
intro 29032
dne 29033
mp 28426 2807 29034
intro 29035
gen 29036
mp 28352 28417 29037
intro 29038
dne 29039
mp 28349 2807 29040
intro 29041
gen 29042
mp 218 2807 29043
intro 29044
dne 29045
intro 29046
intro 29047
intro 29048
intro 29049
gen 29050
gen 29051
gen 29052
gen 29053
mp 552 28339 29054
intro 29055
* 26499 69
= 29057 1
* 112 83
* 112 69
* 127 29060
= 29061 1
* 112 26808
* 146 148
= 1 29064
spec 28682 70 28683
refl 505
law 29067
subst 29065 505 29063 29066 29068
= 29061 18679
= 29060 1
* 17 148
= 1 29072
= 29072 1
= 29072 70
refl 26808
law 29076
subst 29075 70 27787 27907 29077
subst 29074 28282 28145 28303 29078
subst 29073 26808 28145 29079 29077
* 17 64
= 28652 1
* 1 69
= 28661 59
refl 29083
law 29085
subst 29084 69 26527 28050 29086
* 27787 5
spec 27899 5 27900
* 70 5
= 28673 27787
refl 29090
law 29092
subst 29091 70 27787 27907 29093
= 1 28673
spec 27882 5 27912
subst 29095 29090 29081 29096 29093
subst 29082 29090 29088 29094 29097
subst 29082 29088 29083 29089 29098
subst 29082 29083 28145 29087 29099
= 29060 418
refl 83
law 29102
subst 29101 59 64 27875 29103
subst 29071 29081 28145 29100 29104
subst 29071 28145 26808 29080 29105
refl 29059
law 29107
subst 29070 83 26808 29106 29108
subst 29062 29063 505 29069 29109
spec 27206 59 27209
subst 29058 29059 505 29110 29111
gen 29112
gen 29113
gen 29114
gen 29115
mp 510 29056 29116
intro 29117
spec 363 1 2807
mp 362 29119 2807
* 168 1
* 17 227
s 29122
= 29121 29123
imp 29124 89
all 29125
imp 29126 89
s 59
* 6 29128
= 29129 496
spec 29125 29128 2807
s 64
* 193 29132
* 1 1093
s 29134
= 29133 29135
subst 16261 5 193 2807 16263
s 6
* 6 5
s 29139
* 29138 29140
= 29141 1
+ 1093 29134
+ 1093 29143
+ 1093 29144
+ 1 29145
+ 1 29146
+ 1 29147
+ 51 29148
+ 51 29149
* 193 193
* 193 29151
s 29152
* 6 241
s 29154
= 1 29155
= 29155 1
+ 29149 51
+ 233 495
+ 233 29159
+ 233 29160
+ 5 29161
+ 5 29162
+ 5 29163
+ 51 29164
+ 29165 51
= 29166 1
+ 29148 51
+ 51 29168
+ 29164 51
+ 51 29170
= 29171 287
= 29170 1
+ 51 29147
+ 1 29174
spec 18493 29147 18495
+ 29147 51
+ 1 29177
+ 29163 51
+ 5 29179
= 29180 8
= 29179 1
+ 51 29146
+ 1 29183
spec 18493 29146 18495
+ 29146 51
+ 1 29186
+ 29162 51
+ 5 29188
= 29189 8
= 29188 1
+ 51 29145
+ 1 29192
spec 18493 29145 18495
+ 29145 51
+ 1 29195
+ 29161 51
+ 5 29197
= 29198 8
= 29197 1
+ 51 29144
+ 1093 29201
+ 233 287
+ 51 234
= 29203 29204
+ 227 8
+ 5 228
= 29206 29207
all 29208
spec 34 1093 2807
spec 29209 51 29210
spec 29205 29144 29211
+ 29144 51
+ 1093 29213
+ 29160 51
+ 233 29215
= 29216 234
= 29215 1
+ 51 29143
+ 1093 29219
spec 29205 29143 29211
+ 29143 51
+ 1093 29222
+ 29159 51
+ 233 29224
= 29225 234
= 29224 1
+ 51 29134
+ 1093 29228
spec 29205 29134 29211
+ 29134 51
+ 1093 29231
+ 495 51
+ 233 29233
= 29234 234
+ 495 1
+ 1 495
= 29236 29237
spec 15 29134 2807
spec 29238 51 29239
refl 29232
law 29241
subst 29235 29231 29228 29240 29242
+ 29159 1
+ 233 29236
= 29244 29245
+ 2703 1
= 29247 29206
all 29248
spec 23 1093 2807
spec 29249 29134 29250
spec 29246 51 29251
subst 29227 29232 29229 29243 29252
subst 29227 29229 29219 29230 29253
refl 29223
law 29255
subst 29226 29222 29219 29254 29256
+ 29160 1
+ 233 29244
= 29258 29259
spec 29249 29143 29250
spec 29260 51 29261
subst 29218 29223 29220 29257 29262
subst 29218 29220 29201 29221 29263
refl 29214
law 29265
subst 29217 29213 29201 29264 29266
+ 29161 1
+ 233 29258
= 29268 29269
spec 29249 29144 29250
spec 29270 51 29271
subst 29200 29214 29202 29267 29272
subst 29200 29202 29192 29212 29273
refl 29196
law 29275
subst 29199 29195 29192 29274 29276
+ 29162 1
+ 5 29268
= 29278 29279
spec 22 29145 18528
spec 29280 51 29281
subst 29191 29196 29193 29277 29282
subst 29191 29193 29183 29194 29283
refl 29187
law 29285
subst 29190 29186 29183 29284 29286
+ 29163 1
+ 5 29278
= 29288 29289
spec 22 29146 18528
spec 29290 51 29291
subst 29182 29187 29184 29287 29292
subst 29182 29184 29174 29185 29293
refl 29178
law 29295
subst 29181 29177 29174 29294 29296
+ 29164 1
+ 5 29288
= 29298 29299
spec 22 29147 18528
spec 29300 51 29301
subst 29173 29178 29175 29297 29302
subst 29173 29175 29149 29176 29303
refl 29169
law 29305
subst 29172 29168 29149 29304 29306
+ 29165 1
+ 51 29298
= 29308 29309
spec 17469 29148 17470
spec 29310 51 29311
subst 29167 29169 29150 29307 29312
s 29149
= 1 29166
+ 29149 0
s 29316
+ 29165 0
s 29318
= 29319 193
add0 29149
law 29321
refl 29317
law 29323
subst 29320 29316 29149 29322 29324
addS 29149 0
law 29326
subst 29167 29317 29314 29325 29327
refl 29158
law 29329
subst 29315 29158 29314 29328 29330
= 29155 193
= 29154 1
+ 1 1093
+ 1 29334
+ 51 29335
* 287 29336
* 17465 21906
= 29338 1
+ 1 29144
+ 29336 29340
+ 5 29160
+ 21906 29342
= 29343 1
+ 29335 29340
+ 51 29345
+ 21905 29342
+ 51 29347
= 29348 287
= 29347 1
+ 29334 29340
+ 1 29351
+ 21904 29342
+ 5 29353
= 29354 8
= 29353 1
+ 1093 29340
+ 1 29357
+ 233 29342
+ 5 29359
= 29360 8
+ 233 8
+ 5 234
= 29362 29363
spec 29209 1 29210
spec 29364 29144 29365
refl 29358
law 29367
subst 29361 29357 29146 29366 29368
+ 21904 1
= 29370 29363
spec 22 1093 18528
spec 29371 29340 29372
subst 29356 29358 29147 29369 29373
refl 29352
law 29375
subst 29355 29351 29147 29374 29376
+ 21905 1
+ 5 29370
= 29378 29379
spec 22 29334 18528
spec 29380 29340 29381
subst 29350 29352 29148 29377 29382
refl 29346
law 29384
subst 29349 29345 29148 29383 29385
+ 21906 1
+ 51 29378
= 29387 29388
spec 17469 29335 17470
spec 29389 29340 29390
subst 29344 29346 29149 29386 29391
* 51 29336
* 1 29336
+ 29393 29394
* 51 21906
* 5 21906
+ 29396 29397
= 29398 1
+ 29336 29394
+ 21906 29397
= 29401 29387
= 29397 1
* 1 29335
+ 52 29404
* 5 21905
+ 21993 29406
= 29407 1
+ 1 29404
+ 5 29406
= 29410 8
= 29406 1
* 1 29334
+ 1093 29413
* 5 21904
+ 233 29415
= 29416 234
* 5 8
+ 233 59
= 29418 29419
spec 73 1 25965
spec 29420 1093 29421
refl 29414
law 29423
subst 29417 29413 29143 29422 29424
spec 29420 29334 29421
subst 29412 29414 29144 29425 29426
refl 29409
law 29428
subst 29411 29404 29144 29427 29429
+ 1 29406
= 29407 29431
refl 29405
law 29433
subst 29432 52 1 25973 29434
subst 29408 29409 29340 29430 29435
spec 25980 29335 25981
subst 29403 29405 29340 29436 29437
refl 29400
law 29439
subst 29402 29394 29340 29438 29440
+ 1 29397
= 29398 29442
= 29396 1
* 51 29335
+ 288 29445
* 51 21905
+ 288 29447
= 29448 1
+ 51 29445
+ 51 29447
= 29451 287
= 29447 1
* 51 29334
+ 55 29454
* 51 21904
+ 18716 29456
= 29457 1
+ 1 29454
+ 5 29456
= 29460 8
= 29456 1
* 51 1093
+ 55 29463
* 51 233
+ 18716 29465
= 29466 1
+ 1 29463
+ 5 29465
= 29469 8
spec 56 1093 2807
refl 29468
law 29472
subst 29470 29463 1093 29471 29473
+ 1 29465
= 29466 29475
refl 29464
law 29477
subst 29476 55 1 26434 29478
subst 29467 29468 29334 29474 29479
spec 18719 1 18720
spec 18718 1093 29481
subst 29462 29464 29334 29480 29482
refl 29459
law 29484
subst 29461 29454 29334 29483 29485
+ 1 29456
= 29457 29487
refl 29455
law 29489
subst 29488 55 1 26434 29490
subst 29458 29459 29335 29486 29491
spec 18718 29334 29481
subst 29453 29455 29335 29492 29493
refl 29450
law 29495
subst 29452 29445 29335 29494 29496
+ 1 29447
= 29448 29498
refl 29446
law 29500
subst 29499 288 51 18707 29501
subst 29449 29450 29336 29497 29502
spec 18714 29335 18721
subst 29444 29446 29336 29503 29504
refl 29395
law 29506
subst 29443 29393 29336 29505 29507
subst 29399 29400 29341 29441 29508
spec 18734 1 18735
spec 18733 29336 29510
subst 29339 29395 29341 29509 29511
subst 29339 29341 29149 29392 29512
* 287 29151
* 17465 241
= 29515 18731
= 241 1
* 287 287
= 21980 1
+ 287 29334
spec 17468 29334 28385
* 1 287
+ 18712 29522
= 21988 1
+ 287 29522
= 21990 17466
= 21987 1
+ 52 1093
= 21994 21791
refl 29528
law 29530
subst 29529 52 1 25973 29531
spec 25980 1 25981
subst 29527 29528 29334 29532 29533
refl 29525
law 29535
subst 29526 29522 29334 29534 29536
+ 1 21987
= 21988 29538
= 21986 1
= 22017 1
+ 51 55
= 22019 287
refl 29542
law 29544
subst 29543 55 1 26434 29545
+ 1 18716
= 22017 29547
refl 18713
law 29549
subst 29548 288 51 18707 29550
subst 29541 29542 287 29546 29551
spec 18714 1 18721
subst 29540 18713 287 29552 29553
refl 29523
law 29555
subst 29539 18712 287 29554 29556
subst 29524 29525 29520 29537 29557
spec 18733 287 29510
subst 29519 29523 29520 29558 29559
subst 29519 29520 29336 29521 29560
* 287 193
= 22044 18731
refl 29562
law 29564
subst 29563 193 287 28406 29565
* 1 6
= 241 29567
refl 29151
law 29569
subst 29568 193 287 28406 29570
subst 29517 29562 29518 29566 29571
subst 29517 29518 29336 29561 29572
refl 29514
law 29574
subst 29516 29151 29336 29573 29575
* 1 241
= 29154 29577
refl 29152
law 29579
subst 29578 193 287 28406 29580
subst 29333 29514 29337 29576 29581
subst 29333 29337 29149 29513 29582
refl 29153
law 29584
subst 29332 29152 29149 29583 29585
subst 29157 29314 29158 29331 29586
subst 29157 29158 29150 29313 29587
subst 29156 29153 29150 29588 29585
+ 51 29334
* 17463 29590
+ 51 17465
* 29592 21912
= 29593 1
+ 1 29340
+ 51 29595
+ 29590 29596
+ 5 29342
+ 51 29598
+ 21912 29599
= 29600 1
+ 29334 29596
+ 51 29602
+ 21904 29599
+ 51 29604
= 29605 287
= 29604 1
+ 1093 29596
+ 1 29608
+ 233 29599
+ 5 29610
= 29611 8
= 29610 1
+ 1093 29595
+ 51 29614
+ 233 29598
+ 51 29616
= 29617 287
= 29616 1
spec 29364 29340 29365
subst 29619 29358 29147 29369 29620
refl 29615
law 29622
subst 29618 29614 29147 29621 29623
spec 29205 29595 29211
subst 29613 29615 29174 29624 29625
refl 29609
law 29627
subst 29612 29608 29174 29626 29628
spec 29371 29596 29372
subst 29607 29609 29175 29629 29630
subst 29607 29175 29149 29176 29631
refl 29603
law 29633
subst 29606 29602 29149 29632 29634
+ 21912 1
+ 51 29370
= 29636 29637
spec 17469 29334 17470
spec 29638 29596 29639
subst 29601 29603 29150 29635 29640
* 51 29590
* 287 29590
+ 29642 29643
* 51 21912
* 17465 21912
+ 29645 29646
= 29647 1
+ 29590 29643
+ 21912 29646
= 29650 29636
= 29646 1
+ 1 29143
+ 29590 29653
+ 5 29159
+ 21912 29655
= 29656 1
+ 29334 29653
+ 51 29658
+ 21904 29655
+ 51 29660
= 29661 287
= 29660 1
+ 1093 29653
+ 1 29664
+ 233 29655
+ 5 29666
= 29667 8
spec 29364 29143 29365
refl 29665
law 29670
subst 29668 29664 29340 29669 29671
spec 29371 29653 29372
subst 29663 29665 29595 29672 29673
refl 29659
law 29675
subst 29662 29658 29595 29674 29676
spec 29638 29653 29639
subst 29657 29659 29596 29677 29678
* 1 29590
+ 29642 29680
* 5 21912
+ 29645 29682
= 29683 1
+ 29590 29680
+ 21912 29682
= 29686 29636
= 29682 1
+ 52 29413
+ 21993 29415
= 29690 1
+ 1 29413
+ 5 29415
= 29693 8
refl 29692
law 29695
subst 29694 29413 29143 29422 29696
+ 1 29415
= 29690 29698
refl 29689
law 29700
subst 29699 52 1 25973 29701
subst 29691 29692 29653 29697 29702
spec 25980 29334 25981
subst 29688 29689 29653 29703 29704
refl 29685
law 29706
subst 29687 29680 29653 29705 29707
+ 1 29682
= 29683 29709
= 29645 1
+ 288 29454
+ 288 29456
= 29713 1
+ 51 29454
+ 51 29456
= 29716 287
refl 29715
law 29718
subst 29717 29454 29334 29483 29719
= 29713 29487
refl 29712
law 29722
subst 29721 288 51 18707 29723
subst 29714 29715 29590 29720 29724
spec 18714 29334 18721
subst 29711 29712 29590 29725 29726
refl 29681
law 29728
subst 29710 29642 29590 29727 29729
subst 29684 29685 29654 29708 29730
spec 18733 29590 29510
subst 29652 29681 29654 29731 29732
subst 29652 29654 29596 29679 29733
refl 29649
law 29735
subst 29651 29643 29596 29734 29736
+ 1 29646
= 29647 29738
refl 29644
law 29740
subst 29739 29642 29590 29727 29741
subst 29648 29649 29597 29737 29742
* 29592 1
+ 55 18731
= 29744 29745
spec 18734 287 18735
spec 29746 29590 29747
subst 29594 29644 29597 29743 29748
subst 29594 29597 29150 29641 29749
* 193 1
s 29751
* 17463 29752
* 29592 29140
= 29754 29744
= 29140 1
+ 29334 51
= 21921 1
+ 51 1093
+ 1 29759
spec 18493 1093 18495
+ 1093 51
+ 1 29762
= 21930 8
= 234 21791
spec 15 1093 2807
spec 29765 51 29766
refl 29763
law 29768
subst 29764 29762 29759 29767 29769
spec 29371 51 29372
subst 29758 29763 29760 29770 29771
subst 29758 29760 29590 29761 29772
s 29334
= 1 21921
+ 29334 0
s 29776
+ 21904 0
s 29778
= 29779 193
add0 29334
law 29781
refl 29777
law 29783
subst 29780 29776 29334 29782 29784
addS 29334 0
law 29786
subst 29758 29777 29774 29785 29787
refl 29757
law 29789
subst 29775 29757 29774 29788 29790
= 29140 193
= 29139 1
* 287 1
* 17465 5
= 29795 1
+ 55 1093
+ 18716 233
= 29798 21791
refl 29797
law 29800
subst 29799 55 1 26434 29801
spec 18733 1 29510
subst 29796 29797 29334 29802 29803
= 29139 64
refl 29751
law 29806
subst 29805 193 287 28406 29807
subst 29793 29794 29334 29804 29808
refl 29752
law 29810
subst 29792 29751 29334 29809 29811
subst 29756 29774 29757 29791 29812
subst 29756 29757 29590 29773 29813
refl 29753
law 29815
subst 29755 29752 29590 29814 29816
* 1 29140
= 29141 29818
s 193
= 29138 1
+ 287 51
+ 17465 51
= 29823 1
+ 51 20522
+ 51 22047
= 29826 287
refl 29825
law 29828
subst 29827 20522 287 28390 29829
spec 17468 51 28385
subst 29824 29825 17463 29830 29831
s 287
= 1 29823
+ 287 0
s 29835
+ 17465 0
s 29837
= 29838 193
add0 287
law 29840
refl 29836
law 29842
subst 29839 29835 287 29841 29843
addS 287 0
law 29845
subst 29824 29836 29833 29844 29846
refl 29822
law 29848
subst 29834 29822 29833 29847 29849
= 29138 193
refl 29820
law 29852
subst 29851 193 287 28406 29853
subst 29821 29833 29822 29850 29854
subst 29821 29822 17463 29832 29855
* 29820 29752
refl 29857
law 29858
subst 29819 29820 17463 29856 29859
subst 29142 29753 29591 29817 29860
subst 29142 29591 29150 29750 29861
subst 29142 29150 29153 29589 29862
subst 29136 193 5 29137 29863
mp 29130 29131 29864
intro 29865
mp 29127 2807 29866
intro 29867
gen 29868
mp 196 29120 29869
intro 29870
dne 29871
intro 29872
gen 29873
mp 502 29118 29874
intro 29875
imp 474 89
all 29877
= 24623 17
imp 29879 89
all 29880
imp 29881 89
imp 29882 89
imp 760 29883
imp 29884 89
imp 29885 89
all 29886
imp 29887 89
* 193 5
spec 386 29889 2807
spec 29888 17 29890
all 13970
imp 29892 89
spec 13970 1 2807
imp 24630 768
* 532 1
+ 29896 5
= 29897 659
imp 29898 89
all 29899
imp 29900 89
imp 29901 89
imp 16002 29902
imp 29903 89
imp 29904 16010
all 29905
= 467 666
imp 29907 89
all 29908
imp 29909 89
imp 29910 89
imp 465 29911
imp 29912 89
= 666 476
imp 29914 89
all 29915
imp 29916 89
imp 29917 89
imp 465 29918
imp 29919 89
imp 29913 29920
all 29921
all 29922
spec 487 112 2807
spec 29923 17 29924
spec 29906 5 29925
spec 29895 1 29926
mp 474 29927 2807
mp 483 29894 29928
intro 29929
mp 29893 2807 29930
intro 29931
gen 29932
mp 29878 29891 29933
intro 29934
dne 29935
gen 29936
gen 29937
gen 29938
mp 494 29876 29939
intro 29940
mp 473 2807 11163
intro 29942
dne 29943
mp 465 2807 29944
mp 471 2807 2807
intro 29946
intro 29947
mp 473 2807 29948
intro 29949
dne 29950
spec 611 1 2807
= 1 24760
subst 29953 467 127 2807 24768
subst 2948 467 476 24769 29954
mp 477 29952 29955
intro 29956
mp 613 2807 29957
intro 29958
gen 29959
mp 470 29951 29960
intro 29961
dne 29962
mp 480 29945 29963
intro 29964
intro 29965
gen 29966
gen 29967
gen 29968
gen 29969
mp 488 29941 29970
intro 29971
= 8 239
imp 29973 89
all 29974
imp 29975 89
imp 29976 445
imp 362 29977
all 29978
imp 29979 449
imp 29980 89
imp 29981 89
imp 362 29982
imp 29983 89
imp 29984 89
all 29985
imp 29986 89
imp 457 29987
all 29988
imp 278 445
imp 362 29990
all 29991
imp 29992 200
imp 29993 89
imp 29994 89
imp 362 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
ind 457
= 59 168
imp 30002 89
all 30003
imp 30004 89
imp 278 30005
imp 362 30006
all 30007
imp 102 89
imp 30008 30009
imp 30010 89
imp 30011 89
imp 368 30012
imp 30013 89
spec 29998 193 2807
mp 368 2807 28354
= 287 0
imp 30017 89
all 30018
imp 30019 89
spec 181 0 2807
spec 21106 1 21107
spec 21105 0 30022
mp 362 30023 2807
mp 278 30024 2807
mp 30020 30021 30025
intro 30026
dne 30027
intro 30028
intro 30029
gen 30030
mp 30008 2807 30031
mp 102 30032 24605
intro 30033
mp 30011 30016 30034
intro 30035
mp 30014 30015 30036
intro 30037
mp 30000 30001 30038
= 8 705
imp 30040 89
all 30041
imp 30042 89
imp 30043 445
imp 362 30044
all 30045
imp 779 89
imp 30046 30047
imp 30048 89
imp 30049 89
imp 362 30050
imp 30051 89
imp 30052 89
all 30053
imp 30054 89
* 5 168
= 287 30056
imp 30057 89
all 30058
imp 30059 89
* 17 239
= 59 30061
imp 30062 89
all 30063
imp 30064 89
imp 29976 30065
imp 362 30066
all 30067
= 113 30056
imp 30069 89
all 30070
imp 30071 89
imp 30072 89
imp 30068 30073
imp 30074 89
imp 30075 89
imp 30060 30076
imp 30077 89
spec 30053 29567 2807
= 287 168
imp 30080 89
all 30081
imp 30082 89
spec 416 1 2807
spec 415 6 30084
mp 362 30085 2807
spec 368 5 2807
mp 30083 30086 30087
mp 30060 2807 30088
= 70 112
imp 30090 89
all 30091
imp 30092 89
= 70 148
imp 30094 89
all 30095
imp 30096 89
imp 30093 30097
spec 429 1 2807
spec 428 5 30099
spec 30098 168 30100
imp 518 567
imp 362 30102
spec 30103 1 2807
mp 362 30104 2807
spec 209 168 27670
mp 29976 30106 2807
mp 8843 30107 2807
mp 373 18409 30108
mp 441 30105 30109
mp 445 30101 30110
mp 30065 2807 30111
intro 30112
= 64 30056
spec 30063 5 2807
= 27787 30061
subst 20825 1 168 2807 20839
= 374 18746
spec 66 168 2807
spec 30118 5 30119
subst 30116 168 1 30117 30120
mp 30114 30115 30121
intro 30122
mp 30065 2807 30123
intro 30124
mp 8843 30113 30125
intro 30126
dne 30127
intro 30128
intro 30129
gen 30130
mp 30068 2807 30131
= 8 30056
imp 30133 89
all 30134
imp 30135 89
spec 21501 1 21502
spec 20936 29567 30137
mp 121 30138 2807
spec 436 1 2807
spec 435 6 30140
mp 30083 30141 30087
mp 30136 30139 30142
mp 30072 30132 30143
intro 30144
mp 30075 30089 30145
intro 30146
mp 30078 30079 30147
intro 30148
intro 30149
mp 121 2807 2807
intro 30151
intro 30152
mp 450 2807 30153
intro 30154
dne 30155
mp 121 30150 30156
intro 30157
mp 448 2807 2807
intro 30159
intro 30160
mp 450 2807 30161
intro 30162
dne 30163
mp 448 30158 30164
intro 30165
mp 451 2807 2807
intro 30167
intro 30168
mp 453 2807 30169
intro 30170
dne 30171
mp 451 30166 30172
intro 30173
mp 453 2807 24008
intro 30175
dne 30176
mp 362 30174 30177
intro 30178
mp 454 30179 2807
mp 30055 2807 30180
intro 30181
gen 30182
mp 456 2807 30183
intro 30184
dne 30185
intro 30186
gen 30187
mp 29989 30039 30188
gen 30189
mp 459 29972 30190
intro 30191
+ 18665 1
= 30193 69
imp 30194 89
all 30195
imp 30196 89
= 25 18665
imp 30198 89
all 30199
imp 30200 89
= 113 18667
imp 30202 89
all 30203
imp 30204 89
+ 18667 1
= 30206 5
imp 30207 89
all 30208
imp 30209 89
imp 30210 121
imp 30205 30211
spec 20937 21993 20938
spec 30212 59 30213
= 5 21993
imp 1526 121
spec 110 5 2807
spec 30216 21993 30217
= 1 18665
refl 21993
law 30220
subst 30219 21993 5 21996 30221
mp 30215 30218 30222
mp 30201 30214 30223
= 30206 148
imp 30225 89
all 30226
imp 30227 89
imp 362 30228
imp 13924 30229
= 147 18678
imp 30231 89
all 30232
imp 30233 89
imp 108 30234
imp 14482 30235
all 30236
* 519 17
+ 30238 1
= 30239 148
imp 30240 89
all 30241
imp 30242 89
imp 108 30243
imp 21431 30244
all 30245
all 30246
spec 157 5 2807
spec 30247 5 30248
spec 30237 51 30249
spec 30230 1 30250
mp 13319 30251 24037
mp 362 30252 2807
mp 30197 30224 30253
intro 30254
gen 30255
gen 30256
mp 437 30192 30257
intro 30258
= 18679 503
imp 30260 89
all 30261
imp 30262 89
* 112 64
= 30264 69
spec 30261 64 2807
* 127 26527
= 30267 1
* 418 5
* 18678 17
= 30270 27787
refl 30269
law 30272
subst 30271 418 17 2807 30273
= 1 30270
spec 27207 1 27208
spec 26738 5 30276
subst 30275 30269 30264 30277 30273
subst 30268 30269 69 30274 30278
mp 30265 30266 30279
intro 30280
mp 30263 2807 30281
intro 30282
gen 30283
mp 421 2807 30284
intro 30285
dne 30286
intro 30287
gen 30288
gen 30289
gen 30290
mp 430 30259 30291
intro 30292
+ 288 1
= 30294 69
imp 30295 89
all 30296
imp 30297 89
= 30294 5
imp 30299 89
all 30300
imp 30301 89
imp 30302 362
imp 292 30303
spec 21106 288 21107
spec 30304 59 30305
= 51 288
= 51 1
imp 30308 362
spec 110 51 2807
spec 30309 288 30310
= 1 288
refl 288
law 30313
subst 30312 288 51 18707 30314
mp 30307 30311 30315
mp 292 30306 30316
= 30294 148
imp 30318 89
all 30319
imp 30320 89
imp 362 30321
imp 640 30322
= 25468 18678
imp 30324 89
all 30325
imp 30326 89
imp 108 30327
imp 514 30328
all 30329
spec 25483 5 25484
spec 30330 51 30331
spec 30323 1 30332
mp 409 30333 2807
mp 362 30334 2807
mp 30298 30317 30335
intro 30336
intro 30337
gen 30338
gen 30339
mp 417 30293 30340
intro 30341
+ 148 1
= 30343 127
imp 30344 89
imp 3138 30345
imp 30346 89
imp 30347 89
all 30348
imp 30349 89
imp 30350 89
all 30351
imp 30352 89
= 392 519
imp 30354 89
imp 391 30355
imp 30356 89
imp 30357 89
all 30358
imp 30359 89
imp 30360 89
all 30361
imp 30362 89
+ 29121 5
= 30364 127
imp 30365 89
all 30366
imp 30367 89
imp 30368 89
imp 15525 30369
imp 30370 89
imp 30371 89
all 30372
spec 386 1 2807
spec 385 17 30374
+ 28468 1
= 30376 519
imp 30377 89
imp 15749 30378
imp 30379 89
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
+ 712 1
= 30387 659
imp 30388 89
imp 20246 30389
imp 30390 89
imp 30391 89
all 30392
imp 30393 89
imp 30394 89
all 30395
imp 30396 89
spec 30395 1 2807
imp 730 30366
imp 30399 89
spec 30381 5 2807
mp 30365 24961 2807
intro 30402
mp 30400 30401 30403
intro 30404
mp 30383 30398 30405
intro 30406
mp 30397 2807 30407
intro 30408
gen 30409
mp 30367 2807 30410
intro 30411
dne 30412
intro 30413
mp 30368 2807 2807
intro 30415
intro 30416
mp 30370 2807 30417
intro 30418
dne 30419
mp 30368 30414 30420
intro 30421
mp 15525 2807 2807
intro 30423
intro 30424
mp 30370 2807 30425
intro 30426
dne 30427
mp 15525 30422 30428
intro 30429
mp 30371 30430 2807
mp 30386 2807 30431
intro 30432
gen 30433
mp 30373 30375 30434
intro 30435
dne 30436
subst 30363 193 5 29137 30437
mp 30353 2807 30438
intro 30439
gen 30440
mp 196 29120 30441
intro 30442
dne 30443
intro 30444
gen 30445
gen 30446
mp 405 30342 30447
intro 30448
= 375 168
imp 30450 89
all 30451
imp 30452 89
imp 30453 89
imp 373 30454
imp 30455 89
imp 30456 89
all 30457
imp 30458 89
imp 385 30459
all 30460
= 30364 0
imp 30462 89
all 30463
imp 30464 89
imp 30465 89
imp 15525 30466
imp 30467 89
imp 30468 89
all 30469
imp 30470 89
ind 385
+ 58 0
= 30473 0
imp 30474 89
all 30475
imp 30476 89
imp 30477 89
imp 368 30478
imp 30479 89
spec 30469 0 2807
* 193 0
+ 30482 0
= 30483 0
spec 30475 0 2807
* 6 0
+ 30486 0
= 30487 1
mul0 193
law 30489
add0 30482
law 30491
subst 30488 30482 0 30490 30492
mp 30484 30485 30493
intro 30494
mp 30477 30016 30495
intro 30496
mp 30480 30481 30497
intro 30498
mp 30471 30472 30499
+ 715 5
= 30501 239
imp 30502 89
all 30503
imp 30504 89
imp 30505 89
imp 15749 30506
imp 30507 89
imp 30508 89
all 30509
imp 30510 89
mp 379 2807 2807
intro 30512
intro 30513
mp 381 2807 30514
intro 30515
dne 30516
+ 24799 5
= 30518 705
imp 30519 89
all 30520
imp 30521 89
imp 30522 89
imp 20246 30523
imp 30524 89
imp 30525 89
all 30526
imp 30527 89
= 6 239
imp 30529 89
s 168
+ 30531 1
= 30532 705
imp 30533 89
all 30534
imp 30535 89
+ 715 168
= 30537 239
imp 30538 89
all 30539
imp 30540 89
imp 30541 89
imp 30536 30542
imp 30543 89
spec 30526 6 2807
imp 22046 89
= 327 5
imp 30547 89
all 30548
imp 30549 89
imp 30546 30550
imp 1087 30551
spec 210 6 2807
spec 30552 239 30553
mp 18427 30554 2807
mp 30530 30555 2807
mp 30536 2807 30556
+ 374 6
= 30558 168
spec 30539 1 2807
+ 712 168
= 30561 1
s 375
s 24790
= 30564 193
refl 30563
law 30566
subst 30565 375 17 2807 30567
addS 374 5
law 30569
subst 30562 30563 168 30568 30570
mp 30559 30560 30571
intro 30572
mp 30541 30557 30573
intro 30574
mp 30544 30545 30575
intro 30576
mp 30528 2807 30577
intro 30578
+ 715 0
= 30580 239
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
imp 25457 30585
imp 30586 89
spec 30526 0 2807
spec 368 112 2807
mp 25457 2807 30589
* 239 193
+ 30591 0
= 30592 168
spec 30582 193 2807
+ 25212 0
= 30595 1
+ 374 239
= 25056 1
+ 64 1
+ 64 168
= 30599 30600
= 1 705
refl 6
law 30603
subst 8842 6 239 2807 30604
refl 239
law 30606
subst 30602 239 6 30605 30607
+ 58 6
refl 30609
law 30610
subst 30601 6 239 30608 30611
subst 30598 30558 168 30571 30612
mulS 239 1
law 30614
add0 30591
law 30616
subst 30596 30591 30597 30615 30617
subst 30596 30597 168 30613 30618
mp 30593 30594 30619
intro 30620
mp 30584 30590 30621
intro 30622
mp 30587 30588 30623
intro 30624
mp 30528 2807 30625
intro 30626
mp 30530 30579 30627
intro 30628
dne 30629
mp 30528 2807 30630
intro 30631
gen 30632
mp 378 30517 30633
intro 30634
dne 30635
intro 30636
mp 381 2807 24945
intro 30638
dne 30639
mp 373 30637 30640
mp 30511 2807 30641
intro 30642
gen 30643
mp 384 2807 30644
intro 30645
dne 30646
intro 30647
gen 30648
mp 30461 30500 30649
gen 30650
mp 387 30449 30651
intro 30652
imp 97 368
spec 175 0 2807
spec 30654 1 30655
mp 97 30656 27457
gen 30657
mp 369 30653 30658
intro 30659
spec 198 1 2807
imp 362 21117
spec 189 0 2807
spec 30662 1 30663
mp 362 30664 2807
subst 20825 1 0 2807 20839
mp 21116 30665 30666
intro 30667
mp 192 30661 30668
intro 30669
gen 30670
mp 364 30660 30671
intro 30672
+ 23277 1
= 30674 18
imp 30675 89
all 30676
imp 30677 89
+ 18419 1
= 30679 135
imp 30680 89
all 30681
imp 30682 89
imp 30683 904
+ 28531 1
= 30685 18
imp 30686 89
all 30687
imp 30688 89
imp 30689 3372
all 30690
spec 166 168 2807
spec 30691 5 30692
spec 30684 1 30693
= 30674 345
imp 30695 89
all 30696
imp 30697 89
= 23236 905
imp 30699 89
all 30700
imp 30701 89
= 906 5
imp 30703 89
all 30704
imp 30705 89
= 23236 5
imp 30707 89
all 30708
imp 30709 89
imp 30706 30710
imp 30702 30711
= 23252 17
imp 30713 89
all 30714
imp 30715 89
imp 108 23256
imp 30716 30717
all 30718
s 25
spec 125 169 2807
spec 30719 30720 30721
spec 30712 8 30722
= 169 30720
= 23277 1
imp 30725 30710
spec 110 169 2807
spec 30726 30720 30727
s 113
= 240 30729
spec 11 17 2807
spec 30730 1 30731
mp 30724 30728 30732
mp 30698 30723 30733
mp 350 30734 2807
mp 30678 30694 30735
intro 30736
gen 30737
gen 30738
gen 30739
mp 358 30673 30740
intro 30741
= 234 168
imp 30743 89
all 30744
imp 30745 89
= 30532 241
imp 30747 89
all 30748
imp 30749 89
imp 30750 89
imp 30746 30751
imp 30752 89
imp 30753 89
all 30754
imp 30755 89
imp 343 30756
all 30757
= 234 0
imp 30759 89
all 30760
imp 30761 89
= 287 241
imp 30763 89
all 30764
imp 30765 89
imp 30766 89
imp 30762 30767
imp 30768 89
imp 30769 89
all 30770
imp 30771 89
ind 343
spec 30770 0 2807
mp 295 30774 2807
intro 30775
mp 30772 30773 30776
= 234 705
imp 30778 89
all 30779
imp 30780 89
s 705
+ 30782 1
= 30783 241
imp 30784 89
all 30785
imp 30786 89
imp 30787 89
imp 30781 30788
imp 30789 89
imp 30790 89
all 30791
imp 30792 89
imp 248 30793
spec 339 5 2807
spec 30794 1 30795
mp 321 30796 2807
mp 337 2807 30797
intro 30798
gen 30799
mp 342 2807 30800
intro 30801
dne 30802
intro 30803
gen 30804
mp 30758 30777 30805
mp 344 30742 30806
intro 30807
+ 241 1
= 30809 168
imp 30810 89
all 30811
imp 30812 89
* 29138 29138
= 30532 30814
imp 30815 89
all 30816
imp 30817 89
imp 30818 89
imp 30813 30819
imp 30820 89
spec 335 193 2807
= 21879 5
imp 30823 89
all 30824
imp 30825 89
* 30531 30531
= 7 30827
imp 30828 89
all 30829
imp 30830 89
imp 30831 89
imp 30826 30832
imp 30833 89
= 8 254
imp 30835 89
all 30836
imp 30837 89
imp 30838 29517
imp 30826 30839
spec 214 29151 2807
spec 30840 6 30841
imp 30550 89
imp 30843 29976
spec 225 6 2807
spec 30844 29151 30845
mp 30751 30846 2807
mp 30813 30842 30847
mp 318 2807 2807
intro 30849
intro 30850
mp 320 2807 30851
intro 30852
dne 30853
mp 318 30848 30854
spec 309 193 2807
subst 30834 29151 6 30855 30856
mp 30821 30822 30857
intro 30858
mp 337 2807 30859
intro 30860
spec 335 1 2807
imp 121 949
imp 232 30863
= 928 17
imp 30865 89
all 30866
imp 30867 89
imp 108 932
imp 30868 30869
all 30870
spec 125 1093 2807
spec 30871 5 30872
spec 30864 6 30873
mp 314 30874 18249
mp 15634 30875 15644
mp 30746 2807 30876
mp 30750 30877 2807
intro 30878
mp 30753 30862 30879
intro 30880
mp 337 2807 30881
intro 30882
mp 30751 30861 30883
intro 30884
dne 30885
intro 30886
gen 30887
gen 30888
mp 340 30808 30889
intro 30890
spec 92 1093 2807
mp 306 2807 30892
spec 301 1 2807
mp 301 30893 30894
intro 30895
gen 30896
mp 310 30891 30897
intro 30898
s 1093
+ 1 1
+ 30900 30901
= 30902 29151
spec 299 30901 2807
+ 296 21716
= 30905 1
= 1 241
subst 30907 29151 29336 29573 29570
+ 29759 30901
+ 21926 21716
= 30910 1
+ 1093 30901
+ 51 30912
+ 51 22723
= 30914 287
= 22723 1
+ 1 1882
= 22853 8
spec 29765 1 29766
refl 30917
law 30920
subst 30918 1882 29334 30919 30921
spec 29364 1 29365
subst 30916 30917 29335 30922 30923
refl 30913
law 30925
subst 30915 30912 29335 30924 30926
+ 21926 1
= 30928 29204
spec 17469 1093 17470
spec 30929 30901 30930
subst 30911 30913 29336 30927 30931
+ 1 21716
= 30905 30933
= 296 1
= 1 21929
= 21929 1
+ 1093 0
s 30938
+ 233 0
s 30940
= 30941 193
add0 1093
law 30943
refl 30939
law 30945
subst 30942 30938 1093 30944 30946
addS 1093 0
law 30948
subst 30937 30939 30900 30947 30949
refl 29762
law 30951
subst 30936 29762 30900 30950 30952
subst 30935 29762 29759 29767 30953
refl 30902
law 30955
subst 30934 30900 29759 30954 30956
subst 30906 30909 29336 30932 30957
subst 30906 29336 29151 30908 30958
mp 30903 30904 30959
intro 30960
gen 30961
mp 302 30899 30962
intro 30963
= 21126 0
spec 284 0 2807
mp 30965 30966 21145
intro 30967
mp 286 2807 30968
= 16572 288
spec 290 0 2807
= 16572 1
subst 30972 51 288 30315 16576
mp 30970 30971 30973
intro 30974
mp 292 30969 30975
intro 30976
mp 295 30964 30977
intro 30978
spec 214 1 2807
spec 213 0 30980
mp 278 30981 2807
mp 97 30982 27457
intro 30983
gen 30984
mp 280 30979 30985
intro 30986
+ 21993 1
= 30988 233
imp 30989 89
all 30990
imp 30991 89
= 8 21993
imp 30993 89
all 30994
imp 30995 89
= 30193 5
imp 30997 89
all 30998
imp 30999 89
imp 31000 108
imp 30201 31001
spec 124 52 21740
spec 31002 1093 31003
= 1 52
spec 110 1 2807
spec 109 52 31006
= 1 21993
refl 52
law 31009
subst 31008 52 1 25973 31010
mp 31005 31007 31011
mp 30996 31004 31012
= 30193 227
imp 31014 89
all 31015
imp 31016 89
imp 949 31000
imp 31017 31018
= 30206 17
imp 31020 89
all 31021
imp 31022 89
imp 108 30210
imp 31023 31024
all 31025
spec 125 52 2807
spec 31026 1093 31027
spec 31019 1093 31028
imp 362 30197
imp 13319 31030
+ 503 1
= 31032 148
imp 31033 89
all 31034
imp 31035 89
imp 108 31036
imp 13924 31037
all 31038
spec 157 1 2807
spec 156 1 31040
spec 31039 51 31041
spec 31031 1 31042
mp 92 31043 15437
spec 21119 1 21120
mp 97 31045 27457
subst 191 0 1 2807 18161
mp 191 2807 31047
intro 31048
mp 21117 31046 31049
mp 362 31044 31050
mp 30992 31029 31051
= 1093 1093
= 233 1
imp 31054 949
spec 110 1093 2807
spec 31055 1093 31056
refl 1093
law 31058
mp 31053 31057 31059
mp 306 31052 31060
mp 30992 31013 31061
mp 273 2807 31062
intro 31063
= 1 1093
spec 109 1093 31006
= 1 281
refl 281
law 31068
subst 31067 281 0 21141 31069
subst 31065 0 1 30666 31070
mp 31065 31066 31071
mp 273 2807 31072
intro 31073
mp 192 31064 31074
intro 31075
dne 31076
gen 31077
mp 274 30987 31078
intro 31079
+ 18625 1
= 31081 22047
imp 31082 89
all 31083
imp 31084 89
= 18384 18
imp 31086 89
all 31087
imp 31088 89
imp 31089 20934
all 31090
spec 166 5 2807
spec 31091 1 31092
spec 164 51 31093
= 169 22047
imp 31095 89
all 31096
imp 31097 89
= 31081 168
imp 31099 89
all 31100
imp 31101 89
+ 18627 1
= 31103 239
imp 31104 89
all 31105
imp 31106 89
= 31103 5
imp 31108 89
all 31109
imp 31110 89
imp 1087 31111
imp 31107 31112
+ 19700 1
= 31114 17
imp 31115 89
all 31116
imp 31117 89
= 31114 5
imp 31119 89
all 31120
imp 31121 89
imp 108 31122
imp 31118 31123
all 31124
spec 125 22047 2807
spec 31125 6 31126
spec 31113 20522 31127
= 22047 6
imp 22052 31111
spec 110 22047 2807
spec 31130 6 31131
subst 8842 6 17465 22067 30604
subst 22052 17465 6 31133 22050
mp 31129 31132 31134
mp 31102 31128 31135
= 7 22047
imp 31137 89
all 31138
imp 31139 89
= 240 168
imp 31141 89
all 31142
imp 31143 89
imp 186 1087
imp 31144 31145
spec 8481 193 8484
spec 31146 20522 31147
mp 173 31148 2807
= 193 20522
imp 28388 186
spec 110 193 2807
spec 31151 20522 31152
subst 28391 20522 287 28390 28404
subst 28388 287 20522 31154 28406
mp 31150 31153 31155
mp 31140 31149 31156
mp 31098 31136 31157
mp 31085 31094 31158
intro 31159
gen 31160
gen 31161
mp 269 31080 31162
intro 31163
imp 1005 89
all 31165
imp 31166 89
= 706 241
imp 31168 89
all 31169
imp 31170 89
imp 31171 89
imp 31167 31172
imp 31173 89
imp 31174 121
imp 18590 31175
= 234 519
imp 31177 89
all 31178
imp 31179 89
= 962 241
imp 31181 89
all 31182
imp 31183 89
imp 31184 89
imp 31180 31185
imp 31186 89
imp 31187 108
imp 997 31188
all 31189
spec 252 17 2807
spec 31190 5 31191
spec 31176 1 31192
mp 232 2807 2807
intro 31194
intro 31195
mp 260 2807 31196
intro 31197
dne 31198
mp 232 31193 31199
mp 248 31200 2807
mp 108 24806 31201
= 228 127
imp 31203 89
all 31204
imp 31205 89
imp 31174 108
imp 31206 31207
spec 31190 1 31191
spec 31208 5 31209
mp 238 2807 2807
intro 31211
intro 31212
mp 247 2807 31213
intro 31214
dne 31215
mp 238 31210 31216
mp 261 31217 2807
mp 204 31202 31218
intro 31219
intro 31220
gen 31221
gen 31222
gen 31223
mp 266 31164 31224
intro 31225
= 30809 112
imp 31227 89
all 31228
imp 31229 89
= 706 254
imp 31231 89
all 31232
imp 31233 89
imp 30826 8478
imp 31234 31235
spec 18292 29151 18293
spec 31236 17 31237
mp 245 2807 2807
intro 31239
intro 31240
mp 247 2807 31241
intro 31242
dne 31243
mp 245 31238 31244
= 30809 227
imp 31246 89
all 31247
imp 31248 89
= 21879 927
imp 31250 89
all 31251
imp 31252 89
imp 932 30826
imp 31253 31254
= 18565 17
imp 31256 89
all 31257
imp 31258 89
imp 108 21887
imp 31259 31260
all 31261
spec 125 29151 2807
spec 31262 233 31263
spec 31255 17 31264
= 21879 148
imp 31266 89
all 31267
imp 31268 89
imp 186 31269
imp 883 31270
+ 28615 1
= 31272 18678
imp 31273 89
all 31274
imp 31275 89
imp 108 31276
imp 2299 31277
all 31278
+ 28459 1
= 31280 148
imp 31281 89
all 31282
imp 31283 89
imp 108 31284
imp 904 31285
all 31286
all 31287
spec 157 193 2807
spec 31288 5 31289
spec 31279 193 31290
spec 31271 5 31291
mp 219 31292 2807
mp 219 31293 2807
mp 31249 31265 31294
mp 232 31295 2807
mp 31230 31245 31296
mp 18288 18289 31297
intro 31298
mp 18256 18257 31299
intro 31300
intro 31301
gen 31302
gen 31303
gen 31304
mp 253 31226 31305
intro 31306
mp 186 2807 25277
intro 31308
dne 31309
intro 31310
gen 31311
gen 31312
mp 226 31307 31313
intro 31314
imp 20825 89
spec 209 5 27670
imp 449 441
spec 206 5 2807
spec 31318 1 31319
mp 200 31320 2807
mp 204 31317 31321
spec 30216 1 30217
subst 20825 1 5 2807 20839
mp 104 31323 31324
mp 108 2807 31325
intro 31326
mp 31316 31322 31327
intro 31328
gen 31329
gen 31330
mp 222 31315 31331
intro 31332
spec 16178 1 16179
mp 108 31334 2807
mp 187 31335 2807
mp 186 18222 31336
mp 204 31337 2807
mp 15599 15600 31338
intro 31339
dne 31340
intro 31341
intro 31342
gen 31343
gen 31344
mp 215 31333 31345
intro 31346
mp 192 30661 2807
spec 902 1 2807
= 18419 1
= 1 133
subst 31351 135 17 2807 22519
subst 20275 17 135 31352 20277
= 18419 128
+ 51 18347
+ 112 193
+ 127 6
= 1 31357
= 31357 1
+ 127 17465
= 31360 1
+ 51 18383
= 31362 287
spec 20119 1 20120
refl 18506
law 31365
subst 31363 113 18347 31364 31366
spec 19505 1 19511
subst 31361 18506 31355 31367 31368
= 31357 128
refl 31356
law 31371
subst 31370 193 287 28406 31372
subst 31359 18505 31355 31369 31373
subst 31358 31356 31355 31374 31372
+ 19638 5
= 31376 1
= 21006 19504
spec 17469 112 17470
spec 31378 1 31379
subst 31377 18506 31355 31367 31380
= 18419 13
refl 240
law 31383
subst 31382 239 18611 26869 31384
subst 31350 18612 31355 31381 31385
subst 31350 31355 31356 31375 31386
subst 31354 193 5 29137 31387
subst 31350 135 17 31353 31388
mp 351 31349 31389
intro 31390
mp 904 2807 31391
intro 31392
gen 31393
mp 196 31348 31394
intro 31395
dne 31396
mp 354 2807 31397
intro 31398
= 112 113
= 1 18630
refl 13979
law 31402
subst 31401 13979 17 18634 31403
subst 31400 0 1 30666 31404
subst 1006 25 5 2807 31405
mp 37 2807 31406
intro 31407
dne 31408
mp 354 2807 31409
intro 31410
mp 192 31399 31411
intro 31412
dne 31413
mp 354 2807 31414
intro 31415
gen 31416
mp 107 2807 31417
intro 31418
dne 31419
intro 31420
intro 31421
gen 31422
gen 31423
mp 211 31347 31424
intro 31425
= 8 168
imp 31427 89
all 31428
imp 31429 89
imp 223 31430
all 31431
imp 206 31432
all 31433
imp 97 89
imp 31435 278
all 31436
ind 206
mp 97 2807 27457
intro 31439
dne 31440
intro 31441
gen 31442
mp 31437 31438 31443
= 25 239
imp 31445 89
all 31446
imp 31447 89
spec 174 17 20251
imp 30047 518
spec 31450 1 2807
= 706 6
imp 31452 89
all 31453
imp 31454 89
imp 779 31455
spec 175 17 2807
spec 31456 1 31457
mp 121 31458 2807
subst 8478 193 5 29137 31459
mp 354 2807 31460
intro 31461
mp 449 31451 31462
mp 441 31449 31463
subst 30043 193 5 29137 31464
mp 31448 2807 31465
intro 31466
gen 31467
mp 196 31348 31468
intro 31469
dne 31470
mp 31430 2807 31471
intro 31472
spec 97 6 2807
subst 29976 0 1 30666 31474
mp 31430 2807 31475
intro 31476
mp 192 31473 31477
intro 31478
dne 31479
intro 31480
gen 31481
intro 31482
gen 31483
mp 31434 31444 31484
mp 207 31426 31485
intro 31486
= 193 0
imp 31488 89
= 6 193
imp 31490 89
all 31491
imp 31492 89
imp 31489 31493
imp 198 31494
all 31495
imp 18111 89
= 0 193
imp 31498 89
all 31499
imp 31500 89
imp 31497 31501
ind 198
mp 18111 2807 18161
intro 31504
dne 31505
intro 31506
mp 31502 31503 31507
= 193 193
spec 31491 1 2807
refl 193
law 31511
mp 31509 31510 31512
intro 31513
intro 31514
intro 31515
gen 31516
mp 31496 31508 31517
mp 199 31487 31518
intro 31519
spec 109 5 31006
subst 16261 5 1 2807 16263
mp 20825 31521 31522
mp 204 18223 31523
mp 15599 15600 31524
intro 31525
intro 31526
gen 31527
gen 31528
mp 190 31520 31529
intro 31530
nz 1
law 31532
+ 5 193
= 31534 22053
+ 1 6
= 31536 20342
= 6 0
imp 31537 31538
+ 1 168
= 31540 13
= 168 5
imp 31541 31542
all 31543
spec 46 193 2807
spec 31544 0 31545
spec 31539 5 31546
+ 17 6
= 31548 1
= 1 13979
refl 22053
law 31551
subst 31550 22053 5 22057 31552
subst 28368 5 22053 31553 2807
+ 17 17465
= 31555 1
spec 21916 1 21919
subst 31556 17467 28365 28375 31557
= 31548 25
refl 31534
law 31560
subst 31559 193 287 28406 31561
subst 31549 18492 28365 31558 31562
subst 31549 28365 7 28383 31563
subst 31549 7 22053 31554 31564
mp 31535 31547 31565
mp 31488 31533 31566
mp 89 2807 31567
intro 31568
gen 31569
mp 179 2807 31570
intro 31571
dne 31572
intro 31573
gen 31574
mp 182 31531 31575
intro 31576
spec 31142 1 2807
= 23277 193
subst 16261 5 25 18314 16263
+ 51 42
= 1 345
= 345 1
+ 42 51
+ 12421 51
= 31585 1
+ 1 18609
spec 18493 17 18495
+ 1 18625
+ 5 18627
= 31590 8
refl 31589
law 31592
subst 31591 18625 18609 18626 31593
+ 12421 1
= 31595 18363
spec 22 17 18528
spec 31596 51 31597
subst 31586 31589 31587 31594 31598
subst 31586 31587 31581 31588 31599
s 42
= 1 31585
+ 42 0
s 31603
+ 12421 0
s 31605
= 31606 193
add0 42
law 31608
refl 31604
law 31610
subst 31607 31603 42 31609 31611
addS 42 0
law 31613
subst 31586 31604 31601 31612 31614
refl 31584
law 31616
subst 31602 31584 31601 31615 31617
= 345 193
refl 30720
law 31620
subst 31619 25 42 18350 31621
subst 31583 31601 31584 31618 31622
subst 31583 31584 31581 31600 31623
subst 31582 30720 31581 31624 31621
+ 18611 5
= 31626 1
+ 51 135
= 31628 287
refl 21915
law 31630
subst 31629 25 42 18350 31631
spec 18613 1 18614
subst 31627 21915 31581 31632 31633
= 23277 13
refl 169
law 31636
subst 31635 168 18609 18644 31637
subst 30725 21081 31581 31634 31638
subst 30725 31581 30720 31625 31639
subst 31579 25 5 31580 31640
mp 170 31578 31641
intro 31642
mp 31144 2807 31643
intro 31644
gen 31645
mp 107 2807 31646
intro 31647
dne 31648
intro 31649
gen 31650
gen 31651
mp 176 31577 31652
intro 31653
spec 130 1 2807
+ 113 5
= 31656 18
= 18384 113
= 18383 112
imp 31658 31659
= 3407 8
= 3406 5
imp 31661 31662
all 31663
spec 40 113 2807
spec 31664 17 31665
spec 31660 5 31666
+ 18383 17
= 31668 1
+ 1 12421
+ 133 5
= 1 31671
= 31671 1
+ 1489 5
= 31674 1
+ 5 18347
spec 32 112 26148
+ 17 18383
= 31678 25
refl 18363
law 31680
subst 31679 113 18347 31364 31681
+ 1489 1
= 31683 22572
spec 21345 112 21346
spec 31684 1 31685
subst 31675 18363 31676 31682 31686
subst 31675 31676 31670 31677 31687
= 31671 13
refl 159
law 31690
subst 31689 135 12421 22561 31691
subst 31673 31595 31670 31688 31692
subst 31672 159 31670 31693 31691
+ 18347 5
+ 2952 17
= 31696 1
+ 1 135
+ 5 133
= 31699 8
refl 31698
law 31701
subst 31700 135 12421 22561 31702
+ 2952 1
= 31704 18366
spec 22 112 18528
spec 31705 5 31706
subst 31697 31698 31670 31703 31707
= 31668 42
refl 31656
law 31710
subst 31709 113 18347 31364 31711
subst 31669 31695 31670 31708 31712
subst 31669 31670 159 31694 31713
subst 31669 159 18 2807 31714
mp 31657 31667 31715
mp 114 31655 31716
intro 31717
mp 132 2807 31718
intro 31719
gen 31720
mp 162 2807 31721
intro 31722
dne 31723
intro 31724
gen 31725
gen 31726
gen 31727
mp 167 31654 31728
intro 31729
* 519 112
+ 31731 1
= 31732 146
imp 31733 89
all 31734
imp 31735 89
* 659 127
+ 31737 1
= 31738 31731
imp 31739 89
all 31740
imp 31741 89
+ 26504 18679
+ 31731 31743
= 31744 146
spec 31740 31743 2807
+ 26528 64
+ 31737 31747
= 31748 19106
= 1 3290
refl 622
law 31751
subst 31750 622 127 2807 31752
subst 2726 127 622 31753 22248
* 3290 5
+ 26528 31755
+ 31737 31756
* 3290 1
= 31757 31758
= 1 18383
refl 113
law 31761
subst 31760 113 17 2807 31762
subst 20275 17 113 31763 20277
= 31757 1
+ 26504 26631
+ 19189 31766
+ 64 31767
* 622 113
* 3290 18383
= 1 31770
= 31770 1
* 3164 18347
* 11641 2952
= 31774 1
+ 64 26504
+ 19189 26631
+ 31776 31777
+ 26527 26528
* 127 659
+ 25778 31780
+ 31779 31781
= 31782 1
+ 26504 31777
+ 64 31784
+ 26528 31781
+ 26527 31786
= 31787 26545
+ 26528 25805
+ 25778 27819
= 31789 31790
spec 28809 19189 28810
spec 31791 26631 31792
refl 31785
law 31794
subst 31788 31784 31767 31793 31795
+ 31779 1
+ 26527 27819
= 31797 31798
spec 26651 26504 26652
spec 31799 31777 31800
subst 31783 31785 31768 31796 31801
* 5 18347
* 519 18347
+ 31803 31804
* 17 2952
* 659 2952
+ 31806 31807
= 31808 1
+ 31776 31804
+ 31779 31807
= 31811 31797
= 31807 1
+ 26072 31731
+ 26349 31737
= 31815 1
+ 19189 31731
+ 25778 31737
= 31818 25805
spec 26356 112 26357
refl 31817
law 31821
subst 31819 31731 26631 31820 31822
+ 1 31737
= 31815 31824
refl 31814
law 31826
subst 31825 26072 19189 26358 31827
subst 31816 31817 31777 31823 31828
* 659 8
+ 26349 26355
= 31830 31831
* 666 8
* 666 5
+ 31834 28953
= 31833 31835
all 31836
spec 74 519 2807
spec 31837 1 31838
spec 31832 112 31839
subst 31813 31814 31777 31829 31840
refl 31810
law 31842
subst 31812 31804 31777 31841 31843
+ 1 31807
= 31808 31845
= 31806 1
+ 59 26504
+ 69 26528
= 31849 28648
refl 31848
law 31851
subst 31850 59 64 27875 31852
spec 22006 1 22007
spec 72 112 31854
subst 31847 31848 31776 31853 31855
refl 31805
law 31857
subst 31846 31803 31776 31856 31858
subst 31809 31810 31778 31844 31859
* 11641 1
+ 70 26355
= 31861 31862
* 135 1
+ 418 59
= 31864 31865
all 31866
spec 80 5 2807
spec 31867 519 31868
spec 31863 18347 31869
subst 31775 31805 31778 31860 31870
subst 31775 31778 31768 31802 31871
* 3164 113
* 11641 18383
= 31874 31861
refl 31873
law 31876
subst 31875 113 18347 31364 31877
* 1 18383
= 31770 31879
spec 26019 5 26020
refl 31769
law 31882
subst 31880 622 3164 31881 31883
subst 31772 31873 31773 31878 31884
subst 31772 31773 31768 31872 31885
subst 31771 31769 31768 31886 31883
+ 19189 26504
+ 64 31888
+ 26631 31889
+ 25778 26528
+ 26527 31891
+ 31780 31892
= 31893 1
+ 26631 31888
+ 64 31895
+ 31780 31891
+ 26527 31897
= 31898 26545
= 31897 1
+ 26631 26504
+ 19189 31901
+ 31780 26528
+ 25778 31903
= 31904 25805
+ 31780 1
+ 1 31780
= 31906 31907
spec 15 26631 2807
spec 31908 26504 31909
refl 31902
law 31911
subst 31905 31901 31766 31910 31912
+ 31780 25805
+ 25778 31906
= 31914 31915
* 519 666
+ 31917 8
+ 31917 1
+ 5 31919
= 31918 31920
all 31921
spec 34 26631 2807
spec 31922 19189 31923
spec 31916 26504 31924
subst 31900 31902 31767 31913 31925
refl 31896
law 31927
subst 31899 31895 31767 31926 31928
+ 31780 26545
+ 26527 31906
= 31930 31931
spec 31922 64 31923
spec 31932 31888 31933
subst 31894 31896 31768 31929 31934
* 622 1
+ 26504 31936
+ 26631 31937
+ 31780 31756
= 31939 31906
= 31756 1
+ 64 19189
+ 26504 31942
+ 26527 25778
+ 26528 31944
= 31945 1
+ 26504 19189
+ 64 31947
+ 26528 25778
+ 26527 31949
= 31950 26545
spec 28649 19189 28650
refl 31948
law 31953
subst 31951 31947 31888 31952 31954
+ 26528 26545
= 31956 31798
spec 28809 64 28810
spec 31957 19189 31958
subst 31946 31948 31889 31955 31959
= 31756 27819
= 31755 1
* 3164 1
* 11641 5
= 31964 1
+ 59 26072
+ 69 26349
= 31967 1
+ 64 26072
+ 26527 26349
= 31970 26545
refl 31969
law 31972
subst 31971 26072 19189 26358 31973
= 31967 26362
refl 31966
law 31976
subst 31975 59 64 27875 31977
subst 31968 31969 31942 31974 31978
spec 31863 1 31869
subst 31965 31966 31942 31979 31980
= 31755 64
refl 31936
law 31983
subst 31982 622 3164 31881 31984
subst 31962 31963 31942 31981 31985
refl 31937
law 31987
subst 31961 31936 31942 31986 31988
subst 31941 31943 31889 31960 31989
refl 31938
law 31991
subst 31940 31937 31889 31990 31992
+ 1 31756
= 31757 31994
+ 31731 31937
refl 31996
law 31997
subst 31995 31731 26631 31820 31998
subst 31765 31938 31890 31993 31999
subst 31765 31890 31768 31935 32000
subst 31765 31768 31769 31887 32001
subst 31759 113 17 31764 32002
subst 31749 622 127 31754 32003
mp 31745 31746 32004
intro 32005
mp 31742 2807 32006
intro 32007
gen 32008
mp 116 2807 32009
intro 32010
dne 32011
mp 31736 2807 32012
intro 32013
gen 32014
mp 131 2807 32015
intro 32016
dne 32017
intro 32018
intro 32019
gen 32020
gen 32021
gen 32022
gen 32023
mp 158 31730 32024
intro 32025
+ 19052 1
= 32027 133
imp 32028 89
all 32029
imp 32030 89
+ 23263 1
= 32032 19052
imp 32033 89
all 32034
imp 32035 89
+ 19052 8
= 32037 133
spec 32034 8 2807
+ 23263 18
= 32040 18347
= 32040 3291
= 32040 1
+ 5 8417
+ 1 32044
+ 622 113
+ 3290 18383
= 1 32047
= 32047 1
+ 3164 18347
+ 11641 2952
= 32051 1
+ 1 8417
+ 5 32053
spec 32 8417 26148
+ 519 18347
+ 5 32056
+ 659 2952
+ 17 32058
= 32059 25
= 32058 1
+ 1 19052
+ 5 23263
= 32063 8
spec 26019 112 26020
refl 32062
law 32066
subst 32064 19052 8417 32065 32067
+ 666 8
+ 5 2815
= 32069 32070
all 32071
spec 34 519 2807
spec 32072 1 32073
spec 18887 112 32074
subst 32061 32062 32053 32068 32075
refl 32057
law 32077
subst 32060 32056 32053 32076 32078
+ 11641 1
+ 17 2665
= 32080 32081
spec 21345 519 21346
spec 32082 18347 32083
subst 32052 32057 32054 32079 32084
subst 32052 32054 32045 32055 32085
+ 3164 113
+ 11641 18383
= 32088 32080
refl 32087
law 32090
subst 32089 113 18347 31364 32091
+ 1 18383
= 32047 32093
refl 32046
law 32095
subst 32094 622 3164 31881 32096
subst 32049 32087 32050 32092 32097
subst 32049 32050 32045 32086 32098
subst 32048 32046 32045 32099 32096
+ 8417 13
+ 12407 1011
= 32102 1
+ 1 3164
+ 112 32104
+ 5 11641
+ 127 32106
= 32107 1
+ 112 3164
+ 1 32109
+ 127 11641
+ 5 32111
= 32112 8
spec 22573 519 22574
refl 32110
law 32115
subst 32113 32109 32044 32114 32116
spec 18367 3164 26292
subst 32108 32110 32045 32117 32118
+ 519 13
+ 112 32120
+ 659 1011
+ 127 32122
= 32123 128
= 32122 1
+ 1 622
+ 5 3290
= 32127 8
refl 32126
law 32129
subst 32128 622 3164 31881 32130
spec 18887 5 32074
subst 32125 32126 32104 32131 32132
refl 32121
law 32134
subst 32124 32120 32104 32133 32135
+ 12407 1
+ 127 2665
= 32137 32138
spec 19747 519 19748
spec 32139 13 32140
subst 32103 32121 32105 32136 32141
subst 32103 32105 32045 32119 32142
+ 8417 8
+ 12407 18
= 32145 32137
refl 32144
law 32147
subst 32146 8 13 26094 32148
+ 1 18
= 32040 32150
refl 32037
law 32152
subst 32151 19052 8417 32065 32153
subst 32043 32144 32101 32149 32154
subst 32043 32101 32045 32143 32155
subst 32043 32045 32046 32100 32156
subst 32042 113 17 31764 32157
subst 32041 622 127 31754 32158
mp 32038 32039 32159
intro 32160
mp 32036 2807 32161
intro 32162
gen 32163
mp 116 2807 32164
intro 32165
dne 32166
mp 32031 2807 32167
intro 32168
gen 32169
mp 131 2807 32170
intro 32171
dne 32172
intro 32173
intro 32174
gen 32175
gen 32176
gen 32177
gen 32178
mp 145 32026 32179
intro 32180
= 18365 17
spec 21429 8 2807
+ 519 18
= 32184 1
= 32184 13
= 1 3406
subst 32187 18383 112 2807 23664
subst 20267 112 18383 32188 20269
+ 1 2952
+ 3406 5
= 1 32191
= 32191 1
+ 23840 5
= 32194 1
+ 5 18969
spec 32 127 26148
+ 17 622
= 32198 25
spec 18913 1 18914
refl 18366
law 32201
subst 32199 128 18969 32200 32202
+ 23840 1
+ 17 1252
= 32204 32205
spec 21345 127 21346
spec 32206 1 32207
subst 32195 18366 32196 32203 32208
subst 32195 32196 32190 32197 32209
= 32191 13
spec 18913 5 18914
refl 18384
law 32213
subst 32211 18383 2952 32212 32214
subst 32193 31704 32190 32210 32215
subst 32192 18384 32190 32216 32214
+ 127 13
+ 519 1011
= 32219 1
+ 5 3406
= 32221 8
refl 32093
law 32223
subst 32222 18383 2952 32212 32224
spec 18888 1 18889
spec 19508 5 32226
subst 32220 32093 32190 32225 32227
= 32184 1252
refl 18365
law 32230
subst 32229 8 13 26094 32231
subst 32185 32218 32190 32228 32232
subst 32185 32190 18384 32217 32233
subst 32186 18383 112 32189 32234
subst 32185 113 17 31764 32235
mp 32182 32183 32236
intro 32237
mp 21431 2807 32238
intro 32239
gen 32240
mp 116 2807 32241
intro 32242
dne 32243
mp 20934 2807 32244
intro 32245
gen 32246
mp 116 2807 32247
intro 32248
dne 32249
intro 32250
intro 32251
gen 32252
gen 32253
gen 32254
mp 126 32181 32255
intro 32256
= 22053 1
spec 106 0 2807
= 13979 1
subst 32260 5 1 2807 22057
mp 32258 32259 32261
intro 32262
intro 32263
gen 32264
gen 32265
mp 111 32257 32266
intro 32267
= 20522 193
spec 100 51 2807
subst 1500 193 287 28406 31512
subst 28392 287 193 32271 28390
mp 32269 32270 32272
intro 32273
gen 32274
mp 103 32268 32275
intro 32276
spec 95 1 2807
spec 3 1 2807
mp 3 32278 32279
intro 32280
gen 32281
mp 98 32277 32282
intro 32283
= 20342 1
spec 90 0 2807
mp 32285 32286 28396
intro 32287
gen 32288
mp 93 32284 32289
intro 32290
* 69 193
* 5 193
* 17 32293
= 32292 32294
imp 84 32295
all 32296
* 59 0
* 5 20352
= 32298 32299
ind 84
* 69 0
= 32302 1
* 5 0
* 17 0
= 32305 70
= 1 32304
mul0 1
law 32308
refl 20352
law 32310
subst 32307 20352 0 32309 32311
refl 32304
law 32313
subst 32306 0 20352 32312 32314
= 1 32305
mul0 5
law 32317
subst 32316 32304 0 32318 32314
subst 21116 32304 32299 32315 32319
mul0 59
law 32321
subst 32303 0 32299 32320 32322
mp 32300 32301 32323
* 503 6
= 32325 1
+ 82 69
* 503 5
+ 32328 503
= 32329 1
+ 83 69
+ 29060 503
= 32332 1
+ 59 5
* 17 32334
+ 69 17
* 112 32336
= 32337 418
* 17 6
= 1 32339
mulS 5 1
law 32341
refl 32293
law 32343
subst 32340 32293 32334 32342 32344
refl 32335
law 32346
subst 32338 32334 32293 32345 32347
= 1 32337
* 112 392
+ 29060 418
= 32350 32351
spec 18682 59 18683
spec 32352 5 32353
subst 32349 32335 32331 32354 32347
subst 32333 32335 32294 32348 32355
= 32329 28174
refl 32327
law 32358
subst 32357 82 83 2807 32359
subst 32330 32331 32294 32356 32360
mulS 69 1
law 32362
subst 32326 32327 32294 32361 32363
intro 32364
gen 32365
mp 32297 32324 32366
gen 32367
gen 32368
mp 87 32291 32369
intro 32370
* 1074 5
= 32372 1
* 1 18
* 5 1074
= 32375 1
+ 27787 64
+ 26504 26527
= 32378 1
+ 70 64
+ 148 26527
= 32381 30343
spec 66 1 2807
spec 65 5 32383
refl 32380
law 32385
subst 32382 64 59 32384 32386
+ 1 26527
= 32378 32388
spec 65 17 32383
refl 32377
law 32391
subst 32389 27787 70 32390 32392
subst 32379 32380 77 32387 32393
* 5 113
+ 26504 59
= 32395 32396
spec 73 17 25965
spec 32397 5 32398
subst 32376 32377 77 32394 32399
* 1074 1
* 1 1074
= 32401 32402
spec 66 18 2807
spec 32403 1 32404
subst 32373 32374 77 32400 32405
gen 32406
gen 32407
gen 32408
mp 81 32371 32409
intro 32410
* 17 31534
* 17 193
+ 69 32413
= 32412 32414
imp 72 32415
all 32416
* 5 20342
+ 59 32304
= 32418 32419
ind 72
* 17 22053
= 32422 1
= 69 1
+ 59 0
+ 69 0
= 32426 392
refl 32425
law 32428
subst 32427 0 32304 32319 32429
= 1 32426
add0 59
law 32432
subst 32431 32425 59 32433 32429
subst 32424 32425 32419 32430 32434
= 32422 70
refl 32418
law 32437
subst 32436 20342 1 28396 32438
subst 32423 59 32419 32435 32439
mp 32420 32421 32440
* 112 31548
= 32442 1
* 17 9
* 112 18417
= 32445 1
+ 68 17
* 112 18
+ 32448 112
= 32449 1
+ 71 17
+ 503 148
+ 32452 112
= 32453 1
+ 70 17
+ 69 32455
+ 148 112
+ 503 32457
= 32458 31032
* 112 6
= 1 32460
mulS 17 1
law 32462
refl 32413
law 32464
subst 32461 32413 32455 32463 32465
refl 32456
law 32467
subst 32459 32455 32413 32466 32468
+ 32452 1
+ 503 30343
= 32470 32471
+ 26499 5
+ 32473 1
+ 26499 8
= 32474 32475
all 32476
spec 23 69 2807
spec 32477 70 32478
spec 32472 17 32479
subst 32454 32456 32414 32469 32480
= 32449 18347
refl 32447
law 32483
subst 32482 68 71 2807 32484
subst 32450 32451 32414 32481 32485
mulS 17 8
law 32487
subst 32446 32447 32414 32486 32488
= 32442 418
addS 5 1
law 32491
refl 32412
law 32493
subst 32490 31534 9 32492 32494
subst 32443 32444 32414 32489 32495
intro 32496
gen 32497
mp 32417 32441 32498
gen 32499
gen 32500
mp 75 32411 32501
intro 32502
= 32293 29889
imp 65 32504
all 32505
= 20352 48
ind 65
= 32304 1
* 0 5
= 1 32510
spec 49 1 2807
refl 48
law 32513
subst 32511 48 0 32512 32514
subst 32509 0 48 32515 32309
mp 32507 32508 32516
= 32339 1
= 32336 1
+ 64 5
= 1 1394
spec 62 1 2807
spec 61 5 32522
refl 29889
law 32524
subst 32521 29889 32520 32523 32525
= 32336 42
refl 32334
law 32528
subst 32527 59 64 2807 32529
subst 32519 32520 29889 32526 32530
subst 32518 32334 29889 32531 32342
intro 32532
gen 32533
mp 32506 32517 32534
gen 32535
mp 67 32503 32536
intro 32537
* 6 193
+ 32293 193
= 32539 32540
imp 61 32541
all 32542
+ 20352 0
= 30482 32544
ind 61
= 30486 1
+ 32304 0
= 1 32548
add0 20352
law 32550
refl 32544
law 32552
subst 32549 32544 20352 32551 32553
subst 21116 20352 32544 32554 32312
subst 32547 0 32544 32555 30490
mp 32545 32546 32556
* 168 6
= 32558 1
+ 28613 168
= 32560 1
+ 60 6
+ 69 5
+ 32563 168
= 32564 1
+ 60 5
s 32566
+ 32563 17
s 32568
= 32569 1
+ 32334 1
s 32571
+ 32336 5
s 32573
= 32574 1
+ 32334 193
+ 32336 6
= 32577 31536
refl 32576
law 32579
subst 32578 32334 32293 32345 32580
= 1 32577
addS 32334 1
law 32583
subst 32582 32576 32572 32584 32580
subst 32575 32576 32540 32581 32585
= 32569 193
+ 32563 1
+ 392 5
= 32588 32589
+ 592 1
+ 31032 5
= 32591 32592
all 32593
spec 29 59 2807
spec 32594 1 32595
spec 32590 5 32596
refl 32567
law 32598
subst 32587 32566 32571 32597 32599
subst 32570 32572 32540 32586 32600
addS 60 5
law 32602
subst 32565 32567 32540 32601 32603
= 32560 31540
subst 32605 58 60 2807 30611
subst 32561 32562 32540 32604 32606
mulS 6 1
law 32608
subst 32559 30609 32540 32607 32609
intro 32610
gen 32611
mp 32543 32557 32612
gen 32613
mp 63 32538 32614
intro 32615
* 51 193
= 32617 193
imp 56 32618
all 32619
* 51 0
= 32621 0
ind 56
mul0 51
law 32624
mp 32622 32623 32625
* 51 6
= 32627 1
+ 55 51
+ 18716 51
= 32630 1
+ 55 0
s 32632
+ 18716 0
s 32634
= 32635 1
s 55
s 18716
= 32638 193
refl 32637
law 32640
subst 32639 55 1 2807 32641
= 32635 193
add0 55
law 32644
refl 32633
law 32646
subst 32643 32632 55 32645 32647
subst 32636 32637 193 32642 32648
addS 55 0
law 32650
subst 32631 32633 193 32649 32651
mulS 51 1
law 32653
subst 32628 32629 193 32652 32654
intro 32655
gen 32656
mp 32620 32626 32657
mp 57 32616 32658
intro 32659
= 21993 1
+ 20352 1
+ 32304 5
= 32663 1
= 32663 13
refl 32662
law 32666
subst 32665 20352 0 32309 32667
subst 32664 2 1 32279 32668
mulS 1 0
law 32670
subst 32661 32662 1 32669 32671
gen 32672
mp 54 32660 32673
intro 32674
* 0 193
= 32676 0
imp 49 32677
all 32678
= 281 0
ind 49
mp 32680 32681 21141
* 0 6
= 32683 1
+ 48 0
+ 32510 0
= 32686 1
add0 48
law 32688
subst 32687 48 0 2807 32689
mulS 0 1
law 32691
subst 32684 32685 0 32690 32692
intro 32693
gen 32694
mp 32679 32682 32695
mp 50 32675 32696
intro 32697
= 113 25
imp 32699 2706
= 128 8
imp 32701 2705
all 32702
spec 40 17 2807
spec 32703 5 32704
spec 32700 1 32705
= 135 1
= 12421 1
spec 14 5 28389
subst 32708 13 8 32709 2807
subst 32707 42 8 32710 18350
mp 36 32706 32711
intro 32712
gen 32713
gen 32714
gen 32715
mp 47 32698 32716
intro 32717
+ 17 193
= 32719 31534
imp 32720 37
imp 38 32721
all 32722
= 22053 20342
imp 32724 104
ind 38
subst 32260 20342 1 28396 2807
subst 1526 22053 1 32727 31553
intro 32728
mp 32725 32726 32729
= 30720 9
inj 25 8
law 32732
+ 112 6
= 32734 1
subst 32735 31534 9 32492 2807
= 1 32734
addS 17 1
law 32738
refl 32719
law 32740
subst 32737 32719 30720 32739 32741
subst 31583 32719 9 32736 32742
mp 32731 32733 32743
mp 36 2807 32744
intro 32745
intro 32746
gen 32747
mp 32723 32730 32748
gen 32749
gen 32750
mp 41 32718 32751
intro 32752
+ 112 18
= 32754 1
+ 1074 5
= 32756 1
+ 1011 1
spec 21343 1 21347
= 32756 13
refl 19
law 32761
subst 32760 18 1011 21186 32762
subst 32757 32758 31 32759 32763
= 1 32756
= 1075 20855
spec 18386 5 18387
spec 32766 1 32767
subst 32765 19 20 32768 32762
subst 32755 19 31 32764 32769
gen 32770
gen 32771
gen 32772
mp 35 32753 32773
intro 32774
+ 17 13
+ 135 17
= 1 32777
spec 18386 1 18387
spec 21344 5 32779
refl 26
law 32781
subst 32778 26 32776 32780 32782
= 32754 113
refl 20
law 32785
subst 32784 8 13 26094 32786
subst 32755 32776 26 32783 32787
subst 32757 20 26 32788 32768
gen 32789
gen 32790
gen 32791
mp 30 32775 32792
intro 32793
+ 18 193
+ 17 31534
= 32795 32796
imp 21 32797
all 32798
+ 8 0
+ 5 20342
= 32800 32801
ind 21
+ 18 0
= 32804 1
= 18 25
= 1 22053
refl 20342
law 32808
subst 32807 20342 1 28396 32809
refl 8
law 32811
subst 32806 1 20342 32810 32812
add0 8
law 32814
subst 32805 8 32801 32813 32815
mp 32802 32803 32816
+ 1074 6
= 32818 1
s 19
s 32756
= 32821 1
s 20
s 32754
= 32824 1
+ 17 9
+ 112 18417
= 32827 113
= 1 31548
subst 32829 31534 9 32492 31561
refl 32826
law 32831
subst 32828 9 31534 32830 32832
= 1 32827
addS 17 8
law 32835
subst 32834 32826 32823 32836 32832
subst 32825 32826 32796 32833 32837
= 32821 193
refl 32820
law 32840
subst 32839 19 20 2807 32841
subst 32822 32823 32796 32838 32842
addS 18 1
law 32844
subst 32819 32820 32796 32843 32845
intro 32846
gen 32847
mp 32799 32817 32848
gen 32849
gen 32850
mp 24 32794 32851
intro 32852
= 31534 28360
imp 14 32854
all 32855
= 20342 2
ind 14
+ 0 5
= 1 32859
refl 2
law 32861
subst 32860 2 1 32279 32862
subst 32258 1 2 32863 28396
mp 32857 32858 32864
= 18417 1
s 13
= 1 28363
spec 11 1 2807
spec 10 5 32869
subst 32868 28360 32867 32870 28408
= 18417 193
refl 9
law 32873
subst 32872 8 13 2807 32874
subst 32866 32867 28360 32871 32875
subst 31549 9 28360 32876 32492
intro 32877
gen 32878
mp 32856 32865 32879
gen 32880
mp 16 32853 32881
intro 32882
+ 6 193
s 31534
= 32884 32885
imp 10 32886
all 32887
+ 193 0
= 32889 28393
ind 10
+ 6 0
= 32892 1
subst 31490 1 20342 32810 31512
add0 193
law 32895
subst 32893 193 28393 32894 32896
mp 32890 32891 32897
+ 168 6
= 32899 1
s 7
s 28366
= 32902 1
s 9
s 18417
= 32905 193
refl 32904
law 32907
subst 32906 9 31534 32830 32908
= 32902 193
refl 32901
law 32911
subst 32910 7 9 2807 32912
subst 32903 32904 32885 32909 32913
addS 6 1
law 32915
subst 32900 32901 32885 32914 32916
intro 32917
gen 32918
mp 32888 32898 32919
gen 32920
mp 12 32883 32921
intro 32922
+ 0 193
= 32924 193
imp 3 32925
all 32926
= 21134 0
ind 3
mp 32928 32929 21136
+ 0 6
= 32931 1
s 2
s 32859
= 32934 193
refl 32933
law 32936
subst 32935 2 1 2807 32937
addS 0 1
law 32939
subst 32932 32933 193 32938 32940
intro 32941
gen 32942
mp 32927 32930 32943
mp 4 32923 32944"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 4 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 1 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
