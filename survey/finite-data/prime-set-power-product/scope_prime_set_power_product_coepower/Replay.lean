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
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
* 83 6
s 626
= 85 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 83
= 14 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 6 33
s 641
+ 642 2
s 24
* 644 0
s 645
= 643 646
imp 647 10
all 648
imp 649 10
* 2 646
+ 651 641
= 4 652
imp 653 10
all 654
imp 655 10
imp 656 10
imp 650 657
imp 658 10
imp 64 659
imp 30 660
all 661
all 662
imp 23 10
imp 663 664
imp 665 10
imp 666 10
imp 640 667
imp 668 10
imp 669 10
all 670
imp 671 10
imp 672 10
all 673
imp 674 10
imp 675 10
all 676
imp 677 10
all 678
all 679
+ 26 2
= 681 83
imp 682 10
all 683
imp 684 10
= 0 82
imp 685 686
= 4 82
imp 688 686
= 25 151
imp 690 10
all 691
imp 692 10
* 6 218
s 694
+ 695 2
= 696 646
imp 697 10
all 698
imp 699 10
+ 651 694
= 4 701
imp 702 10
all 703
imp 704 10
imp 705 10
imp 700 706
imp 707 10
imp 64 708
imp 693 709
all 710
all 711
s 33
* 713 6
s 714
= 3 715
imp 716 10
all 717
imp 718 10
* 2 715
+ 720 0
= 14 721
imp 722 10
all 723
imp 724 10
imp 725 10
imp 719 726
imp 727 10
imp 728 10
imp 712 729
imp 730 10
imp 731 10
imp 640 732
imp 733 10
imp 734 10
all 735
imp 736 10
imp 737 10
all 738
imp 739 10
* 2 0
= 741 107
imp 742 10
imp 740 743
imp 744 10
imp 745 10
all 746
imp 747 10
= 85 26
imp 749 10
all 750
imp 751 10
imp 688 10
* 26 2
= 754 0
imp 755 10
all 756
imp 757 10
imp 758 10
imp 753 759
imp 752 760
imp 761 10
imp 748 762
imp 763 10
imp 764 10
imp 689 765
imp 766 10
imp 767 10
imp 687 768
imp 769 10
imp 685 183
imp 688 183
= 25 33
imp 773 10
all 774
imp 775 10
imp 776 709
all 777
all 778
* 216 6
s 780
= 3 781
imp 782 10
all 783
imp 784 10
* 2 781
+ 786 0
= 14 787
imp 788 10
all 789
imp 790 10
imp 791 10
imp 785 792
imp 793 10
imp 794 10
imp 779 795
imp 796 10
imp 797 10
imp 640 798
imp 799 10
imp 800 10
all 801
imp 802 10
imp 803 10
all 804
imp 805 10
* 2 6
= 807 107
imp 808 10
imp 806 809
imp 810 10
imp 811 10
all 812
imp 813 10
= 754 6
imp 815 10
all 816
imp 817 10
imp 818 10
imp 753 819
imp 752 820
imp 821 10
imp 814 822
imp 823 10
imp 824 10
imp 772 825
imp 826 10
imp 827 10
imp 771 828
imp 829 10
= 0 6
imp 830 831
imp 770 832
all 833
all 834
all 835
all 836
all 837
all 838
= 208 4
imp 840 10
all 841
imp 842 10
= 374 107
imp 844 10
all 845
imp 846 10
imp 847 10
imp 194 848
imp 401 849
all 850
imp 851 10
imp 843 852
imp 853 10
imp 854 10
imp 476 855
imp 856 10
= 374 4
imp 858 10
all 859
imp 860 10
imp 861 10
imp 485 862
imp 401 863
all 864
imp 865 10
imp 378 866
imp 867 10
imp 868 10
imp 401 869
imp 870 10
= 196 4
imp 872 10
imp 194 873
imp 874 10
imp 875 10
all 876
imp 877 10
imp 190 878
imp 879 10
imp 185 880
imp 881 10
+ 14 2
= 883 6
imp 884 10
all 885
imp 886 10
imp 882 887
imp 871 888
imp 857 889
all 890
all 891
all 892
all 893
+ 5 2
= 895 0
imp 896 10
all 897
imp 898 10
* 5 26
s 900
= 25 901
imp 902 10
all 903
imp 904 10
* 2 901
+ 906 14
= 33 907
imp 908 10
all 909
imp 910 10
imp 911 10
imp 905 912
imp 913 10
+ 348 2
= 915 40
imp 916 10
all 917
imp 918 10
= 32 534
imp 920 10
all 921
imp 922 10
+ 539 6
= 158 924
imp 925 10
all 926
imp 927 10
imp 928 10
imp 923 929
imp 930 10
imp 931 887
imp 167 932
imp 919 933
all 934
all 935
all 936
imp 937 887
imp 344 938
imp 914 939
imp 317 940
imp 899 941
all 942
all 943
all 944
all 945
all 946
all 947
all 948
imp 949 10
imp 894 950
imp 951 10
imp 952 10
imp 839 953
imp 954 10
imp 955 10
imp 680 956
imp 957 10
imp 958 10
imp 625 959
imp 960 10
imp 961 10
imp 614 962
imp 963 10
imp 964 10
imp 525 965
imp 966 10
imp 967 10
imp 507 968
imp 969 10
imp 970 10
imp 472 971
imp 972 10
imp 973 10
imp 435 974
imp 975 10
imp 976 10
imp 416 977
imp 978 10
imp 979 10
imp 391 980
imp 981 10
imp 982 10
imp 283 983
imp 984 10
imp 985 10
imp 81 986
imp 987 10"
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
* 51 5
s 1952
= 846 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 51
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
= 184 0
imp 1967 89
all 1968
imp 1969 89
* 5 394
s 1971
+ 1972 1
s 183
* 1974 127
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1971
= 142 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 355 1989
imp 1970 1990
all 1991
all 1992
imp 1966 89
imp 1993 1994
imp 1995 89
imp 1996 89
imp 1966 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
all 2005
* 183 720
s 2007
= 7 2008
imp 2009 89
all 2010
imp 2011 89
* 1 2008
+ 2013 5
= 896 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2012 2019
imp 2020 89
imp 2021 558
imp 541 2022
all 2023
all 2024
= 184 127
imp 2026 89
all 2027
imp 2028 89
= 394 673
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 671 2034
imp 2035 89
imp 2036 558
imp 2029 2037
imp 2025 2038
all 2039
all 2040
all 2041
all 2042
all 2043
all 2044
all 2045
* 5 549
s 2047
+ 2048 1
= 2049 1976
imp 2050 89
all 2051
imp 2052 89
+ 1981 2047
= 142 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 355 2061
imp 713 2062
all 2063
all 2064
imp 709 89
imp 2065 2066
imp 2067 89
imp 2068 89
imp 1966 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
s 542
= 184 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 2062
all 2083
all 2084
* 127 394
s 2086
+ 2087 1
s 591
* 2089 5
s 2090
= 2088 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 2086
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2085 2105
imp 2106 89
imp 2107 89
imp 1966 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2077 2116
all 2117
all 2118
all 2119
imp 2077 89
all 2121
imp 2122 89
all 2123
all 2124
* 5 542
s 2126
+ 2127 1
= 2128 1976
imp 2129 89
all 2130
imp 2131 89
+ 1981 2126
= 142 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 355 2140
imp 1970 2141
all 2142
all 2143
= 695 1953
imp 2145 89
all 2146
imp 2147 89
+ 1958 127
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2144 2157
imp 2158 89
imp 2159 89
imp 1966 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 1203
all 2169
all 2170
= 695 2091
imp 2172 89
all 2173
imp 2174 89
+ 2096 127
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 2085 2184
imp 2185 89
imp 2186 89
imp 1966 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 184 549
imp 2196 89
all 2197
imp 2198 89
* 5 720
s 2200
+ 2201 1
= 2202 1976
imp 2203 89
all 2204
imp 2205 89
+ 1981 2200
= 142 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 355 2214
imp 2199 2215
all 2216
all 2217
* 593 5
s 2219
= 695 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2218 2234
imp 2235 89
imp 2236 89
imp 1966 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
* 1 127
= 5 2246
imp 2247 89
imp 2245 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2195 2253
all 2254
all 2255
all 2256
= 592 2220
imp 2258 89
all 2259
imp 2260 89
+ 2225 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2218 2270
imp 2271 89
imp 2272 89
imp 1966 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2245 119
imp 2281 2282
all 2283
all 2284
all 2285
all 2286
* 5 896
s 2288
+ 2289 1
= 2290 1976
imp 2291 89
all 2292
imp 2293 89
+ 1981 2288
= 142 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 355 2302
imp 713 2303
all 2304
all 2305
imp 2306 2066
imp 2307 89
imp 2308 89
imp 1966 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
+ 720 542
= 184 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 2303
all 2323
all 2324
* 394 127
s 2326
+ 2327 1
+ 542 142
s 2329
* 2330 5
s 2331
= 2328 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 2326
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2325 2346
imp 2347 89
imp 2348 89
imp 1966 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2317 2357
all 2358
all 2359
imp 2077 2360
all 2361
all 2362
all 2363
= 184 720
imp 2365 89
all 2366
imp 2367 89
imp 2368 2303
all 2369
all 2370
* 2078 5
s 2372
= 592 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 142
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 1966 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2199 2303
all 2399
all 2400
imp 2401 2234
imp 2402 89
imp 2403 89
imp 1966 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 944
imp 2398 2413
imp 147 2414
all 2415
all 2416
all 2417
all 2418
all 2419
= 846 394
imp 2421 89
all 2422
imp 2423 89
* 5 903
s 2425
+ 2426 1
= 2427 1976
imp 2428 89
all 2429
imp 2430 89
+ 1981 2425
= 142 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 355 2439
imp 2199 2440
all 2441
all 2442
imp 2443 2234
imp 2444 89
imp 2445 89
imp 1966 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
= 64 127
imp 2454 2455
all 2456
= 1588 5
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
= 184 896
imp 2463 89
all 2464
imp 2465 89
imp 2466 2440
all 2467
all 2468
s 549
* 2470 5
s 2471
= 695 2472
imp 2473 89
all 2474
imp 2475 89
* 1 2472
+ 2477 127
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2476 2483
imp 2484 89
imp 2485 89
imp 2469 2486
imp 2487 89
imp 2488 89
imp 1966 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 527
all 2498
= 143 17
imp 2500 89
all 2501
imp 2502 89
imp 2499 2503
imp 2503 2499
imp 2505 89
imp 2504 2506
imp 2507 89
imp 2462 2508
imp 2457 2509
imp 1760 2510
imp 2424 2511
all 2512
all 2513
all 2514
all 2515
all 2516
+ 394 1
= 2518 51
imp 2519 89
all 2520
imp 2521 89
imp 2522 780
imp 1713 780
imp 2368 2440
all 2525
all 2526
= 695 2373
imp 2528 89
all 2529
imp 2530 89
+ 2378 127
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2527 2540
imp 2541 89
imp 2542 89
imp 1966 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
* 1 17
= 2552 142
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 1713 89
= 1588 17
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2560 2565
imp 2424 2566
imp 2567 89
imp 2559 2568
imp 2569 89
imp 2570 89
imp 2524 2571
imp 2572 89
imp 2573 89
imp 2523 2574
imp 2575 89
imp 2412 2455
imp 2576 2577
all 2578
all 2579
all 2580
all 2581
all 2582
= 143 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 781
imp 2455 89
imp 2412 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 846 142
imp 2595 89
all 2596
imp 2597 89
= 1620 5
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 1760 2603
imp 2598 2604
imp 2605 89
imp 2594 2606
imp 2607 89
imp 2608 89
imp 782 2609
imp 2610 89
imp 2611 89
imp 2588 2612
imp 2613 89
all 2577
imp 2614 2615
all 2616
all 2617
all 2618
all 2619
imp 2614 2605
all 2621
all 2622
all 2623
all 2624
imp 2412 527
all 2626
imp 2614 2627
all 2628
all 2629
all 2630
all 2631
= 128 51
imp 2633 89
all 2634
imp 2635 89
imp 2636 781
= 0 0
imp 2638 781
= 64 0
imp 2640 89
imp 2245 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2638 89
imp 1154 89
imp 2647 2648
imp 1861 2649
imp 2650 89
imp 2646 2651
imp 2652 89
imp 2653 89
imp 2639 2654
imp 2655 89
imp 2656 89
imp 2637 2657
imp 2658 89
imp 2659 781
all 2660
all 2661
all 2662
imp 2614 2588
all 2664
all 2665
all 2666
all 2667
+ 542 1
= 2669 51
imp 2670 89
all 2671
imp 2672 89
imp 2673 1713
= 142 0
imp 2675 1713
* 5 949
s 2677
+ 2678 1
= 2679 1976
imp 2680 89
all 2681
imp 2682 89
+ 1981 2677
= 142 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2683 2689
imp 2690 89
imp 355 2691
imp 2466 2692
all 2693
all 2694
imp 2695 2486
imp 2696 89
imp 2697 89
imp 1966 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 2246 394
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
= 846 542
imp 2714 89
all 2715
imp 2716 89
imp 2675 89
* 542 1
= 2719 127
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2717 2725
imp 2726 89
imp 2713 2727
imp 2728 89
imp 2729 89
imp 2676 2730
imp 2731 89
imp 2732 89
imp 2674 2733
imp 2734 89
imp 2673 781
imp 2675 781
imp 2199 2692
all 2738
all 2739
imp 2740 2234
imp 2741 89
imp 2742 89
imp 1966 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
= 64 394
imp 2752 89
imp 2751 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
= 2719 5
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2718 2763
imp 2717 2764
imp 2765 89
imp 2758 2766
imp 2767 89
imp 2768 89
imp 2737 2769
imp 2770 89
imp 2771 89
imp 2736 2772
imp 2773 89
imp 2774 767
imp 2735 2775
all 2776
all 2777
all 2778
all 2779
all 2780
all 2781
= 70 127
imp 2783 89
all 2784
imp 2785 89
imp 527 89
imp 453 2787
imp 1120 2788
all 2789
imp 2790 89
imp 2786 2791
imp 2792 89
imp 2793 89
imp 1221 2794
imp 2795 89
imp 446 123
imp 1120 2797
imp 2796 2798
all 2799
all 2800
all 2801
= 70 142
imp 2803 89
all 2804
imp 2805 89
imp 398 89
imp 453 2807
imp 1120 2808
all 2809
imp 2810 89
imp 2806 2811
imp 2812 89
imp 2813 89
imp 1221 2814
imp 2815 89
imp 409 2787
imp 1120 2817
all 2818
imp 2819 89
imp 446 2820
imp 2821 89
imp 2822 89
imp 1120 2823
imp 2824 89
= 930 142
imp 2826 89
imp 453 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 255 2832
imp 2833 89
imp 928 2834
imp 2835 89
imp 2836 123
imp 2825 2837
imp 2816 2838
all 2839
all 2840
all 2841
all 2842
* 591 542
s 2844
= 184 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 17
= 549 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
= 1273 720
imp 2859 89
all 2860
imp 2861 89
= 7 1888
imp 2863 89
all 2864
imp 2865 89
+ 1893 5
= 903 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 123
imp 912 2875
imp 2862 2876
all 2877
all 2878
all 2879
imp 2880 123
imp 1068 2881
imp 2858 2882
imp 750 2883
imp 1294 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
imp 2892 89
imp 2843 2893
imp 2894 89
imp 2895 89
imp 2782 2896
imp 2897 89
imp 2898 89
imp 2125 2899
imp 2900 89
imp 2901 89
imp 1951 2902
imp 2903 89
imp 2904 89
imp 1945 2905
imp 2906 89
imp 2907 89
imp 1463 2908
imp 2909 89
imp 2910 89
imp 1442 2911
imp 2912 89
imp 2913 89
imp 1200 2914
imp 2915 89
imp 2916 89
imp 1150 2917
imp 2918 89
imp 2919 89
imp 1131 2920
imp 2921 89
imp 2922 89
imp 1110 2923
imp 2924 89
imp 2925 89
imp 1013 2926
imp 2927 89
hyp
mp 746 2929 2929
mp 1013 2929 2929
mp 1110 2929 2929
mp 1131 2929 2929
mp 1150 2929 2929
mp 1200 2929 2929
mp 1442 2929 2929
mp 1463 2929 2929
mp 1945 2929 2929
mp 1951 2929 2929
mp 2125 2929 2929
mp 2782 2929 2929
mp 2843 2929 2929
mp 2892 2942 2929
intro 2943
mp 2895 2941 2944
intro 2945
mp 2898 2940 2946
intro 2947
mp 2901 2939 2948
intro 2949
mp 2904 2938 2950
intro 2951
mp 2907 2937 2952
intro 2953
mp 2910 2936 2954
intro 2955
mp 2913 2935 2956
intro 2957
mp 2916 2934 2958
intro 2959
mp 2919 2933 2960
intro 2961
mp 2922 2932 2962
intro 2963
mp 2925 2931 2964
intro 2965
mp 2928 2930 2966
intro 2967
intro 2968
= 7 542
imp 2970 89
all 2971
imp 2972 89
= 695 142
imp 2974 89
all 2975
imp 2976 89
* 313 903
s 2978
= 184 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 17
= 949 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
* 591 903
s 2993
= 7 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 5
= 949 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
imp 3007 123
imp 2992 3008
imp 2977 3009
all 3010
all 3011
all 3012
imp 2973 3013
all 3014
+ 593 1
= 3016 142
imp 3017 89
all 3018
imp 3019 89
* 593 549
s 3021
= 695 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 127
= 720 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
* 591 549
s 3036
= 7 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 5
= 720 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
imp 3050 136
imp 3035 3051
imp 3020 3052
+ 2078 1
= 3054 394
imp 3055 89
all 3056
imp 3057 89
* 2078 720
s 3059
= 184 3060
imp 3061 89
all 3062
imp 3063 89
* 1 3060
+ 3065 17
= 896 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
* 593 720
s 3074
= 7 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 5
= 896 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 123
imp 3073 3089
imp 3058 3090
all 3091
* 2078 896
s 3093
= 7 3094
imp 3095 89
all 3096
imp 3097 89
* 1 3094
+ 3099 5
= 903 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
imp 3098 3105
imp 3106 89
imp 3107 123
imp 912 3108
imp 895 3109
all 3110
all 3111
spec 3014 17 2929
mp 750 3113 2929
spec 3112 127 3114
spec 3092 5 3115
spec 3053 1 3116
mp 1294 3117 2929
mp 2858 3118 2929
mp 1068 3119 2929
intro 3120
s 6
+ 3122 1
= 3123 542
imp 3124 89
all 3125
imp 3126 89
= 695 591
imp 3128 89
all 3129
imp 3130 89
* 2089 903
s 3132
= 7 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 5
= 949 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 123
imp 2992 3147
imp 3131 3148
all 3149
all 3150
all 3151
imp 3127 3152
imp 3014 3153
all 3154
= 246 394
imp 3156 89
all 3157
imp 3158 89
= 695 0
imp 3160 89
all 3161
imp 3162 89
* 51 896
s 3164
= 7 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 5
= 903 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 123
imp 912 3179
imp 3163 3180
all 3181
all 3182
all 3183
imp 3159 3184
ind 3014
= 695 127
imp 3187 89
all 3188
imp 3189 89
spec 196 17 2929
= 2 127
imp 3192 89
all 3193
imp 3194 89
= 592 0
imp 3196 89
all 3197
imp 3198 89
= 592 5
imp 3200 89
all 3201
imp 3202 89
imp 112 3203
imp 3199 3204
= 3016 17
imp 3206 89
all 3207
imp 3208 89
= 3016 5
imp 3210 89
all 3211
imp 3212 89
imp 123 3213
imp 3209 3214
all 3215
spec 140 183 2929
spec 3216 0 3217
spec 3205 17 3218
mp 3163 3219 2929
spec 112 17 2929
mp 3195 3220 3221
mp 3190 3191 3222
intro 3223
dne 3224
intro 3225
intro 3226
intro 3227
gen 3228
gen 3229
gen 3230
intro 3231
mp 3185 3186 3232
* 593 949
s 3234
= 7 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 5
= 956 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
imp 3248 89
all 3249
* 183 956
s 3251
= 7 3252
imp 3253 89
all 3254
imp 3255 89
v n13
* 1 3252
+ 3258 5
= 3257 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3256 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
v n14
= 3270 348
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 337 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
all 3280
spec 365 903 2929
spec 3281 896 3282
spec 3269 127 3283
= 127 142
imp 3285 89
imp 123 665
imp 2503 3287
= 2518 17
imp 3289 89
all 3290
imp 3291 89
= 2518 5
imp 3293 89
all 3294
imp 3295 89
imp 123 3296
imp 3292 3297
all 3298
spec 140 17 2929
spec 3299 1 3300
spec 3288 5 3301
* 591 949
s 3303
= 695 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 127
= 956 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
= 592 394
imp 3318 89
all 3319
imp 3320 89
= 3016 542
imp 3322 89
all 3323
imp 3324 89
* 593 956
s 3326
= 592 3327
imp 3328 89
all 3329
imp 3330 89
* 1 3327
+ 3332 142
= 3257 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3331 3338
imp 3339 89
* 2078 956
s 3341
= 7 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 5
= 3257 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
imp 3355 665
imp 3340 3356
imp 3325 3357
= 3054 549
imp 3359 89
all 3360
imp 3361 89
* 2078 3257
s 3363
= 184 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 17
= 3270 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
* 2470 3257
s 3378
= 7 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 5
= 3270 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
imp 3392 123
imp 3377 3393
imp 3362 3394
all 3395
= 695 720
imp 3397 89
all 3398
imp 3399 89
* 313 3270
s 3401
= 184 3402
imp 3403 89
all 3404
imp 3405 89
v n15
* 1 3402
+ 3408 17
= 3407 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3406 3414
imp 3415 89
s 720
* 3417 3270
s 3418
= 7 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 5
= 3407 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
imp 3432 123
imp 3416 3433
imp 3400 3434
all 3435
all 3436
= 3016 903
imp 3438 89
all 3439
imp 3440 89
= 3016 593
imp 3442 89
all 3443
imp 3444 89
= 3054 2078
imp 3446 89
all 3447
imp 3448 89
= 3054 5
imp 3450 89
all 3451
imp 3452 89
imp 3453 3453
imp 3449 3454
+ 2470 1
= 3456 17
imp 3457 89
all 3458
imp 3459 89
= 3456 5
imp 3461 89
all 3462
imp 3463 89
imp 123 3464
imp 3460 3465
all 3466
spec 140 591 2929
spec 3467 591 3468
spec 3455 896 3469
spec 107 591 2929
mp 3445 3470 3471
+ 948 1
= 3473 903
imp 3474 89
all 3475
imp 3476 89
= 3016 948
imp 3478 89
all 3479
imp 3480 89
s 2078
= 3054 3482
imp 3483 89
all 3484
imp 3485 89
+ 3482 1
= 3487 5
imp 3488 89
all 3489
imp 3490 89
imp 3491 3453
imp 3486 3492
spec 3467 2089 3468
spec 3493 896 3494
spec 117 591 2929
mp 3481 3495 3496
mp 3477 3497 2929
mp 3441 3472 3498
mp 3441 2929 3499
spec 3437 127 3500
spec 3396 17 3501
spec 3358 1 3502
= 143 394
imp 3504 89
all 3505
imp 3506 89
= 142 1
imp 3508 89
imp 3509 3213
imp 3296 3510
spec 225 127 2929
spec 3511 142 3512
= 3016 6
imp 3514 89
all 3515
imp 3516 89
imp 3517 3296
spec 282 127 2929
spec 3518 142 3519
mp 597 3520 2929
mp 3507 3513 3521
mp 3286 3522 2929
mp 3321 3503 3523
mp 3317 3524 2929
mp 3248 3525 2929
mp 136 3302 3526
= 184 951
imp 3528 89
all 3529
imp 3530 89
+ 957 17
= 956 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3531 3537
imp 3538 89
= 3487 949
imp 3540 89
all 3541
imp 3542 89
= 184 3342
imp 3544 89
all 3545
imp 3546 89
+ 3347 17
= 3257 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3547 3553
imp 3554 89
* 3482 956
s 3556
= 7 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 5
= 3257 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
imp 3570 123
imp 3555 3571
imp 3543 3572
s 2470
+ 3574 1
= 3575 956
imp 3576 89
all 3577
imp 3578 89
= 184 3379
imp 3580 89
all 3581
imp 3582 89
+ 3384 17
= 3270 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3583 3589
imp 3590 89
* 3574 3257
s 3592
= 7 3593
imp 3594 89
all 3595
imp 3596 89
* 1 3593
+ 3598 5
= 3270 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3597 3604
imp 3605 89
imp 3606 123
imp 3591 3607
imp 3579 3608
all 3609
= 1273 3257
imp 3611 89
all 3612
imp 3613 89
* 1072 3270
s 3615
= 7 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 5
= 3407 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 123
imp 3416 3630
imp 3614 3631
all 3632
all 3633
spec 3634 142 2929
spec 3610 1 3635
spec 3573 5 3636
mp 3477 3637 2929
mp 3248 3638 2929
mp 3539 3639 2929
mp 219 3527 3640
mp 132 2929 3641
intro 3642
= 695 3235
imp 3644 89
all 3645
imp 3646 89
+ 3240 127
= 956 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3647 3653
imp 3654 89
= 592 3342
imp 3656 89
all 3657
imp 3658 89
+ 3347 142
= 3257 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
= 127 1
imp 3355 3668
imp 3667 3669
imp 3392 119
imp 3591 3671
all 3672
= 7 3402
imp 3674 89
all 3675
imp 3676 89
+ 3408 5
= 3407 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 3685 119
imp 3416 3686
all 3687
all 3688
v n16
= 3690 492
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 490 3695
imp 3696 89
= 3690 647
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 646 3702
imp 3703 89
imp 3704 119
imp 3697 3705
all 3706
all 3707
all 3708
spec 660 949 2929
spec 3709 903 3710
spec 3689 142 3711
spec 3673 17 3712
spec 3670 1 3713
* 6 956
s 3715
= 592 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 142
= 3257 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
subst 3729 127 142 2929 2929
mp 3655 3714 3730
mp 3248 3731 2929
refl 17
law 3733
subst 1501 17 1 3732 3734
subst 294 1 17 3735 3640
mp 132 2929 3736
intro 3737
mp 3286 3643 3738
intro 3739
dne 3740
mp 132 2929 3741
intro 3742
gen 3743
mp 3250 3284 3744
intro 3745
dne 3746
intro 3747
intro 3748
intro 3749
gen 3750
gen 3751
gen 3752
intro 3753
intro 3754
gen 3755
mp 3155 3233 3756
mp 3015 3121 3757
intro 3758
intro 3759
intro 3760
intro 3761
intro 3762
gen 3763
gen 3764
gen 3765
gen 3766
gen 3767
gen 3768
gen 3769
mp 2892 2969 3770
intro 3771
imp 1777 89
imp 786 3773
imp 1120 3774
all 3775
imp 3776 89
imp 1769 3777
imp 3778 89
imp 3779 89
imp 1861 3780
imp 3781 89
imp 398 136
imp 1120 3783
imp 3782 3784
= 70 542
imp 3786 89
all 3787
imp 3788 89
= 59 549
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 453 3794
imp 1120 3795
all 3796
imp 3797 89
imp 3789 3798
imp 3799 89
imp 3800 89
imp 1221 3801
imp 3802 89
imp 1777 123
imp 1120 3804
imp 3803 3805
all 3806
spec 2801 127 2929
spec 3807 5 3808
spec 3785 1 3809
mp 2816 3810 2929
mp 1120 3811 2929
imp 2602 944
imp 2806 3813
spec 1158 1 2929
spec 1157 17 3815
spec 3814 127 3816
mp 446 3817 2929
= 69 127
spec 1771 5 2929
= 378 1
= 800 394
imp 3822 89
imp 786 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 523 3828
imp 3829 89
imp 799 3830
imp 3831 89
imp 3832 2803
imp 1769 3833
= 1620 17
imp 3835 89
all 3836
imp 3837 89
imp 1713 206
= 762 17
imp 3840 89
imp 760 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 389 3846
imp 3847 89
imp 3839 3848
imp 3849 89
imp 3850 1151
imp 3838 3851
all 3852
spec 843 5 2929
spec 3853 127 3854
spec 3834 17 3855
mp 2806 3856 2929
mp 2836 3857 2929
= 268 2246
spec 66 17 2929
spec 3859 5 3860
subst 3821 1069 127 3858 3861
mp 3819 3820 3862
intro 3863
mp 1773 3818 3864
mp 527 3812 3865
intro 3866
mp 2819 2929 2929
intro 3868
intro 3869
mp 2821 2929 3870
intro 3871
dne 3872
mp 2819 3867 3873
intro 3874
mp 446 2929 2929
intro 3876
intro 3877
mp 2821 2929 3878
intro 3879
dne 3880
mp 446 3875 3881
intro 3882
mp 2822 2929 2929
intro 3884
intro 3885
mp 2824 2929 3886
intro 3887
dne 3888
mp 2822 3883 3889
intro 3890
mp 1120 2929 2929
intro 3892
intro 3893
mp 2824 2929 3894
intro 3895
dne 3896
mp 1120 3891 3897
intro 3898
mp 2825 3899 2929
intro 3900
mp 2810 2929 2929
intro 3902
intro 3903
mp 2812 2929 3904
intro 3905
dne 3906
mp 2810 3901 3907
intro 3908
mp 2806 2929 2929
intro 3910
intro 3911
mp 2812 2929 3912
intro 3913
dne 3914
mp 2806 3909 3915
intro 3916
mp 2813 2929 2929
intro 3918
intro 3919
mp 2815 2929 3920
intro 3921
dne 3922
mp 2813 3917 3923
intro 3924
mp 1221 2929 2929
intro 3926
intro 3927
mp 2815 2929 3928
intro 3929
dne 3930
mp 1221 3925 3931
intro 3932
mp 2816 3933 2929
intro 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
mp 2843 3772 3941
intro 3942
spec 1162 1 2929
spec 1161 5 3944
spec 2789 1 2929
mp 1120 3946 2929
mp 409 3947 2929
mp 446 3948 2929
intro 3949
mp 1349 3945 3950
intro 3951
mp 2790 2929 2929
intro 3953
intro 3954
mp 2792 2929 3955
intro 3956
dne 3957
mp 2790 3952 3958
intro 3959
mp 2786 2929 2929
intro 3961
intro 3962
mp 2792 2929 3963
intro 3964
dne 3965
mp 2786 3960 3966
intro 3967
mp 2793 2929 2929
intro 3969
intro 3970
mp 2795 2929 3971
intro 3972
dne 3973
mp 2793 3968 3974
intro 3975
mp 2795 2929 3928
intro 3977
dne 3978
mp 1221 3976 3979
intro 3980
mp 2796 3981 2929
intro 3982
intro 3983
intro 3984
gen 3985
gen 3986
gen 3987
mp 2802 3943 3988
intro 3989
imp 2673 89
= 25 142
imp 3992 89
all 3993
imp 3994 89
= 8 394
imp 3996 89
all 3997
imp 3998 89
imp 3999 3508
imp 3296 4000
spec 229 127 2929
spec 4001 5 4002
imp 2706 1777
all 4004
imp 4005 2503
imp 2503 4005
imp 4007 89
imp 4006 4008
imp 2751 2752
all 4010
= 846 549
imp 4012 89
all 4013
imp 4014 89
= 394 0
imp 4016 89
* 5 956
s 4018
+ 4019 1
= 4020 1976
imp 4021 89
all 4022
imp 4023 89
+ 1981 4018
= 142 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
imp 355 4032
imp 2368 4033
all 4034
all 4035
imp 4036 2540
imp 4037 89
imp 4038 89
imp 1966 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
= 64 542
imp 4047 4048
all 4049
* 549 1
= 4051 5
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
= 184 903
imp 4057 89
all 4058
imp 4059 89
imp 4060 4033
all 4061
all 4062
* 3417 5
s 4064
= 695 4065
imp 4066 89
all 4067
imp 4068 89
* 1 4065
+ 4070 127
= 17 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
imp 4069 4076
imp 4077 89
imp 4078 89
imp 4063 4079
imp 4080 89
imp 4081 89
imp 1966 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 3793
all 4091
= 2518 127
imp 4093 89
all 4094
imp 4095 89
imp 4092 4096
imp 4096 4092
imp 4098 89
imp 4097 4099
imp 4100 89
imp 4056 4101
imp 4050 4102
imp 4017 4103
imp 4015 4104
= 846 720
imp 4106 89
all 4107
imp 4108 89
= 542 0
imp 4110 89
* 5 3257
s 4112
+ 4113 1
= 4114 1976
imp 4115 89
all 4116
imp 4117 89
+ 1981 4112
= 142 4119
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 4118 4124
imp 4125 89
imp 355 4126
imp 2199 4127
all 4128
all 4129
imp 4130 2234
imp 4131 89
imp 4132 89
imp 1966 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
= 64 549
imp 4141 4142
all 4143
* 720 1
= 4145 5
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
= 184 949
imp 4151 89
all 4152
imp 4153 89
imp 4154 4127
all 4155
all 4156
s 896
* 4158 5
s 4159
= 695 4160
imp 4161 89
all 4162
imp 4163 89
* 1 4160
+ 4165 127
= 17 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
imp 4173 89
imp 4157 4174
imp 4175 89
imp 4176 89
imp 1966 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 59 720
imp 4186 89
all 4187
imp 4188 89
imp 4185 4189
all 4190
= 2669 17
imp 4192 89
all 4193
imp 4194 89
imp 4191 4195
imp 4195 4191
imp 4197 89
imp 4196 4198
imp 4199 89
imp 4150 4200
imp 4144 4201
imp 4111 4202
imp 4109 4203
all 4204
= 846 896
imp 4206 89
all 4207
imp 4208 89
* 5 3270
s 4210
+ 4211 1
= 4212 1976
imp 4213 89
all 4214
imp 4215 89
+ 1981 4210
= 142 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 355 4224
imp 2199 4225
all 4226
all 4227
imp 4228 2234
imp 4229 89
imp 4230 89
imp 1966 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 2455
all 4240
* 896 1
= 4242 5
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
= 184 956
imp 4248 89
all 4249
imp 4250 89
imp 4251 4225
all 4252
all 4253
s 903
* 4255 5
s 4256
= 695 4257
imp 4258 89
all 4259
imp 4260 89
* 1 4257
+ 4262 127
= 17 4263
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
imp 4261 4268
imp 4269 89
imp 4270 89
imp 4254 4271
imp 4272 89
imp 4273 89
imp 1966 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 527
all 4283
+ 549 1
= 4285 17
imp 4286 89
all 4287
imp 4288 89
imp 4284 4289
imp 4289 4284
imp 4291 89
imp 4290 4292
imp 4293 89
imp 4247 4294
imp 4241 4295
imp 1760 4296
imp 4209 4297
all 4298
all 4299
= 846 903
imp 4301 89
all 4302
imp 4303 89
* 5 3407
s 4305
+ 4306 1
= 4307 1976
imp 4308 89
all 4309
imp 4310 89
+ 1981 4305
= 142 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4311 4317
imp 4318 89
imp 355 4319
imp 2199 4320
all 4321
all 4322
imp 4323 2234
imp 4324 89
imp 4325 89
imp 1966 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 2455
all 4335
* 903 1
= 4337 5
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 2466 4320
all 4343
all 4344
imp 4345 2486
imp 4346 89
imp 4347 89
imp 1966 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 527
all 4357
imp 4358 2503
imp 2503 4358
imp 4360 89
imp 4359 4361
imp 4362 89
imp 4342 4363
imp 4336 4364
imp 1760 4365
imp 4304 4366
all 4367
all 4368
all 4369
spec 2516 394 2929
spec 4370 127 4371
spec 4300 142 4372
spec 4205 5 4373
spec 4105 1 4374
= 4285 5
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
= 7 549
imp 4381 89
all 4382
imp 4383 89
imp 4380 4384
spec 589 394 2929
spec 4385 51 4386
mp 3991 4387 2929
mp 2717 4375 4388
mp 2718 4389 2929
= 4285 51
imp 4391 89
all 4392
imp 4393 89
imp 4394 780
imp 4016 780
imp 4048 89
imp 4047 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4017 4056
imp 4015 4403
imp 4404 89
imp 4402 4405
imp 4406 89
imp 4407 89
imp 4396 4408
imp 4409 89
imp 4410 89
imp 4395 4411
imp 4412 89
imp 4413 4050
+ 720 1
= 4415 51
imp 4416 89
all 4417
imp 4418 89
imp 4419 781
imp 4110 781
imp 4142 89
imp 4141 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4111 4150
imp 4109 4428
imp 4429 89
imp 4427 4430
imp 4431 89
imp 4432 89
imp 4421 4433
imp 4434 89
imp 4435 89
imp 4420 4436
imp 4437 89
imp 4438 4144
all 4439
+ 896 1
= 4441 51
imp 4442 89
all 4443
imp 4444 89
imp 4445 781
imp 4239 2589
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 1760 4247
imp 4209 4452
imp 4453 89
imp 4451 4454
imp 4455 89
imp 4456 89
imp 782 4457
imp 4458 89
imp 4459 89
imp 4446 4460
imp 4461 89
imp 4462 4241
all 4463
all 4464
spec 2619 394 2929
spec 4465 142 4466
spec 4440 5 4467
spec 4414 1 4468
mp 2774 4469 2929
mp 4011 4390 4470
imp 4413 4404
imp 4438 4429
all 4473
imp 4462 4453
all 4475
all 4476
spec 2624 394 2929
spec 4477 142 4478
spec 4474 5 4479
spec 4472 1 4480
mp 2774 4481 2929
mp 2717 4482 4388
mp 2718 4483 2929
mp 2763 4471 4484
mp 4006 2929 2929
intro 4486
intro 4487
mp 4009 4485 4488
intro 4489
dne 4490
imp 4394 2675
imp 4016 2675
imp 4090 4397
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 4405
imp 4499 89
imp 4500 89
imp 4493 4501
imp 4502 89
imp 4503 89
imp 4492 4504
imp 4505 89
imp 4506 4092
imp 4141 4189
all 4508
imp 4438 4509
all 4510
imp 4239 527
all 4512
imp 4462 4513
all 4514
all 4515
spec 2631 394 2929
spec 4516 142 4517
spec 4511 127 4518
spec 4507 17 4519
mp 2735 4520 2929
mp 4005 4491 4521
mp 2503 4003 4522
imp 2751 1777
all 4524
imp 4525 3995
imp 3995 4525
imp 4527 89
imp 4526 4528
imp 2706 2707
all 4530
imp 4090 4048
all 4532
imp 4047 3793
all 4534
= 128 394
imp 4536 89
all 4537
imp 4538 89
imp 4535 4539
imp 4539 4535
imp 4541 89
imp 4540 4542
imp 4543 89
imp 4056 4544
imp 4533 4545
imp 4017 4546
imp 4015 4547
imp 2466 4127
all 4549
all 4550
imp 4551 2486
imp 4552 89
imp 4553 89
imp 1966 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 4189
all 4563
imp 4564 2503
imp 2503 4564
imp 4566 89
imp 4565 4567
imp 4568 89
imp 4150 4569
imp 4144 4570
imp 4111 4571
imp 4109 4572
all 4573
imp 4060 4225
all 4575
all 4576
imp 4577 4079
imp 4578 89
imp 4579 89
imp 1966 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 527
all 4589
imp 4590 3292
imp 3292 4590
imp 4592 89
imp 4591 4593
imp 4594 89
imp 4247 4595
imp 4241 4596
imp 1760 4597
imp 4209 4598
all 4599
all 4600
spec 4370 5 4371
spec 4601 142 4602
spec 4574 127 4603
spec 4548 17 4604
mp 2717 4605 4388
mp 2718 4606 2929
imp 4506 4533
spec 4440 127 4467
spec 4608 17 4609
mp 2735 4610 2929
mp 4531 4607 4611
imp 4506 4404
spec 4474 127 4479
spec 4613 17 4614
mp 2735 4615 2929
mp 2717 4616 4388
mp 2718 4617 2929
mp 2724 4612 4618
mp 4526 2929 2929
intro 4620
intro 4621
mp 4529 4619 4622
intro 4623
dne 4624
imp 4413 4535
spec 4511 5 4518
spec 4626 1 4627
mp 2774 4628 2929
mp 4525 4625 4629
mp 3995 4523 4630
mp 767 2929 4631
intro 4632
imp 2751 2641
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 2647 2763
imp 2717 4639
imp 4640 89
imp 4638 4641
imp 4642 89
imp 4643 89
imp 2639 4644
imp 4645 89
imp 4646 89
imp 2736 4647
imp 4648 89
imp 2638 780
imp 4047 2641
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 2647 4056
imp 4015 4656
imp 4657 89
imp 4655 4658
imp 4659 89
imp 4660 89
imp 4650 4661
imp 4662 89
imp 4663 89
imp 4395 4664
imp 4665 89
imp 4666 780
imp 4141 2641
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 2647 4150
imp 4109 4673
imp 4674 89
imp 4672 4675
imp 4676 89
imp 4677 89
imp 2639 4678
imp 4679 89
imp 4680 89
imp 4420 4681
imp 4682 89
imp 4683 781
all 4684
spec 2662 394 2929
spec 4685 5 4686
spec 4667 1 4687
imp 206 780
= 2552 5
imp 4690 89
imp 4047 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
= 4051 17
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 207 4701
imp 4015 4702
imp 4703 89
imp 4696 4704
imp 4705 89
imp 4706 89
imp 4689 4707
imp 4708 89
imp 4709 89
imp 4395 4710
imp 4711 89
subst 4712 142 0 2929 2929
mp 4649 4688 4713
refl 5
law 4715
subst 1399 5 0 4714 4716
imp 2638 1713
= 2246 0
imp 4719 89
imp 2706 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 2647 2724
imp 2717 4726
imp 4727 89
imp 4725 4728
imp 4729 89
imp 4730 89
imp 4718 4731
imp 4732 89
imp 4733 89
imp 2674 4734
imp 4735 89
imp 2638 2675
imp 4090 2641
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 4658
imp 4743 89
imp 4744 89
imp 4737 4745
imp 4746 89
imp 4747 89
imp 4492 4748
imp 4749 89
imp 4750 2675
spec 4685 127 4686
spec 4751 17 4752
imp 206 2675
* 1 142
= 4755 5
imp 4756 89
imp 4090 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
= 4051 142
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 207 4767
imp 4015 4768
imp 4769 89
imp 4762 4770
imp 4771 89
imp 4772 89
imp 4754 4773
imp 4774 89
imp 4775 89
imp 4492 4776
imp 4777 89
subst 4778 142 0 2929 2929
mp 4736 4753 4779
subst 3508 0 5 4717 4780
mp 767 2929 4781
intro 4782
mp 2718 4633 4783
intro 4784
dne 4785
mp 767 2929 4786
intro 4787
imp 4413 4395
imp 4438 4420
all 4790
imp 4462 4446
all 4792
all 4793
spec 2667 394 2929
spec 4794 142 4795
spec 4791 5 4796
spec 4789 1 4797
mp 2774 4798 2929
mp 2673 4799 2929
subst 1399 5 0 4800 4716
imp 4506 4492
spec 4791 127 4796
spec 4802 17 4803
mp 2735 4804 2929
mp 2673 4805 2929
subst 3508 0 5 4801 4806
mp 767 2929 4807
intro 4808
mp 3991 4788 4809
intro 4810
dne 4811
intro 4812
intro 4813
gen 4814
gen 4815
gen 4816
gen 4817
gen 4818
gen 4819
mp 2782 3990 4820
intro 4821
mp 2587 2929 2929
intro 4823
mp 2605 2929 2929
intro 4825
intro 4826
mp 2607 2929 4827
intro 4828
dne 4829
mp 2605 4824 4830
intro 4831
mp 2594 2929 2929
intro 4833
intro 4834
mp 2607 2929 4835
intro 4836
dne 4837
mp 2594 4832 4838
intro 4839
mp 2608 2929 2929
intro 4841
intro 4842
mp 2610 2929 4843
intro 4844
dne 4845
mp 2608 4840 4846
intro 4847
mp 782 2929 2929
intro 4849
intro 4850
mp 2610 2929 4851
intro 4852
dne 4853
mp 782 4848 4854
intro 4855
mp 2611 2929 2929
intro 4857
intro 4858
mp 2613 2929 4859
intro 4860
dne 4861
mp 2611 4856 4862
intro 4863
mp 2588 2929 2929
intro 4865
intro 4866
mp 2613 2929 4867
intro 4868
dne 4869
mp 2588 4864 4870
intro 4871
mp 2614 4872 2929
intro 4873
intro 4874
gen 4875
gen 4876
gen 4877
gen 4878
mp 2668 4822 4879
intro 4880
refl 0
law 4882
mp 2638 2929 4883
intro 4884
mp 2650 2929 2929
intro 4886
intro 4887
mp 2652 2929 4888
intro 4889
dne 4890
mp 2650 4885 4891
intro 4892
mp 2646 2929 2929
intro 4894
intro 4895
mp 2652 2929 4896
intro 4897
dne 4898
mp 2646 4893 4899
intro 4900
mp 2653 2929 2929
intro 4902
intro 4903
mp 2655 2929 4904
intro 4905
dne 4906
mp 2653 4901 4907
intro 4908
mp 2639 2929 2929
intro 4910
intro 4911
mp 2655 2929 4912
intro 4913
dne 4914
mp 2639 4909 4915
intro 4916
mp 2656 2929 2929
intro 4918
intro 4919
mp 2658 2929 4920
intro 4921
dne 4922
mp 2656 4917 4923
intro 4924
mp 2637 2929 2929
intro 4926
intro 4927
mp 2658 2929 4928
intro 4929
dne 4930
mp 2637 4925 4931
intro 4932
mp 2659 4933 2929
intro 4934
gen 4935
gen 4936
gen 4937
mp 2663 4881 4938
intro 4939
spec 525 5 2929
imp 2551 2553
imp 2735 4942
= 2552 542
imp 4944 89
imp 4090 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4017 4701
imp 4015 4951
imp 4952 89
imp 4950 4953
imp 4954 89
imp 4955 89
imp 4493 4956
imp 4957 89
imp 4958 89
imp 4492 4959
imp 4960 89
imp 2706 2752
imp 4961 4962
all 4963
imp 4419 780
imp 4110 780
imp 2368 4127
all 4967
all 4968
imp 4969 2540
imp 4970 89
imp 4971 89
imp 1966 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
= 2552 549
imp 4981 89
imp 4980 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
= 4145 17
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4111 4992
imp 4109 4993
imp 4994 89
imp 4987 4995
imp 4996 89
imp 4997 89
imp 4966 4998
imp 4999 89
imp 5000 89
imp 4965 5001
imp 5002 89
imp 2199 4033
all 5004
all 5005
imp 5006 2234
imp 5007 89
imp 5008 89
imp 1966 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 4048
imp 5003 5018
all 5019
all 5020
imp 4445 780
imp 2368 4225
all 5023
all 5024
imp 5025 2540
imp 5026 89
imp 5027 89
imp 1966 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 2554
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
= 4242 17
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 2560 5046
imp 4209 5047
imp 5048 89
imp 5041 5049
imp 5050 89
imp 5051 89
imp 2524 5052
imp 5053 89
imp 5054 89
imp 5022 5055
imp 5056 89
imp 4141 2455
imp 5057 5058
all 5059
all 5060
all 5061
spec 2582 142 2929
spec 5062 127 5063
spec 5021 17 5064
spec 4964 5 5065
spec 4943 1 5066
mp 2576 5067 2929
mp 2412 5068 2929
mp 2455 4941 5069
intro 5070
intro 5071
gen 5072
intro 5073
gen 5074
gen 5075
gen 5076
gen 5077
mp 2632 4940 5078
intro 5079
mp 2598 2929 2929
mp 1760 5081 2929
intro 5082
mp 2605 5083 4830
intro 5084
mp 2594 5085 4838
intro 5086
mp 2608 5087 4846
intro 5088
mp 782 5089 4854
intro 5090
mp 2611 5091 4862
intro 5092
mp 2588 5093 4870
intro 5094
mp 2614 5095 2929
intro 5096
intro 5097
intro 5098
gen 5099
gen 5100
gen 5101
gen 5102
mp 2625 5080 5103
intro 5104
intro 5069
gen 5106
intro 5107
gen 5108
gen 5109
gen 5110
gen 5111
mp 2620 5105 5112
intro 5113
= 1069 142
imp 2527 2387
imp 5116 89
imp 5117 89
imp 1966 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
= 592 2472
imp 5127 89
all 5128
imp 5129 89
+ 2477 142
= 17 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5130 5136
imp 5137 89
imp 5138 89
imp 2695 5139
imp 5140 89
imp 5141 89
imp 1966 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 2706 119
imp 5150 5151
= 592 4065
imp 5153 89
all 5154
imp 5155 89
+ 4070 142
= 17 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5156 5162
imp 5163 89
imp 5164 89
imp 4063 5165
imp 5166 89
imp 5167 89
imp 1966 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 4090 119
imp 5176 5177
all 5178
imp 4130 2270
imp 5180 89
imp 5181 89
imp 1966 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 4141 119
imp 5190 5191
all 5192
all 5193
spec 2286 394 2929
spec 5194 127 5195
spec 5179 1 5196
spec 5152 5 5197
mp 2551 5198 2929
mp 5126 5199 2929
subst 2707 1 5 5200 2929
intro 5201
mp 2553 2929 2929
intro 5203
intro 5204
mp 2555 2929 5205
intro 5206
dne 5207
mp 2553 5202 5208
intro 5209
mp 2551 2929 2929
intro 5211
intro 5212
mp 2555 2929 5213
intro 5214
dne 5215
mp 2551 5210 5216
intro 5217
mp 2556 5218 2929
mp 5115 2929 5219
intro 5220
gen 5221
mp 2558 2929 5222
intro 5223
dne 5224
intro 5225
mp 2567 2929 2929
intro 5227
intro 5228
mp 2569 2929 5229
intro 5230
dne 5231
mp 2567 5226 5232
intro 5233
mp 2559 2929 2929
intro 5235
intro 5236
mp 2569 2929 5237
intro 5238
dne 5239
mp 2559 5234 5240
intro 5241
mp 2570 2929 2929
intro 5243
intro 5244
mp 2572 2929 5245
intro 5246
dne 5247
mp 2570 5242 5248
intro 5249
mp 2524 2929 2929
intro 5251
intro 5252
mp 2572 2929 5253
intro 5254
dne 5255
mp 2524 5250 5256
intro 5257
mp 2573 2929 2929
intro 5259
intro 5260
mp 2575 2929 5261
intro 5262
dne 5263
mp 2573 5258 5264
intro 5265
mp 2523 2929 2929
intro 5267
intro 5268
mp 2575 2929 5269
intro 5270
dne 5271
mp 2523 5266 5272
intro 5273
mp 2576 5274 2929
intro 5275
intro 5276
gen 5277
gen 5278
gen 5279
gen 5280
gen 5281
mp 2583 5114 5282
intro 5283
imp 2454 89
all 5285
imp 713 2692
all 5287
all 5288
imp 5289 2066
imp 5290 89
imp 5291 89
imp 1966 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
spec 2124 142 2929
spec 5303 5 5304
imp 4060 2692
all 5306
all 5307
imp 5308 4079
imp 5309 89
imp 5310 89
imp 1966 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 713 4033
all 5322
all 5323
imp 5324 2066
imp 5325 89
imp 5326 89
imp 1966 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
spec 2124 394 2929
spec 5338 142 5339
* 17 549
* 5341 1
= 5342 394
imp 5343 89
all 5344
imp 5345 89
= 4051 127
imp 5347 89
all 5348
imp 5349 89
= 5342 929
imp 5351 89
all 5352
imp 5353 89
* 127 720
* 5355 1
= 5356 163
imp 5357 89
all 5358
imp 5359 89
imp 5360 4149
imp 1760 5361
* 161 1
= 5363 761
imp 5364 89
all 5365
imp 5366 89
imp 5367 944
imp 2560 5368
all 5369
spec 1764 5 2929
spec 5370 542 5371
spec 5362 17 5372
= 394 1
subst 1399 5 0 2929 4716
spec 49 17 2929
subst 4719 0 5 5375 5376
= 1 929
refl 1069
law 5379
subst 5378 1069 142 2929 5380
subst 5374 1069 0 5377 5381
mp 2675 2929 5382
intro 5383
mp 1340 5373 5384
= 5356 5
imp 5386 89
all 5387
imp 5388 89
subst 5389 142 1069 5381 2929
mp 5354 5385 5390
mp 5350 2929 5391
intro 5392
= 5342 5
imp 5394 89
all 5395
imp 5396 89
= 5356 17
imp 5398 89
all 5399
imp 5400 89
imp 944 5389
imp 5401 5402
* 142 896
* 5404 1
= 5405 17
imp 5406 89
all 5407
imp 5408 89
= 5405 5
imp 5410 89
all 5411
imp 5412 89
imp 944 5413
imp 5409 5414
all 5415
spec 1158 2126 2929
spec 5416 1 5417
spec 5403 142 5418
= 184 3417
imp 5420 89
all 5421
imp 5422 89
imp 5423 2692
all 5424
all 5425
s 5404
+ 5427 1
* 3482 5
s 5429
= 5428 5430
imp 5431 89
all 5432
imp 5433 89
* 1 5430
+ 5435 5404
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
imp 5426 5444
imp 5445 89
imp 5446 89
imp 1966 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
= 592 542
imp 5456 89
all 5457
imp 5458 89
= 3016 549
imp 5460 89
all 5461
imp 5462 89
= 184 4158
imp 5464 89
all 5465
imp 5466 89
imp 5467 4033
all 5468
all 5469
* 394 903
s 5471
+ 5472 1
* 3574 5
s 5474
= 5473 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 5471
= 17 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5488 89
imp 5470 5489
imp 5490 89
imp 5491 89
imp 1966 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 4154 4033
all 5501
all 5502
imp 5503 4174
imp 5504 89
imp 5505 89
imp 1966 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 5389
imp 5500 5515
imp 5463 5516
= 3054 720
imp 5518 89
all 5519
imp 5520 89
= 184 4255
imp 5522 89
all 5523
imp 5524 89
imp 5525 4127
all 5526
all 5527
s 3417
* 5529 5
s 5530
= 592 5531
imp 5532 89
all 5533
imp 5534 89
* 1 5531
+ 5536 142
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5535 5542
imp 5543 89
imp 5544 89
imp 5528 5545
imp 5546 89
imp 5547 89
imp 1966 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 4251 4127
all 5557
all 5558
imp 5559 4271
imp 5560 89
imp 5561 89
imp 1966 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 944
imp 5556 5571
imp 5521 5572
all 5573
= 3456 127
imp 5575 89
all 5576
imp 5577 89
s 949
= 184 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 4225
all 5584
all 5585
s 4158
* 5587 5
s 5588
= 592 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 142
= 17 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
imp 5602 89
imp 5586 5603
imp 5604 89
imp 5605 89
imp 1966 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 4239 944
imp 5614 5615
imp 5578 5616
all 5617
all 5618
imp 2368 4320
all 5620
all 5621
imp 5622 2387
imp 5623 89
imp 5624 89
imp 1966 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 4334 944
imp 5633 5634
imp 147 5635
all 5636
all 5637
all 5638
spec 2419 542 2929
spec 5639 313 5640
spec 5619 394 5641
spec 5574 2126 5642
spec 5517 1 5643
= 2669 142
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
spec 4385 127 4386
mp 5649 5650 2929
mp 5459 5644 5651
imp 2368 2692
all 5653
all 5654
imp 5655 2387
imp 5656 89
imp 5657 89
imp 1966 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 2466 4033
all 5667
all 5668
imp 5669 2486
imp 5670 89
imp 5671 89
imp 1966 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
* 127 903
s 5681
+ 5682 1
= 5683 5475
imp 5684 89
all 5685
imp 5686 89
+ 5480 5681
= 17 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 89
imp 5470 5696
imp 5697 89
imp 5698 89
imp 1966 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5680 5707
imp 713 4127
all 5709
all 5710
imp 5711 2066
imp 5712 89
imp 5713 89
imp 1966 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 2082 4127
all 5723
all 5724
* 127 949
s 5726
+ 5727 1
= 5728 2091
imp 5729 89
all 5730
imp 5731 89
+ 2096 5726
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 5725 5741
imp 5742 89
imp 5743 89
imp 1966 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5722 5752
all 5753
spec 2119 542 2929
spec 5754 127 5755
spec 5708 5 5756
mp 5666 5757 2929
mp 5455 5652 5758
mp 5319 5759 2929
mp 5397 5419 5760
imp 5514 1777
spec 5762 1 2929
mp 5319 5763 2929
mp 398 5761 5764
mp 5346 5393 5765
intro 5766
imp 5680 2707
spec 5768 5 2929
mp 5666 5769 2929
mp 5115 5767 5770
mp 89 2929 5771
intro 5772
gen 5773
mp 5321 5340 5774
intro 5775
dne 5776
mp 89 2929 5777
intro 5778
gen 5779
mp 5286 5305 5780
intro 5781
dne 5782
intro 5783
dne 5784
intro 5785
mp 2504 2929 5786
imp 5655 2540
imp 5788 89
imp 5789 89
imp 1966 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
spec 5338 17 5339
= 70 394
imp 5802 89
all 5803
imp 5804 89
imp 944 2602
imp 3838 5806
all 5807
spec 1158 5 2929
spec 5808 1 5809
spec 1156 142 5810
imp 5308 5165
imp 5812 89
imp 5813 89
imp 1966 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
= 4285 394
imp 5823 89
all 5824
imp 5825 89
= 3016 4160
imp 5827 89
all 5828
imp 5829 89
+ 4165 394
= 17 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5830 5836
imp 5837 89
imp 5838 89
imp 5503 5839
imp 5840 89
imp 5841 89
imp 1966 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5680 1154
imp 5850 5851
imp 5826 5852
= 4415 542
imp 5854 89
all 5855
imp 5856 89
= 592 4257
imp 5858 89
all 5859
imp 5860 89
+ 4262 142
= 17 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5861 5867
imp 5868 89
imp 5869 89
imp 5559 5870
imp 5871 89
imp 5872 89
imp 1966 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 4060 4127
all 5882
all 5883
imp 5884 4079
imp 5885 89
imp 5886 89
imp 1966 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 944
imp 5881 5896
imp 5857 5897
all 5898
= 4441 127
imp 5900 89
all 5901
imp 5902 89
= 184 3257
imp 5904 89
all 5905
imp 5906 89
imp 5907 4225
all 5908
all 5909
* 5579 5
s 5911
= 592 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 142
= 17 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 89
imp 5910 5926
imp 5927 89
imp 5928 89
imp 1966 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 5615
imp 5903 5938
all 5939
all 5940
spec 5639 394 5640
spec 5941 127 5942
spec 5899 5 5943
spec 5853 1 5944
mp 5648 5945 2929
mp 5822 5946 2929
mp 5798 5947 2929
mp 944 5811 5948
spec 396 17 2929
spec 5768 1 2929
mp 5798 5951 2929
mp 2553 5950 5952
intro 5953
mp 398 5949 5954
mp 5805 2929 5955
intro 5956
gen 5957
mp 5800 5801 5958
intro 5959
dne 5960
intro 5961
gen 5962
intro 5963
mp 2505 5787 5964
intro 5965
intro 5966
intro 5967
intro 5968
intro 5969
gen 5970
gen 5971
gen 5972
gen 5973
gen 5974
mp 2517 5284 5975
intro 5976
spec 5338 1 5339
= 3016 2472
imp 5979 89
all 5980
imp 5981 89
+ 2477 394
= 17 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
imp 5990 89
imp 2695 5991
imp 5992 89
imp 5993 89
imp 1966 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
* 542 127
s 6003
+ 6004 1
= 6005 2472
imp 6006 89
all 6007
imp 6008 89
+ 2477 6003
= 17 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
imp 6017 89
imp 2695 6018
imp 6019 89
imp 6020 89
imp 1966 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
* 549 142
s 6030
+ 6031 1
= 6032 4065
imp 6033 89
all 6034
imp 6035 89
+ 4070 6030
= 17 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
imp 6044 89
imp 4063 6045
imp 6046 89
imp 6047 89
imp 1966 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
= 761 1
imp 4090 6057
imp 6056 6058
= 592 4160
imp 6060 89
all 6061
imp 6062 89
+ 4165 142
= 17 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6063 6069
imp 6070 89
imp 6071 89
imp 4157 6072
imp 6073 89
imp 6074 89
imp 1966 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 4185 119
imp 6083 6084
all 6085
imp 4228 2270
imp 6087 89
imp 6088 89
imp 1966 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 4239 119
imp 6097 6098
all 6099
all 6100
spec 2286 542 2929
spec 6101 142 6102
spec 6086 268 6103
spec 6059 17 6104
imp 541 4033
all 6106
all 6107
* 313 5
s 6109
= 6032 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 6030
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
imp 6123 89
imp 6108 6124
imp 6125 89
imp 6126 89
imp 1966 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
+ 949 549
= 184 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 4033
all 6141
all 6142
* 549 127
s 6144
+ 6145 1
+ 896 394
s 6147
* 6148 5
s 6149
= 6146 6150
imp 6151 89
all 6152
imp 6153 89
* 1 6150
+ 6155 6144
= 17 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6154 6161
imp 6162 89
imp 6163 89
imp 6143 6164
imp 6165 89
imp 6166 89
imp 1966 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 5017 6175
+ 956 542
= 184 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 4127
all 6182
all 6183
* 720 127
s 6185
+ 6186 1
+ 903 142
s 6188
* 6189 5
s 6190
= 6187 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 6185
= 17 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
imp 6204 89
imp 6184 6205
imp 6206 89
imp 6207 89
imp 1966 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
imp 5722 6216
all 6217
= 3054 4065
imp 6219 89
all 6220
imp 6221 89
+ 4070 542
= 17 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
imp 6230 89
imp 5308 6231
imp 6232 89
imp 6233 89
imp 1966 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 713 4225
all 6243
all 6244
imp 6245 2066
imp 6246 89
imp 6247 89
imp 1966 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
+ 3257 542
= 184 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 4225
all 6262
all 6263
+ 949 142
s 6265
* 6266 5
s 6267
= 2328 6268
imp 6269 89
all 6270
imp 6271 89
* 1 6268
+ 6273 2326
= 17 6274
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
imp 6272 6279
imp 6280 89
imp 6281 89
imp 6264 6282
imp 6283 89
imp 6284 89
imp 1966 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6256 6293
all 6294
all 6295
imp 5514 6296
imp 713 4320
all 6298
all 6299
imp 6300 2066
imp 6301 89
imp 6302 89
imp 1966 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 2322 4320
all 6312
all 6313
imp 6314 2346
imp 6315 89
imp 6316 89
imp 1966 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6311 6325
all 6326
all 6327
imp 5722 6328
all 6329
spec 2363 542 2929
spec 6330 394 6331
spec 6297 127 6332
mp 6242 6333 2929
spec 6218 5 6334
spec 6176 1 6335
mp 5300 6336 2929
subst 6135 505 142 2929 6337
mp 6029 6105 6338
mp 6002 6339 2929
= 268 268
= 1620 761
imp 6342 89
spec 6343 1 2929
refl 268
law 6345
mp 6341 6344 6346
intro 6347
subst 2461 268 17 6340 6348
mp 1645 2929 6349
intro 6350
gen 6351
mp 5302 5978 6352
intro 6353
dne 6354
mp 272 2929 6355
intro 6356
gen 6357
mp 146 2929 6358
intro 6359
dne 6360
intro 6361
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
gen 6367
gen 6368
mp 2420 5977 6369
intro 6370
imp 2082 2303
all 6372
all 6373
imp 6374 2184
imp 6375 89
imp 6376 89
imp 1966 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
+ 720 2078
= 184 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 2303
all 6391
all 6392
+ 542 591
s 6394
* 6395 5
s 6396
= 2328 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 2326
= 17 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
imp 6410 89
imp 6393 6411
imp 6412 89
imp 6413 89
imp 1966 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6385 6422
all 6423
imp 2359 6424
all 6425
imp 1970 2215
all 6427
all 6428
imp 6429 2157
imp 6430 89
imp 6431 89
imp 1966 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
+ 549 0
= 184 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 2215
all 6446
all 6447
s 751
+ 6449 1
+ 394 0
s 6451
* 6452 5
s 6453
= 6450 6454
imp 6455 89
all 6456
imp 6457 89
* 1 6454
+ 6459 751
= 17 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 89
imp 6448 6468
imp 6469 89
imp 6470 89
imp 1966 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6440 6479
all 6480
ind 2359
+ 720 0
= 184 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 2303
all 6488
all 6489
+ 542 0
s 6491
* 6492 5
s 6493
= 695 6494
imp 6495 89
all 6496
imp 6497 89
* 1 6494
+ 6499 127
= 17 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6498 6505
imp 6506 89
imp 6507 89
imp 6490 6508
imp 6509 89
imp 6510 89
imp 1966 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
= 1 69
imp 1970 2303
all 6521
all 6522
imp 6523 2157
imp 6524 89
imp 6525 89
imp 1966 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 1203
spec 2170 127 2929
spec 6535 1 6536
mp 6440 6537 2929
refl 1
law 6539
subst 1205 1 51 6538 6540
spec 53 5 2929
subst 1424 51 1 6541 6542
refl 59
law 6544
subst 6520 59 5 6543 6545
imp 541 2303
all 6547
all 6548
= 3016 6110
imp 6550 89
all 6551
imp 6552 89
+ 6115 394
= 17 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 89
imp 6549 6562
imp 6563 89
imp 6564 89
imp 1966 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
+ 17 0
+ 127 0
= 1 6575
add0 17
law 6577
refl 6574
law 6579
subst 6576 6574 17 6578 6580
subst 6573 17 6574 6581 2929
subst 6519 5 59 6546 6582
intro 6583
gen 6584
mp 6481 6482 6585
* 1 394
= 5 6587
imp 6588 89
imp 2454 6589
imp 6590 89
imp 6591 89
all 6592
= 184 2470
imp 6594 89
all 6595
imp 6596 89
imp 6597 2440
all 6598
all 6599
* 948 5
s 6601
= 695 6602
imp 6603 89
all 6604
imp 6605 89
* 1 6602
+ 6607 127
= 17 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6606 6613
imp 6614 89
imp 6615 89
imp 6600 6616
imp 6617 89
imp 6618 89
imp 1966 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
* 1 542
= 5 6628
imp 6629 89
imp 5798 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6627 6635
imp 2082 2692
all 6637
all 6638
imp 6639 2184
imp 6640 89
imp 6641 89
imp 1966 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
* 1 549
= 5 6651
imp 6652 89
imp 5017 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
imp 6650 6658
all 6659
spec 2256 142 2929
spec 6660 5 6661
spec 6636 1 6662
mp 6385 6663 2929
+ 896 2470
= 184 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 2440
all 6670
all 6671
* 542 142
s 6673
+ 6674 1
+ 549 593
s 6676
* 6677 5
s 6678
= 6675 6679
imp 6680 89
all 6681
imp 6682 89
* 1 6679
+ 6684 6673
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6683 6690
imp 6691 89
imp 6692 89
imp 6672 6693
imp 6694 89
imp 6695 89
imp 1966 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
+ 903 3417
= 184 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 2692
all 6710
all 6711
s 6386
* 6713 5
s 6714
= 695 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 127
= 17 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
imp 6728 89
imp 6712 6729
imp 6730 89
imp 6731 89
imp 1966 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
* 268 394
* 761 542
= 6742 1
* 127 6587
* 142 2126
= 6745 1620
subst 1399 5 6587 2929 4716
refl 6744
law 6748
subst 6746 6587 5 6747 6749
* 1 2086
= 1 6745
= 6745 1
* 2246 394
* 5 142
* 6755 1
* 5 1620
= 6756 6757
spec 86 1 2929
spec 85 127 6759
spec 6758 394 6760
= 6742 6628
= 1620 4755
spec 66 127 2929
spec 6763 1 6764
refl 6741
law 6766
subst 6762 268 2246 6765 6767
= 1 6742
* 761 1
* 142 59
= 6770 6771
* 1586 1
* 394 59
= 6773 6774
all 6775
spec 86 127 2929
spec 6776 1 6777
spec 6772 394 6778
subst 6769 6741 6744 6779 6767
subst 6753 6741 6754 6768 6780
subst 6753 6754 6751 6761 6781
subst 6752 6744 6751 6782 6749
subst 6743 6754 6751 6761 6768
subst 6743 6751 6744 6783 6784
subst 6743 6744 163 6750 6785
imp 541 2692
all 6787
all 6788
* 6030 896
s 6790
+ 6791 1
= 6792 6110
imp 6793 89
all 6794
imp 6795 89
+ 6115 6790
= 17 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6796 6802
imp 6803 89
imp 6804 89
imp 6789 6805
imp 6806 89
imp 6807 89
imp 1966 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
s 148
+ 142 183
+ 394 127
s 6819
= 6820 1
+ 17 142
+ 51 6822
+ 394 313
= 1 6824
= 6824 1
+ 51 17
+ 142 6827
+ 51 127
+ 394 6829
= 6830 1
+ 51 148
+ 51 6819
= 6833 246
+ 1 394
= 2518 6835
spec 15 142 2929
spec 6836 17 6837
refl 6832
law 6839
subst 6834 148 6822 6838 6840
+ 394 246
+ 51 2518
= 6842 6843
+ 542 8
+ 5 2669
= 6845 6846
all 6847
spec 34 142 2929
spec 6848 51 6849
spec 6844 17 6850
subst 6831 6832 6823 6841 6851
= 6824 2518
= 313 1
+ 17 51
+ 1 127
= 128 6856
spec 15 17 2929
spec 6857 51 6858
+ 127 51
= 1 6860
= 6860 1
s 6574
s 6575
= 6864 208
refl 6863
law 6866
subst 6865 6574 17 6578 6867
addS 17 0
law 6869
subst 6862 6863 183 6868 6870
refl 6855
law 6872
subst 6861 6855 183 6871 6873
subst 6854 6855 6827 6859 6874
refl 6818
law 6876
subst 6853 183 6827 6875 6877
subst 6826 6828 6823 6852 6878
subst 6825 6818 6823 6879 6877
+ 6822 51
+ 127 394
+ 6882 51
= 6883 1
+ 51 142
+ 17 6885
+ 127 246
+ 51 128
= 6887 6888
+ 142 8
+ 5 143
= 6890 6891
all 6892
spec 34 17 2929
spec 6893 51 6894
spec 6889 142 6895
+ 142 51
+ 17 6897
+ 394 51
+ 127 6899
= 6900 128
spec 6836 51 6837
refl 6898
law 6903
subst 6901 6897 6885 6902 6904
+ 6882 1
+ 127 2518
= 6906 6907
+ 142 5
+ 6909 1
= 6910 6890
all 6911
spec 23 17 2929
spec 6912 142 6913
spec 6908 51 6914
subst 6884 6898 6886 6905 6915
subst 6884 6886 6823 6896 6916
s 6822
= 1 6883
+ 6822 0
s 6920
+ 6882 0
s 6922
= 6923 208
add0 6822
law 6925
refl 6921
law 6927
subst 6924 6920 6822 6926 6928
addS 6822 0
law 6930
subst 6884 6921 6918 6929 6931
refl 6881
law 6933
subst 6919 6881 6918 6932 6934
= 6820 208
refl 6817
law 6937
subst 6936 148 6822 6838 6938
subst 6821 6918 6881 6935 6939
subst 6821 6881 6823 6917 6940
subst 6821 6823 6818 6880 6941
+ 896 549
= 184 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 2440
all 6948
all 6949
+ 549 394
s 6951
* 6952 5
s 6953
= 6005 6954
imp 6955 89
all 6956
imp 6957 89
* 1 6954
+ 6959 6003
= 17 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
imp 6967 89
imp 6950 6968
imp 6969 89
imp 6970 89
imp 1966 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
+ 903 720
= 184 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 2692
all 6985
all 6986
s 2318
* 6988 5
s 6989
= 695 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 127
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
imp 7003 89
imp 6987 7004
imp 7005 89
imp 7006 89
imp 1966 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
s 6980
= 184 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 2692
all 7021
all 7022
* 127 896
s 7024
+ 7025 1
s 6988
* 7027 5
s 7028
= 7026 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 7024
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
imp 7042 89
imp 7023 7043
imp 7044 89
imp 7045 89
imp 1966 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7015 7054
imp 2082 4033
all 7056
all 7057
= 5683 2091
imp 7059 89
all 7060
imp 7061 89
+ 2096 5681
= 17 7063
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 7062 7068
imp 7069 89
imp 7070 89
imp 7058 7071
imp 7072 89
imp 7073 89
imp 1966 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 5335 7082
all 7083
spec 2119 394 2929
spec 7084 148 7085
spec 7055 268 7086
= 6146 6990
imp 7088 89
all 7089
imp 7090 89
+ 6995 6144
= 17 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7091 7097
imp 7098 89
imp 7099 89
imp 6987 7100
imp 7101 89
imp 7102 89
imp 1966 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 5798 7111
spec 7112 1 2929
mp 2454 7113 2929
mp 6979 7087 7114
subst 6816 6817 6818 6942 7115
subst 6740 6741 163 6786 7116
intro 7117
mp 6588 2929 2929
intro 7119
intro 7120
mp 6590 2929 7121
intro 7122
dne 7123
mp 6588 7118 7124
intro 7125
mp 2454 2929 2929
intro 7127
intro 7128
mp 6590 2929 7129
intro 7130
dne 7131
mp 2454 7126 7132
intro 7133
mp 6591 7134 2929
mp 6704 2929 7135
intro 7136
gen 7137
mp 6593 6664 7138
intro 7139
dne 7140
intro 7141
gen 7142
intro 7143
gen 7144
mp 6426 6586 7145
intro 7146
gen 7147
gen 7148
gen 7149
mp 2364 6371 7150
intro 7151
imp 6597 2215
all 7153
all 7154
= 592 6602
imp 7156 89
all 7157
imp 7158 89
+ 6607 142
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 7155 7168
imp 7169 89
imp 7170 89
imp 1966 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7155 6616
imp 7180 89
imp 7181 89
imp 1966 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 119
imp 7179 7191
all 7192
all 7193
imp 2285 7194
all 7195
imp 1970 2062
all 7197
all 7198
= 592 1953
imp 7200 89
all 7201
imp 7202 89
+ 1958 142
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7203 7209
imp 7210 89
imp 7211 89
imp 7199 7212
imp 7213 89
imp 7214 89
imp 1966 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7199 2157
imp 7224 89
imp 7225 89
imp 1966 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 119
imp 7223 7235
all 7236
all 7237
ind 2285
imp 6440 1203
spec 2170 17 2929
spec 7240 1 7241
mp 7234 7242 2929
subst 1205 1 51 7243 6540
spec 7240 5 7241
mp 7223 7245 2929
subst 768 51 1 7244 7246
intro 7247
intro 7248
gen 7249
gen 7250
mp 7238 7239 7251
imp 2371 2540
imp 7253 89
imp 7254 89
imp 1966 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
= 17 4755
imp 7264 89
imp 7263 7265
imp 7266 89
imp 7267 89
all 7268
imp 5423 2303
all 7270
all 7271
= 695 5430
imp 7273 89
all 7274
imp 7275 89
+ 5435 127
= 17 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
imp 7284 89
imp 7272 7285
imp 7286 89
imp 7287 89
imp 1966 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 2497 6589
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7296 7301
imp 2082 2440
all 7303
all 7304
imp 7305 2184
imp 7306 89
imp 7307 89
imp 1966 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 2751 6630
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7316 7321
all 7322
spec 2256 127 2929
spec 7323 17 7324
spec 7302 5 7325
mp 7179 7326 2929
= 17 6587
imp 7328 89
imp 2497 7329
imp 7330 89
imp 7331 89
all 7332
= 592 5430
imp 7334 89
all 7335
imp 7336 89
+ 5435 142
= 17 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 89
imp 7272 7346
imp 7347 89
imp 7348 89
imp 1966 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 5467 2440
all 7358
all 7359
= 695 5475
imp 7361 89
all 7362
imp 7363 89
+ 5480 127
= 17 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7364 7370
imp 7371 89
imp 7372 89
imp 7360 7373
imp 7374 89
imp 7375 89
imp 1966 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 5319 6630
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7384 7389
spec 6660 127 6661
spec 7390 5 7391
mp 7357 7392 2929
= 127 17
* 17 542
= 7395 1
mp 7328 2929 2929
intro 7397
intro 7398
mp 7330 2929 7399
intro 7400
dne 7401
subst 1501 17 6587 7402 3734
= 7395 6628
imp 2469 5139
imp 7405 89
imp 7406 89
imp 1966 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
= 3016 4065
imp 7416 89
all 7417
imp 7418 89
+ 4070 394
= 17 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7419 7425
imp 7426 89
imp 7427 89
imp 5308 7428
imp 7429 89
imp 7430 89
imp 1966 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 5319 768
imp 7439 7440
imp 5503 6072
imp 7442 89
imp 7443 89
imp 1966 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 5514 119
imp 7452 7453
all 7454
spec 7455 5 2929
spec 7441 1 7456
= 127 1971
imp 7458 89
imp 7415 7459
mp 7415 2929 2929
intro 7461
intro 7462
mp 7460 2929 7463
intro 7464
dne 7465
mp 7415 7457 7466
mp 2497 2929 2929
intro 7468
intro 7469
mp 7330 2929 7470
intro 7471
dne 7472
mp 2497 7467 7473
refl 1971
law 7475
subst 7404 5 1 7474 7476
subst 7396 6587 17 7403 7477
mp 7458 2929 2929
intro 7479
intro 7480
mp 7460 2929 7481
intro 7482
dne 7483
subst 3508 1971 17 7478 7484
mp 7394 2929 7485
intro 7486
gen 7487
mp 7333 7393 7488
intro 7489
dne 7490
mp 37 2929 7491
intro 7492
gen 7493
mp 7269 7327 7494
intro 7495
dne 7496
intro 7497
intro 7498
gen 7499
gen 7500
intro 7501
gen 7502
mp 7196 7252 7503
gen 7504
mp 2287 7152 7505
intro 7506
imp 7269 89
= 127 6587
imp 7509 89
imp 2497 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
* 593 17
s 7516
= 7 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 5
= 127 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
imp 7530 89
all 7531
= 394 348
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 337 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
all 7542
spec 365 5 2929
spec 7543 1 7544
spec 363 127 7545
= 142 6628
imp 7547 89
imp 5319 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
spec 7551 1 2929
= 142 1959
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 1957 7559
imp 7560 89
= 542 348
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 337 7566
imp 7567 89
= 542 2295
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 2294 7573
imp 7574 89
imp 7568 7575
imp 2368 7576
all 7577
all 7578
= 184 2373
imp 7580 89
all 7581
imp 7582 89
+ 2378 17
= 142 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 89
imp 7579 7592
imp 7593 89
imp 7594 89
imp 7561 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
spec 2495 17 2929
* 51 17
s 7602
= 846 7603
imp 7604 89
all 7605
imp 7606 89
* 1 7603
+ 7608 51
= 127 7609
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 7607 7614
imp 7615 89
* 1974 142
s 7617
= 2202 7618
imp 7619 89
all 7620
imp 7621 89
* 1 7618
+ 7623 2200
= 394 7624
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7622 7629
imp 7630 89
imp 2036 7631
imp 2199 7632
all 7633
all 7634
imp 7635 7531
imp 7636 89
imp 7637 89
imp 7616 7638
imp 7639 89
spec 7598 5 2929
mp 7616 2929 2929
= 695 3417
imp 7643 89
all 7644
imp 7645 89
= 7 414
imp 7647 89
all 7648
imp 7649 89
* 1 414
+ 7651 5
= 542 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
* 1072 394
s 7660
= 2290 7661
imp 7662 89
all 7663
imp 7664 89
* 1 7661
+ 7666 2288
= 542 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7665 7672
imp 7673 89
imp 7659 7674
imp 7646 7675
* 1974 542
s 7677
= 2427 7678
imp 7679 89
all 7680
imp 7681 89
* 1 7678
+ 7683 2425
= 549 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
imp 7682 7689
imp 7690 89
imp 558 7691
imp 5467 7692
all 7693
spec 7694 5 2929
spec 7676 1 7695
= 4285 2470
imp 7697 89
all 7698
imp 7699 89
= 4415 5
imp 7701 89
all 7702
imp 7703 89
= 695 5
imp 7705 89
all 7706
imp 7707 89
imp 7704 7708
imp 3400 7709
= 592 17
imp 7711 89
all 7712
imp 7713 89
imp 123 3203
imp 7714 7715
all 7716
spec 140 6 2929
spec 7717 542 7718
spec 7710 2078 7719
mp 2199 7720 2929
spec 117 542 2929
mp 7700 7721 7722
mp 6597 7696 7723
mp 2036 7724 2929
intro 7725
intro 7726
gen 7727
gen 7728
mp 7635 2929 7729
mp 7530 7730 2929
intro 7731
mp 7637 7642 7732
intro 7733
mp 7640 7641 7734
intro 7735
mp 7600 7601 7736
intro 7737
mp 2497 2929 7738
* 948 17
s 7740
= 2128 7741
imp 7742 89
all 7743
imp 7744 89
* 1 7741
+ 7746 2126
= 127 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7745 7752
imp 7753 89
= 592 7741
imp 7755 89
all 7756
imp 7757 89
+ 7746 142
= 127 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
* 3482 127
s 7767
= 3016 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 394
= 142 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
= 7 7768
imp 7782 89
all 7783
imp 7784 89
+ 7773 5
= 142 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 3508
imp 7781 7794
* 3574 142
s 7796
= 184 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 17
= 394 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
= 7 7797
imp 7811 89
all 7812
imp 7813 89
+ 7802 5
= 394 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7814 7820
imp 7821 89
imp 7822 119
imp 7810 7823
all 7824
= 184 414
imp 7826 89
all 7827
imp 7828 89
+ 7651 17
= 542 7830
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7829 7835
imp 7836 89
imp 7659 119
imp 7837 7838
all 7839
all 7840
= 549 492
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 490 7846
imp 7847 89
= 549 647
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 646 7853
imp 7854 89
imp 7855 119
imp 7848 7856
all 7857
all 7858
all 7859
spec 660 17 2929
spec 7860 5 7861
spec 7841 591 7862
spec 7825 127 7863
spec 7795 6587 7864
mp 7766 7865 2929
* 2078 127
s 7867
= 7 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 5
= 142 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
= 2049 7768
imp 7882 89
all 7883
imp 7884 89
+ 7773 2047
= 142 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7885 7891
imp 7892 89
imp 7881 7893
imp 3449 7894
imp 6597 7632
all 7896
spec 7897 142 2929
spec 7895 1 7898
mp 3445 7899 3471
mp 7530 7900 2929
mp 7754 7866 7901
mp 7509 7739 7902
intro 7903
mp 7512 7554 7904
intro 7905
mp 7553 2929 7906
intro 7907
gen 7908
mp 7532 7546 7909
intro 7910
dne 7911
intro 7912
mp 2183 2929 2929
intro 7914
intro 7915
mp 2185 2929 7916
intro 7917
dne 7918
mp 2183 7913 7919
intro 7920
mp 2085 2929 2929
intro 7922
intro 7923
mp 2185 2929 7924
intro 7925
dne 7926
mp 2085 7921 7927
intro 7928
mp 2186 2929 2929
intro 7930
intro 7931
mp 2188 2929 7932
intro 7933
dne 7934
mp 2186 7929 7935
intro 7936
mp 1966 2929 2929
intro 7938
intro 7939
mp 2188 2929 7940
intro 7941
dne 7942
mp 1966 7937 7943
intro 7944
mp 2189 7945 2929
mp 7515 2929 7946
intro 7947
gen 7948
mp 2191 2929 7949
intro 7950
dne 7951
mp 7508 2929 7952
intro 7953
gen 7954
mp 2194 2929 7955
intro 7956
dne 7957
intro 7958
gen 7959
gen 7960
gen 7961
mp 2257 7507 7962
intro 7963
= 17 51
= 592 7603
imp 7966 89
all 7967
imp 7968 89
+ 7608 142
= 127 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7969 7975
imp 7976 89
= 7 7603
imp 7978 89
all 7979
imp 7980 89
+ 7608 5
= 127 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7981 7987
imp 7988 89
imp 7989 3668
imp 7977 7990
* 51 127
s 7992
= 184 7993
imp 7994 89
all 7995
imp 7996 89
* 1 7993
+ 7998 17
= 142 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7997 8004
imp 8005 89
= 7 7993
imp 8007 89
all 8008
imp 8009 89
+ 7998 5
= 142 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 119
imp 8006 8019
all 8020
= 542 492
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 490 8026
imp 8027 89
= 542 647
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 646 8033
imp 8034 89
imp 8035 119
imp 8028 8036
all 8037
all 8038
all 8039
spec 660 5 2929
spec 8040 1 8041
spec 658 0 8042
spec 8021 17 8043
spec 7991 51 8044
mp 2156 8045 2929
mp 1966 8046 2929
intro 8047
mp 2156 2929 2929
intro 8049
intro 8050
mp 2158 2929 8051
intro 8052
dne 8053
mp 2156 8048 8054
intro 8055
mp 2144 2929 2929
intro 8057
intro 8058
mp 2158 2929 8059
intro 8060
dne 8061
mp 2144 8056 8062
intro 8063
mp 2159 2929 2929
intro 8065
intro 8066
mp 2161 2929 8067
intro 8068
dne 8069
mp 2159 8064 8070
intro 8071
mp 2161 2929 7940
intro 8073
dne 8074
mp 1966 8072 8075
intro 8076
mp 2162 8077 2929
mp 7965 2929 8078
intro 8079
gen 8080
mp 2164 2929 8081
intro 8082
dne 8083
mp 1201 2929 8084
intro 8085
gen 8086
mp 2167 2929 8087
intro 8088
dne 8089
intro 8090
gen 8091
gen 8092
mp 2171 7964 8093
intro 8094
imp 2195 89
all 8096
imp 8097 89
imp 2123 8098
all 8099
imp 2168 89
all 8101
imp 8102 89
ind 2123
spec 8101 51 2929
spec 2005 1 2929
mp 2005 8105 8106
intro 8107
mp 8103 8104 8108
imp 7190 89
all 8110
imp 8111 89
spec 8110 2552 2929
* 127 542
s 8114
+ 8115 1
= 8116 6602
imp 8117 89
all 8118
imp 8119 89
+ 6607 8114
= 17 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8120 8126
imp 8127 89
imp 8128 89
imp 7155 8129
imp 8130 89
imp 8131 89
imp 1966 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 2245 8140
* 127 549
s 8142
+ 8143 1
= 8144 2091
imp 8145 89
all 8146
imp 8147 89
+ 2096 8142
= 17 8149
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 8148 8154
imp 8155 89
imp 8156 89
imp 6374 8157
imp 8158 89
imp 8159 89
imp 1966 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 2317 8168
all 8169
spec 2119 17 2929
spec 8170 5 8171
spec 8141 1 8172
mp 2077 8173 2929
mp 2116 8113 8174
intro 8175
mp 8112 2929 8176
intro 8177
gen 8178
mp 2122 2929 8179
intro 8180
dne 8181
intro 8182
gen 8183
mp 8100 8109 8184
gen 8185
mp 2125 8095 8186
intro 8187
* 142 542
s 8189
+ 8190 1
= 8191 6602
imp 8192 89
all 8193
imp 8194 89
+ 6607 8189
= 17 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8195 8201
imp 8202 89
imp 8203 89
imp 7155 8204
imp 8205 89
imp 8206 89
imp 1966 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
* 394 549
s 8216
+ 8217 1
= 8218 5430
imp 8219 89
all 8220
imp 8221 89
+ 5435 8216
= 17 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 89
imp 7272 8231
imp 8232 89
imp 8233 89
imp 1966 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 1041 355
imp 5423 8243
all 8244
all 8245
imp 8246 89
imp 8230 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 558 355
imp 5467 8255
all 8256
all 8257
imp 8258 89
imp 7372 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
= 896 722
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
imp 719 8272
imp 8273 89
imp 8274 355
imp 713 8275
all 8276
all 8277
imp 8278 89
imp 709 8279
imp 8280 89
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
all 8285
imp 8286 89
all 8287
all 8288
spec 745 5 2929
spec 8289 1 8290
spec 743 313 8291
spec 8267 945 8292
* 542 720
s 8294
+ 8295 1
= 8296 5475
imp 8297 89
all 8298
imp 8299 89
+ 5480 8294
= 17 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 7360 8309
imp 8310 89
imp 8311 89
imp 1966 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 5525 2692
all 8321
all 8322
* 549 896
s 8324
+ 8325 1
= 8326 5531
imp 8327 89
all 8328
imp 8329 89
+ 5536 8324
= 17 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 8338 89
imp 8323 8339
imp 8340 89
imp 8341 89
imp 1966 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
= 127 1959
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
imp 1957 8355
imp 8356 89
= 394 2432
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 2431 8362
imp 8363 89
imp 7539 8364
imp 5467 8365
all 8366
all 8367
= 127 8301
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8300 8373
imp 8374 89
imp 8375 89
imp 8368 8376
imp 8377 89
imp 8378 89
imp 8357 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
spec 8348 5 2929
spec 8382 1 2929
= 846 7993
imp 8387 89
all 8388
imp 8389 89
+ 7998 51
= 142 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
= 246 2078
imp 8399 89
all 8400
imp 8401 89
= 246 2470
imp 8403 89
all 8404
imp 8405 89
= 7 863
imp 8407 89
all 8408
imp 8409 89
+ 868 5
= 394 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8410 8416
imp 8417 89
imp 8418 7989
imp 8406 8419
spec 8245 0 2929
spec 8420 51 8421
spec 250 394 2929
mp 8402 8422 8423
mp 8398 8424 2929
mp 1966 2929 8425
= 5 549
imp 8427 89
* 1974 394
s 8429
= 2290 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 2288
= 542 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
+ 1974 1
= 8444 3417
imp 8445 89
all 8446
imp 8447 89
= 1273 4158
imp 8449 89
all 8450
imp 8451 89
* 1072 542
s 8453
= 7 8454
imp 8455 89
all 8456
imp 8457 89
* 1 8454
+ 8459 5
= 549 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8458 8465
imp 8466 89
* 1072 142
s 8468
= 7 8469
imp 8470 89
all 8471
imp 8472 89
* 1 8469
+ 8474 5
= 394 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8467 8482
imp 8452 8483
* 1 720
imp 729 1041
imp 5525 8486
all 8487
spec 8488 6 2929
spec 8484 8485 8489
= 1273 6
imp 8491 89
all 8492
imp 8493 89
imp 7708 8494
spec 190 6 2929
spec 8495 549 8496
mp 2368 8497 2929
mp 8448 8490 8498
= 695 896
imp 8500 89
all 8501
imp 8502 89
= 2427 8454
imp 8504 89
all 8505
imp 8506 89
+ 8459 2425
= 549 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 1068 8515
imp 8503 8516
* 1974 549
s 8518
= 2679 8519
imp 8520 89
all 8521
imp 8522 89
* 1 8519
+ 8524 2677
= 720 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8523 8530
imp 8531 89
imp 729 8532
imp 4060 8533
all 8534
spec 8535 5 2929
spec 8517 1 8536
mp 2368 8537 2929
all 8488
imp 5583 2022
all 8540
all 8541
= 695 4158
imp 8543 89
all 8544
imp 8545 89
imp 654 1068
imp 8546 8547
imp 8542 8548
s 956
= 184 8550
imp 8551 89
all 8552
imp 8553 89
* 183 896
s 8555
= 7 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 5
= 903 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
imp 8569 729
imp 8554 8570
all 8571
all 8572
imp 1041 729
imp 5525 8574
imp 8573 8575
all 8576
* 183 903
s 8578
= 7 8579
imp 8580 89
all 8581
imp 8582 89
* 1 8579
+ 8584 5
= 949 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
imp 8592 2021
imp 541 8593
all 8594
all 8595
imp 558 2021
imp 2029 8597
imp 8596 8598
all 8599
all 8600
* 183 949
s 8602
= 7 8603
imp 8604 89
all 8605
imp 8606 89
* 1 8603
+ 8608 5
= 956 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8607 8614
imp 8615 89
= 903 551
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 548 8621
imp 8622 89
imp 8616 8623
imp 541 8624
all 8625
all 8626
= 720 673
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 671 8632
imp 8633 89
imp 8634 8569
imp 2029 8635
imp 8627 8636
all 8637
all 8638
all 8639
imp 3266 558
imp 541 8641
all 8642
all 8643
imp 2036 8592
imp 2029 8645
imp 8644 8646
all 8647
all 8648
all 8649
all 8650
= 3270 2014
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 2012 8656
imp 8657 89
imp 8658 558
imp 541 8659
all 8660
all 8661
= 956 551
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 548 8667
imp 8668 89
imp 2036 8669
imp 2029 8670
imp 8662 8671
all 8672
all 8673
all 8674
all 8675
all 8676
spec 2045 394 2929
spec 8677 142 8678
spec 8651 127 8679
spec 8640 17 8680
spec 8601 2470 8681
spec 8577 5 8682
spec 8549 1 8683
mp 8539 8684 2929
mp 5423 8685 2929
mp 355 8686 2929
mp 1041 8538 8687
mp 8443 8499 8688
intro 8689
= 25 720
imp 8691 89
all 8692
imp 8693 89
imp 769 7708
imp 136 8695
spec 225 5 2929
spec 8696 549 8697
= 695 6
imp 8699 89
all 8700
imp 8701 89
imp 8702 136
spec 282 5 2929
spec 8703 549 8704
mp 5423 8705 2929
mp 8694 8698 8706
mp 8428 8707 2929
mp 2368 8690 8708
mp 2302 2929 8709
intro 8710
* 17 903
s 8712
+ 8713 1
* 3122 142
s 8715
= 8714 8716
imp 8717 89
all 8718
imp 8719 89
* 1 8716
+ 8721 8712
= 394 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
subst 1399 5 549 2929 4716
* 5587 142
s 8731
= 2427 8732
imp 8733 89
all 8734
imp 8735 89
* 1 8732
+ 8737 2425
= 394 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
imp 8736 8743
imp 8744 89
* 3417 127
s 8746
= 7 8747
imp 8748 89
all 8749
imp 8750 89
* 1 8747
+ 8752 5
= 142 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8751 8758
imp 8759 89
= 3456 8747
imp 8761 89
all 8762
imp 8763 89
+ 8752 549
= 142 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8764 8770
imp 8771 89
+ 3417 1
* 4158 142
s 8774
= 8773 8775
imp 8776 89
all 8777
imp 8778 89
* 1 8775
+ 8780 720
= 394 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8779 8786
imp 8787 89
= 7 8775
imp 8789 89
all 8790
imp 8791 89
+ 8780 5
= 394 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
= 549 1
imp 8800 8801
imp 8788 8802
* 4255 394
s 8804
= 184 8805
imp 8806 89
all 8807
imp 8808 89
* 1 8805
+ 8810 17
= 542 8811
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 8809 8816
imp 8817 89
= 7 8805
imp 8819 89
all 8820
imp 8821 89
+ 8810 5
= 542 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8822 8828
imp 8829 89
imp 8830 119
imp 8818 8831
all 8832
imp 1068 119
imp 891 8834
all 8835
all 8836
= 720 492
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 490 8842
imp 8843 89
= 720 647
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 646 8849
imp 8850 89
imp 8851 119
imp 8844 8852
all 8853
all 8854
all 8855
spec 660 127 2929
spec 8856 17 8857
spec 8837 549 8858
spec 8833 542 8859
spec 8803 1 8860
* 3417 394
s 8862
= 3456 8863
imp 8864 89
all 8865
imp 8866 89
* 1 8863
+ 8868 549
= 542 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8867 8874
imp 8875 89
= 8773 3417
imp 8877 89
all 8878
imp 8879 89
+ 4158 1
= 8881 4158
imp 8882 89
all 8883
imp 8884 89
* 4158 542
s 8886
= 7 8887
imp 8888 89
all 8889
imp 8890 89
* 1 8887
+ 8892 5
= 549 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8891 8898
imp 8899 89
imp 8900 8800
imp 8885 8901
spec 8488 549 2929
spec 8902 542 8903
spec 107 2470 2929
mp 8880 8904 8905
mp 8876 8906 2929
mp 8772 8861 8907
= 184 455
imp 8909 89
all 8910
imp 8911 89
* 1 455
+ 8913 17
= 394 8914
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 8912 8919
imp 8920 89
subst 8921 5 549 2929 2929
mp 8760 8908 8922
subst 8745 542 1 8923 2929
subst 8729 549 5 8730 8924
mp 2302 2929 8925
intro 8926
mp 8428 8711 8927
intro 8928
dne 8929
intro 8930
intro 8931
gen 8932
gen 8933
mp 7272 2929 8934
mp 8230 8935 2929
intro 8936
mp 8233 8426 8937
intro 8938
mp 8236 8386 8939
intro 8940
mp 8384 8385 8941
intro 8942
intro 8943
mp 8246 2929 2929
intro 8945
intro 8946
mp 8248 2929 8947
intro 8948
dne 8949
mp 8246 8944 8950
intro 8951
mp 8230 2929 2929
intro 8953
intro 8954
mp 8248 2929 8955
intro 8956
dne 8957
mp 8230 8952 8958
intro 8959
mp 8249 8960 2929
mp 8350 2929 8961
intro 8962
gen 8963
mp 8251 2929 8964
intro 8965
dne 8966
mp 8320 2929 8967
intro 8968
gen 8969
mp 8254 8293 8970
intro 8971
dne 8972
intro 8973
mp 709 2929 2929
intro 8975
intro 8976
mp 2067 2929 8977
intro 8978
dne 8979
mp 709 8974 8980
intro 8981
mp 2065 2929 2929
intro 8983
intro 8984
mp 2067 2929 8985
intro 8986
dne 8987
mp 2065 8982 8988
intro 8989
mp 2068 2929 2929
intro 8991
intro 8992
mp 2070 2929 8993
intro 8994
dne 8995
mp 2068 8990 8996
intro 8997
mp 2070 2929 7940
intro 8999
dne 9000
mp 1966 8998 9001
intro 9002
mp 2071 9003 2929
mp 8242 2929 9004
intro 9005
gen 9006
mp 2073 2929 9007
intro 9008
dne 9009
mp 8215 2929 9010
intro 9011
gen 9012
mp 2076 2929 9013
intro 9014
dne 9015
intro 9016
gen 9017
gen 9018
gen 9019
mp 2120 8188 9020
intro 9021
imp 927 89
all 9023
imp 2021 89
all 9025
imp 9026 89
= 903 348
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 337 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
all 9037
spec 365 542 2929
spec 9038 394 9039
spec 9027 5 9040
= 184 914
imp 9042 89
all 9043
imp 9044 89
+ 919 17
= 720 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
* 591 720
s 9054
= 7 9055
imp 9056 89
all 9057
imp 9058 89
* 1 9055
+ 9060 5
= 896 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9059 9066
imp 9067 89
= 7 2845
imp 9069 89
all 9070
imp 9071 89
+ 2850 5
= 549 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9072 9078
imp 9079 89
imp 9080 119
imp 2858 9081
= 184 3022
imp 9083 89
all 9084
imp 9085 89
+ 3027 17
= 720 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
imp 9086 9092
imp 9093 89
= 7 3022
imp 9095 89
all 9096
imp 9097 89
+ 3027 5
= 720 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
imp 9098 9104
imp 9105 89
imp 9106 119
imp 9094 9107
all 9108
= 7 1043
imp 9110 89
all 9111
imp 9112 89
+ 1048 5
= 896 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
imp 9121 119
imp 1056 9122
all 9123
all 9124
= 903 492
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
imp 490 9130
imp 9131 89
= 903 647
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 646 9137
imp 9138 89
imp 9139 119
imp 9132 9140
all 9141
all 9142
all 9143
spec 660 394 2929
spec 9144 142 9145
spec 9125 17 9146
spec 9109 1 9147
spec 9082 5 9148
imp 9068 9080
imp 3321 9150
imp 713 8570
all 9152
spec 9153 17 2929
spec 9151 1 9154
mp 2977 9155 2929
mp 927 9156 2929
mp 7659 9149 9157
mp 7837 9158 2929
subst 9068 1 5 9159 2929
mp 9053 2929 9160
intro 9161
gen 9162
mp 9024 9041 9163
intro 9164
dne 9165
intro 9166
intro 9167
intro 9168
gen 9169
gen 9170
gen 9171
gen 9172
gen 9173
gen 9174
gen 9175
mp 2046 9022 9176
intro 9177
= 51 1959
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 1957 9183
imp 9184 89
= 51 348
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 337 9190
imp 9191 89
s 6755
+ 9193 1
= 9194 1976
imp 9195 89
all 9196
imp 9197 89
+ 1981 6755
= 51 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 9198 9204
imp 9205 89
imp 9192 9206
imp 1970 9207
all 9208
all 9209
imp 9185 89
imp 9210 9211
imp 9212 89
imp 9213 89
imp 9185 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
spec 2003 51 2929
s 1233
= 846 9221
imp 9222 89
all 9223
imp 9224 89
* 1 9221
+ 9226 51
= 51 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9225 9232
imp 9233 89
* 183 51
s 9235
= 7 9236
imp 9237 89
all 9238
imp 9239 89
* 1 9236
+ 9241 5
= 51 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9240 9247
imp 9248 89
* 5 127
s 9250
+ 9251 1
* 1974 51
s 9253
= 9252 9254
imp 9255 89
all 9256
imp 9257 89
* 1 9254
+ 9259 9250
= 51 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9258 9265
imp 9266 89
imp 9249 9267
imp 1970 9268
all 9269
all 9270
imp 9234 89
imp 9271 9272
imp 9273 89
imp 9274 89
imp 9234 9275
imp 9276 89
spec 9217 51 2929
+ 845 0
= 9279 9221
spec 9223 0 2929
= 9279 1
+ 51 51
= 1 9221
= 9221 1
= 1 9283
= 9283 1
+ 51 0
s 9288
= 9289 208
add0 51
law 9291
refl 9289
law 9293
subst 9290 9288 51 9292 9294
addS 51 0
law 9296
subst 9287 9289 845 9295 9297
refl 9283
law 9299
subst 9286 9283 845 9298 9300
= 9221 208
spec 56 51 2929
refl 9221
law 9304
subst 9302 1233 51 9303 9305
subst 9285 845 9283 9301 9306
subst 9284 9221 9283 9307 9305
+ 9283 0
add0 9283
law 9310
+ 1 0
= 9279 9312
refl 9279
law 9314
subst 9313 845 9283 9301 9315
subst 9282 9309 9283 9311 9316
subst 9282 9283 9221 9308 9317
mp 9280 9281 9318
intro 9319
mp 9225 2929 9320
* 0 9221
+ 9322 51
= 51 9323
spec 9229 0 2929
= 1 9323
= 9323 1
+ 0 51
spec 3 51 2929
+ 1 51
= 9323 9330
= 9322 1
* 0 9283
spec 49 9283 2929
= 9322 48
refl 9322
law 9336
subst 9335 9221 9283 9307 9337
subst 9332 9333 0 9334 9338
refl 9323
law 9340
subst 9331 9322 0 9339 9341
subst 9327 9328 51 9329 9342
subst 9326 9323 51 9343 9341
mp 9324 9325 9344
intro 9345
mp 9231 9321 9346
intro 9347
mp 9234 2929 9348
= 184 17
imp 9350 89
all 9351
imp 9352 89
spec 196 5 2929
= 2 17
imp 9355 89
all 9356
imp 9357 89
imp 112 7708
imp 3163 9359
spec 7717 0 7718
spec 9360 5 9361
mp 1970 9362 2929
spec 112 5 2929
mp 9358 9363 9364
mp 9353 9354 9365
intro 9366
dne 9367
intro 9368
intro 9369
gen 9370
gen 9371
mp 9271 2929 9372
mp 9234 9373 9348
intro 9374
mp 9274 9349 9375
intro 9376
mp 9277 9278 9377
intro 9378
mp 9219 9220 9379
intro 9380
gen 9381
mp 2006 9178 9382
intro 9383
= 127 208
imp 9385 89
all 9386
spec 213 17 2929
= 0 17
= 0 1
imp 9390 89
imp 259 9391
spec 204 0 2929
spec 9392 17 9393
mp 523 9394 2929
subst 1501 17 0 2929 3734
mp 9389 9395 9396
intro 9397
mp 1760 9388 9398
* 127 208
= 9400 235
imp 9401 7394
* 142 208
= 9403 236
= 142 5
imp 9404 9405
all 9406
spec 244 17 2929
spec 9407 5 9408
spec 9402 1 9409
= 268 70
* 127 142
= 9412 1
= 751 1
spec 6763 5 6764
subst 9414 163 9250 9415 2929
= 1 751
spec 6763 17 6764
refl 378
law 9419
subst 9417 378 929 9418 9420
subst 9413 378 9250 9416 9421
subst 9411 127 208 2929 9422
mp 237 9410 9423
mp 37 2929 9424
intro 9425
gen 9426
mp 9387 9399 9427
intro 9428
dne 9429
intro 9430
intro 9431
gen 9432
gen 9433
gen 9434
mp 1951 9384 9435
intro 9436
* 6 549
s 9438
= 3016 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 394
= 720 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
imp 9452 89
imp 453 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 2602 9458
imp 2021 9459
all 9460
imp 393 9461
all 9462
* 6 542
s 9464
= 592 9465
imp 9466 89
all 9467
imp 9468 89
* 1 9465
+ 9470 142
= 549 9471
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9469 9476
imp 9477 89
imp 9478 89
imp 760 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 1154 9484
imp 3050 9485
= 128 127
imp 9487 89
all 9488
imp 9489 89
spec 9462 17 2929
spec 107 17 2929
mp 9490 9491 9492
spec 9486 1 9493
mp 1068 9494 2929
mp 944 9495 2929
intro 9496
* 1974 720
s 9498
= 7 9499
imp 9500 89
all 9501
imp 9502 89
* 1 9499
+ 9504 5
= 896 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9503 9510
imp 9511 89
imp 317 9453
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 2602 9517
imp 9512 9518
all 9519
imp 786 9520
imp 9462 9521
all 9522
* 51 549
s 9524
= 7 9525
imp 9526 89
all 9527
imp 9528 89
* 1 9525
+ 9530 5
= 720 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
= 7 0
imp 9539 89
all 9540
imp 9541 89
imp 9542 9479
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 1154 9547
imp 9538 9548
all 9549
imp 3195 9550
ind 9462
= 268 51
imp 9553 89
all 9554
imp 9555 89
spec 1475 17 2929
mp 1867 9557 2929
= 846 9525
imp 9559 89
all 9560
imp 9561 89
+ 9530 51
= 720 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9562 9568
imp 9569 89
* 51 720
s 9571
= 184 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 17
= 896 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 7 9572
imp 9586 89
all 9587
imp 9588 89
+ 9577 5
= 896 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 119
imp 9585 9598
= 184 3165
imp 9600 89
all 9601
imp 9602 89
+ 3170 17
= 903 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9603 9609
imp 9610 89
imp 3178 119
imp 9611 9612
all 9613
= 7 2979
imp 9615 89
all 9616
imp 9617 89
+ 2984 5
= 949 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9618 9624
imp 9625 89
imp 9626 119
imp 2992 9627
all 9628
all 9629
= 956 492
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 490 9635
imp 9636 89
= 956 647
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 646 9642
imp 9643 89
imp 9644 119
imp 9637 9645
all 9646
all 9647
all 9648
spec 660 549 2929
spec 9649 542 9650
spec 9630 0 9651
spec 9614 1 9652
spec 9599 51 9653
mp 9538 9654 2929
mp 9570 9655 2929
subst 2602 1 51 9656 2929
mp 9556 9558 9657
intro 9658
dne 9659
intro 9660
intro 9661
gen 9662
intro 9663
mp 9551 9552 9664
= 7 898
imp 9666 89
all 9667
imp 9668 89
+ 904 5
= 903 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9669 9675
imp 9676 89
imp 9677 89
all 9678
imp 8592 89
all 9680
imp 9681 89
= 956 348
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 337 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
all 9692
spec 365 720 2929
spec 9693 549 9694
spec 9682 5 9695
= 7 591
imp 9697 89
all 9698
imp 9699 89
* 6 720
s 9701
= 3054 9702
imp 9703 89
all 9704
imp 9705 89
* 1 9702
+ 9707 542
= 896 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9706 9713
imp 9714 89
imp 9715 89
imp 9700 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9068 89
all 9722
imp 8569 89
all 9724
imp 9725 89
= 949 348
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 337 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
all 9736
spec 365 549 2929
spec 9737 542 9738
spec 9726 17 9739
= 7 593
imp 9741 89
all 9742
imp 9743 89
* 6 896
s 9745
= 3456 9746
imp 9747 89
all 9748
imp 9749 89
* 1 9746
+ 9751 549
= 903 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9750 9757
imp 9758 89
imp 9759 89
imp 9744 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 760 9760
imp 9766 89
imp 9767 89
all 9768
= 2719 17
imp 9770 89
all 9771
imp 9772 89
= 184 2994
imp 9774 89
all 9775
imp 9776 89
+ 2999 17
= 949 9778
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
imp 9777 9783
imp 9784 89
* 6 903
s 9786
= 8773 9787
imp 9788 89
all 9789
imp 9790 89
* 1 9787
+ 9792 720
= 949 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9791 9798
imp 9799 89
imp 9800 89
imp 2973 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 4055 9806
imp 3248 9807
= 143 549
imp 9809 89
all 9810
imp 9811 89
= 592 549
imp 9813 89
all 9814
imp 9815 89
= 143 591
imp 9817 89
all 9818
imp 9819 89
= 2518 593
imp 9821 89
all 9822
imp 9823 89
imp 3213 3296
imp 9824 9825
= 2669 5
imp 9827 89
all 9828
imp 9829 89
imp 123 9830
imp 4195 9831
all 9832
spec 140 127 2929
spec 9833 313 9834
spec 9826 542 9835
spec 117 127 2929
mp 9820 9836 9837
mp 9816 9838 2929
mp 9812 2929 9839
spec 9808 5 9840
mp 9785 9841 2929
= 2719 1069
imp 9843 89
all 9844
imp 9845 89
imp 2763 9773
imp 9846 9847
imp 9847 9846
imp 9849 89
imp 9848 9850
= 1 542
imp 1204 9852
imp 3793 9853
all 9854
imp 9855 89
imp 2717 9856
imp 9857 89
= 1 549
imp 1204 9859
imp 4189 9860
all 9861
imp 9862 89
imp 4015 9863
imp 9864 89
= 4051 69
imp 9866 89
all 9867
imp 9868 89
imp 4701 4055
imp 9869 9870
imp 9870 9869
imp 9872 89
imp 9871 9873
imp 9874 89
imp 9865 9875
= 59 896
imp 9877 89
all 9878
imp 9879 89
= 1 720
imp 1204 9881
imp 9880 9882
all 9883
imp 9884 89
imp 4109 9885
imp 9886 89
= 4145 69
imp 9888 89
all 9889
imp 9890 89
imp 4992 4149
imp 9891 9892
imp 9892 9891
imp 9894 89
imp 9893 9895
imp 9896 89
imp 9887 9897
all 9898
spec 1877 394 2929
spec 9899 1 9900
spec 9876 5 9901
mp 9858 9902 2929
mp 9848 2929 2929
intro 9904
intro 9905
mp 9851 9903 9906
intro 9907
dne 9908
= 1 1069
= 695 3133
imp 9911 89
all 9912
imp 9913 89
+ 3138 127
= 949 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
= 1071 3133
imp 9923 89
all 9924
imp 9925 89
+ 3138 1069
= 949 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
s 929
+ 9935 1
= 9936 951
imp 9937 89
all 9938
imp 9939 89
+ 957 929
= 956 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 9940 9946
imp 9947 89
= 7 951
imp 9949 89
all 9950
imp 9951 89
+ 957 5
= 956 9953
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
imp 9952 9958
imp 9959 89
= 1069 1
imp 9960 9961
imp 9948 9962
= 184 3557
imp 9964 89
all 9965
imp 9966 89
+ 3562 17
= 3257 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9967 9973
imp 9974 89
imp 3570 119
imp 9975 9976
all 9977
* 313 3257
s 9979
= 184 9980
imp 9981 89
all 9982
imp 9983 89
* 1 9980
+ 9985 17
= 3270 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9984 9991
imp 9992 89
= 7 9980
imp 9994 89
all 9995
imp 9996 89
+ 9985 5
= 3270 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9997 10003
imp 10004 89
imp 10005 119
imp 9993 10006
all 10007
all 10008
= 3407 492
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 490 10014
imp 10015 89
= 3407 647
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 646 10021
imp 10022 89
imp 10023 119
imp 10016 10024
all 10025
all 10026
all 10027
spec 660 903 2929
spec 10028 896 10029
spec 10009 313 10030
spec 9978 64 10031
spec 9963 17 10032
= 3016 720
imp 10034 89
all 10035
imp 10036 89
* 593 896
s 10038
= 7 10039
imp 10040 89
all 10041
imp 10042 89
* 1 10039
+ 10044 5
= 903 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10043 10050
imp 10051 89
= 9252 951
imp 10053 89
all 10054
imp 10055 89
+ 957 9250
= 956 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10056 10062
imp 10063 89
imp 10052 10064
imp 3655 10065
imp 10037 10066
= 3054 896
imp 10068 89
all 10069
imp 10070 89
* 2078 903
s 10072
= 7 10073
imp 10074 89
all 10075
imp 10076 89
* 1 10073
+ 10078 5
= 949 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
= 1071 3557
imp 10087 89
all 10088
imp 10089 89
+ 3562 1069
= 3257 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 10090 10096
imp 10097 89
imp 10086 10098
imp 3555 10099
imp 10071 10100
all 10101
= 695 903
imp 10103 89
all 10104
imp 10105 89
* 313 949
s 10107
= 7 10108
imp 10109 89
all 10110
imp 10111 89
* 1 10108
+ 10113 5
= 956 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
imp 10112 10119
imp 10120 89
* 1072 3257
s 10122
= 1071 10123
imp 10124 89
all 10125
imp 10126 89
* 1 10123
+ 10128 1069
= 3270 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10127 10134
imp 10135 89
imp 10121 10136
imp 9993 10137
imp 10106 10138
all 10139
all 10140
spec 10141 127 2929
spec 10102 5 10142
spec 10067 1 10143
mp 9816 10144 2929
mp 9785 10145 2929
mp 9068 10146 2929
mp 9934 10033 10147
mp 9922 10148 2929
refl 64
law 10150
subst 9910 64 17 10149 10151
subst 4055 17 64 10152 2929
mp 9846 9909 10153
mp 2763 10154 2929
mp 9773 9842 10155
= 7 2078
imp 10157 89
all 10158
imp 10159 89
imp 10160 9801
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
spec 10163 1 2929
imp 9830 201
imp 713 10167
= 695 17
imp 10169 89
all 10170
imp 10171 89
imp 123 7708
imp 10172 10173
all 10174
spec 140 208 2929
spec 10175 142 10176
spec 10168 591 10177
mp 760 10178 2929
spec 117 142 2929
mp 9824 10179 10180
mp 9744 2929 10181
mp 9759 10182 2929
intro 10183
mp 9762 10166 10184
intro 10185
intro 10186
mp 9759 2929 2929
intro 10188
intro 10189
mp 9766 2929 10190
intro 10191
dne 10192
mp 9759 10187 10193
intro 10194
mp 760 2929 2929
intro 10196
intro 10197
mp 9766 2929 10198
intro 10199
dne 10200
mp 760 10195 10201
intro 10202
mp 9767 10203 2929
mp 10165 2929 10204
intro 10205
gen 10206
mp 9769 10156 10207
intro 10208
dne 10209
mp 9765 2929 10210
intro 10211
= 592 591
imp 10213 89
all 10214
imp 10215 89
= 3054 9055
imp 10217 89
all 10218
imp 10219 89
+ 9060 542
= 896 10221
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10220 10226
imp 10227 89
imp 10228 89
imp 10216 10229
imp 10230 89
spec 9763 127 2929
spec 107 313 2929
mp 10216 2929 10233
imp 2762 5374
imp 5374 2762
imp 10236 89
imp 10235 10237
= 542 1
imp 4055 10239
imp 10239 4055
imp 10241 89
imp 10240 10242
imp 10243 89
imp 1211 10244
imp 9865 10245
spec 1885 394 2929
spec 10246 1 10247
mp 9858 10248 2929
imp 10052 1211
imp 10037 10250
imp 8592 1211
imp 2466 10252
all 10253
spec 10254 127 2929
spec 10251 1 10255
mp 9816 10256 2929
mp 9068 10257 2929
mp 1211 10249 10258
mp 10235 2929 2929
intro 10260
intro 10261
mp 10238 10259 10262
intro 10263
dne 10264
mp 2762 10265 2929
refl 394
law 10267
subst 9852 394 1 10266 10268
subst 10052 1 394 10269 2929
mp 10228 10234 10270
intro 10271
mp 10231 10232 10272
intro 10273
mp 9765 2929 10274
intro 10275
mp 2763 10212 10276
intro 10277
dne 10278
mp 9765 2929 10279
intro 10280
gen 10281
mp 9723 9740 10282
intro 10283
dne 10284
mp 9721 2929 10285
intro 10286
gen 10287
mp 9679 9696 10288
intro 10289
dne 10290
intro 10291
intro 10292
gen 10293
intro 10294
intro 10295
gen 10296
mp 9523 9665 10297
mp 9463 9497 10298
intro 10299
intro 10300
intro 10301
intro 10302
intro 10303
intro 10304
gen 10305
gen 10306
gen 10307
gen 10308
gen 10309
gen 10310
gen 10311
mp 1945 9437 10312
intro 10313
mp 1208 2929 2929
intro 10315
intro 10316
mp 1210 2929 10317
intro 10318
dne 10319
spec 1207 5 10320
mp 944 10321 2929
= 51 5
= 51 1
imp 10324 89
imp 1120 10325
spec 204 51 2929
spec 10326 5 10327
mp 1404 2929 3928
intro 10329
dne 10330
mp 1221 10328 10331
subst 1399 5 51 2929 4716
mp 10323 10332 10333
intro 10334
mp 1202 10322 10335
intro 10336
mp 1879 2929 10337
spec 92 5 2929
subst 1154 5 1 2929 10339
intro 10340
mp 1808 10338 10341
intro 10342
intro 10343
intro 10344
gen 10345
gen 10346
mp 1886 10314 10347
intro 10348
imp 276 1154
imp 1154 276
imp 10351 89
imp 10350 10352
imp 527 1830
all 10354
imp 398 1203
imp 298 10356
all 10357
= 59 161
imp 10359 89
all 10360
imp 10361 89
imp 10362 298
imp 298 10362
imp 10364 89
imp 10363 10365
imp 10366 89
imp 10358 10367
all 10368
spec 1856 5 2929
spec 10369 1 10370
spec 1854 17 10371
= 1 142
imp 1204 10373
imp 398 10374
all 10375
imp 10376 89
imp 2598 10377
mp 10376 2929 2929
intro 10379
intro 10380
mp 10378 2929 10381
intro 10382
dne 10383
spec 10375 1 10384
mp 527 10385 2929
mp 1204 10386 2929
subst 527 1 127 10387 2929
mp 1645 2929 10388
intro 10389
dne 10390
intro 10391
intro 10392
gen 10393
mp 10355 10372 10394
mp 10350 2929 2929
intro 10396
intro 10397
mp 10353 10395 10398
intro 10399
dne 10400
mp 276 10401 2929
intro 10402
intro 10403
mp 1870 2929 10404
= 70 2552
spec 66 5 2929
spec 10406 1 10407
subst 6520 59 64 10408 6545
= 1620 69
imp 10410 89
all 10411
imp 10412 89
imp 3838 10413
= 1588 69
imp 10415 89
all 10416
imp 10417 89
imp 2564 10418
all 10419
spec 279 17 2929
spec 10420 1 10421
spec 10414 5 10422
mp 1868 2929 2929
mp 1154 10423 10424
subst 2602 64 59 10409 10425
mp 276 2929 10426
intro 10427
= 1620 163
imp 10429 89
all 10430
imp 10431 89
imp 1645 10432
spec 10420 5 10421
spec 10433 1 10434
mp 272 10435 2929
mp 276 2929 10436
intro 10437
mp 1868 10428 10438
intro 10439
dne 10440
intro 10441
mp 1871 10405 10442
intro 10443
intro 10444
gen 10445
gen 10446
gen 10447
mp 1878 10349 10448
intro 10449
imp 1799 298
imp 298 1799
imp 10452 89
imp 10451 10453
= 59 9412
imp 10455 89
all 10456
imp 10457 89
imp 10458 446
imp 446 10458
imp 10460 89
imp 10459 10461
imp 10462 89
imp 10358 10463
imp 10362 527
imp 527 10362
imp 10466 89
imp 10465 10467
imp 10468 89
imp 1832 10469
all 10470
spec 1844 5 2929
spec 10471 17 10472
spec 10464 1 10473
mp 1848 10474 2929
mp 10451 2929 2929
intro 10476
intro 10477
mp 10454 10475 10478
intro 10479
dne 10480
subst 944 69 1069 3861 2929
mp 1799 10481 10482
intro 10483
mp 1849 2929 10484
= 1 378
refl 69
law 10487
subst 10486 69 1069 3861 10488
= 70 163
imp 10490 89
all 10491
imp 10492 89
imp 2786 10493
spec 279 1 2929
spec 278 5 10495
spec 10494 17 10496
mp 298 10497 2929
subst 944 1069 69 10489 10498
intro 10499
mp 1850 10485 10500
intro 10501
intro 10502
gen 10503
gen 10504
gen 10505
mp 1857 10450 10506
intro 10507
* 17 51
spec 53 17 2929
= 59 163
imp 10511 89
all 10512
imp 10513 89
imp 446 1471
imp 298 10515
all 10516
imp 10517 89
imp 1817 10518
imp 10519 89
imp 10520 89
imp 97 10521
imp 10522 89
= 55 127
imp 10524 89
all 10525
imp 10526 89
imp 527 1471
imp 446 10528
all 10529
imp 10530 89
imp 10527 10531
imp 10532 89
imp 10533 89
imp 1817 10534
imp 10535 89
= 59 751
imp 10537 89
all 10538
imp 10539 89
* 142 51
= 59 10541
imp 10542 89
all 10543
imp 10544 89
imp 10540 10545
imp 10362 10546
imp 10536 10547
= 55 142
imp 10549 89
all 10550
imp 10551 89
imp 398 1471
imp 527 10553
all 10554
imp 10555 89
imp 10552 10556
imp 10557 89
imp 10558 89
imp 10527 10559
imp 10560 89
= 59 10509
imp 10562 89
all 10563
imp 10564 89
imp 1795 10565
imp 1799 10566
imp 10561 10567
all 10568
imp 1777 527
imp 398 10570
all 10571
imp 10572 89
imp 1769 10573
imp 10574 89
imp 10575 89
imp 1773 10576
imp 10577 89
imp 1791 1799
imp 1795 10579
imp 10578 10580
all 10581
all 10582
spec 1806 1 2929
spec 1805 5 10584
spec 10583 51 10585
spec 10569 17 10586
spec 10548 1 10587
spec 1828 1 2929
spec 1827 5 10589
mp 1832 10590 2929
mp 10523 10588 10591
= 2552 70
spec 10512 17 2929
= 1 163
spec 3859 1 3860
refl 70
law 10597
subst 10595 70 2552 10596 10598
mp 10593 10594 10599
intro 10600
mp 10514 10592 10601
mp 1836 10602 2929
subst 944 10509 17 10510 10603
intro 10604
mp 1837 2929 10605
= 70 761
imp 10607 89
all 10608
imp 10609 89
imp 2806 10610
spec 278 17 10495
spec 10611 5 10612
mp 446 10613 2929
intro 10614
mp 1838 10606 10615
intro 10616
intro 10617
gen 10618
gen 10619
gen 10620
mp 1845 10508 10621
intro 10622
spec 97 5 2929
mp 1817 2929 10624
spec 97 1 2929
mp 97 2929 10626
spec 1809 1 2929
spec 1808 51 10628
spec 10354 1 2929
mp 446 10630 2929
mp 298 10631 2929
mp 1203 10629 10632
intro 10633
intro 10634
gen 10635
mp 1820 10627 10636
intro 10637
mp 1823 10625 10638
intro 10639
intro 10640
gen 10641
gen 10642
mp 1829 10623 10643
intro 10644
gen 10341
gen 10646
mp 1810 10645 10647
intro 10648
= 59 8114
imp 10650 89
all 10651
imp 10652 89
= 59 2086
imp 10654 89
all 10655
imp 10656 89
* 142 549
= 59 10658
imp 10659 89
all 10660
imp 10661 89
= 59 8189
imp 10663 89
all 10664
imp 10665 89
imp 10666 298
imp 10662 10667
all 10668
imp 10669 89
imp 10657 10670
imp 10671 89
imp 10672 89
imp 10653 10673
imp 10674 89
imp 10675 89
all 10676
* 394 720
= 59 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 1538
all 10683
imp 10684 89
imp 298 10685
imp 10686 89
imp 10687 89
imp 10662 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
spec 1749 6755 2929
spec 10693 9250 10694
= 70 9412
imp 10696 89
all 10697
imp 10698 89
= 268 2086
imp 10700 89
all 10701
imp 10702 89
= 268 8114
imp 10704 89
all 10705
imp 10706 89
mp 10672 2929 2929
intro 10708
intro 10709
mp 10674 2929 10710
intro 10711
dne 10712
mp 10669 2929 2929
intro 10714
intro 10715
mp 10671 10713 10716
intro 10717
dne 10718
spec 10668 17 10719
= 1787 1787
spec 10705 394 2929
refl 1787
law 10723
mp 10721 10722 10724
intro 10725
mp 10707 10720 10726
= 945 945
spec 10701 142 2929
refl 945
law 10730
mp 10728 10729 10731
intro 10732
mp 10703 10727 10733
* 142 394
= 268 10735
imp 10736 89
all 10737
imp 10738 89
= 70 10735
imp 10740 89
all 10741
imp 10742 89
imp 1154 2602
imp 1645 10744
imp 944 2461
imp 2564 10746
all 10747
spec 1158 17 2929
spec 10748 5 10749
spec 10745 9412 10750
= 268 8189
imp 10752 89
all 10753
imp 10754 89
= 268 10658
imp 10756 89
all 10757
imp 10758 89
= 59 8216
imp 10760 89
all 10761
imp 10762 89
imp 10763 446
imp 10682 10764
= 70 8189
imp 10766 89
all 10767
imp 10768 89
all 10765
imp 10770 89
imp 10769 10771
= 70 10658
imp 10773 89
all 10774
imp 10775 89
imp 10772 89
imp 10777 89
imp 10776 10778
mp 10777 2929 2929
intro 10780
intro 10781
mp 10779 2929 10782
intro 10783
dne 10784
mp 10770 2929 2929
intro 10786
intro 10787
mp 10772 10785 10788
intro 10789
dne 10790
spec 10765 17 10791
mp 10759 10792 2929
mp 10755 10793 2929
mp 272 10751 10794
* 394 542
= 59 10796
imp 10797 89
all 10798
imp 10799 89
* 394 17
* 10801 1
= 10802 1586
imp 10803 89
all 10804
imp 10805 89
imp 944 10806
* 542 17
* 10808 1
* 542 5
= 10809 10810
imp 10811 89
all 10812
imp 10813 89
imp 944 10814
all 10815
spec 1758 127 2929
spec 10816 1 10817
spec 10807 142 10818
imp 3793 1777
imp 4189 10820
= 1588 542
imp 10822 89
all 10823
imp 10824 89
all 10821
imp 10826 89
imp 10825 10827
= 1588 549
imp 10829 89
all 10830
imp 10831 89
imp 10828 89
imp 10833 89
imp 10832 10834
mp 10833 2929 2929
intro 10836
intro 10837
mp 10835 2929 10838
intro 10839
dne 10840
mp 10826 2929 2929
intro 10842
intro 10843
mp 10828 10841 10844
intro 10845
dne 10846
spec 10821 1 10847
= 6770 10658
imp 10849 89
all 10850
imp 10851 89
imp 10806 944
imp 2718 10853
imp 10814 944
imp 4017 10855
all 10856
spec 1764 127 2929
spec 10857 1 10858
spec 10854 542 10859
mp 2560 10860 2929
= 1 761
subst 10862 268 5 2929 6346
mp 10776 2929 2929
intro 10864
intro 10865
mp 10779 2929 10866
intro 10867
dne 10868
subst 10682 5 268 10863 10869
mp 10852 10861 10870
mp 3793 10848 10871
= 6770 8189
imp 10873 89
all 10874
imp 10875 89
spec 10854 394 10859
mp 2560 10877 2929
mp 10769 2929 2929
intro 10879
intro 10880
mp 10772 10785 10881
intro 10882
dne 10883
subst 10763 5 268 10863 10884
mp 10876 10878 10885
mp 1777 10872 10886
mp 398 10819 10887
subst 10800 268 5 2929 10888
mp 10743 10795 10889
mp 10739 2929 10890
intro 10891
gen 10892
mp 1153 10734 10893
intro 10894
dne 10895
mp 10699 2929 10896
intro 10897
gen 10898
mp 10677 10695 10899
intro 10900
dne 10901
mp 1799 2929 10902
intro 10903
subst 5378 1069 0 5377 5380
spec 102 1 2929
subst 944 0 1069 10905 10906
mp 1799 2929 10907
intro 10908
mp 1340 10904 10909
intro 10910
dne 10911
intro 10912
intro 10913
intro 10914
gen 10915
gen 10916
gen 10917
gen 10918
gen 10919
mp 1807 10649 10920
intro 10921
spec 270 1 2929
= 142 208
imp 10924 89
all 10925
spec 213 127 2929
mp 2560 10927 2929
= 163 17
* 163 208
= 10930 235
* 161 208
= 10932 9400
= 161 127
imp 10933 10934
* 2326 208
= 10936 236
= 2326 5
imp 10937 10938
all 10939
spec 244 163 2929
spec 10940 17 10941
spec 10935 1 10942
= 5363 268
* 161 394
= 10945 1
* 751 5
* 394 142
* 10948 17
= 10949 1
= 1588 6587
spec 66 142 2929
spec 10951 17 10952
subst 10950 161 945 10953 2929
* 5 9412
= 1 10949
* 9412 5
* 10735 17
= 10958 1
* 127 6755
* 142 1787
= 10961 1
* 9250 142
* 945 1
* 17 1620
= 10964 10965
* 163 1
* 127 59
= 10967 10968
all 10969
spec 86 5 2929
spec 10970 127 10971
spec 10966 142 10972
* 163 142
= 10945 6587
refl 10974
law 10976
subst 10975 163 9250 9415 10977
= 1 10945
* 142 70
= 5363 10980
spec 6776 5 6777
spec 10981 142 10982
subst 10979 10974 10960 10983 10977
subst 10962 10974 10963 10978 10984
subst 10962 10963 10955 10973 10985
* 127 761
* 142 10801
= 10988 1620
spec 10951 5 10952
refl 10987
law 10991
subst 10989 761 6755 10990 10992
* 10735 1
* 142 1588
= 10994 10995
spec 6776 142 6777
spec 10996 5 10997
subst 10959 10987 10960 10993 10998
subst 10959 10960 10955 10986 10999
= 10949 2552
spec 10951 127 10952
refl 10947
law 11003
subst 11001 751 9412 11002 11004
subst 10950 10957 10955 11000 11005
subst 10956 10947 10955 11006 11004
subst 10946 10963 10955 10973 10978
subst 10946 10955 10947 11007 11008
subst 10946 10947 945 10954 11009
subst 10944 142 208 2929 11010
mp 10931 10943 11011
mp 10929 2929 11012
intro 11013
gen 11014
mp 10926 10928 11015
intro 11016
dne 11017
mp 839 10923 11018
intro 11019
mp 272 2929 11020
intro 11021
gen 11022
mp 1754 2929 11023
intro 11024
dne 11025
intro 11026
intro 11027
gen 11028
gen 11029
gen 11030
mp 1765 10922 11031
intro 11032
* 751 1
= 11034 161
imp 11035 89
all 11036
imp 11037 89
spec 11036 1 2929
= 10947 1
* 127 70
* 142 163
= 11042 1620
refl 11041
law 11044
subst 11043 70 5 2929 11045
* 1 929
= 1 11042
= 11042 1
* 127 2552
* 142 9250
= 11051 1
* 1 378
* 5 751
= 11054 59
refl 11053
law 11056
subst 11055 378 929 9418 11057
* 2246 17
spec 6758 17 6760
* 268 17
* 761 127
= 11062 2246
refl 11061
law 11064
subst 11063 268 2246 6765 11065
= 1 11062
spec 6772 17 6778
subst 11067 11061 11050 11068 11065
subst 11052 11061 11059 11066 11069
subst 11052 11059 11053 11060 11070
subst 11052 11053 11047 11058 11071
subst 11043 70 2552 10596 11045
subst 11049 11050 11047 11072 11073
subst 11048 11041 11047 11074 11045
* 929 1
= 10957 1
* 17 2246
= 10960 1
* 2552 127
* 9250 1
* 5 268
= 11081 11082
spec 85 17 6759
spec 11083 127 11084
* 70 127
= 10974 4755
refl 11086
law 11088
subst 11087 70 2552 10596 11089
= 1 10974
all 6772
spec 86 17 2929
spec 11092 1 11093
spec 10969 127 11094
subst 11091 11086 11078 11095 11089
subst 11079 11086 11080 11090 11096
subst 11079 11080 11047 11085 11097
* 17 268
= 10987 268
refl 11099
law 11101
subst 11100 268 2246 6765 11102
* 9412 1
* 127 1620
= 11104 11105
spec 11092 127 11093
spec 11106 1 11107
subst 11077 11099 11078 11103 11108
subst 11077 11078 11047 11098 11109
= 10947 64
refl 1751
law 11112
subst 11111 378 929 9418 11113
subst 11040 11076 11047 11110 11114
subst 11040 11047 11041 11075 11115
subst 11040 11041 163 11046 11116
mp 1752 11039 11117
intro 11118
mp 11038 2929 11119
intro 11120
gen 11121
mp 943 2929 11122
intro 11123
dne 11124
intro 11125
gen 11126
gen 11127
gen 11128
mp 1759 11033 11129
intro 11130
= 25 17
imp 11132 89
all 11133
imp 11134 89
imp 398 1538
all 11136
imp 11137 89
imp 298 11138
imp 11139 89
imp 11140 89
imp 527 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 9490 11146
imp 3995 1744
all 11148
spec 1747 5 2929
spec 11149 5 11150
spec 11147 1 11151
spec 107 5 2929
mp 11135 11152 11153
gen 11154
gen 11155
mp 1750 11131 11156
intro 11157
= 25 313
imp 11159 89
all 11160
imp 11161 89
imp 11162 1744
all 11163
all 11164
imp 1747 11165
all 11166
= 25 0
imp 11168 89
all 11169
imp 11170 89
imp 11171 1744
all 11172
all 11173
ind 1747
imp 446 1482
all 11176
imp 11177 89
imp 92 11178
imp 11179 89
imp 11180 89
imp 298 11181
imp 11182 89
spec 1742 1 2929
imp 446 446
imp 298 11185
all 11186
imp 11187 89
imp 1427 11188
imp 11189 89
imp 11190 89
imp 944 11191
imp 11192 89
spec 1480 5 2929
mp 11171 11194 2929
subst 1399 5 0 11195 4716
spec 1490 1 2929
subst 11193 0 5 11196 11197
mp 11183 11184 11198
intro 11199
intro 11200
gen 11201
gen 11202
mp 11174 11175 11203
imp 780 1205
= 1503 17
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 453 11210
imp 11211 89
imp 523 11212
imp 11213 89
imp 11205 11214
imp 11215 89
imp 11216 89
all 11217
spec 1536 1 2929
spec 1535 5 11219
imp 1735 89
all 11221
imp 11222 89
imp 1671 89
all 11224
= 25 394
imp 11226 89
all 11227
imp 11228 89
imp 11229 1744
= 25 542
imp 11231 89
all 11232
imp 11233 89
imp 11234 1744
all 11235
spec 11236 1 2929
spec 11230 17 11237
spec 282 1 2929
spec 281 127 11239
= 128 591
imp 11241 89
all 11242
imp 11243 89
imp 665 201
imp 1097 11245
spec 10175 17 10176
spec 11246 313 11247
mp 11213 2929 2929
intro 11249
intro 11250
mp 11215 2929 11251
intro 11252
dne 11253
imp 9389 89
imp 9391 259
imp 112 11256
spec 225 0 2929
spec 11257 17 11258
mp 3195 11259 3221
subst 206 0 17 2929 4883
mp 780 2929 11261
intro 11262
mp 11255 11260 11263
mp 523 11254 11264
mp 453 2929 2929
intro 11266
intro 11267
mp 11211 11265 11268
intro 11269
dne 11270
mp 453 11248 11271
mp 11244 11272 2929
mp 9700 11240 11273
mp 393 11238 11274
imp 1777 1655
all 11276
imp 11277 89
imp 527 11278
imp 11279 89
imp 11280 89
imp 398 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
spec 11284 1 2929
= 17 127
imp 2675 11288
+ 1588 127
= 11290 142
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 750 11295
imp 11296 89
imp 3159 11297
imp 11298 89
imp 11289 11299
imp 11300 89
imp 1777 298
imp 527 11302
all 11303
imp 11304 89
imp 398 11305
imp 11306 89
imp 11307 89
imp 446 11308
imp 11309 89
imp 11310 11283
imp 11301 11311
= 5 142
imp 4016 11313
= 246 542
imp 11315 89
all 11316
imp 11317 89
+ 2719 17
= 11319 394
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 713 11324
imp 11325 89
imp 11318 11326
imp 11327 89
imp 11314 11328
imp 11329 89
imp 3793 298
imp 446 11331
all 11332
imp 11333 89
imp 1777 11334
imp 11335 89
imp 11336 89
imp 298 11337
imp 11338 89
imp 3793 11302
all 11340
imp 11341 89
imp 398 11342
imp 11343 89
imp 11344 89
imp 1777 11345
imp 11346 89
imp 11339 11347
imp 11330 11348
all 11349
imp 4110 1714
= 246 549
imp 11352 89
all 11353
imp 11354 89
+ 4051 17
= 11356 127
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 2199 11361
imp 11362 89
imp 11355 11363
imp 11364 89
imp 11351 11365
imp 11366 89
imp 4189 298
imp 446 11368
all 11369
imp 11370 89
imp 3793 11371
imp 11372 89
imp 11373 89
imp 298 11374
imp 11375 89
imp 4189 1547
all 11377
imp 11378 89
imp 446 11379
imp 11380 89
imp 11381 89
imp 3793 11382
imp 11383 89
imp 11376 11384
imp 11367 11385
all 11386
all 11387
spec 1740 127 2929
spec 11388 17 11389
spec 11350 5 11390
spec 11312 1 11391
mp 1727 11392 2929
mp 1671 11393 2929
mp 1735 11287 11394
intro 11395
mp 11286 2929 11396
intro 11397
gen 11398
mp 11225 11275 11399
intro 11400
dne 11401
mp 11223 2929 11402
intro 11403
gen 11404
mp 11218 11220 11405
intro 11406
dne 11407
mp 1744 2929 11408
intro 11409
subst 11193 0 5 5375 11197
mp 11183 11184 11411
intro 11412
mp 1744 2929 11413
intro 11414
mp 1340 11410 11415
intro 11416
dne 11417
intro 11418
gen 11419
gen 11420
intro 11421
gen 11422
mp 11167 11204 11423
mp 1748 11158 11424
intro 11425
imp 398 11302
all 11427
imp 11428 89
imp 398 11429
imp 11430 89
imp 11431 89
imp 527 11432
imp 11433 89
imp 11434 11283
imp 1777 1538
all 11436
imp 11437 89
imp 298 11438
imp 11439 89
imp 11440 89
imp 398 11441
imp 11442 89
imp 446 11302
all 11444
imp 11445 89
imp 398 11446
imp 11447 89
imp 11448 89
imp 298 11449
imp 11450 89
imp 11443 11451
all 11452
spec 1558 17 2929
spec 11453 127 11454
spec 11435 1 11455
+ 142 1588
= 1597 11457
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
+ 142 10810
+ 394 2719
= 11465 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11310 11434
imp 11473 11474
* 549 5
+ 394 11476
+ 127 4051
= 11477 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 398 11331
all 11486
imp 11487 89
imp 1777 11488
imp 11489 89
imp 11490 89
imp 527 11491
imp 11492 89
imp 11493 11339
imp 11485 11494
all 11495
* 720 5
+ 142 11497
+ 127 4145
= 11498 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
all 11504
imp 11505 89
imp 527 11368
all 11507
imp 11508 89
imp 3793 11509
imp 11510 89
imp 11511 89
imp 446 11512
imp 11513 89
imp 11514 11376
imp 11506 11515
all 11516
all 11517
spec 1676 127 2929
spec 11518 5 11519
spec 11496 17 11520
spec 11475 1 11521
imp 2675 1501
+ 1588 5
= 11524 142
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 760 11529
imp 11530 89
imp 3159 11531
imp 11532 89
imp 11523 11533
imp 11534 89
+ 17 10810
= 11536 11466
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11535 11543
imp 781 10373
= 1521 394
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 409 11550
imp 11551 89
imp 255 11552
imp 11553 89
imp 11545 11554
imp 11555 89
+ 542 268
= 1574 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11556 11564
all 11565
spec 1711 17 2929
spec 11566 127 11567
spec 11544 5 11568
mp 1727 11569 2929
mp 11464 11522 11570
mp 1671 11571 2929
mp 1663 11456 11572
intro 11573
intro 11574
gen 11575
gen 11576
gen 11577
gen 11578
mp 1741 11426 11579
intro 11580
imp 811 89
all 11582
= 818 394
imp 11584 89
imp 453 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 255 11590
imp 11591 89
imp 1678 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
spec 1686 17 2929
spec 11597 5 11598
+ 394 1620
= 1619 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
spec 11605 1 2929
+ 5 70
* 17 0
+ 127 11610
= 11609 11611
spec 1703 0 2929
= 1574 1
+ 163 17
= 11615 1
* 127 0
+ 142 11617
= 1 11618
= 11618 1
add0 127
law 11621
= 11618 143
mul0 17
law 11624
refl 11611
law 11626
subst 11623 11610 0 11625 11627
subst 11620 6575 127 11622 11628
subst 11619 11611 127 11629 11627
= 5 127
imp 780 11631
+ 268 17
= 11633 142
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 2029 11638
imp 11639 89
imp 523 11640
imp 11641 89
imp 11632 11642
imp 11643 89
imp 1713 781
= 162 394
imp 11646 89
imp 760 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 389 11652
imp 11653 89
imp 11645 11654
imp 11655 89
imp 1713 10373
+ 1620 5
= 11658 394
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 786 11663
imp 11664 89
imp 389 11665
imp 11666 89
imp 11657 11667
imp 11668 89
imp 11669 801
imp 11656 11670
+ 10801 1
= 11672 542
imp 11673 89
imp 2973 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 3159 11679
imp 11680 89
imp 2737 11681
imp 11682 89
= 1 394
imp 2675 11684
= 11524 542
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 760 11690
imp 11691 89
imp 3159 11692
imp 11693 89
imp 11685 11694
imp 11695 89
imp 11696 763
imp 11683 11697
all 11698
= 787 549
imp 11700 89
imp 786 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 523 11706
imp 11707 89
imp 782 11708
imp 11709 89
imp 780 9852
= 1503 549
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 453 11716
imp 11717 89
imp 523 11718
imp 11719 89
imp 11711 11720
imp 11721 89
= 818 542
imp 11722 11723
imp 11710 11724
all 11725
all 11726
spec 1699 127 2929
spec 11727 17 11728
spec 11699 1 11729
spec 11671 5 11730
mp 811 11731 2929
mp 11644 11732 2929
subst 11616 127 11611 11630 11733
+ 2552 5
= 1 11615
= 11615 42
refl 1521
law 11738
subst 11737 70 2552 10596 11739
subst 11736 1521 11735 11740 11739
+ 5 2552
= 25 42
spec 15 5 2929
spec 11743 2552 11744
= 1574 25
refl 11609
law 11747
subst 11746 70 2552 10596 11748
subst 11614 11742 11735 11745 11749
subst 11614 11735 1521 11741 11750
subst 11614 1521 11611 11734 11751
mp 11612 11613 11752
intro 11753
mp 1705 11608 11754
intro 11755
mp 11607 2929 11756
intro 11757
gen 11758
mp 11583 11599 11759
intro 11760
dne 11761
intro 11762
gen 11763
gen 11764
gen 11765
mp 1712 11581 11766
intro 11767
+ 751 1
= 11769 394
imp 11770 89
imp 760 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 389 11776
imp 11777 89
imp 2524 11778
imp 11779 89
imp 11669 791
imp 11780 11781
imp 389 11782
imp 11696 766
imp 11683 11784
imp 3159 11785
all 11786
imp 11723 89
imp 453 11788
imp 11789 89
imp 11722 11790
imp 11710 11791
imp 523 11792
all 11793
all 11794
spec 1693 127 2929
spec 11795 17 11796
spec 11787 5 11797
spec 11783 1 11798
mp 523 11799 11264
mp 798 11800 2929
mp 1514 11801 2929
mp 819 2929 2929
intro 11803
intro 11804
mp 821 11802 11805
intro 11806
dne 11807
mp 819 2929 11808
intro 11809
= 475 1
mp 1502 2929 2929
intro 11812
intro 11813
mp 1513 2929 11814
intro 11815
dne 11816
mp 780 11817 2929
spec 3 1 2929
= 475 13
* 0 5
spec 49 5 2929
= 378 2552
subst 11823 17 0 2929 10488
subst 3821 11821 0 11822 11824
refl 818
law 11826
subst 11820 69 0 11825 11827
subst 11811 2 1 11819 11828
subst 11811 1 127 11818 11829
mp 819 2929 11830
intro 11831
mp 1760 11810 11832
intro 11833
dne 11834
intro 11835
intro 11836
gen 11837
gen 11838
gen 11839
gen 11840
mp 1700 11768 11841
intro 11842
mp 795 2929 2929
intro 11844
intro 11845
mp 797 2929 11846
intro 11847
dne 11848
mp 523 11849 2929
= 475 142
imp 11851 89
imp 1097 11852
imp 11853 89
= 1716 394
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 1097 11859
imp 11860 89
imp 750 11856
imp 11862 89
+ 10948 1
= 11864 542
imp 11865 89
imp 2973 11866
imp 11867 89
imp 1714 89
imp 3668 11869
+ 751 5
= 11871 394
imp 11872 89
imp 541 11873
imp 11874 89
+ 10948 17
= 11876 542
imp 11877 89
imp 895 11878
imp 11879 89
+ 1586 1
= 11881 542
imp 11882 89
imp 2973 11883
imp 11884 89
imp 9405 769
imp 11886 89
imp 11885 11887
imp 11880 11888
* 542 394
+ 11890 127
= 11891 549
imp 11892 89
imp 9816 11893
imp 11894 89
+ 10810 1
= 11896 549
imp 11897 89
imp 4384 11898
imp 11899 89
= 394 5
imp 3668 89
imp 11901 11902
imp 11903 89
imp 11900 11904
imp 11895 11905
all 11906
* 549 542
+ 11908 17
= 11909 720
imp 11910 89
imp 3400 11911
imp 11912 89
= 7 720
imp 11914 89
all 11915
imp 11916 89
+ 11476 1
= 11918 720
imp 11919 89
imp 11917 11920
imp 11921 89
= 542 5
imp 11923 769
imp 11924 89
imp 11922 11925
imp 11913 11926
all 11927
all 11928
+ 6185 17
= 11930 896
imp 11931 89
imp 8503 11932
imp 11933 89
= 7 896
imp 11935 89
all 11936
imp 11937 89
+ 11497 1
= 11939 896
imp 11940 89
imp 11938 11941
imp 11942 89
imp 11943 771
imp 11934 11944
all 11945
all 11946
all 11947
= 752 903
imp 11949 89
imp 750 11950
imp 11951 89
= 762 903
imp 11953 89
imp 760 11954
imp 11955 89
imp 11956 771
imp 11952 11957
all 11958
all 11959
all 11960
all 11961
spec 778 394 2929
spec 11962 142 11963
spec 11948 127 11964
spec 11929 5 11965
spec 11907 1 11966
spec 11889 17 11967
mp 11875 11968 2929
mp 11863 11969 2929
mp 1714 2929 2929
intro 11971
intro 11972
mp 11870 11970 11973
intro 11974
dne 11975
subst 11868 5 17 11976 2929
intro 11977
mp 750 2929 2929
mp 11855 11979 2929
intro 11980
mp 11863 11978 11981
mp 756 2929 11982
intro 11983
gen 11984
mp 11857 2929 11985
intro 11986
dne 11987
intro 11988
mp 11858 2929 2929
intro 11990
intro 11991
mp 11860 2929 11992
intro 11993
dne 11994
mp 11858 11989 11995
intro 11996
mp 1097 2929 2929
intro 11998
intro 11999
mp 11860 2929 12000
intro 12001
dne 12002
mp 1097 11997 12003
intro 12004
imp 1713 11313
imp 389 11861
imp 12007 89
imp 12006 12008
mp 12007 2929 2929
intro 12010
intro 12011
mp 12009 2929 12012
intro 12013
dne 12014
mp 389 12015 2929
mp 11861 12005 12016
intro 12017
mp 788 2929 2929
intro 12019
intro 12020
mp 790 2929 12021
intro 12022
dne 12023
mp 788 12018 12024
intro 12025
mp 786 2929 2929
intro 12027
intro 12028
mp 790 2929 12029
intro 12030
dne 12031
mp 786 12026 12032
intro 12033
mp 791 12034 2929
mp 11854 2929 12035
intro 12036
gen 12037
mp 793 11850 12038
intro 12039
dne 12040
intro 12041
intro 12042
intro 12043
gen 12044
gen 12045
gen 12046
gen 12047
mp 1694 11843 12048
intro 12049
= 818 142
imp 12051 89
imp 453 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 259 12060
spec 1499 5 2929
spec 12061 1 12062
spec 11257 1 11258
spec 112 1 2929
mp 112 12064 12065
subst 206 0 1 2929 4883
mp 206 2929 12067
intro 12068
mp 9391 12066 12069
mp 259 12063 12070
imp 11583 89
imp 766 89
all 12073
imp 12074 89
imp 389 12075
imp 12076 89
imp 3839 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
spec 12080 5 2929
imp 791 11780
imp 766 11683
all 12085
imp 11790 11710
all 12087
all 12088
spec 826 127 2929
spec 12089 17 12090
spec 12086 5 12091
spec 12084 1 12092
mp 822 12093 2929
mp 798 12083 12094
intro 12095
mp 12082 2929 12096
intro 12097
gen 12098
mp 1493 2929 12099
intro 12100
dne 12101
mp 12072 2929 12102
intro 12103
gen 12104
mp 1496 12071 12105
intro 12106
dne 12107
mp 1685 2929 12108
intro 12109
imp 206 2638
* 5 0
+ 12112 1
= 12113 17
imp 12114 89
imp 409 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 259 12120
imp 12121 89
imp 12111 12122
imp 12123 89
spec 1683 0 2929
intro 4883
mp 12111 2929 12126
spec 9392 1 9393
mp 259 12128 2929
subst 1205 1 0 2929 6540
mp 9390 12129 12130
intro 12131
dne 12132
intro 12133
mp 12121 12127 12134
intro 12135
mp 12124 12125 12136
intro 12137
mp 1685 2929 12138
intro 12139
mp 207 12110 12140
intro 12141
dne 12142
gen 12143
gen 12144
mp 1687 12050 12145
intro 12146
+ 127 69
+ 0 70
= 12148 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
spec 1584 1 2929
spec 1583 5 12157
+ 142 69
= 12159 12149
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
+ 142 70
= 12148 12167
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
all 12172
imp 12173 89
+ 142 163
+ 394 268
= 12175 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
+ 394 163
+ 17 268
= 12184 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
= 12175 12185
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 12192 12199
imp 12183 12200
+ 394 761
= 12202 1630
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
= 12202 1621
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
all 12214
imp 12215 89
imp 1628 12216
imp 12209 12217
all 12218
spec 1617 1 2929
spec 1616 5 12220
spec 12219 17 12221
spec 12201 0 12222
+ 127 70
= 12159 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
all 12229
imp 12230 89
= 1574 12176
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12192 12238
spec 1640 1 2929
spec 1639 17 12240
spec 12239 5 12241
+ 394 10810
+ 17 2719
= 12243 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 12192
imp 5805 12252
= 268 542
imp 12254 89
all 12255
imp 12256 89
+ 127 11476
+ 17 4051
= 12258 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
all 12264
imp 12265 89
imp 12266 1628
imp 12257 12267
all 12268
spec 1650 1 2929
spec 1649 127 12270
spec 12269 17 12271
spec 12253 5 12272
mp 1660 2929 2929
intro 12274
intro 12275
mp 1662 2929 12276
intro 12277
dne 12278
mp 527 2929 2929
intro 12280
intro 12281
mp 1659 12279 12282
intro 12283
dne 12284
mp 527 12273 12285
mp 1596 12286 2929
mp 12231 12242 12287
mp 12174 12223 12288
spec 1653 1 2929
spec 1652 17 12290
mp 1662 2929 3878
intro 12292
dne 12293
mp 446 12291 12294
mp 12166 12289 12295
mp 12156 12158 12296
mp 298 2929 12297
mp 527 2929 12285
imp 1777 446
imp 398 12300
all 12301
imp 12302 89
imp 5805 12303
imp 12304 89
imp 12305 89
imp 2806 12306
mp 12305 2929 2929
intro 12308
intro 12309
mp 12307 2929 12310
intro 12311
dne 12312
mp 12302 2929 2929
intro 12314
intro 12315
mp 12304 12313 12316
intro 12317
dne 12318
spec 12301 1 12319
+ 394 69
= 12321 12149
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
spec 1583 127 12157
= 12321 12167
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
all 12334
imp 12335 89
+ 542 163
= 12337 12176
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
= 12337 12185
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12192 12351
imp 12344 12352
+ 549 761
= 12354 1630
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
= 12354 1621
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 1628 12368
imp 12361 12369
all 12370
spec 1616 127 12220
spec 12371 17 12372
spec 12353 0 12373
+ 394 70
= 12159 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
spec 12239 127 12241
= 11477 12259
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 12192
imp 3789 12391
= 268 549
imp 12393 89
all 12394
imp 12395 89
+ 127 11497
+ 17 4145
= 12397 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 1628
imp 12396 12406
all 12407
spec 1649 142 12270
spec 12408 17 12409
spec 12392 127 12410
mp 398 12411 2929
+ 142 2719
= 12243 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
+ 542 11476
= 12421 12259
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
+ 17 11476
+ 542 4051
= 12429 12430
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12428 12437
+ 17 11497
= 12439 11499
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
all 12444
imp 12445 89
imp 12405 12446
all 12447
spec 1640 142 2929
spec 12448 127 12449
spec 12438 17 12450
mp 12420 12451 2929
mp 11473 12412 12452
mp 12382 12383 12453
mp 12336 12374 12454
mp 446 12291 2929
mp 12166 12455 12456
mp 12328 12329 12457
mp 527 12320 12458
mp 398 12459 2929
intro 12460
intro 12461
gen 12462
mp 1665 12299 12463
intro 12464
mp 1668 12298 12465
intro 12466
intro 12467
intro 12468
gen 12469
gen 12470
gen 12471
gen 12472
mp 1677 12147 12473
intro 12474
+ 0 1620
= 1619 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
+ 17 11617
= 12484 1575
imp 12485 89
all 12486
imp 12487 89
spec 12481 0 2929
+ 5 11610
= 12490 12149
spec 12486 1 2929
= 12484 1
= 163 1
+ 0 163
= 1 12495
= 12495 1
+ 0 2552
spec 3 2552 2929
= 12495 2
refl 12149
law 12501
subst 12500 70 2552 10596 12502
subst 12497 12498 2552 12499 12503
subst 12496 12149 2552 12504 12502
subst 12494 2552 12149 12505 10596
subst 10595 70 5 2929 10598
subst 768 70 12149 12506 12507
+ 5 0
add0 5
law 12510
= 12484 25
refl 12490
law 12513
subst 12512 11610 0 11625 12514
subst 12493 12509 5 12511 12515
subst 12493 5 12149 12508 12516
mp 12491 12492 12517
intro 12518
mp 12488 12489 12519
intro 12520
mp 12483 2929 12521
intro 12522
gen 12523
mp 943 2929 12524
intro 12525
dne 12526
intro 12527
gen 12528
gen 12529
mp 1654 12475 12530
intro 12531
+ 127 2719
= 11465 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
+ 142 4051
= 11477 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
+ 542 11497
+ 394 4145
= 12549 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
* 549 378
+ 394 12558
= 12559 12541
imp 12560 89
all 12561
imp 12562 89
spec 12555 69 2929
* 542 69
+ 142 12565
* 542 70
+ 127 12567
= 12566 12568
spec 12561 70 2929
= 12559 1
* 10808 5
+ 142 12572
* 6144 17
+ 394 12574
= 12575 1
+ 394 10808
= 12577 1
= 11465 1
+ 127 10809
* 6144 5
+ 142 12581
= 12582 1
* 1 7395
+ 12584 127
* 549 163
+ 142 12586
= 1 12587
= 12587 1
+ 127 12584
+ 1 142
= 143 12591
spec 15 127 2929
spec 12592 12584 12593
= 12587 143
= 12586 1
* 542 2552
* 549 9250
= 12598 1
* 1 10808
* 5 6144
= 12601 59
= 4051 6651
spec 66 542 2929
spec 12603 17 12604
refl 12600
law 12606
subst 12602 10808 7395 12605 12607
* 6628 17
* 2047 1
* 5 4051
= 12610 12611
spec 85 542 6759
spec 12612 17 12613
* 2719 17
* 11476 127
= 12616 2246
spec 12603 1 12604
refl 12615
law 12619
subst 12617 2719 6628 12618 12620
= 1 12616
* 11476 1
* 549 59
= 12623 12624
* 11497 1
* 720 59
= 12626 12627
all 12628
spec 86 542 2929
spec 12629 1 12630
spec 12625 17 12631
subst 12622 12615 12597 12632 12620
subst 12599 12615 12609 12621 12633
subst 12599 12609 12600 12614 12634
subst 12599 12600 12584 12608 12635
= 12586 4051
refl 12567
law 12638
subst 12637 70 2552 10596 12639
subst 12596 12597 12584 12636 12640
refl 12568
law 12642
subst 12595 12567 12584 12641 12643
subst 12589 12590 12585 12594 12644
subst 12588 12568 12585 12645 12643
= 12582 143
= 12581 1
* 7395 1
* 8142 5
= 12650 1
* 17 6628
* 127 2047
= 12653 1
* 2552 542
spec 11083 542 11084
* 70 542
* 163 549
= 12658 6651
refl 12657
law 12660
subst 12659 70 2552 10596 12661
= 1 12658
spec 10969 542 11094
subst 12663 12657 12652 12664 12661
subst 12654 12657 12655 12662 12665
subst 12654 12655 12584 12656 12666
* 17 2719
* 127 11476
= 12669 268
refl 12668
law 12671
subst 12670 2719 6628 12618 12672
* 8142 1
* 127 4051
= 12674 12675
spec 11092 542 11093
spec 12676 1 12677
subst 12651 12668 12652 12673 12678
subst 12651 12652 12584 12667 12679
= 12581 64
refl 10809
law 12682
subst 12681 10808 7395 12605 12683
subst 12648 12649 12584 12680 12684
refl 12580
law 12686
subst 12647 10809 12584 12685 12687
subst 12583 12590 12585 12594 12688
subst 12583 12585 12568 12646 12689
+ 142 64
= 11465 12691
= 1 6144
refl 10808
law 12694
subst 12693 10808 394 2929 12695
refl 1589
law 12697
subst 12692 394 10808 12696 12698
subst 12579 12580 12568 12690 12699
subst 12578 1589 12568 12700 2929
+ 394 2552
= 12575 12702
refl 12573
law 12704
subst 12703 10808 394 2929 12705
subst 12576 1587 12568 12701 12706
* 5 7395
+ 12708 142
= 1 12575
+ 142 12708
spec 6836 12708 6837
= 12575 2518
= 12574 1
* 7395 5
* 8142 17
= 12716 1
* 17 2126
* 127 5341
= 12719 1
* 1069 542
= 11076 11099
spec 10970 17 10971
spec 12722 542 12723
* 69 542
* 378 549
= 12726 6651
refl 12725
law 12728
subst 12727 69 1069 3861 12729
= 1 12726
= 1751 11041
spec 11092 5 11093
spec 12732 542 12733
subst 12731 12725 12718 12734 12729
subst 12720 12725 12721 12730 12735
subst 12720 12721 12708 12724 12736
* 17 10810
* 549 17
* 127 12739
= 12740 268
spec 12603 5 12604
refl 12738
law 12743
subst 12741 10810 2126 12742 12744
spec 12676 5 12677
subst 12717 12738 12718 12745 12746
subst 12717 12718 12708 12737 12747
= 12574 2552
refl 12572
law 12750
subst 12749 10808 7395 12605 12751
subst 12714 12715 12708 12748 12752
subst 12713 12572 12708 12753 12705
subst 12576 12711 12709 12712 12754
subst 12710 12573 12709 12755 12705
= 12559 2518
= 12558 1
* 542 1069
* 549 929
= 12760 1
* 5 10808
* 17 6144
= 12763 70
refl 12762
law 12765
subst 12764 10808 7395 12605 12766
* 2126 17
* 17 4051
= 5342 12769
spec 10970 542 10971
spec 12770 17 12771
* 10810 17
* 12739 127
= 12774 2246
refl 12773
law 12776
subst 12775 10810 2126 12742 12777
= 1 12774
* 12739 1
* 549 70
= 12780 12781
spec 12629 5 12630
spec 12782 17 12783
subst 12779 12773 12759 12784 12777
subst 12761 12773 12768 12778 12785
subst 12761 12768 12762 12772 12786
subst 12761 12762 12708 12767 12787
= 12558 4051
refl 12565
law 12790
subst 12789 69 1069 3861 12791
subst 12758 12759 12708 12788 12792
refl 12566
law 12794
subst 12757 12565 12708 12793 12795
subst 12571 12711 12709 12712 12796
subst 12571 12709 12573 12756 12797
subst 12571 12573 12568 12707 12798
mp 12569 12570 12799
intro 12800
mp 12563 12564 12801
intro 12802
mp 12557 2929 12803
intro 12804
gen 12805
mp 1592 2929 12806
intro 12807
dne 12808
mp 12548 2929 12809
intro 12810
gen 12811
mp 1595 2929 12812
intro 12813
dne 12814
mp 12540 2929 12815
intro 12816
gen 12817
mp 1644 2929 12818
intro 12819
dne 12820
intro 12821
intro 12822
gen 12823
gen 12824
gen 12825
gen 12826
mp 1651 12532 12827
intro 12828
spec 11471 1 2929
= 1621 1619
spec 11459 5 2929
+ 142 10801
= 1 12833
refl 1619
law 12835
subst 12834 1619 1621 2929 12836
mp 12831 12832 12837
intro 12838
mp 11461 12830 12839
intro 12840
mp 11473 2929 12841
intro 12842
gen 12843
mp 1624 2929 12844
intro 12845
dne 12846
mp 11464 2929 12847
intro 12848
gen 12849
mp 1627 2929 12850
intro 12851
dne 12852
intro 12853
gen 12854
gen 12855
gen 12856
mp 1641 12829 12857
intro 12858
= 12243 12533
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
= 12421 12541
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
+ 549 11497
= 12874 12550
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
* 896 5
+ 720 12882
+ 542 4242
= 12883 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
* 720 148
+ 549 12892
= 12893 12550
imp 12894 89
all 12895
imp 12896 89
spec 12889 150 2929
* 549 150
+ 542 12899
* 549 25
+ 142 12901
= 12900 12902
spec 12895 25 2929
= 12893 1
+ 542 6144
+ 12906 11476
* 720 142
+ 549 12908
* 720 17
+ 12909 12910
= 12911 1
+ 394 12739
+ 12913 11476
+ 542 6185
+ 12915 12910
= 12916 1
+ 11477 12739
+ 542 12910
+ 12919 6185
= 12920 1
+ 12541 12739
+ 394 11497
+ 12923 6185
= 12924 1
+ 5341 142
+ 6651 12926
* 720 150
+ 394 12928
= 1 12929
= 12929 1
+ 6651 5341
+ 142 12932
+ 2200 5355
+ 394 12934
= 12935 1
+ 142 5341
+ 6651 12937
+ 394 5355
+ 2200 12939
+ 2200 1
= 12940 12941
spec 6836 5341 6837
refl 12938
law 12944
subst 12942 12937 12926 12943 12945
+ 394 12941
+ 2200 2518
= 12947 12948
spec 6848 6651 6849
spec 12949 5341 12950
subst 12936 12938 12927 12946 12951
= 12929 2518
= 12928 1
* 549 42
+ 5 127
* 720 12956
= 12957 1
+ 4051 12739
+ 11497 6185
= 12960 1
+ 6651 12739
+ 2200 6185
= 12963 12941
= 4145 8485
spec 66 549 2929
spec 12965 17 12966
refl 12962
law 12968
subst 12964 12739 5341 12967 12969
+ 1 6185
= 12960 12971
spec 12965 1 12966
refl 12959
law 12974
subst 12972 4051 6651 12973 12975
subst 12961 12962 12932 12970 12976
* 720 8
+ 11497 4145
= 12978 12979
* 896 8
+ 12882 4242
= 12981 12982
all 12983
spec 74 549 2929
spec 12984 1 12985
spec 12980 17 12986
subst 12958 12959 12932 12977 12987
= 12928 4145
spec 6857 1 6858
refl 12901
law 12991
subst 12989 25 42 12990 12992
subst 12954 12955 12932 12988 12993
refl 12902
law 12995
subst 12953 12901 12932 12994 12996
subst 12931 12933 12927 12952 12997
subst 12930 12902 12927 12998 12996
+ 6651 142
+ 13000 5341
+ 2200 394
+ 13002 5355
= 13003 1
+ 13002 1
= 13005 12948
* 17 896
+ 13007 5
+ 13008 1
+ 13007 8
= 13009 13010
all 13011
spec 23 6651 2929
spec 13012 142 13013
spec 13006 5341 13014
subst 13004 12938 12927 12946 13015
+ 13000 12739
+ 13002 6185
= 13018 13005
refl 13017
law 13020
subst 13019 12739 5341 12967 13021
= 12924 12971
= 12923 1
+ 142 6651
spec 6836 6651 6837
= 12923 2518
refl 12541
law 13028
subst 13027 4051 6651 12973 13029
subst 13024 13025 13000 13026 13030
refl 12922
law 13032
subst 13023 12541 13000 13031 13033
subst 12925 13017 13001 13022 13034
subst 12925 13001 12927 13016 13035
subst 12925 12927 12902 12999 13036
= 12920 12971
refl 12918
law 13039
subst 13038 11477 12541 2929 13040
subst 12921 12922 12902 13037 13041
+ 5341 394
+ 2047 13043
= 1 12920
+ 2047 394
+ 13046 5341
* 17 720
+ 13048 542
+ 13049 5355
= 13050 1
+ 394 5341
+ 2047 13052
+ 542 5355
+ 13048 13054
+ 13048 1
= 13055 13056
+ 1 542
= 2669 13058
spec 15 394 2929
spec 13059 5341 13060
refl 13053
law 13062
subst 13057 13052 13043 13061 13063
+ 13049 1
+ 13048 2669
= 13065 13066
+ 7024 5
+ 13068 1
+ 7024 8
= 13069 13070
all 13071
spec 23 2047 2929
spec 13072 394 13073
spec 13067 5341 13074
subst 13051 13053 13044 13064 13075
+ 13046 12739
+ 13049 6185
= 13078 13065
refl 13077
law 13080
subst 13079 12739 5341 12967 13081
= 12919 1
+ 394 2047
spec 13059 2047 13060
= 12919 2669
spec 12965 5 12966
refl 11477
law 13088
subst 13086 11476 2047 13087 13089
subst 13083 13084 13046 13085 13090
subst 13038 11477 13046 13091 13040
subst 12921 13077 13047 13082 13092
subst 12921 13047 13044 13076 13093
subst 13045 12918 13044 13094 13040
+ 13043 2047
+ 5355 542
+ 13097 13048
= 13098 1
+ 5341 13046
+ 5355 13056
+ 5355 1
+ 13048 13102
= 13101 13103
+ 5404 8
+ 5404 1
+ 5 13106
= 13105 13107
all 13108
spec 34 5341 2929
spec 13109 2047 13110
spec 13104 394 13111
+ 5341 13084
+ 542 13048
+ 5355 13114
= 13115 13102
refl 13113
law 13117
subst 13116 13084 13046 13085 13118
+ 13097 1
+ 5355 2669
= 13120 13121
+ 5404 5
+ 13123 1
= 13124 13105
all 13125
spec 23 5341 2929
spec 13126 394 13127
spec 13122 2047 13128
subst 13099 13113 13100 13119 13129
subst 13099 13100 13044 13112 13130
+ 13043 11476
+ 13097 12910
= 13133 13120
refl 13132
law 13135
subst 13134 11476 2047 13087 13136
+ 1 12910
= 12916 13138
= 12915 1
= 12915 2669
refl 12913
law 13142
subst 13141 12739 5341 12967 13143
subst 13140 13052 13043 13061 13144
refl 12914
law 13146
subst 13139 12913 13043 13145 13147
subst 12917 13132 13096 13137 13148
subst 12917 13096 13044 13131 13149
subst 12917 13044 12918 13095 13150
subst 12917 12918 12902 13042 13151
= 12911 13138
refl 12907
law 13154
subst 13153 12906 12913 2929 13155
subst 12912 12914 12902 13152 13156
+ 8142 542
+ 2047 13158
= 1 12911
+ 13158 2047
* 142 720
+ 13162 549
+ 13163 13048
= 13164 1
+ 2047 542
+ 8142 13166
+ 13162 13056
+ 13162 1
+ 13048 13169
= 13168 13170
* 394 896
+ 13172 8
+ 13172 1
+ 5 13174
= 13173 13175
all 13176
spec 34 8142 2929
spec 13177 2047 13178
spec 13171 542 13179
+ 542 2047
+ 8142 13181
+ 549 13048
+ 13162 13183
= 13184 13169
+ 1 549
= 4285 13186
spec 15 542 2929
spec 13187 2047 13188
refl 13182
law 13190
subst 13185 13181 13166 13189 13191
+ 13163 1
+ 13162 4285
= 13193 13194
+ 13172 5
+ 13196 1
= 13197 13173
all 13198
spec 23 8142 2929
spec 13199 542 13200
spec 13195 2047 13201
subst 13165 13182 13167 13192 13202
subst 13165 13167 13159 13180 13203
+ 13158 11476
+ 13163 12910
= 13206 13193
refl 13205
law 13208
subst 13207 11476 2047 13087 13209
= 12909 1
+ 542 8142
spec 13187 8142 13188
= 12909 4285
spec 12965 127 12966
refl 12906
law 13216
subst 13214 6144 8142 13215 13217
subst 13211 13212 13158 13213 13218
subst 13153 12906 13158 13219 13155
subst 12912 13205 13161 13210 13220
subst 12912 13161 13159 13204 13221
subst 13160 12907 13159 13222 13155
+ 2047 8142
+ 542 13224
+ 13048 13162
+ 549 13226
= 13227 1
+ 2047 13212
+ 549 13162
+ 13048 13230
= 13231 13056
refl 13229
law 13233
subst 13232 13212 13158 13213 13234
+ 549 13056
+ 13048 4285
= 13236 13237
+ 720 8
+ 5 4415
= 13239 13240
all 13241
spec 34 542 2929
spec 13242 2047 13243
spec 13238 8142 13244
subst 13228 13229 13159 13235 13245
= 12893 4285
= 12892 1
* 549 12956
* 720 6822
= 13250 1
+ 11476 6144
+ 12910 12908
= 13253 1
+ 2047 6144
+ 13048 12908
= 13256 13056
refl 13255
law 13258
subst 13257 6144 8142 13215 13259
+ 1 12908
= 13253 13261
refl 13252
law 13263
subst 13262 11476 2047 13087 13264
subst 13254 13255 13224 13260 13265
* 720 25
+ 12910 4145
= 13267 13268
spec 12984 5 12985
spec 13269 127 13270
subst 13251 13252 13224 13266 13271
= 12892 4145
spec 12592 5 12593
refl 12899
law 13275
subst 13273 150 12956 13274 13276
subst 13248 13249 13224 13272 13277
refl 12900
law 13279
subst 13247 12899 13224 13278 13280
subst 12905 13225 13159 13246 13281
subst 12905 13159 12907 13223 13282
subst 12905 12907 12902 13157 13283
mp 12903 12904 13284
intro 13285
mp 12897 12898 13286
intro 13287
mp 12891 2929 13288
intro 13289
gen 13290
mp 12544 2929 13291
intro 13292
dne 13293
mp 12881 2929 13294
intro 13295
gen 13296
mp 12547 2929 13297
intro 13298
dne 13299
mp 12873 2929 13300
intro 13301
gen 13302
mp 1592 2929 13303
intro 13304
dne 13305
mp 12866 2929 13306
intro 13307
gen 13308
mp 1595 2929 13309
intro 13310
dne 13311
intro 13312
intro 13313
gen 13314
gen 13315
gen 13316
gen 13317
mp 1618 12859 13318
intro 13319
+ 127 161
= 1620 13321
imp 13322 89
all 13323
imp 13324 89
= 1620 161
imp 13326 89
all 13327
imp 13328 89
= 1588 6909
imp 13330 89
all 13331
imp 13332 89
= 1588 142
imp 13334 89
all 13335
imp 13336 89
imp 13333 13337
imp 2461 13338
= 2719 18
imp 13340 89
all 13341
imp 13342 89
imp 13343 9773
imp 2762 13344
all 13345
spec 1572 127 2929
spec 13346 17 13347
spec 13339 163 13348
= 163 163
spec 13327 5 2929
refl 163
law 13352
mp 13350 13351 13353
intro 13354
mp 13329 13349 13355
= 268 1574
spec 13323 1 2929
= 1 13321
refl 1574
law 13360
subst 13359 1574 1575 2929 13361
+ 0 761
= 1 13363
= 13363 1
+ 0 2246
spec 3 2246 2929
= 13363 2
refl 1575
law 13369
subst 13368 268 2246 6765 13370
subst 13365 13366 2246 13367 13371
subst 13364 1575 2246 13372 13370
subst 6057 2246 1575 13373 6765
subst 6057 1575 1574 13362 13374
mp 13357 13358 13375
intro 13376
mp 13325 13356 13377
mp 1645 2929 13378
intro 13379
gen 13380
mp 1578 2929 13381
intro 13382
dne 13383
mp 272 2929 13384
intro 13385
gen 13386
mp 1581 2929 13387
intro 13388
dne 13389
intro 13390
gen 13391
gen 13392
mp 1585 13320 13393
intro 13394
+ 5 17
= 268 13396
imp 13397 89
all 13398
imp 13399 89
= 1620 18
imp 13401 89
all 13402
imp 13403 89
imp 13404 2602
imp 3838 13405
= 1588 18
imp 13407 89
all 13408
imp 13409 89
imp 13410 2461
imp 2564 13411
all 13412
spec 1567 17 2929
spec 13413 1 13414
spec 13406 5 13415
mp 1154 13416 2929
spec 11743 1 11744
subst 2602 8 13 13418 2929
mp 13400 13417 13419
intro 13420
intro 13421
gen 13422
gen 13423
gen 13424
mp 1573 13395 13425
intro 13426
+ 127 17
= 1620 13428
imp 13429 89
all 13430
= 1588 127
imp 13432 89
all 13433
imp 13434 89
+ 142 127
+ 13436 1
= 13437 142
imp 13438 89
all 13439
imp 13440 89
spec 102 142 2929
subst 2762 0 17 9396 13442
intro 13443
= 128 0
imp 13445 89
all 13446
imp 13447 89
spec 1480 17 2929
+ 127 142
+ 13450 1
+ 0 142
= 13451 13452
imp 13453 89
all 13454
imp 13455 89
+ 0 5
= 6910 13457
imp 13458 89
all 13459
imp 13460 89
= 143 0
imp 13462 89
all 13463
imp 13464 89
imp 13461 13465
+ 505 1
= 13467 18
imp 13468 89
all 13469
imp 13470 89
imp 13471 3292
all 13472
spec 181 17 2929
spec 13473 0 13474
spec 13466 127 13475
= 13437 13452
imp 13477 89
all 13478
imp 13479 89
= 13451 13436
imp 13481 89
all 13482
imp 13483 89
+ 142 394
+ 13485 1
+ 394 142
= 13486 13487
imp 13488 89
all 13489
imp 13490 89
+ 13487 1
= 13492 5
imp 13493 89
all 13494
imp 13495 89
= 13486 5
imp 13497 89
all 13498
imp 13499 89
imp 13496 13500
imp 13491 13501
+ 0 127
+ 394 542
+ 13504 1
= 13505 17
imp 13506 89
all 13507
imp 13508 89
= 13505 5
imp 13510 89
all 13511
imp 13512 89
imp 123 13513
imp 13509 13514
all 13515
+ 17 127
spec 140 13517 2929
spec 13516 13428 13518
spec 13502 13503 13519
= 13517 13428
= 13450 1
imp 13522 13500
spec 125 13517 2929
spec 13523 13428 13524
= 1 13436
spec 12592 17 12593
refl 13428
law 13528
subst 13526 13428 13517 13527 13529
mp 13521 13525 13530
mp 13484 13520 13531
= 143 13452
imp 13533 89
all 13534
imp 13535 89
= 13492 394
imp 13537 89
all 13538
imp 13539 89
imp 3296 13496
imp 13540 13541
+ 542 394
+ 13543 1
= 13544 17
imp 13545 89
all 13546
imp 13547 89
= 13544 5
imp 13549 89
all 13550
imp 13551 89
imp 123 13552
imp 13548 13553
all 13554
spec 140 13428 2929
spec 13555 127 13556
spec 13542 13503 13557
mp 13441 13558 2929
= 127 13503
imp 3508 3296
spec 125 127 2929
spec 13561 13503 13562
= 1 13452
spec 3 127 2929
refl 13503
law 13566
subst 13564 13503 127 13565 13567
mp 13560 13563 13568
mp 13536 13559 13569
mp 13480 13532 13570
mp 13456 13476 13571
mp 13448 13449 13572
mp 780 13444 13573
intro 13574
= 11881 142
imp 13576 89
all 13577
imp 13578 89
= 13437 1586
imp 13580 89
all 13581
imp 13582 89
= 13492 10808
imp 13584 89
all 13585
imp 13586 89
+ 10808 1
= 13588 5
imp 13589 89
all 13590
imp 13591 89
imp 13592 13496
imp 13587 13593
spec 13555 1620 13556
spec 13594 127 13595
= 13428 1620
= 13436 1
imp 13598 13496
spec 125 13428 2929
spec 13599 1620 13600
= 1 1586
refl 1620
law 13603
subst 13602 1620 13428 2929 13604
mp 13597 13601 13605
mp 13583 13596 13606
= 11672 142
imp 13608 89
all 13609
imp 13610 89
= 11881 10801
imp 13612 89
all 13613
imp 13614 89
= 13588 6003
imp 13616 89
all 13617
imp 13618 89
+ 6003 1
= 13620 5
imp 13621 89
all 13622
imp 13623 89
imp 13624 13592
imp 13619 13625
+ 6144 1
= 13627 17
imp 13628 89
all 13629
imp 13630 89
= 13627 5
imp 13632 89
all 13633
imp 13634 89
imp 123 13635
imp 13631 13636
all 13637
spec 140 1620 2929
spec 13638 761 13639
spec 13626 127 13640
= 2518 394
imp 13642 89
all 13643
imp 13644 89
= 2669 542
imp 13646 89
all 13647
imp 13648 89
= 13588 10810
imp 13650 89
all 13651
imp 13652 89
imp 123 13653
imp 13649 13654
= 4285 549
imp 13656 89
all 13657
imp 13658 89
+ 12739 1
= 13660 11476
imp 13661 89
all 13662
imp 13663 89
imp 123 13664
imp 13659 13665
all 13666
= 4415 127
imp 13668 89
all 13669
imp 13670 89
+ 12910 1
= 13672 163
imp 13673 89
all 13674
imp 13675 89
imp 123 13676
imp 13671 13677
all 13678
all 13679
spec 172 142 2929
spec 13680 142 13681
spec 13667 1 13682
spec 13655 5 13683
spec 107 142 2929
mp 13645 13684 13685
imp 302 294
spec 221 5 2929
spec 13687 1 13688
mp 215 13689 2929
mp 219 13686 13690
mp 13615 13641 13691
= 761 127
= 10801 1
imp 13694 13624
spec 125 761 2929
spec 13695 127 13696
mp 13693 13697 2929
mp 13611 13692 13698
mp 13579 13607 13699
mp 13441 13575 13700
mp 13435 2929 13701
intro 13702
= 2719 142
imp 13704 89
all 13705
imp 13706 89
spec 13705 1 2929
= 11457 13436
+ 1 10810
= 13710 12591
= 10810 142
imp 13711 13712
+ 1 12739
= 13714 13
= 12739 5
imp 13715 13716
all 13717
spec 46 1588 2929
spec 13718 127 13719
spec 13713 142 13720
= 12243 1
+ 10801 1588
+ 6003 10810
= 13724 1
* 394 25
* 542 150
= 13727 1
= 13727 2719
refl 13726
law 13730
subst 13729 25 5 2929 13731
subst 13728 1586 13436 2929 13732
= 1 13727
* 542 128
+ 6003 2719
= 13735 13736
* 549 8
+ 11476 4051
= 13738 13739
all 13740
spec 74 394 2929
spec 13741 17 13742
spec 13737 1 13743
subst 13734 13726 13723 13744 13731
subst 13725 13726 13436 13733 13745
= 12243 13710
= 1 6003
refl 10801
law 13749
subst 13748 10801 142 2929 13750
refl 11457
law 13752
subst 13747 142 10801 13751 13753
subst 13722 13723 13436 13746 13754
mp 13709 13721 13755
mp 13432 13708 13756
intro 13757
mp 13707 2929 13758
intro 13759
gen 13760
mp 122 2929 13761
intro 13762
dne 13763
mp 13435 2929 13764
intro 13765
mp 215 13703 13766
intro 13767
dne 13768
mp 13435 2929 13769
intro 13770
gen 13771
mp 13431 2929 13772
intro 13773
dne 13774
mp 3838 2929 13775
intro 13776
gen 13777
mp 271 2929 13778
intro 13779
dne 13780
intro 13781
intro 13782
gen 13783
gen 13784
gen 13785
mp 1568 13427 13786
intro 13787
mp 1543 2929 2929
intro 13789
intro 13790
mp 1545 2929 13791
intro 13792
dne 13793
mp 298 2929 2929
intro 13795
intro 13796
mp 1542 13794 13797
intro 13798
dne 13799
mp 298 2929 13800
mp 1545 2929 3878
intro 13802
dne 13803
mp 446 2929 13804
imp 527 446
imp 398 13806
all 13807
imp 13808 89
imp 2786 13809
imp 13810 89
imp 13811 89
imp 2806 13812
mp 13811 2929 2929
intro 13814
intro 13815
mp 13813 2929 13816
intro 13817
dne 13818
mp 13808 2929 2929
intro 13820
intro 13821
mp 13810 13819 13822
intro 13823
dne 13824
spec 13807 1 13825
mp 527 13826 2929
mp 446 13827 2929
intro 13828
intro 13829
gen 13830
mp 1549 13805 13831
intro 13832
mp 1552 13801 13833
intro 13834
intro 13835
gen 13836
gen 13837
gen 13838
mp 1559 13788 13839
intro 13840
imp 1514 89
all 13842
imp 13843 89
imp 11669 89
all 13845
imp 13846 89
spec 13845 1 2929
imp 791 11669
imp 766 11696
all 13850
imp 11790 11722
all 13852
all 13853
spec 1518 127 2929
spec 13854 17 13855
spec 13851 5 13856
spec 13849 1 13857
mp 822 13858 2929
mp 1514 13848 13859
intro 13860
mp 13847 2929 13861
intro 13862
gen 13863
mp 1493 2929 13864
intro 13865
dne 13866
mp 13844 2929 13867
intro 13868
gen 13869
mp 1496 12071 13870
intro 13871
dne 13872
mp 1535 2929 13873
intro 13874
= 5 5
imp 206 13876
+ 59 17
= 13878 17
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 201 13883
imp 13884 89
imp 259 13885
imp 13886 89
imp 13877 13887
imp 13888 89
spec 1533 5 2929
intro 4716
mp 13877 2929 13891
mp 13886 13892 12134
intro 13893
mp 13889 13890 13894
intro 13895
mp 1535 2929 13896
intro 13897
mp 207 13875 13898
intro 13899
dne 13900
gen 13901
gen 13902
mp 1537 13841 13903
intro 13904
= 246 183
imp 13906 89
all 13907
imp 13908 89
imp 201 259
imp 13909 13910
imp 123 259
imp 255 13912
all 13913
spec 140 51 2929
spec 13914 208 13915
spec 13911 17 13916
imp 112 250
spec 190 0 2929
spec 13918 1 13919
mp 112 13920 12065
mp 250 13917 13921
mp 821 2929 11268
intro 13923
dne 13924
mp 453 13922 13925
mp 523 9394 13926
mp 9389 13927 9396
intro 13928
dne 13929
intro 13930
mp 1502 2929 13931
mp 453 2929 13925
spec 1505 5 2929
mp 821 2929 11805
intro 13935
dne 13936
mp 819 13934 13937
intro 13938
mp 1507 13933 13939
intro 13940
intro 13941
mp 1511 13932 13942
intro 13943
intro 13944
gen 13945
gen 13946
gen 13947
gen 13948
mp 1519 13905 13949
intro 13950
spec 367 1 2929
mp 259 13952 2929
imp 807 89
all 13954
imp 13955 89
imp 11590 89
all 13957
imp 13958 89
subst 1399 5 208 2929 4716
= 7 183
imp 13961 89
all 13962
imp 13963 89
* 183 1
+ 13965 5
= 13966 142
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 13964 13971
imp 13972 89
imp 13973 89
all 13974
spec 330 1 2929
spec 329 17 13976
+ 6109 1
= 13978 394
imp 13979 89
imp 9700 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
+ 598 1
= 13989 542
imp 13990 89
imp 9744 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
spec 13997 1 2929
imp 616 13968
imp 14001 89
spec 13983 5 2929
mp 616 2929 2929
mp 13967 14004 2929
intro 14005
mp 14002 14003 14006
intro 14007
mp 13985 14000 14008
intro 14009
mp 13999 2929 14010
intro 14011
gen 14012
mp 13969 2929 14013
intro 14014
dne 14015
intro 14016
mp 13970 2929 2929
intro 14018
intro 14019
mp 13972 2929 14020
intro 14021
dne 14022
mp 13970 14017 14023
intro 14024
mp 13964 2929 2929
intro 14026
intro 14027
mp 13972 2929 14028
intro 14029
dne 14030
mp 13964 14025 14031
intro 14032
mp 13973 14033 2929
mp 13988 2929 14034
intro 14035
gen 14036
mp 13975 13977 14037
intro 14038
dne 14039
subst 13959 208 5 13960 14040
mp 13956 2929 14041
intro 14042
gen 14043
mp 211 13953 14044
intro 14045
dne 14046
intro 14047
gen 14048
gen 14049
mp 1500 13951 14050
intro 14051
mp 102 2929 10906
spec 92 1 2929
mp 92 2929 14054
intro 2929
intro 14056
gen 14057
mp 1484 14055 14058
intro 14059
mp 1487 14053 14060
intro 14061
gen 14062
mp 1491 14052 14063
intro 14064
spec 229 1 2929
spec 228 0 14066
mp 1479 14067 2929
mp 112 14068 12065
intro 14069
gen 14070
mp 1481 14065 14071
intro 14072
spec 10326 1 10327
mp 1210 2929 3894
intro 14075
dne 14076
mp 1120 14074 14077
subst 1205 1 51 2929 6540
mp 10324 14078 14079
intro 14080
spec 1472 1 2929
mp 1471 14082 2929
mp 1203 14081 14083
intro 14084
intro 14085
gen 14086
mp 1476 14073 14087
intro 14088
spec 1466 1 2929
spec 1465 51 14090
mp 1471 14091 2929
mp 97 14092 10626
intro 14093
gen 14094
mp 1473 14089 14095
intro 14096
imp 294 768
imp 136 14098
spec 229 5 2929
spec 14099 1 14100
imp 207 136
imp 1154 14102
spec 1347 5 2929
spec 14103 1 14104
mp 944 14105 2929
mp 207 14106 2929
mp 123 14101 14107
spec 1347 1 2929
spec 1346 5 14109
mp 298 14110 2929
mp 1340 14111 2929
mp 219 14108 14112
mp 119 2929 14113
intro 14114
subst 119 0 5 5375 2929
intro 14116
= 48 17
imp 14118 89
all 14119
imp 14120 89
spec 1338 5 2929
subst 446 1 0 2929 2929
mp 14121 14122 14123
mp 781 14117 14124
subst 1205 1 5 14125 6540
mp 119 2929 14126
intro 14127
mp 207 14115 14128
intro 14129
dne 14130
mp 119 2929 14131
intro 14132
subst 768 0 1 12130 2929
intro 14134
spec 1338 1 2929
subst 298 5 0 2929 2929
mp 1337 14136 14137
mp 206 14135 14138
mp 119 2929 14139
intro 14140
mp 1340 14133 14141
intro 14142
dne 14143
intro 14144
intro 14145
gen 14146
gen 14147
mp 1467 14097 14148
intro 14149
spec 1453 1 2929
mp 1450 2929 2929
intro 14152
intro 14153
mp 1452 14151 14154
intro 14155
dne 14156
imp 1154 944
imp 2786 14158
spec 1157 5 3815
spec 14159 17 14160
mp 298 14161 2929
mp 2786 14162 2929
mp 446 3948 14163
intro 14164
intro 14165
intro 14166
gen 14167
mp 1445 3892 14168
intro 14169
mp 1448 14157 14170
intro 14171
mp 1417 2929 2929
intro 14173
intro 14174
mp 1456 2929 14175
intro 14176
dne 14177
mp 1417 14172 14178
intro 14179
mp 1456 2929 13797
intro 14181
dne 14182
mp 298 14180 14183
intro 14184
mp 1457 2929 2929
intro 14186
intro 14187
mp 1459 2929 14188
intro 14189
dne 14190
mp 1457 14185 14191
intro 14192
mp 1459 2929 3894
intro 14194
dne 14195
mp 1120 14193 14196
intro 14197
mp 1460 14198 2929
intro 14199
gen 14200
gen 14201
mp 1463 14150 14202
intro 14203
mp 1120 2929 14077
spec 1225 1 2929
spec 1224 5 14206
mp 298 14207 2929
mp 1120 14208 2929
mp 409 14209 2929
mp 1405 14210 2929
intro 14211
intro 14212
intro 14213
gen 14214
mp 1445 14205 14215
intro 14216
intro 14217
mp 1449 2929 14218
spec 1359 1 2929
mp 1120 14220 2929
mp 1212 14221 2929
spec 1429 1 2929
mp 1120 14223 2929
mp 409 14224 2929
mp 298 14225 2929
intro 14226
mp 409 2929 2929
intro 14228
intro 14229
mp 1350 2929 14230
intro 14231
dne 14232
mp 409 14227 14233
intro 14234
mp 1350 2929 3894
intro 14236
dne 14237
mp 1120 14235 14238
intro 14239
mp 1351 2929 2929
intro 14241
intro 14242
mp 1353 2929 14243
intro 14244
dne 14245
mp 1351 14240 14246
intro 14247
mp 1353 2929 13797
intro 14249
dne 14250
mp 298 14248 14251
intro 14252
mp 1354 14253 2929
mp 89 2929 14254
intro 14255
gen 14256
mp 1356 14222 14257
intro 14258
dne 14259
intro 14260
dne 14261
intro 14262
mp 1445 2929 2929
intro 14264
intro 14265
mp 1447 2929 14266
intro 14267
dne 14268
mp 1445 14263 14269
intro 14270
mp 1447 2929 3894
intro 14272
dne 14273
mp 1120 14271 14274
intro 14275
mp 1448 14276 2929
intro 14277
mp 1450 14219 14278
intro 14279
gen 14280
mp 1454 14204 14281
intro 14282
mp 1427 2929 10339
spec 1224 17 14206
mp 446 14285 2929
mp 1120 14286 2929
mp 453 14287 2929
= 695 1361
imp 14289 89
all 14290
imp 14291 89
= 592 369
imp 14293 89
all 14294
imp 14295 89
imp 409 2807
imp 1120 14297
all 14298
imp 10378 89
imp 14299 14300
imp 14296 14301
imp 1120 14302
imp 2598 14303
spec 1422 17 2929
spec 14304 5 14305
mp 1861 14306 2929
mp 1221 14307 2929
mp 14292 14308 2929
mp 2790 14309 2929
mp 1867 14288 14310
intro 14311
intro 14312
intro 14313
gen 14314
mp 1430 14284 14315
intro 14316
mp 1433 3926 14317
intro 14318
intro 14319
intro 14320
intro 14321
intro 14322
gen 14323
gen 14324
mp 1442 14283 14325
intro 14326
= 246 845
imp 14328 89
all 14329
imp 14330 89
imp 1120 259
imp 14331 14332
spec 13914 845 13915
spec 14333 1 14334
spec 117 51 2929
mp 14331 14335 14336
mp 1120 14337 2929
mp 259 13952 14338
imp 219 2787
imp 1120 14340
all 14341
= 592 1243
imp 14343 89
all 14344
imp 14345 89
imp 219 2807
imp 1120 14347
all 14348
imp 14349 14300
imp 14346 14350
imp 2598 14351
spec 1409 17 2929
spec 14352 1 14353
mp 1861 14354 2929
subst 14296 5 208 2929 2929
mp 1374 14355 14356
imp 786 2807
imp 1120 14358
spec 14359 1 2929
mp 1120 14360 2929
subst 1501 17 6 2929 3734
spec 190 1 2929
spec 189 5 14363
mp 219 14364 2929
subst 201 6 17 14362 14365
mp 453 14361 14366
intro 14367
intro 14368
gen 14369
mp 14342 14357 14370
mp 1867 2929 14371
intro 14372
gen 14373
mp 211 14339 14374
intro 14375
dne 14376
intro 14377
intro 14378
intro 14379
intro 14380
gen 14381
gen 14382
mp 1423 14327 14383
intro 14384
= 1249 142
imp 14386 89
all 14387
imp 14388 89
imp 14346 89
imp 14389 14390
imp 14391 89
imp 14392 123
all 14393
imp 14394 1170
imp 1120 14395
all 14396
imp 14397 89
imp 1221 14398
imp 14399 89
imp 1405 14400
imp 14400 1405
imp 14402 89
imp 14401 14403
spec 1394 5 2929
mp 14402 2929 2929
intro 14406
intro 14407
mp 14404 14405 14408
intro 14409
dne 14410
imp 294 2787
imp 1120 14412
spec 14413 1 2929
mp 1120 14414 2929
imp 7708 89
imp 14416 294
spec 1162 5 2929
spec 14417 1 14418
imp 14392 89
all 14420
spec 1289 17 2929
= 592 142
imp 14423 89
all 14424
imp 14425 89
spec 196 127 2929
* 313 313
+ 14428 1
= 14429 142
imp 14430 89
all 14431
imp 14432 89
= 592 14428
imp 14434 89
all 14435
imp 14436 89
* 591 591
= 3016 14438
imp 14439 89
all 14440
imp 14441 89
+ 14438 1
= 14443 5
imp 14444 89
all 14445
imp 14446 89
imp 14447 3213
imp 14442 14448
= 3054 17
imp 14450 89
all 14451
imp 14452 89
imp 123 3453
imp 14453 14454
all 14455
* 183 183
spec 140 313 2929
spec 14456 14457 14458
spec 14449 127 14459
mp 14437 14460 2929
= 14429 369
imp 14462 89
all 14463
imp 14464 89
= 14443 1361
imp 14466 89
all 14467
imp 14468 89
= 1362 5
imp 14470 89
all 14471
imp 14472 89
imp 14473 14447
imp 14469 14474
* 593 593
+ 14476 1
= 14477 17
imp 14478 89
all 14479
imp 14480 89
= 14477 5
imp 14482 89
all 14483
imp 14484 89
imp 123 14485
imp 14481 14486
all 14487
* 1 1
spec 140 14457 2929
spec 14488 14489 14490
spec 14475 127 14491
= 14443 69
imp 14493 89
all 14494
imp 14495 89
imp 3203 14496
imp 7714 14497
= 3016 127
imp 14499 89
all 14500
imp 14501 89
+ 7516 1
= 14503 163
imp 14504 89
all 14505
imp 14506 89
imp 123 14507
imp 14502 14508
all 14509
= 3054 127
imp 14511 89
all 14512
imp 14513 89
* 2078 17
+ 14515 1
= 14516 163
imp 14517 89
all 14518
imp 14519 89
imp 123 14520
imp 14514 14521
all 14522
all 14523
spec 172 183 2929
spec 14524 1 14525
spec 14510 183 14526
spec 14498 1 14527
imp 136 3203
imp 1294 14529
spec 3216 5 3217
spec 14530 1 14531
mp 10172 14532 2929
= 1249 394
imp 14534 89
all 14535
imp 14536 89
= 3016 1243
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14537 14542
imp 14543 89
imp 14544 136
spec 14545 1 2929
mp 14392 14546 2929
mp 123 14533 14547
mp 7708 14528 14548
mp 7708 14549 14548
mp 14465 14492 14550
mp 14389 2929 2929
intro 14552
intro 14553
mp 14391 2929 14554
intro 14555
dne 14556
mp 14389 14551 14557
mp 14433 14461 14558
mp 14426 14427 14559
mp 89 2929 14560
intro 14561
gen 14562
mp 14421 14422 14563
intro 14564
dne 14565
intro 14566
mp 1160 14419 14567
mp 219 14415 14568
mp 446 14569 2929
intro 14570
intro 14571
intro 14572
gen 14573
mp 14397 3926 14574
intro 14575
mp 14400 14411 14576
intro 14577
intro 14578
intro 14579
gen 14580
gen 14581
mp 1410 14385 14582
intro 14583
imp 1377 89
all 14585
spec 1289 5 2929
imp 7708 1212
imp 1861 14588
imp 1154 14589
spec 1225 5 2929
spec 14590 17 14591
mp 2786 14592 2929
mp 1221 14593 2929
= 695 183
imp 14595 89
all 14596
imp 14597 89
imp 201 7708
imp 14598 14599
spec 7717 208 7718
spec 14600 17 14601
imp 136 8702
spec 190 5 2929
spec 14603 1 14604
imp 14392 136
spec 14606 1 2929
mp 1377 14607 2929
mp 123 14605 14608
mp 188 14602 14609
imp 14392 786
spec 1319 17 2929
mp 1861 2929 2929
intro 14613
intro 14614
mp 1866 2929 14615
intro 14616
dne 14617
mp 1861 14612 14618
spec 14611 1 14619
mp 1377 14620 2929
mp 453 14610 14621
mp 2029 14594 14622
mp 1867 14623 2929
mp 89 2929 14624
intro 14625
gen 14626
mp 14586 14587 14627
intro 14628
dne 14629
intro 14630
intro 14631
intro 14632
gen 14633
mp 1386 14205 14634
intro 14635
intro 14636
mp 1390 2929 14637
imp 14544 123
all 14639
imp 14640 2787
imp 1120 14641
spec 14642 1 2929
imp 10325 1120
imp 259 14644
spec 225 51 2929
spec 14645 1 14646
spec 1343 1 2929
spec 1342 17 14648
= 64 17
spec 444 5 2929
subst 9961 59 17 2929 10409
mp 14650 14651 14652
intro 14653
mp 446 14649 14654
spec 14333 17 14334
mp 14331 14656 14336
mp 1861 14657 2929
mp 523 9394 14658
mp 9389 14659 9396
intro 14660
mp 1760 14655 14661
mp 206 14662 12067
intro 14663
mp 9391 12066 14664
mp 259 14647 14665
imp 7708 769
spec 204 5 2929
spec 14667 17 14668
mp 2029 14669 2929
subst 1424 51 1 14079 6542
subst 6520 59 5 14671 6545
subst 768 59 17 2929 14672
mp 1714 14670 14673
intro 14674
refl 51
law 14676
subst 1203 51 1 2929 14677
mp 1203 14675 14678
intro 14679
mp 10325 14666 14680
mp 1120 14643 14681
= 1362 142
imp 14683 89
all 14684
imp 14685 89
* 127 127
+ 14687 1
= 14688 394
imp 14689 89
all 14690
imp 14691 89
imp 14692 14545
= 1362 542
imp 14694 89
all 14695
imp 14696 89
= 1249 542
imp 14698 89
all 14699
imp 14700 89
= 3054 1243
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 14701 14706
imp 14707 89
imp 14708 123
imp 14697 14709
all 14710
spec 1381 127 2929
spec 14711 5 14712
spec 14693 1 14713
all 789
imp 14715 89
= 1362 378
imp 14717 89
all 14718
imp 14719 89
= 14688 751
imp 14721 89
all 14722
imp 14723 89
= 11769 5
imp 14725 89
all 14726
imp 14727 89
= 14688 5
imp 14729 89
all 14730
imp 14731 89
imp 14728 14732
imp 14724 14733
* 142 142
+ 14735 1
= 14736 17
imp 14737 89
all 14738
imp 14739 89
= 14736 5
imp 14741 89
all 14742
imp 14743 89
imp 123 14744
imp 14740 14745
all 14746
spec 140 369 2929
spec 14747 69 14748
spec 14734 127 14749
= 128 142
imp 14751 89
all 14752
imp 14753 89
= 14688 761
imp 14755 89
all 14756
imp 14757 89
imp 136 14758
imp 14754 14759
= 162 1586
imp 14761 89
all 14762
imp 14763 89
imp 123 14764
imp 3507 14765
all 14766
= 11672 163
imp 14768 89
all 14769
imp 14770 89
imp 123 14771
imp 4096 14772
all 14773
all 14774
spec 172 5 2929
spec 14775 17 14776
spec 14767 5 14777
spec 14760 5 14778
imp 132 89
imp 665 89
imp 14781 393
spec 221 17 2929
spec 14782 5 14783
mp 14780 14784 2929
mp 405 14779 14785
mp 11135 14786 11153
mp 14720 14750 14787
imp 3821 14728
spec 125 69 2929
spec 14789 127 14790
mp 3819 14791 2929
mp 14716 14788 14792
mp 14686 14714 14793
mp 14392 14794 2929
intro 14795
gen 14796
mp 14394 14682 14797
mp 446 14798 14654
mp 89 2929 14799
intro 14800
all 14606
spec 14642 5 2929
mp 1221 14803 2929
= 14688 142
imp 14805 89
all 14806
imp 14807 89
= 14736 394
imp 14809 89
all 14810
imp 14811 89
imp 14544 665
imp 14812 14813
spec 14711 17 14712
spec 14814 1 14815
= 14688 378
imp 14817 89
all 14818
imp 14819 89
= 14736 751
imp 14821 89
all 14822
imp 14823 89
imp 14728 14744
imp 14824 14825
* 394 394
+ 14827 1
= 14828 17
imp 14829 89
all 14830
imp 14831 89
= 14828 5
imp 14833 89
all 14834
imp 14835 89
imp 123 14836
imp 14832 14837
all 14838
spec 140 1361 2929
spec 14839 69 14840
spec 14826 127 14841
= 143 142
imp 14843 89
all 14844
imp 14845 89
= 14736 761
imp 14847 89
all 14848
imp 14849 89
imp 665 14850
imp 14846 14851
= 11672 1586
imp 14853 89
all 14854
imp 14855 89
imp 123 14856
imp 13645 14857
all 14858
= 2669 127
imp 14860 89
all 14861
imp 14862 89
= 13588 163
imp 14864 89
all 14865
imp 14866 89
imp 123 14867
imp 14863 14868
all 14869
all 14870
spec 172 17 2929
spec 14871 17 14872
spec 14859 17 14873
spec 14852 5 14874
mp 9490 14875 9492
mp 132 14876 2929
mp 14820 14842 14877
mp 14716 14878 14792
mp 14808 14816 14879
mp 14392 14880 2929
intro 14881
gen 14882
mp 14802 14804 14883
mp 2786 14884 2929
mp 89 2929 14885
intro 14886
mp 215 14801 14887
intro 14888
dne 14889
mp 89 2929 14890
intro 14891
gen 14892
mp 297 2929 14893
intro 14894
dne 14895
intro 14896
mp 409 14897 14233
intro 14898
mp 1120 14899 14238
intro 14900
mp 1351 14901 14246
intro 14902
mp 298 14903 14251
intro 14904
mp 1354 14905 2929
mp 89 2929 14906
intro 14907
gen 14908
mp 1356 14222 14909
intro 14910
dne 14911
intro 14912
dne 14913
intro 14914
mp 1386 2929 2929
intro 14916
intro 14917
mp 1388 2929 14918
intro 14919
dne 14920
mp 1386 14915 14921
intro 14922
mp 1388 2929 3894
intro 14924
dne 14925
mp 1120 14923 14926
intro 14927
mp 1389 14928 2929
intro 14929
mp 1391 14638 14930
intro 14931
gen 14932
mp 1395 14584 14933
intro 14934
+ 1243 1
= 14936 127
imp 14937 89
all 14938
imp 14939 89
= 592 14457
imp 14941 89
all 14942
imp 14943 89
+ 14457 1
= 14945 5
imp 14946 89
all 14947
imp 14948 89
imp 14949 3203
imp 14944 14950
* 208 208
spec 3216 14952 3217
spec 14951 17 14953
mp 1374 2929 2929
intro 14955
intro 14956
mp 1376 2929 14957
intro 14958
dne 14959
mp 1374 14954 14960
= 14936 1361
imp 14962 89
all 14963
imp 14964 89
= 14945 14687
imp 14966 89
all 14967
imp 14968 89
imp 14732 14949
imp 14969 14970
= 14429 17
imp 14972 89
all 14973
imp 14974 89
= 14429 5
imp 14976 89
all 14977
imp 14978 89
imp 123 14979
imp 14975 14980
all 14981
spec 140 14952 2929
spec 14982 369 14983
spec 14971 17 14984
= 14945 163
imp 14986 89
all 14987
imp 14988 89
imp 201 14989
imp 2029 14990
* 313 17
+ 14992 1
= 14993 761
imp 14994 89
all 14995
imp 14996 89
imp 123 14997
imp 2977 14998
all 14999
* 591 17
+ 15001 1
= 15002 163
imp 15003 89
all 15004
imp 15005 89
imp 123 15006
imp 1294 15007
all 15008
all 15009
spec 172 208 2929
spec 15010 5 15011
spec 15000 208 15012
spec 14991 5 15013
mp 409 15014 2929
mp 409 15015 2929
mp 14965 14985 15016
mp 1366 15017 2929
mp 14940 14961 15018
mp 3190 3191 15019
intro 15020
mp 1349 3945 15021
intro 15022
intro 15023
gen 15024
gen 15025
gen 15026
mp 1382 14935 15027
intro 15028
spec 1332 1 2929
mp 1120 15030 2929
mp 1212 15031 2929
imp 453 89
imp 1120 15033
imp 15034 89
imp 15035 89
imp 446 15036
imp 15037 89
imp 15038 89
all 15039
imp 15040 89
spec 15039 1 2929
spec 1342 5 14648
mp 298 15043 2929
= 0 5
spec 9392 5 9393
spec 14333 5 14334
mp 14331 15047 14336
mp 1221 15048 2929
mp 255 15046 15049
mp 15045 15050 5375
intro 15051
mp 1340 15044 15052
mp 206 15053 12067
intro 15054
mp 9391 12066 15055
mp 259 14647 15056
mp 1203 2929 14678
intro 15058
mp 10325 15057 15059
mp 1120 2929 15060
spec 225 1 2929
spec 224 5 15062
mp 1340 14111 15052
mp 219 15063 15064
mp 1321 15065 2929
mp 409 15061 15066
intro 15067
mp 1351 13795 15068
intro 15069
mp 1354 15042 15070
intro 15071
intro 15072
mp 1321 2929 2929
intro 15074
intro 15075
mp 1323 2929 15076
intro 15077
dne 15078
mp 1321 15073 15079
intro 15080
mp 1204 2929 2929
intro 15082
intro 15083
mp 1323 2929 15084
intro 15085
dne 15086
mp 1204 15081 15087
intro 15088
mp 1324 2929 2929
intro 15090
intro 15091
mp 1326 2929 15092
intro 15093
dne 15094
mp 1324 15089 15095
intro 15096
mp 1326 2929 13797
intro 15098
dne 15099
mp 298 15097 15100
intro 15101
mp 1327 15102 2929
mp 15041 2929 15103
intro 15104
gen 15105
mp 1329 15032 15106
intro 15107
dne 15108
intro 15109
intro 15110
gen 15111
mp 1360 15029 15112
intro 15113
all 829
imp 15115 89
= 128 163
imp 15117 89
all 15118
imp 15119 89
= 143 161
imp 15121 89
all 15122
imp 15123 89
= 162 5
imp 15125 89
all 15126
imp 15127 89
imp 15128 665
imp 15124 15129
spec 3299 70 3300
spec 15130 5 15131
= 143 761
imp 15133 89
all 15134
imp 15135 89
imp 259 15136
spec 289 17 2929
spec 15137 1 15138
mp 259 15139 12070
mp 15120 15132 15140
imp 12494 15128
spec 125 70 2929
spec 15142 5 15143
mp 839 15144 2929
mp 15116 15141 15145
intro 15146
= 163 268
subst 15148 1 0 2929 10598
subst 12494 11610 0 11625 15149
subst 768 70 0 15150 12507
mp 781 2929 15151
intro 15152
mp 207 15147 15153
mp 132 2929 15154
intro 15155
gen 15156
mp 943 2929 15157
intro 15158
dne 15159
intro 15160
intro 15161
gen 15162
gen 15163
mp 1348 15114 15164
intro 15165
mp 206 2929 14138
intro 15167
intro 15168
intro 15169
gen 15170
gen 15171
mp 1344 15166 15172
intro 15173
spec 49 1 2929
= 1 11821
refl 48
law 15177
subst 15176 48 5 2929 15178
subst 768 48 0 15175 15179
mp 781 2929 15180
intro 15181
gen 15182
mp 1336 2929 15183
intro 15184
dne 15185
intro 15186
gen 15187
mp 1339 15174 15188
intro 15189
imp 1399 89
imp 15191 89
imp 1204 15192
imp 15193 89
imp 15194 89
imp 446 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
spec 15198 1 2929
mp 1321 15082 2929
intro 15202
mp 1324 13795 15203
intro 15204
mp 1327 15201 15205
intro 15206
mp 15200 2929 15207
intro 15208
dne 15209
intro 15210
intro 15211
gen 15212
mp 1208 3892 15213
intro 15214
mp 1211 2929 15215
intro 15216
dne 15217
intro 15218
intro 15219
gen 15220
mp 1333 15190 15221
intro 15222
imp 1377 453
imp 1861 15224
spec 1316 5 2929
spec 15225 1 15226
mp 1221 15227 2929
mp 1268 15228 2929
intro 15229
gen 15230
intro 15231
gen 15232
mp 1320 15223 15233
intro 15234
imp 302 453
spec 589 5 2929
spec 15236 1 15237
= 1362 17
imp 15239 89
all 15240
imp 15241 89
= 184 1361
imp 15243 89
all 15244
imp 15245 89
= 695 14687
imp 15247 89
all 15248
imp 15249 89
imp 14732 7708
imp 15250 15251
spec 7717 369 7718
spec 15252 5 15253
spec 1312 5 2929
mp 1221 15255 2929
mp 15246 15254 15256
= 1362 369
imp 15258 89
all 15259
imp 15260 89
= 14688 1361
imp 15262 89
all 15263
imp 15264 89
imp 14473 14732
imp 15265 15266
spec 14747 14489 14748
spec 15267 5 15268
= 14688 69
imp 15270 89
all 15271
imp 15272 89
imp 136 15273
imp 132 15274
spec 14775 1 14776
spec 170 5 15276
spec 15275 1 15277
mp 123 15278 2929
mp 123 15279 2929
mp 15261 15269 15280
mp 1261 2929 2929
intro 15282
intro 15283
mp 1267 2929 15284
intro 15285
dne 15286
mp 1261 15281 15287
mp 15242 15257 15288
mp 9353 9354 15289
intro 15290
mp 215 15238 15291
intro 15292
intro 15293
gen 15294
gen 15295
mp 1317 15235 15296
intro 15297
+ 1953 1
= 15299 369
imp 15300 89
all 15301
imp 15302 89
= 7 1953
imp 15304 89
all 15305
imp 15306 89
= 184 7603
imp 15308 89
all 15309
imp 15310 89
+ 7603 1
= 15312 5
imp 15313 89
all 15314
imp 15315 89
imp 15316 201
imp 15311 15317
s 55
spec 10175 15319 10176
spec 15318 14489 15320
= 208 15319
= 6 1
imp 15323 201
spec 125 208 2929
spec 15324 15319 15325
= 1 1953
= 1953 1
spec 15 1 2929
spec 14 51 15329
+ 5 51
= 1 15331
= 15331 1
s 9312
s 12509
= 15335 208
add0 1
law 15337
refl 15334
law 15339
subst 15336 9312 1 15338 15340
addS 1 0
law 15342
subst 15333 15334 208 15341 15343
refl 9330
law 15345
subst 15332 9330 208 15344 15346
= 1953 208
spec 56 1 2929
refl 15319
law 15350
subst 15348 55 1 15349 15351
subst 15328 208 9330 15347 15352
subst 15328 9330 246 15330 15353
subst 15327 15319 246 15354 15351
subst 15323 9330 246 15330 15347
subst 15323 246 15319 15355 15356
mp 15322 15326 15357
mp 15307 15321 15358
= 15312 1361
imp 15360 89
all 15361
imp 15362 89
imp 14473 15316
imp 15363 15364
+ 7993 1
= 15366 17
imp 15367 89
all 15368
imp 15369 89
= 15366 5
imp 15371 89
all 15372
imp 15373 89
imp 123 15374
imp 15370 15375
all 15376
spec 140 15319 2929
spec 15377 14489 15378
spec 15365 14489 15379
= 15312 69
imp 15381 89
all 15382
imp 15383 89
imp 123 15384
imp 255 15385
imp 1221 15386
= 15312 163
imp 15388 89
all 15389
imp 15390 89
imp 123 15391
imp 255 15392
imp 1861 15393
all 15394
all 15395
spec 1306 51 2929
spec 15396 1 15397
spec 15395 1 15398
spec 15387 1 15399
mp 1120 15400 2929
mp 259 15401 14338
spec 107 1 2929
mp 107 15402 15403
mp 15303 15380 15404
= 14489 14489
= 369 1
imp 15407 14473
spec 125 14489 2929
spec 15408 14489 15409
refl 14489
law 15411
mp 15406 15410 15412
mp 1253 15405 15413
mp 15303 15359 15414
intro 15415
gen 15416
mp 1313 15298 15417
intro 15418
= 1296 15001
imp 15420 89
all 15421
imp 15422 89
* 593 127
= 2328 15424
imp 15425 89
all 15426
imp 15427 89
+ 15424 1
= 15429 5
imp 15430 89
all 15431
imp 15432 89
= 2328 5
imp 15434 89
all 15435
imp 15436 89
imp 15433 15437
imp 15428 15438
= 6675 17
imp 15440 89
all 15441
imp 15442 89
= 6675 5
imp 15444 89
all 15445
imp 15446 89
imp 123 15447
imp 15443 15448
all 15449
s 163
spec 140 15451 2929
spec 15450 6109 15452
spec 15439 70 15453
+ 161 51
+ 15455 1
= 15456 15001
imp 15457 89
all 15458
imp 15459 89
= 1296 15455
imp 15461 89
all 15462
imp 15463 89
+ 2326 51
= 2328 15465
imp 15466 89
all 15467
imp 15468 89
+ 15465 1
= 15470 5
imp 15471 89
all 15472
imp 15473 89
imp 15474 15437
imp 15469 15475
+ 163 51
spec 15450 15477 15452
spec 15476 6109 15478
= 15451 15477
= 1295 1
imp 15481 15437
spec 125 15451 2929
spec 15482 15477 15483
+ 51 9250
= 1 15455
= 15455 1
+ 9250 51
+ 945 1
+ 1 945
= 15489 15490
spec 15 9250 2929
spec 15491 51 15492
= 15455 9330
refl 15477
law 15495
subst 15494 163 9250 9415 15496
subst 15487 15488 15485 15493 15497
subst 15486 15477 15485 15498 15496
+ 945 51
= 1 15500
= 15500 1
+ 9250 0
s 15503
+ 945 0
s 15505
= 15506 208
add0 9250
law 15508
refl 15504
law 15510
subst 15507 15503 9250 15509 15511
addS 9250 0
law 15513
subst 15502 15504 9251 15512 15514
refl 15488
law 15516
subst 15501 15488 9251 15515 15517
= 1295 208
refl 15451
law 15520
subst 15519 163 9250 9415 15521
subst 15481 9251 15488 15518 15522
subst 15481 15488 15485 15493 15523
subst 15481 15485 15477 15499 15524
mp 15480 15484 15525
mp 15464 15479 15526
+ 161 17
+ 15528 1
= 15529 15001
imp 15530 89
all 15531
imp 15532 89
= 15456 15528
imp 15534 89
all 15535
imp 15536 89
+ 2326 127
= 15470 15538
imp 15539 89
all 15540
imp 15541 89
+ 15538 1
= 15543 5
imp 15544 89
all 15545
imp 15546 89
imp 15547 15474
imp 15542 15548
+ 6673 51
+ 15550 1
= 15551 17
imp 15552 89
all 15553
imp 15554 89
= 15551 5
imp 15556 89
all 15557
imp 15558 89
imp 123 15559
imp 15555 15560
all 15561
+ 163 5
spec 140 15477 2929
spec 15562 15563 15564
spec 15549 6109 15565
= 162 161
imp 15567 89
all 15568
imp 15569 89
+ 2326 1
= 15571 2326
imp 15572 89
all 15573
imp 15574 89
+ 2326 5
= 15470 15576
imp 15577 89
all 15578
imp 15579 89
imp 259 15580
imp 15575 15581
+ 6673 1
= 15583 6673
imp 15584 89
all 15585
imp 15586 89
+ 6673 17
+ 15588 1
+ 6673 5
= 15589 15590
imp 15591 89
all 15592
imp 15593 89
imp 123 15594
imp 15587 15595
all 15596
* 549 394
+ 15598 1
= 15599 127
imp 15600 89
all 15601
imp 15602 89
+ 15598 17
+ 15604 1
= 15605 150
imp 15606 89
all 15607
imp 15608 89
imp 123 15609
imp 15603 15610
all 15611
all 15612
spec 159 163 2929
spec 15613 163 15614
spec 15597 51 15615
spec 15582 5 15616
spec 107 163 2929
mp 15570 15617 15618
mp 255 15619 2929
mp 15537 15566 15620
= 15563 6109
= 15528 1
imp 15623 15547
spec 125 15563 2929
spec 15624 6109 15625
+ 5 9250
= 1 15001
= 15001 1
* 6829 5
* 6885 17
= 15631 1
+ 1952 163
+ 7602 161
= 15634 1
+ 5 163
+ 17 161
= 15637 25
refl 15636
law 15639
subst 15638 163 9250 9415 15640
+ 1 161
= 15634 15642
spec 56 5 2929
refl 15633
law 15645
subst 15643 1952 5 15644 15646
subst 15635 15636 15627 15641 15647
* 6885 1
+ 55 1620
= 15649 15650
+ 51 5
* 15652 1
+ 55 59
= 15653 15654
all 15655
spec 80 51 2929
spec 15656 127 15657
spec 15651 5 15658
subst 15632 15633 15627 15648 15659
= 15001 2552
= 591 1
spec 12592 51 12593
= 1 6897
= 6897 1
+ 142 0
s 15666
= 15667 208
refl 6864
law 15669
subst 15668 6575 127 11622 15670
addS 127 0
law 15672
subst 15665 6864 313 15671 15673
refl 6860
law 15675
subst 15664 6860 313 15674 15676
subst 15662 6860 6829 15663 15677
refl 6109
law 15679
subst 15661 313 6829 15678 15680
subst 15629 15630 15627 15660 15681
subst 15628 6109 15627 15682 15680
+ 9250 5
spec 15491 5 15492
= 15528 42
refl 15563
law 15687
subst 15686 163 9250 9415 15688
subst 15623 15684 15627 15685 15689
subst 15623 15627 6109 15683 15690
mp 15622 15626 15691
mp 15533 15621 15692
mp 15460 15527 15693
mp 15423 15454 15694
= 15429 761
imp 15696 89
all 15697
imp 15698 89
imp 136 15699
imp 3020 15700
= 14516 1586
imp 15702 89
all 15703
imp 15704 89
imp 123 15705
imp 3058 15706
all 15707
* 2470 17
+ 15709 1
= 15710 163
imp 15711 89
all 15712
imp 15713 89
imp 123 15714
imp 5578 15715
all 15716
all 15717
spec 172 313 2929
spec 15718 17 15719
spec 15708 5 15720
spec 15701 1 15721
mp 1294 15722 2929
mp 123 15723 2929
mp 15006 15695 15724
intro 15725
intro 15726
intro 15727
gen 15728
gen 15729
gen 15730
gen 15731
mp 1307 15419 15732
intro 15733
= 1249 183
imp 15735 89
all 15736
imp 15737 89
= 8444 1243
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 15738 15743
imp 15744 89
imp 15745 89
all 15746
imp 15747 89
imp 1289 15748
all 15749
= 1249 0
imp 15751 89
all 15752
imp 15753 89
= 246 1243
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 15754 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
ind 1289
spec 15762 0 2929
mp 1240 15766 2929
intro 15767
mp 15764 15765 15768
= 1249 591
imp 15770 89
all 15771
imp 15772 89
+ 2089 1
= 15774 1243
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15773 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 1377 15784
spec 1285 5 2929
spec 15785 1 15786
mp 1268 15787 2929
mp 1283 2929 15788
intro 15789
gen 15790
mp 1288 2929 15791
intro 15792
dne 15793
intro 15794
gen 15795
mp 15750 15769 15796
mp 1290 15734 15797
intro 15798
= 14936 183
imp 15800 89
all 15801
imp 15802 89
* 3122 3122
= 8444 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15803 15809
imp 15810 89
spec 1281 208 2929
* 1974 1974
= 7 15813
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 14949 15818
imp 15819 89
= 8 14457
imp 15821 89
all 15822
imp 15823 89
= 1243 1
imp 15824 15825
imp 14949 15826
spec 229 14952 2929
spec 15827 6 15828
= 1273 5
imp 15830 89
all 15831
imp 15832 89
imp 15833 89
= 8 313
imp 15835 89
all 15836
imp 15837 89
imp 15834 15838
spec 1162 6 2929
spec 15839 14952 15840
mp 15743 15841 2929
mp 15803 15829 15842
mp 1265 2929 2929
intro 15844
intro 15845
mp 1267 2929 15846
intro 15847
dne 15848
mp 1265 15843 15849
spec 1256 208 2929
subst 15820 14952 6 15850 15851
mp 15811 15812 15852
intro 15853
mp 1283 2929 15854
intro 15855
spec 1281 1 2929
= 25 183
imp 15858 89
all 15859
imp 15860 89
imp 136 14473
imp 1366 15862
= 14688 17
imp 15864 89
all 15865
imp 15866 89
imp 123 14732
imp 15867 15868
all 15869
spec 140 14489 2929
spec 15870 5 15871
spec 15863 6 15872
mp 1261 15873 15287
spec 117 5 2929
mp 15861 15874 15875
mp 15738 2929 15876
mp 15742 15877 2929
intro 15878
mp 15745 15857 15879
intro 15880
mp 1283 2929 15881
intro 15882
mp 15743 15856 15883
intro 15884
dne 15885
intro 15886
gen 15887
gen 15888
mp 1286 15799 15889
intro 15890
spec 107 14489 2929
mp 1253 2929 15892
spec 1247 1 2929
mp 1247 15893 15894
intro 15895
gen 15896
mp 1257 15891 15897
intro 15898
s 14489
+ 1 1
+ 15900 15901
= 15902 14952
spec 1245 15901 2929
+ 5 5
+ 1241 15905
= 15906 1
+ 1 14489
+ 1 15908
+ 51 15909
= 1 1243
* 246 246
* 15652 15652
= 15913 1
+ 246 15908
+ 15652 1
+ 51 8
= 15916 15917
all 15918
spec 23 51 2929
spec 15919 1 15920
spec 15918 15908 15921
* 51 246
* 1 246
+ 15923 15924
* 51 15652
* 5 15652
+ 15926 15927
= 15928 1
+ 246 15924
+ 15652 15927
= 15931 15916
= 15927 1
+ 52 14489
* 5 51
+ 15935 369
+ 1 369
= 15936 15937
spec 53 1 2929
refl 15934
law 15940
subst 15938 52 1 15939 15941
* 5 246
+ 15935 59
= 15943 15944
spec 74 1 2929
spec 73 51 15946
spec 15945 1 15947
subst 15933 15934 15908 15942 15948
refl 15930
law 15950
subst 15932 15924 15908 15949 15951
+ 1 15927
= 15928 15953
= 15926 1
+ 1233 55
+ 1233 1952
= 15957 1
+ 51 55
+ 51 1952
= 15960 246
refl 15959
law 15962
subst 15961 55 1 15349 15963
+ 1 1952
= 15957 15965
refl 15956
law 15967
subst 15966 1233 51 9303 15968
subst 15958 15959 246 15964 15969
= 15923 15956
* 51 8
+ 1952 55
= 15972 15973
all 15974
spec 74 51 2929
spec 15975 51 15976
spec 15971 1 15977
subst 15955 15956 246 15970 15978
refl 15925
law 15980
subst 15954 15923 246 15979 15981
subst 15929 15930 15915 15952 15982
spec 15656 1 15657
spec 15655 246 15984
subst 15914 15925 15915 15983 15985
subst 15914 15915 15910 15922 15986
* 246 208
* 15652 6
= 15989 15653
refl 15988
law 15991
subst 15990 208 246 15356 15992
* 1 6
= 1243 15994
refl 14952
law 15996
subst 15995 208 246 15356 15997
subst 15825 15988 15912 15993 15998
subst 15825 15912 15910 15987 15999
subst 15911 14952 15910 16000 15997
+ 51 14489
+ 16002 15901
+ 51 369
+ 16004 15905
= 16005 1
+ 14489 15901
+ 51 16007
+ 369 15905
+ 51 16009
= 16010 246
= 16009 1
+ 14489 1
+ 1 16013
+ 369 5
+ 5 16015
= 16016 8
= 1249 15937
spec 15 14489 2929
spec 16018 1 16019
refl 16014
law 16021
subst 16017 16013 15908 16020 16022
+ 369 8
+ 5 1249
= 16024 16025
+ 1361 8
+ 5 1362
= 16027 16028
all 16029
spec 34 14489 2929
spec 16030 1 16031
spec 16026 1 16032
subst 16012 16014 15909 16023 16033
refl 16008
law 16035
subst 16011 16007 15909 16034 16036
+ 16004 1
+ 51 1249
= 16038 16039
spec 15919 14489 15920
spec 16040 15901 16041
subst 16006 16008 15910 16037 16042
+ 1 15905
= 15906 16044
= 1241 1
+ 14489 51
spec 16018 51 16019
+ 369 51
= 1 16049
= 16049 1
+ 14489 0
s 16052
+ 369 0
s 16054
= 16055 208
add0 14489
law 16057
refl 16053
law 16059
subst 16056 16052 14489 16058 16060
addS 14489 0
law 16062
subst 16051 16053 15900 16061 16063
refl 16047
law 16065
subst 16050 16047 15900 16064 16066
subst 16046 16047 16002 16048 16067
refl 15902
law 16069
subst 16045 15900 16002 16068 16070
subst 15907 16003 15910 16043 16071
subst 15907 15910 14952 16001 16072
mp 15903 15904 16073
intro 16074
gen 16075
mp 1248 15899 16076
intro 16077
+ 1227 0
= 16079 0
spec 1230 0 2929
= 16079 1
+ 0 0
add0 0
law 16084
= 16079 9312
mul0 0
law 16087
refl 16079
law 16089
subst 16086 1227 0 16088 16090
subst 16082 16083 0 16085 16091
mp 16080 16081 16092
intro 16093
mp 1232 2929 16094
= 9288 1233
spec 1235 0 2929
= 9288 1
= 1 1233
refl 1233
law 16100
subst 16099 1233 51 9303 16101
subst 16098 51 1233 16102 9292
mp 16096 16097 16103
intro 16104
mp 1237 16095 16105
intro 16106
mp 1240 16078 16107
intro 16108
imp 7965 89
imp 769 1212
imp 16110 16111
imp 1154 16112
spec 1216 5 2929
spec 16113 1 16114
mp 944 16115 2929
mp 1221 10328 2929
mp 10323 16117 10333
intro 16118
mp 1202 16116 16119
spec 14667 1 14668
mp 201 16121 2929
mp 202 16120 16122
intro 16123
intro 16124
intro 16125
gen 16126
gen 16127
mp 1226 16109 16128
intro 16129
mp 1202 10322 2929
mp 119 2929 16131
intro 16132
intro 16133
intro 16134
intro 16135
gen 16136
gen 16137
mp 1217 16130 16138
intro 16139
imp 1169 89
= 1 1175
imp 16142 89
= 1111 127
imp 16144 89
all 16145
imp 16146 89
imp 944 1115
imp 1185 16148
all 16149
spec 1158 845 2929
spec 16150 1 16151
spec 16149 17 16152
* 845 6
= 16154 1
spec 1113 6 2929
* 845 183
= 16157 1
s 1175
+ 1187 1
= 16160 5
imp 16161 89
all 16162
imp 16163 89
= 8 1187
imp 16165 89
all 16166
imp 16167 89
spec 228 16159 14066
spec 281 16159 11239
mp 1192 16170 2929
mp 16168 16169 16171
= 1175 1
imp 16173 89
+ 1165 1
= 16175 5
imp 16176 89
all 16177
imp 16178 89
* 845 127
+ 16180 51
+ 16181 1
= 16182 5
imp 16183 89
all 16184
imp 16185 89
= 1165 1
imp 16187 89
s 16181
+ 16189 1
= 16190 5
imp 16191 89
all 16192
imp 16193 89
imp 16188 16194
imp 16186 16195
spec 225 1175 2929
spec 16196 1 16197
spec 1161 1175 3944
mp 16141 16199 2929
mp 16179 16198 16200
= 1 1165
refl 1175
law 16203
subst 16202 1175 1 2929 16204
mp 16142 2929 16205
intro 16206
mp 16174 16201 16207
mp 16164 16172 16208
subst 1205 1 16159 16209 6540
+ 51 15905
+ 51 16211
= 1 1187
= 1187 1
+ 16211 51
+ 17 17
+ 51 16216
+ 16217 51
= 16218 1
+ 15905 51
+ 51 16220
+ 16216 51
+ 51 16222
= 16223 246
= 16222 1
+ 5 15652
+ 17 246
+ 51 25
= 16227 16228
+ 127 8
+ 5 128
= 16230 16231
all 16232
spec 34 5 2929
spec 16233 51 16234
spec 16229 5 16235
+ 5 15331
+ 17 6855
= 16238 25
spec 11743 51 11744
refl 16237
law 16241
subst 16239 15331 15652 16240 16242
+ 16216 1
+ 17 25
= 16244 16245
= 174 16230
all 16247
spec 23 5 2929
spec 16248 5 16249
spec 16246 51 16250
subst 16225 16237 16226 16243 16251
subst 16225 16226 16211 16236 16252
refl 16221
law 16254
subst 16224 16220 16211 16253 16255
+ 16217 1
+ 51 16244
= 16257 16258
spec 15919 15905 15920
spec 16259 51 16260
subst 16219 16221 16212 16256 16261
s 16211
= 1 16218
+ 16211 0
s 16265
+ 16217 0
s 16267
= 16268 208
add0 16211
law 16270
refl 16266
law 16272
subst 16269 16265 16211 16271 16273
addS 16211 0
law 16275
subst 16219 16266 16263 16274 16276
refl 16215
law 16278
subst 16264 16215 16263 16277 16279
= 1187 208
= 1165 9330
= 1164 1
* 9283 5
* 9283 17
= 16285 1
+ 1952 1952
+ 7602 7602
= 16288 1
+ 5 1952
+ 17 7602
= 16291 25
refl 16290
law 16293
subst 16292 1952 5 15644 16294
+ 1 7602
= 16288 16296
refl 16287
law 16298
subst 16297 1952 5 15644 16299
subst 16289 16290 15905 16295 16300
* 9283 1
+ 55 55
= 16302 16303
spec 15656 51 15657
spec 16304 5 16305
subst 16286 16287 15905 16301 16306
= 1164 2552
refl 1174
law 16309
subst 16308 845 9283 9301 16310
subst 16283 16284 15905 16307 16311
subst 16282 1174 15905 16312 16204
subst 16187 16220 16211 16253 16313
refl 16159
law 16315
subst 16281 1175 16211 16314 16316
subst 16214 16263 16215 16280 16317
subst 16214 16215 16212 16262 16318
subst 16213 16159 16212 16319 16316
* 9283 15652
* 9283 6827
= 16322 1
+ 15652 15652
+ 6827 6827
= 16325 1
+ 51 16226
+ 17 6827
+ 51 16328
= 16329 246
refl 16327
law 16331
subst 16330 16226 16211 16236 16332
+ 6827 1
= 16334 16228
spec 15919 5 15920
spec 16335 15652 16336
subst 16326 16327 16212 16333 16337
+ 15926 15926
* 51 6827
+ 16340 16340
= 16341 1
+ 15652 15926
+ 6827 16340
= 16344 16334
= 16340 1
+ 1233 7602
= 16347 1
+ 51 7602
= 16349 246
refl 15960
law 16351
subst 16350 1952 5 15644 16352
= 16347 16296
refl 15957
law 16355
subst 16354 1233 51 9303 16356
subst 16348 15960 15652 16353 16357
spec 15971 5 15977
subst 16346 15957 15652 16358 16359
refl 16343
law 16361
subst 16345 15926 15652 16360 16362
+ 1 16340
= 16341 16364
refl 16339
law 16366
subst 16365 15926 15652 16360 16367
subst 16342 16343 16324 16363 16368
spec 16304 15652 16305
subst 16323 16339 16324 16369 16370
subst 16323 16324 16212 16338 16371
* 9283 6
* 9283 183
= 16374 16302
= 183 1
= 1 6855
= 6855 1
= 6863 208
refl 15335
law 16380
subst 16379 12509 5 12511 16381
addS 5 0
law 16383
subst 16378 15335 6 16382 16384
refl 15331
law 16386
subst 16377 15331 6 16385 16387
subst 16376 15331 15652 16240 16388
refl 16373
law 16390
subst 16375 6 15652 16389 16391
* 1 183
= 16157 16393
refl 16154
law 16395
subst 16394 845 9283 9301 16396
subst 16158 16373 16321 16392 16397
subst 16158 16321 16212 16372 16398
subst 16158 16212 16159 16320 16399
subst 16158 16159 1 16210 16400
mp 16155 16156 16401
intro 16402
mp 1115 16153 16403
mp 446 16404 2929
mp 16147 2929 16405
intro 16406
mp 1170 2929 16407
intro 16408
subst 1205 1 1175 2929 6540
subst 2787 1175 1 16410 2929
mp 1170 2929 16411
intro 16412
mp 16143 16409 16413
intro 16414
dne 16415
mp 1170 2929 16416
intro 16417
= 7 16181
imp 16419 89
all 16420
imp 16421 89
imp 16422 2787
imp 1120 16423
spec 16424 1 2929
mp 1120 16425 2929
mp 1169 16426 2929
mp 1170 2929 16427
intro 16428
mp 16141 16418 16429
intro 16430
dne 16431
intro 16432
intro 16433
gen 16434
intro 16435
intro 16436
intro 16437
gen 16438
gen 16439
mp 1200 16140 16440
intro 16441
imp 219 89
spec 589 1 2929
spec 588 5 16444
mp 16443 16445 2929
mp 201 2929 16446
intro 16447
dne 16448
intro 16449
gen 16450
gen 16451
mp 1163 16442 16452
intro 16453
= 6771 17
spec 13433 59 2929
* 394 69
= 16457 1
* 10801 5
= 16459 1
= 16459 64
refl 6770
law 16462
subst 16461 761 127 2929 16463
subst 16460 268 17 2929 16464
= 1 16459
* 394 70
= 10802 16467
* 10810 1
* 542 59
= 16469 16470
all 16471
spec 86 142 2929
spec 16472 5 16473
spec 16468 1 16474
subst 16466 6770 6771 16475 16463
subst 16458 6770 17 16465 16476
mp 16455 16456 16477
intro 16478
mp 13435 2929 16479
intro 16480
gen 16481
mp 271 2929 16482
intro 16483
dne 16484
mp 3838 2929 16485
intro 16486
gen 16487
mp 271 2929 16488
intro 16489
dne 16490
intro 16491
intro 16492
gen 16493
gen 16494
gen 16495
mp 1159 16454 16496
intro 16497
spec 107 845 2929
mp 1135 2929 16499
mp 1115 2929 2929
spec 196 1 2929
= 184 845
imp 16503 89
all 16504
imp 16505 89
imp 1120 201
imp 16506 16507
spec 10175 845 10176
spec 16508 1 16509
mp 1139 16510 2929
mp 1120 16511 2929
mp 195 16502 16512
intro 16513
dne 16514
intro 16515
intro 16516
gen 16517
mp 1142 16501 16518
intro 16519
mp 1145 16500 16520
intro 16521
intro 16522
gen 16523
mp 1150 16498 16524
intro 16525
= 8 845
imp 16527 89
all 16528
imp 16529 89
spec 228 845 14066
spec 281 845 11239
mp 1125 16532 2929
mp 16530 16531 16533
mp 1120 16534 2929
subst 1205 1 845 16535 6540
subst 1170 845 1 16536 2929
intro 16537
intro 16538
gen 16539
intro 16540
gen 16541
mp 1131 16526 16542
intro 16543
imp 729 446
imp 1097 16545
all 16546
all 16547
imp 729 16548
all 16549
imp 294 16550
all 16551
imp 558 446
imp 541 16553
all 16554
all 16555
imp 1068 16556
spec 16551 5 2929
mp 11135 16558 11153
spec 16557 1 16559
mp 1041 16560 2929
intro 16561
= 7 8519
imp 16563 89
all 16564
imp 16565 89
+ 8524 5
= 720 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16566 16572
imp 16573 89
= 184 591
imp 16575 89
all 16576
imp 16577 89
imp 16578 16545
all 16579
all 16580
imp 16574 16581
all 16582
imp 453 16583
imp 16551 16584
all 16585
= 7 848
imp 16587 89
all 16588
imp 16589 89
+ 853 5
= 549 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 16590 16596
imp 16597 89
imp 1970 16553
all 16599
all 16600
imp 16598 16601
all 16602
imp 9358 16603
ind 16551
intro 9372
gen 16606
intro 16607
mp 16604 16605 16608
* 593 903
s 16610
= 7 16611
imp 16612 89
all 16613
imp 16614 89
* 1 16611
+ 16616 5
= 949 16617
imp 16618 89
all 16619
imp 16620 89
imp 16621 89
imp 16615 16622
imp 16623 89
imp 16624 89
all 16625
imp 8616 89
all 16627
imp 16628 89
= 3257 348
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 337 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
all 16639
spec 365 896 2929
spec 16640 720 16641
spec 16629 127 16642
imp 3107 89
all 16644
spec 9682 142 9695
= 127 394
imp 16647 89
* 3482 949
s 16649
= 3016 16650
imp 16651 89
all 16652
imp 16653 89
* 1 16650
+ 16655 394
= 956 16656
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
imp 16654 16661
imp 16662 89
= 1071 16650
imp 16664 89
all 16665
imp 16666 89
+ 16655 1069
= 956 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16667 16673
imp 16674 89
* 3574 956
s 16676
= 9936 16677
imp 16678 89
all 16679
imp 16680 89
* 1 16677
+ 16682 929
= 3257 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16681 16688
imp 16689 89
= 7 16677
imp 16691 89
all 16692
imp 16693 89
+ 16682 5
= 3257 16695
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 16694 16700
imp 16701 89
imp 16702 9961
imp 16690 16703
* 5529 3257
s 16705
= 184 16706
imp 16707 89
all 16708
imp 16709 89
* 1 16706
+ 16711 17
= 3270 16712
imp 16713 89
all 16714
imp 16715 89
imp 16716 89
imp 16710 16717
imp 16718 89
= 7 16706
imp 16720 89
all 16721
imp 16722 89
+ 16711 5
= 3270 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
imp 16723 16729
imp 16730 89
imp 16731 119
imp 16719 16732
all 16733
spec 3689 593 3711
spec 16734 64 16735
spec 16704 142 16736
* 2078 949
s 16738
= 184 16739
imp 16740 89
all 16741
imp 16742 89
* 1 16739
+ 16744 17
= 956 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 16743 16750
imp 16751 89
= 3456 896
imp 16753 89
all 16754
imp 16755 89
* 2470 956
s 16757
= 695 16758
imp 16759 89
all 16760
imp 16761 89
* 1 16758
+ 16763 127
= 3257 16764
imp 16765 89
all 16766
imp 16767 89
imp 16768 89
imp 16762 16769
imp 16770 89
* 2470 903
s 16772
= 7 16773
imp 16774 89
all 16775
imp 16776 89
* 1 16773
+ 16778 5
= 949 16779
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
imp 16777 16784
imp 16785 89
= 9252 16677
imp 16787 89
all 16788
imp 16789 89
+ 16682 9250
= 3257 16791
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 16790 16796
imp 16797 89
imp 16786 16798
imp 16771 16799
imp 16756 16800
= 8773 903
imp 16802 89
all 16803
imp 16804 89
* 3417 3257
s 16806
= 184 16807
imp 16808 89
all 16809
imp 16810 89
* 1 16807
+ 16812 17
= 3270 16813
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16811 16818
imp 16819 89
* 3417 949
s 16821
= 7 16822
imp 16823 89
all 16824
imp 16825 89
* 1 16822
+ 16827 5
= 956 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16826 16833
imp 16834 89
= 1071 16706
imp 16836 89
all 16837
imp 16838 89
+ 16711 1069
= 3270 16840
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 16839 16845
imp 16846 89
imp 16835 16847
imp 16820 16848
imp 16805 16849
all 16850
= 695 949
imp 16852 89
all 16853
imp 16854 89
* 313 956
s 16856
= 7 16857
imp 16858 89
all 16859
imp 16860 89
* 1 16857
+ 16862 5
= 3257 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16861 16868
imp 16869 89
= 1071 3616
imp 16871 89
all 16872
imp 16873 89
+ 3621 1069
= 3407 16875
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
imp 16874 16880
imp 16881 89
imp 16870 16882
imp 3416 16883
imp 16855 16884
all 16885
all 16886
spec 16887 394 2929
spec 16851 5 16888
spec 16801 1 16889
mp 5521 16890 2929
mp 16752 16891 2929
mp 3107 16892 2929
mp 16675 16737 16893
mp 16663 16894 2929
* 591 896
s 16896
= 695 16897
imp 16898 89
all 16899
imp 16900 89
* 1 16897
+ 16902 127
= 903 16903
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16901 16908
imp 16909 89
imp 16624 446
imp 5463 16911
imp 8616 527
imp 2368 16913
all 16914
= 7 16758
imp 16916 89
all 16917
imp 16918 89
+ 16763 5
= 3257 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
imp 16919 16925
imp 16926 89
imp 3266 446
imp 2466 16928
all 16929
all 16930
imp 16927 16931
= 2669 720
imp 16933 89
all 16934
imp 16935 89
= 2669 2078
imp 16937 89
all 16938
imp 16939 89
imp 3464 4379
imp 7700 16941
= 4415 17
imp 16943 89
all 16944
imp 16945 89
imp 123 7704
imp 16946 16947
all 16948
spec 140 394 2929
spec 16949 593 16950
spec 16942 549 16951
spec 117 394 2929
mp 16940 16952 16953
mp 5521 16954 2929
mp 16936 2929 16955
spec 16932 5 16956
mp 16752 16957 2929
spec 16915 127 16958
spec 16912 17 16959
= 143 542
imp 16961 89
all 16962
imp 16963 89
spec 3511 394 3512
= 592 2078
imp 16966 89
all 16967
imp 16968 89
spec 3518 394 3519
mp 16969 16970 2929
mp 16964 16965 16971
mp 16648 16972 2929
mp 5459 16960 16973
mp 16910 16974 2929
mp 272 10435 16975
subst 2602 59 64 10408 16976
subst 2602 64 142 16895 16977
mp 1769 2929 16978
intro 16979
= 695 3094
imp 16981 89
all 16982
imp 16983 89
+ 3099 127
= 903 16985
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 16984 16990
imp 16991 89
= 592 16773
imp 16993 89
all 16994
imp 16995 89
+ 16778 142
= 949 16997
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
imp 16996 17002
imp 17003 89
imp 16786 3668
imp 17004 17005
= 184 16822
imp 17007 89
all 17008
imp 17009 89
+ 16827 17
= 956 17011
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
imp 17010 17016
imp 17017 89
imp 16835 119
imp 17018 17019
all 17020
= 184 16857
imp 17022 89
all 17023
imp 17024 89
+ 16862 17
= 3257 17026
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
imp 17025 17031
imp 17032 89
imp 16870 119
imp 17033 17034
all 17035
all 17036
= 3270 492
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 490 17042
imp 17043 89
= 3270 647
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 646 17049
imp 17050 89
imp 17051 119
imp 17044 17052
all 17053
all 17054
all 17055
spec 660 896 2929
spec 17056 720 17057
spec 17037 394 17058
spec 17021 17 17059
spec 17006 1 17060
= 592 9787
imp 17062 89
all 17063
imp 17064 89
+ 9792 142
= 949 17066
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 17065 17071
imp 17072 89
subst 17073 127 394 2929 2929
mp 16992 17061 17074
mp 3107 17075 2929
subst 1501 17 1 17076 3734
= 64 64
= 59 1069
imp 17079 89
spec 17080 5 2929
mp 17078 17081 10151
intro 17082
subst 944 64 142 16895 17083
subst 1777 1 17 17077 17084
mp 1769 2929 17085
intro 17086
mp 16648 16980 17087
intro 17088
dne 17089
mp 1769 2929 17090
intro 17091
gen 17092
mp 16645 16646 17093
intro 17094
dne 17095
mp 2806 2929 17096
intro 17097
gen 17098
mp 16626 16643 17099
intro 17100
dne 17101
intro 17102
intro 17103
gen 17104
gen 17105
intro 17106
gen 17107
intro 17108
intro 17109
gen 17110
mp 16586 16609 17111
mp 16552 16562 17112
intro 17113
intro 17114
intro 17115
gen 17116
gen 17117
gen 17118
gen 17119
gen 17120
gen 17121
mp 1110 16544 17122
intro 17123
imp 927 119
imp 912 17125
all 17126
all 17127
imp 393 17128
all 17129
= 695 3037
imp 17131 89
all 17132
imp 17133 89
+ 3042 127
= 720 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17134 17140
imp 17141 89
* 591 394
s 17143
= 7 17144
imp 17145 89
all 17146
imp 17147 89
* 1 17144
+ 17149 5
= 542 17150
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
imp 17148 17155
imp 17156 89
imp 17157 768
imp 17142 17158
= 184 3075
imp 17160 89
all 17161
imp 17162 89
+ 3080 17
= 896 17164
imp 17165 89
all 17166
imp 17167 89
imp 17168 89
imp 17163 17169
imp 17170 89
* 593 542
s 17172
= 7 17173
imp 17174 89
all 17175
imp 17176 89
* 1 17173
+ 17178 5
= 549 17179
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 17177 17184
imp 17185 89
imp 17186 119
imp 17171 17187
all 17188
spec 17129 17 2929
mp 9490 17190 9492
spec 17189 5 17191
spec 17159 1 17192
mp 891 17193 2929
mp 654 17194 2929
intro 17195
= 184 1888
imp 17197 89
all 17198
imp 17199 89
+ 1893 17
= 903 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17200 17206
imp 17207 89
* 1072 549
s 17209
= 7 17210
imp 17211 89
all 17212
imp 17213 89
* 1 17210
+ 17215 5
= 720 17216
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 17214 17221
imp 17222 89
imp 17223 119
imp 17208 17224
all 17225
all 17226
imp 786 17227
imp 17129 17228
all 17229
imp 16598 119
imp 9585 17231
all 17232
all 17233
imp 3195 17234
ind 17129
= 184 9525
imp 17237 89
all 17238
imp 17239 89
+ 9530 17
= 720 17241
imp 17242 89
all 17243
imp 17244 89
imp 17245 89
imp 17240 17246
imp 17247 89
imp 9538 119
imp 17248 17249
all 9599
imp 9677 119
imp 912 17252
all 17253
all 17254
= 949 492
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 490 17260
imp 17261 89
= 949 647
imp 17263 89
all 17264
imp 17265 89
imp 17266 89
imp 646 17267
imp 17268 89
imp 17269 119
imp 17262 17270
all 17271
all 17272
all 17273
spec 660 542 2929
spec 17274 394 17275
spec 17255 0 17276
spec 17251 1 17277
spec 17250 51 17278
mp 16598 17279 2929
mp 861 17280 2929
subst 1205 1 51 17281 6540
= 846 9572
imp 17283 89
all 17284
imp 17285 89
+ 9577 51
= 896 17287
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
imp 17286 17292
imp 17293 89
= 695 3165
imp 17295 89
all 17296
imp 17297 89
+ 3170 127
= 903 17299
imp 17300 89
all 17301
imp 17302 89
imp 17303 89
imp 17298 17304
imp 17305 89
imp 3178 768
imp 17306 17307
* 51 903
s 17309
= 184 17310
imp 17311 89
all 17312
imp 17313 89
* 1 17310
+ 17315 17
= 949 17316
imp 17317 89
all 17318
imp 17319 89
imp 17320 89
imp 17314 17321
imp 17322 89
= 7 17310
imp 17324 89
all 17325
imp 17326 89
+ 17315 5
= 949 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17327 17333
imp 17334 89
imp 17335 119
imp 17323 17336
all 17337
= 184 10108
imp 17339 89
all 17340
imp 17341 89
+ 10113 17
= 956 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17342 17348
imp 17349 89
imp 10121 119
imp 17350 17351
all 17352
all 17353
= 3257 492
imp 17355 89
all 17356
imp 17357 89
imp 17358 89
imp 490 17359
imp 17360 89
= 3257 647
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 646 17366
imp 17367 89
imp 17368 119
imp 17361 17369
all 17370
all 17371
all 17372
spec 660 720 2929
spec 17373 549 17374
spec 17354 0 17375
spec 17338 5 17376
spec 17308 51 17377
mp 9585 17378 2929
mp 17294 17379 2929
subst 768 51 1 17282 17380
intro 17381
intro 17382
gen 17383
gen 17384
intro 17385
mp 17235 17236 17386
imp 3007 89
all 17388
spec 16629 17 16642
imp 10052 89
all 17391
spec 9682 127 9695
= 947 3593
imp 17394 89
all 17395
imp 17396 89
+ 3598 945
= 3270 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17397 17403
imp 17404 89
* 3574 949
s 17406
= 7 17407
imp 17408 89
all 17409
imp 17410 89
* 1 17407
+ 17412 5
= 956 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
imp 17411 17418
imp 17419 89
imp 17420 89
imp 17405 17421
imp 17422 89
imp 17423 89
imp 944 17424
imp 17425 89
imp 17426 89
imp 941 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
= 184 3235
imp 17435 89
all 17436
imp 17437 89
+ 3240 17
= 956 17439
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 17438 17444
imp 17445 89
= 695 3342
imp 17447 89
all 17448
imp 17449 89
+ 3347 127
= 3257 17451
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 17450 17456
imp 17457 89
s 1787
+ 17459 1
* 5529 3270
s 17461
= 17460 17462
imp 17463 89
all 17464
imp 17465 89
* 1 17462
+ 17467 1787
= 3407 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17466 17473
imp 17474 89
* 5529 956
s 17476
= 7 17477
imp 17478 89
all 17479
imp 17480 89
* 1 17477
+ 17482 5
= 3257 17483
imp 17484 89
all 17485
imp 17486 89
imp 17487 89
imp 17481 17488
imp 17489 89
imp 17490 89
imp 17475 17491
imp 17492 89
imp 17493 89
imp 944 17494
imp 17495 89
imp 17496 89
imp 941 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 10086 17505
imp 17458 17506
imp 10071 17507
= 3456 903
imp 17509 89
all 17510
imp 17511 89
* 2470 949
s 17513
= 7 17514
imp 17515 89
all 17516
imp 17517 89
* 1 17514
+ 17519 5
= 956 17520
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
imp 17518 17525
imp 17526 89
* 5587 3407
s 17528
= 947 17529
imp 17530 89
all 17531
imp 17532 89
* 1 17529
+ 17534 945
= 3690 17535
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 17533 17540
imp 17541 89
* 5587 3257
s 17543
= 7 17544
imp 17545 89
all 17546
imp 17547 89
* 1 17544
+ 17549 5
= 3270 17550
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
imp 17548 17555
imp 17556 89
imp 17557 89
imp 17542 17558
imp 17559 89
imp 17560 89
imp 944 17561
imp 17562 89
imp 17563 89
imp 941 17564
imp 17565 89
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
all 17570
imp 17571 89
imp 17527 17572
imp 3591 17573
imp 17512 17574
all 17575
* 948 3690
s 17577
= 947 17578
imp 17579 89
all 17580
imp 17581 89
v n17
* 1 17578
+ 17584 945
= 17583 17585
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 17582 17590
imp 17591 89
* 948 3270
s 17593
= 7 17594
imp 17595 89
all 17596
imp 17597 89
* 1 17594
+ 17599 5
= 3407 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
imp 17598 17605
imp 17606 89
imp 17607 89
imp 17592 17608
imp 17609 89
imp 17610 89
imp 944 17611
imp 17612 89
imp 17613 89
imp 941 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 16870 17622
imp 3416 17623
imp 16855 17624
all 17625
all 17626
spec 17627 142 2929
spec 17576 5 17628
spec 17508 1 17629
mp 10037 17630 2929
mp 17446 17631 2929
mp 10052 17632 2929
= 142 127
= 394 142
= 945 1
= 929 1
= 3016 17407
imp 17638 89
all 17639
imp 17640 89
+ 17412 394
= 956 17642
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 17641 17647
imp 17648 89
= 184 17477
imp 17650 89
all 17651
imp 17652 89
+ 17482 17
= 3257 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17653 17659
imp 17660 89
imp 17490 119
imp 17661 17662
= 184 17544
imp 17664 89
all 17665
imp 17666 89
+ 17549 17
= 3270 17668
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 17667 17673
imp 17674 89
imp 17557 119
imp 17675 17676
all 17677
spec 3689 2078 3711
spec 17678 1 17679
spec 17663 142 17680
mp 17420 17681 2929
mp 17649 17682 2929
spec 3853 1 3854
spec 841 17 17684
mp 944 17685 2929
mp 941 17686 2929
subst 17637 1 142 17683 17687
= 70 929
= 695 17514
imp 17690 89
all 17691
imp 17692 89
+ 17519 127
= 956 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 17693 17699
imp 17700 89
= 592 3379
imp 17702 89
all 17703
imp 17704 89
+ 3384 142
= 3270 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17705 17711
imp 17712 89
= 3016 3419
imp 17714 89
all 17715
imp 17716 89
+ 3424 394
= 3407 17718
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 17717 17723
imp 17724 89
* 3417 956
s 17726
= 7 17727
imp 17728 89
all 17729
imp 17730 89
* 1 17727
+ 17732 5
= 3257 17733
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17731 17738
imp 17739 89
imp 17740 3508
imp 17725 17741
* 4158 3407
s 17743
= 184 17744
imp 17745 89
all 17746
imp 17747 89
* 1 17744
+ 17749 17
= 3690 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17748 17755
imp 17756 89
* 4158 3257
s 17758
= 7 17759
imp 17760 89
all 17761
imp 17762 89
* 1 17759
+ 17764 5
= 3270 17765
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 17763 17770
imp 17771 89
imp 17772 119
imp 17757 17773
all 17774
= 4285 903
imp 17776 89
all 17777
imp 17778 89
= 4415 3417
imp 17780 89
all 17781
imp 17782 89
= 8773 5
imp 17784 89
all 17785
imp 17786 89
imp 17787 7704
imp 17783 17788
= 4441 17
imp 17790 89
all 17791
imp 17792 89
= 4441 5
imp 17794 89
all 17795
imp 17796 89
imp 123 17797
imp 17793 17798
all 17799
spec 140 542 2929
spec 17800 2078 17801
spec 17789 896 17802
mp 7700 17803 7722
mp 17512 17804 2929
mp 17779 2929 17805
spec 17775 127 17806
spec 17742 17 17807
mp 17713 17808 2929
mp 17701 17809 2929
refl 127
law 17811
subst 10373 127 17 17810 17812
subst 17689 17 127 17813 5380
subst 17636 1069 142 17688 17814
= 3054 3593
imp 17816 89
all 17817
imp 17818 89
+ 3598 542
= 3270 17820
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
imp 17819 17825
imp 17826 89
= 3456 17462
imp 17828 89
all 17829
imp 17830 89
+ 17467 549
= 3407 17832
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17831 17837
imp 17838 89
= 7 17462
imp 17840 89
all 17841
imp 17842 89
+ 17467 5
= 3407 17844
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
imp 17843 17849
imp 17850 89
imp 17851 10239
imp 17839 17852
= 184 17529
imp 17854 89
all 17855
imp 17856 89
+ 17534 17
= 3690 17858
imp 17859 89
all 17860
imp 17861 89
imp 17862 89
imp 17857 17863
imp 17864 89
= 7 17529
imp 17866 89
all 17867
imp 17868 89
+ 17534 5
= 3690 17870
imp 17871 89
all 17872
imp 17873 89
imp 17874 89
imp 17869 17875
imp 17876 89
imp 17877 119
imp 17865 17878
all 17879
* 313 3690
s 17881
= 184 17882
imp 17883 89
all 17884
imp 17885 89
* 1 17882
+ 17887 17
= 17583 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17886 17893
imp 17894 89
= 7 17882
imp 17896 89
all 17897
imp 17898 89
+ 17887 5
= 17583 17900
imp 17901 89
all 17902
imp 17903 89
imp 17904 89
imp 17899 17905
imp 17906 89
imp 17907 119
imp 17895 17908
all 17909
all 17910
v n18
= 17912 492
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 490 17917
imp 17918 89
= 17912 647
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 646 17924
imp 17925 89
imp 17926 119
imp 17919 17927
all 17928
all 17929
all 17930
spec 660 3257 2929
spec 17931 956 17932
spec 17911 2078 17933
spec 17880 394 17934
spec 17853 9250 17935
mp 17827 17936 2929
mp 17405 17937 2929
subst 10239 9250 142 17815 17938
intro 17939
mp 17420 2929 2929
intro 17941
intro 17942
mp 17422 2929 17943
intro 17944
dne 17945
mp 17420 17940 17946
intro 17947
mp 17405 2929 2929
intro 17949
intro 17950
mp 17422 2929 17951
intro 17952
dne 17953
mp 17405 17948 17954
intro 17955
mp 17423 2929 2929
intro 17957
intro 17958
mp 17425 2929 17959
intro 17960
dne 17961
mp 17423 17956 17962
intro 17963
mp 944 2929 2929
intro 17965
intro 17966
mp 17425 2929 17967
intro 17968
dne 17969
mp 944 17964 17970
intro 17971
mp 17426 2929 2929
intro 17973
intro 17974
mp 17428 2929 17975
intro 17976
dne 17977
mp 17426 17972 17978
intro 17979
mp 941 2929 2929
intro 17981
intro 17982
mp 17428 2929 17983
intro 17984
dne 17985
mp 941 17980 17986
intro 17987
mp 17429 17988 2929
mp 17635 2929 17989
intro 17990
gen 17991
mp 17431 2929 17992
intro 17993
dne 17994
mp 17634 2929 17995
intro 17996
gen 17997
mp 17434 17633 17998
intro 17999
dne 18000
mp 7394 2929 18001
intro 18002
gen 18003
mp 17392 17393 18004
intro 18005
dne 18006
mp 37 2929 18007
intro 18008
gen 18009
mp 17389 17390 18010
intro 18011
dne 18012
intro 18013
intro 18014
gen 18015
gen 18016
intro 18017
intro 18018
gen 18019
mp 17230 17387 18020
mp 17130 17196 18021
intro 18022
intro 18023
intro 18024
intro 18025
intro 18026
gen 18027
gen 18028
gen 18029
gen 18030
gen 18031
gen 18032
gen 18033
mp 1013 17124 18034
intro 18035
= 161 1
= 161 1620
= 762 127
imp 18039 89
imp 760 18040
imp 18041 89
imp 18042 89
all 18043
imp 18044 89
imp 389 18045
imp 18046 89
imp 3839 18047
imp 18048 89
= 162 127
imp 18050 89
imp 760 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 389 18056
imp 18057 89
imp 11645 18058
imp 18059 89
imp 2675 780
= 15571 142
imp 18062 89
imp 2973 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 3159 18068
imp 18069 89
imp 18061 18070
imp 18071 89
imp 2675 206
imp 2973 13577
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 3159 18078
imp 18079 89
imp 18073 18080
imp 18081 89
imp 18082 768
imp 18072 18083
imp 4016 781
= 13588 394
imp 18086 89
imp 4384 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 11318 18092
imp 18093 89
imp 18085 18094
imp 18095 89
imp 4016 206
= 11896 394
imp 18098 89
imp 4384 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 11318 18104
imp 18105 89
imp 18097 18106
imp 18107 89
imp 18108 119
imp 18096 18109
all 18110
= 787 542
imp 18112 89
imp 786 18113
imp 18114 89
imp 18115 89
all 18116
imp 18117 89
imp 523 18118
imp 18119 89
imp 782 18120
imp 18121 89
= 800 542
imp 18123 89
imp 786 18124
imp 18125 89
imp 18126 89
all 18127
imp 18128 89
imp 523 18129
imp 18130 89
imp 799 18131
imp 18132 89
imp 18133 119
imp 18122 18134
all 18135
all 18136
spec 816 17 2929
spec 18137 127 18138
spec 18111 5 18139
spec 18084 1 18140
mp 18060 18141 2929
+ 268 0
= 18143 17
imp 18144 89
imp 389 18145
imp 18146 89
imp 2973 13609
imp 18148 89
imp 18149 89
all 18150
imp 18151 89
imp 3159 18152
imp 18153 89
imp 2737 18154
imp 18155 89
imp 18042 18156
imp 18075 18096
all 18158
imp 11587 18122
all 18160
all 18161
spec 826 17 2929
spec 18162 127 18163
spec 18159 1 18164
spec 18157 0 18165
= 0 127
imp 18167 89
= 2 142
imp 18169 89
all 18170
imp 18171 89
spec 11257 127 11258
spec 112 127 2929
mp 18172 18173 18174
subst 206 0 127 2929 4883
mp 1713 2929 18176
intro 18177
mp 18168 18175 18178
mp 389 2929 18179
+ 761 0
= 18181 1
subst 10862 268 2246 6765 6346
+ 2246 0
add0 2246
law 18185
= 18181 9312
refl 18143
law 18188
subst 18187 268 2246 6765 18189
subst 18182 18184 2246 18186 18190
subst 18182 2246 268 18183 18191
subst 18182 268 17 2929 18192
mp 18144 18180 18193
intro 18194
mp 18147 18166 18195
mp 18049 18142 18196
subst 18038 5 1 18197 13353
subst 18037 268 17 2929 18198
mp 10929 2929 18199
intro 18200
* 0 17
= 18202 1
= 11821 1
= 11821 64
subst 10373 127 0 2929 17812
subst 18205 0 127 18206 15178
subst 18204 268 17 2929 18207
subst 15176 48 0 15175 15178
subst 18203 0 48 18209 11822
subst 18203 48 17 18208 18210
= 161 2552
subst 18212 127 0 2929 13353
subst 18037 11821 17 18211 18213
mp 10929 2929 18214
intro 18215
mp 2560 18201 18216
intro 18217
dne 18218
mp 10929 2929 18219
intro 18220
gen 18221
mp 271 2929 18222
intro 18223
dne 18224
intro 18225
intro 18226
gen 18227
gen 18228
gen 18229
mp 844 18036 18230
intro 18231
mp 782 2929 13931
spec 792 1 2929
mp 822 18234 2929
intro 18235
intro 18236
mp 795 18233 18237
intro 18238
intro 18239
gen 18240
gen 18241
gen 18242
gen 18243
mp 827 18232 18244
intro 18245
mp 523 11849 11264
mp 11653 2929 2929
intro 18248
intro 18249
mp 11655 2929 18250
intro 18251
dne 18252
mp 389 18253 18179
imp 7394 202
= 15571 542
imp 18256 89
imp 2973 18257
imp 18258 89
imp 17634 769
imp 18260 89
imp 18259 18261
imp 11880 18262
spec 11907 17 11966
spec 18263 1 18264
mp 11875 18265 2929
mp 11649 18266 2929
mp 7394 2929 2929
intro 18268
intro 18269
mp 18255 18267 18270
intro 18271
dne 18272
intro 18273
mp 11646 2929 2929
intro 18275
intro 18276
mp 11648 2929 18277
intro 18278
dne 18279
mp 11646 18274 18280
intro 18281
mp 11648 2929 10198
intro 18283
dne 18284
mp 760 18282 18285
intro 18286
mp 11649 18287 2929
mp 7394 2929 18288
intro 18289
gen 18290
mp 11651 18254 18291
intro 18292
dne 18293
intro 18294
mp 788 18295 12024
intro 18296
mp 786 18297 12032
intro 18298
mp 791 18299 2929
mp 37 2929 18300
intro 18301
gen 18302
mp 793 18247 18303
intro 18304
dne 18305
mp 119 2929 18306
intro 18307
mp 799 2929 2929
intro 18309
intro 18310
mp 810 2929 18311
intro 18312
dne 18313
mp 780 18314 2929
subst 1205 1 0 18315 6540
mp 797 2929 4851
intro 18317
dne 18318
mp 780 18319 2929
subst 768 0 1 18316 18320
mp 119 2929 18321
intro 18322
mp 1760 18308 18323
intro 18324
dne 18325
intro 18326
intro 18327
gen 18328
gen 18329
gen 18330
gen 18331
mp 817 18246 18332
intro 18333
= 394 208
imp 18335 89
all 18336
spec 367 142 2929
= 246 313
imp 18339 89
all 18340
imp 18341 89
= 246 591
imp 18343 89
all 18344
imp 18345 89
imp 3203 259
imp 18346 18347
spec 13914 183 13915
spec 18348 142 18349
spec 13918 17 13919
mp 3195 18351 3221
mp 18342 18350 18352
intro 11979
intro 18354
mp 755 2929 18355
intro 18356
dne 18357
mp 750 18353 18358
mp 3159 18338 18359
= 142 17
imp 767 89
imp 18361 18362
imp 18363 89
= 592 6
imp 18365 89
all 18366
imp 18367 89
* 208 142
+ 18369 127
= 18370 542
imp 18371 89
imp 18368 18372
imp 18373 89
* 208 17
+ 18375 5
= 18376 542
imp 18377 89
imp 188 18378
imp 18379 89
= 8 542
imp 18381 89
all 18382
imp 18383 89
imp 18384 5374
imp 9830 18385
spec 229 142 2929
spec 18386 17 18387
* 6 127
+ 18389 17
= 18390 549
+ 58 142
= 18392 549
imp 18393 393
imp 18391 18394
imp 14598 18395
= 592 313
imp 18397 89
all 18398
imp 18399 89
* 183 5
+ 18401 127
= 18402 720
+ 13965 394
= 18404 720
imp 18405 219
imp 18403 18406
imp 18400 18407
all 18408
= 3016 591
imp 18410 89
all 18411
imp 18412 89
+ 6109 142
= 18414 896
= 617 896
imp 18416 219
imp 18415 18417
imp 18413 18418
all 18419
all 18420
= 599 903
= 602 903
imp 18423 219
imp 18422 18424
imp 597 18425
all 18426
all 18427
all 18428
= 599 949
= 602 949
imp 18431 219
imp 18430 18432
imp 597 18433
all 18434
all 18435
all 18436
all 18437
spec 611 542 2929
spec 18438 1 18439
spec 18429 5 18440
spec 18421 127 18441
spec 18409 17 18442
spec 18396 142 18443
mp 188 18444 2929
mp 18377 18445 2929
mp 18371 18446 2929
mp 4096 18388 18447
= 3016 183
imp 18449 89
all 18450
imp 18451 89
+ 1912 142
= 18453 549
+ 58 17
= 18455 549
imp 18456 18384
imp 18454 18457
imp 18452 18458
= 3054 313
imp 18460 89
all 18461
imp 18462 89
+ 18401 394
= 18464 720
+ 13965 127
= 18466 720
imp 18467 219
imp 18465 18468
imp 18463 18469
all 18470
= 3456 591
imp 18472 89
all 18473
imp 18474 89
+ 6109 542
= 18476 896
imp 18477 18417
imp 18475 18478
all 18479
all 18480
spec 18429 127 18440
spec 18481 5 18482
spec 18471 142 18483
spec 18459 17 18484
mp 18368 18485 2929
mp 18371 18486 2929
mp 18377 18487 2929
mp 4539 18448 18488
mp 18361 2929 18489
+ 18369 5
= 18370 18491
= 12591 42
imp 18493 18361
= 6835 13
imp 18495 11901
all 18496
spec 46 127 2929
spec 18497 5 18498
spec 18494 18369 18499
= 18453 1
= 18390 18455
refl 142
law 18503
subst 11684 142 17 18489 18504
refl 18376
law 18506
subst 18502 17 142 18505 18507
= 1 18390
subst 18509 18376 542 2929 18507
subst 8801 18376 18491 18508 18510
subst 18501 542 18491 18511 2929
mp 18492 18500 18512
mp 767 18490 18513
intro 18514
intro 18515
mp 18377 2929 2929
intro 18517
intro 18518
mp 18379 2929 18519
intro 18520
dne 18521
mp 18377 18516 18522
intro 18523
mp 188 2929 2929
intro 18525
intro 18526
mp 18379 2929 18527
intro 18528
dne 18529
mp 188 18524 18530
intro 18531
+ 2246 17
= 18533 549
imp 18534 89
imp 7708 18535
imp 18536 89
subst 18537 394 208 2929 2929
mp 18380 18532 18538
intro 18539
mp 18371 2929 2929
intro 18541
intro 18542
mp 18373 2929 18543
intro 18544
dne 18545
mp 18371 18540 18546
intro 18547
mp 18368 2929 2929
intro 18549
intro 18550
mp 18373 2929 18551
intro 18552
dne 18553
mp 18368 18548 18554
intro 18555
+ 6587 142
= 18557 549
imp 18558 89
imp 3213 18559
imp 18560 89
subst 18561 394 208 2929 2929
mp 18374 18556 18562
mp 18364 2929 18563
intro 18564
gen 18565
mp 18337 18360 18566
intro 18567
dne 18568
intro 18569
intro 18570
gen 18571
gen 18572
gen 18573
gen 18574
gen 18575
gen 18576
mp 779 18334 18577
intro 18578
imp 393 298
imp 259 18580
all 18581
+ 394 17
+ 18583 1
= 18584 5
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 18582 18589
imp 18590 89
imp 18591 89
imp 259 18592
imp 18593 89
imp 18594 89
all 18595
+ 542 127
+ 18597 1
= 18598 5
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 301 18603
imp 18604 89
imp 18605 89
imp 259 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
spec 311 128 2929
spec 18611 5 18612
imp 2021 355
imp 2199 18614
all 18615
all 18616
imp 18617 89
imp 2269 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 729 680
imp 713 18627
all 18628
all 18629
imp 18630 89
all 18631
imp 3999 298
imp 259 18633
all 18634
imp 2021 680
imp 2199 18636
all 18637
all 18638
imp 18639 89
all 18640
imp 18641 89
imp 9830 18642
imp 18635 18643
imp 259 18644
imp 8569 680
imp 541 18646
all 18647
all 18648
imp 18649 89
all 18650
imp 18651 89
imp 4379 18652
imp 301 18653
imp 259 18654
all 18655
= 949 551
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
imp 548 18661
imp 18662 89
imp 18663 680
imp 541 18664
all 18665
all 18666
imp 18667 89
all 18668
imp 18669 89
imp 7704 18670
imp 301 18671
imp 259 18672
all 18673
all 18674
spec 693 142 2929
spec 18675 127 18676
spec 18656 17 18677
spec 18645 1 18678
mp 259 18679 2929
mp 18582 18680 2929
= 2518 18583
imp 18682 89
all 18683
imp 18684 89
= 2669 18597
imp 18686 89
all 18687
imp 18688 89
imp 18602 9830
imp 18689 18690
imp 123 4379
imp 4289 18692
all 18693
spec 140 142 2929
spec 18694 6909 18695
spec 18691 1 18696
= 6909 6909
spec 18683 5 2929
refl 6909
law 18700
mp 18698 18699 18701
intro 18702
mp 18685 18697 18703
mp 18588 18704 2929
mp 3296 18681 18705
= 3016 2373
imp 18707 89
all 18708
imp 18709 89
+ 2378 394
= 17 18711
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18710 18716
imp 18717 89
imp 8569 355
imp 2368 18719
all 18720
all 18721
imp 18722 89
imp 18718 18723
imp 18724 89
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
s 15424
= 592 18732
imp 18733 89
all 18734
imp 18735 89
* 1 18732
+ 18737 142
= 5 18738
imp 18739 89
all 18740
imp 18741 89
imp 18742 89
imp 18736 18743
imp 18744 89
= 142 1034
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
imp 1032 18750
imp 18751 89
= 127 1034
imp 18753 89
all 18754
imp 18755 89
imp 18756 89
imp 1032 18757
imp 18758 89
imp 18752 18759
imp 2199 18760
all 18761
all 18762
imp 18763 89
imp 18745 18764
imp 18765 89
imp 18766 89
all 18767
imp 3999 446
imp 259 18769
all 18770
imp 18384 527
imp 259 18772
all 18773
* 2078 142
s 18775
= 184 18776
imp 18777 89
all 18778
imp 18779 89
* 1 18776
+ 18781 17
= 5 18782
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
imp 18780 18787
imp 18788 89
= 394 551
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 548 18794
imp 18795 89
imp 18796 565
imp 2368 18797
all 18798
all 18799
imp 18800 89
imp 18789 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 294 18806
imp 18774 18807
imp 523 18808
imp 294 398
imp 259 18810
all 18811
= 5 7830
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
imp 7829 18817
imp 18818 89
= 542 722
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 719 18824
imp 18825 89
= 127 722
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
imp 719 18831
imp 18832 89
imp 18826 18833
imp 541 18834
all 18835
all 18836
imp 18837 89
imp 18819 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 393 18843
imp 18812 18844
imp 389 18845
all 18846
spec 581 1 2929
spec 580 5 18848
spec 18847 127 18849
spec 18809 17 18850
mp 255 18851 2929
mp 18771 18852 2929
= 18598 17
imp 18854 89
all 18855
imp 18856 89
= 128 18597
imp 18858 89
all 18859
imp 18860 89
+ 549 142
= 143 18862
imp 18863 89
all 18864
imp 18865 89
+ 18862 1
= 18867 5
imp 18868 89
all 18869
imp 18870 89
imp 18871 665
imp 18866 18872
spec 3299 18583 3300
spec 18873 5 18874
+ 17 394
= 18876 18583
spec 18859 394 2929
spec 6857 394 6858
mp 18877 18878 18879
intro 18880
mp 18861 18875 18881
mp 18857 18882 2929
mp 132 18853 18883
= 3054 2472
imp 18885 89
all 18886
imp 18887 89
+ 2477 542
= 17 18889
imp 18890 89
all 18891
imp 18892 89
imp 18893 89
imp 18888 18894
imp 18895 89
imp 8592 355
imp 2466 18897
all 18898
all 18899
imp 18900 89
imp 18896 18901
imp 18902 89
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
all 18907
imp 18908 89
spec 18907 1 2929
imp 2021 18759
imp 2199 18911
all 18912
all 18913
imp 18914 89
imp 18745 18915
imp 18916 89
spec 18726 17 2929
mp 18745 2929 2929
= 394 1061
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
imp 1060 18924
imp 18925 89
= 142 1061
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
imp 1060 18931
imp 18932 89
imp 18926 18933
imp 3400 18934
= 394 722
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 719 18940
imp 18941 89
imp 18826 18942
imp 2466 18943
all 18944
spec 18945 5 2929
spec 18935 1 18946
mp 2199 18947 2929
imp 9677 18926
imp 3400 18949
imp 8592 18826
imp 2466 18951
all 18952
spec 18953 5 2929
spec 18950 1 18954
mp 2199 18955 2929
mp 2021 18956 2929
mp 18752 18948 18957
intro 18958
intro 18959
gen 18960
gen 18961
mp 18914 18919 18962
intro 18963
mp 18917 18918 18964
intro 18965
mp 18728 18910 18966
intro 18967
intro 18968
mp 18763 2929 2929
intro 18970
intro 18971
mp 18765 2929 18972
intro 18973
dne 18974
mp 18763 18969 18975
intro 18976
intro 18919
intro 18978
mp 18765 2929 18979
intro 18980
dne 18981
mp 18745 18977 18982
intro 18983
mp 18766 18984 2929
mp 18909 2929 18985
intro 18986
gen 18987
mp 18768 18884 18988
intro 18989
dne 18990
mp 18731 2929 18991
intro 18992
gen 18993
mp 18632 18706 18994
intro 18995
dne 18996
intro 18997
mp 18588 2929 2929
intro 18999
intro 19000
mp 18590 2929 19001
intro 19002
dne 19003
mp 18588 18998 19004
intro 19005
mp 18582 2929 2929
intro 19007
intro 19008
mp 18590 2929 19009
intro 19010
dne 19011
mp 18582 19006 19012
intro 19013
mp 18591 2929 2929
intro 19015
intro 19016
mp 18593 2929 19017
intro 19018
dne 19019
mp 18591 19014 19020
intro 19021
mp 259 2929 2929
intro 19023
intro 19024
mp 18593 2929 19025
intro 19026
dne 19027
mp 259 19022 19028
intro 19029
mp 18594 19030 2929
mp 18626 2929 19031
intro 19032
gen 19033
mp 18596 18613 19034
intro 19035
dne 19036
gen 19037
gen 19038
gen 19039
gen 19040
mp 746 18579 19041
intro 19042
imp 729 18759
imp 1097 19044
all 19045
all 19046
imp 19047 89
all 19048
imp 19049 89
imp 294 19050
all 19051
spec 19051 5 2929
mp 11135 19053 11153
intro 19054
imp 16578 19044
all 19056
all 19057
imp 19058 89
all 19059
imp 19060 89
imp 453 19061
imp 19051 19062
all 19063
imp 1970 681
all 19065
all 19066
imp 19067 89
all 19068
imp 19069 89
imp 9358 19070
ind 19051
= 0 348
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
imp 337 19077
imp 19078 89
imp 1041 19079
imp 1970 19080
all 19081
all 19082
spec 19068 0 2929
mp 19083 19084 9372
intro 19085
intro 19086
mp 19071 19072 19087
mp 294 2929 2929
= 184 593
imp 19090 89
all 19091
imp 19092 89
imp 2021 565
imp 19093 19094
all 19095
all 19096
imp 19097 89
all 19098
imp 19099 89
imp 1068 89
all 19101
imp 729 89
all 19103
imp 19104 89
= 896 348
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
imp 337 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
all 19115
spec 365 394 2929
spec 19116 142 19117
spec 19105 5 19118
imp 8569 18833
imp 2082 19120
all 19121
all 19122
imp 19123 89
all 19124
imp 19125 89
= 184 17144
imp 19127 89
all 19128
imp 19129 89
+ 17149 17
= 5 19131
imp 19132 89
all 19133
imp 19134 89
imp 19135 89
imp 19130 19136
imp 19137 89
imp 18942 18833
imp 713 19139
all 19140
all 19141
imp 19142 89
imp 19138 19143
imp 19144 89
imp 19145 89
all 19146
imp 3999 1777
imp 259 19148
all 19149
= 184 17173
imp 19151 89
all 19152
imp 19153 89
+ 17178 17
= 5 19155
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
imp 19154 19160
imp 19161 89
= 542 2014
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
imp 2012 19167
imp 19168 89
= 127 2014
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 2012 19174
imp 19175 89
imp 19169 19176
imp 2199 19177
all 19178
all 19179
imp 19180 89
imp 19162 19181
imp 19182 89
imp 19183 89
all 19184
imp 19185 89
imp 3999 19186
imp 19150 19187
imp 3159 19188
imp 294 3793
imp 259 19190
all 19191
= 5 9046
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
imp 9045 19197
imp 19198 89
= 549 8562
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
imp 8560 19204
imp 19205 89
= 127 8562
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
imp 8560 19211
imp 19212 89
imp 19206 19213
imp 541 19214
all 19215
all 19216
imp 19217 89
imp 19199 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
imp 18384 19223
imp 19192 19224
imp 11318 19225
all 19226
= 720 551
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
imp 548 19232
imp 19233 89
imp 19234 565
imp 541 19235
all 19236
all 19237
imp 19238 89
imp 537 19239
imp 19240 89
imp 19241 89
all 19242
imp 19243 89
imp 294 19244
imp 530 19245
imp 523 19246
all 19247
all 19248
spec 581 5 2929
spec 19249 127 19250
spec 19227 17 19251
spec 19189 1 19252
mp 389 19253 2929
= 8 549
imp 19255 89
all 19256
imp 19257 89
imp 19258 1777
imp 259 19259
spec 19260 1 2929
mp 259 19261 2929
imp 3296 123
imp 11229 19263
spec 140 1 2929
spec 139 127 19265
spec 19264 394 19266
mp 393 19267 2929
mp 16964 19268 2929
mp 18384 19262 19269
intro 19270
intro 19271
gen 19272
mp 401 19254 19273
= 4285 142
imp 19275 89
all 19276
imp 19277 89
imp 7704 123
imp 8694 19279
spec 139 542 19265
spec 19280 127 19281
= 8 720
imp 19283 89
all 19284
imp 19285 89
imp 3050 19286
= 8 896
imp 19288 89
all 19289
imp 19290 89
imp 2021 19291
all 19292
= 8 903
imp 19294 89
all 19295
imp 19296 89
imp 9034 19297
all 19298
all 19299
spec 586 542 2929
spec 19300 394 19301
spec 19293 17 19302
spec 19287 1 19303
mp 1068 19304 2929
mp 19258 19282 19305
mp 19278 19306 2929
mp 393 19274 19307
imp 8592 19176
imp 6597 19309
all 19310
all 19311
imp 19312 89
all 19313
imp 19314 89
spec 19313 1 2929
= 5 394
imp 19317 89
= 695 549
imp 19319 89
all 19320
imp 19321 89
= 542 9114
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 9113 19327
imp 19328 89
= 142 9114
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 9113 19334
imp 19335 89
imp 19329 19336
imp 19322 19337
= 394 8562
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
imp 8560 19343
imp 19344 89
imp 19206 19345
imp 2368 19346
all 19347
spec 19348 5 2929
spec 19338 1 19349
mp 713 19350 2929
imp 9626 19329
imp 19322 19352
imp 8616 19206
imp 2368 19354
all 19355
spec 19356 5 2929
spec 19353 1 19357
mp 713 19358 2929
mp 8569 19359 2929
mp 18942 19351 19360
intro 19361
spec 8696 394 8697
spec 8703 394 8704
mp 2082 19364 2929
mp 11234 19363 19365
mp 19318 19366 2929
mp 713 19362 19367
mp 18833 2929 19368
intro 19369
= 184 9702
imp 19371 89
all 19372
imp 19373 89
+ 9707 17
= 142 19375
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
imp 19374 19380
imp 19381 89
subst 1399 5 394 2929 4716
* 2470 720
s 19384
= 7 19385
imp 19386 89
all 19387
imp 19388 89
* 1 19385
+ 19390 5
= 142 19391
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
imp 19389 19396
imp 19397 89
= 592 3094
imp 19399 89
all 19400
imp 19401 89
+ 3099 142
= 903 19403
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
imp 19402 19408
imp 19409 89
= 3016 16773
imp 19411 89
all 19412
imp 19413 89
+ 16778 394
= 949 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19414 19420
imp 19421 89
imp 16786 3508
imp 19422 19423
spec 17021 127 17059
spec 19424 1 19425
mp 19410 19426 2929
mp 3107 19427 2929
subst 19398 127 1 19428 2929
intro 19429
= 184 9787
imp 19431 89
all 19432
imp 19433 89
+ 9792 17
= 949 19435
imp 19436 89
all 19437
imp 19438 89
imp 19439 89
imp 19434 19440
imp 19441 89
subst 9852 394 5 19383 10268
subst 19442 5 394 19443 2929
mp 3107 19430 19444
subst 19382 394 5 19383 19445
mp 18833 2929 19446
intro 19447
mp 19318 19370 19448
intro 19449
dne 19450
intro 19451
intro 19452
gen 19453
gen 19454
mp 19123 19316 19455
intro 19456
intro 19457
mp 19142 2929 2929
intro 19459
intro 19460
mp 19144 2929 19461
intro 19462
dne 19463
mp 19142 19458 19464
intro 19465
mp 19138 2929 2929
intro 19467
intro 19468
mp 19144 2929 19469
intro 19470
dne 19471
mp 19138 19466 19472
intro 19473
mp 19145 19474 2929
mp 19315 2929 19475
intro 19476
gen 19477
mp 19147 19308 19478
intro 19479
dne 19480
mp 19126 2929 19481
intro 19482
gen 19483
mp 19102 19119 19484
intro 19485
dne 19486
mp 19100 2929 19487
intro 19488
gen 19489
mp 19049 19089 19490
intro 19491
dne 19492
intro 19493
imp 201 123
imp 15861 19495
spec 139 208 19265
spec 19496 17 19497
spec 117 1 2929
mp 117 19498 19499
mp 453 19500 2929
mp 294 19494 19501
intro 19502
intro 19503
gen 19504
mp 19064 19088 19505
mp 19052 19055 19506
intro 19507
intro 19508
intro 19509
gen 19510
gen 19511
gen 19512
gen 19513
mp 694 19043 19514
intro 19515
+ 500 5
= 19517 394
imp 19518 89
all 19519
imp 19520 89
imp 19521 89
imp 646 19522
imp 19523 89
+ 500 17
= 19525 394
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
imp 490 19530
imp 19531 89
= 695 17144
imp 19533 89
all 19534
imp 19535 89
* 17144 1
+ 19537 127
= 19538 542
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 19536 19543
imp 19544 89
+ 19537 5
= 19546 542
imp 19547 89
all 19548
imp 19549 89
imp 19550 89
imp 17148 19551
imp 19552 89
imp 19553 768
imp 19545 19554
* 17173 1
+ 19556 17
= 19557 549
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19154 19562
imp 19563 89
+ 19556 5
= 19565 549
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 17177 19570
imp 19571 89
imp 19572 119
imp 19564 19573
all 19574
= 617 720
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 616 19580
imp 19581 89
= 319 720
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 317 19587
imp 19588 89
imp 19589 119
imp 19582 19590
all 19591
all 19592
spec 636 142 2929
spec 19593 332 19594
spec 19575 5 19595
spec 19555 1 19596
imp 17157 19553
* 544 1
+ 19599 5
= 19600 549
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
imp 548 19605
imp 19606 89
imp 558 19607
all 19608
= 720 348
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 337 19614
imp 19615 89
= 339 720
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
imp 337 19621
imp 19622 89
imp 19616 19623
all 19624
all 19625
spec 641 142 2929
spec 19626 127 19627
spec 19609 17 19628
spec 19598 5 19629
mp 499 19630 2929
mp 19532 19597 19631
spec 19598 1 19629
mp 654 19633 2929
mp 19524 19632 19634
intro 19635
intro 19636
gen 19637
gen 19638
gen 19639
gen 19640
gen 19641
mp 661 19516 19642
intro 19643
mp 337 2929 2929
intro 19645
intro 19646
mp 354 2929 19647
intro 19648
dne 19649
mp 337 2929 19650
mp 352 2929 2929
intro 19652
intro 19653
mp 354 2929 19654
intro 19655
dne 19656
spec 19527 1 2929
* 458 5
+ 19659 17
= 19660 1
subst 11684 142 348 2929 18504
= 19660 42
= 500 491
spec 66 333 2929
spec 19664 1 19665
refl 339
law 19667
subst 19663 338 347 19666 19668
subst 19661 348 142 19662 19669
mp 340 19658 19670
intro 19671
mp 19529 2929 19672
intro 19673
gen 19674
mp 351 19657 19675
intro 19676
dne 19677
mp 343 19651 19678
intro 19679
intro 19680
gen 19681
gen 19682
gen 19683
gen 19684
mp 642 19644 19685
intro 19686
imp 603 89
all 19688
+ 598 17
= 599 19690
= 12591 6856
imp 19692 17634
spec 18497 17 18498
spec 19693 598 19694
+ 7516 142
= 19696 1
* 593 1
+ 19698 127
+ 7516 127
= 19699 19700
= 695 593
imp 19702 89
all 19703
imp 19704 89
+ 2219 127
= 19706 542
+ 19698 142
= 19708 542
imp 19709 219
imp 19707 19710
imp 16969 19711
= 3016 2470
imp 19713 89
all 19714
imp 19715 89
+ 2372 142
= 19717 549
* 2078 1
+ 19719 394
= 19720 549
imp 19721 219
imp 19718 19722
imp 19716 19723
all 19724
= 3054 3417
imp 19726 89
all 19727
imp 19728 89
+ 2471 394
= 19730 720
* 2470 1
+ 19732 17
= 19733 720
imp 19734 219
imp 19731 19735
imp 19729 19736
all 19737
all 19738
= 592 4158
imp 19740 89
all 19741
imp 19742 89
+ 4064 127
= 19744 896
* 3417 1
+ 19746 17
= 19747 896
imp 19748 219
imp 19745 19749
imp 19743 19750
all 19751
all 19752
all 19753
all 18429
spec 611 394 2929
spec 19755 142 19756
spec 19754 17 19757
spec 19739 127 19758
spec 19725 1 19759
spec 19712 5 19760
mp 19705 19761 2929
mp 603 19762 2929
mp 600 19763 2929
mp 123 14101 19764
= 3016 2078
imp 19766 89
all 19767
imp 19768 89
= 19696 542
= 19699 542
imp 19771 294
imp 19770 19772
imp 19769 19773
= 3054 2470
imp 19775 89
all 19776
imp 19777 89
+ 2372 394
= 19779 549
+ 19719 142
= 19781 549
imp 19782 219
imp 19780 19783
imp 19778 19784
all 19785
= 3456 3417
imp 19787 89
all 19788
imp 19789 89
+ 2471 542
= 19791 720
imp 19792 19735
imp 19790 19793
all 19794
all 19795
spec 19754 127 19757
spec 19796 17 19797
spec 19786 5 19798
spec 19774 1 19799
mp 597 19800 2929
mp 600 19801 2929
mp 603 19802 2929
mp 219 19765 19803
subst 1399 5 1 19804 4716
subst 1205 1 5 19805 6540
refl 19690
law 19807
subst 19701 5 1 19806 19808
= 1 19706
refl 602
law 19811
subst 19810 602 394 2929 19812
subst 10239 602 19690 19809 19813
subst 19697 394 19690 19814 2929
mp 19691 19695 19815
mp 7394 2929 19816
intro 19817
gen 19818
mp 19689 2929 19819
intro 19820
dne 19821
mp 37 2929 19822
intro 19823
gen 19824
mp 620 2929 19825
intro 19826
dne 19827
intro 19828
mp 628 2929 2929
intro 19830
intro 19831
mp 630 2929 19832
intro 19833
dne 19834
mp 628 19829 19835
intro 19836
mp 317 2929 2929
intro 19838
intro 19839
mp 630 2929 19840
intro 19841
dne 19842
mp 317 19837 19843
intro 19844
mp 631 19845 2929
intro 19846
mp 621 2929 2929
intro 19848
intro 19849
mp 623 2929 19850
intro 19851
dne 19852
mp 621 19847 19853
intro 19854
intro 14004
intro 19856
mp 623 2929 19857
intro 19858
dne 19859
mp 616 19855 19860
intro 19861
mp 624 19862 2929
intro 19863
intro 19864
gen 19865
gen 19866
gen 19867
gen 19868
mp 637 19687 19869
intro 19870
s 19696
+ 19872 1
= 19873 19696
imp 19874 89
all 19875
imp 19876 89
spec 196 599 2929
+ 19706 1
= 19879 19696
imp 19880 89
all 19881
imp 19882 89
= 19873 19706
imp 19884 89
all 19885
imp 19886 89
+ 7867 394
s 19888
+ 19889 1
+ 14515 142
= 19890 19891
imp 19892 89
all 19893
imp 19894 89
+ 19891 1
= 19896 5
imp 19897 89
all 19898
imp 19899 89
= 19890 5
imp 19901 89
all 19902
imp 19903 89
imp 19900 19904
imp 19895 19905
* 2470 142
+ 19907 542
s 19908
+ 19909 1
= 19910 17
imp 19911 89
all 19912
imp 19913 89
= 19910 5
imp 19915 89
all 19916
imp 19917 89
imp 123 19918
imp 19914 19919
all 19920
s 599
spec 140 19922 2929
spec 19921 602 19923
spec 19906 599 19924
+ 7516 593
+ 19926 1
= 19927 19706
imp 19928 89
all 19929
imp 19930 89
= 19873 19926
imp 19932 89
all 19933
imp 19934 89
+ 7867 2078
= 19890 19936
imp 19937 89
all 19938
imp 19939 89
+ 19936 1
= 19941 5
imp 19942 89
all 19943
imp 19944 89
imp 19945 19904
imp 19940 19946
+ 598 591
spec 19921 19948 19923
spec 19947 602 19949
+ 7516 591
+ 19951 1
= 19952 19926
imp 19953 89
all 19954
imp 19955 89
= 19873 19951
imp 19957 89
all 19958
imp 19959 89
+ 7867 593
= 19890 19961
imp 19962 89
all 19963
imp 19964 89
+ 19961 1
= 19966 5
imp 19967 89
all 19968
imp 19969 89
imp 19970 19904
imp 19965 19971
+ 598 313
spec 19921 19973 19923
spec 19972 19948 19974
= 19922 19973
= 19872 1
imp 19977 19904
spec 125 19922 2929
spec 19978 19973 19979
= 1 19951
addS 598 127
law 19982
refl 19973
law 19984
subst 19981 19973 19922 19983 19985
mp 19976 19980 19986
mp 19960 19975 19987
= 14503 7516
imp 19989 89
all 19990
imp 19991 89
+ 7867 1
= 19993 7867
imp 19994 89
all 19995
imp 19996 89
+ 7867 5
= 19966 19998
imp 19999 89
all 20000
imp 20001 89
imp 3213 20002
imp 19997 20003
+ 19907 1
= 20005 19907
imp 20006 89
all 20007
imp 20008 89
+ 19907 17
+ 20010 1
+ 19907 5
= 20011 20012
imp 20013 89
all 20014
imp 20015 89
imp 123 20016
imp 20009 20017
all 20018
+ 8862 1
= 20020 127
imp 20021 89
all 20022
imp 20023 89
+ 8862 17
+ 20025 1
= 20026 150
imp 20027 89
all 20028
imp 20029 89
imp 123 20030
imp 20024 20031
all 20032
all 20033
spec 159 598 2929
spec 20034 598 20035
spec 20019 313 20036
spec 20004 591 20037
spec 107 598 2929
mp 19992 20038 20039
mp 597 20040 2929
mp 19956 19988 20041
mp 19935 19950 20042
+ 2219 1
= 20044 19706
imp 20045 89
all 20046
imp 20047 89
= 19927 2219
imp 20049 89
all 20050
imp 20051 89
= 19941 14515
imp 20053 89
all 20054
imp 20055 89
= 14516 5
imp 20057 89
all 20058
imp 20059 89
imp 20060 19945
imp 20056 20061
+ 19907 2470
+ 20063 1
= 20064 17
imp 20065 89
all 20066
imp 20067 89
= 20064 5
imp 20069 89
all 20070
imp 20071 89
imp 123 20072
imp 20068 20073
all 20074
spec 140 19948 2929
spec 20075 601 20076
spec 20062 602 20077
* 593 183
+ 20079 1
= 20080 2219
imp 20081 89
all 20082
imp 20083 89
= 19927 20079
imp 20085 89
all 20086
imp 20087 89
* 2078 313
= 19941 20089
imp 20090 89
all 20091
imp 20092 89
+ 20089 1
= 20094 5
imp 20095 89
all 20096
imp 20097 89
imp 20098 19945
imp 20093 20099
* 591 6
spec 20075 20101 20076
spec 20100 601 20102
= 19948 20101
= 19926 1
imp 20105 19945
spec 125 19948 2929
spec 20106 20101 20107
= 1 20079
mulS 591 5
law 20110
refl 20101
law 20112
subst 20109 20101 19948 20111 20113
mp 20104 20108 20114
mp 20088 20103 20115
= 20094 2372
imp 20117 89
all 20118
imp 20119 89
imp 7708 20120
imp 3449 20121
= 3456 2470
imp 20123 89
all 20124
imp 20125 89
= 15710 2471
imp 20127 89
all 20128
imp 20129 89
imp 123 20130
imp 20126 20131
all 20132
= 8773 127
imp 20134 89
all 20135
imp 20136 89
* 3417 17
+ 20138 1
= 20139 163
imp 20140 89
all 20141
imp 20142 89
imp 123 20143
imp 20137 20144
all 20145
all 20146
spec 172 591 2929
spec 20147 591 20148
spec 20133 6 20149
spec 20122 1 20150
mp 3445 20151 3471
mp 201 20152 2929
mp 20084 20116 20153
mp 20052 20078 20154
= 602 602
spec 20046 17 2929
mp 20156 20157 19812
intro 20158
mp 20048 20155 20159
mp 19931 20043 20160
mp 19887 19925 20161
= 602 599
= 19706 1
imp 20164 19900
spec 125 602 2929
spec 20165 599 20166
= 1 19696
refl 599
law 20169
subst 20168 599 394 2929 20170
subst 20164 394 599 20171 2929
mp 20163 20167 20172
mp 19883 20162 20173
mp 19877 19878 20174
intro 20175
mp 201 20176 16446
intro 20177
dne 20178
intro 20179
intro 20180
intro 20181
gen 20182
gen 20183
gen 20184
gen 20185
gen 20186
gen 20187
mp 612 19871 20188
intro 20189
mp 219 15063 13690
imp 768 136
spec 125 5 2929
spec 20192 1 20193
subst 1205 1 5 2929 6540
mp 119 20194 20195
mp 123 2929 20196
intro 20197
mp 1321 20191 20198
intro 20199
gen 20200
gen 20201
mp 590 20190 20202
intro 20203
+ 5 347
= 20205 142
spec 11227 347 2929
* 5 458
+ 17 20208
= 20209 1
spec 11743 347 11744
subst 20210 348 142 19662 20211
mp 20206 20207 20212
intro 20213
mp 11229 2929 20214
intro 20215
gen 20216
mp 351 19657 20217
intro 20218
dne 20219
intro 20220
gen 20221
gen 20222
gen 20223
gen 20224
mp 587 20204 20225
intro 20226
* 1913 1
* 17144 17
s 20229
= 20228 20230
imp 20231 89
all 20232
imp 20233 89
imp 786 20234
all 20235
imp 20236 89
all 20237
imp 219 398
imp 259 20239
all 20240
* 9465 1
* 878 17
s 20243
= 20242 20244
imp 20245 89
all 20246
imp 20247 89
imp 453 20248
all 20249
imp 20250 89
all 20251
imp 20252 89
imp 20241 20253
imp 389 20254
spec 472 17 2929
spec 20255 5 20256
mp 523 20257 2929
mp 530 20258 2929
+ 17149 127
= 5 20260
imp 20261 89
all 20262
imp 20263 89
imp 20264 89
imp 19536 20265
imp 20266 89
imp 729 18833
imp 713 20268
all 20269
all 20270
imp 20271 89
imp 20267 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
s 19659
* 457 394
+ 20279 17
* 20278 20280
+ 394 20281
= 20282 492
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 490 20287
imp 20288 89
* 17173 127
s 20290
* 17172 549
+ 20292 142
* 20291 20293
+ 549 20294
= 20295 551
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 548 20300
imp 20301 89
imp 558 20302
imp 541 20303
all 20304
all 20305
imp 20306 89
imp 20289 20307
imp 20308 89
s 338
* 332 142
+ 20311 5
* 20310 20312
+ 142 20313
spec 20275 20314 2929
= 25 457
imp 20316 89
all 20317
imp 20318 89
spec 14603 332 14604
= 143 457
imp 20321 89
all 20322
imp 20323 89
imp 3296 136
imp 4539 20325
all 3288
spec 140 5 2929
spec 20327 127 20328
spec 20326 332 20329
mp 3995 20330 2929
+ 862 1
= 20332 457
imp 20333 89
all 20334
imp 20335 89
= 143 862
imp 20337 89
all 20338
imp 20339 89
= 2518 1014
imp 20341 89
all 20342
imp 20343 89
+ 1014 1
= 20345 5
imp 20346 89
all 20347
imp 20348 89
imp 20349 3296
imp 20344 20350
spec 9833 7992 9834
spec 20351 332 20352
= 127 7992
spec 13561 7992 13562
= 1 862
spec 56 127 2929
refl 7992
law 20358
subst 20356 7992 127 20357 20359
mp 20354 20355 20360
mp 20340 20353 20361
= 20345 598
imp 20363 89
all 20364
imp 20365 89
imp 3296 20366
imp 18346 20367
= 246 593
imp 20369 89
all 20370
imp 20371 89
+ 7602 1
= 20373 2219
imp 20374 89
all 20375
imp 20376 89
imp 123 20377
imp 20372 20378
all 20379
= 20373 163
imp 20381 89
all 20382
imp 20383 89
imp 123 20384
imp 523 20385
all 20386
all 20387
spec 172 51 2929
spec 20388 183 20389
spec 20380 127 20390
spec 20368 127 20391
spec 250 17 2929
mp 18342 20392 20393
spec 107 127 2929
mp 14846 20394 20395
mp 20336 20362 20396
mp 20324 20331 20397
mp 20319 20320 20398
mp 490 2929 20399
* 1 20312
+ 20401 142
* 20402 333
+ 20403 5
= 20314 20404
spec 20284 20402 2929
s 500
* 20407 20280
+ 394 20408
* 1 20280
+ 20410 394
* 20411 458
+ 20412 17
= 20409 20413
s 19537
* 17143 542
+ 20416 5
* 20415 20417
+ 542 20418
* 1 20417
+ 20420 542
* 20421 17144
+ 20422 5
= 20419 20423
all 20424
s 19556
* 17172 17
+ 20427 5
* 20426 20428
+ 17 20429
* 1 20428
+ 20431 17
* 20432 17173
+ 20433 5
= 20430 20434
all 20435
all 20436
spec 485 332 2929
spec 20437 142 20438
spec 20425 5 20439
spec 20414 1 20440
mp 20405 20406 20441
intro 20442
mp 20286 20400 20443
intro 20444
mp 20289 2929 20445
= 19599 20294
imp 20447 89
all 20448
imp 20449 89
* 914 1
= 20451 5
imp 20452 89
all 20453
imp 20454 89
+ 720 5
= 20456 9046
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
imp 9045 20461
imp 20462 89
imp 20455 20463
imp 9053 20464
+ 20416 127
* 20230 20466
= 184 9055
imp 20468 89
all 20469
imp 20470 89
+ 9060 17
= 896 20472
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
imp 20471 20477
imp 20478 89
* 9055 1
= 20480 5
imp 20481 89
all 20482
imp 20483 89
+ 896 5
= 20485 20472
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
imp 20471 20490
imp 20491 89
imp 20484 20492
imp 20479 20493
all 20494
* 898 1
= 20496 5
imp 20497 89
all 20498
imp 20499 89
+ 903 5
= 20501 905
imp 20502 89
all 20503
imp 20504 89
imp 20505 89
imp 902 20506
imp 20507 89
imp 20500 20508
imp 912 20509
all 20510
all 20511
+ 949 5
= 20513 492
imp 20514 89
all 20515
imp 20516 89
imp 20517 89
imp 490 20518
imp 20519 89
imp 504 20520
imp 17262 20521
all 20522
all 20523
all 20524
spec 518 542 2929
spec 20525 394 20526
spec 20512 5 20527
spec 20495 1 20528
spec 20465 20467 20529
mp 558 20530 2929
= 19599 20291
imp 20532 89
all 20533
imp 20534 89
* 2078 549
s 20536
* 20537 142
s 20538
= 20451 20539
imp 20540 89
all 20541
imp 20542 89
* 20539 5
= 20451 20544
imp 20545 89
all 20546
imp 20547 89
imp 20543 20548
= 20480 17
imp 20550 89
all 20551
imp 20552 89
= 20480 69
imp 20554 89
all 20555
imp 20556 89
imp 20553 20557
all 20558
spec 279 1913 2929
spec 20559 20230 20560
spec 20549 20466 20561
* 9439 1
= 20563 20539
imp 20564 89
all 20565
imp 20566 89
imp 2973 20567
spec 20568 5 2929
mp 541 20569 2929
mp 20535 20562 20570
mp 20450 20531 20571
intro 20572
intro 20573
gen 20574
gen 20575
mp 20306 20446 20576
intro 20577
mp 20309 20315 20578
intro 20579
mp 20277 2929 20580
intro 20581
gen 20582
mp 20238 20259 20583
intro 20584
dne 20585
intro 20586
intro 20587
intro 20588
gen 20589
gen 20590
gen 20591
gen 20592
mp 582 20227 20593
intro 20594
mp 490 2929 2929
intro 20596
intro 20597
mp 498 2929 20598
intro 20599
dne 20600
mp 490 2929 20601
mp 496 2929 2929
intro 20603
intro 20604
mp 498 2929 20605
intro 20606
dne 20607
+ 542 17
= 20609 20260
imp 20610 89
all 20611
imp 20612 89
= 19537 17
imp 20614 89
all 20615
+ 549 127
+ 17178 142
= 20617 20618
imp 20619 89
all 20620
imp 20621 89
* 8 17144
+ 20623 127
= 20609 20624
spec 20620 8 2929
* 18 17173
+ 20627 142
= 6856 20628
* 5 17144
+ 20630 127
refl 542
law 20632
subst 9859 542 20631 2929 20633
* 17 17173
+ 20635 142
+ 20636 1
= 20637 20628
* 17173 5
= 1 20639
refl 19537
law 20641
subst 20640 19537 17 2929 20642
subst 1501 17 19537 20643 3734
+ 20636 20639
= 20645 1
* 1 10735
* 5 10735
+ 1971 127
+ 20648 20649
+ 5 20650
+ 6587 20651
+ 20647 20652
+ 1 20653
= 1 20628
= 20628 1
+ 20648 1971
+ 5 20657
+ 6587 20658
+ 20647 20659
+ 1 20660
+ 20661 127
* 5 10796
* 17 10796
+ 20664 7395
+ 17 20665
+ 2126 20666
+ 20663 20667
+ 5 20668
+ 20669 142
= 20670 1
+ 20660 127
+ 1 20672
+ 20668 142
+ 5 20674
= 20675 8
= 20674 1
+ 20659 127
+ 20647 20678
+ 20667 142
+ 20663 20680
+ 20663 1
= 20681 20682
= 20680 1
+ 20658 127
+ 6587 20685
+ 20666 142
+ 2126 20687
+ 2126 1
= 20688 20689
= 20687 1
+ 20657 127
+ 5 20692
+ 20665 142
+ 17 20694
= 20695 25
+ 20665 1
+ 7395 1
+ 20664 20698
= 20697 20699
* 542 549
* 127 20701
+ 20702 5
+ 20703 1
+ 20702 8
= 20704 20705
all 20706
spec 23 20648 2929
spec 20707 1971 20708
spec 20700 127 20709
refl 20693
law 20711
subst 20696 20692 20650 20710 20712
+ 20666 1
+ 17 20697
= 20714 20715
spec 16248 20657 16249
spec 20716 127 20717
subst 20691 20693 20651 20713 20718
refl 20686
law 20720
subst 20690 20685 20651 20719 20721
+ 20667 1
+ 2126 20714
= 20723 20724
+ 5341 5
+ 20726 1
+ 5341 8
= 20727 20728
all 20729
spec 23 6587 2929
spec 20730 20658 20731
spec 20725 127 20732
subst 20684 20686 20652 20722 20733
refl 20679
law 20735
subst 20683 20678 20652 20734 20736
+ 20668 1
+ 20663 20723
= 20738 20739
* 17 20701
+ 20741 5
+ 20742 1
+ 20741 8
= 20743 20744
all 20745
spec 23 20647 2929
spec 20746 20659 20747
spec 20740 127 20748
subst 20677 20679 20653 20737 20749
refl 20673
law 20751
subst 20676 20672 20653 20750 20752
+ 20669 1
+ 5 20738
= 20754 20755
spec 23 1 2929
spec 22 20660 20757
spec 20756 127 20758
subst 20671 20673 20654 20753 20759
= 20628 12591
= 20627 1
+ 10735 394
+ 51 20763
* 13 20764
+ 10796 542
+ 51 20766
* 13396 20767
= 20768 1
+ 20647 6587
+ 1 20770
+ 20771 20658
+ 20663 2126
+ 5 20773
+ 20774 20666
= 20775 1
+ 20770 20658
+ 1 20777
+ 20773 20666
+ 5 20779
= 20780 8
+ 20773 1
+ 20663 20689
= 20782 20783
spec 20746 6587 20747
spec 20784 20658 20785
refl 20778
law 20787
subst 20781 20777 20660 20786 20788
+ 20774 1
+ 5 20782
= 20790 20791
spec 22 20770 20757
spec 20792 20658 20793
subst 20776 20778 20661 20789 20794
* 1 20764
* 5 20764
+ 20796 20797
* 5 20767
* 17 20767
+ 20799 20800
= 20801 1
+ 20771 20797
+ 20774 20800
= 20804 20790
= 20800 1
* 5 20763
+ 15935 20807
* 17 20766
+ 10509 20809
= 20810 1
+ 5 20807
+ 17 20809
= 20813 25
+ 10796 1
* 17 20815
+ 20664 70
= 20816 20817
* 127 8
+ 163 268
= 20819 20820
all 20821
spec 74 5 2929
spec 20822 10735 20823
spec 20818 394 20824
refl 20812
law 20826
subst 20814 20807 20657 20825 20827
+ 1 20809
= 20810 20829
refl 20808
law 20831
subst 20830 15935 5 6542 20832
subst 20811 20812 20658 20828 20833
* 17 246
+ 10509 70
= 20835 20836
spec 20822 51 20823
spec 20837 20763 20838
subst 20806 20808 20658 20834 20839
refl 20803
law 20841
subst 20805 20797 20658 20840 20842
+ 1 20800
= 20801 20844
= 20799 1
* 1 20763
+ 52 20847
* 5 20766
+ 15935 20849
= 20850 1
+ 1 20847
+ 5 20849
= 20853 8
* 5 20815
+ 20663 59
= 20855 20856
spec 73 10735 15946
spec 20857 394 20858
refl 20852
law 20860
subst 20854 20847 20770 20859 20861
+ 1 20849
= 20850 20863
refl 20848
law 20865
subst 20864 52 1 15939 20866
subst 20851 20852 20771 20862 20867
spec 15945 20763 15947
subst 20846 20848 20771 20868 20869
refl 20798
law 20871
subst 20845 20796 20771 20870 20872
subst 20802 20803 20772 20843 20873
* 13396 1
+ 59 70
= 20875 20876
spec 80 1 2929
spec 79 5 20878
spec 20877 20764 20879
subst 20769 20798 20772 20874 20880
subst 20769 20772 20661 20795 20881
* 13 17144
* 13396 17173
= 20884 20875
= 17173 1
+ 20763 51
+ 20766 51
= 20888 1
+ 51 394
+ 10735 20890
+ 10796 246
+ 51 20815
= 20892 20893
+ 20701 8
+ 20701 1
+ 5 20896
= 20895 20897
all 20898
spec 34 10735 2929
spec 20899 51 20900
spec 20894 394 20901
+ 10735 6899
+ 542 51
+ 10796 20904
= 20905 20815
spec 13059 51 13060
refl 20903
law 20908
subst 20906 6899 20890 20907 20909
+ 20766 1
+ 10796 2669
= 20911 20912
+ 20701 5
+ 20914 1
= 20915 20895
all 20916
spec 23 10735 2929
spec 20917 394 20918
spec 20913 51 20919
subst 20889 20903 20891 20910 20920
subst 20889 20891 20764 20902 20921
s 20763
= 1 20888
+ 20763 0
s 20925
+ 20766 0
s 20927
= 20928 208
add0 20763
law 20930
refl 20926
law 20932
subst 20929 20925 20763 20931 20933
addS 20763 0
law 20935
subst 20889 20926 20923 20934 20936
refl 20887
law 20938
subst 20924 20887 20923 20937 20939
= 17173 208
= 17172 1
* 6885 394
* 20890 542
= 20944 1
+ 394 10735
spec 13059 10735 13060
+ 1014 10735
+ 847 10796
+ 1 10796
= 20949 20950
spec 56 394 2929
refl 20948
law 20953
subst 20951 1014 394 20952 20954
* 20890 1
+ 55 1588
= 20956 20957
spec 15656 142 15657
spec 20958 394 20959
subst 20945 20948 20946 20955 20960
subst 20945 20946 20763 20947 20961
= 17172 6628
= 593 1
= 1 6899
= 6899 1
= 6452 208
add0 142
law 20968
refl 15667
law 20970
subst 20967 15666 142 20969 20971
addS 142 0
law 20973
subst 20966 15667 591 20972 20974
refl 6897
law 20976
subst 20965 6897 591 20975 20977
subst 20964 6897 6885 6902 20978
refl 17143
law 20980
subst 20963 591 6885 20979 20981
subst 20942 20943 20763 20962 20982
refl 17144
law 20984
subst 20941 17143 20763 20983 20985
subst 20886 20923 20887 20940 20986
subst 20886 20887 20764 20922 20987
refl 20883
law 20989
subst 20885 17144 20764 20988 20990
= 20627 17178
refl 20623
law 20993
subst 20992 8 13 13418 20994
subst 20762 20883 20765 20991 20995
subst 20762 20765 20661 20882 20996
refl 20624
law 20998
subst 20761 20623 20661 20997 20999
subst 20656 20662 20654 20760 21000
subst 20655 20624 20654 21001 20999
+ 20651 20771
+ 7395 142
+ 20664 21004
+ 17 21005
+ 21006 20774
= 21007 1
+ 6587 20650
+ 20647 21009
+ 1 21010
+ 5 21011
+ 2126 21005
+ 20663 21013
+ 5 21014
+ 17 21015
= 21016 1
+ 5 21010
+ 1 21018
+ 17 21014
+ 5 21020
= 21021 8
= 21020 1
+ 5 21009
+ 20647 21024
+ 17 21013
+ 20663 21026
= 21027 20682
+ 17 20689
+ 2126 25
= 21029 21030
spec 16233 6587 16234
spec 21031 20650 21032
refl 21025
law 21034
subst 21028 21024 20652 21033 21035
+ 17 20682
+ 20663 25
= 21037 21038
spec 16233 20647 16234
spec 21039 21009 21040
subst 21023 21025 20653 21036 21041
refl 21019
law 21043
subst 21022 21018 20653 21042 21044
spec 16233 1 16234
spec 32 21010 21046
subst 21017 21019 20654 21045 21047
+ 20650 20771
+ 5 21049
+ 21005 20774
+ 17 21051
= 21052 25
= 21051 1
+ 6587 20649
+ 20647 21055
+ 1 21056
+ 20648 21057
+ 2126 21004
+ 20663 21059
+ 5 21060
+ 20664 21061
= 21062 1
+ 20648 21056
+ 1 21064
+ 20664 21060
+ 5 21066
= 21067 8
= 21066 1
+ 20648 21055
+ 20647 21070
+ 20664 21059
+ 20663 21072
= 21073 20682
+ 20664 20689
+ 20664 1
+ 2126 21076
= 21075 21077
+ 20702 1
+ 5 21079
= 20705 21080
all 21081
spec 34 20648 2929
spec 21082 6587 21083
spec 21078 20649 21084
refl 21071
law 21086
subst 21074 21070 21009 21085 21087
+ 20664 20682
+ 20663 21076
= 21089 21090
spec 21082 20647 21083
spec 21091 21055 21092
subst 21069 21071 21010 21088 21093
refl 21065
law 21095
subst 21068 21064 21010 21094 21096
+ 20664 8
+ 5 21076
= 21098 21099
spec 21082 1 21083
spec 21100 21056 21101
subst 21063 21065 21011 21097 21102
+ 20649 20771
+ 20648 21104
+ 21004 20774
+ 20664 21106
= 21107 21076
= 21106 1
+ 6587 127
+ 20647 21110
+ 1 21111
+ 1971 21112
+ 2126 142
+ 20663 21114
+ 5 21115
+ 7395 21116
= 21117 1
+ 1971 21111
+ 1 21119
+ 7395 21115
+ 5 21121
= 21122 8
= 21121 1
+ 1971 21110
+ 20647 21125
+ 7395 21114
+ 20663 21127
= 21128 20682
+ 7395 20689
+ 2126 20698
= 21130 21131
+ 8142 8
+ 8142 1
+ 5 21134
= 21133 21135
all 21136
spec 34 1971 2929
spec 21137 6587 21138
spec 21132 127 21139
refl 21126
law 21141
subst 21129 21125 21055 21140 21142
+ 7395 20682
+ 20663 20698
= 21144 21145
spec 21137 20647 21138
spec 21146 21110 21147
subst 21124 21126 21056 21143 21148
refl 21120
law 21150
subst 21123 21119 21056 21149 21151
+ 7395 8
+ 5 20698
= 21153 21154
spec 21137 1 21138
spec 21155 21111 21156
subst 21118 21120 21057 21152 21157
+ 127 20771
+ 1971 21159
+ 142 20774
+ 7395 21161
= 21162 20698
= 21161 1
+ 127 20770
+ 1 21165
+ 142 20773
+ 5 21167
= 21168 8
= 21167 1
+ 127 6587
+ 20647 21171
+ 142 2126
+ 20663 21173
= 21174 20682
spec 12592 6587 12593
refl 21172
law 21177
subst 21175 21171 21110 21176 21178
+ 142 20682
+ 20663 143
= 21180 21181
+ 394 8
+ 5 2518
= 21183 21184
all 21185
spec 34 127 2929
spec 21186 20647 21187
spec 21182 6587 21188
subst 21170 21172 21111 21179 21189
refl 21166
law 21191
subst 21169 21165 21111 21190 21192
spec 21186 1 21187
spec 6892 20770 21194
subst 21164 21166 21112 21193 21195
refl 21160
law 21197
subst 21163 21159 21112 21196 21198
+ 21004 1
+ 7395 143
= 21200 21201
+ 8142 5
+ 21203 1
= 21204 21133
all 21205
spec 23 1971 2929
spec 21206 127 21207
spec 21202 20771 21208
subst 21109 21160 21113 21199 21209
subst 21109 21113 21057 21158 21210
refl 21105
law 21212
subst 21108 21104 21057 21211 21213
+ 21005 1
+ 20664 21200
= 21215 21216
spec 20707 20649 20708
spec 21217 20771 21218
subst 21054 21105 21058 21214 21219
subst 21054 21058 21011 21103 21220
refl 21050
law 21222
subst 21053 21049 21011 21221 21223
+ 21006 1
+ 17 21215
= 21225 21226
spec 16248 20650 16249
spec 21227 20771 21228
subst 21008 21050 21012 21224 21229
subst 21008 21012 20654 21048 21230
+ 20651 19537
+ 21006 20639
= 21233 21225
= 20639 1
* 20764 1
* 20767 5
= 21237 1
* 20763 1
+ 55 21239
* 20766 5
+ 1952 21241
= 21242 1
+ 1 21239
+ 5 21241
= 21245 8
= 21241 1
+ 10994 1588
* 10796 5
+ 21249 10810
= 21250 1
+ 20647 1588
+ 20663 10810
= 21253 20682
= 2719 6628
spec 66 394 2929
spec 21255 1 21256
refl 21252
law 21258
subst 21254 1588 6587 21257 21259
= 21250 13710
= 21249 1
* 142 6587
* 394 2126
= 21264 1
* 4755 394
* 1971 1
* 5 1588
= 21267 21268
spec 85 142 6759
spec 21269 394 21270
* 1620 394
* 1586 542
= 21273 6628
spec 10951 1 10952
refl 21272
law 21276
subst 21274 1620 4755 21275 21277
= 1 21273
spec 16472 1 16473
spec 6775 394 21280
subst 21279 21272 21263 21281 21277
subst 21265 21272 21266 21278 21282
subst 21265 21266 20647 21271 21283
* 394 10810
= 21285 1588
refl 10995
law 21287
subst 21286 1588 6587 21257 21288
* 10796 1
* 394 2719
= 21290 21291
spec 16472 394 16473
spec 21292 1 21293
subst 21262 10995 21263 21289 21294
subst 21262 21263 20647 21284 21295
refl 21248
law 21297
subst 21261 10994 20647 21296 21298
subst 21251 21252 20770 21260 21299
* 20766 1
+ 21290 2719
= 21301 21302
* 20914 1
* 20701 1
+ 21305 59
= 21304 21306
all 21307
spec 80 10735 2929
spec 21308 394 21309
spec 21303 1 21310
subst 21247 21248 20770 21300 21311
refl 21244
law 21313
subst 21246 21239 20770 21312 21314
+ 1 21241
= 21242 21316
refl 21240
law 21318
subst 21317 55 1 15349 21319
subst 21243 21244 20771 21315 21320
* 20767 1
+ 55 21301
= 21322 21323
spec 15656 20763 15657
spec 21324 1 21325
subst 21238 21240 20771 21321 21326
= 20639 64
subst 21328 17144 20764 20988 20642
subst 21235 21236 20771 21327 21329
refl 21232
law 21331
subst 21234 19537 20771 21330 21332
+ 1 20639
= 20645 21334
= 20636 1
= 20636 12591
= 20635 1
= 20635 70
refl 20630
law 21340
subst 21339 17144 20764 20988 21341
subst 21338 20797 20658 20840 21342
refl 20631
law 21344
subst 21337 20630 20658 21343 21345
subst 21336 20685 20651 20719 21346
+ 20631 19537
refl 21348
law 21349
subst 21335 20631 20651 21347 21350
subst 20646 21232 21003 21333 21351
subst 20646 21003 20654 21231 21352
subst 20646 20654 20624 21002 21353
subst 20638 19537 17 20644 21354
subst 20629 20631 542 20634 21355
mp 20625 20626 21356
intro 21357
mp 20622 2929 21358
intro 21359
gen 21360
mp 20616 2929 21361
intro 21362
dne 21363
mp 20613 2929 21364
intro 21365
gen 21366
mp 495 20608 21367
intro 21368
dne 21369
mp 509 20602 21370
intro 21371
intro 21372
intro 21373
gen 21374
gen 21375
gen 21376
gen 21377
gen 21378
mp 519 20595 21379
intro 21380
* 696 752
+ 127 21382
= 21383 1
* 1 9250
* 17 14687
* 1 21386
+ 17 929
+ 5 21388
+ 21387 21389
+ 11047 21390
+ 21385 21391
+ 64 21392
* 5 752
+ 21394 127
* 21395 591
+ 21396 17
= 1 21397
= 21397 1
+ 21387 21388
+ 11047 21400
+ 21385 21401
+ 64 21402
+ 21403 5
* 5 945
* 127 14735
* 5 21406
+ 127 9412
+ 21407 21408
+ 10955 21409
+ 21405 21410
+ 1069 21411
+ 21412 17
= 21413 1
+ 21402 5
+ 64 21415
+ 21411 17
+ 1069 21417
+ 1069 1
= 21418 21419
= 21417 1
+ 21401 5
+ 21385 21422
+ 21410 17
+ 21405 21424
+ 21405 1
= 21425 21426
= 21424 1
+ 21400 5
+ 11047 21429
+ 21409 17
+ 10955 21431
+ 10955 1
= 21432 21433
= 21431 1
+ 21388 5
+ 21387 21436
+ 21408 17
+ 21407 21438
+ 21407 1
= 21439 21440
= 21438 1
+ 5 929
+ 17 21443
+ 127 25
+ 17 128
= 21445 21446
spec 6893 5 6894
spec 21447 929 21448
+ 929 5
+ 17 21450
+ 9412 17
+ 127 21452
= 21453 128
+ 9412 1
+ 1 9412
= 21455 21456
spec 15 929 2929
spec 21457 5 21458
refl 21451
law 21460
subst 21454 21450 21443 21459 21461
+ 21408 1
+ 127 21455
= 21463 21464
spec 6912 929 6913
spec 21465 5 21466
subst 21442 21451 21444 21462 21467
subst 21442 21444 21389 21449 21468
refl 21437
law 21470
subst 21441 21436 21389 21469 21471
+ 21409 1
+ 21407 21463
= 21473 21474
* 142 14827
* 17 21476
+ 21477 5
+ 21478 1
+ 21477 8
= 21479 21480
all 21481
spec 23 21387 2929
spec 21482 21388 21483
spec 21475 5 21484
subst 21435 21437 21390 21472 21485
refl 21430
law 21487
subst 21434 21429 21390 21486 21488
+ 21410 1
+ 10955 21473
= 21490 21491
* 17 10735
+ 21493 5
+ 21494 1
+ 21493 8
= 21495 21496
all 21497
spec 23 11047 2929
spec 21498 21400 21499
spec 21492 5 21500
subst 21428 21430 21391 21489 21501
refl 21423
law 21503
subst 21427 21422 21391 21502 21504
+ 21411 1
+ 21405 21490
= 21506 21507
* 17 2086
+ 21509 5
+ 21510 1
+ 21509 8
= 21511 21512
all 21513
spec 23 21385 2929
spec 21514 21401 21515
spec 21508 5 21516
subst 21421 21423 21392 21505 21517
refl 21416
law 21519
subst 21420 21415 21392 21518 21520
+ 21412 1
+ 1069 21506
= 21522 21523
+ 21450 1
+ 929 8
= 21525 21526
all 21527
spec 23 64 2929
spec 21528 21402 21529
spec 21524 5 21530
subst 21414 21416 21393 21521 21531
= 21397 42
= 21396 1
+ 11047 17
+ 64 21535
* 21536 6829
+ 10955 127
+ 1069 21538
* 21539 6885
= 21540 1
+ 64 21385
+ 21542 21401
+ 1069 21405
+ 21544 1
+ 1069 21426
= 21545 21546
spec 21528 21385 21529
spec 21547 21401 21548
* 64 6829
* 21535 6829
+ 21550 21551
* 1069 6885
* 21538 6885
+ 21553 21554
= 21555 1
+ 21542 21551
+ 21544 21554
= 21558 21545
= 21554 1
+ 11047 21387
+ 21561 21388
+ 10955 21407
+ 21563 1
+ 10955 21440
= 21564 21565
spec 21498 21387 21499
spec 21566 21388 21567
* 11047 6829
* 17 6829
+ 21569 21570
* 10955 6885
* 127 6885
+ 21572 21573
= 21574 1
+ 21561 21570
+ 21563 21573
= 21577 21564
= 21573 1
+ 10509 929
* 127 51
+ 21581 9412
= 21582 21456
refl 21580
law 21584
subst 21583 10509 17 10510 21585
* 127 246
+ 21581 268
= 21587 21588
* 142 8
+ 761 1620
= 21590 21591
all 21592
spec 74 17 2929
spec 21593 51 21594
spec 21589 127 21595
subst 21579 21580 21388 21586 21596
refl 21576
law 21598
subst 21578 21570 21388 21597 21599
+ 1 21573
= 21574 21601
= 21572 1
* 11047 51
* 11047 127
+ 21604 21605
* 10955 51
* 10955 142
+ 21607 21608
= 21609 1
+ 11047 21605
+ 10955 21608
= 21612 21433
= 21608 1
* 929 127
* 1 21615
* 9412 142
* 5 21617
= 21618 59
spec 11106 127 11107
refl 21616
law 21621
subst 21619 21615 21386 21620 21622
* 10955 1
* 5 11104
= 21624 21625
spec 85 929 6759
spec 21626 127 21627
subst 21614 21616 21387 21623 21628
refl 21611
law 21630
subst 21613 21605 21387 21629 21631
+ 1 21608
= 21609 21633
spec 53 11047 2929
refl 21606
law 21636
subst 21634 21604 11047 21635 21637
subst 21610 21611 21561 21632 21638
* 10955 246
+ 21607 21624
= 21640 21641
* 21493 8
* 21493 5
* 21493 1
+ 21644 21645
= 21643 21646
all 21647
spec 74 11047 2929
spec 21648 51 21649
spec 21642 127 21650
subst 21603 21606 21561 21639 21651
refl 21571
law 21653
subst 21602 21569 21561 21652 21654
subst 21575 21576 21562 21600 21655
* 21538 1
+ 21624 268
= 21657 21658
* 21494 1
+ 21645 59
= 21660 21661
all 21662
spec 80 11047 2929
spec 21663 17 21664
spec 21659 6829 21665
subst 21560 21571 21562 21656 21666
subst 21560 21562 21401 21568 21667
refl 21557
law 21669
subst 21559 21551 21401 21668 21670
+ 1 21554
= 21555 21672
= 21553 1
* 64 51
* 64 127
+ 21675 21676
* 1069 51
* 1069 142
+ 21678 21679
= 21680 1
+ 64 21676
+ 1069 21679
= 21683 21419
* 1069 1
* 5 70
= 21685 21686
spec 85 5 6759
spec 21687 127 21688
refl 21682
law 21690
subst 21684 21676 21385 21689 21691
+ 1 21679
= 21680 21693
spec 53 64 2929
refl 21677
law 21696
subst 21694 21675 64 21695 21697
subst 21681 21682 21542 21692 21698
* 1069 246
+ 21678 21685
= 21700 21701
* 929 8
* 929 5
+ 21704 11076
= 21703 21705
all 21706
spec 74 64 2929
spec 21707 51 21708
spec 21702 127 21709
subst 21674 21677 21542 21699 21710
refl 21552
law 21712
subst 21673 21550 21542 21711 21713
subst 21556 21557 21543 21671 21714
* 21539 1
+ 21685 21657
= 21716 21717
* 21450 1
+ 11076 59
= 21719 21720
all 21721
spec 80 64 2929
spec 21722 21535 21723
spec 21718 6829 21724
subst 21541 21552 21543 21715 21725
subst 21541 21543 21403 21549 21726
* 21536 313
* 21539 591
= 21729 21716
refl 21728
law 21731
subst 21730 313 6829 15678 21732
* 1 591
= 21396 21734
= 21395 1
+ 64 11047
+ 21737 17
+ 1069 10955
+ 21739 1
+ 1069 21433
= 21740 21741
spec 21528 11047 21529
spec 21742 17 21743
= 21395 6856
= 21394 1
* 1 21443
* 5 25
+ 1069 59
= 21748 21749
spec 73 5 15946
spec 21750 929 21751
= 21394 59
= 752 1
= 752 42
refl 475
law 21756
subst 21755 378 929 9418 21757
subst 21754 21450 21443 21459 21758
refl 478
law 21760
subst 21753 475 21443 21759 21761
subst 21746 21747 21737 21752 21762
refl 479
law 21764
subst 21745 478 21737 21763 21765
subst 21736 21738 21536 21744 21766
refl 480
law 21768
subst 21735 479 21536 21767 21769
subst 21534 21728 21537 21733 21770
subst 21534 21537 21403 21727 21771
refl 481
law 21773
subst 21533 480 21403 21772 21774
subst 21399 21404 21393 21532 21775
subst 21398 481 21393 21776 21774
+ 21387 21443
+ 11047 21778
+ 21385 21779
+ 64 21780
+ 17 21781
+ 17 9412
+ 21407 21783
+ 10955 21784
+ 21405 21785
+ 1069 21786
+ 127 21787
= 21788 1
+ 17 21780
+ 64 21790
+ 127 21786
+ 1069 21792
= 21793 21419
= 21792 1
+ 17 21779
+ 21385 21796
+ 127 21785
+ 21405 21798
= 21799 21426
= 21798 1
+ 17 21778
+ 11047 21802
+ 127 21784
+ 10955 21804
= 21805 21433
= 21804 1
+ 21387 21444
+ 127 21783
+ 21407 21809
= 21810 21440
refl 21808
law 21812
subst 21811 21444 21389 21449 21813
+ 127 21440
+ 21407 128
= 21815 21816
spec 6893 21387 6894
spec 21817 21443 21818
subst 21807 21808 21390 21814 21819
refl 21803
law 21821
subst 21806 21802 21390 21820 21822
+ 127 21433
+ 10955 128
= 21824 21825
spec 6893 11047 6894
spec 21826 21778 21827
subst 21801 21803 21391 21823 21828
refl 21797
law 21830
subst 21800 21796 21391 21829 21831
+ 127 21426
+ 21405 128
= 21833 21834
spec 6893 21385 6894
spec 21835 21779 21836
subst 21795 21797 21392 21832 21837
refl 21791
law 21839
subst 21794 21790 21392 21838 21840
+ 127 21419
+ 1069 128
= 21842 21843
spec 6893 64 6894
spec 21844 21780 21845
subst 21789 21791 21393 21841 21846
= 21383 128
= 21382 1
+ 1 2246
+ 51 21850
* 21851 21443
+ 5 6755
+ 51 21853
* 21854 21783
= 21855 1
+ 21385 21561
+ 64 21857
+ 21443 21858
+ 21405 21563
+ 1069 21860
+ 21783 21861
= 21862 1
+ 21387 929
+ 11047 21864
+ 21385 21865
+ 64 21866
+ 5 21867
+ 21407 9412
+ 10955 21869
+ 21405 21870
+ 1069 21871
+ 17 21872
= 21873 1
+ 5 21866
+ 64 21875
+ 17 21871
+ 1069 21877
= 21878 21419
= 21877 1
+ 5 21865
+ 21385 21881
+ 17 21870
+ 21405 21883
= 21884 21426
= 21883 1
+ 5 21864
+ 11047 21887
+ 17 21869
+ 10955 21889
= 21890 21433
+ 17 21440
+ 21407 25
= 21892 21893
spec 16233 21387 16234
spec 21894 929 21895
refl 21888
law 21897
subst 21891 21887 21778 21896 21898
+ 17 21433
+ 10955 25
= 21900 21901
spec 16233 11047 16234
spec 21902 21864 21903
subst 21886 21888 21779 21899 21904
refl 21882
law 21906
subst 21885 21881 21779 21905 21907
+ 17 21426
+ 21405 25
= 21909 21910
spec 16233 21385 16234
spec 21911 21865 21912
subst 21880 21882 21780 21908 21913
refl 21876
law 21915
subst 21879 21875 21780 21914 21916
+ 17 21419
+ 1069 25
= 21918 21919
spec 16233 64 16234
spec 21920 21866 21921
subst 21874 21876 21781 21917 21922
+ 929 21858
+ 5 21924
+ 9412 21861
+ 17 21926
= 21927 25
= 21926 1
+ 929 21857
+ 64 21930
+ 9412 21860
+ 1069 21932
= 21933 21419
= 21932 1
+ 929 21561
+ 21385 21936
+ 9412 21563
+ 21405 21938
= 21939 21426
= 21938 1
+ 929 21387
+ 11047 21942
+ 9412 21407
+ 10955 21944
= 21945 21433
spec 21457 21387 21458
refl 21943
law 21948
subst 21946 21942 21864 21947 21949
+ 9412 21433
+ 10955 21455
= 21951 21952
+ 10735 8
+ 10735 1
+ 5 21955
= 21954 21956
all 21957
spec 34 929 2929
spec 21958 11047 21959
spec 21953 21387 21960
subst 21941 21943 21865 21950 21961
refl 21937
law 21963
subst 21940 21936 21865 21962 21964
+ 9412 21426
+ 21405 21455
= 21966 21967
spec 21958 21385 21959
spec 21968 21561 21969
subst 21935 21937 21866 21965 21970
refl 21931
law 21972
subst 21934 21930 21866 21971 21973
+ 9412 21419
+ 1069 21455
= 21975 21976
spec 21958 64 21959
spec 21977 21857 21978
subst 21929 21931 21867 21974 21979
refl 21925
law 21981
subst 21928 21924 21867 21980 21982
+ 21783 1
+ 17 21455
= 21984 21985
spec 16248 929 16249
spec 21986 21858 21987
subst 21863 21925 21868 21983 21988
subst 21863 21868 21781 21923 21989
* 51 21443
* 21850 21443
+ 21991 21992
* 51 21783
* 21853 21783
+ 21994 21995
= 21996 1
+ 21443 21992
+ 21783 21995
= 21999 21984
= 21995 1
+ 21385 21387
+ 21737 22002
+ 21405 21407
+ 21739 22004
= 22005 1
+ 11047 22002
+ 64 22007
+ 10955 22004
+ 1069 22009
= 22010 21419
+ 10955 21426
+ 21405 21433
= 22012 22013
+ 21493 1
+ 5 22015
= 21496 22016
all 22017
spec 34 11047 2929
spec 22018 21385 22019
spec 22014 21387 22020
refl 22008
law 22022
subst 22011 22007 21857 22021 22023
spec 21742 22002 21743
subst 22006 22008 21858 22024 22025
* 2246 21443
+ 21747 22027
* 5 21783
* 6755 21783
+ 22029 22030
= 22031 1
+ 21737 22027
+ 21739 22030
= 22034 21740
= 22030 1
* 2246 5
* 2246 929
+ 22037 22038
* 6755 17
* 6755 9412
+ 22040 22041
= 22042 1
+ 21385 22038
+ 21405 22041
= 22045 21426
= 22041 1
* 127 929
* 1 22048
* 142 9412
* 5 22050
= 22051 59
= 22050 1
* 378 127
* 751 142
= 22055 4755
refl 22054
law 22057
subst 22056 378 929 9418 22058
= 1 22055
* 142 268
= 11034 22061
spec 6776 17 6777
spec 22062 127 22063
subst 22060 22054 22048 22064 22058
subst 22053 22054 21615 22059 22065
subst 22053 21615 21386 21620 22066
refl 22049
law 22068
subst 22052 22048 21386 22067 22069
spec 6758 929 6760
subst 22047 22049 21387 22070 22071
refl 22044
law 22073
subst 22046 22038 21387 22072 22074
+ 1 22041
= 22042 22076
= 22040 1
* 1 163
* 5 161
= 22080 59
refl 22079
law 22082
subst 22081 163 9250 9415 22083
spec 6758 5 6760
subst 22078 22079 21385 22084 22085
refl 22039
law 22087
subst 22077 22037 21385 22086 22088
subst 22043 22044 22002 22075 22089
* 6755 25
+ 22040 6756
= 22091 22092
* 1787 8
* 1787 5
* 1787 1
+ 22095 22096
= 22094 22097
all 22098
spec 74 2246 2929
spec 22099 5 22100
spec 22093 929 22101
subst 22036 22039 22002 22090 22102
refl 22033
law 22104
subst 22035 22027 22002 22103 22105
+ 1 22030
= 22031 22107
refl 22028
law 22109
subst 22108 21747 21737 21752 22110
subst 22032 22033 22003 22106 22111
* 21853 1
+ 59 6756
= 22113 22114
spec 79 2246 20878
spec 22115 21443 22116
subst 22001 22028 22003 22112 22117
subst 22001 22003 21858 22026 22118
refl 21998
law 22120
subst 22000 21992 21858 22119 22121
+ 1 21995
= 21996 22123
= 21994 1
* 51 929
+ 1952 22126
* 51 9412
+ 7602 22128
= 22129 1
+ 5 22126
+ 17 22128
= 22132 25
spec 56 929 2929
refl 22131
law 22135
subst 22133 22126 929 22134 22136
+ 1 22128
= 22129 22138
refl 22127
law 22140
subst 22139 1952 5 15644 22141
subst 22130 22131 21443 22137 22142
* 51 25
+ 7602 55
= 22144 22145
spec 15975 5 15976
spec 22146 929 22147
subst 22125 22127 21443 22143 22148
refl 21993
law 22150
subst 22124 21991 21443 22149 22151
subst 21997 21998 21859 22122 22152
* 21854 1
+ 55 22113
= 22154 22155
spec 15656 21850 15657
spec 22156 21443 22157
subst 21856 21993 21859 22153 22158
subst 21856 21859 21781 21990 22159
* 21851 475
* 21854 752
= 22162 22154
refl 22161
law 22164
subst 22163 475 21443 21759 22165
* 1 752
= 21382 22167
= 696 1
+ 21850 51
+ 21853 51
= 22171 1
+ 51 2246
+ 1 22173
+ 5 246
= 22175 15917
spec 34 1 2929
spec 33 51 22177
spec 22176 2246 22178
+ 2246 51
+ 1 22180
+ 6755 51
+ 5 22182
= 22183 8
+ 6755 1
+ 1 6755
= 22185 22186
spec 15 2246 2929
spec 22187 51 22188
refl 22181
law 22190
subst 22184 22180 22173 22189 22191
+ 21853 1
+ 5 22185
= 22193 22194
spec 22 2246 20757
spec 22195 51 22196
subst 22172 22181 22174 22192 22197
subst 22172 22174 21851 22179 22198
s 21850
= 1 22171
+ 21850 0
s 22202
+ 21853 0
s 22204
= 22205 208
add0 21850
law 22207
refl 22203
law 22209
subst 22206 22202 21850 22208 22210
addS 21850 0
law 22212
subst 22172 22203 22200 22211 22213
refl 22170
law 22215
subst 22201 22170 22200 22214 22216
= 696 208
= 598 1
* 6829 1
* 6885 5
= 22221 1
+ 55 268
+ 1952 761
= 22224 1
+ 1 268
+ 5 761
= 22227 8
refl 22226
law 22229
subst 22228 268 2246 6765 22230
+ 1 761
= 22224 22232
refl 22223
law 22234
subst 22233 55 1 15349 22235
subst 22225 22226 21850 22231 22236
spec 15651 1 15658
subst 22222 22223 21850 22237 22238
= 598 64
refl 318
law 22241
subst 22240 313 6829 15678 22242
subst 22219 22220 21850 22239 22243
refl 474
law 22245
subst 22218 318 21850 22244 22246
subst 22169 22200 22170 22217 22247
subst 22169 22170 21851 22199 22248
refl 476
law 22250
subst 22168 474 21851 22249 22251
subst 21849 22161 21852 22166 22252
subst 21849 21852 21781 22160 22253
refl 477
law 22255
subst 21848 476 21781 22254 22256
subst 21384 21782 21393 21847 22257
subst 21384 21393 481 21777 22258
gen 22259
gen 22260
gen 22261
gen 22262
mp 486 21381 22263
intro 22264
imp 453 20234
all 22266
imp 22267 89
all 22268
imp 22269 89
imp 219 22270
all 22271
spec 22271 1 2929
mp 107 22273 15403
intro 22274
imp 317 20234
all 22276
imp 22277 89
all 22278
imp 22279 89
imp 409 22280
imp 22271 22281
all 22282
imp 9542 464
all 22284
imp 22285 89
all 22286
imp 22287 89
imp 112 22288
ind 22271
s 18389
* 22291 1
* 333 0
s 22293
= 22292 22294
imp 22295 89
all 22296
imp 22297 89
imp 9542 22298
all 22299
spec 22286 0 2929
imp 112 201
imp 1970 22302
spec 10175 0 10176
spec 22303 1 22304
mp 9542 22305 2929
mp 112 22306 12065
mp 195 16502 22307
intro 22308
dne 22309
intro 22310
gen 22311
mp 22300 22301 22312
intro 22313
intro 22314
mp 22289 22290 22315
spec 19496 5 19497
mp 117 22317 19499
mp 409 22318 2929
mp 219 2929 22319
* 17173 17
s 22321
= 20242 22322
imp 22323 89
all 22324
imp 22325 89
imp 9700 22326
all 22327
imp 22328 89
all 22329
imp 22330 89
* 414 5
= 22332 20415
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
all 22337
* 544 5
= 22339 20426
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
imp 786 22346
imp 14846 22347
imp 19150 22348
imp 3159 22349
imp 18384 3793
imp 259 22351
all 22352
* 715 5
s 20451
= 22354 22355
imp 22356 89
all 22357
imp 22358 89
imp 22359 89
all 22360
imp 22361 89
imp 409 22362
imp 11229 22363
imp 22353 22364
imp 11318 22365
all 22366
imp 393 4189
imp 259 22368
all 22369
* 2008 5
* 1043 1
s 22372
= 22371 22373
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
imp 409 22380
imp 405 22381
imp 22370 22382
imp 11355 22383
all 22384
all 22385
spec 430 127 2929
spec 22386 17 22387
spec 22367 17 22388
spec 22350 5 22389
mp 389 22390 2929
mp 401 22391 2929
mp 9490 22392 9492
mp 2029 22393 2929
* 20537 17
s 22395
= 20563 22396
imp 22397 89
all 22398
imp 22399 89
imp 9744 22400
all 22401
imp 22402 89
all 22403
imp 22404 89
* 9702 1
* 19385 17
s 22407
= 22406 22408
imp 22409 89
all 22410
imp 22411 89
imp 10160 22412
all 22413
imp 22414 89
all 22415
imp 22416 89
* 142 22396
+ 22418 17
* 20537 22419
s 22420
= 20563 22421
imp 22422 89
all 22423
imp 22424 89
imp 9744 22425
all 22426
* 17 20415
+ 22428 1
spec 22415 22429 2929
* 2008 1
= 22431 5
imp 22432 89
all 22433
imp 22434 89
s 20639
* 20291 22436
* 127 22436
+ 22438 5
* 17173 22439
s 22440
= 1 22421
* 20537 1
s 22443
* 142 22444
+ 22445 1
* 20537 22446
s 22447
* 20539 22444
= 22448 22449
* 19385 1
s 22451
* 5 22452
+ 22453 1
* 19385 22454
s 22455
* 19385 5
s 22457
* 22458 22452
= 22456 22459
all 22460
spec 441 17173 2929
spec 22461 127 22462
spec 22450 5 22463
refl 22441
law 22465
subst 22442 22441 22437 22464 22466
imp 10373 89
* 20539 22396
= 20563 22469
imp 22470 89
all 22471
imp 22472 89
* 19385 394
s 22474
= 22431 22475
imp 22476 89
all 22477
imp 22478 89
* 22475 5
= 22431 22480
imp 22481 89
all 22482
imp 22483 89
imp 22479 22484
= 20496 17
imp 22486 89
all 22487
imp 22488 89
= 20496 69
imp 22490 89
all 22491
imp 22492 89
imp 22489 22493
all 22494
* 208 542
s 22496
spec 279 22497 2929
spec 22495 20291 22498
spec 22485 22436 22499
= 22406 22475
imp 22501 89
all 22502
imp 22503 89
imp 2973 22504
spec 22505 1 2929
spec 224 142 15062
spec 281 142 11239
mp 9744 22508 2929
mp 3999 22507 22509
mp 22468 22510 2929
mp 760 22506 22511
mp 20567 22500 22512
mp 22473 2929 22513
intro 22514
* 19385 127
s 22516
* 22475 22517
= 22406 22518
imp 22519 89
all 22520
imp 22521 89
subst 1205 1 142 2929 6540
* 3060 1
= 22524 5
imp 22525 89
all 22526
imp 22527 89
* 22436 20291
= 1 22469
* 20539 1
* 1 20539
= 22531 22532
spec 66 20291 2929
spec 22533 22436 22534
refl 22437
law 22536
subst 22530 22437 22529 22535 22537
* 3022 1
= 22539 22396
imp 22540 89
all 22541
imp 22542 89
= 22524 22517
imp 22544 89
all 22545
imp 22546 89
* 22517 5
= 22524 22548
imp 22549 89
all 22550
imp 22551 89
imp 22547 22552
* 2470 896
s 22554
* 22555 1
= 22556 17
imp 22557 89
all 22558
imp 22559 89
= 22556 69
imp 22561 89
all 22562
imp 22563 89
imp 22560 22564
all 22565
spec 279 2845 2929
spec 22566 22436 22567
spec 22553 20291 22568
* 2845 17
= 22570 22436
spec 22541 17 2929
mp 22571 22572 2929
intro 22573
mp 22543 22569 22574
subst 22528 22529 22437 22538 22575
subst 22522 142 1 22523 22576
mp 22473 2929 22577
intro 22578
mp 22468 22515 22579
intro 22580
dne 22581
subst 22435 22437 22441 22467 22582
intro 22583
gen 22584
mp 22427 22430 22585
intro 22586
mp 22417 2929 22587
intro 22588
gen 22589
mp 22335 2929 22590
intro 22591
dne 22592
mp 22405 2929 22593
intro 22594
gen 22595
mp 22338 22394 22596
intro 22597
dne 22598
mp 22331 2929 22599
intro 22600
gen 22601
mp 22269 22320 22602
intro 22603
dne 22604
intro 22605
intro 22606
gen 22607
mp 22283 22316 22608
mp 22272 22275 22609
intro 22610
intro 22611
gen 22612
gen 22613
mp 473 22265 22614
intro 22615
* 17 15451
+ 22617 5
* 127 22618
s 22619
= 22620 1
* 5 1361
* 1 22622
+ 2552 1069
+ 22623 22624
+ 51 22625
s 378
* 22627 15451
= 1 22628
= 22628 1
+ 51 1069
+ 51 2552
* 22631 22632
+ 51 929
* 22634 15485
= 22635 1
+ 22623 1069
+ 22632 22637
* 5 21386
+ 22639 929
+ 15485 22640
= 22641 1
+ 2552 22637
+ 51 22643
+ 9250 22640
+ 51 22645
= 22646 246
+ 22639 1
+ 9250 22648
+ 9250 1
+ 22639 22650
= 22649 22651
+ 945 8
+ 5 15489
= 22653 22654
all 22655
spec 34 2552 2929
spec 22656 22623 22657
spec 22652 1069 22658
refl 22644
law 22660
subst 22647 22643 22625 22659 22661
+ 15485 1
+ 51 22650
= 22663 22664
spec 15919 2552 15920
spec 22665 22637 22666
subst 22642 22644 22626 22662 22667
* 51 22632
* 1069 22632
+ 22669 22670
* 51 15485
* 929 15485
+ 22672 22673
= 22674 1
+ 22632 22670
+ 15485 22673
= 22677 22663
= 22673 1
+ 1069 22623
+ 1 929
= 930 22681
spec 15 1069 2929
spec 22682 22623 22683
* 1069 2552
+ 21678 22685
* 929 51
* 929 9250
+ 22687 22688
= 22689 1
+ 1069 22685
+ 929 22688
= 22692 930
= 22688 1
* 1 1361
* 5 22695
* 5 14687
* 17 22697
= 22698 1
* 64 1361
spec 21687 1361 21688
* 59 1361
* 69 14687
* 1 14687
= 22703 22704
refl 22702
law 22706
subst 22705 59 64 10408 22707
= 1 22703
spec 10970 1 10971
spec 84 1361 22710
subst 22709 22702 22696 22711 22707
subst 22699 22702 22700 22708 22712
subst 22699 22700 22623 22701 22713
* 17 2552
* 5 22715
* 127 9250
* 17 22717
= 22718 70
= 22717 1
* 2552 17
spec 11083 17 11084
* 70 17
* 163 127
= 22724 2246
refl 22723
law 22726
subst 22725 70 2552 10596 22727
= 1 22724
spec 10969 17 11094
subst 22729 22723 22715 22730 22727
subst 22720 22723 22721 22728 22731
subst 22720 22721 22695 22722 22732
refl 22716
law 22734
subst 22719 22715 22695 22733 22735
spec 12722 2552 12723
subst 22694 22716 22696 22736 22737
subst 22694 22696 22623 22714 22738
refl 22691
law 22740
subst 22693 22685 22623 22739 22741
+ 1 22688
= 22689 22743
spec 53 1069 2929
refl 22686
law 22746
subst 22744 21678 1069 22745 22747
subst 22690 22691 22680 22742 22748
* 929 246
+ 22687 11076
= 22750 22751
* 9412 8
+ 10957 11104
= 22753 22754
all 22755
spec 74 1069 2929
spec 22756 51 22757
spec 22752 2552 22758
subst 22679 22686 22680 22749 22759
subst 22679 22680 22637 22684 22760
refl 22676
law 22762
subst 22678 22670 22637 22761 22763
+ 1 22673
= 22674 22765
= 22672 1
* 51 2552
+ 1233 22768
* 51 9250
+ 1233 22770
= 22771 1
+ 51 22768
+ 51 22770
= 22774 246
spec 56 2552 2929
refl 22773
law 22777
subst 22775 22768 2552 22776 22778
+ 1 22770
= 22771 22780
refl 22769
law 22782
subst 22781 1233 51 9303 22783
subst 22772 22773 22632 22779 22784
spec 15971 2552 15977
subst 22767 22769 22632 22785 22786
refl 22671
law 22788
subst 22766 22669 22632 22787 22789
subst 22675 22676 22638 22764 22790
* 22634 1
+ 55 11076
= 22792 22793
spec 15656 1069 15657
spec 22794 22632 22795
subst 22636 22671 22638 22791 22796
subst 22636 22638 22626 22668 22797
* 22631 432
* 22634 15451
= 22800 22792
= 15451 1
+ 2552 51
+ 1 9250
= 22650 22804
spec 15 2552 2929
spec 22805 51 22806
s 2552
= 1 15488
= 15488 1
+ 2552 0
s 22811
= 15504 208
add0 2552
law 22814
refl 22812
law 22816
subst 22813 22811 2552 22815 22817
addS 2552 0
law 22819
subst 22810 22812 22808 22818 22820
refl 22803
law 22822
subst 22809 22803 22808 22821 22823
= 15451 208
refl 432
law 22826
subst 22825 70 2552 10596 22827
subst 22802 22808 22803 22824 22828
subst 22802 22803 22632 22807 22829
refl 22799
law 22831
subst 22801 432 22632 22830 22832
* 1 15451
= 22628 22834
= 22627 1
+ 1069 51
spec 22682 51 22683
+ 929 51
= 1 22839
= 22839 1
+ 1069 0
s 22842
+ 929 0
s 22844
= 22845 208
add0 1069
law 22847
refl 22843
law 22849
subst 22846 22842 1069 22848 22850
addS 1069 0
law 22852
subst 22841 22843 1070 22851 22853
refl 22837
law 22855
subst 22840 22837 1070 22854 22856
= 22627 208
refl 437
law 22859
subst 22858 69 1069 3861 22860
subst 22836 1070 22837 22857 22861
subst 22836 22837 22631 22838 22862
refl 438
law 22864
subst 22835 437 22631 22863 22865
subst 22630 22799 22633 22833 22866
subst 22630 22633 22626 22798 22867
subst 22629 438 22626 22868 22865
+ 22625 51
+ 9250 929
+ 22639 22871
+ 22872 51
= 22873 1
+ 51 22624
+ 22623 22875
+ 22639 246
+ 51 22648
= 22877 22878
* 17 21406
+ 22880 8
+ 22880 1
+ 5 22882
= 22881 22883
all 22884
spec 34 22623 2929
spec 22885 51 22886
spec 22879 22624 22887
+ 22624 51
+ 22623 22889
+ 22871 51
+ 22639 22891
= 22892 22648
= 22891 1
+ 2552 22631
+ 9250 246
= 22896 22664
spec 22656 51 22657
spec 22897 1069 22898
+ 2552 22837
+ 9250 22839
= 22901 22650
refl 22900
law 22903
subst 22902 22837 22631 22838 22904
+ 22871 1
+ 9250 930
= 22906 22907
+ 945 5
+ 22909 1
= 22910 22653
all 22911
spec 23 2552 2929
spec 22912 1069 22913
spec 22908 51 22914
subst 22894 22900 22895 22905 22915
subst 22894 22895 22875 22899 22916
refl 22890
law 22918
subst 22893 22889 22875 22917 22919
+ 22872 1
+ 22639 22906
= 22921 22922
+ 22880 5
+ 22924 1
= 22925 22881
all 22926
spec 23 22623 2929
spec 22927 22624 22928
spec 22923 51 22929
subst 22874 22890 22876 22920 22930
subst 22874 22876 22626 22888 22931
s 22625
= 1 22873
+ 22625 0
s 22935
+ 22872 0
s 22937
= 22938 208
add0 22625
law 22940
refl 22936
law 22942
subst 22939 22935 22625 22941 22943
addS 22625 0
law 22945
subst 22874 22936 22933 22944 22946
refl 22870
law 22948
subst 22934 22870 22933 22947 22949
= 22620 208
= 22619 1
* 1 1069
+ 22953 5
+ 1 22954
* 17 22955
* 5 929
+ 22957 17
+ 5 22958
* 127 22959
= 22960 1
* 17 22954
+ 70 22962
* 127 22958
+ 163 22964
= 22965 1
+ 2552 22962
+ 9250 22964
= 22968 22650
= 22964 1
* 17 22953
+ 22971 69
* 127 22957
+ 22973 378
= 22974 1
+ 22623 69
+ 22639 378
= 22977 22648
refl 22976
law 22979
subst 22978 69 1069 3861 22980
+ 1 378
= 22974 22982
= 22973 1
* 17 1069
* 1 22985
* 5 22048
= 22987 59
= 22048 1
* 1069 17
spec 12722 17 12723
* 69 17
= 22054 2246
refl 22992
law 22994
subst 22993 69 1069 3861 22995
= 1 22054
spec 12732 17 12733
subst 22997 22992 22985 22998 22995
subst 22989 22992 22990 22996 22999
subst 22989 22990 22622 22991 23000
refl 22986
law 23002
subst 22988 22985 22622 23001 23003
* 2552 1069
spec 11083 1069 11084
* 70 1069
* 163 929
= 23008 11047
refl 23007
law 23010
subst 23009 70 2552 10596 23011
= 1 23008
spec 10969 1069 11094
subst 23013 23007 22971 23014 23011
subst 22984 23007 23005 23012 23015
subst 22984 23005 22986 23006 23016
subst 22984 22986 22623 23004 23017
refl 22972
law 23019
subst 22983 22971 22623 23018 23020
subst 22975 22976 22637 22981 23021
+ 22957 1
* 127 23023
+ 22973 268
= 23024 23025
spec 21593 22953 21594
spec 23026 5 23027
subst 22970 22972 22637 23022 23028
refl 22967
law 23030
subst 22969 22962 22637 23029 23031
+ 1 22964
= 22965 23033
refl 22963
law 23035
subst 23034 70 2552 10596 23036
subst 22966 22967 22643 23032 23037
spec 21593 1 21594
spec 20821 22954 23039
subst 22961 22963 22643 23038 23040
subst 22961 22643 22625 22659 23041
= 22619 268
= 22618 1
+ 22954 1
+ 22958 5
= 23046 1
+ 22953 13
+ 22957 8
+ 5 23023
= 23049 23050
* 17 9412
+ 23052 8
+ 23052 1
+ 5 23054
= 23053 23055
all 23056
spec 34 22953 2929
spec 23057 1 23058
spec 23051 5 23059
+ 22953 8
+ 22957 18
= 23062 23023
refl 23061
law 23064
subst 23063 8 13 13418 23065
+ 22958 1
+ 22957 25
= 23067 23068
+ 23052 5
+ 23070 1
= 23071 23053
all 23072
spec 23 22953 2929
spec 23073 5 23074
spec 23069 1 23075
subst 23047 23061 23048 23066 23076
subst 23047 23048 22955 23060 23077
= 22618 13
= 22617 1
* 5 22632
* 17 15485
= 23082 1
+ 5 22953
spec 11743 22953 11744
* 5 2552
+ 15935 23086
* 17 9250
+ 10509 23088
= 23089 1
+ 5 23086
+ 17 23088
= 23092 25
= 23088 1
* 64 17
spec 21687 17 21688
* 59 17
* 69 127
= 23098 2246
refl 23097
law 23100
subst 23099 59 64 10408 23101
= 1 23098
spec 84 17 22710
subst 23103 23097 23086 23104 23101
subst 23094 23097 23095 23102 23105
subst 23094 23095 22953 23096 23106
refl 23091
law 23108
subst 23093 23086 22953 23107 23109
+ 1 23088
= 23089 23111
refl 23087
law 23113
subst 23112 15935 5 6542 23114
subst 23090 23091 23084 23110 23115
spec 20837 2552 20838
subst 23083 23087 23084 23116 23117
subst 23083 23084 22954 23085 23118
= 22617 70
refl 433
law 23121
subst 23120 432 22632 22830 23122
subst 23080 23081 22954 23119 23123
refl 434
law 23125
subst 23079 433 22954 23124 23126
subst 23044 23045 22955 23078 23127
refl 435
law 23129
subst 23043 434 22955 23128 23130
subst 22952 22956 22625 23042 23131
refl 436
law 23133
subst 22951 435 22625 23132 23134
subst 22621 22933 22870 22950 23135
subst 22621 22870 22626 22932 23136
subst 22621 22626 438 22869 23137
gen 23138
gen 23139
gen 23140
mp 442 22616 23141
intro 23142
* 878 5
* 2845 1
s 23145
= 23144 23146
imp 23147 89
all 23148
imp 23149 89
imp 23150 89
all 23151
imp 23152 89
= 58 394
imp 23154 89
all 23155
spec 19149 208 2929
spec 250 1 2929
mp 250 23157 23158
spec 11246 127 11247
+ 208 5
= 23161 17
spec 451 5 2929
+ 6 17
= 23164 1
+ 51 13
+ 183 5
= 1 23167
= 23167 1
+ 6827 5
= 23170 1
+ 51 18
= 23172 246
refl 15917
law 23174
subst 23173 8 13 13418 23175
spec 16335 1 16336
subst 23171 15917 23166 23176 23177
= 23167 13
refl 7
law 23180
subst 23179 6 15652 16389 23181
subst 23169 15916 23166 23178 23182
subst 23168 7 23166 23183 23181
+ 246 5
spec 15918 5 15921
= 23164 42
refl 23161
law 23188
subst 23187 208 246 15356 23189
subst 23165 23185 23166 23186 23190
subst 23165 23166 7 23184 23191
subst 23165 7 17 2929 23192
mp 23162 23163 23193
intro 23194
mp 453 23160 23195
mp 14754 23196 2929
mp 786 23159 23197
* 3037 5
s 22539
= 23199 23200
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
all 23205
imp 23206 89
* 878 1
* 877 877
* 877 23209
s 23210
= 23208 23211
imp 23212 89
all 23213
= 246 877
imp 23215 89
all 23216
imp 23217 89
spec 376 410 2929
= 246 598
imp 23220 89
all 23221
imp 23222 89
imp 259 23223
imp 18346 23224
spec 266 183 2929
spec 23225 394 23226
mp 18342 23227 20393
mp 11318 23228 2929
mp 23218 23219 23229
* 3075 5
s 22524
= 23231 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
* 591 3036
* 15001 23240
+ 23241 5
* 3037 23242
= 23243 23200
imp 23244 89
all 23245
imp 23246 89
* 313 877
* 6109 23248
+ 23249 1
spec 23237 23250 2929
* 878 23250
* 2845 23249
s 23253
= 23252 23254
spec 23245 23249 2929
= 23243 1
* 878 23249
+ 23258 23208
* 3037 23241
+ 23260 23199
= 23261 1
+ 23258 23211
* 3036 3036
* 3036 23264
s 23265
+ 23260 23266
= 23267 1
* 543 23249
s 23269
+ 23258 23270
* 913 23241
s 23272
+ 23260 23273
= 23274 1
+ 878 543
* 23276 23249
s 23277
+ 3037 913
* 23279 23241
s 23280
* 1 23241
s 23282
= 23281 23283
= 1 3022
= 3022 1
+ 313 183
* 23287 542
s 23288
+ 591 313
* 23290 549
s 23291
= 23292 1
+ 877 543
s 23294
= 1 23279
+ 3037 1
+ 3036 1
s 23298
= 23297 23299
spec 11 877 2929
spec 23300 543 23301
refl 23276
law 23303
subst 23296 23276 23295 23302 23304
= 23292 208
* 23290 1
+ 601 318
= 23307 23308
+ 593 5
* 23310 1
+ 19698 59
= 23311 23312
all 23313
spec 80 313 2929
spec 23314 183 23315
spec 23309 542 23316
refl 23289
law 23318
subst 23306 23288 23294 23317 23319
subst 23293 23295 23276 23305 23320
s 6651
= 3022 23322
+ 313 17
s 23324
= 1 23290
addS 313 17
law 23327
refl 23287
law 23329
subst 23326 23287 23325 23328 23330
= 593 208
+ 591 127
= 1 23333
refl 23324
law 23335
subst 23334 23324 142 2929 23336
refl 591
law 23338
subst 23332 142 23324 23337 23339
subst 20964 23325 23287 23331 23340
refl 2845
law 23342
subst 23323 591 23287 23341 23343
subst 23286 23289 23276 23321 23344
subst 23285 2845 23276 23345 23343
refl 23278
law 23347
subst 23284 23276 2845 23346 23348
+ 23258 23269
s 23350
+ 23260 23272
s 23352
= 23353 208
= 1 23280
* 23279 1
* 3037 1
* 913 1
+ 23357 23358
= 23356 23359
+ 3075 5
* 23361 1
* 3075 1
+ 23363 59
= 23362 23364
all 23365
spec 80 878 2929
spec 23366 543 23367
spec 23360 23249 23368
refl 23277
law 23370
subst 23355 23277 23350 23369 23371
refl 23351
law 23373
subst 23354 23350 23277 23372 23374
addS 23258 23269
law 23376
subst 23275 23351 23278 23375 23377
subst 23275 23278 23254 23349 23378
+ 23260 208
= 23267 23380
= 1 23272
= 23272 1
* 183 6109
* 542 23248
* 23384 23385
* 549 23240
* 1 23387
= 23388 23265
* 313 15001
= 1 23390
= 23390 1
* 313 18401
* 591 14992
= 23394 601
refl 23393
law 23396
subst 23395 18401 542 2929 23397
+ 22957 9250
+ 1069 23399
+ 5 23400
= 1 23394
= 23394 1
+ 5 1069
* 6829 23404
* 6885 21388
= 23406 1
+ 23404 23399
+ 21388 1
+ 17 930
= 23409 23410
spec 16248 1069 16249
spec 23411 23399 23412
* 51 23404
* 127 23404
+ 23414 23415
* 51 21388
* 142 21388
+ 23417 23418
= 23419 1
+ 23404 23415
+ 21388 23418
= 23422 23409
= 23418 1
+ 9250 22957
spec 15491 22957 15492
* 127 1069
+ 163 23427
* 142 929
+ 161 23429
= 23430 1
+ 9250 23427
+ 945 23429
= 23433 15489
= 23429 1
* 5 378
* 17 751
= 23437 70
refl 23436
law 23439
subst 23438 378 929 9418 23440
* 9250 17
spec 10966 17 10972
* 163 17
* 161 127
= 23445 2246
refl 23444
law 23447
subst 23446 163 9250 9415 23448
= 1 23445
spec 10981 17 10982
subst 23450 23444 23427 23451 23448
subst 23435 23444 23442 23449 23452
subst 23435 23442 23436 23443 23453
subst 23435 23436 22957 23441 23454
refl 23432
law 23456
subst 23434 23427 22957 23455 23457
+ 1 23429
= 23430 23459
refl 23428
law 23461
subst 23460 163 9250 9415 23462
subst 23431 23432 23425 23458 23463
* 142 25
+ 161 1620
= 23465 23466
* 394 8
+ 1586 1588
= 23468 23469
all 23470
spec 74 127 2929
spec 23471 5 23472
spec 23467 1069 23473
subst 23424 23428 23425 23464 23474
subst 23424 23425 23399 23426 23475
refl 23421
law 23477
subst 23423 23415 23399 23476 23478
+ 1 23418
= 23419 23480
= 23417 1
* 51 1069
+ 1952 23483
+ 7602 22126
= 23485 1
+ 5 23483
+ 17 22126
= 23488 25
spec 56 1069 2929
refl 23487
law 23491
subst 23489 23483 1069 23490 23492
+ 1 22126
= 23485 23494
refl 23484
law 23496
subst 23495 1952 5 15644 23497
subst 23486 23487 23404 23493 23498
spec 22146 1069 22147
subst 23482 23484 23404 23499 23500
refl 23416
law 23502
subst 23481 23414 23404 23501 23503
subst 23420 23421 23408 23479 23504
spec 15651 23404 15658
subst 23407 23416 23408 23505 23506
subst 23407 23408 23401 23413 23507
* 6829 18401
* 6885 14992
= 23510 15649
= 14992 1
* 6827 5
* 6829 17
= 23514 1
+ 1952 69
+ 7602 378
= 23517 1
+ 5 69
+ 17 378
= 23520 25
refl 23519
law 23522
subst 23521 69 1069 3861 23523
= 23517 22982
refl 23516
law 23526
subst 23525 1952 5 15644 23527
subst 23518 23519 23404 23524 23528
= 22220 22223
spec 15656 17 15657
spec 23530 5 23531
subst 23515 23516 23404 23529 23532
= 14992 2552
refl 18401
law 23535
subst 23534 183 6827 6875 23536
subst 23512 23513 23404 23533 23537
refl 23509
law 23539
subst 23511 18401 23404 23538 23540
* 1 14992
= 23394 23542
subst 23543 313 6829 15678 23397
subst 23403 23509 23405 23541 23544
subst 23403 23405 23401 23508 23545
subst 23402 23393 23401 23546 23397
* 6827 15627
+ 17 945
* 6829 23549
= 23550 1
+ 1069 22957
+ 15627 23552
+ 929 23052
+ 23549 23554
= 23555 1
+ 9250 23552
+ 5 23557
+ 945 23554
+ 17 23559
= 23560 25
= 23559 1
+ 1069 23425
+ 945 23052
+ 929 23564
= 23565 930
refl 23563
law 23567
subst 23566 23425 23399 23426 23568
+ 945 930
+ 929 15489
= 23570 23571
+ 2086 8
+ 2086 1
+ 5 23574
= 23573 23575
all 23576
spec 34 9250 2929
spec 23577 1069 23578
spec 23572 22957 23579
subst 23562 23563 23400 23569 23580
refl 23558
law 23582
subst 23561 23557 23400 23581 23583
+ 23549 1
+ 17 15489
= 23585 23586
spec 16248 9250 16249
spec 23587 23552 23588
subst 23556 23558 23401 23584 23589
* 51 15627
* 17 15627
+ 23591 23592
* 51 23549
* 127 23549
+ 23594 23595
= 23596 1
+ 15627 23592
+ 23549 23595
= 23599 23585
= 23595 1
+ 69 23088
* 127 945
+ 378 23603
= 23604 1
+ 1069 23088
+ 929 23603
= 23607 930
= 23603 1
* 1069 127
spec 12722 127 12723
* 378 142
= 23612 4755
refl 23098
law 23614
subst 23613 69 1069 3861 23615
= 1 23612
spec 12732 127 12733
subst 23617 23098 23088 23618 23615
subst 23609 23098 23610 23616 23619
subst 23609 23610 22957 23611 23620
refl 23606
law 23622
subst 23608 23088 22957 23621 23623
+ 1 23603
= 23604 23625
refl 23602
law 23627
subst 23626 69 1069 3861 23628
subst 23605 23606 23552 23624 23629
* 127 25
+ 378 268
= 23631 23632
spec 21593 5 21594
spec 23633 9250 23634
subst 23601 23602 23552 23630 23635
refl 23598
law 23637
subst 23600 23592 23552 23636 23638
+ 1 23595
= 23596 23640
= 23594 1
+ 1952 22770
* 51 945
+ 7602 23644
= 23645 1
+ 5 22770
+ 17 23644
= 23648 25
spec 56 9250 2929
refl 23647
law 23651
subst 23649 22770 9250 23650 23652
+ 1 23644
= 23645 23654
refl 23643
law 23656
subst 23655 1952 5 15644 23657
subst 23646 23647 15627 23653 23658
spec 22146 9250 22147
subst 23642 23643 15627 23659 23660
refl 23593
law 23662
subst 23641 23591 15627 23661 23663
subst 23597 23598 23553 23639 23664
spec 23530 15627 23531
subst 23551 23593 23553 23665 23666
subst 23551 23553 23401 23590 23667
* 6827 6109
* 6829 15001
= 23670 22220
refl 23669
law 23672
subst 23671 6109 15627 15682 23673
* 1 15001
= 23390 23675
refl 23384
law 23677
subst 23676 183 6827 6875 23678
subst 23392 23669 23548 23674 23679
subst 23392 23548 23401 23668 23680
subst 23392 23401 23393 23547 23681
subst 23392 23393 877 23398 23682
subst 23391 23384 877 23683 23678
* 3036 1
= 23685 23265
= 1 23387
= 23387 1
* 542 313
* 23689 877
* 549 591
* 23691 3036
* 1 3036
= 23692 23693
spec 12603 313 12604
refl 23690
law 23696
subst 23694 23689 877 23695 23697
= 1 23692
* 23691 1
* 549 601
= 23700 23701
spec 12629 313 12630
spec 23702 877 23703
subst 23699 23690 23385 23704 23697
subst 23688 23690 23209 23698 23705
refl 23385
law 23707
subst 23687 23385 23209 23706 23708
refl 23210
law 23710
subst 23686 23209 23385 23709 23711
subst 23389 877 23384 23684 23712
* 15001 1
* 913 23714
* 23390 4051
= 23715 23716
* 9054 59
* 598 4145
= 23718 23719
all 23720
* 7516 59
* 2219 70
= 23722 23723
all 23724
all 23725
spec 384 183 2929
spec 23726 542 23727
spec 23721 6109 23728
spec 23717 23248 23729
subst 23383 23386 23210 23713 23730
refl 23269
law 23732
subst 23382 23269 23210 23731 23733
refl 23263
law 23735
subst 23381 23210 23269 23734 23736
subst 23268 23271 23254 23379 23737
+ 23260 1
= 23261 23739
refl 23259
law 23741
subst 23740 23208 23211 2929 23742
subst 23262 23263 23254 23738 23743
+ 23241 1
* 3037 23745
+ 23260 23357
= 23746 23747
* 3075 8
+ 23231 23363
= 23749 23750
all 23751
spec 74 878 2929
spec 23752 23249 23753
spec 23748 1 23754
subst 23257 23259 23254 23744 23755
mp 23255 23256 23756
intro 23757
mp 23247 23251 23758
intro 23759
mp 23239 2929 23760
intro 23761
gen 23762
mp 23214 23230 23763
intro 23764
dne 23765
mp 23207 2929 23766
intro 23767
gen 23768
mp 23156 23198 23769
intro 23770
dne 23771
mp 23153 2929 23772
intro 23773
gen 23774
mp 408 2929 23775
intro 23776
dne 23777
intro 23778
intro 23779
intro 23780
intro 23781
gen 23782
gen 23783
gen 23784
gen 23785
mp 431 23143 23786
intro 23787
* 751 69
= 23789 1
* 127 83
* 127 69
* 142 23792
= 23793 1
* 127 21686
* 161 163
= 1 23796
spec 10981 70 10982
refl 380
law 23799
subst 23797 380 23795 23798 23800
= 23793 1620
= 23792 1
* 17 163
= 1 23804
= 23804 1
= 23804 70
refl 21686
law 23808
subst 23807 70 2552 10596 23809
subst 23806 23086 22953 23107 23810
subst 23805 21686 22953 23811 23809
* 17 64
= 23427 1
* 1 69
= 23436 59
refl 23815
law 23817
subst 23816 69 1069 3861 23818
* 2552 5
spec 11083 5 11084
* 70 5
= 23444 2552
refl 23822
law 23824
subst 23823 70 2552 10596 23825
= 1 23444
spec 10969 5 11094
subst 23827 23822 23813 23828 23825
subst 23814 23822 23820 23826 23829
subst 23814 23820 23815 23821 23830
subst 23814 23815 22953 23819 23831
= 23792 268
refl 83
law 23834
subst 23833 59 64 10408 23835
subst 23803 23813 22953 23832 23836
subst 23803 22953 21686 23812 23837
refl 23791
law 23839
subst 23802 83 21686 23838 23840
subst 23794 23795 380 23801 23841
spec 22062 59 22063
subst 23790 23791 380 23842 23843
gen 23844
gen 23845
gen 23846
gen 23847
mp 385 23788 23848
intro 23849
* 17 1361
s 23851
= 13965 23852
imp 23853 89
all 23854
imp 23855 89
s 59
* 6 23857
= 23858 371
spec 23854 23857 2929
s 64
* 208 23861
* 1 14489
s 23863
= 23862 23864
* 6 5
s 23866
* 3122 23867
= 23868 1
+ 14489 23863
+ 14489 23870
+ 14489 23871
+ 1 23872
+ 1 23873
+ 1 23874
+ 51 23875
+ 51 23876
* 208 14952
s 23878
* 6 1243
s 23880
= 1 23881
= 23881 1
+ 23876 51
+ 369 370
+ 369 23885
+ 369 23886
+ 5 23887
+ 5 23888
+ 5 23889
+ 51 23890
+ 23891 51
= 23892 1
+ 23875 51
+ 51 23894
+ 23890 51
+ 51 23896
= 23897 246
= 23896 1
+ 51 23874
+ 1 23900
spec 22176 23874 22178
+ 23874 51
+ 1 23903
+ 23889 51
+ 5 23905
= 23906 8
= 23905 1
+ 51 23873
+ 1 23909
spec 22176 23873 22178
+ 23873 51
+ 1 23912
+ 23888 51
+ 5 23914
= 23915 8
= 23914 1
+ 51 23872
+ 1 23918
spec 22176 23872 22178
+ 23872 51
+ 1 23921
+ 23887 51
+ 5 23923
= 23924 8
= 23923 1
+ 51 23871
+ 14489 23927
+ 369 246
= 23929 16039
spec 16030 51 16031
spec 23930 23871 23931
+ 23871 51
+ 14489 23933
+ 23886 51
+ 369 23935
= 23936 1249
= 23935 1
+ 51 23870
+ 14489 23939
spec 23930 23870 23931
+ 23870 51
+ 14489 23942
+ 23885 51
+ 369 23944
= 23945 1249
= 23944 1
+ 51 23863
+ 14489 23948
spec 23930 23863 23931
+ 23863 51
+ 14489 23951
+ 370 51
+ 369 23953
= 23954 1249
+ 370 1
+ 1 370
= 23956 23957
spec 15 23863 2929
spec 23958 51 23959
refl 23952
law 23961
subst 23955 23951 23948 23960 23962
+ 23885 1
+ 369 23956
= 23964 23965
+ 1361 5
+ 23967 1
= 23968 16027
all 23969
spec 23 14489 2929
spec 23970 23863 23971
spec 23966 51 23972
subst 23947 23952 23949 23963 23973
subst 23947 23949 23939 23950 23974
refl 23943
law 23976
subst 23946 23942 23939 23975 23977
+ 23886 1
+ 369 23964
= 23979 23980
spec 23970 23870 23971
spec 23981 51 23982
subst 23938 23943 23940 23978 23983
subst 23938 23940 23927 23941 23984
refl 23934
law 23986
subst 23937 23933 23927 23985 23987
+ 23887 1
+ 369 23979
= 23989 23990
spec 23970 23871 23971
spec 23991 51 23992
subst 23926 23934 23928 23988 23993
subst 23926 23928 23918 23932 23994
refl 23922
law 23996
subst 23925 23921 23918 23995 23997
+ 23888 1
+ 5 23989
= 23999 24000
spec 22 23872 20757
spec 24001 51 24002
subst 23917 23922 23919 23998 24003
subst 23917 23919 23909 23920 24004
refl 23913
law 24006
subst 23916 23912 23909 24005 24007
+ 23889 1
+ 5 23999
= 24009 24010
spec 22 23873 20757
spec 24011 51 24012
subst 23908 23913 23910 24008 24013
subst 23908 23910 23900 23911 24014
refl 23904
law 24016
subst 23907 23903 23900 24015 24017
+ 23890 1
+ 5 24009
= 24019 24020
spec 22 23874 20757
spec 24021 51 24022
subst 23899 23904 23901 24018 24023
subst 23899 23901 23876 23902 24024
refl 23895
law 24026
subst 23898 23894 23876 24025 24027
+ 23891 1
+ 51 24019
= 24029 24030
spec 15919 23875 15920
spec 24031 51 24032
subst 23893 23895 23877 24028 24033
s 23876
= 1 23892
+ 23876 0
s 24037
+ 23891 0
s 24039
= 24040 208
add0 23876
law 24042
refl 24038
law 24044
subst 24041 24037 23876 24043 24045
addS 23876 0
law 24047
subst 23893 24038 24035 24046 24048
refl 23884
law 24050
subst 24036 23884 24035 24049 24051
= 23881 208
= 23880 1
* 246 15910
+ 5 369
+ 5 24056
+ 51 24057
* 15652 24058
= 24059 1
+ 1 23871
+ 15910 24061
+ 5 23886
+ 24058 24063
= 24064 1
+ 15909 24061
+ 51 24066
+ 24057 24063
+ 51 24068
= 24069 246
= 24068 1
+ 15908 24061
+ 1 24072
+ 24056 24063
+ 5 24074
= 24075 8
= 24074 1
+ 14489 24061
+ 1 24078
+ 369 24063
+ 5 24080
= 24081 8
spec 16026 23871 16032
refl 24079
law 24084
subst 24082 24078 23873 24083 24085
+ 24056 1
= 24087 16025
spec 22 14489 20757
spec 24088 24061 24089
subst 24077 24079 23874 24086 24090
refl 24073
law 24092
subst 24076 24072 23874 24091 24093
+ 24057 1
+ 5 24087
= 24095 24096
spec 22 15908 20757
spec 24097 24061 24098
subst 24071 24073 23875 24094 24099
refl 24067
law 24101
subst 24070 24066 23875 24100 24102
+ 24058 1
+ 51 24095
= 24104 24105
spec 15919 15909 15920
spec 24106 24061 24107
subst 24065 24067 23876 24103 24108
* 51 15910
* 1 15910
+ 24110 24111
* 51 24058
* 5 24058
+ 24113 24114
= 24115 1
+ 15910 24111
+ 24058 24114
= 24118 24104
= 24114 1
* 1 15909
+ 52 24121
* 5 24057
+ 15935 24123
= 24124 1
+ 1 24121
+ 5 24123
= 24127 8
= 24123 1
* 1 15908
+ 14489 24130
* 5 24056
+ 369 24132
= 24133 1249
* 5 8
+ 369 59
= 24135 24136
spec 73 1 15946
spec 24137 14489 24138
refl 24131
law 24140
subst 24134 24130 23870 24139 24141
spec 24137 15908 24138
subst 24129 24131 23871 24142 24143
refl 24126
law 24145
subst 24128 24121 23871 24144 24146
+ 1 24123
= 24124 24148
refl 24122
law 24150
subst 24149 52 1 15939 24151
subst 24125 24126 24061 24147 24152
spec 15945 15909 15947
subst 24120 24122 24061 24153 24154
refl 24117
law 24156
subst 24119 24111 24061 24155 24157
+ 1 24114
= 24115 24159
= 24113 1
* 51 15909
+ 1233 24162
* 51 24057
+ 1233 24164
= 24165 1
+ 51 24162
+ 51 24164
= 24168 246
= 24164 1
* 51 15908
+ 55 24171
* 51 24056
+ 1952 24173
= 24174 1
+ 1 24171
+ 5 24173
= 24177 8
= 24173 1
* 51 14489
+ 55 24180
* 51 369
+ 1952 24182
= 24183 1
+ 1 24180
+ 5 24182
= 24186 8
spec 56 14489 2929
refl 24185
law 24189
subst 24187 24180 14489 24188 24190
+ 1 24182
= 24183 24192
refl 24181
law 24194
subst 24193 55 1 15349 24195
subst 24184 24185 15908 24191 24196
spec 15975 1 15976
spec 15974 14489 24198
subst 24179 24181 15908 24197 24199
refl 24176
law 24201
subst 24178 24171 15908 24200 24202
+ 1 24173
= 24174 24204
refl 24172
law 24206
subst 24205 55 1 15349 24207
subst 24175 24176 15909 24203 24208
spec 15974 15908 24198
subst 24170 24172 15909 24209 24210
refl 24167
law 24212
subst 24169 24162 15909 24211 24213
+ 1 24164
= 24165 24215
refl 24163
law 24217
subst 24216 1233 51 9303 24218
subst 24166 24167 15910 24214 24219
spec 15971 15909 15977
subst 24161 24163 15910 24220 24221
refl 24112
law 24223
subst 24160 24110 15910 24222 24224
subst 24116 24117 24062 24158 24225
spec 15655 15910 15984
subst 24060 24112 24062 24226 24227
subst 24060 24062 23876 24109 24228
* 246 14952
* 15652 1243
= 24231 15653
refl 24230
law 24233
subst 24232 14952 15910 16000 24234
* 1 1243
= 23880 24236
refl 23878
law 24238
subst 24237 208 246 15356 24239
subst 24054 24230 24055 24235 24240
subst 24054 24055 23876 24229 24241
refl 23879
law 24243
subst 24053 23878 23876 24242 24244
subst 23883 24035 23884 24052 24245
subst 23883 23884 23877 24034 24246
subst 23882 23879 23877 24247 24244
+ 51 246
+ 51 15908
* 24249 24250
+ 51 15652
+ 51 24056
* 24252 24253
= 24254 1
+ 1 24061
+ 51 24256
+ 24250 24257
+ 5 24063
+ 51 24259
+ 24253 24260
= 24261 1
+ 15908 24257
+ 51 24263
+ 24056 24260
+ 51 24265
= 24266 246
= 24265 1
+ 14489 24257
+ 1 24269
+ 369 24260
+ 5 24271
= 24272 8
= 24271 1
+ 14489 24256
+ 51 24275
+ 369 24259
+ 51 24277
= 24278 246
= 24277 1
spec 16026 24061 16032
subst 24280 24079 23874 24086 24281
refl 24276
law 24283
subst 24279 24275 23874 24282 24284
spec 23930 24256 23931
subst 24274 24276 23900 24285 24286
refl 24270
law 24288
subst 24273 24269 23900 24287 24289
spec 24088 24257 24089
subst 24268 24270 23901 24290 24291
subst 24268 23901 23876 23902 24292
refl 24264
law 24294
subst 24267 24263 23876 24293 24295
+ 24253 1
+ 51 24087
= 24297 24298
spec 15919 15908 15920
spec 24299 24257 24300
subst 24262 24264 23877 24296 24301
* 51 24250
* 246 24250
+ 24303 24304
* 51 24253
* 15652 24253
+ 24306 24307
= 24308 1
+ 24250 24304
+ 24253 24307
= 24311 24297
= 24307 1
+ 1 23870
+ 24250 24314
+ 5 23885
+ 24253 24316
= 24317 1
+ 15908 24314
+ 51 24319
+ 24056 24316
+ 51 24321
= 24322 246
= 24321 1
+ 14489 24314
+ 1 24325
+ 369 24316
+ 5 24327
= 24328 8
spec 16026 23870 16032
refl 24326
law 24331
subst 24329 24325 24061 24330 24332
spec 24088 24314 24089
subst 24324 24326 24256 24333 24334
refl 24320
law 24336
subst 24323 24319 24256 24335 24337
spec 24299 24314 24300
subst 24318 24320 24257 24338 24339
* 1 24250
+ 24303 24341
* 5 24253
+ 24306 24343
= 24344 1
+ 24250 24341
+ 24253 24343
= 24347 24297
= 24343 1
+ 52 24130
+ 15935 24132
= 24351 1
+ 1 24130
+ 5 24132
= 24354 8
refl 24353
law 24356
subst 24355 24130 23870 24139 24357
+ 1 24132
= 24351 24359
refl 24350
law 24361
subst 24360 52 1 15939 24362
subst 24352 24353 24314 24358 24363
spec 15945 15908 15947
subst 24349 24350 24314 24364 24365
refl 24346
law 24367
subst 24348 24341 24314 24366 24368
+ 1 24343
= 24344 24370
= 24306 1
+ 1233 24171
+ 1233 24173
= 24374 1
+ 51 24171
+ 51 24173
= 24377 246
refl 24376
law 24379
subst 24378 24171 15908 24200 24380
= 24374 24204
refl 24373
law 24383
subst 24382 1233 51 9303 24384
subst 24375 24376 24250 24381 24385
spec 15971 15908 15977
subst 24372 24373 24250 24386 24387
refl 24342
law 24389
subst 24371 24303 24250 24388 24390
subst 24345 24346 24315 24369 24391
spec 15655 24250 15984
subst 24313 24342 24315 24392 24393
subst 24313 24315 24257 24340 24394
refl 24310
law 24396
subst 24312 24304 24257 24395 24397
+ 1 24307
= 24308 24399
refl 24305
law 24401
subst 24400 24303 24250 24388 24402
subst 24309 24310 24258 24398 24403
* 24252 1
+ 55 15653
= 24405 24406
spec 15656 246 15657
spec 24407 24250 24408
subst 24255 24305 24258 24404 24409
subst 24255 24258 23877 24302 24410
* 208 1
s 24412
* 24249 24413
* 24252 23867
= 24415 24405
= 23867 1
+ 15908 51
+ 24056 51
= 24419 1
+ 1 16002
spec 22176 14489 22178
+ 1 16047
+ 5 16049
= 24424 8
refl 24423
law 24426
subst 24425 16047 16002 16048 24427
spec 24088 51 24089
subst 24420 24423 24421 24428 24429
subst 24420 24421 24250 24422 24430
s 15908
= 1 24419
+ 15908 0
s 24434
+ 24056 0
s 24436
= 24437 208
add0 15908
law 24439
refl 24435
law 24441
subst 24438 24434 15908 24440 24442
addS 15908 0
law 24444
subst 24420 24435 24432 24443 24445
refl 24418
law 24447
subst 24433 24418 24432 24446 24448
= 23867 208
= 23866 1
* 246 1
* 15652 5
= 24453 1
+ 55 14489
+ 1952 369
= 24456 15937
refl 24455
law 24458
subst 24457 55 1 15349 24459
spec 15655 1 15984
subst 24454 24455 15908 24460 24461
= 23866 64
refl 24412
law 24464
subst 24463 208 246 15356 24465
subst 24451 24452 15908 24462 24466
refl 24413
law 24468
subst 24450 24412 15908 24467 24469
subst 24417 24432 24418 24449 24470
subst 24417 24418 24250 24431 24471
refl 24414
law 24473
subst 24416 24413 24250 24472 24474
* 1 23867
= 23868 24476
s 208
= 3122 1
+ 246 51
+ 15652 51
= 24481 1
+ 51 9330
+ 51 15331
= 24484 246
refl 24483
law 24486
subst 24485 9330 246 15330 24487
spec 15918 51 15921
subst 24482 24483 24249 24488 24489
s 246
= 1 24481
+ 246 0
s 24493
+ 15652 0
s 24495
= 24496 208
add0 246
law 24498
refl 24494
law 24500
subst 24497 24493 246 24499 24501
addS 246 0
law 24503
subst 24482 24494 24491 24502 24504
refl 24480
law 24506
subst 24492 24480 24491 24505 24507
= 3122 208
refl 24478
law 24510
subst 24509 208 246 15356 24511
subst 24479 24491 24480 24508 24512
subst 24479 24480 24249 24490 24513
* 24478 24413
refl 24515
law 24516
subst 24477 24478 24249 24514 24517
subst 23869 24414 24251 24475 24518
subst 23869 24251 23877 24411 24519
subst 23869 23877 23879 24248 24520
subst 23865 208 5 13960 24521
mp 23859 23860 24522
intro 24523
mp 23856 2929 24524
intro 24525
gen 24526
mp 211 13953 24527
intro 24528
dne 24529
intro 24530
gen 24531
mp 377 23850 24532
intro 24533
spec 213 1 2929
mp 207 24535 12132
intro 24536
gen 24537
mp 368 24534 24538
intro 24539
imp 346 89
all 24541
= 19517 17
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 646 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
* 208 5
spec 330 24553 2929
spec 24552 17 24554
imp 654 89
all 24556
imp 24557 89
spec 24556 1 2929
imp 19524 654
* 411 1
+ 24561 5
= 24562 542
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
imp 1032 24567
imp 24568 89
imp 24569 1041
all 24570
= 339 549
imp 24572 89
all 24573
imp 24574 89
imp 24575 89
imp 337 24576
imp 24577 89
= 549 348
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 337 24583
imp 24584 89
imp 24578 24585
all 24586
all 24587
spec 359 127 2929
spec 24588 17 24589
spec 24571 5 24590
spec 24560 1 24591
mp 346 24592 2929
mp 355 24559 24593
intro 24594
mp 24558 2929 24595
intro 24596
gen 24597
mp 24542 24555 24598
intro 24599
dne 24600
gen 24601
gen 24602
gen 24603
mp 366 24540 24604
intro 24605
mp 345 2929 19647
intro 24607
dne 24608
mp 337 2929 24609
mp 343 2929 2929
intro 24611
intro 24612
mp 345 2929 24613
intro 24614
dne 24615
spec 494 1 2929
= 1 19660
subst 24618 339 142 2929 19668
subst 5374 339 348 19669 24619
mp 349 24617 24620
intro 24621
mp 496 2929 24622
intro 24623
gen 24624
mp 342 24616 24625
intro 24626
dne 24627
mp 352 24610 24628
intro 24629
intro 24630
gen 24631
gen 24632
gen 24633
gen 24634
mp 360 24606 24635
intro 24636
= 319 183
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
imp 317 24642
imp 24643 89
imp 24644 89
all 24645
imp 24646 89
imp 329 24647
all 24648
= 13966 0
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
imp 13964 24654
imp 24655 89
imp 24656 89
all 24657
imp 24658 89
ind 329
+ 58 0
= 24661 0
imp 24662 89
all 24663
imp 24664 89
imp 24665 89
imp 250 24666
imp 24667 89
spec 24657 0 2929
mp 250 2929 23158
* 208 0
+ 24671 0
= 24672 0
spec 24663 0 2929
* 6 0
+ 24675 0
= 24676 1
mul0 208
law 24678
add0 24671
law 24680
subst 24677 24671 0 24679 24681
mp 24673 24674 24682
intro 24683
mp 24665 24670 24684
intro 24685
mp 24668 24669 24686
intro 24687
mp 24659 24660 24688
+ 601 5
= 24690 313
imp 24691 89
all 24692
imp 24693 89
imp 24694 89
imp 9700 24695
imp 24696 89
imp 24697 89
all 24698
imp 24699 89
mp 323 2929 2929
intro 24701
intro 24702
mp 325 2929 24703
intro 24704
dne 24705
+ 19698 5
= 24707 591
imp 24708 89
all 24709
imp 24710 89
imp 24711 89
imp 9744 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
= 6 313
imp 24718 89
= 8444 591
imp 24720 89
all 24721
imp 24722 89
+ 601 183
= 24724 313
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
imp 24723 24729
imp 24730 89
spec 24715 6 2929
imp 16376 89
imp 24733 15833
imp 7708 24734
spec 225 6 2929
spec 24735 313 24736
mp 16578 24737 2929
mp 24719 24738 2929
mp 24723 2929 24739
+ 318 6
= 24741 183
spec 24726 1 2929
+ 598 183
= 24744 1
s 319
s 19690
= 24747 208
refl 24746
law 24749
subst 24748 319 17 2929 24750
addS 318 5
law 24752
subst 24745 24746 183 24751 24753
mp 24742 24743 24754
intro 24755
mp 24728 24740 24756
intro 24757
mp 24731 24732 24758
intro 24759
mp 24717 2929 24760
intro 24761
+ 601 0
= 24763 313
imp 24764 89
all 24765
imp 24766 89
imp 24767 89
imp 18346 24768
imp 24769 89
spec 24715 0 2929
spec 250 127 2929
mp 18346 2929 24772
* 313 208
+ 24774 0
= 24775 183
spec 24765 208 2929
+ 20101 0
= 24778 1
+ 318 313
= 19948 1
+ 64 1
+ 64 183
= 24782 24783
= 1 591
= 1 183
refl 6
law 24787
subst 24786 6 313 2929 24788
refl 313
law 24790
subst 24785 313 6 24789 24791
+ 58 6
refl 24793
law 24794
subst 24784 6 313 24792 24795
subst 24781 24741 183 24754 24796
mulS 313 1
law 24798
add0 24774
law 24800
subst 24779 24774 24780 24799 24801
subst 24779 24780 183 24797 24802
mp 24776 24777 24803
intro 24804
mp 24767 24773 24805
intro 24806
mp 24770 24771 24807
intro 24808
mp 24717 2929 24809
intro 24810
mp 24719 24762 24811
intro 24812
dne 24813
mp 24717 2929 24814
intro 24815
gen 24816
mp 322 24706 24817
intro 24818
dne 24819
intro 24820
mp 325 2929 19840
intro 24822
dne 24823
mp 317 24821 24824
mp 24700 2929 24825
intro 24826
gen 24827
mp 328 2929 24828
intro 24829
dne 24830
intro 24831
gen 24832
mp 24649 24689 24833
gen 24834
mp 331 24637 24835
intro 24836
imp 15838 298
imp 259 24838
all 24839
imp 24840 302
imp 24841 89
imp 24842 89
imp 259 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 310 24848
all 24849
imp 1479 298
imp 259 24851
all 24852
imp 24853 215
imp 24854 89
imp 24855 89
imp 259 24856
imp 24857 89
imp 24858 89
all 24859
imp 24860 89
ind 310
= 59 183
imp 24863 89
all 24864
imp 24865 89
imp 1479 24866
imp 259 24867
all 24868
imp 117 89
imp 24869 24870
imp 24871 89
imp 24872 89
imp 250 24873
imp 24874 89
spec 24859 208 2929
= 246 0
imp 24877 89
all 24878
imp 24879 89
spec 196 0 2929
spec 13914 1 13915
spec 13913 0 24882
mp 259 24883 2929
mp 1479 24884 2929
mp 24880 24881 24885
intro 24886
dne 24887
intro 24888
intro 24889
gen 24890
mp 24869 2929 24891
mp 117 24892 19499
intro 24893
mp 24872 24670 24894
intro 24895
mp 24875 24876 24896
intro 24897
mp 24861 24862 24898
= 8 591
imp 24900 89
all 24901
imp 24902 89
imp 24903 298
imp 259 24904
all 24905
imp 24906 14781
imp 24907 89
imp 24908 89
imp 259 24909
imp 24910 89
imp 24911 89
all 24912
imp 24913 89
* 5 183
= 246 24915
imp 24916 89
all 24917
imp 24918 89
* 17 313
= 59 24920
imp 24921 89
all 24922
imp 24923 89
imp 15838 24924
imp 259 24925
all 24926
= 128 24915
imp 24928 89
all 24929
imp 24930 89
imp 24931 89
imp 24927 24932
imp 24933 89
imp 24934 89
imp 24919 24935
imp 24936 89
spec 24912 15994 2929
spec 266 1 2929
spec 265 6 24939
mp 259 24940 2929
spec 250 5 2929
mp 13909 24941 24942
mp 24919 2929 24943
imp 24786 89
spec 10494 183 10496
imp 393 446
imp 259 24947
spec 24948 1 2929
mp 259 24949 2929
spec 281 17 11239
spec 224 183 15062
mp 15838 24952 2929
mp 24945 24953 2929
mp 317 24951 24954
mp 294 24950 24955
mp 298 24946 24956
mp 24924 2929 24957
intro 24958
= 64 24915
spec 24922 5 2929
= 2552 24920
subst 1205 1 183 2929 6540
* 1 313
= 318 24964
spec 66 183 2929
spec 24965 5 24966
subst 24962 183 1 24963 24967
mp 24960 24961 24968
intro 24969
mp 24924 2929 24970
intro 24971
mp 24945 24959 24972
intro 24973
dne 24974
intro 24975
intro 24976
gen 24977
mp 24927 2929 24978
= 8 24915
imp 24980 89
all 24981
imp 24982 89
spec 3288 15994 3301
mp 136 24984 2929
spec 289 1 2929
spec 288 6 24986
mp 13909 24987 24942
mp 24983 24985 24988
mp 24931 24979 24989
intro 24990
mp 24934 24944 24991
intro 24992
mp 24937 24938 24993
intro 24994
intro 24995
mp 136 2929 2929
intro 24997
intro 24998
mp 303 2929 24999
intro 25000
dne 25001
mp 136 24996 25002
intro 25003
mp 301 2929 2929
intro 25005
intro 25006
mp 303 2929 25007
intro 25008
dne 25009
mp 301 25004 25010
intro 25011
mp 304 2929 2929
intro 25013
intro 25014
mp 306 2929 25015
intro 25016
dne 25017
mp 304 25012 25018
intro 25019
mp 306 2929 19025
intro 25021
dne 25022
mp 259 25020 25023
intro 25024
mp 307 25025 2929
mp 24914 2929 25026
intro 25027
gen 25028
mp 309 2929 25029
intro 25030
dne 25031
intro 25032
gen 25033
mp 24850 24899 25034
gen 25035
mp 312 24837 25036
intro 25037
+ 10509 1
= 25039 69
imp 25040 89
all 25041
imp 25042 89
= 25 10509
imp 25044 89
all 25045
imp 25046 89
= 128 21581
imp 25048 89
all 25049
imp 25050 89
+ 21581 1
= 25052 5
imp 25053 89
all 25054
imp 25055 89
imp 25056 136
imp 25051 25057
spec 20327 15935 20328
spec 25058 59 25059
= 5 15935
spec 20192 15935 20193
= 1 10509
refl 15935
law 25064
subst 25063 15935 5 6542 25065
mp 25061 25062 25066
mp 25047 25060 25067
= 25052 163
imp 25069 89
all 25070
imp 25071 89
imp 259 25072
imp 9490 25073
= 162 761
imp 25075 89
all 25076
imp 25077 89
imp 123 25078
imp 14846 25079
all 25080
spec 14775 5 14776
spec 25081 51 25082
spec 25074 1 25083
mp 11135 25084 11153
mp 259 25085 2929
mp 25043 25068 25086
intro 25087
gen 25088
gen 25089
mp 290 25038 25090
intro 25091
+ 6855 1
= 25093 15331
imp 25094 89
all 25095
imp 25096 89
= 6910 18
imp 25098 89
all 25099
imp 25100 89
imp 25101 2503
all 25102
spec 181 5 2929
spec 25103 1 25104
spec 179 51 25105
= 184 15331
imp 25107 89
all 25108
imp 25109 89
= 25093 183
imp 25111 89
all 25112
imp 25113 89
+ 6860 1
= 25115 313
imp 25116 89
all 25117
imp 25118 89
= 25115 5
imp 25120 89
all 25121
imp 25122 89
imp 7708 25123
imp 25119 25124
+ 6897 1
= 25126 17
imp 25127 89
all 25128
imp 25129 89
= 25126 5
imp 25131 89
all 25132
imp 25133 89
imp 123 25134
imp 25130 25135
all 25136
spec 140 15331 2929
spec 25137 6 25138
spec 25125 9330 25139
= 15331 6
imp 16378 25123
spec 125 15331 2929
spec 25142 6 25143
subst 24786 6 15652 16389 24788
subst 16378 15652 6 25145 16240
mp 25141 25144 25146
mp 25114 25140 25147
= 7 15331
imp 25149 89
all 25150
imp 25151 89
spec 14600 9330 14601
mp 188 25153 2929
= 208 9330
spec 15324 9330 15325
subst 15332 9330 246 15330 15346
subst 15323 246 9330 25157 15356
mp 25155 25156 25158
mp 25152 25154 25159
mp 25110 25148 25160
mp 25097 25106 25161
intro 25162
gen 25163
gen 25164
mp 283 25092 25165
intro 25166
= 1620 378
imp 25168 89
all 25169
imp 25170 89
* 127 64
= 25172 69
spec 25169 64 2929
* 142 1069
= 25175 1
* 268 5
* 761 17
= 25178 2552
refl 25177
law 25180
subst 25179 268 17 2929 25181
= 1 25178
spec 6772 5 6778
subst 25183 25177 25172 25184 25181
subst 25176 25177 69 25182 25185
mp 25173 25174 25186
intro 25187
mp 25171 2929 25188
intro 25189
gen 25190
mp 271 2929 25191
intro 25192
dne 25193
intro 25194
gen 25195
gen 25196
gen 25197
mp 280 25167 25198
intro 25199
+ 1233 1
= 25201 69
imp 25202 89
all 25203
imp 25204 89
= 25201 5
imp 25206 89
all 25207
imp 25208 89
imp 25209 259
imp 1237 25210
spec 13914 1233 13915
spec 25211 59 25212
= 51 1233
imp 10324 259
spec 125 51 2929
spec 25215 1233 25216
mp 25214 25217 16102
mp 1237 25213 25218
= 25201 163
imp 25220 89
all 25221
imp 25222 89
imp 259 25223
imp 523 25224
= 20373 761
imp 25226 89
all 25227
imp 25228 89
imp 123 25229
imp 389 25230
all 25231
spec 20388 5 20389
spec 25232 51 25233
spec 25225 1 25234
mp 255 25235 2929
mp 259 25236 2929
mp 25205 25219 25237
intro 25238
intro 25239
gen 25240
gen 25241
mp 267 25200 25242
intro 25243
gen 13921
mp 251 25244 25245
intro 25246
= 236 235
= 235 9400
imp 25249 11288
imp 14754 25250
= 9400 236
imp 25252 767
imp 2503 25253
all 25254
spec 241 5 2929
spec 25255 17 25256
spec 25251 1 25257
mp 405 25258 14785
* 127 6
= 1 25260
refl 235
law 25262
subst 25261 235 236 2929 25263
mp 25248 25259 25264
subst 1399 5 17 25265 4716
mp 37 2929 25266
intro 25267
imp 147 9402
imp 3292 9406
all 25270
spec 241 17 2929
spec 25271 5 25272
spec 25269 1 25273
mp 132 25274 2929
mp 237 25275 2929
mp 37 2929 25276
intro 25277
mp 14780 25268 25278
intro 25279
dne 25280
intro 25281
gen 25282
gen 25283
gen 25284
mp 245 25247 25285
intro 25286
= 15994 0
= 142 143
= 1 15666
refl 6575
law 25291
subst 25290 6575 127 11622 25292
subst 25289 0 1 12130 25293
subst 3508 128 17 2929 25294
intro 25295
= 24782 0
= 21419 0
imp 25298 206
spec 233 64 2929
spec 25299 1 25300
+ 1069 5
= 25302 1
= 1 24915
mulS 1 5
law 25305
refl 15994
law 25307
subst 25304 15994 24782 25306 25308
subst 25303 15994 0 2929 25309
mp 25297 25301 25310
mp 206 25296 25311
intro 25312
+ 25260 15994
+ 25260 0
= 25314 25315
+ 1 24915
= 25317 9312
= 24915 0
imp 25318 25319
+ 1 24920
= 25321 13
= 24920 5
imp 25322 25323
all 25324
spec 46 15994 2929
spec 25325 0 25326
spec 25320 25260 25327
* 142 183
+ 25329 24915
= 25330 1
* 128 6
* 6909 183
= 25333 1
* 17 6
* 127 183
= 25336 1
+ 25329 0
= 1 25338
add0 25260
law 25340
refl 25315
law 25342
subst 25339 25315 25260 25341 25343
= 1 25329
refl 25260
law 25346
subst 25345 25260 25335 2929 25347
subst 25337 25260 25315 25344 25348
= 25333 16393
refl 25332
law 25351
subst 25350 128 17 2929 25352
subst 25334 25335 25315 25349 25353
+ 9250 127
+ 64 25355
+ 1 25356
= 1 25333
* 6856 15652
+ 5 142
* 25360 6827
= 25361 1
+ 1 64
+ 25363 25355
+ 23404 1
+ 5 21419
= 25365 25366
spec 22 64 20757
spec 25367 25355 25368
* 1 15652
* 127 15652
+ 25370 25371
* 5 6827
* 142 6827
+ 25373 25374
= 25375 1
+ 25363 25371
+ 23404 25374
= 25378 25365
= 25374 1
+ 127 9250
spec 12592 9250 12593
+ 21581 163
+ 10541 161
= 25384 1
+ 127 163
+ 142 161
= 25387 143
refl 25386
law 25389
subst 25388 163 9250 9415 25390
= 25384 15642
spec 53 127 2929
refl 25383
law 25394
subst 25392 21581 127 25393 25395
subst 25385 25386 25381 25391 25396
* 142 246
+ 10541 1620
= 25398 25399
spec 23471 51 23472
spec 25400 5 25401
subst 25380 25383 25381 25397 25402
subst 25380 25381 25355 25382 25403
refl 25377
law 25405
subst 25379 25371 25355 25404 25406
+ 1 25374
= 25375 25408
= 25373 1
+ 52 64
+ 15935 1069
+ 1 1069
= 25412 25413
refl 25411
law 25415
subst 25414 52 1 15939 25416
spec 15945 5 15947
subst 25410 25411 25363 25417 25418
refl 25372
law 25420
subst 25409 25370 25363 25419 25421
subst 25376 25377 25364 25407 25422
* 25360 1
+ 59 1620
= 25424 25425
spec 79 127 20878
spec 25426 15652 25427
subst 25362 25372 25364 25423 25428
subst 25362 25364 25357 25369 25429
* 6856 6
* 25360 183
= 25432 25424
refl 25431
law 25434
subst 25433 6 15652 16389 25435
spec 12592 1 12593
subst 25350 128 6856 25437 25352
subst 25334 25431 25359 25436 25438
subst 25334 25359 25357 25430 25439
subst 25358 25332 25357 25440 25352
+ 25355 25363
+ 945 142
+ 25443 23404
= 25444 1
+ 64 127
+ 1 25446
+ 9250 25447
+ 1069 142
+ 5 25449
+ 945 25450
= 25451 1
+ 9250 25446
+ 1 25453
+ 945 25449
+ 5 25455
= 25456 8
+ 945 21419
+ 1069 15489
= 25458 25459
spec 23577 64 23578
spec 25460 127 25461
refl 25454
law 25463
subst 25457 25453 25356 25462 25464
spec 23577 1 23578
spec 22655 25446 25466
subst 25452 25454 25357 25465 25467
+ 127 25363
+ 9250 25469
+ 142 23404
+ 945 25471
= 25472 15489
= 25471 1
+ 127 64
+ 1 25475
+ 142 1069
+ 5 25477
= 25478 8
spec 12592 64 12593
refl 25476
law 25481
subst 25479 25475 25446 25480 25482
spec 6892 64 21194
subst 25474 25476 25447 25483 25484
refl 25470
law 25486
subst 25473 25469 25447 25485 25487
+ 25443 1
+ 945 143
= 25489 25490
+ 2086 5
+ 25492 1
= 25493 23573
all 25494
spec 23 9250 2929
spec 25495 127 25496
spec 25491 25363 25497
subst 25445 25470 25448 25488 25498
subst 25445 25448 25357 25468 25499
+ 25355 15994
+ 25443 24915
= 25502 25489
= 24915 1
= 24915 59
subst 25505 6 15652 16389 25308
subst 25504 25370 25363 25419 25506
refl 25501
law 25508
subst 25503 15994 25363 25507 25509
= 25330 25317
= 25329 1
= 25329 1620
subst 25513 6 15652 16389 25347
subst 25512 25371 25355 25404 25514
refl 25314
law 25516
subst 25511 25260 25355 25515 25517
subst 25331 25501 25442 25510 25518
subst 25331 25442 25357 25500 25519
subst 25331 25357 25332 25441 25520
subst 25331 25332 25315 25354 25521
mp 25316 25328 25522
mp 25288 25313 25523
mp 7394 2929 25524
intro 25525
gen 25526
mp 131 2929 25527
intro 25528
dne 25529
intro 25530
intro 25531
gen 25532
gen 25533
gen 25534
mp 242 25287 25535
intro 25536
+ 5 208
= 25538 0
= 208 0
imp 25539 25540
imp 232 25541
all 25542
= 9312 0
imp 25544 2638
ind 232
mp 25545 25546 12126
= 9 0
nz 8
law 25549
s 18
= 25551 1
+ 17 6
= 1 25553
addS 5 1
law 25555
refl 25538
law 25557
subst 25554 25538 9 25556 25558
subst 25552 25538 0 2929 25559
mp 25548 25550 25560
intro 25561
dne 25562
intro 25563
intro 25564
gen 25565
mp 25543 25547 25566
gen 25567
mp 234 25537 25568
intro 25569
spec 7717 1 7718
spec 10174 5 25571
spec 8696 1 8697
mp 123 25573 2929
mp 202 25574 2929
mp 201 25572 25575
mp 219 25576 2929
mp 9353 9354 25577
intro 25578
dne 25579
intro 25580
intro 25581
gen 25582
gen 25583
mp 230 25570 25584
intro 25585
mp 207 24535 2929
spec 1292 1 2929
+ 591 5
= 25589 1
= 1 148
refl 150
law 25592
subst 25591 150 17 2929 25593
subst 1501 17 150 25594 3734
= 25589 143
+ 51 6856
+ 127 208
+ 142 6
= 1 25599
= 25599 1
+ 142 15652
= 25602 1
+ 51 6909
= 25604 246
refl 6888
law 25606
subst 25605 128 6856 25437 25607
+ 142 246
+ 51 143
= 25609 25610
spec 21186 51 21187
spec 25611 1 25612
subst 25603 6888 25597 25608 25613
= 25599 143
refl 25598
law 25616
subst 25615 208 246 15356 25617
subst 25601 6887 25597 25614 25618
subst 25600 25598 25597 25619 25617
+ 6829 1
+ 6885 5
= 25622 1
+ 6885 1
= 25624 25610
spec 15919 127 15920
spec 25625 1 25626
subst 25623 6888 25597 25608 25627
= 25589 13
refl 695
law 25630
subst 25629 313 6829 15678 25631
subst 25590 25621 25597 25628 25632
subst 25590 25597 25598 25620 25633
subst 25596 208 5 13960 25634
subst 25590 150 17 25595 25635
mp 10169 25588 25636
intro 25637
mp 1294 2929 25638
intro 25639
gen 25640
mp 211 25587 25641
intro 25642
dne 25643
mp 10172 2929 25644
intro 25645
= 127 128
subst 25647 0 1 12130 6581
subst 3668 25 5 2929 25648
mp 37 2929 25649
intro 25650
dne 25651
mp 10172 2929 25652
intro 25653
mp 207 25646 25654
intro 25655
dne 25656
mp 10172 2929 25657
intro 25658
gen 25659
mp 122 2929 25660
intro 25661
dne 25662
intro 25663
intro 25664
gen 25665
gen 25666
mp 226 25586 25667
intro 25668
= 8 183
imp 25670 89
all 25671
imp 25672 89
imp 1160 25673
all 25674
imp 221 25675
all 25676
imp 112 89
imp 25678 1479
all 25679
ind 221
mp 112 2929 12065
intro 25682
dne 25683
intro 25684
gen 25685
mp 25680 25681 25686
spec 189 17 14363
spec 14782 1 2929
imp 665 18368
spec 190 17 2929
spec 25690 1 25691
mp 136 25692 2929
subst 3203 208 5 13960 25693
mp 10172 2929 25694
intro 25695
mp 302 25689 25696
mp 294 25688 25697
subst 24903 208 5 13960 25698
mp 11162 2929 25699
intro 25700
gen 25701
mp 211 25587 25702
intro 25703
dne 25704
mp 25673 2929 25705
intro 25706
spec 112 6 2929
subst 15838 0 1 12130 25708
mp 25673 2929 25709
intro 25710
mp 207 25707 25711
intro 25712
dne 25713
intro 25714
gen 25715
intro 25716
gen 25717
mp 25677 25687 25718
mp 222 25669 25719
intro 25720
imp 25540 89
= 6 208
imp 25723 89
all 25724
imp 25725 89
imp 25722 25726
imp 213 25727
all 25728
= 0 208
imp 25730 89
all 25731
imp 25732 89
imp 2647 25733
ind 213
dne 4885
intro 25736
mp 25734 25735 25737
= 208 208
spec 25724 1 2929
refl 208
law 25741
mp 25739 25740 25742
intro 25743
intro 25744
intro 25745
gen 25746
mp 25729 25738 25747
mp 214 25721 25748
intro 25749
mp 201 25572 2929
spec 125 1 2929
spec 124 5 25752
subst 1399 5 1 2929 4716
mp 1205 25753 25754
mp 219 25751 25755
mp 9353 9354 25756
intro 25757
intro 25758
gen 25759
gen 25760
mp 205 25750 25761
intro 25762
nz 1
law 25764
= 25538 12509
+ 1 6
= 25767 9312
= 6 0
imp 25768 25769
+ 1 183
= 25771 13
= 183 5
imp 25772 25773
all 25774
spec 46 208 2929
spec 25775 0 25776
spec 25770 5 25777
= 25553 1
= 1 6574
refl 12509
law 25781
subst 25780 12509 5 12511 25782
subst 23169 5 12509 25783 2929
+ 17 15652
= 25785 1
spec 16229 1 16235
subst 25786 15917 23166 23176 25787
= 25553 25
subst 25789 208 246 15356 25558
subst 25779 22175 23166 25788 25790
subst 25779 23166 7 23184 25791
subst 25779 7 12509 25784 25792
mp 25766 25778 25793
mp 25540 25765 25794
mp 89 2929 25795
intro 25796
gen 25797
mp 194 2929 25798
intro 25799
dne 25800
intro 25801
gen 25802
mp 197 25763 25803
intro 25804
spec 14596 1 2929
+ 313 5
= 25807 208
= 1 150
refl 25
law 25810
subst 25809 25 5 2929 25811
subst 1399 5 25 25812 4716
= 25807 1
+ 51 42
s 25
s 150
= 1 25817
= 25817 1
+ 42 51
+ 12956 51
= 25821 1
+ 1 6827
spec 22176 17 22178
+ 1 6855
+ 5 6860
= 25826 8
refl 25825
law 25828
subst 25827 6855 6827 6859 25829
+ 12956 1
= 25831 16231
spec 22 17 20757
spec 25832 51 25833
subst 25822 25825 25823 25830 25834
subst 25822 25823 25815 25824 25835
s 42
= 1 25821
+ 42 0
s 25839
+ 12956 0
s 25841
= 25842 208
add0 42
law 25844
refl 25840
law 25846
subst 25843 25839 42 25845 25847
addS 42 0
law 25849
subst 25822 25840 25837 25848 25850
refl 25820
law 25852
subst 25838 25820 25837 25851 25853
= 25817 208
refl 25816
law 25856
subst 25855 25 42 12990 25857
subst 25819 25837 25820 25854 25858
subst 25819 25820 25815 25836 25859
subst 25818 25816 25815 25860 25857
+ 6829 5
= 25862 1
+ 51 150
= 25864 246
refl 16228
law 25866
subst 25865 25 42 12990 25867
= 25621 6888
spec 15919 17 15920
spec 25869 1 25870
subst 25863 16228 25815 25868 25871
= 25807 13
refl 184
law 25874
subst 25873 183 6827 6875 25875
subst 25814 16334 25815 25872 25876
subst 25814 25815 25816 25861 25877
subst 25808 25 5 25813 25878
mp 185 25806 25879
intro 25880
mp 14598 2929 25881
intro 25882
gen 25883
mp 122 2929 25884
intro 25885
dne 25886
intro 25887
gen 25888
gen 25889
mp 191 25805 25890
intro 25891
spec 145 1 2929
+ 128 5
= 25894 18
= 6910 128
= 6909 127
imp 25896 25897
= 18584 8
= 18583 5
imp 25899 25900
all 25901
spec 40 128 2929
spec 25902 17 25903
spec 25898 5 25904
+ 6909 17
= 25906 1
+ 1 12956
+ 148 5
= 1 25909
= 25909 1
+ 6822 5
= 25912 1
+ 5 6856
spec 32 127 21046
+ 17 6909
= 25916 25
refl 16231
law 25918
subst 25917 128 6856 25437 25919
+ 6822 1
+ 17 143
= 25921 25922
spec 16248 127 16249
spec 25923 1 25924
subst 25913 16231 25914 25920 25925
subst 25913 25914 25908 25915 25926
= 25909 13
refl 174
law 25929
subst 25928 150 12956 13274 25930
subst 25911 25831 25908 25927 25931
subst 25910 174 25908 25932 25930
+ 6856 5
+ 25360 17
= 25935 1
+ 1 150
+ 5 148
= 25938 8
refl 25937
law 25940
subst 25939 150 12956 13274 25941
+ 25360 1
= 25943 6891
spec 22 127 20757
spec 25944 5 25945
subst 25936 25937 25908 25942 25946
= 25906 42
refl 25894
law 25949
subst 25948 128 6856 25437 25950
subst 25907 25934 25908 25947 25951
subst 25907 25908 174 25933 25952
subst 25907 174 18 2929 25953
mp 25895 25905 25954
mp 129 25893 25955
intro 25956
mp 147 2929 25957
intro 25958
gen 25959
mp 177 2929 25960
intro 25961
dne 25962
intro 25963
gen 25964
gen 25965
gen 25966
mp 182 25892 25967
intro 25968
= 15571 161
imp 25970 89
all 25971
imp 25972 89
= 15583 2326
imp 25974 89
all 25975
imp 25976 89
+ 9250 1620
+ 2326 25978
= 25979 161
spec 25975 25978 2929
+ 945 64
+ 6673 25982
= 25983 2246
= 1 20609
refl 505
law 25986
subst 25985 505 142 2929 25987
subst 11684 142 505 25988 18504
* 20609 5
+ 945 25990
+ 6673 25991
* 20609 1
= 25992 25993
= 1 6909
refl 128
law 25996
subst 25995 128 17 2929 25997
subst 1501 17 128 25998 3734
= 25992 1
+ 9250 2086
+ 6587 26001
+ 64 26002
* 505 128
* 20609 6909
= 1 26005
= 26005 1
+ 5 394
* 26008 6856
+ 17 542
* 26010 25360
= 26011 1
+ 64 9250
+ 6587 2086
+ 26013 26014
+ 1069 945
+ 2126 8189
+ 26016 26017
= 26018 1
+ 9250 26014
+ 64 26020
+ 945 26017
+ 1069 26022
= 26023 21419
+ 945 20689
+ 2126 15489
= 26025 26026
spec 23577 6587 23578
spec 26027 2086 26028
refl 26021
law 26030
subst 26024 26020 26002 26029 26031
+ 26016 1
= 26033 25459
spec 21528 9250 21529
spec 26034 26014 26035
subst 26019 26021 26003 26032 26036
* 5 6856
* 394 6856
+ 26038 26039
* 17 25360
* 542 25360
+ 26041 26042
= 26043 1
+ 26013 26039
+ 26016 26042
= 26046 26033
= 26042 1
+ 1588 2326
+ 10810 6673
= 26050 1
+ 6587 2326
+ 2126 6673
= 26053 20689
spec 21255 127 21256
refl 26052
law 26056
subst 26054 2326 2086 26055 26057
+ 1 6673
= 26050 26059
refl 26049
law 26061
subst 26060 1588 6587 21257 26062
subst 26051 26052 26014 26058 26063
* 542 8
+ 10810 2719
= 26065 26066
spec 13741 1 13742
spec 26067 127 26068
subst 26048 26049 26014 26064 26069
refl 26045
law 26071
subst 26047 26039 26014 26070 26072
+ 1 26042
= 26043 26074
= 26041 1
+ 59 9250
+ 69 945
= 26078 15490
refl 26077
law 26080
subst 26079 59 64 10408 26081
spec 20822 1 20823
spec 72 127 26083
subst 26076 26077 26013 26082 26084
refl 26040
law 26086
subst 26075 26038 26013 26085 26087
subst 26044 26045 26015 26073 26088
* 26010 1
+ 70 2719
= 26090 26091
* 150 1
+ 268 59
= 26093 26094
all 26095
spec 80 5 2929
spec 26096 394 26097
spec 26092 6856 26098
subst 26012 26040 26015 26089 26099
subst 26012 26015 26003 26037 26100
* 26008 128
* 26010 6909
= 26103 26090
refl 26102
law 26105
subst 26104 128 6856 25437 26106
* 1 6909
= 26005 26108
spec 13059 5 13060
refl 26004
law 26111
subst 26109 505 26008 26110 26112
subst 26007 26102 26009 26107 26113
subst 26007 26009 26003 26101 26114
subst 26006 26004 26003 26115 26112
+ 6587 9250
+ 64 26117
+ 2086 26118
+ 2126 945
+ 1069 26120
+ 8189 26121
= 26122 1
+ 2086 26117
+ 64 26124
+ 8189 26120
+ 1069 26126
= 26127 21419
= 26126 1
+ 2086 9250
+ 6587 26130
+ 8189 945
+ 2126 26132
= 26133 20689
+ 8189 1
+ 1 8189
= 26135 26136
spec 15 2086 2929
spec 26137 9250 26138
refl 26131
law 26140
subst 26134 26130 26001 26139 26141
+ 8189 20689
+ 2126 26135
= 26143 26144
+ 8216 8
+ 8216 1
+ 5 26147
= 26146 26148
all 26149
spec 34 2086 2929
spec 26150 6587 26151
spec 26145 9250 26152
subst 26129 26131 26002 26142 26153
refl 26125
law 26155
subst 26128 26124 26002 26154 26156
+ 8189 21419
+ 1069 26135
= 26158 26159
spec 26150 64 26151
spec 26160 26117 26161
subst 26123 26125 26003 26157 26162
* 505 1
+ 9250 26164
+ 2086 26165
+ 8189 25991
= 26167 26135
= 25991 1
+ 64 6587
+ 9250 26170
+ 1069 2126
+ 945 26172
= 26173 1
+ 9250 6587
+ 64 26175
+ 945 2126
+ 1069 26177
= 26178 21419
spec 15491 6587 15492
refl 26176
law 26181
subst 26179 26175 26117 26180 26182
spec 25460 6587 25461
subst 26174 26176 26118 26183 26184
= 25991 15489
= 25990 1
* 26008 1
* 26010 5
= 26189 1
+ 59 1588
+ 69 10810
= 26192 1
+ 64 1588
+ 1069 10810
= 26195 21419
refl 26194
law 26197
subst 26196 1588 6587 21257 26198
= 26192 13710
refl 26191
law 26201
subst 26200 59 64 10408 26202
subst 26193 26194 26170 26199 26203
spec 26092 1 26098
subst 26190 26191 26170 26204 26205
= 25990 64
refl 26164
law 26208
subst 26207 505 26008 26110 26209
subst 26187 26188 26170 26206 26210
refl 26165
law 26212
subst 26186 26164 26170 26211 26213
subst 26169 26171 26118 26185 26214
refl 26166
law 26216
subst 26168 26165 26118 26215 26217
+ 1 25991
= 25992 26219
+ 2326 26165
refl 26221
law 26222
subst 26220 2326 2086 26055 26223
subst 26000 26166 26119 26218 26224
subst 26000 26119 26003 26163 26225
subst 26000 26003 26004 26116 26226
subst 25994 128 17 25999 26227
subst 25984 505 142 25989 26228
mp 25980 25981 26229
intro 26230
mp 25977 2929 26231
intro 26232
gen 26233
mp 131 2929 26234
intro 26235
dne 26236
mp 25973 2929 26237
intro 26238
gen 26239
mp 146 2929 26240
intro 26241
dne 26242
intro 26243
intro 26244
gen 26245
gen 26246
gen 26247
gen 26248
mp 173 25969 26249
intro 26250
+ 6819 1
= 26252 148
imp 26253 89
all 26254
imp 26255 89
+ 2329 1
= 26257 6819
imp 26258 89
all 26259
imp 26260 89
+ 6819 8
= 26262 148
spec 26259 8 2929
+ 2329 18
= 26265 6856
+ 20609 1
= 26265 26267
= 26265 1
+ 5 6882
+ 1 26270
+ 505 128
+ 20609 6909
= 1 26273
= 26273 1
+ 26008 6856
+ 26010 25360
= 26277 1
+ 1 6882
+ 5 26279
spec 32 6882 21046
+ 394 6856
+ 5 26282
+ 542 25360
+ 17 26284
= 26285 25
= 26284 1
+ 1 6819
+ 5 2329
= 26289 8
spec 13059 127 13060
refl 26288
law 26292
subst 26290 6819 6882 26291 26293
+ 549 8
+ 5 4285
= 26295 26296
all 26297
spec 34 394 2929
spec 26298 1 26299
spec 6847 127 26300
subst 26287 26288 26279 26294 26301
refl 26283
law 26303
subst 26286 26282 26279 26302 26304
+ 26010 1
+ 17 2669
= 26306 26307
spec 16248 394 16249
spec 26308 6856 26309
subst 26278 26283 26280 26305 26310
subst 26278 26280 26271 26281 26311
+ 26008 128
+ 26010 6909
= 26314 26306
refl 26313
law 26316
subst 26315 128 6856 25437 26317
+ 1 6909
= 26273 26319
refl 26272
law 26321
subst 26320 505 26008 26110 26322
subst 26275 26313 26276 26318 26323
subst 26275 26276 26271 26312 26324
subst 26274 26272 26271 26325 26322
+ 6882 13
+ 142 542
+ 26328 13396
= 26329 1
+ 1 26008
+ 127 26331
+ 5 26010
+ 142 26333
= 26334 1
+ 127 26008
+ 1 26336
+ 142 26010
+ 5 26338
= 26339 8
+ 142 25
= 26341 25922
spec 21186 5 21187
spec 26342 394 26343
refl 26337
law 26345
subst 26340 26336 26270 26344 26346
spec 6892 26008 21194
subst 26335 26337 26271 26347 26348
+ 394 13
+ 127 26350
+ 542 13396
+ 142 26352
= 26353 143
= 26352 1
+ 1 505
+ 5 20609
= 26357 8
refl 26356
law 26359
subst 26358 505 26008 26110 26360
spec 6847 5 26300
subst 26355 26356 26331 26361 26362
refl 26351
law 26364
subst 26354 26350 26331 26363 26365
+ 26328 1
+ 142 2669
= 26367 26368
= 13467 21183
all 26370
spec 23 127 2929
spec 26371 394 26372
spec 26369 13 26373
subst 26330 26351 26332 26366 26374
subst 26330 26332 26271 26349 26375
+ 6882 8
+ 26328 18
= 26378 26367
refl 26377
law 26380
subst 26379 8 13 13418 26381
+ 1 18
= 26265 26383
refl 26262
law 26385
subst 26384 6819 6882 26291 26386
subst 26269 26377 26327 26382 26387
subst 26269 26327 26271 26376 26388
subst 26269 26271 26272 26326 26389
subst 26268 128 17 25999 26390
subst 26266 505 142 25989 26391
mp 26263 26264 26392
intro 26393
mp 26261 2929 26394
intro 26395
gen 26396
mp 131 2929 26397
intro 26398
dne 26399
mp 26256 2929 26400
intro 26401
gen 26402
mp 146 2929 26403
intro 26404
dne 26405
intro 26406
intro 26407
gen 26408
gen 26409
gen 26410
gen 26411
mp 160 26251 26412
intro 26413
= 6890 17
spec 4094 8 2929
+ 394 18
= 26417 1
= 26417 13
= 1 18583
subst 26420 6909 127 2929 18701
subst 10373 127 6909 26421 17812
+ 1 25360
+ 18583 5
= 1 26424
= 26424 1
+ 18876 5
= 26427 1
+ 5 12591
spec 32 142 21046
+ 17 505
= 26431 25
spec 6836 1 6837
refl 6891
law 26434
subst 26432 143 12591 26433 26435
+ 18876 1
+ 17 2518
= 26437 26438
spec 16248 142 16249
spec 26439 1 26440
subst 26428 6891 26429 26436 26441
subst 26428 26429 26423 26430 26442
= 26424 13
spec 6836 5 6837
refl 6910
law 26446
subst 26444 6909 25360 26445 26447
subst 26426 25943 26423 26443 26448
subst 26425 6910 26423 26449 26447
+ 142 13
+ 394 13396
= 26452 1
+ 5 18583
= 26454 8
refl 26319
law 26456
subst 26455 6909 25360 26445 26457
spec 6848 1 6849
spec 21185 5 26459
subst 26453 26319 26423 26458 26460
= 26417 2518
refl 6890
law 26463
subst 26462 8 13 13418 26464
subst 26418 26451 26423 26461 26465
subst 26418 26423 6910 26450 26466
subst 26419 6909 127 26422 26467
subst 26418 128 17 25999 26468
mp 26415 26416 26469
intro 26470
mp 4096 2929 26471
intro 26472
gen 26473
mp 131 2929 26474
intro 26475
dne 26476
mp 2503 2929 26477
intro 26478
gen 26479
mp 131 2929 26480
intro 26481
dne 26482
intro 26483
intro 26484
gen 26485
gen 26486
gen 26487
mp 141 26414 26488
intro 26489
= 12509 1
spec 121 0 2929
= 6574 1
subst 26493 5 1 2929 12511
mp 26491 26492 26494
intro 26495
intro 26496
gen 26497
gen 26498
mp 126 26490 26499
intro 26500
= 9330 208
spec 115 51 2929
= 1 6
subst 26504 208 246 15356 25742
subst 15333 246 208 26505 15330
mp 26502 26503 26506
intro 26507
gen 26508
mp 118 26501 26509
intro 26510
spec 110 1 2929
mp 3 26512 11819
intro 26513
gen 26514
mp 113 26511 26515
intro 26516
= 9312 1
spec 105 0 2929
mp 26518 26519 15338
intro 26520
gen 26521
mp 108 26517 26522
intro 26523
* 1 0
= 26525 0
spec 100 0 2929
mul0 1
law 26528
mp 26526 26527 26529
intro 26530
gen 26531
mp 103 26524 26532
intro 26533
spec 95 1 2929
mp 56 26535 15349
intro 26536
gen 26537
mp 98 26534 26538
intro 26539
spec 90 51 2929
mp 53 26541 15939
intro 26542
gen 26543
mp 93 26540 26544
intro 26545
* 69 208
* 17 236
= 26547 26548
imp 84 26549
all 26550
* 59 0
* 5 26525
= 26552 26553
ind 84
* 69 0
= 26556 1
= 11610 70
= 1 12112
refl 26525
law 26560
subst 26559 26525 0 26529 26561
refl 12112
law 26563
subst 26558 0 26525 26562 26564
= 1 11610
mul0 5
law 26567
subst 26566 12112 0 26568 26564
subst 9390 12112 26553 26565 26569
mul0 59
law 26571
subst 26557 0 26553 26570 26572
mp 26554 26555 26573
* 378 6
= 26575 1
+ 82 69
* 378 5
+ 26578 378
= 26579 1
+ 83 69
+ 23792 378
= 26582 1
+ 59 5
* 17 26584
+ 69 17
* 127 26586
= 26587 268
= 1 25335
mulS 5 1
law 26590
refl 236
law 26592
subst 26589 236 26584 26591 26593
refl 26585
law 26595
subst 26588 26584 236 26594 26596
= 1 26587
* 127 818
+ 23792 268
= 26599 26600
spec 21593 59 21594
spec 26601 5 26602
subst 26598 26585 26581 26603 26596
subst 26583 26585 26548 26597 26604
= 26579 22982
refl 26577
law 26607
subst 26606 82 83 2929 26608
subst 26580 26581 26548 26605 26609
mulS 69 1
law 26611
subst 26576 26577 26548 26610 26612
intro 26613
gen 26614
mp 26551 26574 26615
gen 26616
gen 26617
mp 87 26546 26618
intro 26619
* 13428 5
= 26621 1
* 1 18
* 5 13428
= 26624 1
+ 2552 64
+ 9250 1069
= 26627 1
+ 70 64
+ 163 1069
= 26630 800
spec 66 1 2929
spec 65 5 26632
refl 26629
law 26634
subst 26631 64 59 26633 26635
= 26627 25413
spec 65 17 26632
refl 26626
law 26639
subst 26637 2552 70 26638 26640
subst 26628 26629 77 26636 26641
* 5 128
+ 9250 59
= 26643 26644
spec 73 17 15946
spec 26645 5 26646
subst 26625 26626 77 26642 26647
* 13428 1
* 1 13428
= 26649 26650
spec 66 18 2929
spec 26651 1 26652
subst 26622 26623 77 26648 26653
gen 26654
gen 26655
gen 26656
mp 81 26620 26657
intro 26658
* 17 25538
+ 69 235
= 26660 26661
imp 72 26662
all 26663
* 5 9312
+ 59 12112
= 26665 26666
ind 72
* 17 12509
= 26669 1
= 69 1
+ 59 0
+ 69 0
= 26673 818
refl 26672
law 26675
subst 26674 0 12112 26569 26676
= 1 26673
add0 59
law 26679
subst 26678 26672 59 26680 26676
subst 26671 26672 26666 26677 26681
= 26669 70
refl 26665
law 26684
subst 26683 9312 1 15338 26685
subst 26670 59 26666 26682 26686
mp 26667 26668 26687
* 127 25553
= 26689 1
* 17 9
* 127 25551
= 26692 1
+ 68 17
* 127 18
+ 26695 127
= 26696 1
+ 71 17
+ 378 163
+ 26699 127
= 26700 1
+ 70 17
+ 69 26702
+ 163 127
+ 378 26704
= 26705 787
mulS 17 1
law 26707
subst 25261 235 26702 26708 25263
refl 26703
law 26710
subst 26706 26702 235 26709 26711
+ 26699 1
+ 378 800
= 26713 26714
+ 11871 1
+ 751 8
= 26716 26717
all 26718
spec 23 69 2929
spec 26719 70 26720
spec 26715 17 26721
subst 26701 26703 26661 26712 26722
= 26696 6856
refl 26694
law 26725
subst 26724 68 71 2929 26726
subst 26697 26698 26661 26723 26727
mulS 17 8
law 26729
subst 26693 26694 26661 26728 26730
= 26689 268
refl 26660
law 26733
subst 26732 25538 9 25556 26734
subst 26690 26691 26661 26731 26735
intro 26736
gen 26737
mp 26664 26688 26738
gen 26739
gen 26740
mp 75 26659 26741
intro 26742
= 236 24553
imp 65 26744
all 26745
= 26525 48
ind 65
= 12112 1
subst 26749 0 48 18209 26529
mp 26747 26748 26750
= 25335 1
= 26586 1
+ 64 5
* 6 17
= 1 26755
spec 62 1 2929
spec 61 5 26757
refl 24553
law 26759
subst 26756 24553 26754 26758 26760
= 26586 42
refl 26584
law 26763
subst 26762 59 64 2929 26764
subst 26753 26754 24553 26761 26765
subst 26752 26584 24553 26766 26591
intro 26767
gen 26768
mp 26746 26751 26769
gen 26770
mp 67 26743 26771
intro 26772
* 6 208
+ 236 208
= 26774 26775
imp 61 26776
all 26777
+ 26525 0
= 24671 26779
ind 61
= 24675 1
+ 12112 0
= 1 26783
add0 26525
law 26785
refl 26779
law 26787
subst 26784 26779 26525 26786 26788
subst 9390 26525 26779 26789 26562
subst 26782 0 26779 26790 24679
mp 26780 26781 26791
* 183 6
= 26793 1
+ 18401 183
= 26795 1
+ 60 6
+ 69 5
+ 26798 183
= 26799 1
+ 60 5
s 26801
+ 26798 17
s 26803
= 26804 1
+ 26584 1
s 26806
+ 26586 5
s 26808
= 26809 1
+ 26584 208
+ 26586 6
= 26812 25767
refl 26811
law 26814
subst 26813 26584 236 26594 26815
= 1 26812
addS 26584 1
law 26818
subst 26817 26811 26807 26819 26815
subst 26810 26811 26775 26816 26820
= 26804 208
+ 26798 1
+ 818 5
= 26823 26824
+ 475 1
+ 787 5
= 26826 26827
all 26828
spec 29 59 2929
spec 26829 1 26830
spec 26825 5 26831
refl 26802
law 26833
subst 26822 26801 26806 26832 26834
subst 26805 26807 26775 26821 26835
addS 60 5
law 26837
subst 26800 26802 26775 26836 26838
= 26795 25771
subst 26840 58 60 2929 24795
subst 26796 26797 26775 26839 26841
mulS 6 1
law 26843
subst 26794 24793 26775 26842 26844
intro 26845
gen 26846
mp 26778 26792 26847
gen 26848
mp 63 26773 26849
intro 26850
* 51 208
= 26852 208
imp 56 26853
all 26854
* 51 0
= 26856 0
ind 56
mul0 51
law 26859
mp 26857 26858 26860
* 51 6
= 26862 1
+ 55 51
+ 1952 51
= 26865 1
+ 55 0
s 26867
+ 1952 0
s 26869
= 26870 1
subst 15348 55 1 2929 15351
= 26870 208
add0 55
law 26874
refl 26868
law 26876
subst 26873 26867 55 26875 26877
subst 26871 15319 208 26872 26878
addS 55 0
law 26880
subst 26866 26868 208 26879 26881
mulS 51 1
law 26883
subst 26863 26864 208 26882 26884
intro 26885
gen 26886
mp 26855 26861 26887
mp 57 26851 26888
intro 26889
= 15935 1
+ 26525 1
+ 12112 5
= 26893 1
= 26893 13
refl 26892
law 26896
subst 26895 26525 0 26529 26897
subst 26894 2 1 11819 26898
mulS 1 0
law 26900
subst 26891 26892 1 26899 26901
gen 26902
mp 54 26890 26903
intro 26904
* 0 208
= 26906 0
imp 49 26907
all 26908
= 1227 0
ind 49
mp 26910 26911 16088
* 0 6
= 26913 1
+ 48 0
+ 11821 0
= 26916 1
add0 48
law 26918
subst 26917 48 0 2929 26919
mulS 0 1
law 26921
subst 26914 26915 0 26920 26922
intro 26923
gen 26924
mp 26909 26912 26925
mp 50 26905 26926
intro 26927
= 128 25
imp 26929 7394
= 143 8
imp 26931 9405
all 26932
spec 40 17 2929
spec 26933 5 26934
spec 26930 1 26935
= 150 1
= 12956 1
spec 14 5 15329
subst 26938 13 8 26939 2929
subst 26937 42 8 26940 12990
mp 36 26936 26941
intro 26942
gen 26943
gen 26944
gen 26945
mp 47 26928 26946
intro 26947
+ 17 208
= 26949 25538
imp 26950 37
imp 38 26951
all 26952
= 12509 9312
imp 26954 119
ind 38
subst 26493 9312 1 15338 2929
subst 768 12509 1 26957 25783
intro 26958
mp 26955 26956 26959
= 25816 9
inj 25 8
law 26962
+ 127 6
= 26964 1
subst 26965 25538 9 25556 2929
= 1 26964
addS 17 1
law 26968
refl 26949
law 26970
subst 26967 26949 25816 26969 26971
subst 25819 26949 9 26966 26972
mp 26961 26963 26973
mp 36 2929 26974
intro 26975
intro 26976
gen 26977
mp 26953 26960 26978
gen 26979
gen 26980
mp 41 26948 26981
intro 26982
+ 127 18
= 26984 1
+ 13428 5
= 26986 1
+ 13396 1
+ 13517 1
= 26989 21446
spec 16248 17 16249
spec 26990 1 26991
= 26986 13
spec 6857 5 6858
refl 19
law 26995
subst 26993 18 13396 26994 26996
subst 26987 26988 31 26992 26997
= 1 26986
+ 13428 1
= 27000 21445
spec 6912 5 6913
spec 27001 1 27002
subst 26999 19 20 27003 26996
subst 26985 19 31 26998 27004
gen 27005
gen 27006
gen 27007
mp 35 26983 27008
intro 27009
+ 17 13
+ 150 17
= 1 27012
spec 6912 1 6913
spec 16247 5 27014
refl 26
law 27016
subst 27013 26 27011 27015 27017
= 26984 128
refl 20
law 27020
subst 27019 8 13 13418 27021
subst 26985 27011 26 27018 27022
subst 26987 20 26 27023 27003
gen 27024
gen 27025
gen 27026
mp 30 27010 27027
intro 27028
+ 18 208
+ 17 25538
= 27030 27031
imp 21 27032
all 27033
+ 8 0
+ 5 9312
= 27035 27036
ind 21
+ 18 0
= 27039 1
= 18 25
= 1 12509
refl 9312
law 27043
subst 27042 9312 1 15338 27044
refl 8
law 27046
subst 27041 1 9312 27045 27047
add0 8
law 27049
subst 27040 8 27036 27048 27050
mp 27037 27038 27051
+ 13428 6
= 27053 1
s 19
s 26986
= 27056 1
s 20
s 26984
= 27059 1
+ 17 9
+ 127 25551
= 27062 128
refl 27061
law 27064
subst 27063 9 25538 25559 27065
= 1 27062
addS 17 8
law 27068
subst 27067 27061 27058 27069 27065
subst 27060 27061 27031 27066 27070
= 27056 208
refl 27055
law 27073
subst 27072 19 20 2929 27074
subst 27057 27058 27031 27071 27075
addS 18 1
law 27077
subst 27054 27055 27031 27076 27078
intro 27079
gen 27080
mp 27034 27052 27081
gen 27082
gen 27083
mp 24 27029 27084
intro 27085
= 25538 23161
imp 14 27087
all 27088
= 9312 2
ind 14
= 1 13457
refl 2
law 27093
subst 27092 2 1 11819 27094
subst 26491 1 2 27095 15338
mp 27090 27091 27096
s 13
= 1 23164
spec 11 1 2929
spec 10 5 27100
subst 27099 23161 27098 27101 23189
= 25551 208
refl 9
law 27104
subst 27103 8 13 2929 27105
subst 25552 27098 23161 27102 27106
subst 25779 9 23161 27107 25556
intro 27108
gen 27109
mp 27089 27097 27110
gen 27111
mp 16 27086 27112
intro 27113
+ 6 208
s 25538
= 27115 27116
imp 10 27117
all 27118
+ 208 0
= 27120 15334
ind 10
+ 6 0
= 27123 1
subst 25723 1 9312 27045 25742
add0 208
law 27126
subst 27124 208 15334 27125 27127
mp 27121 27122 27128
+ 183 6
= 27130 1
s 7
s 23167
= 27133 1
s 9
s 25551
= 27136 208
refl 27135
law 27138
subst 27137 9 25538 25559 27139
= 27133 208
refl 27132
law 27142
subst 27141 7 9 2929 27143
subst 27134 27135 27116 27140 27144
addS 6 1
law 27146
subst 27131 27132 27116 27145 27147
intro 27148
gen 27149
mp 27119 27129 27150
gen 27151
mp 12 27114 27152
intro 27153
+ 0 208
= 27155 208
imp 3 27156
all 27157
= 16083 0
ind 3
mp 27159 27160 16085
+ 0 6
= 27162 1
s 2
s 13457
= 27165 208
refl 27164
law 27167
subst 27166 2 1 2929 27168
addS 0 1
law 27170
subst 27163 27164 208 27169 27171
intro 27172
gen 27173
mp 27158 27161 27174
mp 4 27154 27175"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 9
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 13 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 13 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 9 result16
    (link Peanis.Theory.pa target part16.rest 4 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))))) :=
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
