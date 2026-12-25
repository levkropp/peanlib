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
= 374 4
imp 626 10
all 627
imp 628 10
imp 378 514
imp 629 630
all 631
imp 410 514
imp 378 633
imp 632 634
all 635
all 636
all 637
imp 638 10
imp 625 639
imp 640 10
imp 641 10
imp 614 642
imp 643 10
imp 644 10
imp 525 645
imp 646 10
imp 647 10
imp 507 648
imp 649 10
imp 650 10
imp 472 651
imp 652 10
imp 653 10
imp 435 654
imp 655 10
imp 656 10
imp 416 657
imp 658 10
imp 659 10
imp 391 660
imp 661 10
imp 662 10
imp 283 663
imp 664 10
imp 665 10
imp 81 666
imp 667 10"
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
imp 527 1830
all 1952
imp 1953 1812
all 1954
all 1955
all 1956
imp 1957 89
imp 1951 1958
imp 1959 89
imp 1960 89
imp 1945 1961
imp 1962 89
imp 1963 89
imp 1463 1964
imp 1965 89
imp 1966 89
imp 1442 1967
imp 1968 89
imp 1969 89
imp 1200 1970
imp 1971 89
imp 1972 89
imp 1150 1973
imp 1974 89
imp 1975 89
imp 1131 1976
imp 1977 89
imp 1978 89
imp 1110 1979
imp 1980 89
imp 1981 89
imp 1013 1982
imp 1983 89
hyp
mp 746 1985 1985
mp 1013 1985 1985
mp 1110 1985 1985
mp 1131 1985 1985
mp 1150 1985 1985
mp 1200 1985 1985
mp 1442 1985 1985
mp 1463 1985 1985
mp 1945 1985 1985
mp 1951 1985 1985
mp 1957 1995 1985
intro 1996
mp 1960 1994 1997
intro 1998
mp 1963 1993 1999
intro 2000
mp 1966 1992 2001
intro 2002
mp 1969 1991 2003
intro 2004
mp 1972 1990 2005
intro 2006
mp 1975 1989 2007
intro 2008
mp 1978 1988 2009
intro 2010
mp 1981 1987 2011
intro 2012
mp 1984 1986 2013
intro 2014
intro 2015
spec 1952 1 1985
mp 446 2017 1985
mp 298 2018 1985
intro 2019
intro 2020
intro 2021
gen 2022
gen 2023
gen 2024
mp 1957 2016 2025
intro 2026
= 127 208
imp 2028 89
all 2029
spec 213 17 1985
= 0 17
= 0 1
imp 2033 89
imp 259 2034
spec 204 0 1985
spec 2035 17 2036
mp 523 2037 1985
refl 17
law 2039
subst 1501 17 0 1985 2040
mp 2032 2038 2041
intro 2042
mp 1760 2031 2043
* 127 208
= 2045 235
= 127 17
imp 2046 2047
* 142 208
= 2049 236
= 142 5
imp 2050 2051
all 2052
spec 244 17 1985
spec 2053 5 2054
spec 2048 1 2055
= 268 70
* 127 142
= 2058 1
* 5 127
= 751 1
* 1 142
= 1620 2062
spec 66 127 1985
spec 2063 5 2064
subst 2061 163 2060 2065 1985
= 1 751
spec 2063 17 2064
refl 378
law 2069
subst 2067 378 929 2068 2070
subst 2059 378 2060 2066 2071
subst 2057 127 208 1985 2072
mp 237 2056 2073
mp 37 1985 2074
intro 2075
gen 2076
mp 2030 2044 2077
intro 2078
dne 2079
intro 2080
intro 2081
gen 2082
gen 2083
gen 2084
mp 1951 2027 2085
intro 2086
* 183 720
s 2088
= 7 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 5
= 896 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
= 1620 5
imp 2103 89
all 2104
imp 2105 89
+ 593 1
* 6 549
s 2108
= 2107 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 394
= 720 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2122 89
imp 453 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2106 2128
imp 2102 2129
all 2130
imp 393 2131
all 2132
* 591 549
s 2134
= 7 2135
imp 2136 89
all 2137
imp 2138 89
* 1 2135
+ 2140 5
= 720 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2139 2146
imp 2147 89
* 6 542
s 2149
= 592 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 142
= 549 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 760 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 1154 2169
imp 2148 2170
= 128 127
imp 2172 89
all 2173
imp 2174 89
spec 2132 17 1985
spec 107 17 1985
mp 2175 2176 2177
spec 2171 1 2178
mp 1068 2179 1985
mp 944 2180 1985
intro 2181
s 183
* 2183 720
s 2184
= 7 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 5
= 896 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 317 2123
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2106 2203
imp 2198 2204
all 2205
imp 786 2206
imp 2132 2207
all 2208
= 2 127
imp 2210 89
all 2211
imp 2212 89
* 51 549
s 2214
= 7 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 5
= 720 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
= 7 0
imp 2229 89
all 2230
imp 2231 89
imp 2232 2164
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 1154 2237
imp 2228 2238
all 2239
imp 2213 2240
ind 2132
= 268 51
imp 2243 89
all 2244
imp 2245 89
spec 1475 17 1985
mp 1867 2247 1985
= 846 2215
imp 2249 89
all 2250
imp 2251 89
+ 2220 51
= 720 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
* 51 720
s 2261
= 184 2262
imp 2263 89
all 2264
imp 2265 89
* 1 2262
+ 2267 17
= 896 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2266 2273
imp 2274 89
= 7 2262
imp 2276 89
all 2277
imp 2278 89
+ 2267 5
= 896 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 2287 119
imp 2275 2288
* 51 896
s 2290
= 184 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 17
= 903 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
= 7 2291
imp 2305 89
all 2306
imp 2307 89
+ 2296 5
= 903 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2308 2314
imp 2315 89
imp 2316 119
imp 2304 2317
all 2318
* 313 903
s 2320
= 184 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 17
= 949 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
= 7 2321
imp 2335 89
all 2336
imp 2337 89
+ 2326 5
= 949 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 119
imp 2334 2347
all 2348
all 2349
= 956 492
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 490 2355
imp 2356 89
= 956 647
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 646 2362
imp 2363 89
imp 2364 119
imp 2357 2365
all 2366
all 2367
all 2368
spec 660 549 1985
spec 2369 542 2370
spec 2350 0 2371
spec 2319 1 2372
spec 2289 51 2373
mp 2228 2374 1985
mp 2260 2375 1985
subst 2106 1 51 2376 1985
mp 2246 2248 2377
intro 2378
dne 2379
intro 2380
intro 2381
gen 2382
intro 2383
mp 2241 2242 2384
= 7 898
imp 2386 89
all 2387
imp 2388 89
+ 904 5
= 903 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
imp 2397 89
all 2398
* 183 903
s 2400
= 7 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 5
= 949 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
= 956 348
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 337 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
all 2427
spec 365 720 1985
spec 2428 549 2429
spec 2417 5 2430
= 7 591
imp 2432 89
all 2433
imp 2434 89
s 542
+ 2436 1
* 6 720
s 2438
= 2437 2439
imp 2440 89
all 2441
imp 2442 89
* 1 2439
+ 2444 542
= 896 2445
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 2443 2450
imp 2451 89
imp 2452 89
imp 2435 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
* 591 720
s 2459
= 7 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 5
= 896 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
all 2474
* 183 896
s 2476
= 7 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 5
= 903 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
= 949 348
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 337 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
all 2503
spec 365 549 1985
spec 2504 542 2505
spec 2493 17 2506
= 7 593
imp 2508 89
all 2509
imp 2510 89
s 549
+ 2512 1
* 6 896
s 2514
= 2513 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 549
= 903 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 89
imp 2511 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
* 542 1
= 2535 5
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 760 2529
imp 2541 89
imp 2542 89
all 2543
= 2535 17
imp 2545 89
all 2546
imp 2547 89
* 591 903
s 2549
= 184 2550
imp 2551 89
all 2552
imp 2553 89
* 1 2550
+ 2555 17
= 949 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2554 2561
imp 2562 89
* 593 949
s 2564
= 7 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 5
= 956 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
* 549 1
= 2579 5
imp 2580 89
all 2581
imp 2582 89
= 7 542
imp 2584 89
all 2585
imp 2586 89
s 720
+ 2588 1
* 6 903
s 2590
= 2589 2591
imp 2592 89
all 2593
imp 2594 89
* 1 2591
+ 2596 720
= 949 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 2595 2602
imp 2603 89
imp 2604 89
imp 2587 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2583 2610
imp 2578 2611
= 143 549
imp 2613 89
all 2614
imp 2615 89
= 592 549
imp 2617 89
all 2618
imp 2619 89
= 143 591
imp 2621 89
all 2622
imp 2623 89
+ 394 1
= 2625 593
imp 2626 89
all 2627
imp 2628 89
= 2107 5
imp 2630 89
all 2631
imp 2632 89
= 2625 5
imp 2634 89
all 2635
imp 2636 89
imp 2633 2637
imp 2629 2638
+ 542 1
= 2640 17
imp 2641 89
all 2642
imp 2643 89
= 2640 5
imp 2645 89
all 2646
imp 2647 89
imp 123 2648
imp 2644 2649
all 2650
spec 140 127 1985
spec 2651 313 2652
spec 2639 542 2653
spec 117 127 1985
mp 2624 2654 2655
mp 2620 2656 1985
mp 2616 1985 2657
spec 2612 5 2658
mp 2563 2659 1985
= 2535 1069
imp 2661 89
all 2662
imp 2663 89
imp 2540 2548
imp 2664 2665
imp 2665 2664
imp 2667 89
imp 2666 2668
= 846 542
imp 2670 89
all 2671
imp 2672 89
= 59 549
imp 2674 89
all 2675
imp 2676 89
= 1 542
imp 1204 2678
imp 2677 2679
all 2680
imp 2681 89
imp 2673 2682
imp 2683 89
= 846 549
imp 2685 89
all 2686
imp 2687 89
= 59 720
imp 2689 89
all 2690
imp 2691 89
= 1 549
imp 1204 2693
imp 2692 2694
all 2695
imp 2696 89
imp 2688 2697
imp 2698 89
= 2579 69
imp 2700 89
all 2701
imp 2702 89
= 2579 17
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2708 2583
imp 2703 2709
imp 2709 2703
imp 2711 89
imp 2710 2712
imp 2713 89
imp 2699 2714
= 846 720
imp 2716 89
all 2717
imp 2718 89
= 59 896
imp 2720 89
all 2721
imp 2722 89
= 1 720
imp 1204 2724
imp 2723 2725
all 2726
imp 2727 89
imp 2719 2728
imp 2729 89
* 720 1
= 2731 69
imp 2732 89
all 2733
imp 2734 89
= 2731 17
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
= 2731 5
imp 2741 89
all 2742
imp 2743 89
imp 2740 2744
imp 2735 2745
imp 2745 2735
imp 2747 89
imp 2746 2748
imp 2749 89
imp 2730 2750
all 2751
spec 1877 394 1985
spec 2752 1 2753
spec 2715 5 2754
mp 2684 2755 1985
mp 2666 1985 1985
intro 2757
intro 2758
mp 2669 2756 2759
intro 2760
dne 2761
= 1 1069
s 591
* 2764 903
s 2765
= 695 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 127
= 949 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
= 1071 2766
imp 2780 89
all 2781
imp 2782 89
+ 2771 1069
= 949 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
s 929
+ 2792 1
= 2793 951
imp 2794 89
all 2795
imp 2796 89
+ 957 929
= 956 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
= 7 951
imp 2806 89
all 2807
imp 2808 89
+ 957 5
= 956 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2809 2815
imp 2816 89
= 1069 1
imp 2817 2818
imp 2805 2819
s 2436
* 2821 956
s 2822
= 184 2823
imp 2824 89
all 2825
imp 2826 89
v n13
* 1 2823
+ 2829 17
= 2828 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2827 2835
imp 2836 89
= 7 2823
imp 2838 89
all 2839
imp 2840 89
+ 2829 5
= 2828 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 119
imp 2837 2850
all 2851
* 313 2828
s 2853
= 184 2854
imp 2855 89
all 2856
imp 2857 89
v n14
* 1 2854
+ 2860 17
= 2859 2861
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
imp 2858 2866
imp 2867 89
= 7 2854
imp 2869 89
all 2870
imp 2871 89
+ 2860 5
= 2859 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 2872 2878
imp 2879 89
imp 2880 119
imp 2868 2881
all 2882
all 2883
v n15
= 2885 492
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 490 2890
imp 2891 89
= 2885 647
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 646 2897
imp 2898 89
imp 2899 119
imp 2892 2900
all 2901
all 2902
all 2903
spec 660 903 1985
spec 2904 896 2905
spec 2884 313 2906
spec 2852 64 2907
spec 2820 17 2908
= 2107 720
imp 2910 89
all 2911
imp 2912 89
= 695 2565
imp 2914 89
all 2915
imp 2916 89
+ 2570 127
= 956 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
* 593 896
s 2926
= 7 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 5
= 903 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
s 2060
+ 2941 1
= 2942 951
imp 2943 89
all 2944
imp 2945 89
+ 957 2060
= 956 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 2940 2954
imp 2925 2955
imp 2913 2956
= 2437 896
imp 2958 89
all 2959
imp 2960 89
* 2436 956
s 2962
= 184 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 17
= 2828 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
* 2436 903
s 2977
= 7 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 5
= 949 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
= 1071 2823
imp 2992 89
all 2993
imp 2994 89
+ 2829 1069
= 2828 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 2991 3003
imp 2976 3004
imp 2961 3005
all 3006
= 695 903
imp 3008 89
all 3009
imp 3010 89
* 313 949
s 3012
= 7 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 5
= 956 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
* 1072 2828
s 3027
= 1071 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 1069
= 2859 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
imp 3026 3041
imp 2868 3042
imp 3011 3043
all 3044
all 3045
spec 3046 127 1985
spec 3007 5 3047
spec 2957 1 3048
mp 2620 3049 1985
mp 2563 3050 1985
mp 2473 3051 1985
mp 2791 2909 3052
mp 2779 3053 1985
refl 64
law 3055
subst 2763 64 17 3054 3056
subst 2583 17 64 3057 1985
mp 2664 2762 3058
mp 2540 3059 1985
mp 2548 2660 3060
= 7 2436
imp 3062 89
all 3063
imp 3064 89
imp 3065 2605
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
spec 3068 1 1985
imp 2648 201
imp 713 3072
= 695 17
imp 3074 89
all 3075
imp 3076 89
= 695 5
imp 3078 89
all 3079
imp 3080 89
imp 123 3081
imp 3077 3082
all 3083
spec 140 208 1985
spec 3084 142 3085
spec 3073 591 3086
mp 760 3087 1985
spec 117 142 1985
mp 2629 3088 3089
mp 2511 1985 3090
mp 2528 3091 1985
intro 3092
mp 2531 3071 3093
intro 3094
intro 3095
mp 2528 1985 1985
intro 3097
intro 3098
mp 2541 1985 3099
intro 3100
dne 3101
mp 2528 3096 3102
intro 3103
mp 760 1985 1985
intro 3105
intro 3106
mp 2541 1985 3107
intro 3108
dne 3109
mp 760 3104 3110
intro 3111
mp 2542 3112 1985
mp 3070 1985 3113
intro 3114
gen 3115
mp 2544 3061 3116
intro 3117
dne 3118
mp 2534 1985 3119
intro 3120
= 592 591
imp 3122 89
all 3123
imp 3124 89
= 2437 2460
imp 3126 89
all 3127
imp 3128 89
+ 2465 542
= 896 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
imp 3137 89
imp 3125 3138
imp 3139 89
spec 2532 127 1985
spec 107 313 1985
mp 3125 1985 3142
= 394 1
imp 2539 3144
imp 3144 2539
imp 3146 89
imp 3145 3147
= 542 1
imp 2583 3149
imp 3149 2583
imp 3151 89
imp 3150 3152
imp 3153 89
imp 1211 3154
imp 2699 3155
spec 1885 394 1985
spec 3156 1 3157
mp 2684 3158 1985
imp 2940 1211
imp 2913 3160
= 184 896
imp 3162 89
all 3163
imp 3164 89
imp 2414 1211
imp 3165 3166
all 3167
spec 3168 127 1985
spec 3161 1 3169
mp 2620 3170 1985
mp 2473 3171 1985
mp 1211 3159 3172
mp 3145 1985 1985
intro 3174
intro 3175
mp 3148 3173 3176
intro 3177
dne 3178
mp 2539 3179 1985
refl 394
law 3181
subst 2678 394 1 3180 3182
subst 2940 1 394 3183 1985
mp 3137 3143 3184
intro 3185
mp 3140 3141 3186
intro 3187
mp 2534 1985 3188
intro 3189
mp 2540 3121 3190
intro 3191
dne 3192
mp 2534 1985 3193
intro 3194
gen 3195
mp 2475 2507 3196
intro 3197
dne 3198
mp 2458 1985 3199
intro 3200
gen 3201
mp 2399 2431 3202
intro 3203
dne 3204
intro 3205
intro 3206
gen 3207
intro 3208
intro 3209
gen 3210
mp 2209 2385 3211
mp 2133 2182 3212
intro 3213
intro 3214
intro 3215
intro 3216
intro 3217
intro 3218
gen 3219
gen 3220
gen 3221
gen 3222
gen 3223
gen 3224
gen 3225
mp 1945 2087 3226
intro 3227
mp 1208 1985 1985
intro 3229
intro 3230
mp 1210 1985 3231
intro 3232
dne 3233
spec 1207 5 3234
mp 944 3235 1985
= 51 5
= 51 1
imp 3238 89
imp 1120 3239
spec 204 51 1985
spec 3240 5 3241
mp 1221 1985 1985
intro 3243
intro 3244
mp 1404 1985 3245
intro 3246
dne 3247
mp 1221 3242 3248
refl 5
law 3250
subst 1399 5 51 1985 3251
mp 3237 3249 3252
intro 3253
mp 1202 3236 3254
intro 3255
mp 1879 1985 3256
spec 92 5 1985
subst 1154 5 1 1985 3258
intro 3259
mp 1808 3257 3260
intro 3261
intro 3262
intro 3263
gen 3264
gen 3265
mp 1886 3228 3266
intro 3267
imp 276 1154
imp 1154 276
imp 3270 89
imp 3269 3271
imp 398 1203
imp 298 3273
all 3274
= 59 161
imp 3276 89
all 3277
imp 3278 89
imp 3279 298
imp 298 3279
imp 3281 89
imp 3280 3282
imp 3283 89
imp 3275 3284
all 3285
spec 1856 5 1985
spec 3286 1 3287
spec 1854 17 3288
= 1 142
imp 1204 3290
imp 398 3291
= 846 142
imp 3293 89
all 3294
imp 3295 89
all 3292
imp 3297 89
imp 3296 3298
mp 3297 1985 1985
intro 3300
intro 3301
mp 3299 1985 3302
intro 3303
dne 3304
spec 3292 1 3305
mp 527 3306 1985
mp 1204 3307 1985
subst 527 1 127 3308 1985
mp 1645 1985 3309
intro 3310
dne 3311
intro 3312
intro 3313
gen 3314
mp 1953 3289 3315
mp 3269 1985 1985
intro 3317
intro 3318
mp 3272 3316 3319
intro 3320
dne 3321
mp 276 3322 1985
intro 3323
intro 3324
mp 1870 1985 3325
= 1 69
* 1 17
= 70 3328
spec 66 5 1985
spec 3329 1 3330
refl 59
law 3332
subst 3327 59 64 3331 3333
= 1620 17
imp 3335 89
all 3336
imp 3337 89
= 1620 69
imp 3339 89
all 3340
imp 3341 89
imp 3338 3342
= 1588 17
imp 3344 89
all 3345
imp 3346 89
= 1588 69
imp 3348 89
all 3349
imp 3350 89
imp 3347 3351
all 3352
spec 279 17 1985
spec 3353 1 3354
spec 3343 5 3355
mp 1868 1985 1985
mp 1154 3356 3357
subst 2106 64 59 3334 3358
mp 276 1985 3359
intro 3360
= 1620 163
imp 3362 89
all 3363
imp 3364 89
imp 1645 3365
spec 3353 5 3354
spec 3366 1 3367
mp 272 3368 1985
mp 276 1985 3369
intro 3370
mp 1868 3361 3371
intro 3372
dne 3373
intro 3374
mp 1871 3326 3375
intro 3376
intro 3377
gen 3378
gen 3379
gen 3380
mp 1878 3268 3381
intro 3382
imp 1799 298
imp 298 1799
imp 3385 89
imp 3384 3386
= 59 2058
imp 3388 89
all 3389
imp 3390 89
imp 3391 446
imp 446 3391
imp 3393 89
imp 3392 3394
imp 3395 89
imp 3275 3396
imp 3279 527
imp 527 3279
imp 3399 89
imp 3398 3400
imp 3401 89
imp 1832 3402
all 3403
spec 1844 5 1985
spec 3404 17 3405
spec 3397 1 3406
mp 1848 3407 1985
mp 3384 1985 1985
intro 3409
intro 3410
mp 3387 3408 3411
intro 3412
dne 3413
* 1 127
= 268 3415
spec 66 17 1985
spec 3416 5 3417
subst 944 69 1069 3418 1985
mp 1799 3414 3419
intro 3420
mp 1849 1985 3421
= 1 378
refl 69
law 3424
subst 3423 69 1069 3418 3425
= 70 127
imp 3427 89
all 3428
imp 3429 89
= 70 163
imp 3431 89
all 3432
imp 3433 89
imp 3430 3434
spec 279 1 1985
spec 278 5 3436
spec 3435 17 3437
mp 298 3438 1985
subst 944 1069 69 3426 3439
intro 3440
mp 1850 3422 3441
intro 3442
intro 3443
gen 3444
gen 3445
gen 3446
mp 1857 3383 3447
intro 3448
* 17 51
spec 53 17 1985
= 59 163
imp 3452 89
all 3453
imp 3454 89
imp 446 1471
imp 298 3456
all 3457
imp 3458 89
imp 1817 3459
imp 3460 89
imp 3461 89
imp 97 3462
imp 3463 89
= 55 127
imp 3465 89
all 3466
imp 3467 89
imp 527 1471
imp 446 3469
all 3470
imp 3471 89
imp 3468 3472
imp 3473 89
imp 3474 89
imp 1817 3475
imp 3476 89
= 59 751
imp 3478 89
all 3479
imp 3480 89
* 142 51
= 59 3482
imp 3483 89
all 3484
imp 3485 89
imp 3481 3486
imp 3279 3487
imp 3477 3488
= 55 142
imp 3490 89
all 3491
imp 3492 89
imp 398 1471
imp 527 3494
all 3495
imp 3496 89
imp 3493 3497
imp 3498 89
imp 3499 89
imp 3468 3500
imp 3501 89
= 59 3450
imp 3503 89
all 3504
imp 3505 89
imp 1795 3506
imp 1799 3507
imp 3502 3508
all 3509
imp 1777 527
imp 398 3511
all 3512
imp 3513 89
imp 1769 3514
imp 3515 89
imp 3516 89
imp 1773 3517
imp 3518 89
imp 1791 1799
imp 1795 3520
imp 3519 3521
all 3522
all 3523
spec 1806 1 1985
spec 1805 5 3525
spec 3524 51 3526
spec 3510 17 3527
spec 3489 1 3528
spec 1828 1 1985
spec 1827 5 3530
mp 1832 3531 1985
mp 3464 3529 3532
= 3328 70
spec 3453 17 1985
= 1 163
spec 3416 1 3417
refl 70
law 3538
subst 3536 70 3328 3537 3539
mp 3534 3535 3540
intro 3541
mp 3455 3533 3542
mp 1836 3543 1985
subst 944 3450 17 3451 3544
intro 3545
mp 1837 1985 3546
= 70 142
imp 3548 89
all 3549
imp 3550 89
= 70 761
imp 3552 89
all 3553
imp 3554 89
imp 3551 3555
spec 278 17 3436
spec 3556 5 3557
mp 446 3558 1985
intro 3559
mp 1838 3547 3560
intro 3561
intro 3562
gen 3563
gen 3564
gen 3565
mp 1845 3449 3566
intro 3567
spec 97 5 1985
mp 1817 1985 3569
spec 97 1 1985
mp 97 1985 3571
spec 1809 1 1985
spec 1808 51 3573
mp 1203 3574 2019
intro 3575
intro 3576
gen 3577
mp 1820 3572 3578
intro 3579
mp 1823 3570 3580
intro 3581
intro 3582
gen 3583
gen 3584
mp 1829 3568 3585
intro 3586
gen 3260
gen 3588
mp 1810 3587 3589
intro 3590
* 127 542
= 59 3592
imp 3593 89
all 3594
imp 3595 89
* 127 394
= 59 3597
imp 3598 89
all 3599
imp 3600 89
* 142 549
= 59 3602
imp 3603 89
all 3604
imp 3605 89
* 142 542
= 59 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 298
imp 3606 3612
all 3613
imp 3614 89
imp 3601 3615
imp 3616 89
imp 3617 89
imp 3596 3618
imp 3619 89
imp 3620 89
all 3621
* 394 720
= 59 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 1538
all 3628
imp 3629 89
imp 298 3630
imp 3631 89
imp 3632 89
imp 3606 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
* 5 142
spec 1749 3639 1985
spec 3638 2060 3640
= 70 2058
imp 3642 89
all 3643
imp 3644 89
= 268 3597
imp 3646 89
all 3647
imp 3648 89
= 268 3592
imp 3650 89
all 3651
imp 3652 89
mp 3617 1985 1985
intro 3654
intro 3655
mp 3619 1985 3656
intro 3657
dne 3658
mp 3614 1985 1985
intro 3660
intro 3661
mp 3616 3659 3662
intro 3663
dne 3664
spec 3613 17 3665
= 1787 1787
spec 3651 394 1985
refl 1787
law 3669
mp 3667 3668 3670
intro 3671
mp 3653 3666 3672
= 945 945
spec 3647 142 1985
refl 945
law 3676
mp 3674 3675 3677
intro 3678
mp 3649 3673 3679
* 142 394
= 268 3681
imp 3682 89
all 3683
imp 3684 89
= 70 3681
imp 3686 89
all 3687
imp 3688 89
imp 1154 2106
imp 1645 3690
= 1588 5
imp 3692 89
all 3693
imp 3694 89
imp 944 3695
imp 3347 3696
all 3697
spec 1158 17 1985
spec 3698 5 3699
spec 3691 2058 3700
= 268 3607
imp 3702 89
all 3703
imp 3704 89
= 268 3602
imp 3706 89
all 3707
imp 3708 89
* 394 549
= 59 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 446
imp 3627 3715
= 70 3607
imp 3717 89
all 3718
imp 3719 89
all 3716
imp 3721 89
imp 3720 3722
= 70 3602
imp 3724 89
all 3725
imp 3726 89
imp 3723 89
imp 3728 89
imp 3727 3729
mp 3728 1985 1985
intro 3731
intro 3732
mp 3730 1985 3733
intro 3734
dne 3735
mp 3721 1985 1985
intro 3737
intro 3738
mp 3723 3736 3739
intro 3740
dne 3741
spec 3716 17 3742
mp 3709 3743 1985
mp 3705 3744 1985
mp 272 3701 3745
* 394 542
= 59 3747
imp 3748 89
all 3749
imp 3750 89
* 394 17
* 3752 1
= 3753 1586
imp 3754 89
all 3755
imp 3756 89
imp 944 3757
* 542 17
* 3759 1
* 542 5
= 3760 3761
imp 3762 89
all 3763
imp 3764 89
imp 944 3765
all 3766
spec 1758 127 1985
spec 3767 1 3768
spec 3758 142 3769
imp 2677 1777
imp 2692 3771
= 1588 542
imp 3773 89
all 3774
imp 3775 89
all 3772
imp 3777 89
imp 3776 3778
= 1588 549
imp 3780 89
all 3781
imp 3782 89
imp 3779 89
imp 3784 89
imp 3783 3785
mp 3784 1985 1985
intro 3787
intro 3788
mp 3786 1985 3789
intro 3790
dne 3791
mp 3777 1985 1985
intro 3793
intro 3794
mp 3779 3792 3795
intro 3796
dne 3797
spec 3772 1 3798
* 761 1
= 3800 3602
imp 3801 89
all 3802
imp 3803 89
imp 1713 89
= 142 0
imp 3806 89
imp 3757 944
imp 3807 3808
= 394 0
imp 3810 89
imp 3765 944
imp 3811 3812
all 3813
spec 1764 127 1985
spec 3814 1 3815
spec 3809 542 3816
mp 3805 3817 1985
= 1 761
refl 268
law 3820
subst 3819 268 5 1985 3821
mp 3727 1985 1985
intro 3823
intro 3824
mp 3730 1985 3825
intro 3826
dne 3827
subst 3627 5 268 3822 3828
mp 3804 3818 3829
mp 2677 3799 3830
= 3800 3607
imp 3832 89
all 3833
imp 3834 89
spec 3809 394 3816
mp 3805 3836 1985
mp 3720 1985 1985
intro 3838
intro 3839
mp 3723 3736 3840
intro 3841
dne 3842
subst 3714 5 268 3822 3843
mp 3835 3837 3844
mp 1777 3831 3845
mp 398 3770 3846
subst 3751 268 5 1985 3847
mp 3689 3746 3848
mp 3685 1985 3849
intro 3850
gen 3851
mp 1153 3680 3852
intro 3853
dne 3854
mp 3645 1985 3855
intro 3856
gen 3857
mp 3622 3641 3858
intro 3859
dne 3860
mp 1799 1985 3861
intro 3862
= 1 929
= 3415 0
subst 1399 5 0 1985 3251
spec 49 17 1985
subst 3865 0 5 3866 3867
refl 1069
law 3869
subst 3864 1069 0 3868 3870
spec 102 1 1985
subst 944 0 1069 3871 3872
mp 1799 1985 3873
intro 3874
mp 1340 3863 3875
intro 3876
dne 3877
intro 3878
intro 3879
intro 3880
gen 3881
gen 3882
gen 3883
gen 3884
gen 3885
mp 1807 3591 3886
intro 3887
spec 270 1 1985
= 142 208
imp 3890 89
all 3891
spec 213 127 1985
mp 3805 3893 1985
= 163 17
* 163 208
= 3896 235
* 161 208
= 3898 2045
= 161 127
imp 3899 3900
* 394 127
* 3902 208
= 3903 236
= 3902 5
imp 3904 3905
all 3906
spec 244 163 1985
spec 3907 17 3908
spec 3901 1 3909
* 161 1
= 3911 268
* 161 394
= 3913 1
* 751 5
* 394 142
* 3916 17
= 3917 1
* 1 394
= 1588 3919
spec 66 142 1985
spec 3920 17 3921
subst 3918 161 945 3922 1985
* 5 2058
= 1 3917
* 2058 5
* 3681 17
= 3927 1
* 127 3639
* 142 1787
= 3930 1
* 2060 142
* 945 1
* 17 1620
= 3933 3934
* 163 1
* 127 59
= 3936 3937
all 3938
spec 86 5 1985
spec 3939 127 3940
spec 3935 142 3941
* 163 142
= 3913 3919
refl 3943
law 3945
subst 3944 163 2060 2065 3946
= 1 3913
* 142 70
= 3911 3949
* 1586 1
* 394 59
= 3951 3952
all 3953
spec 86 127 1985
spec 3954 5 3955
spec 3950 142 3956
subst 3948 3943 3929 3957 3946
subst 3931 3943 3932 3947 3958
subst 3931 3932 3924 3942 3959
* 127 761
* 142 3752
= 3962 1620
spec 3920 5 3921
refl 3961
law 3965
subst 3963 761 3639 3964 3966
* 3681 1
* 142 1588
= 3968 3969
spec 3954 142 3955
spec 3970 5 3971
subst 3928 3961 3929 3967 3972
subst 3928 3929 3924 3960 3973
= 3917 3328
spec 3920 127 3921
refl 3915
law 3977
subst 3975 751 2058 3976 3978
subst 3918 3926 3924 3974 3979
subst 3925 3915 3924 3980 3978
subst 3914 3932 3924 3942 3947
subst 3914 3924 3915 3981 3982
subst 3914 3915 945 3923 3983
subst 3912 142 208 1985 3984
mp 3897 3910 3985
mp 3895 1985 3986
intro 3987
gen 3988
mp 3892 3894 3989
intro 3990
dne 3991
mp 839 3889 3992
intro 3993
mp 272 1985 3994
intro 3995
gen 3996
mp 1754 1985 3997
intro 3998
dne 3999
intro 4000
intro 4001
gen 4002
gen 4003
gen 4004
mp 1765 3888 4005
intro 4006
* 751 1
= 4008 161
imp 4009 89
all 4010
imp 4011 89
spec 4010 1 1985
= 3915 1
* 127 70
* 142 163
= 4016 1620
refl 4015
law 4018
subst 4017 70 5 1985 4019
* 1 929
= 1 4016
= 4016 1
* 127 3328
* 142 2060
= 4025 1
* 1 378
* 5 751
= 4028 59
refl 4027
law 4030
subst 4029 378 929 2068 4031
* 3415 17
* 3639 1
* 5 1620
= 4034 4035
spec 86 1 1985
spec 85 127 4037
spec 4036 17 4038
* 268 17
* 761 127
= 4041 3415
spec 2063 1 2064
refl 4040
law 4044
subst 4042 268 3415 4043 4045
= 1 4041
* 142 59
= 3800 4048
spec 3954 1 3955
spec 4049 17 4050
subst 4047 4040 4024 4051 4045
subst 4026 4040 4033 4046 4052
subst 4026 4033 4027 4039 4053
subst 4026 4027 4021 4032 4054
subst 4017 70 3328 3537 4019
subst 4023 4024 4021 4055 4056
subst 4022 4015 4021 4057 4019
* 929 1
= 3926 1
* 17 3415
= 3929 1
* 3328 127
* 2060 1
* 5 268
= 4064 4065
spec 85 17 4037
spec 4066 127 4067
* 70 127
= 3943 2062
refl 4069
law 4071
subst 4070 70 3328 3537 4072
= 1 3943
all 4049
spec 86 17 1985
spec 4075 1 4076
spec 3938 127 4077
subst 4074 4069 4061 4078 4072
subst 4062 4069 4063 4073 4079
subst 4062 4063 4021 4068 4080
* 17 268
= 3961 268
refl 4082
law 4084
subst 4083 268 3415 4043 4085
* 2058 1
* 127 1620
= 4087 4088
spec 4075 127 4076
spec 4089 1 4090
subst 4060 4082 4061 4086 4091
subst 4060 4061 4021 4081 4092
= 3915 64
refl 1751
law 4095
subst 4094 378 929 2068 4096
subst 4014 4059 4021 4093 4097
subst 4014 4021 4015 4058 4098
subst 4014 4015 163 4020 4099
mp 1752 4013 4100
intro 4101
mp 4012 1985 4102
intro 4103
gen 4104
mp 943 1985 4105
intro 4106
dne 4107
intro 4108
gen 4109
gen 4110
gen 4111
mp 1759 4007 4112
intro 4113
= 25 17
imp 4115 89
all 4116
imp 4117 89
imp 398 1538
all 4119
imp 4120 89
imp 298 4121
imp 4122 89
imp 4123 89
imp 527 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 2175 4129
= 25 142
imp 4131 89
all 4132
imp 4133 89
imp 4134 1744
all 4135
spec 1747 5 1985
spec 4136 5 4137
spec 4130 1 4138
spec 107 5 1985
mp 4118 4139 4140
gen 4141
gen 4142
mp 1750 4114 4143
intro 4144
= 25 313
imp 4146 89
all 4147
imp 4148 89
imp 4149 1744
all 4150
all 4151
imp 1747 4152
all 4153
= 25 0
imp 4155 89
all 4156
imp 4157 89
imp 4158 1744
all 4159
all 4160
ind 1747
imp 446 1482
all 4163
imp 4164 89
imp 92 4165
imp 4166 89
imp 4167 89
imp 298 4168
imp 4169 89
spec 1742 1 1985
imp 446 446
imp 298 4172
all 4173
imp 4174 89
imp 1427 4175
imp 4176 89
imp 4177 89
imp 944 4178
imp 4179 89
spec 1480 5 1985
mp 4158 4181 1985
subst 1399 5 0 4182 3251
spec 1490 1 1985
subst 4180 0 5 4183 4184
mp 4170 4171 4185
intro 4186
intro 4187
gen 4188
gen 4189
mp 4161 4162 4190
imp 780 1205
= 1503 17
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 453 4197
imp 4198 89
imp 523 4199
imp 4200 89
imp 4192 4201
imp 4202 89
imp 4203 89
all 4204
spec 1536 1 1985
spec 1535 5 4206
imp 1735 89
all 4208
imp 4209 89
imp 1671 89
all 4211
= 25 394
imp 4213 89
all 4214
imp 4215 89
imp 4216 1744
= 25 542
imp 4218 89
all 4219
imp 4220 89
imp 4221 1744
all 4222
spec 4223 1 1985
spec 4217 17 4224
spec 282 1 1985
spec 281 127 4226
= 128 591
imp 4228 89
all 4229
imp 4230 89
imp 665 201
imp 1097 4232
spec 3084 17 3085
spec 4233 313 4234
mp 4200 1985 1985
intro 4236
intro 4237
mp 4202 1985 4238
intro 4239
dne 4240
imp 2032 89
imp 2034 259
imp 112 4243
spec 225 0 1985
spec 4244 17 4245
spec 112 17 1985
mp 2213 4246 4247
refl 0
law 4249
subst 206 0 17 1985 4250
mp 780 1985 4251
intro 4252
mp 4242 4248 4253
mp 523 4241 4254
mp 453 1985 1985
intro 4256
intro 4257
mp 4198 4255 4258
intro 4259
dne 4260
mp 453 4235 4261
mp 4231 4262 1985
mp 2435 4227 4263
mp 393 4225 4264
imp 1777 1655
all 4266
imp 4267 89
imp 527 4268
imp 4269 89
imp 4270 89
imp 398 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
spec 4274 1 1985
= 17 127
imp 3806 4278
= 246 394
imp 4280 89
all 4281
imp 4282 89
+ 1588 127
= 4284 142
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 750 4289
imp 4290 89
imp 4283 4291
imp 4292 89
imp 4279 4293
imp 4294 89
imp 1777 298
imp 527 4296
all 4297
imp 4298 89
imp 398 4299
imp 4300 89
imp 4301 89
imp 446 4302
imp 4303 89
imp 4304 4273
imp 4295 4305
= 5 142
imp 3810 4307
= 246 542
imp 4309 89
all 4310
imp 4311 89
+ 2535 17
= 4313 394
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 713 4318
imp 4319 89
imp 4312 4320
imp 4321 89
imp 4308 4322
imp 4323 89
imp 2677 298
imp 446 4325
all 4326
imp 4327 89
imp 1777 4328
imp 4329 89
imp 4330 89
imp 298 4331
imp 4332 89
imp 2677 4296
all 4334
imp 4335 89
imp 398 4336
imp 4337 89
imp 4338 89
imp 1777 4339
imp 4340 89
imp 4333 4341
imp 4324 4342
all 4343
= 542 0
imp 4345 1714
= 246 549
imp 4347 89
all 4348
imp 4349 89
= 184 549
imp 4351 89
all 4352
imp 4353 89
+ 2579 17
= 4355 127
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4350 4362
imp 4363 89
imp 4346 4364
imp 4365 89
imp 2692 298
imp 446 4367
all 4368
imp 4369 89
imp 2677 4370
imp 4371 89
imp 4372 89
imp 298 4373
imp 4374 89
imp 2692 1547
all 4376
imp 4377 89
imp 446 4378
imp 4379 89
imp 4380 89
imp 2677 4381
imp 4382 89
imp 4375 4383
imp 4366 4384
all 4385
all 4386
spec 1740 127 1985
spec 4387 17 4388
spec 4344 5 4389
spec 4306 1 4390
mp 1727 4391 1985
mp 1671 4392 1985
mp 1735 4277 4393
intro 4394
mp 4276 1985 4395
intro 4396
gen 4397
mp 4212 4265 4398
intro 4399
dne 4400
mp 4210 1985 4401
intro 4402
gen 4403
mp 4205 4207 4404
intro 4405
dne 4406
mp 1744 1985 4407
intro 4408
subst 4180 0 5 3866 4184
mp 4170 4171 4410
intro 4411
mp 1744 1985 4412
intro 4413
mp 1340 4409 4414
intro 4415
dne 4416
intro 4417
gen 4418
gen 4419
intro 4420
gen 4421
mp 4154 4191 4422
mp 1748 4145 4423
intro 4424
imp 398 4296
all 4426
imp 4427 89
imp 398 4428
imp 4429 89
imp 4430 89
imp 527 4431
imp 4432 89
imp 4433 4273
imp 1777 1538
all 4435
imp 4436 89
imp 298 4437
imp 4438 89
imp 4439 89
imp 398 4440
imp 4441 89
imp 446 4296
all 4443
imp 4444 89
imp 398 4445
imp 4446 89
imp 4447 89
imp 298 4448
imp 4449 89
imp 4442 4450
all 4451
spec 1558 17 1985
spec 4452 127 4453
spec 4434 1 4454
+ 142 1588
= 1597 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
+ 142 3761
+ 394 2535
= 4464 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4304 4433
imp 4472 4473
* 549 5
+ 394 4475
+ 127 2579
= 4476 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 398 4325
all 4485
imp 4486 89
imp 1777 4487
imp 4488 89
imp 4489 89
imp 527 4490
imp 4491 89
imp 4492 4333
imp 4484 4493
all 4494
* 720 5
+ 142 4496
+ 127 2731
= 4497 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 527 4367
all 4506
imp 4507 89
imp 2677 4508
imp 4509 89
imp 4510 89
imp 446 4511
imp 4512 89
imp 4513 4375
imp 4505 4514
all 4515
all 4516
spec 1676 127 1985
spec 4517 5 4518
spec 4495 17 4519
spec 4474 1 4520
imp 3806 1501
+ 1588 5
= 4523 142
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
imp 760 4528
imp 4529 89
imp 4283 4530
imp 4531 89
imp 4522 4532
imp 4533 89
+ 17 3761
= 4535 4465
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4534 4542
imp 781 3290
= 1521 394
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 409 4549
imp 4550 89
imp 255 4551
imp 4552 89
imp 4544 4553
imp 4554 89
+ 542 268
= 1574 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4555 4563
all 4564
spec 1711 17 1985
spec 4565 127 4566
spec 4543 5 4567
mp 1727 4568 1985
mp 4463 4521 4569
mp 1671 4570 1985
mp 1663 4455 4571
intro 4572
intro 4573
gen 4574
gen 4575
gen 4576
gen 4577
mp 1741 4425 4578
intro 4579
imp 811 89
all 4581
= 818 394
imp 4583 89
imp 453 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 255 4589
imp 4590 89
imp 1678 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
spec 1686 17 1985
spec 4596 5 4597
+ 394 1620
= 1619 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
spec 4604 1 1985
+ 5 70
* 17 0
+ 127 4609
= 4608 4610
spec 1703 0 1985
= 1574 1
+ 163 17
= 4614 1
* 127 0
+ 142 4616
= 1 4617
= 4617 1
+ 127 0
add0 127
law 4621
= 4617 143
mul0 17
law 4624
refl 4610
law 4626
subst 4623 4609 0 4625 4627
subst 4619 4620 127 4622 4628
subst 4618 4610 127 4629 4627
= 5 127
imp 780 4631
= 184 127
imp 4633 89
all 4634
imp 4635 89
+ 268 17
= 4637 142
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
imp 523 4644
imp 4645 89
imp 4632 4646
imp 4647 89
imp 1713 781
= 162 394
imp 4650 89
imp 760 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 389 4656
imp 4657 89
imp 4649 4658
imp 4659 89
imp 1713 3290
+ 1620 5
= 4662 394
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 786 4667
imp 4668 89
imp 389 4669
imp 4670 89
imp 4661 4671
imp 4672 89
imp 4673 801
imp 4660 4674
imp 3806 781
+ 3752 1
= 4677 542
imp 4678 89
imp 2587 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4283 4684
imp 4685 89
imp 4676 4686
imp 4687 89
= 1 394
imp 3806 4689
= 4523 542
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 760 4695
imp 4696 89
imp 4283 4697
imp 4698 89
imp 4690 4699
imp 4700 89
imp 4701 763
imp 4688 4702
all 4703
= 787 549
imp 4705 89
imp 786 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 523 4711
imp 4712 89
imp 782 4713
imp 4714 89
imp 780 2678
= 1503 549
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 453 4721
imp 4722 89
imp 523 4723
imp 4724 89
imp 4716 4725
imp 4726 89
= 818 542
imp 4727 4728
imp 4715 4729
all 4730
all 4731
spec 1699 127 1985
spec 4732 17 4733
spec 4704 1 4734
spec 4675 5 4735
mp 811 4736 1985
mp 4648 4737 1985
subst 4615 127 4610 4630 4738
+ 3328 5
= 1 4614
= 4614 42
refl 1521
law 4743
subst 4742 70 3328 3537 4744
subst 4741 1521 4740 4745 4744
+ 5 3328
= 25 42
spec 15 5 1985
spec 4748 3328 4749
= 1574 25
refl 4608
law 4752
subst 4751 70 3328 3537 4753
subst 4613 4747 4740 4750 4754
subst 4613 4740 1521 4746 4755
subst 4613 1521 4610 4739 4756
mp 4611 4612 4757
intro 4758
mp 1705 4607 4759
intro 4760
mp 4606 1985 4761
intro 4762
gen 4763
mp 4582 4598 4764
intro 4765
dne 4766
intro 4767
gen 4768
gen 4769
gen 4770
mp 1712 4580 4771
intro 4772
imp 1713 780
+ 751 1
= 4775 394
imp 4776 89
imp 760 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 389 4782
imp 4783 89
imp 4774 4784
imp 4785 89
imp 4673 791
imp 4786 4787
imp 389 4788
imp 4701 766
imp 4688 4790
imp 4283 4791
all 4792
imp 4728 89
imp 453 4794
imp 4795 89
imp 4727 4796
imp 4715 4797
imp 523 4798
all 4799
all 4800
spec 1693 127 1985
spec 4801 17 4802
spec 4793 5 4803
spec 4789 1 4804
mp 523 4805 4254
mp 798 4806 1985
mp 1514 4807 1985
mp 819 1985 1985
intro 4809
intro 4810
mp 821 4808 4811
intro 4812
dne 4813
mp 819 1985 4814
intro 4815
= 475 1
mp 1502 1985 1985
intro 4818
intro 4819
mp 1513 1985 4820
intro 4821
dne 4822
mp 780 4823 1985
spec 3 1 1985
= 475 13
= 378 1
* 0 5
spec 49 5 1985
= 378 3328
subst 4830 17 0 1985 3425
subst 4827 4828 0 4829 4831
refl 818
law 4833
subst 4826 69 0 4832 4834
subst 4817 2 1 4825 4835
subst 4817 1 127 4824 4836
mp 819 1985 4837
intro 4838
mp 1760 4816 4839
intro 4840
dne 4841
intro 4842
intro 4843
gen 4844
gen 4845
gen 4846
gen 4847
mp 1700 4773 4848
intro 4849
mp 795 1985 1985
intro 4851
intro 4852
mp 797 1985 4853
intro 4854
dne 4855
mp 523 4856 1985
= 475 142
imp 4858 89
imp 1097 4859
imp 4860 89
= 1716 394
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 1097 4866
imp 4867 89
imp 750 4863
imp 4869 89
+ 3916 1
= 4871 542
imp 4872 89
imp 2587 4873
imp 4874 89
= 127 1
imp 1714 89
imp 4876 4877
+ 751 5
= 4879 394
imp 4880 89
imp 541 4881
imp 4882 89
+ 3916 17
= 4884 542
imp 4885 89
imp 895 4886
imp 4887 89
+ 1586 1
= 4889 542
imp 4890 89
imp 2587 4891
imp 4892 89
imp 2051 769
imp 4894 89
imp 4893 4895
imp 4888 4896
* 542 394
+ 4898 127
= 4899 549
imp 4900 89
imp 2620 4901
imp 4902 89
= 7 549
imp 4904 89
all 4905
imp 4906 89
+ 3761 1
= 4908 549
imp 4909 89
imp 4907 4910
imp 4911 89
= 394 5
imp 4876 89
imp 4913 4914
imp 4915 89
imp 4912 4916
imp 4903 4917
all 4918
= 695 720
imp 4920 89
all 4921
imp 4922 89
* 549 542
+ 4924 17
= 4925 720
imp 4926 89
imp 4923 4927
imp 4928 89
= 7 720
imp 4930 89
all 4931
imp 4932 89
+ 4475 1
= 4934 720
imp 4935 89
imp 4933 4936
imp 4937 89
= 542 5
imp 4939 769
imp 4940 89
imp 4938 4941
imp 4929 4942
all 4943
all 4944
= 695 896
imp 4946 89
all 4947
imp 4948 89
* 720 127
+ 4950 17
= 4951 896
imp 4952 89
imp 4949 4953
imp 4954 89
= 7 896
imp 4956 89
all 4957
imp 4958 89
+ 4496 1
= 4960 896
imp 4961 89
imp 4959 4962
imp 4963 89
imp 4964 771
imp 4955 4965
all 4966
all 4967
all 4968
= 752 903
imp 4970 89
imp 750 4971
imp 4972 89
= 762 903
imp 4974 89
imp 760 4975
imp 4976 89
imp 4977 771
imp 4973 4978
all 4979
all 4980
all 4981
all 4982
spec 778 394 1985
spec 4983 142 4984
spec 4969 127 4985
spec 4945 5 4986
spec 4919 1 4987
spec 4897 17 4988
mp 4883 4989 1985
mp 4870 4990 1985
mp 1714 1985 1985
intro 4992
intro 4993
mp 4878 4991 4994
intro 4995
dne 4996
subst 4875 5 17 4997 1985
intro 4998
mp 750 1985 1985
mp 4862 5000 1985
intro 5001
mp 4870 4999 5002
mp 756 1985 5003
intro 5004
gen 5005
mp 4864 1985 5006
intro 5007
dne 5008
intro 5009
mp 4865 1985 1985
intro 5011
intro 5012
mp 4867 1985 5013
intro 5014
dne 5015
mp 4865 5010 5016
intro 5017
mp 1097 1985 1985
intro 5019
intro 5020
mp 4867 1985 5021
intro 5022
dne 5023
mp 1097 5018 5024
intro 5025
imp 1713 4307
imp 389 4868
imp 5028 89
imp 5027 5029
mp 5028 1985 1985
intro 5031
intro 5032
mp 5030 1985 5033
intro 5034
dne 5035
mp 389 5036 1985
mp 4868 5026 5037
intro 5038
mp 788 1985 1985
intro 5040
intro 5041
mp 790 1985 5042
intro 5043
dne 5044
mp 788 5039 5045
intro 5046
mp 786 1985 1985
intro 5048
intro 5049
mp 790 1985 5050
intro 5051
dne 5052
mp 786 5047 5053
intro 5054
mp 791 5055 1985
mp 4861 1985 5056
intro 5057
gen 5058
mp 793 4857 5059
intro 5060
dne 5061
intro 5062
intro 5063
intro 5064
gen 5065
gen 5066
gen 5067
gen 5068
mp 1694 4850 5069
intro 5070
= 818 142
imp 5072 89
imp 453 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 259 5081
spec 1499 5 1985
spec 5082 1 5083
spec 4244 1 4245
spec 112 1 1985
mp 112 5085 5086
subst 206 0 1 1985 4250
mp 206 1985 5088
intro 5089
mp 2034 5087 5090
mp 259 5084 5091
imp 4582 89
imp 1713 206
imp 766 89
all 5095
imp 5096 89
imp 389 5097
imp 5098 89
imp 5094 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
spec 5102 5 1985
imp 791 4786
imp 766 4688
all 5107
imp 4796 4715
all 5109
all 5110
spec 826 127 1985
spec 5111 17 5112
spec 5108 5 5113
spec 5106 1 5114
mp 822 5115 1985
mp 798 5105 5116
intro 5117
mp 5104 1985 5118
intro 5119
gen 5120
mp 1493 1985 5121
intro 5122
dne 5123
mp 5093 1985 5124
intro 5125
gen 5126
mp 1496 5092 5127
intro 5128
dne 5129
mp 1685 1985 5130
intro 5131
= 0 0
imp 206 5133
* 5 0
+ 5135 1
= 5136 17
imp 5137 89
imp 409 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 259 5143
imp 5144 89
imp 5134 5145
imp 5146 89
spec 1683 0 1985
intro 4250
mp 5134 1985 5149
spec 2035 1 2036
mp 259 5151 1985
refl 1
law 5153
subst 1205 1 0 1985 5154
mp 2033 5152 5155
intro 5156
dne 5157
intro 5158
mp 5144 5150 5159
intro 5160
mp 5147 5148 5161
intro 5162
mp 1685 1985 5163
intro 5164
mp 207 5132 5165
intro 5166
dne 5167
gen 5168
gen 5169
mp 1687 5071 5170
intro 5171
+ 127 69
+ 0 70
= 5173 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
spec 1584 1 1985
spec 1583 5 5182
+ 142 69
= 5184 5174
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
+ 142 70
= 5173 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
+ 142 163
+ 394 268
= 5200 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
+ 394 163
+ 17 268
= 5209 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
= 5200 5210
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5217 5224
imp 5208 5225
+ 394 761
= 5227 1630
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
= 5227 1621
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 1628 5241
imp 5234 5242
all 5243
spec 1617 1 1985
spec 1616 5 5245
spec 5244 17 5246
spec 5226 0 5247
+ 127 70
= 5184 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
= 1574 5201
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5217 5263
spec 1640 1 1985
spec 1639 17 5265
spec 5264 5 5266
= 70 394
imp 5268 89
all 5269
imp 5270 89
+ 394 3761
+ 17 2535
= 5272 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 5217
imp 5271 5281
= 268 542
imp 5283 89
all 5284
imp 5285 89
+ 127 4475
+ 17 2579
= 5287 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 1628
imp 5286 5296
all 5297
spec 1650 1 1985
spec 1649 127 5299
spec 5298 17 5300
spec 5282 5 5301
mp 1660 1985 1985
intro 5303
intro 5304
mp 1662 1985 5305
intro 5306
dne 5307
mp 527 1985 1985
intro 5309
intro 5310
mp 1659 5308 5311
intro 5312
dne 5313
mp 527 5302 5314
mp 1596 5315 1985
mp 5256 5267 5316
mp 5199 5248 5317
spec 1653 1 1985
spec 1652 17 5319
mp 446 1985 1985
intro 5321
intro 5322
mp 1662 1985 5323
intro 5324
dne 5325
mp 446 5320 5326
mp 5191 5318 5327
mp 5181 5183 5328
mp 298 1985 5329
mp 527 1985 5314
imp 1777 446
imp 398 5332
all 5333
imp 5334 89
imp 5271 5335
imp 5336 89
imp 5337 89
imp 3551 5338
mp 5337 1985 1985
intro 5340
intro 5341
mp 5339 1985 5342
intro 5343
dne 5344
mp 5334 1985 1985
intro 5346
intro 5347
mp 5336 5345 5348
intro 5349
dne 5350
spec 5333 1 5351
+ 394 69
= 5353 5174
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
spec 1583 127 5182
= 5353 5192
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
+ 542 163
= 5369 5201
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
= 5369 5210
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5217 5383
imp 5376 5384
+ 549 761
= 5386 1630
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
= 5386 1621
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 1628 5400
imp 5393 5401
all 5402
spec 1616 127 5245
spec 5403 17 5404
spec 5385 0 5405
+ 394 70
= 5184 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
spec 5264 127 5266
= 70 542
imp 5416 89
all 5417
imp 5418 89
= 4476 5288
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 5217
imp 5419 5427
= 268 549
imp 5429 89
all 5430
imp 5431 89
+ 127 4496
+ 17 2731
= 5433 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 1628
imp 5432 5442
all 5443
spec 1649 142 5299
spec 5444 17 5445
spec 5428 127 5446
mp 398 5447 1985
+ 142 2535
= 5272 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
+ 542 4475
= 5457 5288
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
+ 17 4475
+ 542 2579
= 5465 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5464 5473
+ 17 4496
= 5475 4498
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5441 5482
all 5483
spec 1640 142 1985
spec 5484 127 5485
spec 5474 17 5486
mp 5456 5487 1985
mp 4472 5448 5488
mp 5414 5415 5489
mp 5368 5406 5490
mp 446 5320 1985
mp 5191 5491 5492
mp 5360 5361 5493
mp 527 5352 5494
mp 398 5495 1985
intro 5496
intro 5497
gen 5498
mp 1665 5331 5499
intro 5500
mp 1668 5330 5501
intro 5502
intro 5503
intro 5504
gen 5505
gen 5506
gen 5507
gen 5508
mp 1677 5172 5509
intro 5510
+ 0 1620
= 1619 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
+ 17 4616
= 5520 1575
imp 5521 89
all 5522
imp 5523 89
spec 5517 0 1985
+ 5 4609
= 5526 5174
spec 5522 1 1985
= 5520 1
= 163 1
+ 0 163
= 1 5531
= 5531 1
+ 0 3328
spec 3 3328 1985
= 5531 2
refl 5174
law 5537
subst 5536 70 3328 3537 5538
subst 5533 5534 3328 5535 5539
subst 5532 5174 3328 5540 5538
subst 5530 3328 5174 5541 3537
subst 3536 70 5 1985 3539
subst 768 70 5174 5542 5543
+ 5 0
add0 5
law 5546
= 5520 25
refl 5526
law 5549
subst 5548 4609 0 4625 5550
subst 5529 5545 5 5547 5551
subst 5529 5 5174 5544 5552
mp 5527 5528 5553
intro 5554
mp 5524 5525 5555
intro 5556
mp 5519 1985 5557
intro 5558
gen 5559
mp 943 1985 5560
intro 5561
dne 5562
intro 5563
gen 5564
gen 5565
mp 1654 5511 5566
intro 5567
+ 127 2535
= 4464 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
+ 142 2579
= 4476 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
+ 542 4496
+ 394 2731
= 5585 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
* 549 378
+ 394 5594
= 5595 5577
imp 5596 89
all 5597
imp 5598 89
spec 5591 69 1985
* 542 69
+ 142 5601
* 542 70
+ 127 5603
= 5602 5604
spec 5597 70 1985
= 5595 1
* 3759 5
+ 142 5608
* 549 127
* 5610 17
+ 394 5611
= 5612 1
+ 394 3759
= 5614 1
= 4464 1
+ 127 3760
* 5610 5
+ 142 5618
= 5619 1
* 17 542
* 1 5621
+ 5622 127
* 549 163
+ 142 5624
= 1 5625
= 5625 1
+ 127 5622
+ 1 142
= 143 5629
spec 15 127 1985
spec 5630 5622 5631
= 5625 143
= 5624 1
* 542 3328
* 549 2060
= 5636 1
* 1 3759
* 5 5610
= 5639 59
* 1 549
= 2579 5641
spec 66 542 1985
spec 5642 17 5643
refl 5638
law 5645
subst 5640 3759 5621 5644 5646
* 1 542
* 5648 17
* 5 549
* 5650 1
* 5 2579
= 5651 5652
spec 85 542 4037
spec 5653 17 5654
* 2535 17
* 4475 127
= 5657 3415
spec 5642 1 5643
refl 5656
law 5660
subst 5658 2535 5648 5659 5661
= 1 5657
* 4475 1
* 549 59
= 5664 5665
* 4496 1
* 720 59
= 5667 5668
all 5669
spec 86 542 1985
spec 5670 1 5671
spec 5666 17 5672
subst 5663 5656 5635 5673 5661
subst 5637 5656 5649 5662 5674
subst 5637 5649 5638 5655 5675
subst 5637 5638 5622 5647 5676
= 5624 2579
refl 5603
law 5679
subst 5678 70 3328 3537 5680
subst 5634 5635 5622 5677 5681
refl 5604
law 5683
subst 5633 5603 5622 5682 5684
subst 5627 5628 5623 5632 5685
subst 5626 5604 5623 5686 5684
= 5619 143
= 5618 1
* 5621 1
* 127 549
* 5691 5
= 5692 1
* 17 5648
* 127 5650
= 5695 1
* 3328 542
spec 4066 542 4067
* 70 542
* 163 549
= 5700 5641
refl 5699
law 5702
subst 5701 70 3328 3537 5703
= 1 5700
spec 3938 542 4077
subst 5705 5699 5694 5706 5703
subst 5696 5699 5697 5704 5707
subst 5696 5697 5622 5698 5708
* 17 2535
* 127 4475
= 5711 268
refl 5710
law 5713
subst 5712 2535 5648 5659 5714
* 5691 1
* 127 2579
= 5716 5717
spec 4075 542 4076
spec 5718 1 5719
subst 5693 5710 5694 5715 5720
subst 5693 5694 5622 5709 5721
= 5618 64
refl 3760
law 5724
subst 5723 3759 5621 5644 5725
subst 5689 5690 5622 5722 5726
refl 5617
law 5728
subst 5688 3760 5622 5727 5729
subst 5620 5628 5623 5632 5730
subst 5620 5623 5604 5687 5731
+ 142 64
= 4464 5733
= 1 5610
refl 3759
law 5736
subst 5735 3759 394 1985 5737
refl 1589
law 5739
subst 5734 394 3759 5738 5740
subst 5616 5617 5604 5732 5741
subst 5615 1589 5604 5742 1985
+ 394 3328
= 5612 5744
refl 5609
law 5746
subst 5745 3759 394 1985 5747
subst 5613 1587 5604 5743 5748
* 5 5621
+ 5750 142
= 1 5612
+ 142 5750
+ 1 394
= 2625 5754
spec 15 142 1985
spec 5755 5750 5756
= 5612 2625
= 5611 1
* 5621 5
* 5691 17
= 5761 1
* 5 542
* 17 5763
* 17 549
* 127 5765
= 5766 1
* 1069 542
= 4059 4082
spec 3939 17 3940
spec 5769 542 5770
* 69 542
* 378 549
= 5773 5641
refl 5772
law 5775
subst 5774 69 1069 3418 5776
= 1 5773
= 1751 4015
spec 4075 5 4076
spec 5779 542 5780
subst 5778 5772 5764 5781 5776
subst 5767 5772 5768 5777 5782
subst 5767 5768 5750 5771 5783
* 17 3761
* 549 17
* 127 5786
= 5787 268
spec 5642 5 5643
refl 5785
law 5790
subst 5788 3761 5763 5789 5791
spec 5718 5 5719
subst 5762 5785 5764 5792 5793
subst 5762 5764 5750 5784 5794
= 5611 3328
refl 5608
law 5797
subst 5796 3759 5621 5644 5798
subst 5759 5760 5750 5795 5799
subst 5758 5608 5750 5800 5747
subst 5613 5753 5751 5757 5801
subst 5752 5609 5751 5802 5747
= 5595 2625
= 5594 1
* 542 1069
* 549 929
= 5807 1
* 5 3759
* 17 5610
= 5810 70
refl 5809
law 5812
subst 5811 3759 5621 5644 5813
* 5763 17
* 5765 1
* 17 2579
= 5816 5817
spec 3939 542 3940
spec 5818 17 5819
* 3761 17
* 5786 127
= 5822 3415
refl 5821
law 5824
subst 5823 3761 5763 5789 5825
= 1 5822
* 5786 1
* 549 70
= 5828 5829
spec 5670 5 5671
spec 5830 17 5831
subst 5827 5821 5806 5832 5825
subst 5808 5821 5815 5826 5833
subst 5808 5815 5809 5820 5834
subst 5808 5809 5750 5814 5835
= 5594 2579
refl 5601
law 5838
subst 5837 69 1069 3418 5839
subst 5805 5806 5750 5836 5840
refl 5602
law 5842
subst 5804 5601 5750 5841 5843
subst 5607 5753 5751 5757 5844
subst 5607 5751 5609 5803 5845
subst 5607 5609 5604 5749 5846
mp 5605 5606 5847
intro 5848
mp 5599 5600 5849
intro 5850
mp 5593 1985 5851
intro 5852
gen 5853
mp 1592 1985 5854
intro 5855
dne 5856
mp 5584 1985 5857
intro 5858
gen 5859
mp 1595 1985 5860
intro 5861
dne 5862
mp 5576 1985 5863
intro 5864
gen 5865
mp 1644 1985 5866
intro 5867
dne 5868
intro 5869
intro 5870
gen 5871
gen 5872
gen 5873
gen 5874
mp 1651 5568 5875
intro 5876
spec 4470 1 1985
= 1621 1619
spec 4458 5 1985
+ 142 3752
= 1 5881
refl 1619
law 5883
subst 5882 1619 1621 1985 5884
mp 5879 5880 5885
intro 5886
mp 4460 5878 5887
intro 5888
mp 4472 1985 5889
intro 5890
gen 5891
mp 1624 1985 5892
intro 5893
dne 5894
mp 4463 1985 5895
intro 5896
gen 5897
mp 1627 1985 5898
intro 5899
dne 5900
intro 5901
gen 5902
gen 5903
gen 5904
mp 1641 5877 5905
intro 5906
= 5272 5569
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 5457 5577
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
+ 549 4496
= 5922 5586
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
* 896 5
+ 720 5930
* 896 1
+ 542 5932
= 5931 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
* 720 148
+ 549 5941
= 5942 5586
imp 5943 89
all 5944
imp 5945 89
spec 5938 150 1985
* 549 150
+ 542 5948
* 549 25
+ 142 5950
= 5949 5951
spec 5944 25 1985
= 5942 1
+ 542 5610
+ 5955 4475
* 720 142
+ 549 5957
* 720 17
+ 5958 5959
= 5960 1
+ 394 5786
+ 5962 4475
+ 542 4950
+ 5964 5959
= 5965 1
+ 4476 5786
+ 542 5959
+ 5968 4950
= 5969 1
+ 5577 5786
+ 394 4496
+ 5972 4950
= 5973 1
+ 5765 142
+ 5641 5975
* 720 150
+ 394 5977
= 1 5978
= 5978 1
+ 5641 5765
+ 142 5981
* 5 720
* 127 720
+ 5983 5984
+ 394 5985
= 5986 1
+ 142 5765
+ 5641 5988
+ 394 5984
+ 5983 5990
+ 5983 1
= 5991 5992
spec 5755 5765 5756
refl 5989
law 5995
subst 5993 5988 5975 5994 5996
+ 394 5992
+ 5983 2625
= 5998 5999
+ 542 8
+ 5 2640
= 6001 6002
all 6003
spec 34 142 1985
spec 6004 5641 6005
spec 6000 5765 6006
subst 5987 5989 5976 5997 6007
= 5978 2625
= 5977 1
* 549 42
+ 5 127
* 720 6012
= 6013 1
+ 2579 5786
+ 4496 4950
= 6016 1
+ 5641 5786
+ 5983 4950
= 6019 5992
* 1 720
= 2731 6021
spec 66 549 1985
spec 6022 17 6023
refl 6018
law 6025
subst 6020 5786 5765 6024 6026
+ 1 4950
= 6016 6028
spec 6022 1 6023
refl 6015
law 6031
subst 6029 2579 5641 6030 6032
subst 6017 6018 5981 6027 6033
* 720 8
+ 4496 2731
= 6035 6036
* 896 8
+ 5930 5932
= 6038 6039
all 6040
spec 74 549 1985
spec 6041 1 6042
spec 6037 17 6043
subst 6014 6015 5981 6034 6044
= 5977 2731
+ 1 127
= 128 6047
spec 15 17 1985
spec 6048 1 6049
refl 5950
law 6051
subst 6046 25 42 6050 6052
subst 6010 6011 5981 6045 6053
refl 5951
law 6055
subst 6009 5950 5981 6054 6056
subst 5980 5982 5976 6008 6057
subst 5979 5951 5976 6058 6056
+ 5641 142
+ 6060 5765
+ 5983 394
+ 6062 5984
= 6063 1
+ 6062 1
= 6065 5999
* 17 896
+ 6067 5
+ 6068 1
+ 6067 8
= 6069 6070
all 6071
spec 23 5641 1985
spec 6072 142 6073
spec 6066 5765 6074
subst 6064 5989 5976 5997 6075
+ 6060 5786
+ 6062 4950
= 6078 6065
refl 6077
law 6080
subst 6079 5786 5765 6024 6081
= 5973 6028
= 5972 1
+ 142 5641
spec 5755 5641 5756
= 5972 2625
refl 5577
law 6088
subst 6087 2579 5641 6030 6089
subst 6084 6085 6060 6086 6090
refl 5971
law 6092
subst 6083 5577 6060 6091 6093
subst 5974 6077 6061 6082 6094
subst 5974 6061 5976 6076 6095
subst 5974 5976 5951 6059 6096
= 5969 6028
refl 5967
law 6099
subst 6098 4476 5577 1985 6100
subst 5970 5971 5951 6097 6101
+ 5765 394
+ 5650 6103
= 1 5969
+ 5650 394
+ 6106 5765
* 17 720
+ 6108 542
+ 6109 5984
= 6110 1
+ 394 5765
+ 5650 6112
+ 542 5984
+ 6108 6114
+ 6108 1
= 6115 6116
+ 1 542
= 2640 6118
spec 15 394 1985
spec 6119 5765 6120
refl 6113
law 6122
subst 6117 6112 6103 6121 6123
+ 6109 1
+ 6108 2640
= 6125 6126
* 127 896
+ 6128 5
+ 6129 1
+ 6128 8
= 6130 6131
all 6132
spec 23 5650 1985
spec 6133 394 6134
spec 6127 5765 6135
subst 6111 6113 6104 6124 6136
+ 6106 5786
+ 6109 4950
= 6139 6125
refl 6138
law 6141
subst 6140 5786 5765 6024 6142
= 5968 1
+ 394 5650
spec 6119 5650 6120
= 5968 2640
spec 6022 5 6023
refl 4476
law 6149
subst 6147 4475 5650 6148 6150
subst 6144 6145 6106 6146 6151
subst 6098 4476 6106 6152 6100
subst 5970 6138 6107 6143 6153
subst 5970 6107 6104 6137 6154
subst 6105 5967 6104 6155 6100
+ 6103 5650
+ 5984 542
+ 6158 6108
= 6159 1
+ 5765 6106
+ 5984 6116
+ 5984 1
+ 6108 6163
= 6162 6164
* 142 896
+ 6166 8
+ 6166 1
+ 5 6168
= 6167 6169
all 6170
spec 34 5765 1985
spec 6171 5650 6172
spec 6165 394 6173
+ 5765 6145
+ 542 6108
+ 5984 6176
= 6177 6163
refl 6175
law 6179
subst 6178 6145 6106 6146 6180
+ 6158 1
+ 5984 2640
= 6182 6183
+ 6166 5
+ 6185 1
= 6186 6167
all 6187
spec 23 5765 1985
spec 6188 394 6189
spec 6184 5650 6190
subst 6160 6175 6161 6181 6191
subst 6160 6161 6104 6174 6192
+ 6103 4475
+ 6158 5959
= 6195 6182
refl 6194
law 6197
subst 6196 4475 5650 6148 6198
+ 1 5959
= 5965 6200
= 5964 1
= 5964 2640
refl 5962
law 6204
subst 6203 5786 5765 6024 6205
subst 6202 6112 6103 6121 6206
refl 5963
law 6208
subst 6201 5962 6103 6207 6209
subst 5966 6194 6157 6199 6210
subst 5966 6157 6104 6193 6211
subst 5966 6104 5967 6156 6212
subst 5966 5967 5951 6102 6213
= 5960 6200
refl 5956
law 6216
subst 6215 5955 5962 1985 6217
subst 5961 5963 5951 6214 6218
+ 5691 542
+ 5650 6220
= 1 5960
+ 6220 5650
* 142 720
+ 6224 549
+ 6225 6108
= 6226 1
+ 5650 542
+ 5691 6228
+ 6224 6116
+ 6224 1
+ 6108 6231
= 6230 6232
* 394 896
+ 6234 8
+ 6234 1
+ 5 6236
= 6235 6237
all 6238
spec 34 5691 1985
spec 6239 5650 6240
spec 6233 542 6241
+ 542 5650
+ 5691 6243
+ 549 6108
+ 6224 6245
= 6246 6231
+ 549 1
+ 1 549
= 6248 6249
spec 15 542 1985
spec 6250 5650 6251
refl 6244
law 6253
subst 6247 6243 6228 6252 6254
+ 6225 1
+ 6224 6248
= 6256 6257
+ 6234 5
+ 6259 1
= 6260 6235
all 6261
spec 23 5691 1985
spec 6262 542 6263
spec 6258 5650 6264
subst 6227 6244 6229 6255 6265
subst 6227 6229 6221 6242 6266
+ 6220 4475
+ 6225 5959
= 6269 6256
refl 6268
law 6271
subst 6270 4475 5650 6148 6272
= 5958 1
+ 542 5691
spec 6250 5691 6251
= 5958 6248
spec 6022 127 6023
refl 5955
law 6279
subst 6277 5610 5691 6278 6280
subst 6274 6275 6220 6276 6281
subst 6215 5955 6220 6282 6217
subst 5961 6268 6223 6273 6283
subst 5961 6223 6221 6267 6284
subst 6222 5956 6221 6285 6217
+ 5650 5691
+ 542 6287
+ 6108 6224
+ 549 6289
= 6290 1
+ 5650 6275
+ 549 6224
+ 6108 6293
= 6294 6116
refl 6292
law 6296
subst 6295 6275 6220 6276 6297
+ 549 6116
+ 6108 6248
= 6299 6300
+ 720 8
+ 720 1
+ 5 6303
= 6302 6304
all 6305
spec 34 542 1985
spec 6306 5650 6307
spec 6301 5691 6308
subst 6291 6292 6221 6298 6309
= 5942 6248
= 5941 1
* 549 6012
+ 17 142
* 720 6314
= 6315 1
+ 4475 5610
+ 5959 5957
= 6318 1
+ 5650 5610
+ 6108 5957
= 6321 6116
refl 6320
law 6323
subst 6322 5610 5691 6278 6324
+ 1 5957
= 6318 6326
refl 6317
law 6328
subst 6327 4475 5650 6148 6329
subst 6319 6320 6287 6325 6330
* 720 25
+ 5959 2731
= 6332 6333
spec 6041 5 6042
spec 6334 127 6335
subst 6316 6317 6287 6331 6336
= 5941 2731
spec 5630 5 5631
refl 5948
law 6340
subst 6338 150 6012 6339 6341
subst 6312 6313 6287 6337 6342
refl 5949
law 6344
subst 6311 5948 6287 6343 6345
subst 5954 6288 6221 6310 6346
subst 5954 6221 5956 6286 6347
subst 5954 5956 5951 6219 6348
mp 5952 5953 6349
intro 6350
mp 5946 5947 6351
intro 6352
mp 5940 1985 6353
intro 6354
gen 6355
mp 5580 1985 6356
intro 6357
dne 6358
mp 5929 1985 6359
intro 6360
gen 6361
mp 5583 1985 6362
intro 6363
dne 6364
mp 5921 1985 6365
intro 6366
gen 6367
mp 1592 1985 6368
intro 6369
dne 6370
mp 5914 1985 6371
intro 6372
gen 6373
mp 1595 1985 6374
intro 6375
dne 6376
intro 6377
intro 6378
gen 6379
gen 6380
gen 6381
gen 6382
mp 1618 5907 6383
intro 6384
+ 127 161
= 1620 6386
imp 6387 89
all 6388
imp 6389 89
= 1620 161
imp 6391 89
all 6392
imp 6393 89
+ 142 5
= 1588 6395
imp 6396 89
all 6397
imp 6398 89
= 1588 142
imp 6400 89
all 6401
imp 6402 89
imp 6399 6403
imp 3695 6404
= 2535 18
imp 6406 89
all 6407
imp 6408 89
imp 6409 2548
imp 2539 6410
all 6411
spec 1572 127 1985
spec 6412 17 6413
spec 6405 163 6414
= 163 163
spec 6392 5 1985
refl 163
law 6418
mp 6416 6417 6419
intro 6420
mp 6394 6415 6421
= 268 1574
spec 6388 1 1985
= 761 1
= 1 6386
refl 1574
law 6427
subst 6426 1574 1575 1985 6428
+ 0 761
= 1 6430
= 6430 1
+ 0 3415
spec 3 3415 1985
= 6430 2
refl 1575
law 6436
subst 6435 268 3415 4043 6437
subst 6432 6433 3415 6434 6438
subst 6431 1575 3415 6439 6437
subst 6425 3415 1575 6440 4043
subst 6425 1575 1574 6429 6441
mp 6423 6424 6442
intro 6443
mp 6390 6422 6444
mp 1645 1985 6445
intro 6446
gen 6447
mp 1578 1985 6448
intro 6449
dne 6450
mp 272 1985 6451
intro 6452
gen 6453
mp 1581 1985 6454
intro 6455
dne 6456
intro 6457
gen 6458
gen 6459
mp 1585 6385 6460
intro 6461
+ 5 17
= 268 6463
imp 6464 89
all 6465
imp 6466 89
= 1620 18
imp 6468 89
all 6469
imp 6470 89
imp 6471 2106
imp 3338 6472
= 1588 18
imp 6474 89
all 6475
imp 6476 89
imp 6477 3695
imp 3347 6478
all 6479
spec 1567 17 1985
spec 6480 1 6481
spec 6473 5 6482
mp 1154 6483 1985
spec 4748 1 4749
subst 2106 8 13 6485 1985
mp 6467 6484 6486
intro 6487
intro 6488
gen 6489
gen 6490
gen 6491
mp 1573 6462 6492
intro 6493
+ 127 17
= 1620 6495
imp 6496 89
all 6497
= 1588 127
imp 6499 89
all 6500
imp 6501 89
+ 142 127
+ 6503 1
= 6504 142
imp 6505 89
all 6506
imp 6507 89
spec 102 142 1985
subst 2539 0 17 2041 6509
intro 6510
= 128 0
imp 6512 89
all 6513
imp 6514 89
spec 1480 17 1985
+ 127 142
+ 6517 1
+ 0 142
= 6518 6519
imp 6520 89
all 6521
imp 6522 89
+ 6395 1
+ 0 5
= 6524 6525
imp 6526 89
all 6527
imp 6528 89
= 143 0
imp 6530 89
all 6531
imp 6532 89
imp 6529 6533
+ 505 1
= 6535 18
imp 6536 89
all 6537
imp 6538 89
= 2625 17
imp 6540 89
all 6541
imp 6542 89
imp 6539 6543
all 6544
spec 181 17 1985
spec 6545 0 6546
spec 6534 127 6547
= 6504 6519
imp 6549 89
all 6550
imp 6551 89
= 6518 6503
imp 6553 89
all 6554
imp 6555 89
+ 142 394
+ 6557 1
+ 394 142
= 6558 6559
imp 6560 89
all 6561
imp 6562 89
+ 6559 1
= 6564 5
imp 6565 89
all 6566
imp 6567 89
= 6558 5
imp 6569 89
all 6570
imp 6571 89
imp 6568 6572
imp 6563 6573
+ 0 127
+ 394 542
+ 6576 1
= 6577 17
imp 6578 89
all 6579
imp 6580 89
= 6577 5
imp 6582 89
all 6583
imp 6584 89
imp 123 6585
imp 6581 6586
all 6587
+ 17 127
spec 140 6589 1985
spec 6588 6495 6590
spec 6574 6575 6591
= 6589 6495
= 6517 1
imp 6594 6572
spec 125 6589 1985
spec 6595 6495 6596
= 1 6503
spec 5630 17 5631
refl 6495
law 6600
subst 6598 6495 6589 6599 6601
mp 6593 6597 6602
mp 6556 6592 6603
= 143 6519
imp 6605 89
all 6606
imp 6607 89
= 6564 394
imp 6609 89
all 6610
imp 6611 89
imp 2637 6568
imp 6612 6613
+ 542 394
+ 6615 1
= 6616 17
imp 6617 89
all 6618
imp 6619 89
= 6616 5
imp 6621 89
all 6622
imp 6623 89
imp 123 6624
imp 6620 6625
all 6626
spec 140 6495 1985
spec 6627 127 6628
spec 6614 6575 6629
mp 6508 6630 1985
= 127 6575
= 142 1
imp 6633 2637
spec 125 127 1985
spec 6634 6575 6635
= 1 6519
spec 3 127 1985
refl 6575
law 6639
subst 6637 6575 127 6638 6640
mp 6632 6636 6641
mp 6608 6631 6642
mp 6552 6604 6643
mp 6523 6548 6644
mp 6515 6516 6645
mp 780 6511 6646
intro 6647
= 4889 142
imp 6649 89
all 6650
imp 6651 89
= 6504 1586
imp 6653 89
all 6654
imp 6655 89
= 6564 3759
imp 6657 89
all 6658
imp 6659 89
+ 3759 1
= 6661 5
imp 6662 89
all 6663
imp 6664 89
imp 6665 6568
imp 6660 6666
spec 6627 1620 6628
spec 6667 127 6668
= 6495 1620
= 6503 1
imp 6671 6568
spec 125 6495 1985
spec 6672 1620 6673
= 1 1586
refl 1620
law 6676
subst 6675 1620 6495 1985 6677
mp 6670 6674 6678
mp 6656 6669 6679
= 4677 142
imp 6681 89
all 6682
imp 6683 89
= 4889 3752
imp 6685 89
all 6686
imp 6687 89
* 542 127
= 6661 6689
imp 6690 89
all 6691
imp 6692 89
+ 6689 1
= 6694 5
imp 6695 89
all 6696
imp 6697 89
imp 6698 6665
imp 6693 6699
+ 5610 1
= 6701 17
imp 6702 89
all 6703
imp 6704 89
= 6701 5
imp 6706 89
all 6707
imp 6708 89
imp 123 6709
imp 6705 6710
all 6711
spec 140 1620 1985
spec 6712 761 6713
spec 6700 127 6714
= 2625 394
imp 6716 89
all 6717
imp 6718 89
= 2640 542
imp 6720 89
all 6721
imp 6722 89
= 6661 3761
imp 6724 89
all 6725
imp 6726 89
imp 123 6727
imp 6723 6728
= 6248 549
imp 6730 89
all 6731
imp 6732 89
+ 5786 1
= 6734 4475
imp 6735 89
all 6736
imp 6737 89
imp 123 6738
imp 6733 6739
all 6740
= 6303 127
imp 6742 89
all 6743
imp 6744 89
+ 5959 1
= 6746 163
imp 6747 89
all 6748
imp 6749 89
imp 123 6750
imp 6745 6751
all 6752
all 6753
spec 172 142 1985
spec 6754 142 6755
spec 6741 1 6756
spec 6729 5 6757
spec 107 142 1985
mp 6719 6758 6759
imp 302 294
spec 221 5 1985
spec 6761 1 6762
mp 215 6763 1985
mp 219 6760 6764
mp 6688 6715 6765
= 761 127
= 3752 1
imp 6768 6698
spec 125 761 1985
spec 6769 127 6770
mp 6767 6771 1985
mp 6684 6766 6772
mp 6652 6680 6773
mp 6508 6648 6774
mp 6502 1985 6775
intro 6776
= 2535 142
imp 6778 89
all 6779
imp 6780 89
spec 6779 1 1985
= 4456 6503
+ 1 3761
= 6784 5629
= 3761 142
imp 6785 6786
+ 1 5786
= 6788 13
= 5786 5
imp 6789 6790
all 6791
spec 46 1588 1985
spec 6792 127 6793
spec 6787 142 6794
= 5272 1
+ 3752 1588
+ 6689 3761
= 6798 1
* 394 25
* 542 150
= 6801 1
= 6801 2535
refl 6800
law 6804
subst 6803 25 5 1985 6805
subst 6802 1586 6503 1985 6806
= 1 6801
* 542 128
+ 6689 2535
= 6809 6810
* 549 8
+ 4475 2579
= 6812 6813
all 6814
spec 74 394 1985
spec 6815 17 6816
spec 6811 1 6817
subst 6808 6800 6797 6818 6805
subst 6799 6800 6503 6807 6819
= 5272 6784
= 1 6689
refl 3752
law 6823
subst 6822 3752 142 1985 6824
refl 4456
law 6826
subst 6821 142 3752 6825 6827
subst 6796 6797 6503 6820 6828
mp 6783 6795 6829
mp 6499 6782 6830
intro 6831
mp 6781 1985 6832
intro 6833
gen 6834
mp 122 1985 6835
intro 6836
dne 6837
mp 6502 1985 6838
intro 6839
mp 215 6777 6840
intro 6841
dne 6842
mp 6502 1985 6843
intro 6844
gen 6845
mp 6498 1985 6846
intro 6847
dne 6848
mp 3338 1985 6849
intro 6850
gen 6851
mp 271 1985 6852
intro 6853
dne 6854
intro 6855
intro 6856
gen 6857
gen 6858
gen 6859
mp 1568 6494 6860
intro 6861
mp 1543 1985 1985
intro 6863
intro 6864
mp 1545 1985 6865
intro 6866
dne 6867
mp 298 1985 1985
intro 6869
intro 6870
mp 1542 6868 6871
intro 6872
dne 6873
mp 298 1985 6874
mp 1545 1985 5323
intro 6876
dne 6877
mp 446 1985 6878
imp 527 446
imp 398 6880
all 6881
imp 6882 89
imp 3430 6883
imp 6884 89
imp 6885 89
imp 3551 6886
mp 6885 1985 1985
intro 6888
intro 6889
mp 6887 1985 6890
intro 6891
dne 6892
mp 6882 1985 1985
intro 6894
intro 6895
mp 6884 6893 6896
intro 6897
dne 6898
spec 6881 1 6899
mp 527 6900 1985
mp 446 6901 1985
intro 6902
intro 6903
gen 6904
mp 1549 6879 6905
intro 6906
mp 1552 6875 6907
intro 6908
intro 6909
gen 6910
gen 6911
gen 6912
mp 1559 6862 6913
intro 6914
imp 1514 89
all 6916
imp 6917 89
imp 4673 89
all 6919
imp 6920 89
spec 6919 1 1985
imp 791 4673
imp 766 4701
all 6924
imp 4796 4727
all 6926
all 6927
spec 1518 127 1985
spec 6928 17 6929
spec 6925 5 6930
spec 6923 1 6931
mp 822 6932 1985
mp 1514 6922 6933
intro 6934
mp 6921 1985 6935
intro 6936
gen 6937
mp 1493 1985 6938
intro 6939
dne 6940
mp 6918 1985 6941
intro 6942
gen 6943
mp 1496 5092 6944
intro 6945
dne 6946
mp 1535 1985 6947
intro 6948
= 5 5
imp 206 6950
+ 59 17
= 6952 17
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 201 6957
imp 6958 89
imp 259 6959
imp 6960 89
imp 6951 6961
imp 6962 89
spec 1533 5 1985
intro 3251
mp 6951 1985 6965
mp 6960 6966 5159
intro 6967
mp 6963 6964 6968
intro 6969
mp 1535 1985 6970
intro 6971
mp 207 6949 6972
intro 6973
dne 6974
gen 6975
gen 6976
mp 1537 6915 6977
intro 6978
= 246 183
imp 6980 89
all 6981
imp 6982 89
imp 201 259
imp 6983 6984
imp 123 259
imp 255 6986
all 6987
spec 140 51 1985
spec 6988 208 6989
spec 6985 17 6990
imp 112 250
spec 190 0 1985
spec 6992 1 6993
mp 112 6994 5086
mp 250 6991 6995
mp 821 1985 4258
intro 6997
dne 6998
mp 453 6996 6999
mp 523 2037 7000
mp 2032 7001 2041
intro 7002
dne 7003
intro 7004
mp 1502 1985 7005
mp 453 1985 6999
spec 1505 5 1985
mp 821 1985 4811
intro 7009
dne 7010
mp 819 7008 7011
intro 7012
mp 1507 7007 7013
intro 7014
intro 7015
mp 1511 7006 7016
intro 7017
intro 7018
gen 7019
gen 7020
gen 7021
gen 7022
mp 1519 6979 7023
intro 7024
spec 367 1 1985
mp 259 7026 1985
imp 807 89
all 7028
imp 7029 89
imp 4589 89
all 7031
imp 7032 89
subst 1399 5 208 1985 3251
= 7 183
imp 7035 89
all 7036
imp 7037 89
* 183 1
+ 7039 5
= 7040 142
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
imp 7047 89
all 7048
spec 330 1 1985
spec 329 17 7050
* 313 5
+ 7052 1
= 7053 394
imp 7054 89
imp 2435 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
+ 598 1
= 7064 542
imp 7065 89
imp 2511 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
spec 7072 1 1985
imp 616 7042
imp 7076 89
spec 7058 5 1985
mp 616 1985 1985
mp 7041 7079 1985
intro 7080
mp 7077 7078 7081
intro 7082
mp 7060 7075 7083
intro 7084
mp 7074 1985 7085
intro 7086
gen 7087
mp 7043 1985 7088
intro 7089
dne 7090
intro 7091
mp 7044 1985 1985
intro 7093
intro 7094
mp 7046 1985 7095
intro 7096
dne 7097
mp 7044 7092 7098
intro 7099
mp 7038 1985 1985
intro 7101
intro 7102
mp 7046 1985 7103
intro 7104
dne 7105
mp 7038 7100 7106
intro 7107
mp 7047 7108 1985
mp 7063 1985 7109
intro 7110
gen 7111
mp 7049 7051 7112
intro 7113
dne 7114
subst 7033 208 5 7034 7115
mp 7030 1985 7116
intro 7117
gen 7118
mp 211 7027 7119
intro 7120
dne 7121
intro 7122
gen 7123
gen 7124
mp 1500 7025 7125
intro 7126
mp 102 1985 3872
spec 92 1 1985
mp 92 1985 7129
intro 1985
intro 7131
gen 7132
mp 1484 7130 7133
intro 7134
mp 1487 7128 7135
intro 7136
gen 7137
mp 1491 7127 7138
intro 7139
spec 229 1 1985
spec 228 0 7141
mp 1479 7142 1985
mp 112 7143 5086
intro 7144
gen 7145
mp 1481 7140 7146
intro 7147
spec 3240 1 3241
mp 1120 1985 1985
intro 7150
intro 7151
mp 1210 1985 7152
intro 7153
dne 7154
mp 1120 7149 7155
subst 1205 1 51 1985 5154
mp 3238 7156 7157
intro 7158
spec 1472 1 1985
mp 1471 7160 1985
mp 1203 7159 7161
intro 7162
intro 7163
gen 7164
mp 1476 7148 7165
intro 7166
spec 1466 1 1985
spec 1465 51 7168
mp 1471 7169 1985
mp 97 7170 3571
intro 7171
gen 7172
mp 1473 7167 7173
intro 7174
imp 294 768
imp 136 7176
spec 229 5 1985
spec 7177 1 7178
imp 207 136
imp 1154 7180
spec 1347 5 1985
spec 7181 1 7182
mp 944 7183 1985
mp 207 7184 1985
mp 123 7179 7185
spec 1347 1 1985
spec 1346 5 7187
mp 298 7188 1985
mp 1340 7189 1985
mp 219 7186 7190
mp 119 1985 7191
intro 7192
subst 119 0 5 3866 1985
intro 7194
= 48 17
imp 7196 89
all 7197
imp 7198 89
spec 1338 5 1985
subst 446 1 0 1985 1985
mp 7199 7200 7201
mp 781 7195 7202
subst 1205 1 5 7203 5154
mp 119 1985 7204
intro 7205
mp 207 7193 7206
intro 7207
dne 7208
mp 119 1985 7209
intro 7210
subst 768 0 1 5155 1985
intro 7212
spec 1338 1 1985
subst 298 5 0 1985 1985
mp 1337 7214 7215
mp 206 7213 7216
mp 119 1985 7217
intro 7218
mp 1340 7211 7219
intro 7220
dne 7221
intro 7222
intro 7223
gen 7224
gen 7225
mp 1467 7175 7226
intro 7227
spec 1453 1 1985
mp 1450 1985 1985
intro 7230
intro 7231
mp 1452 7229 7232
intro 7233
dne 7234
imp 527 89
imp 453 7236
imp 1120 7237
spec 7238 1 1985
mp 1120 7239 1985
mp 409 7240 1985
imp 1154 944
imp 3430 7242
spec 1158 1 1985
spec 1157 5 7244
spec 7243 17 7245
mp 298 7246 1985
mp 3430 7247 1985
mp 446 7241 7248
intro 7249
intro 7250
intro 7251
gen 7252
mp 1445 7150 7253
intro 7254
mp 1448 7235 7255
intro 7256
mp 1417 1985 1985
intro 7258
intro 7259
mp 1456 1985 7260
intro 7261
dne 7262
mp 1417 7257 7263
intro 7264
mp 1456 1985 6871
intro 7266
dne 7267
mp 298 7265 7268
intro 7269
mp 1457 1985 1985
intro 7271
intro 7272
mp 1459 1985 7273
intro 7274
dne 7275
mp 1457 7270 7276
intro 7277
mp 1459 1985 7152
intro 7279
dne 7280
mp 1120 7278 7281
intro 7282
mp 1460 7283 1985
intro 7284
gen 7285
gen 7286
mp 1463 7228 7287
intro 7288
mp 1120 1985 7155
spec 1225 1 1985
spec 1224 5 7291
mp 298 7292 1985
mp 1120 7293 1985
mp 409 7294 1985
mp 1405 7295 1985
intro 7296
intro 7297
intro 7298
gen 7299
mp 1445 7290 7300
intro 7301
intro 7302
mp 1449 1985 7303
spec 1359 1 1985
mp 1120 7305 1985
mp 1212 7306 1985
spec 1429 1 1985
mp 1120 7308 1985
mp 409 7309 1985
mp 298 7310 1985
intro 7311
mp 409 1985 1985
intro 7313
intro 7314
mp 1350 1985 7315
intro 7316
dne 7317
mp 409 7312 7318
intro 7319
mp 1350 1985 7152
intro 7321
dne 7322
mp 1120 7320 7323
intro 7324
mp 1351 1985 1985
intro 7326
intro 7327
mp 1353 1985 7328
intro 7329
dne 7330
mp 1351 7325 7331
intro 7332
mp 1353 1985 6871
intro 7334
dne 7335
mp 298 7333 7336
intro 7337
mp 1354 7338 1985
mp 89 1985 7339
intro 7340
gen 7341
mp 1356 7307 7342
intro 7343
dne 7344
intro 7345
dne 7346
intro 7347
mp 1445 1985 1985
intro 7349
intro 7350
mp 1447 1985 7351
intro 7352
dne 7353
mp 1445 7348 7354
intro 7355
mp 1447 1985 7152
intro 7357
dne 7358
mp 1120 7356 7359
intro 7360
mp 1448 7361 1985
intro 7362
mp 1450 7304 7363
intro 7364
gen 7365
mp 1454 7289 7366
intro 7367
mp 1427 1985 3258
spec 1224 17 7291
mp 446 7370 1985
mp 1120 7371 1985
mp 453 7372 1985
all 7238
= 695 1361
imp 7375 89
all 7376
imp 7377 89
= 592 369
imp 7379 89
all 7380
imp 7381 89
imp 398 89
imp 409 7383
imp 1120 7384
all 7385
imp 3299 89
imp 7386 7387
imp 7382 7388
imp 1120 7389
imp 3296 7390
spec 1422 17 1985
spec 7391 5 7392
mp 1861 7393 1985
mp 1221 7394 1985
mp 7378 7395 1985
mp 7374 7396 1985
mp 1867 7373 7397
intro 7398
intro 7399
intro 7400
gen 7401
mp 1430 7369 7402
intro 7403
mp 1433 3243 7404
intro 7405
intro 7406
intro 7407
intro 7408
intro 7409
gen 7410
gen 7411
mp 1442 7368 7412
intro 7413
= 246 845
imp 7415 89
all 7416
imp 7417 89
imp 1120 259
imp 7418 7419
spec 6988 845 6989
spec 7420 1 7421
spec 117 51 1985
mp 7418 7422 7423
mp 1120 7424 1985
mp 259 7026 7425
imp 219 7236
imp 1120 7427
all 7428
= 592 1243
imp 7430 89
all 7431
imp 7432 89
imp 219 7383
imp 1120 7434
all 7435
imp 7436 7387
imp 7433 7437
imp 3296 7438
spec 1409 17 1985
spec 7439 1 7440
mp 1861 7441 1985
subst 7382 5 208 1985 1985
mp 1374 7442 7443
imp 786 7383
imp 1120 7445
spec 7446 1 1985
mp 1120 7447 1985
subst 1501 17 6 1985 2040
spec 190 1 1985
spec 189 5 7450
mp 219 7451 1985
subst 201 6 17 7449 7452
mp 453 7448 7453
intro 7454
intro 7455
gen 7456
mp 7429 7444 7457
mp 1867 1985 7458
intro 7459
gen 7460
mp 211 7426 7461
intro 7462
dne 7463
intro 7464
intro 7465
intro 7466
intro 7467
gen 7468
gen 7469
mp 1423 7414 7470
intro 7471
= 1249 142
imp 7473 89
all 7474
imp 7475 89
imp 7433 89
imp 7476 7477
imp 7478 89
imp 7479 123
all 7480
imp 7481 1170
imp 1120 7482
all 7483
imp 7484 89
imp 1221 7485
imp 7486 89
imp 1405 7487
imp 7487 1405
imp 7489 89
imp 7488 7490
spec 1394 5 1985
mp 7489 1985 1985
intro 7493
intro 7494
mp 7491 7492 7495
intro 7496
dne 7497
imp 294 7236
imp 1120 7499
spec 7500 1 1985
mp 1120 7501 1985
imp 3081 89
imp 7503 294
spec 1162 5 1985
spec 7504 1 7505
imp 7479 89
all 7507
spec 1289 17 1985
= 592 142
imp 7510 89
all 7511
imp 7512 89
spec 196 127 1985
* 313 313
+ 7515 1
= 7516 142
imp 7517 89
all 7518
imp 7519 89
= 592 7515
imp 7521 89
all 7522
imp 7523 89
* 591 591
= 2107 7525
imp 7526 89
all 7527
imp 7528 89
+ 7525 1
= 7530 5
imp 7531 89
all 7532
imp 7533 89
imp 7534 2633
imp 7529 7535
= 2437 17
imp 7537 89
all 7538
imp 7539 89
= 2437 5
imp 7541 89
all 7542
imp 7543 89
imp 123 7544
imp 7540 7545
all 7546
* 183 183
spec 140 313 1985
spec 7547 7548 7549
spec 7536 127 7550
mp 7524 7551 1985
= 7516 369
imp 7553 89
all 7554
imp 7555 89
= 7530 1361
imp 7557 89
all 7558
imp 7559 89
= 1362 5
imp 7561 89
all 7562
imp 7563 89
imp 7564 7534
imp 7560 7565
* 593 593
+ 7567 1
= 7568 17
imp 7569 89
all 7570
imp 7571 89
= 7568 5
imp 7573 89
all 7574
imp 7575 89
imp 123 7576
imp 7572 7577
all 7578
* 1 1
spec 140 7548 1985
spec 7579 7580 7581
spec 7566 127 7582
= 592 17
imp 7584 89
all 7585
imp 7586 89
= 592 5
imp 7588 89
all 7589
imp 7590 89
= 7530 69
imp 7592 89
all 7593
imp 7594 89
imp 7591 7595
imp 7587 7596
= 2107 127
imp 7598 89
all 7599
imp 7600 89
* 593 17
+ 7602 1
= 7603 163
imp 7604 89
all 7605
imp 7606 89
imp 123 7607
imp 7601 7608
all 7609
= 2437 127
imp 7611 89
all 7612
imp 7613 89
* 2436 17
+ 7615 1
= 7616 163
imp 7617 89
all 7618
imp 7619 89
imp 123 7620
imp 7614 7621
all 7622
all 7623
spec 172 183 1985
spec 7624 1 7625
spec 7610 183 7626
spec 7597 1 7627
imp 136 7591
imp 1294 7629
= 2107 17
imp 7631 89
all 7632
imp 7633 89
imp 123 2633
imp 7634 7635
all 7636
spec 140 183 1985
spec 7637 5 7638
spec 7630 1 7639
mp 3077 7640 1985
= 1249 394
imp 7642 89
all 7643
imp 7644 89
= 2107 1243
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7645 7650
imp 7651 89
imp 7652 136
spec 7653 1 1985
mp 7479 7654 1985
mp 123 7641 7655
mp 3081 7628 7656
mp 3081 7657 7656
mp 7556 7583 7658
mp 7476 1985 1985
intro 7660
intro 7661
mp 7478 1985 7662
intro 7663
dne 7664
mp 7476 7659 7665
mp 7520 7552 7666
mp 7513 7514 7667
mp 89 1985 7668
intro 7669
gen 7670
mp 7508 7509 7671
intro 7672
dne 7673
intro 7674
mp 1160 7506 7675
mp 219 7502 7676
mp 446 7677 1985
intro 7678
intro 7679
intro 7680
gen 7681
mp 7484 3243 7682
intro 7683
mp 7487 7498 7684
intro 7685
intro 7686
intro 7687
gen 7688
gen 7689
mp 1410 7472 7690
intro 7691
imp 1377 89
all 7693
spec 1289 5 1985
imp 3081 1212
imp 1861 7696
imp 1154 7697
spec 1225 5 1985
spec 7698 17 7699
mp 3430 7700 1985
mp 1221 7701 1985
= 695 183
imp 7703 89
all 7704
imp 7705 89
imp 201 3081
imp 7706 7707
imp 123 7591
imp 7587 7709
all 7710
spec 140 6 1985
spec 7711 208 7712
spec 7708 17 7713
= 695 6
imp 7715 89
all 7716
imp 7717 89
imp 136 7718
spec 190 5 1985
spec 7719 1 7720
imp 7479 136
spec 7722 1 1985
mp 1377 7723 1985
mp 123 7721 7724
mp 188 7714 7725
imp 7479 786
spec 1319 17 1985
mp 1861 1985 1985
intro 7729
intro 7730
mp 1866 1985 7731
intro 7732
dne 7733
mp 1861 7728 7734
spec 7727 1 7735
mp 1377 7736 1985
mp 453 7726 7737
mp 4636 7702 7738
mp 1867 7739 1985
mp 89 1985 7740
intro 7741
gen 7742
mp 7694 7695 7743
intro 7744
dne 7745
intro 7746
intro 7747
intro 7748
gen 7749
mp 1386 7290 7750
intro 7751
intro 7752
mp 1390 1985 7753
imp 7652 123
all 7755
imp 7756 7236
imp 1120 7757
spec 7758 1 1985
imp 3239 1120
imp 259 7760
spec 225 51 1985
spec 7761 1 7762
spec 1343 1 1985
spec 1342 17 7764
= 64 17
spec 444 5 1985
subst 2818 59 17 1985 3334
mp 7766 7767 7768
intro 7769
mp 446 7765 7770
spec 7420 17 7421
mp 7418 7772 7423
mp 1861 7773 1985
mp 523 2037 7774
mp 2032 7775 2041
intro 7776
mp 1760 7771 7777
mp 206 7778 5088
intro 7779
mp 2034 5087 7780
mp 259 7763 7781
imp 3081 769
spec 204 5 1985
spec 7783 17 7784
mp 4636 7785 1985
spec 53 5 1985
subst 1424 51 1 7157 7787
subst 3327 59 5 7788 3333
subst 768 59 17 1985 7789
mp 1714 7786 7790
intro 7791
refl 51
law 7793
subst 1203 51 1 1985 7794
mp 1203 7792 7795
intro 7796
mp 3239 7782 7797
mp 1120 7759 7798
= 1362 142
imp 7800 89
all 7801
imp 7802 89
* 127 127
+ 7804 1
= 7805 394
imp 7806 89
all 7807
imp 7808 89
imp 7809 7653
= 1362 542
imp 7811 89
all 7812
imp 7813 89
= 1249 542
imp 7815 89
all 7816
imp 7817 89
= 2437 1243
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7818 7823
imp 7824 89
imp 7825 123
imp 7814 7826
all 7827
spec 1381 127 1985
spec 7828 5 7829
spec 7810 1 7830
all 789
imp 7832 89
= 1362 378
imp 7834 89
all 7835
imp 7836 89
= 7805 751
imp 7838 89
all 7839
imp 7840 89
= 4775 5
imp 7842 89
all 7843
imp 7844 89
= 7805 5
imp 7846 89
all 7847
imp 7848 89
imp 7845 7849
imp 7841 7850
* 142 142
+ 7852 1
= 7853 17
imp 7854 89
all 7855
imp 7856 89
= 7853 5
imp 7858 89
all 7859
imp 7860 89
imp 123 7861
imp 7857 7862
all 7863
spec 140 369 1985
spec 7864 69 7865
spec 7851 127 7866
= 128 142
imp 7868 89
all 7869
imp 7870 89
= 7805 761
imp 7872 89
all 7873
imp 7874 89
imp 136 7875
imp 7871 7876
= 143 394
imp 7878 89
all 7879
imp 7880 89
= 162 1586
imp 7882 89
all 7883
imp 7884 89
imp 123 7885
imp 7881 7886
all 7887
= 2625 127
imp 7889 89
all 7890
imp 7891 89
= 4677 163
imp 7893 89
all 7894
imp 7895 89
imp 123 7896
imp 7892 7897
all 7898
all 7899
spec 172 5 1985
spec 7900 17 7901
spec 7888 5 7902
spec 7877 5 7903
imp 132 89
imp 665 89
imp 7906 393
spec 221 17 1985
spec 7907 5 7908
mp 7905 7909 1985
mp 405 7904 7910
mp 4118 7911 4140
mp 7837 7867 7912
= 69 127
imp 4827 7845
spec 125 69 1985
spec 7915 127 7916
mp 7914 7917 1985
mp 7833 7913 7918
mp 7803 7831 7919
mp 7479 7920 1985
intro 7921
gen 7922
mp 7481 7799 7923
mp 446 7924 7770
mp 89 1985 7925
intro 7926
all 7722
spec 7758 5 1985
mp 1221 7929 1985
= 7805 142
imp 7931 89
all 7932
imp 7933 89
= 7853 394
imp 7935 89
all 7936
imp 7937 89
imp 7652 665
imp 7938 7939
spec 7828 17 7829
spec 7940 1 7941
= 7805 378
imp 7943 89
all 7944
imp 7945 89
= 7853 751
imp 7947 89
all 7948
imp 7949 89
imp 7845 7861
imp 7950 7951
* 394 394
+ 7953 1
= 7954 17
imp 7955 89
all 7956
imp 7957 89
= 7954 5
imp 7959 89
all 7960
imp 7961 89
imp 123 7962
imp 7958 7963
all 7964
spec 140 1361 1985
spec 7965 69 7966
spec 7952 127 7967
= 143 142
imp 7969 89
all 7970
imp 7971 89
= 7853 761
imp 7973 89
all 7974
imp 7975 89
imp 665 7976
imp 7972 7977
= 4677 1586
imp 7979 89
all 7980
imp 7981 89
imp 123 7982
imp 6719 7983
all 7984
= 2640 127
imp 7986 89
all 7987
imp 7988 89
= 6661 163
imp 7990 89
all 7991
imp 7992 89
imp 123 7993
imp 7989 7994
all 7995
all 7996
spec 172 17 1985
spec 7997 17 7998
spec 7985 17 7999
spec 7978 5 8000
mp 2175 8001 2177
mp 132 8002 1985
mp 7946 7968 8003
mp 7833 8004 7918
mp 7934 7942 8005
mp 7479 8006 1985
intro 8007
gen 8008
mp 7928 7930 8009
mp 3430 8010 1985
mp 89 1985 8011
intro 8012
mp 215 7927 8013
intro 8014
dne 8015
mp 89 1985 8016
intro 8017
gen 8018
mp 297 1985 8019
intro 8020
dne 8021
intro 8022
mp 409 8023 7318
intro 8024
mp 1120 8025 7323
intro 8026
mp 1351 8027 7331
intro 8028
mp 298 8029 7336
intro 8030
mp 1354 8031 1985
mp 89 1985 8032
intro 8033
gen 8034
mp 1356 7307 8035
intro 8036
dne 8037
intro 8038
dne 8039
intro 8040
mp 1386 1985 1985
intro 8042
intro 8043
mp 1388 1985 8044
intro 8045
dne 8046
mp 1386 8041 8047
intro 8048
mp 1388 1985 7152
intro 8050
dne 8051
mp 1120 8049 8052
intro 8053
mp 1389 8054 1985
intro 8055
mp 1391 7754 8056
intro 8057
gen 8058
mp 1395 7692 8059
intro 8060
spec 1162 1 1985
spec 1161 5 8062
= 695 127
imp 8064 89
all 8065
imp 8066 89
spec 196 17 1985
+ 1243 1
= 8069 127
imp 8070 89
all 8071
imp 8072 89
= 592 7548
imp 8074 89
all 8075
imp 8076 89
+ 7548 1
= 8078 5
imp 8079 89
all 8080
imp 8081 89
imp 8082 7591
imp 8077 8083
* 208 208
spec 7637 8085 7638
spec 8084 17 8086
mp 1374 1985 1985
intro 8088
intro 8089
mp 1376 1985 8090
intro 8091
dne 8092
mp 1374 8087 8093
= 8069 1361
imp 8095 89
all 8096
imp 8097 89
= 8078 7804
imp 8099 89
all 8100
imp 8101 89
imp 7849 8082
imp 8102 8103
= 7516 17
imp 8105 89
all 8106
imp 8107 89
= 7516 5
imp 8109 89
all 8110
imp 8111 89
imp 123 8112
imp 8108 8113
all 8114
spec 140 8085 1985
spec 8115 369 8116
spec 8104 17 8117
= 8078 163
imp 8119 89
all 8120
imp 8121 89
imp 201 8122
imp 4636 8123
= 695 142
imp 8125 89
all 8126
imp 8127 89
* 313 17
+ 8129 1
= 8130 761
imp 8131 89
all 8132
imp 8133 89
imp 123 8134
imp 8128 8135
all 8136
* 591 17
+ 8138 1
= 8139 163
imp 8140 89
all 8141
imp 8142 89
imp 123 8143
imp 1294 8144
all 8145
all 8146
spec 172 208 1985
spec 8147 5 8148
spec 8137 208 8149
spec 8124 5 8150
mp 409 8151 1985
mp 409 8152 1985
mp 8098 8118 8153
mp 1366 8154 1985
mp 8073 8094 8155
mp 8067 8068 8156
intro 8157
mp 1349 8063 8158
intro 8159
intro 8160
gen 8161
gen 8162
gen 8163
mp 1382 8061 8164
intro 8165
spec 1332 1 1985
mp 1120 8167 1985
mp 1212 8168 1985
imp 453 89
imp 1120 8170
imp 8171 89
imp 8172 89
imp 446 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
spec 8176 1 1985
spec 1342 5 7764
mp 298 8180 1985
= 0 5
spec 2035 5 2036
spec 7420 5 7421
mp 7418 8184 7423
mp 1221 8185 1985
mp 255 8183 8186
mp 8182 8187 3866
intro 8188
mp 1340 8181 8189
mp 206 8190 5088
intro 8191
mp 2034 5087 8192
mp 259 7763 8193
mp 1203 1985 7795
intro 8195
mp 3239 8194 8196
mp 1120 1985 8197
spec 225 1 1985
spec 224 5 8199
mp 1340 7189 8189
mp 219 8200 8201
mp 1321 8202 1985
mp 409 8198 8203
intro 8204
mp 1351 6869 8205
intro 8206
mp 1354 8179 8207
intro 8208
intro 8209
mp 1321 1985 1985
intro 8211
intro 8212
mp 1323 1985 8213
intro 8214
dne 8215
mp 1321 8210 8216
intro 8217
mp 1204 1985 1985
intro 8219
intro 8220
mp 1323 1985 8221
intro 8222
dne 8223
mp 1204 8218 8224
intro 8225
mp 1324 1985 1985
intro 8227
intro 8228
mp 1326 1985 8229
intro 8230
dne 8231
mp 1324 8226 8232
intro 8233
mp 1326 1985 6871
intro 8235
dne 8236
mp 298 8234 8237
intro 8238
mp 1327 8239 1985
mp 8178 1985 8240
intro 8241
gen 8242
mp 1329 8169 8243
intro 8244
dne 8245
intro 8246
intro 8247
gen 8248
mp 1360 8166 8249
intro 8250
all 829
imp 8252 89
= 128 163
imp 8254 89
all 8255
imp 8256 89
= 143 161
imp 8258 89
all 8259
imp 8260 89
= 162 5
imp 8262 89
all 8263
imp 8264 89
imp 8265 665
imp 8261 8266
imp 123 2637
imp 6543 8268
all 8269
spec 140 17 1985
spec 8270 70 8271
spec 8267 5 8272
= 143 761
imp 8274 89
all 8275
imp 8276 89
imp 259 8277
spec 289 17 1985
spec 8278 1 8279
mp 259 8280 5091
mp 8257 8273 8281
imp 5530 8265
spec 125 70 1985
spec 8283 5 8284
mp 839 8285 1985
mp 8253 8282 8286
intro 8287
= 163 268
subst 8289 1 0 1985 3539
subst 5530 4609 0 4625 8290
subst 768 70 0 8291 5543
mp 781 1985 8292
intro 8293
mp 207 8288 8294
mp 132 1985 8295
intro 8296
gen 8297
mp 943 1985 8298
intro 8299
dne 8300
intro 8301
intro 8302
gen 8303
gen 8304
mp 1348 8251 8305
intro 8306
mp 206 1985 7216
intro 8308
intro 8309
intro 8310
gen 8311
gen 8312
mp 1344 8307 8313
intro 8314
spec 49 1 1985
= 1 4828
refl 48
law 8318
subst 8317 48 5 1985 8319
subst 768 48 0 8316 8320
mp 781 1985 8321
intro 8322
gen 8323
mp 1336 1985 8324
intro 8325
dne 8326
intro 8327
gen 8328
mp 1339 8315 8329
intro 8330
imp 1399 89
imp 8332 89
imp 1204 8333
imp 8334 89
imp 8335 89
imp 446 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
spec 8339 1 1985
mp 1321 8219 1985
intro 8343
mp 1324 6869 8344
intro 8345
mp 1327 8342 8346
intro 8347
mp 8341 1985 8348
intro 8349
dne 8350
intro 8351
intro 8352
gen 8353
mp 1208 7150 8354
intro 8355
mp 1211 1985 8356
intro 8357
dne 8358
intro 8359
intro 8360
gen 8361
mp 1333 8331 8362
intro 8363
imp 1377 453
imp 1861 8365
spec 1316 5 1985
spec 8366 1 8367
mp 1221 8368 1985
mp 1268 8369 1985
intro 8370
gen 8371
intro 8372
gen 8373
mp 1320 8364 8374
intro 8375
imp 302 453
spec 589 5 1985
spec 8377 1 8378
= 184 17
imp 8380 89
all 8381
imp 8382 89
spec 196 5 1985
= 1362 17
imp 8385 89
all 8386
imp 8387 89
= 184 1361
imp 8389 89
all 8390
imp 8391 89
= 695 7804
imp 8393 89
all 8394
imp 8395 89
imp 7849 3081
imp 8396 8397
spec 7711 369 7712
spec 8398 5 8399
spec 1312 5 1985
mp 1221 8401 1985
mp 8392 8400 8402
= 1362 369
imp 8404 89
all 8405
imp 8406 89
= 7805 1361
imp 8408 89
all 8409
imp 8410 89
imp 7564 7849
imp 8411 8412
spec 7864 7580 7865
spec 8413 5 8414
= 7805 69
imp 8416 89
all 8417
imp 8418 89
imp 136 8419
imp 132 8420
spec 7900 1 7901
spec 170 5 8422
spec 8421 1 8423
mp 123 8424 1985
mp 123 8425 1985
mp 8407 8415 8426
mp 1261 1985 1985
intro 8428
intro 8429
mp 1267 1985 8430
intro 8431
dne 8432
mp 1261 8427 8433
mp 8388 8403 8434
mp 8383 8384 8435
intro 8436
mp 215 8379 8437
intro 8438
intro 8439
gen 8440
gen 8441
mp 1317 8376 8442
intro 8443
* 51 5
s 8445
+ 8446 1
= 8447 369
imp 8448 89
all 8449
imp 8450 89
= 7 8446
imp 8452 89
all 8453
imp 8454 89
* 51 17
s 8456
= 184 8457
imp 8458 89
all 8459
imp 8460 89
+ 8457 1
= 8462 5
imp 8463 89
all 8464
imp 8465 89
imp 8466 201
imp 8461 8467
s 55
spec 3084 8469 3085
spec 8468 7580 8470
= 208 8469
= 6 1
imp 8473 201
spec 125 208 1985
spec 8474 8469 8475
= 1 8446
= 8446 1
+ 1 51
spec 15 1 1985
spec 14 51 8480
+ 5 51
= 1 8482
= 8482 1
+ 1 0
s 8485
s 5545
= 8487 208
add0 1
law 8489
refl 8486
law 8491
subst 8488 8485 1 8490 8492
addS 1 0
law 8494
subst 8484 8486 208 8493 8495
refl 8479
law 8497
subst 8483 8479 208 8496 8498
= 8446 208
spec 56 1 1985
refl 8469
law 8502
subst 8500 55 1 8501 8503
subst 8478 208 8479 8499 8504
subst 8478 8479 246 8481 8505
subst 8477 8469 246 8506 8503
subst 8473 8479 246 8481 8499
subst 8473 246 8469 8507 8508
mp 8472 8476 8509
mp 8455 8471 8510
= 8462 1361
imp 8512 89
all 8513
imp 8514 89
imp 7564 8466
imp 8515 8516
* 51 127
s 8518
+ 8519 1
= 8520 17
imp 8521 89
all 8522
imp 8523 89
= 8520 5
imp 8525 89
all 8526
imp 8527 89
imp 123 8528
imp 8524 8529
all 8530
spec 140 8469 1985
spec 8531 7580 8532
spec 8517 7580 8533
= 8462 69
imp 8535 89
all 8536
imp 8537 89
imp 123 8538
imp 255 8539
imp 1221 8540
= 8462 163
imp 8542 89
all 8543
imp 8544 89
imp 123 8545
imp 255 8546
imp 1861 8547
all 8548
all 8549
spec 1306 51 1985
spec 8550 1 8551
spec 8549 1 8552
spec 8541 1 8553
mp 1120 8554 1985
mp 259 8555 7425
spec 107 1 1985
mp 107 8556 8557
mp 8451 8534 8558
= 7580 7580
= 369 1
imp 8561 7564
spec 125 7580 1985
spec 8562 7580 8563
refl 7580
law 8565
mp 8560 8564 8566
mp 1253 8559 8567
mp 8451 8511 8568
intro 8569
gen 8570
mp 1313 8444 8571
intro 8572
= 1296 8138
imp 8574 89
all 8575
imp 8576 89
s 3902
+ 8578 1
* 593 127
= 8579 8580
imp 8581 89
all 8582
imp 8583 89
+ 8580 1
= 8585 5
imp 8586 89
all 8587
imp 8588 89
= 8579 5
imp 8590 89
all 8591
imp 8592 89
imp 8589 8593
imp 8584 8594
* 542 142
s 8596
+ 8597 1
= 8598 17
imp 8599 89
all 8600
imp 8601 89
= 8598 5
imp 8603 89
all 8604
imp 8605 89
imp 123 8606
imp 8602 8607
all 8608
s 163
spec 140 8610 1985
spec 8609 7052 8611
spec 8595 70 8612
+ 161 51
+ 8614 1
= 8615 8138
imp 8616 89
all 8617
imp 8618 89
= 1296 8614
imp 8620 89
all 8621
imp 8622 89
+ 3902 51
= 8579 8624
imp 8625 89
all 8626
imp 8627 89
+ 8624 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 8633 8593
imp 8628 8634
+ 163 51
spec 8609 8636 8611
spec 8635 7052 8637
= 8610 8636
= 1295 1
imp 8640 8593
spec 125 8610 1985
spec 8641 8636 8642
+ 51 2060
= 1 8614
= 8614 1
+ 2060 51
+ 945 1
+ 1 945
= 8648 8649
spec 15 2060 1985
spec 8650 51 8651
= 8614 8479
refl 8636
law 8654
subst 8653 163 2060 2065 8655
subst 8646 8647 8644 8652 8656
subst 8645 8636 8644 8657 8655
+ 945 51
= 1 8659
= 8659 1
+ 2060 0
s 8662
+ 945 0
s 8664
= 8665 208
add0 2060
law 8667
refl 8663
law 8669
subst 8666 8662 2060 8668 8670
addS 2060 0
law 8672
subst 8661 8663 2941 8671 8673
refl 8647
law 8675
subst 8660 8647 2941 8674 8676
= 1295 208
refl 8610
law 8679
subst 8678 163 2060 2065 8680
subst 8640 2941 8647 8677 8681
subst 8640 8647 8644 8652 8682
subst 8640 8644 8636 8658 8683
mp 8639 8643 8684
mp 8623 8638 8685
+ 161 17
+ 8687 1
= 8688 8138
imp 8689 89
all 8690
imp 8691 89
= 8615 8687
imp 8693 89
all 8694
imp 8695 89
+ 3902 127
= 8629 8697
imp 8698 89
all 8699
imp 8700 89
+ 8697 1
= 8702 5
imp 8703 89
all 8704
imp 8705 89
imp 8706 8633
imp 8701 8707
+ 8596 51
+ 8709 1
= 8710 17
imp 8711 89
all 8712
imp 8713 89
= 8710 5
imp 8715 89
all 8716
imp 8717 89
imp 123 8718
imp 8714 8719
all 8720
+ 163 5
spec 140 8636 1985
spec 8721 8722 8723
spec 8708 7052 8724
= 162 161
imp 8726 89
all 8727
imp 8728 89
+ 3902 1
= 8730 3902
imp 8731 89
all 8732
imp 8733 89
+ 3902 5
= 8629 8735
imp 8736 89
all 8737
imp 8738 89
imp 259 8739
imp 8734 8740
+ 8596 1
= 8742 8596
imp 8743 89
all 8744
imp 8745 89
+ 8596 17
+ 8747 1
+ 8596 5
= 8748 8749
imp 8750 89
all 8751
imp 8752 89
imp 123 8753
imp 8746 8754
all 8755
* 549 394
+ 8757 1
= 8758 127
imp 8759 89
all 8760
imp 8761 89
+ 8757 17
+ 8763 1
= 8764 150
imp 8765 89
all 8766
imp 8767 89
imp 123 8768
imp 8762 8769
all 8770
all 8771
spec 159 163 1985
spec 8772 163 8773
spec 8756 51 8774
spec 8741 5 8775
spec 107 163 1985
mp 8729 8776 8777
mp 255 8778 1985
mp 8696 8725 8779
= 8722 7052
= 8687 1
imp 8782 8706
spec 125 8722 1985
spec 8783 7052 8784
+ 5 2060
= 1 8138
= 8138 1
+ 51 127
* 8789 5
+ 51 142
* 8791 17
= 8792 1
+ 8445 163
+ 8456 161
= 8795 1
+ 5 163
+ 17 161
= 8798 25
refl 8797
law 8800
subst 8799 163 2060 2065 8801
+ 1 161
= 8795 8803
spec 56 5 1985
refl 8794
law 8806
subst 8804 8445 5 8805 8807
subst 8796 8797 8786 8802 8808
* 8791 1
+ 55 1620
= 8810 8811
+ 51 5
* 8813 1
+ 55 59
= 8814 8815
all 8816
spec 80 51 1985
spec 8817 127 8818
spec 8812 5 8819
subst 8793 8794 8786 8809 8820
= 8138 3328
= 591 1
+ 127 51
spec 5630 51 5631
+ 142 51
= 1 8826
= 8826 1
s 4620
+ 142 0
s 8830
= 8831 208
refl 8829
law 8833
subst 8832 4620 127 4622 8834
addS 127 0
law 8836
subst 8828 8829 313 8835 8837
refl 8824
law 8839
subst 8827 8824 313 8838 8840
subst 8823 8824 8789 8825 8841
refl 7052
law 8843
subst 8822 313 8789 8842 8844
subst 8788 8790 8786 8821 8845
subst 8787 7052 8786 8846 8844
+ 2060 5
spec 8650 5 8651
= 8687 42
refl 8722
law 8851
subst 8850 163 2060 2065 8852
subst 8782 8848 8786 8849 8853
subst 8782 8786 7052 8847 8854
mp 8781 8785 8855
mp 8692 8780 8856
mp 8619 8686 8857
mp 8577 8613 8858
= 2107 142
imp 8860 89
all 8861
imp 8862 89
= 8585 761
imp 8864 89
all 8865
imp 8866 89
imp 136 8867
imp 8863 8868
= 2437 394
imp 8870 89
all 8871
imp 8872 89
= 7616 1586
imp 8874 89
all 8875
imp 8876 89
imp 123 8877
imp 8873 8878
all 8879
= 2513 127
imp 8881 89
all 8882
imp 8883 89
* 2512 17
+ 8885 1
= 8886 163
imp 8887 89
all 8888
imp 8889 89
imp 123 8890
imp 8884 8891
all 8892
all 8893
spec 172 313 1985
spec 8894 17 8895
spec 8880 5 8896
spec 8869 1 8897
mp 1294 8898 1985
mp 123 8899 1985
mp 8143 8859 8900
intro 8901
intro 8902
intro 8903
gen 8904
gen 8905
gen 8906
gen 8907
mp 1307 8573 8908
intro 8909
= 1249 183
imp 8911 89
all 8912
imp 8913 89
+ 2183 1
= 8915 1243
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 1289 8925
all 8926
= 1249 0
imp 8928 89
all 8929
imp 8930 89
= 246 1243
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8931 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
ind 1289
spec 8939 0 1985
mp 1240 8943 1985
intro 8944
mp 8941 8942 8945
= 1249 591
imp 8947 89
all 8948
imp 8949 89
+ 2764 1
= 8951 1243
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 8950 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 1377 8961
spec 1285 5 1985
spec 8962 1 8963
mp 1268 8964 1985
mp 1283 1985 8965
intro 8966
gen 8967
mp 1288 1985 8968
intro 8969
dne 8970
intro 8971
gen 8972
mp 8927 8946 8973
mp 1290 8910 8974
intro 8975
= 8069 183
imp 8977 89
all 8978
imp 8979 89
s 6
* 8981 8981
= 8915 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8980 8987
imp 8988 89
spec 1281 208 1985
* 2183 2183
= 7 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8082 8996
imp 8997 89
= 8 7548
imp 8999 89
all 9000
imp 9001 89
= 1243 1
imp 9002 9003
imp 8082 9004
spec 229 8085 1985
spec 9005 6 9006
= 1273 5
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
= 8 313
imp 9013 89
all 9014
imp 9015 89
imp 9012 9016
spec 1162 6 1985
spec 9017 8085 9018
mp 8920 9019 1985
mp 8980 9007 9020
mp 1265 1985 1985
intro 9022
intro 9023
mp 1267 1985 9024
intro 9025
dne 9026
mp 1265 9021 9027
spec 1256 208 1985
subst 8998 8085 6 9028 9029
mp 8989 8990 9030
intro 9031
mp 1283 1985 9032
intro 9033
spec 1281 1 1985
= 25 183
imp 9036 89
all 9037
imp 9038 89
imp 136 7564
imp 1366 9040
= 7805 17
imp 9042 89
all 9043
imp 9044 89
imp 123 7849
imp 9045 9046
all 9047
spec 140 7580 1985
spec 9048 5 9049
spec 9041 6 9050
mp 1261 9051 8433
spec 117 5 1985
mp 9039 9052 9053
mp 8914 1985 9054
mp 8919 9055 1985
intro 9056
mp 8922 9035 9057
intro 9058
mp 1283 1985 9059
intro 9060
mp 8920 9034 9061
intro 9062
dne 9063
intro 9064
gen 9065
gen 9066
mp 1286 8976 9067
intro 9068
spec 107 7580 1985
mp 1253 1985 9070
spec 1247 1 1985
mp 1247 9071 9072
intro 9073
gen 9074
mp 1257 9069 9075
intro 9076
s 7580
+ 1 1
+ 9078 9079
= 9080 8085
spec 1245 9079 1985
+ 5 5
+ 1241 9083
= 9084 1
+ 1 7580
+ 1 9086
+ 51 9087
= 1 1243
* 246 246
* 8813 8813
= 9091 1
+ 246 9086
+ 8813 1
+ 51 8
= 9094 9095
all 9096
spec 23 51 1985
spec 9097 1 9098
spec 9096 9086 9099
* 51 246
* 1 246
+ 9101 9102
* 51 8813
* 5 8813
+ 9104 9105
= 9106 1
+ 246 9102
+ 8813 9105
= 9109 9094
= 9105 1
+ 52 7580
* 5 51
+ 9113 369
+ 1 369
= 9114 9115
spec 53 1 1985
refl 9112
law 9118
subst 9116 52 1 9117 9119
* 5 246
+ 9113 59
= 9121 9122
spec 74 1 1985
spec 73 51 9124
spec 9123 1 9125
subst 9111 9112 9086 9120 9126
refl 9108
law 9128
subst 9110 9102 9086 9127 9129
+ 1 9105
= 9106 9131
= 9104 1
+ 1233 55
+ 1233 8445
= 9135 1
+ 51 55
+ 51 8445
= 9138 246
refl 9137
law 9140
subst 9139 55 1 8501 9141
+ 1 8445
= 9135 9143
spec 56 51 1985
refl 9134
law 9146
subst 9144 1233 51 9145 9147
subst 9136 9137 246 9142 9148
= 9101 9134
* 51 8
+ 8445 55
= 9151 9152
all 9153
spec 74 51 1985
spec 9154 51 9155
spec 9150 1 9156
subst 9133 9134 246 9149 9157
refl 9103
law 9159
subst 9132 9101 246 9158 9160
subst 9107 9108 9093 9130 9161
spec 8817 1 8818
spec 8816 246 9163
subst 9092 9103 9093 9162 9164
subst 9092 9093 9088 9100 9165
* 246 208
* 8813 6
= 9168 8814
refl 9167
law 9170
subst 9169 208 246 8508 9171
* 1 6
= 1243 9173
refl 8085
law 9175
subst 9174 208 246 8508 9176
subst 9003 9167 9090 9172 9177
subst 9003 9090 9088 9166 9178
subst 9089 8085 9088 9179 9176
+ 51 7580
+ 9181 9079
+ 51 369
+ 9183 9083
= 9184 1
+ 7580 9079
+ 51 9186
+ 369 9083
+ 51 9188
= 9189 246
= 9188 1
+ 7580 1
+ 1 9192
+ 369 5
+ 5 9194
= 9195 8
= 1249 9115
spec 15 7580 1985
spec 9197 1 9198
refl 9193
law 9200
subst 9196 9192 9086 9199 9201
+ 369 8
+ 5 1249
= 9203 9204
+ 1361 8
+ 5 1362
= 9206 9207
all 9208
spec 34 7580 1985
spec 9209 1 9210
spec 9205 1 9211
subst 9191 9193 9087 9202 9212
refl 9187
law 9214
subst 9190 9186 9087 9213 9215
+ 9183 1
+ 51 1249
= 9217 9218
spec 9097 7580 9098
spec 9219 9079 9220
subst 9185 9187 9088 9216 9221
+ 1 9083
= 9084 9223
= 1241 1
+ 7580 51
spec 9197 51 9198
+ 369 51
= 1 9228
= 9228 1
+ 7580 0
s 9231
+ 369 0
s 9233
= 9234 208
add0 7580
law 9236
refl 9232
law 9238
subst 9235 9231 7580 9237 9239
addS 7580 0
law 9241
subst 9230 9232 9078 9240 9242
refl 9226
law 9244
subst 9229 9226 9078 9243 9245
subst 9225 9226 9181 9227 9246
refl 9080
law 9248
subst 9224 9078 9181 9247 9249
subst 9085 9182 9088 9222 9250
subst 9085 9088 8085 9180 9251
mp 9081 9082 9252
intro 9253
gen 9254
mp 1248 9077 9255
intro 9256
+ 1227 0
= 9258 0
spec 1230 0 1985
= 9258 1
+ 0 0
add0 0
law 9263
= 9258 8485
mul0 0
law 9266
refl 9258
law 9268
subst 9265 1227 0 9267 9269
subst 9261 9262 0 9264 9270
mp 9259 9260 9271
intro 9272
mp 1232 1985 9273
+ 51 0
= 9275 1233
spec 1235 0 1985
= 9275 1
= 1 1233
refl 1233
law 9280
subst 9279 1233 51 9145 9281
add0 51
law 9283
subst 9278 51 1233 9282 9284
mp 9276 9277 9285
intro 9286
mp 1237 9274 9287
intro 9288
mp 1240 9257 9289
intro 9290
= 17 51
imp 9292 89
imp 769 1212
imp 9293 9294
imp 1154 9295
spec 1216 5 1985
spec 9296 1 9297
mp 944 9298 1985
mp 1221 3242 1985
mp 3237 9300 3252
intro 9301
mp 1202 9299 9302
spec 7783 1 7784
mp 201 9304 1985
mp 202 9303 9305
intro 9306
intro 9307
intro 9308
gen 9309
gen 9310
mp 1226 9291 9311
intro 9312
mp 1202 3236 1985
mp 119 1985 9314
intro 9315
intro 9316
intro 9317
intro 9318
gen 9319
gen 9320
mp 1217 9313 9321
intro 9322
imp 1169 89
= 1 1175
imp 9325 89
= 1111 127
imp 9327 89
all 9328
imp 9329 89
imp 944 1115
imp 1185 9331
all 9332
spec 1158 845 1985
spec 9333 1 9334
spec 9332 17 9335
* 845 6
= 9337 1
spec 1113 6 1985
* 845 183
= 9340 1
s 1175
+ 1187 1
= 9343 5
imp 9344 89
all 9345
imp 9346 89
= 8 1187
imp 9348 89
all 9349
imp 9350 89
spec 228 9342 7141
spec 281 9342 4226
mp 1192 9353 1985
mp 9351 9352 9354
= 1175 1
imp 9356 89
+ 1165 1
= 9358 5
imp 9359 89
all 9360
imp 9361 89
* 845 127
+ 9363 51
+ 9364 1
= 9365 5
imp 9366 89
all 9367
imp 9368 89
= 1165 1
imp 9370 89
s 9364
+ 9372 1
= 9373 5
imp 9374 89
all 9375
imp 9376 89
imp 9371 9377
imp 9369 9378
spec 225 1175 1985
spec 9379 1 9380
spec 1161 1175 8062
mp 9324 9382 1985
mp 9362 9381 9383
= 1 1165
refl 1175
law 9386
subst 9385 1175 1 1985 9387
mp 9325 1985 9388
intro 9389
mp 9357 9384 9390
mp 9347 9355 9391
subst 1205 1 9342 9392 5154
+ 51 9083
+ 51 9394
= 1 1187
= 1187 1
+ 9394 51
+ 17 17
+ 51 9399
+ 9400 51
= 9401 1
+ 9083 51
+ 51 9403
+ 9399 51
+ 51 9405
= 9406 246
= 9405 1
+ 5 8813
+ 17 246
+ 51 25
= 9410 9411
+ 127 8
+ 5 128
= 9413 9414
all 9415
spec 34 5 1985
spec 9416 51 9417
spec 9412 5 9418
+ 5 8482
+ 17 51
+ 17 9421
= 9422 25
spec 4748 51 4749
refl 9420
law 9425
subst 9423 8482 8813 9424 9426
+ 9399 1
+ 17 25
= 9428 9429
= 174 9413
all 9431
spec 23 5 1985
spec 9432 5 9433
spec 9430 51 9434
subst 9408 9420 9409 9427 9435
subst 9408 9409 9394 9419 9436
refl 9404
law 9438
subst 9407 9403 9394 9437 9439
+ 9400 1
+ 51 9428
= 9441 9442
spec 9097 9083 9098
spec 9443 51 9444
subst 9402 9404 9395 9440 9445
s 9394
= 1 9401
+ 9394 0
s 9449
+ 9400 0
s 9451
= 9452 208
add0 9394
law 9454
refl 9450
law 9456
subst 9453 9449 9394 9455 9457
addS 9394 0
law 9459
subst 9402 9450 9447 9458 9460
refl 9398
law 9462
subst 9448 9398 9447 9461 9463
= 1187 208
= 1165 8479
= 1164 1
+ 51 51
* 9468 5
* 9468 17
= 9470 1
+ 8445 8445
+ 8456 8456
= 9473 1
+ 5 8445
+ 17 8456
= 9476 25
refl 9475
law 9478
subst 9477 8445 5 8805 9479
+ 1 8456
= 9473 9481
refl 9472
law 9483
subst 9482 8445 5 8805 9484
subst 9474 9475 9083 9480 9485
* 9468 1
+ 55 55
= 9487 9488
spec 8817 51 8818
spec 9489 5 9490
subst 9471 9472 9083 9486 9491
= 1164 3328
= 1 9468
= 9468 1
s 9275
= 9496 208
refl 9496
law 9498
subst 9497 9275 51 9284 9499
addS 51 0
law 9501
subst 9495 9496 845 9500 9502
refl 9468
law 9504
subst 9494 9468 845 9503 9505
refl 1174
law 9507
subst 9493 845 9468 9506 9508
subst 9467 9469 9083 9492 9509
subst 9466 1174 9083 9510 9387
subst 9370 9403 9394 9437 9511
refl 9342
law 9513
subst 9465 1175 9394 9512 9514
subst 9397 9447 9398 9464 9515
subst 9397 9398 9395 9446 9516
subst 9396 9342 9395 9517 9514
* 9468 8813
+ 51 17
* 9468 9520
= 9521 1
+ 8813 8813
+ 9520 9520
= 9524 1
+ 51 9409
+ 17 9520
+ 51 9527
= 9528 246
refl 9526
law 9530
subst 9529 9409 9394 9419 9531
+ 9520 1
= 9533 9411
spec 9097 5 9098
spec 9534 8813 9535
subst 9525 9526 9395 9532 9536
+ 9104 9104
* 51 9520
+ 9539 9539
= 9540 1
+ 8813 9104
+ 9520 9539
= 9543 9533
= 9539 1
+ 1233 8456
= 9546 1
+ 51 8456
= 9548 246
refl 9138
law 9550
subst 9549 8445 5 8805 9551
= 9546 9481
refl 9135
law 9554
subst 9553 1233 51 9145 9555
subst 9547 9138 8813 9552 9556
spec 9150 5 9156
subst 9545 9135 8813 9557 9558
refl 9542
law 9560
subst 9544 9104 8813 9559 9561
+ 1 9539
= 9540 9563
refl 9538
law 9565
subst 9564 9104 8813 9559 9566
subst 9541 9542 9523 9562 9567
spec 9489 8813 9490
subst 9522 9538 9523 9568 9569
subst 9522 9523 9395 9537 9570
* 9468 6
* 9468 183
= 9573 9487
= 183 1
= 1 9421
= 9421 1
+ 17 0
s 9578
= 9579 208
refl 8487
law 9581
subst 9580 5545 5 5547 9582
addS 5 0
law 9584
subst 9577 8487 6 9583 9585
refl 8482
law 9587
subst 9576 8482 6 9586 9588
subst 9575 8482 8813 9424 9589
refl 9572
law 9591
subst 9574 6 8813 9590 9592
* 1 183
= 9340 9594
refl 9337
law 9596
subst 9595 845 9468 9506 9597
subst 9341 9572 9519 9593 9598
subst 9341 9519 9395 9571 9599
subst 9341 9395 9342 9518 9600
subst 9341 9342 1 9393 9601
mp 9338 9339 9602
intro 9603
mp 1115 9336 9604
mp 446 9605 1985
mp 9330 1985 9606
intro 9607
mp 1170 1985 9608
intro 9609
subst 1205 1 1175 1985 5154
subst 7236 1175 1 9611 1985
mp 1170 1985 9612
intro 9613
mp 9326 9610 9614
intro 9615
dne 9616
mp 1170 1985 9617
intro 9618
= 7 9364
imp 9620 89
all 9621
imp 9622 89
imp 9623 7236
imp 1120 9624
spec 9625 1 1985
mp 1120 9626 1985
mp 1169 9627 1985
mp 1170 1985 9628
intro 9629
mp 9324 9619 9630
intro 9631
dne 9632
intro 9633
intro 9634
gen 9635
intro 9636
intro 9637
intro 9638
gen 9639
gen 9640
mp 1200 9323 9641
intro 9642
imp 219 89
spec 589 1 1985
spec 588 5 9645
mp 9644 9646 1985
mp 201 1985 9647
intro 9648
dne 9649
intro 9650
gen 9651
gen 9652
mp 1163 9643 9653
intro 9654
= 4048 17
spec 6500 59 1985
* 394 69
= 9658 1
* 3752 5
= 9660 1
= 9660 64
refl 3800
law 9663
subst 9662 761 127 1985 9664
subst 9661 268 17 1985 9665
= 1 9660
* 394 70
= 3753 9668
* 3761 1
* 542 59
= 9670 9671
all 9672
spec 86 142 1985
spec 9673 5 9674
spec 9669 1 9675
subst 9667 3800 4048 9676 9664
subst 9659 3800 17 9666 9677
mp 9656 9657 9678
intro 9679
mp 6502 1985 9680
intro 9681
gen 9682
mp 271 1985 9683
intro 9684
dne 9685
mp 3338 1985 9686
intro 9687
gen 9688
mp 271 1985 9689
intro 9690
dne 9691
intro 9692
intro 9693
gen 9694
gen 9695
gen 9696
mp 1159 9655 9697
intro 9698
spec 107 845 1985
mp 1135 1985 9700
mp 1115 1985 1985
spec 196 1 1985
= 184 845
imp 9704 89
all 9705
imp 9706 89
imp 1120 201
imp 9707 9708
spec 3084 845 3085
spec 9709 1 9710
mp 1139 9711 1985
mp 1120 9712 1985
mp 195 9703 9713
intro 9714
dne 9715
intro 9716
intro 9717
gen 9718
mp 1142 9702 9719
intro 9720
mp 1145 9701 9721
intro 9722
intro 9723
gen 9724
mp 1150 9699 9725
intro 9726
= 8 845
imp 9728 89
all 9729
imp 9730 89
spec 228 845 7141
spec 281 845 4226
mp 1125 9733 1985
mp 9731 9732 9734
mp 1120 9735 1985
subst 1205 1 845 9736 5154
subst 1170 845 1 9737 1985
intro 9738
intro 9739
gen 9740
intro 9741
gen 9742
mp 1131 9727 9743
intro 9744
imp 729 446
imp 1097 9746
all 9747
all 9748
imp 729 9749
all 9750
imp 294 9751
all 9752
imp 558 446
imp 541 9754
all 9755
all 9756
imp 1068 9757
spec 9752 5 1985
mp 4118 9759 4140
spec 9758 1 9760
mp 1041 9761 1985
intro 9762
* 2183 549
s 9764
= 7 9765
imp 9766 89
all 9767
imp 9768 89
* 1 9765
+ 9770 5
= 720 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
imp 9769 9776
imp 9777 89
= 184 591
imp 9779 89
all 9780
imp 9781 89
imp 9782 9746
all 9783
all 9784
imp 9778 9785
all 9786
imp 453 9787
imp 9752 9788
all 9789
= 2 17
imp 9791 89
all 9792
imp 9793 89
= 7 848
imp 9795 89
all 9796
imp 9797 89
+ 853 5
= 549 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9798 9804
imp 9805 89
= 184 0
imp 9807 89
all 9808
imp 9809 89
imp 9810 9754
all 9811
all 9812
imp 9806 9813
all 9814
imp 9794 9815
ind 9752
= 695 0
imp 9818 89
all 9819
imp 9820 89
imp 112 3081
imp 9821 9822
spec 7711 0 7712
spec 9823 5 9824
mp 9810 9825 1985
spec 112 5 1985
mp 9794 9826 9827
mp 8383 8384 9828
intro 9829
dne 9830
intro 9831
intro 9832
gen 9833
gen 9834
intro 9835
gen 9836
intro 9837
mp 9816 9817 9838
* 593 903
s 9840
= 7 9841
imp 9842 89
all 9843
imp 9844 89
* 1 9841
+ 9846 5
= 949 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9845 9852
imp 9853 89
imp 9854 89
all 9855
* 183 949
s 9857
= 7 9858
imp 9859 89
all 9860
imp 9861 89
* 1 9858
+ 9863 5
= 956 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9862 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
= 2828 348
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 337 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
all 9884
spec 365 896 1985
spec 9885 720 9886
spec 9874 127 9887
* 2436 896
s 9889
= 7 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 5
= 903 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
imp 9903 89
all 9904
spec 2417 142 2430
= 127 394
imp 9907 89
* 2821 949
s 9909
= 2107 9910
imp 9911 89
all 9912
imp 9913 89
* 1 9910
+ 9915 394
= 956 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9914 9921
imp 9922 89
= 1071 9910
imp 9924 89
all 9925
imp 9926 89
+ 9915 1069
= 956 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
s 2512
* 9936 956
s 9937
= 2793 9938
imp 9939 89
all 9940
imp 9941 89
* 1 9938
+ 9943 929
= 2828 9944
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9942 9949
imp 9950 89
= 7 9938
imp 9952 89
all 9953
imp 9954 89
+ 9943 5
= 2828 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9955 9961
imp 9962 89
imp 9963 2818
imp 9951 9964
s 2588
* 9966 2828
s 9967
= 184 9968
imp 9969 89
all 9970
imp 9971 89
* 1 9968
+ 9973 17
= 2859 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9972 9979
imp 9980 89
= 7 9968
imp 9982 89
all 9983
imp 9984 89
+ 9973 5
= 2859 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9985 9991
imp 9992 89
imp 9993 119
imp 9981 9994
all 9995
* 313 2859
s 9997
= 184 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 17
= 2885 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
= 7 9998
imp 10012 89
all 10013
imp 10014 89
+ 10003 5
= 2885 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10015 10021
imp 10022 89
imp 10023 119
imp 10011 10024
all 10025
all 10026
v n16
= 10028 492
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 490 10033
imp 10034 89
= 10028 647
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
imp 646 10040
imp 10041 89
imp 10042 119
imp 10035 10043
all 10044
all 10045
all 10046
spec 660 949 1985
spec 10047 903 10048
spec 10027 593 10049
spec 9996 64 10050
spec 9965 142 10051
* 2436 949
s 10053
= 184 10054
imp 10055 89
all 10056
imp 10057 89
* 1 10054
+ 10059 17
= 956 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10058 10065
imp 10066 89
= 2437 720
imp 10068 89
all 10069
imp 10070 89
= 2513 896
imp 10072 89
all 10073
imp 10074 89
* 2512 956
s 10076
= 695 10077
imp 10078 89
all 10079
imp 10080 89
* 1 10077
+ 10082 127
= 2828 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10081 10088
imp 10089 89
* 2512 903
s 10091
= 7 10092
imp 10093 89
all 10094
imp 10095 89
* 1 10092
+ 10097 5
= 949 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10096 10103
imp 10104 89
= 2942 9938
imp 10106 89
all 10107
imp 10108 89
+ 9943 2060
= 2828 10110
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
imp 10109 10115
imp 10116 89
imp 10105 10117
imp 10090 10118
imp 10075 10119
= 2589 903
imp 10121 89
all 10122
imp 10123 89
* 2588 2828
s 10125
= 184 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 17
= 2859 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
* 2588 949
s 10140
= 7 10141
imp 10142 89
all 10143
imp 10144 89
* 1 10141
+ 10146 5
= 956 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 10145 10152
imp 10153 89
= 1071 9968
imp 10155 89
all 10156
imp 10157 89
+ 9973 1069
= 2859 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 10154 10166
imp 10139 10167
imp 10124 10168
all 10169
= 695 949
imp 10171 89
all 10172
imp 10173 89
* 313 956
s 10175
= 7 10176
imp 10177 89
all 10178
imp 10179 89
* 1 10176
+ 10181 5
= 2828 10182
imp 10183 89
all 10184
imp 10185 89
imp 10186 89
imp 10180 10187
imp 10188 89
* 1072 2859
s 10190
= 1071 10191
imp 10192 89
all 10193
imp 10194 89
* 1 10191
+ 10196 1069
= 2885 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10195 10202
imp 10203 89
imp 10189 10204
imp 10011 10205
imp 10174 10206
all 10207
all 10208
spec 10209 394 1985
spec 10170 5 10210
spec 10120 1 10211
mp 10071 10212 1985
mp 10067 10213 1985
mp 9903 10214 1985
mp 9935 10052 10215
mp 9923 10216 1985
* 591 896
s 10218
= 695 10219
imp 10220 89
all 10221
imp 10222 89
* 1 10219
+ 10224 127
= 903 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10223 10230
imp 10231 89
= 592 542
imp 10233 89
all 10234
imp 10235 89
= 2107 549
imp 10237 89
all 10238
imp 10239 89
imp 9854 446
imp 10240 10241
= 184 720
imp 10243 89
all 10244
imp 10245 89
imp 9871 527
imp 10246 10247
all 10248
= 7 10077
imp 10250 89
all 10251
imp 10252 89
+ 10082 5
= 2828 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10253 10259
imp 10260 89
* 183 956
s 10262
= 7 10263
imp 10264 89
all 10265
imp 10266 89
* 1 10263
+ 10268 5
= 2828 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
imp 10276 446
imp 3165 10277
all 10278
all 10279
imp 10261 10280
= 2640 720
imp 10282 89
all 10283
imp 10284 89
= 2640 2436
imp 10286 89
all 10287
imp 10288 89
= 6248 2512
imp 10290 89
all 10291
imp 10292 89
= 2513 5
imp 10294 89
all 10295
imp 10296 89
= 6248 5
imp 10298 89
all 10299
imp 10300 89
imp 10297 10301
imp 10293 10302
= 6303 17
imp 10304 89
all 10305
imp 10306 89
= 6303 5
imp 10308 89
all 10309
imp 10310 89
imp 123 10311
imp 10307 10312
all 10313
spec 140 394 1985
spec 10314 593 10315
spec 10303 549 10316
spec 117 394 1985
mp 10289 10317 10318
mp 10071 10319 1985
mp 10285 1985 10320
spec 10281 5 10321
mp 10067 10322 1985
spec 10249 127 10323
spec 10242 17 10324
= 143 542
imp 10326 89
all 10327
imp 10328 89
imp 6633 89
imp 10330 2633
imp 2637 10331
spec 225 127 1985
spec 10332 394 10333
= 592 2436
imp 10335 89
all 10336
imp 10337 89
= 2107 6
imp 10339 89
all 10340
imp 10341 89
imp 10342 2637
spec 282 127 1985
spec 10343 394 10344
mp 10338 10345 1985
mp 10329 10334 10346
mp 9908 10347 1985
mp 10236 10325 10348
mp 10232 10349 1985
mp 272 3368 10350
subst 2106 59 64 3331 10351
subst 2106 64 142 10217 10352
mp 1769 1985 10353
intro 10354
= 695 9890
imp 10356 89
all 10357
imp 10358 89
+ 9895 127
= 903 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10359 10365
imp 10366 89
= 592 10092
imp 10368 89
all 10369
imp 10370 89
+ 10097 142
= 949 10372
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
imp 10371 10377
imp 10378 89
imp 10105 4876
imp 10379 10380
= 184 10141
imp 10382 89
all 10383
imp 10384 89
+ 10146 17
= 956 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10385 10391
imp 10392 89
imp 10154 119
imp 10393 10394
all 10395
= 184 10176
imp 10397 89
all 10398
imp 10399 89
+ 10181 17
= 2828 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10400 10406
imp 10407 89
imp 10189 119
imp 10408 10409
all 10410
all 10411
= 2859 492
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 490 10417
imp 10418 89
= 2859 647
imp 10420 89
all 10421
imp 10422 89
imp 10423 89
imp 646 10424
imp 10425 89
imp 10426 119
imp 10419 10427
all 10428
all 10429
all 10430
spec 660 896 1985
spec 10431 720 10432
spec 10412 394 10433
spec 10396 17 10434
spec 10381 1 10435
= 592 2591
imp 10437 89
all 10438
imp 10439 89
+ 2596 142
= 949 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10440 10446
imp 10447 89
subst 10448 127 394 1985 1985
mp 10367 10436 10449
mp 9903 10450 1985
subst 1501 17 1 10451 2040
= 64 64
= 59 1069
imp 10454 89
spec 10455 5 1985
mp 10453 10456 3056
intro 10457
subst 944 64 142 10217 10458
subst 1777 1 17 10452 10459
mp 1769 1985 10460
intro 10461
mp 9908 10355 10462
intro 10463
dne 10464
mp 1769 1985 10465
intro 10466
gen 10467
mp 9905 9906 10468
intro 10469
dne 10470
mp 3551 1985 10471
intro 10472
gen 10473
mp 9856 9888 10474
intro 10475
dne 10476
intro 10477
intro 10478
gen 10479
gen 10480
intro 10481
gen 10482
intro 10483
intro 10484
gen 10485
mp 9790 9839 10486
mp 9753 9763 10487
intro 10488
intro 10489
intro 10490
gen 10491
gen 10492
gen 10493
gen 10494
gen 10495
gen 10496
mp 1110 9745 10497
intro 10498
imp 927 119
imp 912 10500
all 10501
all 10502
imp 393 10503
all 10504
= 695 2135
imp 10506 89
all 10507
imp 10508 89
+ 2140 127
= 720 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
* 591 394
s 10518
= 7 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 5
= 542 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
imp 10532 768
imp 10517 10533
* 593 720
s 10535
= 184 10536
imp 10537 89
all 10538
imp 10539 89
* 1 10536
+ 10541 17
= 896 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10540 10547
imp 10548 89
* 593 542
s 10550
= 7 10551
imp 10552 89
all 10553
imp 10554 89
* 1 10551
+ 10556 5
= 549 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10555 10562
imp 10563 89
imp 10564 119
imp 10549 10565
all 10566
spec 10504 17 1985
mp 2175 10568 2177
spec 10567 5 10569
spec 10534 1 10570
mp 891 10571 1985
mp 654 10572 1985
intro 10573
= 184 1888
imp 10575 89
all 10576
imp 10577 89
+ 1893 17
= 903 10579
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 10578 10584
imp 10585 89
* 1072 549
s 10587
= 7 10588
imp 10589 89
all 10590
imp 10591 89
* 1 10588
+ 10593 5
= 720 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10592 10599
imp 10600 89
imp 10601 119
imp 10586 10602
all 10603
all 10604
imp 786 10605
imp 10504 10606
all 10607
imp 9806 119
imp 2275 10609
all 10610
all 10611
imp 2213 10612
ind 10504
= 184 2215
imp 10615 89
all 10616
imp 10617 89
+ 2220 17
= 720 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10618 10624
imp 10625 89
imp 2228 119
imp 10626 10627
all 2289
imp 2397 119
imp 912 10630
all 10631
all 10632
= 949 492
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 490 10638
imp 10639 89
= 949 647
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 646 10645
imp 10646 89
imp 10647 119
imp 10640 10648
all 10649
all 10650
all 10651
spec 660 542 1985
spec 10652 394 10653
spec 10633 0 10654
spec 10629 1 10655
spec 10628 51 10656
mp 9806 10657 1985
mp 861 10658 1985
subst 1205 1 51 10659 5154
= 846 2262
imp 10661 89
all 10662
imp 10663 89
+ 2267 51
= 896 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
= 695 2291
imp 10673 89
all 10674
imp 10675 89
+ 2296 127
= 903 10677
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
imp 10676 10682
imp 10683 89
imp 2316 768
imp 10684 10685
* 51 903
s 10687
= 184 10688
imp 10689 89
all 10690
imp 10691 89
* 1 10688
+ 10693 17
= 949 10694
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 10692 10699
imp 10700 89
= 7 10688
imp 10702 89
all 10703
imp 10704 89
+ 10693 5
= 949 10706
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
imp 10705 10711
imp 10712 89
imp 10713 119
imp 10701 10714
all 10715
= 184 3013
imp 10717 89
all 10718
imp 10719 89
+ 3018 17
= 956 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10720 10726
imp 10727 89
imp 3026 119
imp 10728 10729
all 10730
all 10731
= 2828 492
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 490 10737
imp 10738 89
= 2828 647
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 646 10744
imp 10745 89
imp 10746 119
imp 10739 10747
all 10748
all 10749
all 10750
spec 660 720 1985
spec 10751 549 10752
spec 10732 0 10753
spec 10716 5 10754
spec 10686 51 10755
mp 2275 10756 1985
mp 10672 10757 1985
subst 768 51 1 10660 10758
intro 10759
intro 10760
gen 10761
gen 10762
intro 10763
mp 10613 10614 10764
= 7 2550
imp 10766 89
all 10767
imp 10768 89
+ 2555 5
= 949 10770
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10769 10775
imp 10776 89
imp 10777 89
all 10778
spec 9874 17 9887
imp 2940 89
all 10781
spec 2417 127 2430
* 9936 2828
s 10784
= 947 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 945
= 2859 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
* 9936 949
s 10799
= 7 10800
imp 10801 89
all 10802
imp 10803 89
* 1 10800
+ 10805 5
= 956 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10804 10811
imp 10812 89
imp 10813 89
imp 10798 10814
imp 10815 89
imp 10816 89
imp 944 10817
imp 10818 89
imp 10819 89
imp 941 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
= 184 2565
imp 10828 89
all 10829
imp 10830 89
+ 2570 17
= 956 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10831 10837
imp 10838 89
= 695 2963
imp 10840 89
all 10841
imp 10842 89
+ 2968 127
= 2828 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10843 10849
imp 10850 89
s 1787
+ 10852 1
* 9966 2859
s 10854
= 10853 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 1787
= 2885 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
* 9966 956
s 10869
= 7 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 5
= 2828 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
imp 10883 89
imp 10868 10884
imp 10885 89
imp 10886 89
imp 944 10887
imp 10888 89
imp 10889 89
imp 941 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 2991 10898
imp 10851 10899
imp 2961 10900
= 2513 903
imp 10902 89
all 10903
imp 10904 89
* 2512 2828
s 10906
= 184 10907
imp 10908 89
all 10909
imp 10910 89
* 1 10907
+ 10912 17
= 2859 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 10911 10918
imp 10919 89
* 2512 949
s 10921
= 7 10922
imp 10923 89
all 10924
imp 10925 89
* 1 10922
+ 10927 5
= 956 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10926 10933
imp 10934 89
s 896
s 10936
* 10937 2885
s 10938
= 947 10939
imp 10940 89
all 10941
imp 10942 89
* 1 10939
+ 10944 945
= 10028 10945
imp 10946 89
all 10947
imp 10948 89
imp 10949 89
imp 10943 10950
imp 10951 89
* 10937 2828
s 10953
= 7 10954
imp 10955 89
all 10956
imp 10957 89
* 1 10954
+ 10959 5
= 2859 10960
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10958 10965
imp 10966 89
imp 10967 89
imp 10952 10968
imp 10969 89
imp 10970 89
imp 944 10971
imp 10972 89
imp 10973 89
imp 941 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10935 10982
imp 10920 10983
imp 10905 10984
all 10985
* 948 10028
s 10987
= 947 10988
imp 10989 89
all 10990
imp 10991 89
v n17
* 1 10988
+ 10994 945
= 10993 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10992 11000
imp 11001 89
* 948 2859
s 11003
= 7 11004
imp 11005 89
all 11006
imp 11007 89
* 1 11004
+ 11009 5
= 2885 11010
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 11008 11015
imp 11016 89
imp 11017 89
imp 11002 11018
imp 11019 89
imp 11020 89
imp 944 11021
imp 11022 89
imp 11023 89
imp 941 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 10189 11032
imp 10011 11033
imp 10174 11034
all 11035
all 11036
spec 11037 142 1985
spec 10986 5 11038
spec 10901 1 11039
mp 2913 11040 1985
mp 10839 11041 1985
mp 2940 11042 1985
= 142 127
= 394 142
= 945 1
= 929 1
= 2107 10800
imp 11048 89
all 11049
imp 11050 89
+ 10805 394
= 956 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11051 11057
imp 11058 89
= 184 10870
imp 11060 89
all 11061
imp 11062 89
+ 10875 17
= 2828 11064
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 11063 11069
imp 11070 89
imp 10883 119
imp 11071 11072
= 184 10954
imp 11074 89
all 11075
imp 11076 89
+ 10959 17
= 2859 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11077 11083
imp 11084 89
imp 10967 119
imp 11085 11086
all 11087
spec 10027 2436 10049
spec 11088 1 11089
spec 11073 142 11090
mp 10813 11091 1985
mp 11059 11092 1985
= 762 17
imp 11094 89
imp 760 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 389 11100
imp 11101 89
imp 5094 11102
imp 11103 89
imp 11104 1151
imp 3338 11105
all 11106
spec 843 5 1985
spec 11107 1 11108
spec 841 17 11109
mp 944 11110 1985
mp 941 11111 1985
subst 11047 1 142 11093 11112
= 70 929
= 695 10922
imp 11115 89
all 11116
imp 11117 89
+ 10927 127
= 956 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
= 592 10907
imp 11127 89
all 11128
imp 11129 89
+ 10912 142
= 2859 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11130 11136
imp 11137 89
* 2588 2859
s 11139
= 2107 11140
imp 11141 89
all 11142
imp 11143 89
* 1 11140
+ 11145 394
= 2885 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
imp 11144 11151
imp 11152 89
* 2588 956
s 11154
= 7 11155
imp 11156 89
all 11157
imp 11158 89
* 1 11155
+ 11160 5
= 2828 11161
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 11159 11166
imp 11167 89
imp 11168 6633
imp 11153 11169
* 10936 2885
s 11171
= 184 11172
imp 11173 89
all 11174
imp 11175 89
* 1 11172
+ 11177 17
= 10028 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11176 11183
imp 11184 89
* 10936 2828
s 11186
= 7 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 5
= 2859 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
imp 11200 119
imp 11185 11201
all 11202
= 6248 903
imp 11204 89
all 11205
imp 11206 89
= 6303 2588
imp 11208 89
all 11209
imp 11210 89
= 2589 5
imp 11212 89
all 11213
imp 11214 89
imp 11215 10311
imp 11211 11216
+ 896 1
= 11218 17
imp 11219 89
all 11220
imp 11221 89
= 11218 5
imp 11223 89
all 11224
imp 11225 89
imp 123 11226
imp 11222 11227
all 11228
spec 140 542 1985
spec 11229 2436 11230
spec 11217 896 11231
spec 117 542 1985
mp 10293 11232 11233
mp 10905 11234 1985
mp 11207 1985 11235
spec 11203 127 11236
spec 11170 17 11237
mp 11138 11238 1985
mp 11126 11239 1985
refl 127
law 11241
subst 3290 127 17 11240 11242
subst 11114 17 127 11243 3870
subst 11046 1069 142 11113 11244
= 2437 10785
imp 11246 89
all 11247
imp 11248 89
+ 10790 542
= 2859 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11249 11255
imp 11256 89
= 2513 10855
imp 11258 89
all 11259
imp 11260 89
+ 10860 549
= 2885 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11261 11267
imp 11268 89
= 7 10855
imp 11270 89
all 11271
imp 11272 89
+ 10860 5
= 2885 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11273 11279
imp 11280 89
imp 11281 3149
imp 11269 11282
= 184 10939
imp 11284 89
all 11285
imp 11286 89
+ 10944 17
= 10028 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11287 11293
imp 11294 89
= 7 10939
imp 11296 89
all 11297
imp 11298 89
+ 10944 5
= 10028 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 11307 119
imp 11295 11308
all 11309
* 313 10028
s 11311
= 184 11312
imp 11313 89
all 11314
imp 11315 89
* 1 11312
+ 11317 17
= 10993 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
= 7 11312
imp 11326 89
all 11327
imp 11328 89
+ 11317 5
= 10993 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11329 11335
imp 11336 89
imp 11337 119
imp 11325 11338
all 11339
all 11340
v n18
= 11342 492
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 490 11347
imp 11348 89
= 11342 647
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 646 11354
imp 11355 89
imp 11356 119
imp 11349 11357
all 11358
all 11359
all 11360
spec 660 2828 1985
spec 11361 956 11362
spec 11341 2436 11363
spec 11310 394 11364
spec 11283 2060 11365
mp 11257 11366 1985
mp 10798 11367 1985
subst 3149 2060 142 11245 11368
intro 11369
mp 10813 1985 1985
intro 11371
intro 11372
mp 10815 1985 11373
intro 11374
dne 11375
mp 10813 11370 11376
intro 11377
mp 10798 1985 1985
intro 11379
intro 11380
mp 10815 1985 11381
intro 11382
dne 11383
mp 10798 11378 11384
intro 11385
mp 10816 1985 1985
intro 11387
intro 11388
mp 10818 1985 11389
intro 11390
dne 11391
mp 10816 11386 11392
intro 11393
mp 944 1985 1985
intro 11395
intro 11396
mp 10818 1985 11397
intro 11398
dne 11399
mp 944 11394 11400
intro 11401
mp 10819 1985 1985
intro 11403
intro 11404
mp 10821 1985 11405
intro 11406
dne 11407
mp 10819 11402 11408
intro 11409
mp 941 1985 1985
intro 11411
intro 11412
mp 10821 1985 11413
intro 11414
dne 11415
mp 941 11410 11416
intro 11417
mp 10822 11418 1985
mp 11045 1985 11419
intro 11420
gen 11421
mp 10824 1985 11422
intro 11423
dne 11424
mp 11044 1985 11425
intro 11426
gen 11427
mp 10827 11043 11428
intro 11429
dne 11430
mp 2047 1985 11431
intro 11432
gen 11433
mp 10782 10783 11434
intro 11435
dne 11436
mp 37 1985 11437
intro 11438
gen 11439
mp 10779 10780 11440
intro 11441
dne 11442
intro 11443
intro 11444
gen 11445
gen 11446
intro 11447
intro 11448
gen 11449
mp 10608 10765 11450
mp 10505 10574 11451
intro 11452
intro 11453
intro 11454
intro 11455
intro 11456
gen 11457
gen 11458
gen 11459
gen 11460
gen 11461
gen 11462
gen 11463
mp 1013 10499 11464
intro 11465
= 161 1
= 161 1620
= 762 127
imp 11469 89
imp 760 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 389 11475
imp 11476 89
imp 5094 11477
imp 11478 89
= 162 127
imp 11480 89
imp 760 11481
imp 11482 89
imp 11483 89
all 11484
imp 11485 89
imp 389 11486
imp 11487 89
imp 4649 11488
imp 11489 89
imp 3806 780
= 8730 142
imp 11492 89
imp 2587 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 4283 11498
imp 11499 89
imp 11491 11500
imp 11501 89
imp 3806 206
imp 2587 6650
imp 11504 89
imp 11505 89
all 11506
imp 11507 89
imp 4283 11508
imp 11509 89
imp 11503 11510
imp 11511 89
imp 11512 768
imp 11502 11513
imp 3810 781
= 6661 394
imp 11516 89
imp 4907 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 4312 11522
imp 11523 89
imp 11515 11524
imp 11525 89
imp 3810 206
= 4908 394
imp 11528 89
imp 4907 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 4312 11534
imp 11535 89
imp 11527 11536
imp 11537 89
imp 11538 119
imp 11526 11539
all 11540
= 787 542
imp 11542 89
imp 786 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 523 11548
imp 11549 89
imp 782 11550
imp 11551 89
= 800 542
imp 11553 89
imp 786 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 523 11559
imp 11560 89
imp 799 11561
imp 11562 89
imp 11563 119
imp 11552 11564
all 11565
all 11566
spec 816 17 1985
spec 11567 127 11568
spec 11541 5 11569
spec 11514 1 11570
mp 11490 11571 1985
+ 268 0
= 11573 17
imp 11574 89
imp 389 11575
imp 11576 89
imp 2587 6682
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 4283 11582
imp 11583 89
imp 4676 11584
imp 11585 89
imp 11472 11586
imp 11505 11526
all 11588
imp 4586 11552
all 11590
all 11591
spec 826 17 1985
spec 11592 127 11593
spec 11589 1 11594
spec 11587 0 11595
= 0 127
imp 11597 89
= 2 142
imp 11599 89
all 11600
imp 11601 89
spec 4244 127 4245
spec 112 127 1985
mp 11602 11603 11604
subst 206 0 127 1985 4250
mp 1713 1985 11606
intro 11607
mp 11598 11605 11608
mp 389 1985 11609
+ 761 0
= 11611 1
subst 3819 268 3415 4043 3821
+ 3415 0
add0 3415
law 11615
= 11611 8485
refl 11573
law 11618
subst 11617 268 3415 4043 11619
subst 11612 11614 3415 11616 11620
subst 11612 3415 268 11613 11621
subst 11612 268 17 1985 11622
mp 11574 11610 11623
intro 11624
mp 11577 11596 11625
mp 11479 11572 11626
subst 11468 5 1 11627 6419
subst 11467 268 17 1985 11628
mp 3895 1985 11629
intro 11630
* 0 17
= 11632 1
= 4828 1
= 4828 64
subst 3290 127 0 1985 11242
subst 11635 0 127 11636 8319
subst 11634 268 17 1985 11637
subst 8317 48 0 8316 8319
subst 11633 0 48 11639 4829
subst 11633 48 17 11638 11640
= 161 3328
subst 11642 127 0 1985 6419
subst 11467 4828 17 11641 11643
mp 3895 1985 11644
intro 11645
mp 3805 11631 11646
intro 11647
dne 11648
mp 3895 1985 11649
intro 11650
gen 11651
mp 271 1985 11652
intro 11653
dne 11654
intro 11655
intro 11656
gen 11657
gen 11658
gen 11659
mp 844 11466 11660
intro 11661
mp 782 1985 7005
spec 792 1 1985
mp 822 11664 1985
intro 11665
intro 11666
mp 795 11663 11667
intro 11668
intro 11669
gen 11670
gen 11671
gen 11672
gen 11673
mp 827 11662 11674
intro 11675
mp 523 4856 4254
mp 4657 1985 1985
intro 11678
intro 11679
mp 4659 1985 11680
intro 11681
dne 11682
mp 389 11683 11609
imp 2047 202
= 8730 542
imp 11686 89
imp 2587 11687
imp 11688 89
imp 11044 769
imp 11690 89
imp 11689 11691
imp 4888 11692
spec 4919 17 4987
spec 11693 1 11694
mp 4883 11695 1985
mp 4653 11696 1985
mp 2047 1985 1985
intro 11698
intro 11699
mp 11685 11697 11700
intro 11701
dne 11702
intro 11703
mp 4650 1985 1985
intro 11705
intro 11706
mp 4652 1985 11707
intro 11708
dne 11709
mp 4650 11704 11710
intro 11711
mp 4652 1985 3107
intro 11713
dne 11714
mp 760 11712 11715
intro 11716
mp 4653 11717 1985
mp 2047 1985 11718
intro 11719
gen 11720
mp 4655 11684 11721
intro 11722
dne 11723
intro 11724
mp 788 11725 5045
intro 11726
mp 786 11727 5053
intro 11728
mp 791 11729 1985
mp 37 1985 11730
intro 11731
gen 11732
mp 793 11677 11733
intro 11734
dne 11735
mp 119 1985 11736
intro 11737
mp 799 1985 1985
intro 11739
intro 11740
mp 810 1985 11741
intro 11742
dne 11743
mp 780 11744 1985
subst 1205 1 0 11745 5154
mp 782 1985 1985
intro 11747
intro 11748
mp 797 1985 11749
intro 11750
dne 11751
mp 780 11752 1985
subst 768 0 1 11746 11753
mp 119 1985 11754
intro 11755
mp 1760 11738 11756
intro 11757
dne 11758
intro 11759
intro 11760
gen 11761
gen 11762
gen 11763
gen 11764
mp 817 11676 11765
intro 11766
= 394 208
imp 11768 89
all 11769
spec 367 142 1985
= 246 313
imp 11772 89
all 11773
imp 11774 89
= 246 591
imp 11776 89
all 11777
imp 11778 89
imp 7591 259
imp 11779 11780
spec 6988 183 6989
spec 11781 142 11782
spec 6992 17 6993
mp 2213 11784 4247
mp 11775 11783 11785
intro 5000
intro 11787
mp 755 1985 11788
intro 11789
dne 11790
mp 750 11786 11791
mp 4283 11771 11792
= 142 17
imp 767 89
imp 11794 11795
imp 11796 89
= 592 6
imp 11798 89
all 11799
imp 11800 89
* 208 142
+ 11802 127
= 11803 542
imp 11804 89
imp 11801 11805
imp 11806 89
* 208 17
+ 11808 5
= 11809 542
imp 11810 89
imp 188 11811
imp 11812 89
= 128 394
imp 11814 89
all 11815
imp 11816 89
= 8 542
imp 11818 89
all 11819
imp 11820 89
imp 11821 3144
imp 2648 11822
spec 229 142 1985
spec 11823 17 11824
* 6 127
+ 11826 17
= 11827 549
+ 58 142
= 11829 549
imp 11830 393
imp 11828 11831
imp 7706 11832
= 592 313
imp 11834 89
all 11835
imp 11836 89
* 183 5
+ 11838 127
= 11839 720
+ 7039 394
= 11841 720
imp 11842 219
imp 11840 11843
imp 11837 11844
all 11845
= 2107 591
imp 11847 89
all 11848
imp 11849 89
+ 7052 142
= 11851 896
= 617 896
imp 11853 219
imp 11852 11854
imp 11850 11855
all 11856
all 11857
= 599 903
= 602 903
imp 11860 219
imp 11859 11861
imp 597 11862
all 11863
all 11864
all 11865
= 599 949
= 602 949
imp 11868 219
imp 11867 11869
imp 597 11870
all 11871
all 11872
all 11873
all 11874
spec 611 542 1985
spec 11875 1 11876
spec 11866 5 11877
spec 11858 127 11878
spec 11846 17 11879
spec 11833 142 11880
mp 188 11881 1985
mp 11810 11882 1985
mp 11804 11883 1985
mp 7892 11825 11884
= 2107 183
imp 11886 89
all 11887
imp 11888 89
+ 1912 142
= 11890 549
+ 58 17
= 11892 549
imp 11893 11821
imp 11891 11894
imp 11889 11895
= 2437 313
imp 11897 89
all 11898
imp 11899 89
+ 11838 394
= 11901 720
+ 7039 127
= 11903 720
imp 11904 219
imp 11902 11905
imp 11900 11906
all 11907
= 2513 591
imp 11909 89
all 11910
imp 11911 89
+ 7052 542
= 11913 896
imp 11914 11854
imp 11912 11915
all 11916
all 11917
spec 11866 127 11877
spec 11918 5 11919
spec 11908 142 11920
spec 11896 17 11921
mp 11801 11922 1985
mp 11804 11923 1985
mp 11810 11924 1985
mp 11817 11885 11925
mp 11794 1985 11926
+ 11802 5
= 11803 11928
= 5629 42
imp 11930 11794
= 5754 13
imp 11932 4913
all 11933
spec 46 127 1985
spec 11934 5 11935
spec 11931 11802 11936
= 11890 1
= 549 1
= 11827 11892
refl 142
law 11941
subst 4689 142 17 11926 11942
refl 11809
law 11944
subst 11940 17 142 11943 11945
= 1 11827
subst 11947 11809 542 1985 11945
subst 11939 11809 11928 11946 11948
subst 11938 542 11928 11949 1985
mp 11929 11937 11950
mp 767 11927 11951
intro 11952
intro 11953
mp 11810 1985 1985
intro 11955
intro 11956
mp 11812 1985 11957
intro 11958
dne 11959
mp 11810 11954 11960
intro 11961
mp 188 1985 1985
intro 11963
intro 11964
mp 11812 1985 11965
intro 11966
dne 11967
mp 188 11962 11968
intro 11969
+ 3415 17
= 11971 549
imp 11972 89
imp 3081 11973
imp 11974 89
subst 11975 394 208 1985 1985
mp 11813 11970 11976
intro 11977
mp 11804 1985 1985
intro 11979
intro 11980
mp 11806 1985 11981
intro 11982
dne 11983
mp 11804 11978 11984
intro 11985
mp 11801 1985 1985
intro 11987
intro 11988
mp 11806 1985 11989
intro 11990
dne 11991
mp 11801 11986 11992
intro 11993
+ 3919 142
= 11995 549
imp 11996 89
imp 2633 11997
imp 11998 89
subst 11999 394 208 1985 1985
mp 11807 11994 12000
mp 11797 1985 12001
intro 12002
gen 12003
mp 11770 11793 12004
intro 12005
dne 12006
intro 12007
intro 12008
gen 12009
gen 12010
gen 12011
gen 12012
gen 12013
gen 12014
mp 779 11767 12015
intro 12016
imp 393 298
imp 259 12018
all 12019
+ 394 17
+ 12021 1
= 12022 5
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 12020 12027
imp 12028 89
imp 12029 89
imp 259 12030
imp 12031 89
imp 12032 89
all 12033
+ 542 127
+ 12035 1
= 12036 5
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 301 12041
imp 12042 89
imp 12043 89
imp 259 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
spec 311 128 1985
spec 12049 5 12050
* 593 5
s 12052
= 592 12053
imp 12054 89
all 12055
imp 12056 89
* 1 12053
+ 12058 142
= 17 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12057 12064
imp 12065 89
imp 2102 355
imp 4354 12067
all 12068
all 12069
imp 12070 89
imp 12066 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 729 680
imp 713 12080
all 12081
all 12082
imp 12083 89
all 12084
= 8 394
imp 12086 89
all 12087
imp 12088 89
imp 12089 298
imp 259 12090
all 12091
imp 2102 680
imp 4354 12093
all 12094
all 12095
imp 12096 89
all 12097
imp 12098 89
imp 2648 12099
imp 12092 12100
imp 259 12101
imp 2490 680
imp 541 12103
all 12104
all 12105
imp 12106 89
all 12107
imp 12108 89
imp 10301 12109
imp 301 12110
imp 259 12111
all 12112
= 949 551
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
imp 548 12118
imp 12119 89
imp 12120 680
imp 541 12121
all 12122
all 12123
imp 12124 89
all 12125
imp 12126 89
imp 10311 12127
imp 301 12128
imp 259 12129
all 12130
all 12131
spec 693 142 1985
spec 12132 127 12133
spec 12113 17 12134
spec 12102 1 12135
mp 259 12136 1985
mp 12020 12137 1985
= 2625 12021
imp 12139 89
all 12140
imp 12141 89
= 2640 12035
imp 12143 89
all 12144
imp 12145 89
imp 12040 2648
imp 12146 12147
= 6248 17
imp 12149 89
all 12150
imp 12151 89
imp 123 10301
imp 12152 12153
all 12154
spec 140 142 1985
spec 12155 6395 12156
spec 12148 1 12157
= 6395 6395
spec 12140 5 1985
refl 6395
law 12161
mp 12159 12160 12162
intro 12163
mp 12142 12158 12164
mp 12026 12165 1985
mp 2637 12138 12166
* 2436 5
s 12168
= 2107 12169
imp 12170 89
all 12171
imp 12172 89
* 1 12169
+ 12174 394
= 17 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12173 12180
imp 12181 89
imp 2490 355
imp 10246 12183
all 12184
all 12185
imp 12186 89
imp 12182 12187
imp 12188 89
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
s 8580
= 592 12196
imp 12197 89
all 12198
imp 12199 89
* 1 12196
+ 12201 142
= 5 12202
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
imp 12200 12207
imp 12208 89
= 142 1034
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 1032 12214
imp 12215 89
= 127 1034
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
imp 1032 12221
imp 12222 89
imp 12216 12223
imp 4354 12224
all 12225
all 12226
imp 12227 89
imp 12209 12228
imp 12229 89
imp 12230 89
all 12231
imp 12089 446
imp 259 12233
all 12234
imp 11821 527
imp 259 12236
all 12237
* 2436 142
s 12239
= 184 12240
imp 12241 89
all 12242
imp 12243 89
* 1 12240
+ 12245 17
= 5 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12244 12251
imp 12252 89
= 394 551
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 548 12258
imp 12259 89
imp 12260 565
imp 10246 12261
all 12262
all 12263
imp 12264 89
imp 12253 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 294 12270
imp 12238 12271
imp 523 12272
imp 294 398
imp 259 12274
all 12275
= 184 414
imp 12277 89
all 12278
imp 12279 89
* 1 414
+ 12281 17
= 5 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12280 12287
imp 12288 89
= 542 722
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 719 12294
imp 12295 89
= 127 722
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 719 12301
imp 12302 89
imp 12296 12303
imp 541 12304
all 12305
all 12306
imp 12307 89
imp 12289 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 393 12313
imp 12276 12314
imp 389 12315
all 12316
spec 581 1 1985
spec 580 5 12318
spec 12317 127 12319
spec 12273 17 12320
mp 255 12321 1985
mp 12235 12322 1985
= 12036 17
imp 12324 89
all 12325
imp 12326 89
= 128 12035
imp 12328 89
all 12329
imp 12330 89
+ 549 142
= 143 12332
imp 12333 89
all 12334
imp 12335 89
+ 12332 1
= 12337 5
imp 12338 89
all 12339
imp 12340 89
imp 12341 665
imp 12336 12342
spec 8270 12021 8271
spec 12343 5 12344
+ 17 394
= 12346 12021
spec 12329 394 1985
spec 6048 394 6049
mp 12347 12348 12349
intro 12350
mp 12331 12345 12351
mp 12327 12352 1985
mp 132 12323 12353
* 2512 5
s 12355
= 2437 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 542
= 17 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
imp 2414 355
imp 3165 12370
all 12371
all 12372
imp 12373 89
imp 12369 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
spec 12380 1 1985
imp 2102 12223
imp 4354 12384
all 12385
all 12386
imp 12387 89
imp 12209 12388
imp 12389 89
spec 12190 17 1985
mp 12209 1985 1985
= 394 1061
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 1060 12397
imp 12398 89
= 142 1061
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 1060 12404
imp 12405 89
imp 12399 12406
imp 4923 12407
= 394 722
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 719 12413
imp 12414 89
imp 12296 12415
imp 3165 12416
all 12417
spec 12418 5 1985
spec 12408 1 12419
mp 4354 12420 1985
imp 2397 12399
imp 4923 12422
imp 2414 12296
imp 3165 12424
all 12425
spec 12426 5 1985
spec 12423 1 12427
mp 4354 12428 1985
mp 2102 12429 1985
mp 12216 12421 12430
intro 12431
intro 12432
gen 12433
gen 12434
mp 12387 12392 12435
intro 12436
mp 12390 12391 12437
intro 12438
mp 12192 12383 12439
intro 12440
intro 12441
mp 12227 1985 1985
intro 12443
intro 12444
mp 12229 1985 12445
intro 12446
dne 12447
mp 12227 12442 12448
intro 12449
intro 12392
intro 12451
mp 12229 1985 12452
intro 12453
dne 12454
mp 12209 12450 12455
intro 12456
mp 12230 12457 1985
mp 12382 1985 12458
intro 12459
gen 12460
mp 12232 12354 12461
intro 12462
dne 12463
mp 12195 1985 12464
intro 12465
gen 12466
mp 12085 12167 12467
intro 12468
dne 12469
intro 12470
mp 12026 1985 1985
intro 12472
intro 12473
mp 12028 1985 12474
intro 12475
dne 12476
mp 12026 12471 12477
intro 12478
mp 12020 1985 1985
intro 12480
intro 12481
mp 12028 1985 12482
intro 12483
dne 12484
mp 12020 12479 12485
intro 12486
mp 12029 1985 1985
intro 12488
intro 12489
mp 12031 1985 12490
intro 12491
dne 12492
mp 12029 12487 12493
intro 12494
mp 259 1985 1985
intro 12496
intro 12497
mp 12031 1985 12498
intro 12499
dne 12500
mp 259 12495 12501
intro 12502
mp 12032 12503 1985
mp 12079 1985 12504
intro 12505
gen 12506
mp 12034 12051 12507
intro 12508
dne 12509
gen 12510
gen 12511
gen 12512
gen 12513
mp 746 12017 12514
intro 12515
imp 729 12223
imp 1097 12517
all 12518
all 12519
imp 12520 89
all 12521
imp 12522 89
imp 294 12523
all 12524
spec 12524 5 1985
mp 4118 12526 4140
intro 12527
imp 9782 12517
all 12529
all 12530
imp 12531 89
all 12532
imp 12533 89
imp 453 12534
imp 12524 12535
all 12536
imp 9810 681
all 12538
all 12539
imp 12540 89
all 12541
imp 12542 89
imp 9794 12543
ind 12524
= 0 348
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 337 12550
imp 12551 89
imp 1041 12552
imp 9810 12553
all 12554
all 12555
spec 12541 0 1985
mp 12556 12557 9835
intro 12558
intro 12559
mp 12544 12545 12560
mp 294 1985 1985
= 184 593
imp 12563 89
all 12564
imp 12565 89
imp 2102 565
imp 12566 12567
all 12568
all 12569
imp 12570 89
all 12571
imp 12572 89
imp 1068 89
all 12574
imp 729 89
all 12576
imp 12577 89
= 896 348
imp 12579 89
all 12580
imp 12581 89
imp 12582 89
imp 337 12583
imp 12584 89
imp 12585 89
all 12586
imp 12587 89
all 12588
spec 365 394 1985
spec 12589 142 12590
spec 12578 5 12591
= 184 2436
imp 12593 89
all 12594
imp 12595 89
imp 2490 12303
imp 12596 12597
all 12598
all 12599
imp 12600 89
all 12601
imp 12602 89
= 184 10519
imp 12604 89
all 12605
imp 12606 89
+ 10524 17
= 5 12608
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 12607 12613
imp 12614 89
imp 12415 12303
imp 713 12616
all 12617
all 12618
imp 12619 89
imp 12615 12620
imp 12621 89
imp 12622 89
all 12623
imp 12089 1777
imp 259 12625
all 12626
= 184 10551
imp 12628 89
all 12629
imp 12630 89
+ 10556 17
= 5 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12631 12637
imp 12638 89
= 542 2095
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 2093 12644
imp 12645 89
= 127 2095
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 2093 12651
imp 12652 89
imp 12646 12653
imp 4354 12654
all 12655
all 12656
imp 12657 89
imp 12639 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 12089 12663
imp 12627 12664
imp 4283 12665
imp 294 2677
imp 259 12667
all 12668
= 184 914
imp 12670 89
all 12671
imp 12672 89
+ 919 17
= 5 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12673 12679
imp 12680 89
= 549 2483
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 2481 12686
imp 12687 89
= 127 2483
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 2481 12693
imp 12694 89
imp 12688 12695
imp 541 12696
all 12697
all 12698
imp 12699 89
imp 12681 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 11821 12705
imp 12669 12706
imp 4312 12707
all 12708
= 720 551
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 548 12714
imp 12715 89
imp 12716 565
imp 541 12717
all 12718
all 12719
imp 12720 89
imp 537 12721
imp 12722 89
imp 12723 89
all 12724
imp 12725 89
imp 294 12726
imp 530 12727
imp 523 12728
all 12729
all 12730
spec 581 5 1985
spec 12731 127 12732
spec 12709 17 12733
spec 12666 1 12734
mp 389 12735 1985
= 8 549
imp 12737 89
all 12738
imp 12739 89
imp 12740 1777
imp 259 12741
spec 12742 1 1985
mp 259 12743 1985
imp 2637 123
imp 4216 12745
spec 140 1 1985
spec 139 127 12747
spec 12746 394 12748
mp 393 12749 1985
mp 10329 12750 1985
mp 11821 12744 12751
intro 12752
intro 12753
gen 12754
mp 401 12736 12755
= 6248 142
imp 12757 89
all 12758
imp 12759 89
= 25 720
imp 12761 89
all 12762
imp 12763 89
imp 10311 123
imp 12764 12765
spec 139 542 12747
spec 12766 127 12767
= 8 720
imp 12769 89
all 12770
imp 12771 89
imp 2148 12772
= 8 896
imp 12774 89
all 12775
imp 12776 89
imp 2102 12777
all 12778
= 903 348
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 337 12784
imp 12785 89
= 8 903
imp 12787 89
all 12788
imp 12789 89
imp 12786 12790
all 12791
all 12792
spec 586 542 1985
spec 12793 394 12794
spec 12779 17 12795
spec 12773 1 12796
mp 1068 12797 1985
mp 12740 12768 12798
mp 12760 12799 1985
mp 393 12756 12800
= 184 2512
imp 12802 89
all 12803
imp 12804 89
imp 2414 12653
imp 12805 12806
all 12807
all 12808
imp 12809 89
all 12810
imp 12811 89
spec 12810 1 1985
= 5 394
imp 12814 89
= 695 549
imp 12816 89
all 12817
imp 12818 89
= 7 1043
imp 12820 89
all 12821
imp 12822 89
+ 1048 5
= 542 12824
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
imp 12823 12829
imp 12830 89
= 142 12824
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 12823 12836
imp 12837 89
imp 12831 12838
imp 12819 12839
= 394 2483
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 2481 12845
imp 12846 89
imp 12688 12847
imp 10246 12848
all 12849
spec 12850 5 1985
spec 12840 1 12851
mp 713 12852 1985
imp 2346 12831
imp 12819 12854
imp 9871 12688
imp 10246 12856
all 12857
spec 12858 5 1985
spec 12855 1 12859
mp 713 12860 1985
mp 2490 12861 1985
mp 12415 12853 12862
intro 12863
imp 769 3081
imp 136 12865
spec 225 5 1985
spec 12866 394 12867
imp 7718 136
spec 282 5 1985
spec 12869 394 12870
mp 12596 12871 1985
mp 4221 12868 12872
mp 12815 12873 1985
mp 713 12864 12874
mp 12303 1985 12875
intro 12876
= 184 2439
imp 12878 89
all 12879
imp 12880 89
+ 2444 17
= 142 12882
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 12881 12887
imp 12888 89
subst 1399 5 394 1985 3251
* 2512 720
s 12891
= 7 12892
imp 12893 89
all 12894
imp 12895 89
* 1 12892
+ 12897 5
= 142 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12896 12903
imp 12904 89
= 592 9890
imp 12906 89
all 12907
imp 12908 89
+ 9895 142
= 903 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12909 12915
imp 12916 89
= 2107 10092
imp 12918 89
all 12919
imp 12920 89
+ 10097 394
= 949 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
imp 10105 6633
imp 12929 12930
spec 10396 127 10434
spec 12931 1 12932
mp 12917 12933 1985
mp 9903 12934 1985
subst 12905 127 1 12935 1985
intro 12936
= 184 2591
imp 12938 89
all 12939
imp 12940 89
+ 2596 17
= 949 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12941 12947
imp 12948 89
subst 2678 394 5 12890 3182
subst 12949 5 394 12950 1985
mp 9903 12937 12951
subst 12889 394 5 12890 12952
mp 12303 1985 12953
intro 12954
mp 12815 12877 12955
intro 12956
dne 12957
intro 12958
intro 12959
gen 12960
gen 12961
mp 12600 12813 12962
intro 12963
intro 12964
mp 12619 1985 1985
intro 12966
intro 12967
mp 12621 1985 12968
intro 12969
dne 12970
mp 12619 12965 12971
intro 12972
mp 12615 1985 1985
intro 12974
intro 12975
mp 12621 1985 12976
intro 12977
dne 12978
mp 12615 12973 12979
intro 12980
mp 12622 12981 1985
mp 12812 1985 12982
intro 12983
gen 12984
mp 12624 12801 12985
intro 12986
dne 12987
mp 12603 1985 12988
intro 12989
gen 12990
mp 12575 12592 12991
intro 12992
dne 12993
mp 12573 1985 12994
intro 12995
gen 12996
mp 12522 12562 12997
intro 12998
dne 12999
intro 13000
imp 201 123
imp 9039 13002
spec 139 208 12747
spec 13003 17 13004
spec 117 1 1985
mp 117 13005 13006
mp 453 13007 1985
mp 294 13001 13008
intro 13009
intro 13010
gen 13011
mp 12537 12561 13012
mp 12525 12528 13013
intro 13014
intro 13015
intro 13016
gen 13017
gen 13018
gen 13019
gen 13020
mp 694 12516 13021
intro 13022
+ 500 5
= 13024 394
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 646 13029
imp 13030 89
+ 500 17
= 13032 394
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 490 13037
imp 13038 89
= 695 10519
imp 13040 89
all 13041
imp 13042 89
* 10519 1
+ 13044 127
= 13045 542
imp 13046 89
all 13047
imp 13048 89
imp 13049 89
imp 13043 13050
imp 13051 89
+ 13044 5
= 13053 542
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 10523 13058
imp 13059 89
imp 13060 768
imp 13052 13061
* 10551 1
+ 13063 17
= 13064 549
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 12631 13069
imp 13070 89
+ 13063 5
= 13072 549
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 10555 13077
imp 13078 89
imp 13079 119
imp 13071 13080
all 13081
= 617 720
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 616 13087
imp 13088 89
= 319 720
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 317 13094
imp 13095 89
imp 13096 119
imp 13089 13097
all 13098
all 13099
spec 636 142 1985
spec 13100 332 13101
spec 13082 5 13102
spec 13062 1 13103
imp 10532 13060
* 544 1
+ 13106 5
= 13107 549
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 548 13112
imp 13113 89
imp 558 13114
all 13115
= 720 348
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 337 13121
imp 13122 89
= 339 720
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 337 13128
imp 13129 89
imp 13123 13130
all 13131
all 13132
spec 641 142 1985
spec 13133 127 13134
spec 13116 17 13135
spec 13105 5 13136
mp 499 13137 1985
mp 13039 13104 13138
spec 13105 1 13136
mp 654 13140 1985
mp 13031 13139 13141
intro 13142
intro 13143
gen 13144
gen 13145
gen 13146
gen 13147
gen 13148
mp 661 13023 13149
intro 13150
mp 337 1985 1985
intro 13152
intro 13153
mp 354 1985 13154
intro 13155
dne 13156
mp 337 1985 13157
mp 352 1985 1985
intro 13159
intro 13160
mp 354 1985 13161
intro 13162
dne 13163
spec 13034 1 1985
* 458 5
+ 13166 17
= 13167 1
subst 4689 142 348 1985 11942
= 13167 42
= 500 491
spec 66 333 1985
spec 13171 1 13172
refl 339
law 13174
subst 13170 338 347 13173 13175
subst 13168 348 142 13169 13176
mp 340 13165 13177
intro 13178
mp 13036 1985 13179
intro 13180
gen 13181
mp 351 13164 13182
intro 13183
dne 13184
mp 343 13158 13185
intro 13186
intro 13187
gen 13188
gen 13189
gen 13190
gen 13191
mp 642 13151 13192
intro 13193
imp 603 89
all 13195
+ 598 17
= 599 13197
= 5629 6047
imp 13199 11044
spec 11934 17 11935
spec 13200 598 13201
+ 7602 142
= 13203 1
* 593 1
+ 13205 127
+ 7602 127
= 13206 13207
= 695 593
imp 13209 89
all 13210
imp 13211 89
+ 12052 127
= 13213 542
+ 13205 142
= 13215 542
imp 13216 219
imp 13214 13217
imp 10338 13218
= 2107 2512
imp 13220 89
all 13221
imp 13222 89
+ 12168 142
= 13224 549
* 2436 1
+ 13226 394
= 13227 549
imp 13228 219
imp 13225 13229
imp 13223 13230
all 13231
= 2437 2588
imp 13233 89
all 13234
imp 13235 89
+ 12355 394
= 13237 720
* 2512 1
+ 13239 17
= 13240 720
imp 13241 219
imp 13238 13242
imp 13236 13243
all 13244
all 13245
= 592 10936
imp 13247 89
all 13248
imp 13249 89
* 2588 5
+ 13251 127
= 13252 896
* 2588 1
+ 13254 17
= 13255 896
imp 13256 219
imp 13253 13257
imp 13250 13258
all 13259
all 13260
all 13261
all 11866
spec 611 394 1985
spec 13263 142 13264
spec 13262 17 13265
spec 13246 127 13266
spec 13232 1 13267
spec 13219 5 13268
mp 13212 13269 1985
mp 603 13270 1985
mp 600 13271 1985
mp 123 7179 13272
= 2107 2436
imp 13274 89
all 13275
imp 13276 89
= 13203 542
= 13206 542
imp 13279 294
imp 13278 13280
imp 13277 13281
= 2437 2512
imp 13283 89
all 13284
imp 13285 89
+ 12168 394
= 13287 549
+ 13226 142
= 13289 549
imp 13290 219
imp 13288 13291
imp 13286 13292
all 13293
= 2513 2588
imp 13295 89
all 13296
imp 13297 89
+ 12355 542
= 13299 720
imp 13300 13242
imp 13298 13301
all 13302
all 13303
spec 13262 127 13265
spec 13304 17 13305
spec 13294 5 13306
spec 13282 1 13307
mp 597 13308 1985
mp 600 13309 1985
mp 603 13310 1985
mp 219 13273 13311
subst 1399 5 1 13312 3251
subst 1205 1 5 13313 5154
refl 13197
law 13315
subst 13208 5 1 13314 13316
= 1 13213
refl 602
law 13319
subst 13318 602 394 1985 13320
subst 3149 602 13197 13317 13321
subst 13204 394 13197 13322 1985
mp 13198 13202 13323
mp 2047 1985 13324
intro 13325
gen 13326
mp 13196 1985 13327
intro 13328
dne 13329
mp 37 1985 13330
intro 13331
gen 13332
mp 620 1985 13333
intro 13334
dne 13335
intro 13336
mp 628 1985 1985
intro 13338
intro 13339
mp 630 1985 13340
intro 13341
dne 13342
mp 628 13337 13343
intro 13344
mp 317 1985 1985
intro 13346
intro 13347
mp 630 1985 13348
intro 13349
dne 13350
mp 317 13345 13351
intro 13352
mp 631 13353 1985
intro 13354
mp 621 1985 1985
intro 13356
intro 13357
mp 623 1985 13358
intro 13359
dne 13360
mp 621 13355 13361
intro 13362
intro 7079
intro 13364
mp 623 1985 13365
intro 13366
dne 13367
mp 616 13363 13368
intro 13369
mp 624 13370 1985
intro 13371
intro 13372
gen 13373
gen 13374
gen 13375
gen 13376
mp 637 13194 13377
intro 13378
s 13203
+ 13380 1
= 13381 13203
imp 13382 89
all 13383
imp 13384 89
spec 196 599 1985
+ 13213 1
= 13387 13203
imp 13388 89
all 13389
imp 13390 89
= 13381 13213
imp 13392 89
all 13393
imp 13394 89
* 2436 127
+ 13396 394
s 13397
+ 13398 1
+ 7615 142
= 13399 13400
imp 13401 89
all 13402
imp 13403 89
+ 13400 1
= 13405 5
imp 13406 89
all 13407
imp 13408 89
= 13399 5
imp 13410 89
all 13411
imp 13412 89
imp 13409 13413
imp 13404 13414
* 2512 142
+ 13416 542
s 13417
+ 13418 1
= 13419 17
imp 13420 89
all 13421
imp 13422 89
= 13419 5
imp 13424 89
all 13425
imp 13426 89
imp 123 13427
imp 13423 13428
all 13429
s 599
spec 140 13431 1985
spec 13430 602 13432
spec 13415 599 13433
+ 7602 593
+ 13435 1
= 13436 13213
imp 13437 89
all 13438
imp 13439 89
= 13381 13435
imp 13441 89
all 13442
imp 13443 89
+ 13396 2436
= 13399 13445
imp 13446 89
all 13447
imp 13448 89
+ 13445 1
= 13450 5
imp 13451 89
all 13452
imp 13453 89
imp 13454 13413
imp 13449 13455
+ 598 591
spec 13430 13457 13432
spec 13456 602 13458
+ 7602 591
+ 13460 1
= 13461 13435
imp 13462 89
all 13463
imp 13464 89
= 13381 13460
imp 13466 89
all 13467
imp 13468 89
+ 13396 593
= 13399 13470
imp 13471 89
all 13472
imp 13473 89
+ 13470 1
= 13475 5
imp 13476 89
all 13477
imp 13478 89
imp 13479 13413
imp 13474 13480
+ 598 313
spec 13430 13482 13432
spec 13481 13457 13483
= 13431 13482
= 13380 1
imp 13486 13413
spec 125 13431 1985
spec 13487 13482 13488
= 1 13460
addS 598 127
law 13491
refl 13482
law 13493
subst 13490 13482 13431 13492 13494
mp 13485 13489 13495
mp 13469 13484 13496
= 7603 7602
imp 13498 89
all 13499
imp 13500 89
+ 13396 1
= 13502 13396
imp 13503 89
all 13504
imp 13505 89
+ 13396 5
= 13475 13507
imp 13508 89
all 13509
imp 13510 89
imp 2633 13511
imp 13506 13512
+ 13416 1
= 13514 13416
imp 13515 89
all 13516
imp 13517 89
+ 13416 17
+ 13519 1
+ 13416 5
= 13520 13521
imp 13522 89
all 13523
imp 13524 89
imp 123 13525
imp 13518 13526
all 13527
* 2588 394
+ 13529 1
= 13530 127
imp 13531 89
all 13532
imp 13533 89
+ 13529 17
+ 13535 1
= 13536 150
imp 13537 89
all 13538
imp 13539 89
imp 123 13540
imp 13534 13541
all 13542
all 13543
spec 159 598 1985
spec 13544 598 13545
spec 13528 313 13546
spec 13513 591 13547
spec 107 598 1985
mp 13501 13548 13549
mp 597 13550 1985
mp 13465 13497 13551
mp 13444 13459 13552
+ 12052 1
= 13554 13213
imp 13555 89
all 13556
imp 13557 89
= 13436 12052
imp 13559 89
all 13560
imp 13561 89
= 13450 7615
imp 13563 89
all 13564
imp 13565 89
= 7616 5
imp 13567 89
all 13568
imp 13569 89
imp 13570 13454
imp 13566 13571
+ 13416 2512
+ 13573 1
= 13574 17
imp 13575 89
all 13576
imp 13577 89
= 13574 5
imp 13579 89
all 13580
imp 13581 89
imp 123 13582
imp 13578 13583
all 13584
spec 140 13457 1985
spec 13585 601 13586
spec 13572 602 13587
* 593 183
+ 13589 1
= 13590 12052
imp 13591 89
all 13592
imp 13593 89
= 13436 13589
imp 13595 89
all 13596
imp 13597 89
* 2436 313
= 13450 13599
imp 13600 89
all 13601
imp 13602 89
+ 13599 1
= 13604 5
imp 13605 89
all 13606
imp 13607 89
imp 13608 13454
imp 13603 13609
* 591 6
spec 13585 13611 13586
spec 13610 601 13612
= 13457 13611
= 13435 1
imp 13615 13454
spec 125 13457 1985
spec 13616 13611 13617
= 1 13589
mulS 591 5
law 13620
refl 13611
law 13622
subst 13619 13611 13457 13621 13623
mp 13614 13618 13624
mp 13598 13613 13625
= 2107 593
imp 13627 89
all 13628
imp 13629 89
= 2437 2436
imp 13631 89
all 13632
imp 13633 89
= 13604 12168
imp 13635 89
all 13636
imp 13637 89
imp 3081 13638
imp 13634 13639
= 2513 2512
imp 13641 89
all 13642
imp 13643 89
= 8886 12355
imp 13645 89
all 13646
imp 13647 89
imp 123 13648
imp 13644 13649
all 13650
= 2589 127
imp 13652 89
all 13653
imp 13654 89
* 2588 17
+ 13656 1
= 13657 163
imp 13658 89
all 13659
imp 13660 89
imp 123 13661
imp 13655 13662
all 13663
all 13664
spec 172 591 1985
spec 13665 591 13666
spec 13651 6 13667
spec 13640 1 13668
spec 107 591 1985
mp 13630 13669 13670
mp 201 13671 1985
mp 13594 13626 13672
mp 13562 13588 13673
= 602 602
spec 13556 17 1985
mp 13675 13676 13320
intro 13677
mp 13558 13674 13678
mp 13440 13553 13679
mp 13395 13434 13680
= 602 599
= 13213 1
imp 13683 13409
spec 125 602 1985
spec 13684 599 13685
= 1 13203
refl 599
law 13688
subst 13687 599 394 1985 13689
subst 13683 394 599 13690 1985
mp 13682 13686 13691
mp 13391 13681 13692
mp 13385 13386 13693
intro 13694
mp 201 13695 9647
intro 13696
dne 13697
intro 13698
intro 13699
intro 13700
gen 13701
gen 13702
gen 13703
gen 13704
gen 13705
gen 13706
mp 612 13379 13707
intro 13708
mp 219 8200 6764
imp 768 136
spec 125 5 1985
spec 13711 1 13712
subst 1205 1 5 1985 5154
mp 119 13713 13714
mp 123 1985 13715
intro 13716
mp 1321 13710 13717
intro 13718
gen 13719
gen 13720
mp 590 13709 13721
intro 13722
+ 5 347
= 13724 142
spec 4214 347 1985
* 5 458
+ 17 13727
= 13728 1
spec 4748 347 4749
subst 13729 348 142 13169 13730
mp 13725 13726 13731
intro 13732
mp 4216 1985 13733
intro 13734
gen 13735
mp 351 13164 13736
intro 13737
dne 13738
intro 13739
gen 13740
gen 13741
gen 13742
gen 13743
mp 587 13723 13744
intro 13745
* 1913 1
* 10519 17
s 13748
= 13747 13749
imp 13750 89
all 13751
imp 13752 89
imp 786 13753
all 13754
imp 13755 89
all 13756
imp 219 398
imp 259 13758
all 13759
* 2150 1
* 878 17
s 13762
= 13761 13763
imp 13764 89
all 13765
imp 13766 89
imp 453 13767
all 13768
imp 13769 89
all 13770
imp 13771 89
imp 13760 13772
imp 389 13773
spec 472 17 1985
spec 13774 5 13775
mp 523 13776 1985
mp 530 13777 1985
+ 10524 127
= 5 13779
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 13043 13784
imp 13785 89
imp 729 12303
imp 713 13787
all 13788
all 13789
imp 13790 89
imp 13786 13791
imp 13792 89
imp 13793 89
all 13794
imp 13795 89
s 13166
* 457 394
+ 13798 17
* 13797 13799
+ 394 13800
= 13801 492
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 490 13806
imp 13807 89
* 10551 127
s 13809
* 10550 549
+ 13811 142
* 13810 13812
+ 549 13813
= 13814 551
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 548 13819
imp 13820 89
imp 558 13821
imp 541 13822
all 13823
all 13824
imp 13825 89
imp 13808 13826
imp 13827 89
s 338
* 332 142
+ 13830 5
* 13829 13831
+ 142 13832
spec 13794 13833 1985
= 25 457
imp 13835 89
all 13836
imp 13837 89
spec 7719 332 7720
= 143 457
imp 13840 89
all 13841
imp 13842 89
imp 2637 136
imp 11817 13844
= 143 17
imp 13846 89
all 13847
imp 13848 89
imp 123 665
imp 13849 13850
all 13851
spec 140 5 1985
spec 13852 127 13853
spec 13845 332 13854
mp 4134 13855 1985
+ 862 1
= 13857 457
imp 13858 89
all 13859
imp 13860 89
= 143 862
imp 13862 89
all 13863
imp 13864 89
= 2625 1014
imp 13866 89
all 13867
imp 13868 89
+ 1014 1
= 13870 5
imp 13871 89
all 13872
imp 13873 89
imp 13874 2637
imp 13869 13875
spec 2651 8518 2652
spec 13876 332 13877
= 127 8518
spec 6634 8518 6635
= 1 862
spec 56 127 1985
refl 8518
law 13883
subst 13881 8518 127 13882 13884
mp 13879 13880 13885
mp 13865 13878 13886
= 13870 598
imp 13888 89
all 13889
imp 13890 89
imp 2637 13891
imp 11779 13892
= 246 593
imp 13894 89
all 13895
imp 13896 89
+ 8456 1
= 13898 12052
imp 13899 89
all 13900
imp 13901 89
imp 123 13902
imp 13897 13903
all 13904
= 13898 163
imp 13906 89
all 13907
imp 13908 89
imp 123 13909
imp 523 13910
all 13911
all 13912
spec 172 51 1985
spec 13913 183 13914
spec 13905 127 13915
spec 13893 127 13916
spec 250 17 1985
mp 11775 13917 13918
spec 107 127 1985
mp 7972 13919 13920
mp 13861 13887 13921
mp 13843 13856 13922
mp 13838 13839 13923
mp 490 1985 13924
* 1 13831
+ 13926 142
* 13927 333
+ 13928 5
= 13833 13929
spec 13803 13927 1985
s 500
* 13932 13799
+ 394 13933
* 1 13799
+ 13935 394
* 13936 458
+ 13937 17
= 13934 13938
s 13044
* 10518 542
+ 13941 5
* 13940 13942
+ 542 13943
* 1 13942
+ 13945 542
* 13946 10519
+ 13947 5
= 13944 13948
all 13949
s 13063
* 10550 17
+ 13952 5
* 13951 13953
+ 17 13954
* 1 13953
+ 13956 17
* 13957 10551
+ 13958 5
= 13955 13959
all 13960
all 13961
spec 485 332 1985
spec 13962 142 13963
spec 13950 5 13964
spec 13939 1 13965
mp 13930 13931 13966
intro 13967
mp 13805 13925 13968
intro 13969
mp 13808 1985 13970
= 13106 13813
imp 13972 89
all 13973
imp 13974 89
= 720 12674
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 12673 13980
imp 13981 89
* 914 1
= 13983 5
imp 13984 89
all 13985
imp 13986 89
+ 720 5
= 13988 12674
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 12673 13993
imp 13994 89
imp 13987 13995
imp 13982 13996
+ 13941 127
* 13749 13998
= 184 2460
imp 14000 89
all 14001
imp 14002 89
+ 2465 17
= 896 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14003 14009
imp 14010 89
* 2460 1
= 14012 5
imp 14013 89
all 14014
imp 14015 89
+ 896 5
= 14017 14004
imp 14018 89
all 14019
imp 14020 89
imp 14021 89
imp 14003 14022
imp 14023 89
imp 14016 14024
imp 14011 14025
all 14026
* 898 1
= 14028 5
imp 14029 89
all 14030
imp 14031 89
+ 903 5
= 14033 905
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 902 14038
imp 14039 89
imp 14032 14040
imp 912 14041
all 14042
all 14043
+ 949 5
= 14045 492
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 490 14050
imp 14051 89
imp 504 14052
imp 10640 14053
all 14054
all 14055
all 14056
spec 518 542 1985
spec 14057 394 14058
spec 14044 5 14059
spec 14027 1 14060
spec 13997 13999 14061
mp 558 14062 1985
= 13106 13810
imp 14064 89
all 14065
imp 14066 89
* 2436 549
s 14068
* 14069 142
s 14070
= 13983 14071
imp 14072 89
all 14073
imp 14074 89
* 14071 5
= 13983 14076
imp 14077 89
all 14078
imp 14079 89
imp 14075 14080
= 14012 17
imp 14082 89
all 14083
imp 14084 89
= 14012 69
imp 14086 89
all 14087
imp 14088 89
imp 14085 14089
all 14090
spec 279 1913 1985
spec 14091 13749 14092
spec 14081 13998 14093
* 2109 1
= 14095 14071
imp 14096 89
all 14097
imp 14098 89
imp 2587 14099
spec 14100 5 1985
mp 541 14101 1985
mp 14067 14094 14102
mp 13975 14063 14103
intro 14104
intro 14105
gen 14106
gen 14107
mp 13825 13971 14108
intro 14109
mp 13828 13834 14110
intro 14111
mp 13796 1985 14112
intro 14113
gen 14114
mp 13757 13778 14115
intro 14116
dne 14117
intro 14118
intro 14119
intro 14120
gen 14121
gen 14122
gen 14123
gen 14124
mp 582 13746 14125
intro 14126
mp 490 1985 1985
intro 14128
intro 14129
mp 498 1985 14130
intro 14131
dne 14132
mp 490 1985 14133
mp 496 1985 1985
intro 14135
intro 14136
mp 498 1985 14137
intro 14138
dne 14139
+ 542 17
= 14141 13779
imp 14142 89
all 14143
imp 14144 89
= 13044 17
imp 14146 89
all 14147
+ 549 127
+ 10556 142
= 14149 14150
imp 14151 89
all 14152
imp 14153 89
* 8 10519
+ 14155 127
= 14141 14156
spec 14152 8 1985
* 18 10551
+ 14159 142
= 6047 14160
* 5 10519
+ 14162 127
refl 542
law 14164
subst 2693 542 14163 1985 14165
* 17 10551
+ 14167 142
+ 14168 1
= 14169 14160
* 10551 5
= 1 14171
refl 13044
law 14173
subst 14172 13044 17 1985 14174
subst 1501 17 13044 14175 2040
+ 14168 14171
= 14177 1
* 1 3681
* 5 3681
* 5 394
+ 14181 127
+ 14180 14182
+ 5 14183
+ 3919 14184
+ 14179 14185
+ 1 14186
= 1 14160
= 14160 1
+ 14180 14181
+ 5 14190
+ 3919 14191
+ 14179 14192
+ 1 14193
+ 14194 127
* 5 3747
* 17 3747
+ 14197 5621
+ 17 14198
+ 5763 14199
+ 14196 14200
+ 5 14201
+ 14202 142
= 14203 1
+ 14193 127
+ 1 14205
+ 14201 142
+ 5 14207
= 14208 8
= 14207 1
+ 14192 127
+ 14179 14211
+ 14200 142
+ 14196 14213
+ 14196 1
= 14214 14215
= 14213 1
+ 14191 127
+ 3919 14218
+ 14199 142
+ 5763 14220
+ 5763 1
= 14221 14222
= 14220 1
+ 14190 127
+ 5 14225
+ 14198 142
+ 17 14227
= 14228 25
+ 14198 1
+ 5621 1
+ 14197 14231
= 14230 14232
* 542 549
* 127 14234
+ 14235 5
+ 14236 1
+ 14235 8
= 14237 14238
all 14239
spec 23 14180 1985
spec 14240 14181 14241
spec 14233 127 14242
refl 14226
law 14244
subst 14229 14225 14183 14243 14245
+ 14199 1
+ 17 14230
= 14247 14248
spec 9432 14190 9433
spec 14249 127 14250
subst 14224 14226 14184 14246 14251
refl 14219
law 14253
subst 14223 14218 14184 14252 14254
+ 14200 1
+ 5763 14247
= 14256 14257
+ 5765 5
+ 14259 1
+ 5765 8
= 14260 14261
all 14262
spec 23 3919 1985
spec 14263 14191 14264
spec 14258 127 14265
subst 14217 14219 14185 14255 14266
refl 14212
law 14268
subst 14216 14211 14185 14267 14269
+ 14201 1
+ 14196 14256
= 14271 14272
* 17 14234
+ 14274 5
+ 14275 1
+ 14274 8
= 14276 14277
all 14278
spec 23 14179 1985
spec 14279 14192 14280
spec 14273 127 14281
subst 14210 14212 14186 14270 14282
refl 14206
law 14284
subst 14209 14205 14186 14283 14285
+ 14202 1
+ 5 14271
= 14287 14288
spec 23 1 1985
spec 22 14193 14290
spec 14289 127 14291
subst 14204 14206 14187 14286 14292
= 14160 5629
= 14159 1
+ 3681 394
+ 51 14296
* 13 14297
+ 3747 542
+ 51 14299
* 6463 14300
= 14301 1
+ 14179 3919
+ 1 14303
+ 14304 14191
+ 14196 5763
+ 5 14306
+ 14307 14199
= 14308 1
+ 14303 14191
+ 1 14310
+ 14306 14199
+ 5 14312
= 14313 8
+ 14306 1
+ 14196 14222
= 14315 14316
spec 14279 3919 14280
spec 14317 14191 14318
refl 14311
law 14320
subst 14314 14310 14193 14319 14321
+ 14307 1
+ 5 14315
= 14323 14324
spec 22 14303 14290
spec 14325 14191 14326
subst 14309 14311 14194 14322 14327
* 1 14297
* 5 14297
+ 14329 14330
* 5 14300
* 17 14300
+ 14332 14333
= 14334 1
+ 14304 14330
+ 14307 14333
= 14337 14323
= 14333 1
* 5 14296
+ 9113 14340
* 17 14299
+ 3450 14342
= 14343 1
+ 5 14340
+ 17 14342
= 14346 25
+ 3747 1
* 17 14348
+ 14197 70
= 14349 14350
* 127 8
+ 163 268
= 14352 14353
all 14354
spec 74 5 1985
spec 14355 3681 14356
spec 14351 394 14357
refl 14345
law 14359
subst 14347 14340 14190 14358 14360
+ 1 14342
= 14343 14362
refl 14341
law 14364
subst 14363 9113 5 7787 14365
subst 14344 14345 14191 14361 14366
* 17 246
+ 3450 70
= 14368 14369
spec 14355 51 14356
spec 14370 14296 14371
subst 14339 14341 14191 14367 14372
refl 14336
law 14374
subst 14338 14330 14191 14373 14375
+ 1 14333
= 14334 14377
= 14332 1
* 1 14296
+ 52 14380
* 5 14299
+ 9113 14382
= 14383 1
+ 1 14380
+ 5 14382
= 14386 8
* 5 14348
+ 14196 59
= 14388 14389
spec 73 3681 9124
spec 14390 394 14391
refl 14385
law 14393
subst 14387 14380 14303 14392 14394
+ 1 14382
= 14383 14396
refl 14381
law 14398
subst 14397 52 1 9117 14399
subst 14384 14385 14304 14395 14400
spec 9123 14296 9125
subst 14379 14381 14304 14401 14402
refl 14331
law 14404
subst 14378 14329 14304 14403 14405
subst 14335 14336 14305 14376 14406
* 6463 1
+ 59 70
= 14408 14409
spec 80 1 1985
spec 79 5 14411
spec 14410 14297 14412
subst 14302 14331 14305 14407 14413
subst 14302 14305 14194 14328 14414
* 13 10519
* 6463 10551
= 14417 14408
= 10551 1
+ 14296 51
+ 14299 51
= 14421 1
+ 51 394
+ 3681 14423
+ 3747 246
+ 51 14348
= 14425 14426
+ 14234 8
+ 14234 1
+ 5 14429
= 14428 14430
all 14431
spec 34 3681 1985
spec 14432 51 14433
spec 14427 394 14434
+ 394 51
+ 3681 14436
+ 542 51
+ 3747 14438
= 14439 14348
spec 6119 51 6120
refl 14437
law 14442
subst 14440 14436 14423 14441 14443
+ 14299 1
+ 3747 2640
= 14445 14446
+ 14234 5
+ 14448 1
= 14449 14428
all 14450
spec 23 3681 1985
spec 14451 394 14452
spec 14447 51 14453
subst 14422 14437 14424 14444 14454
subst 14422 14424 14297 14435 14455
s 14296
= 1 14421
+ 14296 0
s 14459
+ 14299 0
s 14461
= 14462 208
add0 14296
law 14464
refl 14460
law 14466
subst 14463 14459 14296 14465 14467
addS 14296 0
law 14469
subst 14422 14460 14457 14468 14470
refl 14420
law 14472
subst 14458 14420 14457 14471 14473
= 10551 208
= 10550 1
* 8791 394
* 14423 542
= 14478 1
+ 394 3681
spec 6119 3681 6120
+ 1014 3681
+ 847 3747
+ 1 3747
= 14483 14484
spec 56 394 1985
refl 14482
law 14487
subst 14485 1014 394 14486 14488
* 14423 1
+ 55 1588
= 14490 14491
spec 8817 142 8818
spec 14492 394 14493
subst 14479 14482 14480 14489 14494
subst 14479 14480 14296 14481 14495
= 10550 5648
= 593 1
spec 5755 51 5756
= 1 14436
= 14436 1
+ 394 0
s 14502
= 14503 208
add0 142
law 14505
refl 8831
law 14507
subst 14504 8830 142 14506 14508
addS 142 0
law 14510
subst 14501 8831 591 14509 14511
refl 8826
law 14513
subst 14500 8826 591 14512 14514
subst 14498 8826 8791 14499 14515
refl 10518
law 14517
subst 14497 591 8791 14516 14518
subst 14476 14477 14296 14496 14519
refl 10519
law 14521
subst 14475 10518 14296 14520 14522
subst 14419 14457 14420 14474 14523
subst 14419 14420 14297 14456 14524
refl 14416
law 14526
subst 14418 10519 14297 14525 14527
= 14159 10556
refl 14155
law 14530
subst 14529 8 13 6485 14531
subst 14295 14416 14298 14528 14532
subst 14295 14298 14194 14415 14533
refl 14156
law 14535
subst 14294 14155 14194 14534 14536
subst 14189 14195 14187 14293 14537
subst 14188 14156 14187 14538 14536
+ 14184 14304
+ 5621 142
+ 14197 14541
+ 17 14542
+ 14543 14307
= 14544 1
+ 3919 14183
+ 14179 14546
+ 1 14547
+ 5 14548
+ 5763 14542
+ 14196 14550
+ 5 14551
+ 17 14552
= 14553 1
+ 5 14547
+ 1 14555
+ 17 14551
+ 5 14557
= 14558 8
= 14557 1
+ 5 14546
+ 14179 14561
+ 17 14550
+ 14196 14563
= 14564 14215
+ 17 14222
+ 5763 25
= 14566 14567
spec 9416 3919 9417
spec 14568 14183 14569
refl 14562
law 14571
subst 14565 14561 14185 14570 14572
+ 17 14215
+ 14196 25
= 14574 14575
spec 9416 14179 9417
spec 14576 14546 14577
subst 14560 14562 14186 14573 14578
refl 14556
law 14580
subst 14559 14555 14186 14579 14581
spec 9416 1 9417
spec 32 14547 14583
subst 14554 14556 14187 14582 14584
+ 14183 14304
+ 5 14586
+ 14542 14307
+ 17 14588
= 14589 25
= 14588 1
+ 3919 14182
+ 14179 14592
+ 1 14593
+ 14180 14594
+ 5763 14541
+ 14196 14596
+ 5 14597
+ 14197 14598
= 14599 1
+ 14180 14593
+ 1 14601
+ 14197 14597
+ 5 14603
= 14604 8
= 14603 1
+ 14180 14592
+ 14179 14607
+ 14197 14596
+ 14196 14609
= 14610 14215
+ 14197 14222
+ 14197 1
+ 5763 14613
= 14612 14614
+ 14235 1
+ 5 14616
= 14238 14617
all 14618
spec 34 14180 1985
spec 14619 3919 14620
spec 14615 14182 14621
refl 14608
law 14623
subst 14611 14607 14546 14622 14624
+ 14197 14215
+ 14196 14613
= 14626 14627
spec 14619 14179 14620
spec 14628 14592 14629
subst 14606 14608 14547 14625 14630
refl 14602
law 14632
subst 14605 14601 14547 14631 14633
+ 14197 8
+ 5 14613
= 14635 14636
spec 14619 1 14620
spec 14637 14593 14638
subst 14600 14602 14548 14634 14639
+ 14182 14304
+ 14180 14641
+ 14541 14307
+ 14197 14643
= 14644 14613
= 14643 1
+ 3919 127
+ 14179 14647
+ 1 14648
+ 14181 14649
+ 5763 142
+ 14196 14651
+ 5 14652
+ 5621 14653
= 14654 1
+ 14181 14648
+ 1 14656
+ 5621 14652
+ 5 14658
= 14659 8
= 14658 1
+ 14181 14647
+ 14179 14662
+ 5621 14651
+ 14196 14664
= 14665 14215
+ 5621 14222
+ 5763 14231
= 14667 14668
+ 5691 8
+ 5691 1
+ 5 14671
= 14670 14672
all 14673
spec 34 14181 1985
spec 14674 3919 14675
spec 14669 127 14676
refl 14663
law 14678
subst 14666 14662 14592 14677 14679
+ 5621 14215
+ 14196 14231
= 14681 14682
spec 14674 14179 14675
spec 14683 14647 14684
subst 14661 14663 14593 14680 14685
refl 14657
law 14687
subst 14660 14656 14593 14686 14688
+ 5621 8
+ 5 14231
= 14690 14691
spec 14674 1 14675
spec 14692 14648 14693
subst 14655 14657 14594 14689 14694
+ 127 14304
+ 14181 14696
+ 142 14307
+ 5621 14698
= 14699 14231
= 14698 1
+ 127 14303
+ 1 14702
+ 142 14306
+ 5 14704
= 14705 8
= 14704 1
+ 127 3919
+ 14179 14708
+ 142 5763
+ 14196 14710
= 14711 14215
spec 5630 3919 5631
refl 14709
law 14714
subst 14712 14708 14647 14713 14715
+ 142 14215
+ 14196 143
= 14717 14718
+ 394 8
+ 5 2625
= 14720 14721
all 14722
spec 34 127 1985
spec 14723 14179 14724
spec 14719 3919 14725
subst 14707 14709 14648 14716 14726
refl 14703
law 14728
subst 14706 14702 14648 14727 14729
+ 142 8
+ 5 143
= 14731 14732
spec 14723 1 14724
spec 14733 14303 14734
subst 14701 14703 14649 14730 14735
refl 14697
law 14737
subst 14700 14696 14649 14736 14738
+ 14541 1
+ 5621 143
= 14740 14741
+ 5691 5
+ 14743 1
= 14744 14670
all 14745
spec 23 14181 1985
spec 14746 127 14747
spec 14742 14304 14748
subst 14646 14697 14650 14739 14749
subst 14646 14650 14594 14695 14750
refl 14642
law 14752
subst 14645 14641 14594 14751 14753
+ 14542 1
+ 14197 14740
= 14755 14756
spec 14240 14182 14241
spec 14757 14304 14758
subst 14591 14642 14595 14754 14759
subst 14591 14595 14548 14640 14760
refl 14587
law 14762
subst 14590 14586 14548 14761 14763
+ 14543 1
+ 17 14755
= 14765 14766
spec 9432 14183 9433
spec 14767 14304 14768
subst 14545 14587 14549 14764 14769
subst 14545 14549 14187 14585 14770
+ 14184 13044
+ 14543 14171
= 14773 14765
= 14171 1
* 14297 1
* 14300 5
= 14777 1
* 14296 1
+ 55 14779
* 14299 5
+ 8445 14781
= 14782 1
+ 1 14779
+ 5 14781
= 14785 8
= 14781 1
+ 3968 1588
* 3747 5
+ 14789 3761
= 14790 1
+ 14179 1588
+ 14196 3761
= 14793 14215
= 2535 5648
spec 66 394 1985
spec 14795 1 14796
refl 14792
law 14798
subst 14794 1588 3919 14797 14799
= 14790 6784
= 14789 1
* 142 3919
* 394 5763
= 14804 1
* 2062 394
* 14181 1
* 5 1588
= 14807 14808
spec 85 142 4037
spec 14809 394 14810
* 1620 394
* 1586 542
= 14813 5648
spec 3920 1 3921
refl 14812
law 14816
subst 14814 1620 2062 14815 14817
= 1 14813
spec 9673 1 9674
spec 3953 394 14820
subst 14819 14812 14803 14821 14817
subst 14805 14812 14806 14818 14822
subst 14805 14806 14179 14811 14823
* 394 3761
= 14825 1588
refl 3969
law 14827
subst 14826 1588 3919 14797 14828
* 3747 1
* 394 2535
= 14830 14831
spec 9673 394 9674
spec 14832 1 14833
subst 14802 3969 14803 14829 14834
subst 14802 14803 14179 14824 14835
refl 14788
law 14837
subst 14801 3968 14179 14836 14838
subst 14791 14792 14303 14800 14839
* 14299 1
+ 14830 2535
= 14841 14842
* 14448 1
* 14234 1
+ 14845 59
= 14844 14846
all 14847
spec 80 3681 1985
spec 14848 394 14849
spec 14843 1 14850
subst 14787 14788 14303 14840 14851
refl 14784
law 14853
subst 14786 14779 14303 14852 14854
+ 1 14781
= 14782 14856
refl 14780
law 14858
subst 14857 55 1 8501 14859
subst 14783 14784 14304 14855 14860
* 14300 1
+ 55 14841
= 14862 14863
spec 8817 14296 8818
spec 14864 1 14865
subst 14778 14780 14304 14861 14866
= 14171 64
subst 14868 10519 14297 14525 14174
subst 14775 14776 14304 14867 14869
refl 14772
law 14871
subst 14774 13044 14304 14870 14872
+ 1 14171
= 14177 14874
= 14168 1
= 14168 5629
= 14167 1
= 14167 70
refl 14162
law 14880
subst 14879 10519 14297 14525 14881
subst 14878 14330 14191 14373 14882
refl 14163
law 14884
subst 14877 14162 14191 14883 14885
subst 14876 14218 14184 14252 14886
+ 14163 13044
refl 14888
law 14889
subst 14875 14163 14184 14887 14890
subst 14178 14772 14540 14873 14891
subst 14178 14540 14187 14771 14892
subst 14178 14187 14156 14539 14893
subst 14170 13044 17 14176 14894
subst 14161 14163 542 14166 14895
mp 14157 14158 14896
intro 14897
mp 14154 1985 14898
intro 14899
gen 14900
mp 14148 1985 14901
intro 14902
dne 14903
mp 14145 1985 14904
intro 14905
gen 14906
mp 495 14140 14907
intro 14908
dne 14909
mp 509 14134 14910
intro 14911
intro 14912
intro 14913
gen 14914
gen 14915
gen 14916
gen 14917
gen 14918
mp 519 14127 14919
intro 14920
* 696 752
+ 127 14922
= 14923 1
* 1 2060
* 17 7804
* 1 14926
+ 17 929
+ 5 14928
+ 14927 14929
+ 4021 14930
+ 14925 14931
+ 64 14932
* 5 752
+ 14934 127
* 14935 591
+ 14936 17
= 1 14937
= 14937 1
+ 14927 14928
+ 4021 14940
+ 14925 14941
+ 64 14942
+ 14943 5
* 5 945
* 127 7852
* 5 14946
+ 127 2058
+ 14947 14948
+ 3924 14949
+ 14945 14950
+ 1069 14951
+ 14952 17
= 14953 1
+ 14942 5
+ 64 14955
+ 14951 17
+ 1069 14957
+ 1069 1
= 14958 14959
= 14957 1
+ 14941 5
+ 14925 14962
+ 14950 17
+ 14945 14964
+ 14945 1
= 14965 14966
= 14964 1
+ 14940 5
+ 4021 14969
+ 14949 17
+ 3924 14971
+ 3924 1
= 14972 14973
= 14971 1
+ 14928 5
+ 14927 14976
+ 14948 17
+ 14947 14978
+ 14947 1
= 14979 14980
= 14978 1
+ 5 929
+ 17 14983
+ 127 25
+ 17 128
= 14985 14986
all 14733
spec 34 17 1985
spec 14988 5 14989
spec 14987 929 14990
+ 929 5
+ 17 14992
+ 2058 17
+ 127 14994
= 14995 128
+ 2058 1
+ 1 2058
= 14997 14998
spec 15 929 1985
spec 14999 5 15000
refl 14993
law 15002
subst 14996 14992 14983 15001 15003
+ 14948 1
+ 127 14997
= 15005 15006
= 6524 14731
all 15008
spec 23 17 1985
spec 15009 929 15010
spec 15007 5 15011
subst 14982 14993 14984 15004 15012
subst 14982 14984 14929 14991 15013
refl 14977
law 15015
subst 14981 14976 14929 15014 15016
+ 14949 1
+ 14947 15005
= 15018 15019
* 142 7953
* 17 15021
+ 15022 5
+ 15023 1
+ 15022 8
= 15024 15025
all 15026
spec 23 14927 1985
spec 15027 14928 15028
spec 15020 5 15029
subst 14975 14977 14930 15017 15030
refl 14970
law 15032
subst 14974 14969 14930 15031 15033
+ 14950 1
+ 3924 15018
= 15035 15036
* 17 3681
+ 15038 5
+ 15039 1
+ 15038 8
= 15040 15041
all 15042
spec 23 4021 1985
spec 15043 14940 15044
spec 15037 5 15045
subst 14968 14970 14931 15034 15046
refl 14963
law 15048
subst 14967 14962 14931 15047 15049
+ 14951 1
+ 14945 15035
= 15051 15052
* 17 3597
+ 15054 5
+ 15055 1
+ 15054 8
= 15056 15057
all 15058
spec 23 14925 1985
spec 15059 14941 15060
spec 15053 5 15061
subst 14961 14963 14932 15050 15062
refl 14956
law 15064
subst 14960 14955 14932 15063 15065
+ 14952 1
+ 1069 15051
= 15067 15068
+ 14992 1
+ 929 8
= 15070 15071
all 15072
spec 23 64 1985
spec 15073 14942 15074
spec 15069 5 15075
subst 14954 14956 14933 15066 15076
= 14937 42
= 14936 1
+ 4021 17
+ 64 15080
* 15081 8789
+ 3924 127
+ 1069 15083
* 15084 8791
= 15085 1
+ 64 14925
+ 15087 14941
+ 1069 14945
+ 15089 1
+ 1069 14966
= 15090 15091
spec 15073 14925 15074
spec 15092 14941 15093
* 64 8789
* 15080 8789
+ 15095 15096
* 1069 8791
* 15083 8791
+ 15098 15099
= 15100 1
+ 15087 15096
+ 15089 15099
= 15103 15090
= 15099 1
+ 4021 14927
+ 15106 14928
+ 3924 14947
+ 15108 1
+ 3924 14980
= 15109 15110
spec 15043 14927 15044
spec 15111 14928 15112
* 4021 8789
* 17 8789
+ 15114 15115
* 3924 8791
* 127 8791
+ 15117 15118
= 15119 1
+ 15106 15115
+ 15108 15118
= 15122 15109
= 15118 1
+ 3450 929
* 127 51
+ 15126 2058
= 15127 14998
refl 15125
law 15129
subst 15128 3450 17 3451 15130
* 127 246
+ 15126 268
= 15132 15133
* 142 8
+ 761 1620
= 15135 15136
all 15137
spec 74 17 1985
spec 15138 51 15139
spec 15134 127 15140
subst 15124 15125 14928 15131 15141
refl 15121
law 15143
subst 15123 15115 14928 15142 15144
+ 1 15118
= 15119 15146
= 15117 1
* 4021 51
* 4021 127
+ 15149 15150
* 3924 51
* 3924 142
+ 15152 15153
= 15154 1
+ 4021 15150
+ 3924 15153
= 15157 14973
= 15153 1
* 929 127
* 1 15160
* 2058 142
* 5 15162
= 15163 59
spec 4089 127 4090
refl 15161
law 15166
subst 15164 15160 14926 15165 15167
* 3924 1
* 5 4087
= 15169 15170
spec 85 929 4037
spec 15171 127 15172
subst 15159 15161 14927 15168 15173
refl 15156
law 15175
subst 15158 15150 14927 15174 15176
+ 1 15153
= 15154 15178
spec 53 4021 1985
refl 15151
law 15181
subst 15179 15149 4021 15180 15182
subst 15155 15156 15106 15177 15183
* 3924 246
+ 15152 15169
= 15185 15186
* 15038 8
* 15038 5
* 15038 1
+ 15189 15190
= 15188 15191
all 15192
spec 74 4021 1985
spec 15193 51 15194
spec 15187 127 15195
subst 15148 15151 15106 15184 15196
refl 15116
law 15198
subst 15147 15114 15106 15197 15199
subst 15120 15121 15107 15145 15200
* 15083 1
+ 15169 268
= 15202 15203
* 15039 1
+ 15190 59
= 15205 15206
all 15207
spec 80 4021 1985
spec 15208 17 15209
spec 15204 8789 15210
subst 15105 15116 15107 15201 15211
subst 15105 15107 14941 15113 15212
refl 15102
law 15214
subst 15104 15096 14941 15213 15215
+ 1 15099
= 15100 15217
= 15098 1
* 64 51
* 64 127
+ 15220 15221
* 1069 51
* 1069 142
+ 15223 15224
= 15225 1
+ 64 15221
+ 1069 15224
= 15228 14959
* 1069 1
* 5 70
= 15230 15231
spec 85 5 4037
spec 15232 127 15233
refl 15227
law 15235
subst 15229 15221 14925 15234 15236
+ 1 15224
= 15225 15238
spec 53 64 1985
refl 15222
law 15241
subst 15239 15220 64 15240 15242
subst 15226 15227 15087 15237 15243
* 1069 246
+ 15223 15230
= 15245 15246
* 929 8
* 929 5
+ 15249 4059
= 15248 15250
all 15251
spec 74 64 1985
spec 15252 51 15253
spec 15247 127 15254
subst 15219 15222 15087 15244 15255
refl 15097
law 15257
subst 15218 15095 15087 15256 15258
subst 15101 15102 15088 15216 15259
* 15084 1
+ 15230 15202
= 15261 15262
* 14992 1
+ 4059 59
= 15264 15265
all 15266
spec 80 64 1985
spec 15267 15080 15268
spec 15263 8789 15269
subst 15086 15097 15088 15260 15270
subst 15086 15088 14943 15094 15271
* 15081 313
* 15084 591
= 15274 15261
refl 15273
law 15276
subst 15275 313 8789 8842 15277
* 1 591
= 14936 15279
= 14935 1
+ 64 4021
+ 15282 17
+ 1069 3924
+ 15284 1
+ 1069 14973
= 15285 15286
spec 15073 4021 15074
spec 15287 17 15288
= 14935 6047
= 14934 1
* 1 14983
* 5 25
+ 1069 59
= 15293 15294
spec 73 5 9124
spec 15295 929 15296
= 14934 59
= 752 1
= 752 42
refl 475
law 15301
subst 15300 378 929 2068 15302
subst 15299 14992 14983 15001 15303
refl 478
law 15305
subst 15298 475 14983 15304 15306
subst 15291 15292 15282 15297 15307
refl 479
law 15309
subst 15290 478 15282 15308 15310
subst 15281 15283 15081 15289 15311
refl 480
law 15313
subst 15280 479 15081 15312 15314
subst 15079 15273 15082 15278 15315
subst 15079 15082 14943 15272 15316
refl 481
law 15318
subst 15078 480 14943 15317 15319
subst 14939 14944 14933 15077 15320
subst 14938 481 14933 15321 15319
+ 14927 14983
+ 4021 15323
+ 14925 15324
+ 64 15325
+ 17 15326
+ 17 2058
+ 14947 15328
+ 3924 15329
+ 14945 15330
+ 1069 15331
+ 127 15332
= 15333 1
+ 17 15325
+ 64 15335
+ 127 15331
+ 1069 15337
= 15338 14959
= 15337 1
+ 17 15324
+ 14925 15341
+ 127 15330
+ 14945 15343
= 15344 14966
= 15343 1
+ 17 15323
+ 4021 15347
+ 127 15329
+ 3924 15349
= 15350 14973
= 15349 1
+ 14927 14984
+ 127 15328
+ 14947 15354
= 15355 14980
refl 15353
law 15357
subst 15356 14984 14929 14991 15358
+ 127 14980
+ 14947 128
= 15360 15361
spec 14988 14927 14989
spec 15362 14983 15363
subst 15352 15353 14930 15359 15364
refl 15348
law 15366
subst 15351 15347 14930 15365 15367
+ 127 14973
+ 3924 128
= 15369 15370
spec 14988 4021 14989
spec 15371 15323 15372
subst 15346 15348 14931 15368 15373
refl 15342
law 15375
subst 15345 15341 14931 15374 15376
+ 127 14966
+ 14945 128
= 15378 15379
spec 14988 14925 14989
spec 15380 15324 15381
subst 15340 15342 14932 15377 15382
refl 15336
law 15384
subst 15339 15335 14932 15383 15385
+ 127 14959
+ 1069 128
= 15387 15388
spec 14988 64 14989
spec 15389 15325 15390
subst 15334 15336 14933 15386 15391
= 14923 128
= 14922 1
+ 1 3415
+ 51 15395
* 15396 14983
+ 5 3639
+ 51 15398
* 15399 15328
= 15400 1
+ 14925 15106
+ 64 15402
+ 14983 15403
+ 14945 15108
+ 1069 15405
+ 15328 15406
= 15407 1
+ 14927 929
+ 4021 15409
+ 14925 15410
+ 64 15411
+ 5 15412
+ 14947 2058
+ 3924 15414
+ 14945 15415
+ 1069 15416
+ 17 15417
= 15418 1
+ 5 15411
+ 64 15420
+ 17 15416
+ 1069 15422
= 15423 14959
= 15422 1
+ 5 15410
+ 14925 15426
+ 17 15415
+ 14945 15428
= 15429 14966
= 15428 1
+ 5 15409
+ 4021 15432
+ 17 15414
+ 3924 15434
= 15435 14973
+ 17 14980
+ 14947 25
= 15437 15438
spec 9416 14927 9417
spec 15439 929 15440
refl 15433
law 15442
subst 15436 15432 15323 15441 15443
+ 17 14973
+ 3924 25
= 15445 15446
spec 9416 4021 9417
spec 15447 15409 15448
subst 15431 15433 15324 15444 15449
refl 15427
law 15451
subst 15430 15426 15324 15450 15452
+ 17 14966
+ 14945 25
= 15454 15455
spec 9416 14925 9417
spec 15456 15410 15457
subst 15425 15427 15325 15453 15458
refl 15421
law 15460
subst 15424 15420 15325 15459 15461
+ 17 14959
+ 1069 25
= 15463 15464
spec 9416 64 9417
spec 15465 15411 15466
subst 15419 15421 15326 15462 15467
+ 929 15403
+ 5 15469
+ 2058 15406
+ 17 15471
= 15472 25
= 15471 1
+ 929 15402
+ 64 15475
+ 2058 15405
+ 1069 15477
= 15478 14959
= 15477 1
+ 929 15106
+ 14925 15481
+ 2058 15108
+ 14945 15483
= 15484 14966
= 15483 1
+ 929 14927
+ 4021 15487
+ 2058 14947
+ 3924 15489
= 15490 14973
spec 14999 14927 15000
refl 15488
law 15493
subst 15491 15487 15409 15492 15494
+ 2058 14973
+ 3924 14997
= 15496 15497
+ 3681 8
+ 3681 1
+ 5 15500
= 15499 15501
all 15502
spec 34 929 1985
spec 15503 4021 15504
spec 15498 14927 15505
subst 15486 15488 15410 15495 15506
refl 15482
law 15508
subst 15485 15481 15410 15507 15509
+ 2058 14966
+ 14945 14997
= 15511 15512
spec 15503 14925 15504
spec 15513 15106 15514
subst 15480 15482 15411 15510 15515
refl 15476
law 15517
subst 15479 15475 15411 15516 15518
+ 2058 14959
+ 1069 14997
= 15520 15521
spec 15503 64 15504
spec 15522 15402 15523
subst 15474 15476 15412 15519 15524
refl 15470
law 15526
subst 15473 15469 15412 15525 15527
+ 15328 1
+ 17 14997
= 15529 15530
spec 9432 929 9433
spec 15531 15403 15532
subst 15408 15470 15413 15528 15533
subst 15408 15413 15326 15468 15534
* 51 14983
* 15395 14983
+ 15536 15537
* 51 15328
* 15398 15328
+ 15539 15540
= 15541 1
+ 14983 15537
+ 15328 15540
= 15544 15529
= 15540 1
+ 14925 14927
+ 15282 15547
+ 14945 14947
+ 15284 15549
= 15550 1
+ 4021 15547
+ 64 15552
+ 3924 15549
+ 1069 15554
= 15555 14959
+ 3924 14966
+ 14945 14973
= 15557 15558
+ 15038 1
+ 5 15560
= 15041 15561
all 15562
spec 34 4021 1985
spec 15563 14925 15564
spec 15559 14927 15565
refl 15553
law 15567
subst 15556 15552 15402 15566 15568
spec 15287 15547 15288
subst 15551 15553 15403 15569 15570
* 3415 14983
+ 15292 15572
* 5 15328
* 3639 15328
+ 15574 15575
= 15576 1
+ 15282 15572
+ 15284 15575
= 15579 15285
= 15575 1
* 3415 5
* 3415 929
+ 15582 15583
* 3639 17
* 3639 2058
+ 15585 15586
= 15587 1
+ 14925 15583
+ 14945 15586
= 15590 14966
= 15586 1
* 127 929
* 1 15593
* 142 2058
* 5 15595
= 15596 59
= 15595 1
* 378 127
* 751 142
= 15600 2062
refl 15599
law 15602
subst 15601 378 929 2068 15603
= 1 15600
* 142 268
= 4008 15606
spec 3954 17 3955
spec 15607 127 15608
subst 15605 15599 15593 15609 15603
subst 15598 15599 15160 15604 15610
subst 15598 15160 14926 15165 15611
refl 15594
law 15613
subst 15597 15593 14926 15612 15614
spec 4036 929 4038
subst 15592 15594 14927 15615 15616
refl 15589
law 15618
subst 15591 15583 14927 15617 15619
+ 1 15586
= 15587 15621
= 15585 1
* 1 163
* 5 161
= 15625 59
refl 15624
law 15627
subst 15626 163 2060 2065 15628
spec 4036 5 4038
subst 15623 15624 14925 15629 15630
refl 15584
law 15632
subst 15622 15582 14925 15631 15633
subst 15588 15589 15547 15620 15634
* 3639 25
+ 15585 4034
= 15636 15637
* 1787 8
* 1787 5
* 1787 1
+ 15640 15641
= 15639 15642
all 15643
spec 74 3415 1985
spec 15644 5 15645
spec 15638 929 15646
subst 15581 15584 15547 15635 15647
refl 15578
law 15649
subst 15580 15572 15547 15648 15650
+ 1 15575
= 15576 15652
refl 15573
law 15654
subst 15653 15292 15282 15297 15655
subst 15577 15578 15548 15651 15656
* 15398 1
+ 59 4034
= 15658 15659
spec 79 3415 14411
spec 15660 14983 15661
subst 15546 15573 15548 15657 15662
subst 15546 15548 15403 15571 15663
refl 15543
law 15665
subst 15545 15537 15403 15664 15666
+ 1 15540
= 15541 15668
= 15539 1
* 51 929
+ 8445 15671
* 51 2058
+ 8456 15673
= 15674 1
+ 5 15671
+ 17 15673
= 15677 25
spec 56 929 1985
refl 15676
law 15680
subst 15678 15671 929 15679 15681
+ 1 15673
= 15674 15683
refl 15672
law 15685
subst 15684 8445 5 8805 15686
subst 15675 15676 14983 15682 15687
* 51 25
+ 8456 55
= 15689 15690
spec 9154 5 9155
spec 15691 929 15692
subst 15670 15672 14983 15688 15693
refl 15538
law 15695
subst 15669 15536 14983 15694 15696
subst 15542 15543 15404 15667 15697
* 15399 1
+ 55 15658
= 15699 15700
spec 8817 15395 8818
spec 15701 14983 15702
subst 15401 15538 15404 15698 15703
subst 15401 15404 15326 15535 15704
* 15396 475
* 15399 752
= 15707 15699
refl 15706
law 15709
subst 15708 475 14983 15304 15710
* 1 752
= 14922 15712
= 696 1
+ 15395 51
+ 15398 51
= 15716 1
+ 51 3415
+ 1 15718
+ 5 246
= 15720 9095
spec 34 1 1985
spec 33 51 15722
spec 15721 3415 15723
+ 3415 51
+ 1 15725
+ 3639 51
+ 5 15727
= 15728 8
+ 3639 1
+ 1 3639
= 15730 15731
spec 15 3415 1985
spec 15732 51 15733
refl 15726
law 15735
subst 15729 15725 15718 15734 15736
+ 15398 1
+ 5 15730
= 15738 15739
spec 22 3415 14290
spec 15740 51 15741
subst 15717 15726 15719 15737 15742
subst 15717 15719 15396 15724 15743
s 15395
= 1 15716
+ 15395 0
s 15747
+ 15398 0
s 15749
= 15750 208
add0 15395
law 15752
refl 15748
law 15754
subst 15751 15747 15395 15753 15755
addS 15395 0
law 15757
subst 15717 15748 15745 15756 15758
refl 15715
law 15760
subst 15746 15715 15745 15759 15761
= 696 208
= 598 1
* 8789 1
* 8791 5
= 15766 1
+ 55 268
+ 8445 761
= 15769 1
+ 1 268
+ 5 761
= 15772 8
refl 15771
law 15774
subst 15773 268 3415 4043 15775
+ 1 761
= 15769 15777
refl 15768
law 15779
subst 15778 55 1 8501 15780
subst 15770 15771 15395 15776 15781
spec 8812 1 8819
subst 15767 15768 15395 15782 15783
= 598 64
refl 318
law 15786
subst 15785 313 8789 8842 15787
subst 15764 15765 15395 15784 15788
refl 474
law 15790
subst 15763 318 15395 15789 15791
subst 15714 15745 15715 15762 15792
subst 15714 15715 15396 15744 15793
refl 476
law 15795
subst 15713 474 15396 15794 15796
subst 15394 15706 15397 15711 15797
subst 15394 15397 15326 15705 15798
refl 477
law 15800
subst 15393 476 15326 15799 15801
subst 14924 15327 14933 15392 15802
subst 14924 14933 481 15322 15803
gen 15804
gen 15805
gen 15806
gen 15807
mp 486 14921 15808
intro 15809
imp 453 13753
all 15811
imp 15812 89
all 15813
imp 15814 89
imp 219 15815
all 15816
spec 15816 1 1985
mp 107 15818 8557
intro 15819
imp 317 13753
all 15821
imp 15822 89
all 15823
imp 15824 89
imp 409 15825
imp 15816 15826
all 15827
imp 2232 464
all 15829
imp 15830 89
all 15831
imp 15832 89
imp 112 15833
ind 15816
s 11826
* 15836 1
* 333 0
s 15838
= 15837 15839
imp 15840 89
all 15841
imp 15842 89
imp 2232 15843
all 15844
spec 15831 0 1985
imp 112 201
imp 9810 15847
spec 3084 0 3085
spec 15848 1 15849
mp 2232 15850 1985
mp 112 15851 5086
mp 195 9703 15852
intro 15853
dne 15854
intro 15855
gen 15856
mp 15845 15846 15857
intro 15858
intro 15859
mp 15834 15835 15860
spec 13003 5 13004
mp 117 15862 13006
mp 409 15863 1985
mp 219 1985 15864
* 10551 17
s 15866
= 13761 15867
imp 15868 89
all 15869
imp 15870 89
imp 2435 15871
all 15872
imp 15873 89
all 15874
imp 15875 89
* 414 5
= 15877 13940
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
* 544 5
= 15884 13951
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 786 15891
imp 7972 15892
imp 12627 15893
imp 4283 15894
imp 11821 2677
imp 259 15896
all 15897
* 715 5
s 13983
= 15899 15900
imp 15901 89
all 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
imp 409 15907
imp 4216 15908
imp 15898 15909
imp 4312 15910
all 15911
imp 393 2692
imp 259 15913
all 15914
* 2089 5
* 1043 1
s 15917
= 15916 15918
imp 15919 89
all 15920
imp 15921 89
imp 15922 89
all 15923
imp 15924 89
imp 409 15925
imp 405 15926
imp 15915 15927
imp 4350 15928
all 15929
all 15930
spec 430 127 1985
spec 15931 17 15932
spec 15912 17 15933
spec 15895 5 15934
mp 389 15935 1985
mp 401 15936 1985
mp 2175 15937 2177
mp 4636 15938 1985
* 14069 17
s 15940
= 14095 15941
imp 15942 89
all 15943
imp 15944 89
imp 2511 15945
all 15946
imp 15947 89
all 15948
imp 15949 89
* 2439 1
* 12892 17
s 15952
= 15951 15953
imp 15954 89
all 15955
imp 15956 89
imp 3065 15957
all 15958
imp 15959 89
all 15960
imp 15961 89
* 142 15941
+ 15963 17
* 14069 15964
s 15965
= 14095 15966
imp 15967 89
all 15968
imp 15969 89
imp 2511 15970
all 15971
* 17 13940
+ 15973 1
spec 15960 15974 1985
* 2089 1
= 15976 5
imp 15977 89
all 15978
imp 15979 89
s 14171
* 13810 15981
* 127 15981
+ 15983 5
* 10551 15984
s 15985
= 1 15966
* 14069 1
s 15988
* 142 15989
+ 15990 1
* 14069 15991
s 15992
* 14071 15989
= 15993 15994
* 12892 1
s 15996
* 5 15997
+ 15998 1
* 12892 15999
s 16000
* 12892 5
s 16002
* 16003 15997
= 16001 16004
all 16005
spec 441 10551 1985
spec 16006 127 16007
spec 15995 5 16008
refl 15986
law 16010
subst 15987 15986 15982 16009 16011
imp 3290 89
* 14071 15941
= 14095 16014
imp 16015 89
all 16016
imp 16017 89
* 12892 394
s 16019
= 15976 16020
imp 16021 89
all 16022
imp 16023 89
* 16020 5
= 15976 16025
imp 16026 89
all 16027
imp 16028 89
imp 16024 16029
= 14028 17
imp 16031 89
all 16032
imp 16033 89
= 14028 69
imp 16035 89
all 16036
imp 16037 89
imp 16034 16038
all 16039
* 208 542
s 16041
spec 279 16042 1985
spec 16040 13810 16043
spec 16030 15981 16044
= 15951 16020
imp 16046 89
all 16047
imp 16048 89
imp 2587 16049
spec 16050 1 1985
spec 224 142 8199
spec 281 142 4226
mp 2511 16053 1985
mp 12089 16052 16054
mp 16013 16055 1985
mp 760 16051 16056
mp 14099 16045 16057
mp 16018 1985 16058
intro 16059
* 12892 127
s 16061
* 16020 16062
= 15951 16063
imp 16064 89
all 16065
imp 16066 89
subst 1205 1 142 1985 5154
* 2436 720
s 16069
* 16070 1
= 16071 5
imp 16072 89
all 16073
imp 16074 89
* 15981 13810
= 1 16014
* 14071 1
* 1 14071
= 16078 16079
spec 66 13810 1985
spec 16080 15981 16081
refl 15982
law 16083
subst 16077 15982 16076 16082 16084
* 593 549
s 16086
* 16087 1
= 16088 15941
imp 16089 89
all 16090
imp 16091 89
= 16071 16062
imp 16093 89
all 16094
imp 16095 89
* 16062 5
= 16071 16097
imp 16098 89
all 16099
imp 16100 89
imp 16096 16101
* 2512 896
s 16103
* 16104 1
= 16105 17
imp 16106 89
all 16107
imp 16108 89
= 16105 69
imp 16110 89
all 16111
imp 16112 89
imp 16109 16113
all 16114
* 591 542
s 16116
spec 279 16117 1985
spec 16115 15981 16118
spec 16102 13810 16119
* 16117 17
= 16121 15981
spec 16090 17 1985
mp 16122 16123 1985
intro 16124
mp 16092 16120 16125
subst 16075 16076 15982 16085 16126
subst 16067 142 1 16068 16127
mp 16018 1985 16128
intro 16129
mp 16013 16060 16130
intro 16131
dne 16132
subst 15980 15982 15986 16012 16133
intro 16134
gen 16135
mp 15972 15975 16136
intro 16137
mp 15962 1985 16138
intro 16139
gen 16140
mp 15880 1985 16141
intro 16142
dne 16143
mp 15950 1985 16144
intro 16145
gen 16146
mp 15883 15939 16147
intro 16148
dne 16149
mp 15876 1985 16150
intro 16151
gen 16152
mp 15814 15865 16153
intro 16154
dne 16155
intro 16156
intro 16157
gen 16158
mp 15828 15861 16159
mp 15817 15820 16160
intro 16161
intro 16162
gen 16163
gen 16164
mp 473 15810 16165
intro 16166
* 17 8610
+ 16168 5
* 127 16169
s 16170
= 16171 1
* 5 1361
* 1 16173
+ 3328 1069
+ 16174 16175
+ 51 16176
s 378
* 16178 8610
= 1 16179
= 16179 1
+ 51 1069
+ 51 3328
* 16182 16183
+ 51 929
* 16185 8644
= 16186 1
+ 16174 1069
+ 16183 16188
* 5 14926
+ 16190 929
+ 8644 16191
= 16192 1
+ 3328 16188
+ 51 16194
+ 2060 16191
+ 51 16196
= 16197 246
+ 16190 1
+ 2060 16199
+ 2060 1
+ 16190 16201
= 16200 16202
+ 945 8
+ 5 8648
= 16204 16205
all 16206
spec 34 3328 1985
spec 16207 16174 16208
spec 16203 1069 16209
refl 16195
law 16211
subst 16198 16194 16176 16210 16212
+ 8644 1
+ 51 16201
= 16214 16215
spec 9097 3328 9098
spec 16216 16188 16217
subst 16193 16195 16177 16213 16218
* 51 16183
* 1069 16183
+ 16220 16221
* 51 8644
* 929 8644
+ 16223 16224
= 16225 1
+ 16183 16221
+ 8644 16224
= 16228 16214
= 16224 1
+ 1069 16174
+ 1 929
= 930 16232
spec 15 1069 1985
spec 16233 16174 16234
* 1069 3328
+ 15223 16236
* 929 51
* 929 2060
+ 16238 16239
= 16240 1
+ 1069 16236
+ 929 16239
= 16243 930
= 16239 1
* 1 1361
* 5 16246
* 5 7804
* 17 16248
= 16249 1
* 64 1361
spec 15232 1361 15233
* 59 1361
* 69 7804
* 1 7804
= 16254 16255
refl 16253
law 16257
subst 16256 59 64 3331 16258
= 1 16254
spec 3939 1 3940
spec 84 1361 16261
subst 16260 16253 16247 16262 16258
subst 16250 16253 16251 16259 16263
subst 16250 16251 16174 16252 16264
* 17 3328
* 5 16266
* 127 2060
* 17 16268
= 16269 70
= 16268 1
* 3328 17
spec 4066 17 4067
* 70 17
* 163 127
= 16275 3415
refl 16274
law 16277
subst 16276 70 3328 3537 16278
= 1 16275
spec 3938 17 4077
subst 16280 16274 16266 16281 16278
subst 16271 16274 16272 16279 16282
subst 16271 16272 16246 16273 16283
refl 16267
law 16285
subst 16270 16266 16246 16284 16286
spec 5769 3328 5770
subst 16245 16267 16247 16287 16288
subst 16245 16247 16174 16265 16289
refl 16242
law 16291
subst 16244 16236 16174 16290 16292
+ 1 16239
= 16240 16294
spec 53 1069 1985
refl 16237
law 16297
subst 16295 15223 1069 16296 16298
subst 16241 16242 16231 16293 16299
* 929 246
+ 16238 4059
= 16301 16302
* 2058 8
+ 3926 4087
= 16304 16305
all 16306
spec 74 1069 1985
spec 16307 51 16308
spec 16303 3328 16309
subst 16230 16237 16231 16300 16310
subst 16230 16231 16188 16235 16311
refl 16227
law 16313
subst 16229 16221 16188 16312 16314
+ 1 16224
= 16225 16316
= 16223 1
* 51 3328
+ 1233 16319
* 51 2060
+ 1233 16321
= 16322 1
+ 51 16319
+ 51 16321
= 16325 246
spec 56 3328 1985
refl 16324
law 16328
subst 16326 16319 3328 16327 16329
+ 1 16321
= 16322 16331
refl 16320
law 16333
subst 16332 1233 51 9145 16334
subst 16323 16324 16183 16330 16335
spec 9150 3328 9156
subst 16318 16320 16183 16336 16337
refl 16222
law 16339
subst 16317 16220 16183 16338 16340
subst 16226 16227 16189 16315 16341
* 16185 1
+ 55 4059
= 16343 16344
spec 8817 1069 8818
spec 16345 16183 16346
subst 16187 16222 16189 16342 16347
subst 16187 16189 16177 16219 16348
* 16182 432
* 16185 8610
= 16351 16343
= 8610 1
+ 3328 51
+ 1 2060
= 16201 16355
spec 15 3328 1985
spec 16356 51 16357
s 3328
= 1 8647
= 8647 1
+ 3328 0
s 16362
= 8663 208
add0 3328
law 16365
refl 16363
law 16367
subst 16364 16362 3328 16366 16368
addS 3328 0
law 16370
subst 16361 16363 16359 16369 16371
refl 16354
law 16373
subst 16360 16354 16359 16372 16374
= 8610 208
refl 432
law 16377
subst 16376 70 3328 3537 16378
subst 16353 16359 16354 16375 16379
subst 16353 16354 16183 16358 16380
refl 16350
law 16382
subst 16352 432 16183 16381 16383
* 1 8610
= 16179 16385
= 16178 1
+ 1069 51
spec 16233 51 16234
+ 929 51
= 1 16390
= 16390 1
+ 1069 0
s 16393
+ 929 0
s 16395
= 16396 208
add0 1069
law 16398
refl 16394
law 16400
subst 16397 16393 1069 16399 16401
addS 1069 0
law 16403
subst 16392 16394 1070 16402 16404
refl 16388
law 16406
subst 16391 16388 1070 16405 16407
= 16178 208
refl 437
law 16410
subst 16409 69 1069 3418 16411
subst 16387 1070 16388 16408 16412
subst 16387 16388 16182 16389 16413
refl 438
law 16415
subst 16386 437 16182 16414 16416
subst 16181 16350 16184 16384 16417
subst 16181 16184 16177 16349 16418
subst 16180 438 16177 16419 16416
+ 16176 51
+ 2060 929
+ 16190 16422
+ 16423 51
= 16424 1
+ 51 16175
+ 16174 16426
+ 16190 246
+ 51 16199
= 16428 16429
* 17 14946
+ 16431 8
+ 16431 1
+ 5 16433
= 16432 16434
all 16435
spec 34 16174 1985
spec 16436 51 16437
spec 16430 16175 16438
+ 16175 51
+ 16174 16440
+ 16422 51
+ 16190 16442
= 16443 16199
= 16442 1
+ 3328 16182
+ 2060 246
= 16447 16215
spec 16207 51 16208
spec 16448 1069 16449
+ 3328 16388
+ 2060 16390
= 16452 16201
refl 16451
law 16454
subst 16453 16388 16182 16389 16455
+ 16422 1
+ 2060 930
= 16457 16458
+ 945 5
+ 16460 1
= 16461 16204
all 16462
spec 23 3328 1985
spec 16463 1069 16464
spec 16459 51 16465
subst 16445 16451 16446 16456 16466
subst 16445 16446 16426 16450 16467
refl 16441
law 16469
subst 16444 16440 16426 16468 16470
+ 16423 1
+ 16190 16457
= 16472 16473
+ 16431 5
+ 16475 1
= 16476 16432
all 16477
spec 23 16174 1985
spec 16478 16175 16479
spec 16474 51 16480
subst 16425 16441 16427 16471 16481
subst 16425 16427 16177 16439 16482
s 16176
= 1 16424
+ 16176 0
s 16486
+ 16423 0
s 16488
= 16489 208
add0 16176
law 16491
refl 16487
law 16493
subst 16490 16486 16176 16492 16494
addS 16176 0
law 16496
subst 16425 16487 16484 16495 16497
refl 16421
law 16499
subst 16485 16421 16484 16498 16500
= 16171 208
= 16170 1
* 1 1069
+ 16504 5
+ 1 16505
* 17 16506
* 5 929
+ 16508 17
+ 5 16509
* 127 16510
= 16511 1
* 17 16505
+ 70 16513
* 127 16509
+ 163 16515
= 16516 1
+ 3328 16513
+ 2060 16515
= 16519 16201
= 16515 1
* 17 16504
+ 16522 69
* 127 16508
+ 16524 378
= 16525 1
+ 16174 69
+ 16190 378
= 16528 16199
refl 16527
law 16530
subst 16529 69 1069 3418 16531
+ 1 378
= 16525 16533
= 16524 1
* 17 1069
* 1 16536
* 5 15593
= 16538 59
= 15593 1
* 1069 17
spec 5769 17 5770
* 69 17
= 15599 3415
refl 16543
law 16545
subst 16544 69 1069 3418 16546
= 1 15599
spec 5779 17 5780
subst 16548 16543 16536 16549 16546
subst 16540 16543 16541 16547 16550
subst 16540 16541 16173 16542 16551
refl 16537
law 16553
subst 16539 16536 16173 16552 16554
* 3328 1069
spec 4066 1069 4067
* 70 1069
* 163 929
= 16559 4021
refl 16558
law 16561
subst 16560 70 3328 3537 16562
= 1 16559
spec 3938 1069 4077
subst 16564 16558 16522 16565 16562
subst 16535 16558 16556 16563 16566
subst 16535 16556 16537 16557 16567
subst 16535 16537 16174 16555 16568
refl 16523
law 16570
subst 16534 16522 16174 16569 16571
subst 16526 16527 16188 16532 16572
+ 16508 1
* 127 16574
+ 16524 268
= 16575 16576
spec 15138 16504 15139
spec 16577 5 16578
subst 16521 16523 16188 16573 16579
refl 16518
law 16581
subst 16520 16513 16188 16580 16582
+ 1 16515
= 16516 16584
refl 16514
law 16586
subst 16585 70 3328 3537 16587
subst 16517 16518 16194 16583 16588
spec 15138 1 15139
spec 14354 16505 16590
subst 16512 16514 16194 16589 16591
subst 16512 16194 16176 16210 16592
= 16170 268
= 16169 1
+ 16505 1
+ 16509 5
= 16597 1
+ 16504 13
+ 16508 8
+ 5 16574
= 16600 16601
* 17 2058
+ 16603 8
+ 16603 1
+ 5 16605
= 16604 16606
all 16607
spec 34 16504 1985
spec 16608 1 16609
spec 16602 5 16610
+ 16504 8
+ 16508 18
= 16613 16574
refl 16612
law 16615
subst 16614 8 13 6485 16616
+ 16509 1
+ 16508 25
= 16618 16619
+ 16603 5
+ 16621 1
= 16622 16604
all 16623
spec 23 16504 1985
spec 16624 5 16625
spec 16620 1 16626
subst 16598 16612 16599 16617 16627
subst 16598 16599 16506 16611 16628
= 16169 13
= 16168 1
* 5 16183
* 17 8644
= 16633 1
+ 5 16504
spec 4748 16504 4749
* 5 3328
+ 9113 16637
* 17 2060
+ 3450 16639
= 16640 1
+ 5 16637
+ 17 16639
= 16643 25
= 16639 1
* 64 17
spec 15232 17 15233
* 59 17
* 69 127
= 16649 3415
refl 16648
law 16651
subst 16650 59 64 3331 16652
= 1 16649
spec 84 17 16261
subst 16654 16648 16637 16655 16652
subst 16645 16648 16646 16653 16656
subst 16645 16646 16504 16647 16657
refl 16642
law 16659
subst 16644 16637 16504 16658 16660
+ 1 16639
= 16640 16662
refl 16638
law 16664
subst 16663 9113 5 7787 16665
subst 16641 16642 16635 16661 16666
spec 14370 3328 14371
subst 16634 16638 16635 16667 16668
subst 16634 16635 16505 16636 16669
= 16168 70
refl 433
law 16672
subst 16671 432 16183 16381 16673
subst 16631 16632 16505 16670 16674
refl 434
law 16676
subst 16630 433 16505 16675 16677
subst 16595 16596 16506 16629 16678
refl 435
law 16680
subst 16594 434 16506 16679 16681
subst 16503 16507 16176 16593 16682
refl 436
law 16684
subst 16502 435 16176 16683 16685
subst 16172 16484 16421 16501 16686
subst 16172 16421 16177 16483 16687
subst 16172 16177 438 16420 16688
gen 16689
gen 16690
gen 16691
mp 442 16167 16692
intro 16693
* 878 5
* 16117 1
s 16696
= 16695 16697
imp 16698 89
all 16699
imp 16700 89
imp 16701 89
all 16702
imp 16703 89
= 58 394
imp 16705 89
all 16706
spec 12626 208 1985
spec 250 1 1985
mp 250 16708 16709
spec 4233 127 4234
+ 208 5
= 16712 17
spec 451 5 1985
+ 6 17
= 16715 1
+ 51 13
+ 183 5
= 1 16718
= 16718 1
+ 9520 5
= 16721 1
+ 51 18
= 16723 246
refl 9095
law 16725
subst 16724 8 13 6485 16726
spec 9534 1 9535
subst 16722 9095 16717 16727 16728
= 16718 13
refl 7
law 16731
subst 16730 6 8813 9590 16732
subst 16720 9094 16717 16729 16733
subst 16719 7 16717 16734 16732
+ 246 5
spec 9096 5 9099
= 16715 42
refl 16712
law 16739
subst 16738 208 246 8508 16740
subst 16716 16736 16717 16737 16741
subst 16716 16717 7 16735 16742
subst 16716 7 17 1985 16743
mp 16713 16714 16744
intro 16745
mp 453 16711 16746
mp 7871 16747 1985
mp 786 16710 16748
* 2135 5
s 16088
= 16750 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
* 878 1
* 877 877
* 877 16760
s 16761
= 16759 16762
imp 16763 89
all 16764
= 246 877
imp 16766 89
all 16767
imp 16768 89
spec 376 410 1985
= 246 598
imp 16771 89
all 16772
imp 16773 89
imp 259 16774
imp 11779 16775
spec 266 183 1985
spec 16776 394 16777
mp 11775 16778 13918
mp 4312 16779 1985
mp 16769 16770 16780
* 10536 5
s 16071
= 16782 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
* 591 2134
* 8138 16791
+ 16792 5
* 2135 16793
= 16794 16751
imp 16795 89
all 16796
imp 16797 89
* 313 877
* 7052 16799
+ 16800 1
spec 16788 16801 1985
* 878 16801
* 16117 16800
s 16804
= 16803 16805
spec 16796 16800 1985
= 16794 1
* 878 16800
+ 16809 16759
* 2135 16792
+ 16811 16750
= 16812 1
+ 16809 16762
* 2134 2134
* 2134 16815
s 16816
+ 16811 16817
= 16818 1
* 543 16800
s 16820
+ 16809 16821
* 913 16792
s 16823
+ 16811 16824
= 16825 1
+ 878 543
* 16827 16800
s 16828
+ 2135 913
* 16830 16792
s 16831
* 1 16792
s 16833
= 16832 16834
= 1 16087
= 16087 1
+ 313 183
* 16838 542
s 16839
+ 591 313
* 16841 549
s 16842
= 16843 1
+ 877 543
s 16845
= 1 16830
+ 2135 1
+ 2134 1
s 16849
= 16848 16850
spec 11 877 1985
spec 16851 543 16852
refl 16827
law 16854
subst 16847 16827 16846 16853 16855
= 16843 208
* 16841 1
+ 601 318
= 16858 16859
+ 593 5
* 16861 1
+ 13205 59
= 16862 16863
all 16864
spec 80 313 1985
spec 16865 183 16866
spec 16860 542 16867
refl 16840
law 16869
subst 16857 16839 16845 16868 16870
subst 16844 16846 16827 16856 16871
s 5641
= 16087 16873
+ 313 17
s 16875
= 1 16841
addS 313 17
law 16878
refl 16838
law 16880
subst 16877 16838 16876 16879 16881
= 593 208
+ 591 127
= 1 16884
refl 16875
law 16886
subst 16885 16875 142 1985 16887
refl 591
law 16889
subst 16883 142 16875 16888 16890
subst 14498 16876 16838 16882 16891
refl 16117
law 16893
subst 16874 591 16838 16892 16894
subst 16837 16840 16827 16872 16895
subst 16836 16117 16827 16896 16894
refl 16829
law 16898
subst 16835 16827 16117 16897 16899
+ 16809 16820
s 16901
+ 16811 16823
s 16903
= 16904 208
= 1 16831
* 16830 1
* 2135 1
* 913 1
+ 16908 16909
= 16907 16910
+ 10536 5
* 16912 1
* 10536 1
+ 16914 59
= 16913 16915
all 16916
spec 80 878 1985
spec 16917 543 16918
spec 16911 16800 16919
refl 16828
law 16921
subst 16906 16828 16901 16920 16922
refl 16902
law 16924
subst 16905 16901 16828 16923 16925
addS 16809 16820
law 16927
subst 16826 16902 16829 16926 16928
subst 16826 16829 16805 16900 16929
+ 16811 208
= 16818 16931
= 1 16823
= 16823 1
* 183 7052
* 542 16799
* 16935 16936
* 549 16791
* 1 16938
= 16939 16816
* 313 8138
= 1 16941
= 16941 1
* 313 11838
* 591 8129
= 16945 601
refl 16944
law 16947
subst 16946 11838 542 1985 16948
+ 16508 2060
+ 1069 16950
+ 5 16951
= 1 16945
= 16945 1
+ 5 1069
* 8789 16955
* 8791 14928
= 16957 1
+ 16955 16950
+ 14928 1
+ 17 930
= 16960 16961
spec 9432 1069 9433
spec 16962 16950 16963
* 51 16955
* 127 16955
+ 16965 16966
* 51 14928
* 142 14928
+ 16968 16969
= 16970 1
+ 16955 16966
+ 14928 16969
= 16973 16960
= 16969 1
+ 2060 16508
spec 8650 16508 8651
* 127 1069
+ 163 16978
* 142 929
+ 161 16980
= 16981 1
+ 2060 16978
+ 945 16980
= 16984 8648
= 16980 1
* 5 378
* 17 751
= 16988 70
refl 16987
law 16990
subst 16989 378 929 2068 16991
* 2060 17
spec 3935 17 3941
* 163 17
* 161 127
= 16996 3415
refl 16995
law 16998
subst 16997 163 2060 2065 16999
= 1 16996
spec 3950 17 3956
subst 17001 16995 16978 17002 16999
subst 16986 16995 16993 17000 17003
subst 16986 16993 16987 16994 17004
subst 16986 16987 16508 16992 17005
refl 16983
law 17007
subst 16985 16978 16508 17006 17008
+ 1 16980
= 16981 17010
refl 16979
law 17012
subst 17011 163 2060 2065 17013
subst 16982 16983 16976 17009 17014
* 142 25
+ 161 1620
= 17016 17017
* 394 8
+ 1586 1588
= 17019 17020
all 17021
spec 74 127 1985
spec 17022 5 17023
spec 17018 1069 17024
subst 16975 16979 16976 17015 17025
subst 16975 16976 16950 16977 17026
refl 16972
law 17028
subst 16974 16966 16950 17027 17029
+ 1 16969
= 16970 17031
= 16968 1
* 51 1069
+ 8445 17034
+ 8456 15671
= 17036 1
+ 5 17034
+ 17 15671
= 17039 25
spec 56 1069 1985
refl 17038
law 17042
subst 17040 17034 1069 17041 17043
+ 1 15671
= 17036 17045
refl 17035
law 17047
subst 17046 8445 5 8805 17048
subst 17037 17038 16955 17044 17049
spec 15691 1069 15692
subst 17033 17035 16955 17050 17051
refl 16967
law 17053
subst 17032 16965 16955 17052 17054
subst 16971 16972 16959 17030 17055
spec 8812 16955 8819
subst 16958 16967 16959 17056 17057
subst 16958 16959 16952 16964 17058
* 8789 11838
* 8791 8129
= 17061 8810
= 8129 1
* 9520 5
* 8789 17
= 17065 1
+ 8445 69
+ 8456 378
= 17068 1
+ 5 69
+ 17 378
= 17071 25
refl 17070
law 17073
subst 17072 69 1069 3418 17074
= 17068 16533
refl 17067
law 17077
subst 17076 8445 5 8805 17078
subst 17069 17070 16955 17075 17079
= 15765 15768
spec 8817 17 8818
spec 17081 5 17082
subst 17066 17067 16955 17080 17083
= 8129 3328
= 313 1
spec 6048 51 6049
= 1 8824
= 8824 1
= 8829 208
add0 17
law 17091
refl 9579
law 17093
subst 17090 9578 17 17092 17094
addS 17 0
law 17096
subst 17089 9579 183 17095 17097
refl 9421
law 17099
subst 17088 9421 183 17098 17100
subst 17086 9421 9520 17087 17101
refl 11838
law 17103
subst 17085 183 9520 17102 17104
subst 17063 17064 16955 17084 17105
refl 17060
law 17107
subst 17062 11838 16955 17106 17108
* 1 8129
= 16945 17110
subst 17111 313 8789 8842 16948
subst 16954 17060 16956 17109 17112
subst 16954 16956 16952 17059 17113
subst 16953 16944 16952 17114 16948
* 9520 8786
+ 17 945
* 8789 17117
= 17118 1
+ 1069 16508
+ 8786 17120
+ 929 16603
+ 17117 17122
= 17123 1
+ 2060 17120
+ 5 17125
+ 945 17122
+ 17 17127
= 17128 25
= 17127 1
+ 1069 16976
+ 945 16603
+ 929 17132
= 17133 930
refl 17131
law 17135
subst 17134 16976 16950 16977 17136
+ 945 930
+ 929 8648
= 17138 17139
+ 3597 8
+ 3597 1
+ 5 17142
= 17141 17143
all 17144
spec 34 2060 1985
spec 17145 1069 17146
spec 17140 16508 17147
subst 17130 17131 16951 17137 17148
refl 17126
law 17150
subst 17129 17125 16951 17149 17151
+ 17117 1
+ 17 8648
= 17153 17154
spec 9432 2060 9433
spec 17155 17120 17156
subst 17124 17126 16952 17152 17157
* 51 8786
* 17 8786
+ 17159 17160
* 51 17117
* 127 17117
+ 17162 17163
= 17164 1
+ 8786 17160
+ 17117 17163
= 17167 17153
= 17163 1
+ 69 16639
* 127 945
+ 378 17171
= 17172 1
+ 1069 16639
+ 929 17171
= 17175 930
= 17171 1
* 1069 127
spec 5769 127 5770
* 378 142
= 17180 2062
refl 16649
law 17182
subst 17181 69 1069 3418 17183
= 1 17180
spec 5779 127 5780
subst 17185 16649 16639 17186 17183
subst 17177 16649 17178 17184 17187
subst 17177 17178 16508 17179 17188
refl 17174
law 17190
subst 17176 16639 16508 17189 17191
+ 1 17171
= 17172 17193
refl 17170
law 17195
subst 17194 69 1069 3418 17196
subst 17173 17174 17120 17192 17197
* 127 25
+ 378 268
= 17199 17200
spec 15138 5 15139
spec 17201 2060 17202
subst 17169 17170 17120 17198 17203
refl 17166
law 17205
subst 17168 17160 17120 17204 17206
+ 1 17163
= 17164 17208
= 17162 1
+ 8445 16321
* 51 945
+ 8456 17212
= 17213 1
+ 5 16321
+ 17 17212
= 17216 25
spec 56 2060 1985
refl 17215
law 17219
subst 17217 16321 2060 17218 17220
+ 1 17212
= 17213 17222
refl 17211
law 17224
subst 17223 8445 5 8805 17225
subst 17214 17215 8786 17221 17226
spec 15691 2060 15692
subst 17210 17211 8786 17227 17228
refl 17161
law 17230
subst 17209 17159 8786 17229 17231
subst 17165 17166 17121 17207 17232
spec 17081 8786 17082
subst 17119 17161 17121 17233 17234
subst 17119 17121 16952 17158 17235
* 9520 7052
* 8789 8138
= 17238 15765
refl 17237
law 17240
subst 17239 7052 8786 8846 17241
* 1 8138
= 16941 17243
refl 16935
law 17245
subst 17244 183 9520 17102 17246
subst 16943 17237 17116 17242 17247
subst 16943 17116 16952 17236 17248
subst 16943 16952 16944 17115 17249
subst 16943 16944 877 16949 17250
subst 16942 16935 877 17251 17246
* 2134 1
= 17253 16816
= 1 16938
= 16938 1
* 542 313
* 17257 877
* 549 591
* 17259 2134
* 1 2134
= 17260 17261
spec 5642 313 5643
refl 17258
law 17264
subst 17262 17257 877 17263 17265
= 1 17260
* 17259 1
* 549 601
= 17268 17269
spec 5670 313 5671
spec 17270 877 17271
subst 17267 17258 16936 17272 17265
subst 17256 17258 16760 17266 17273
refl 16936
law 17275
subst 17255 16936 16760 17274 17276
refl 16761
law 17278
subst 17254 16760 16936 17277 17279
subst 16940 877 16935 17252 17280
* 8138 1
* 913 17282
* 16941 2579
= 17283 17284
* 2459 59
* 598 2731
= 17286 17287
all 17288
* 7602 59
* 12052 70
= 17290 17291
all 17292
all 17293
spec 384 183 1985
spec 17294 542 17295
spec 17289 7052 17296
spec 17285 16799 17297
subst 16934 16937 16761 17281 17298
refl 16820
law 17300
subst 16933 16820 16761 17299 17301
refl 16814
law 17303
subst 16932 16761 16820 17302 17304
subst 16819 16822 16805 16930 17305
+ 16811 1
= 16812 17307
refl 16810
law 17309
subst 17308 16759 16762 1985 17310
subst 16813 16814 16805 17306 17311
+ 16792 1
* 2135 17313
+ 16811 16908
= 17314 17315
* 10536 8
+ 16782 16914
= 17317 17318
all 17319
spec 74 878 1985
spec 17320 16800 17321
spec 17316 1 17322
subst 16808 16810 16805 17312 17323
mp 16806 16807 17324
intro 17325
mp 16798 16802 17326
intro 17327
mp 16790 1985 17328
intro 17329
gen 17330
mp 16765 16781 17331
intro 17332
dne 17333
mp 16758 1985 17334
intro 17335
gen 17336
mp 16707 16749 17337
intro 17338
dne 17339
mp 16704 1985 17340
intro 17341
gen 17342
mp 408 1985 17343
intro 17344
dne 17345
intro 17346
intro 17347
intro 17348
intro 17349
gen 17350
gen 17351
gen 17352
gen 17353
mp 431 16694 17354
intro 17355
* 751 69
= 17357 1
* 127 83
* 127 69
* 142 17360
= 17361 1
* 127 15231
* 161 163
= 1 17364
spec 3950 70 3956
refl 380
law 17367
subst 17365 380 17363 17366 17368
= 17361 1620
= 17360 1
* 17 163
= 1 17372
= 17372 1
= 17372 70
refl 15231
law 17376
subst 17375 70 3328 3537 17377
subst 17374 16637 16504 16658 17378
subst 17373 15231 16504 17379 17377
* 17 64
= 16978 1
* 1 69
= 16987 59
refl 17383
law 17385
subst 17384 69 1069 3418 17386
* 3328 5
spec 4066 5 4067
* 70 5
= 16995 3328
refl 17390
law 17392
subst 17391 70 3328 3537 17393
= 1 16995
spec 3938 5 4077
subst 17395 17390 17381 17396 17393
subst 17382 17390 17388 17394 17397
subst 17382 17388 17383 17389 17398
subst 17382 17383 16504 17387 17399
= 17360 268
refl 83
law 17402
subst 17401 59 64 3331 17403
subst 17371 17381 16504 17400 17404
subst 17371 16504 15231 17380 17405
refl 17359
law 17407
subst 17370 83 15231 17406 17408
subst 17362 17363 380 17369 17409
spec 15607 59 15608
subst 17358 17359 380 17410 17411
gen 17412
gen 17413
gen 17414
gen 17415
mp 385 17356 17416
intro 17417
* 17 1361
s 17419
= 7039 17420
imp 17421 89
all 17422
imp 17423 89
s 59
* 6 17425
= 17426 371
spec 17422 17425 1985
s 64
* 208 17429
* 1 7580
s 17431
= 17430 17432
* 6 5
s 17434
* 8981 17435
= 17436 1
+ 7580 17431
+ 7580 17438
+ 7580 17439
+ 1 17440
+ 1 17441
+ 1 17442
+ 51 17443
+ 51 17444
* 208 8085
s 17446
* 6 1243
s 17448
= 1 17449
= 17449 1
+ 17444 51
+ 369 370
+ 369 17453
+ 369 17454
+ 5 17455
+ 5 17456
+ 5 17457
+ 51 17458
+ 17459 51
= 17460 1
+ 17443 51
+ 51 17462
+ 17458 51
+ 51 17464
= 17465 246
= 17464 1
+ 51 17442
+ 1 17468
spec 15721 17442 15723
+ 17442 51
+ 1 17471
+ 17457 51
+ 5 17473
= 17474 8
= 17473 1
+ 51 17441
+ 1 17477
spec 15721 17441 15723
+ 17441 51
+ 1 17480
+ 17456 51
+ 5 17482
= 17483 8
= 17482 1
+ 51 17440
+ 1 17486
spec 15721 17440 15723
+ 17440 51
+ 1 17489
+ 17455 51
+ 5 17491
= 17492 8
= 17491 1
+ 51 17439
+ 7580 17495
+ 369 246
= 17497 9218
spec 9209 51 9210
spec 17498 17439 17499
+ 17439 51
+ 7580 17501
+ 17454 51
+ 369 17503
= 17504 1249
= 17503 1
+ 51 17438
+ 7580 17507
spec 17498 17438 17499
+ 17438 51
+ 7580 17510
+ 17453 51
+ 369 17512
= 17513 1249
= 17512 1
+ 51 17431
+ 7580 17516
spec 17498 17431 17499
+ 17431 51
+ 7580 17519
+ 370 51
+ 369 17521
= 17522 1249
+ 370 1
+ 1 370
= 17524 17525
spec 15 17431 1985
spec 17526 51 17527
refl 17520
law 17529
subst 17523 17519 17516 17528 17530
+ 17453 1
+ 369 17524
= 17532 17533
+ 1361 5
+ 17535 1
= 17536 9206
all 17537
spec 23 7580 1985
spec 17538 17431 17539
spec 17534 51 17540
subst 17515 17520 17517 17531 17541
subst 17515 17517 17507 17518 17542
refl 17511
law 17544
subst 17514 17510 17507 17543 17545
+ 17454 1
+ 369 17532
= 17547 17548
spec 17538 17438 17539
spec 17549 51 17550
subst 17506 17511 17508 17546 17551
subst 17506 17508 17495 17509 17552
refl 17502
law 17554
subst 17505 17501 17495 17553 17555
+ 17455 1
+ 369 17547
= 17557 17558
spec 17538 17439 17539
spec 17559 51 17560
subst 17494 17502 17496 17556 17561
subst 17494 17496 17486 17500 17562
refl 17490
law 17564
subst 17493 17489 17486 17563 17565
+ 17456 1
+ 5 17557
= 17567 17568
spec 22 17440 14290
spec 17569 51 17570
subst 17485 17490 17487 17566 17571
subst 17485 17487 17477 17488 17572
refl 17481
law 17574
subst 17484 17480 17477 17573 17575
+ 17457 1
+ 5 17567
= 17577 17578
spec 22 17441 14290
spec 17579 51 17580
subst 17476 17481 17478 17576 17581
subst 17476 17478 17468 17479 17582
refl 17472
law 17584
subst 17475 17471 17468 17583 17585
+ 17458 1
+ 5 17577
= 17587 17588
spec 22 17442 14290
spec 17589 51 17590
subst 17467 17472 17469 17586 17591
subst 17467 17469 17444 17470 17592
refl 17463
law 17594
subst 17466 17462 17444 17593 17595
+ 17459 1
+ 51 17587
= 17597 17598
spec 9097 17443 9098
spec 17599 51 17600
subst 17461 17463 17445 17596 17601
s 17444
= 1 17460
+ 17444 0
s 17605
+ 17459 0
s 17607
= 17608 208
add0 17444
law 17610
refl 17606
law 17612
subst 17609 17605 17444 17611 17613
addS 17444 0
law 17615
subst 17461 17606 17603 17614 17616
refl 17452
law 17618
subst 17604 17452 17603 17617 17619
= 17449 208
= 17448 1
* 246 9088
+ 5 369
+ 5 17624
+ 51 17625
* 8813 17626
= 17627 1
+ 1 17439
+ 9088 17629
+ 5 17454
+ 17626 17631
= 17632 1
+ 9087 17629
+ 51 17634
+ 17625 17631
+ 51 17636
= 17637 246
= 17636 1
+ 9086 17629
+ 1 17640
+ 17624 17631
+ 5 17642
= 17643 8
= 17642 1
+ 7580 17629
+ 1 17646
+ 369 17631
+ 5 17648
= 17649 8
spec 9205 17439 9211
refl 17647
law 17652
subst 17650 17646 17441 17651 17653
+ 17624 1
= 17655 9204
spec 22 7580 14290
spec 17656 17629 17657
subst 17645 17647 17442 17654 17658
refl 17641
law 17660
subst 17644 17640 17442 17659 17661
+ 17625 1
+ 5 17655
= 17663 17664
spec 22 9086 14290
spec 17665 17629 17666
subst 17639 17641 17443 17662 17667
refl 17635
law 17669
subst 17638 17634 17443 17668 17670
+ 17626 1
+ 51 17663
= 17672 17673
spec 9097 9087 9098
spec 17674 17629 17675
subst 17633 17635 17444 17671 17676
* 51 9088
* 1 9088
+ 17678 17679
* 51 17626
* 5 17626
+ 17681 17682
= 17683 1
+ 9088 17679
+ 17626 17682
= 17686 17672
= 17682 1
* 1 9087
+ 52 17689
* 5 17625
+ 9113 17691
= 17692 1
+ 1 17689
+ 5 17691
= 17695 8
= 17691 1
* 1 9086
+ 7580 17698
* 5 17624
+ 369 17700
= 17701 1249
* 5 8
+ 369 59
= 17703 17704
spec 73 1 9124
spec 17705 7580 17706
refl 17699
law 17708
subst 17702 17698 17438 17707 17709
spec 17705 9086 17706
subst 17697 17699 17439 17710 17711
refl 17694
law 17713
subst 17696 17689 17439 17712 17714
+ 1 17691
= 17692 17716
refl 17690
law 17718
subst 17717 52 1 9117 17719
subst 17693 17694 17629 17715 17720
spec 9123 9087 9125
subst 17688 17690 17629 17721 17722
refl 17685
law 17724
subst 17687 17679 17629 17723 17725
+ 1 17682
= 17683 17727
= 17681 1
* 51 9087
+ 1233 17730
* 51 17625
+ 1233 17732
= 17733 1
+ 51 17730
+ 51 17732
= 17736 246
= 17732 1
* 51 9086
+ 55 17739
* 51 17624
+ 8445 17741
= 17742 1
+ 1 17739
+ 5 17741
= 17745 8
= 17741 1
* 51 7580
+ 55 17748
* 51 369
+ 8445 17750
= 17751 1
+ 1 17748
+ 5 17750
= 17754 8
spec 56 7580 1985
refl 17753
law 17757
subst 17755 17748 7580 17756 17758
+ 1 17750
= 17751 17760
refl 17749
law 17762
subst 17761 55 1 8501 17763
subst 17752 17753 9086 17759 17764
spec 9154 1 9155
spec 9153 7580 17766
subst 17747 17749 9086 17765 17767
refl 17744
law 17769
subst 17746 17739 9086 17768 17770
+ 1 17741
= 17742 17772
refl 17740
law 17774
subst 17773 55 1 8501 17775
subst 17743 17744 9087 17771 17776
spec 9153 9086 17766
subst 17738 17740 9087 17777 17778
refl 17735
law 17780
subst 17737 17730 9087 17779 17781
+ 1 17732
= 17733 17783
refl 17731
law 17785
subst 17784 1233 51 9145 17786
subst 17734 17735 9088 17782 17787
spec 9150 9087 9156
subst 17729 17731 9088 17788 17789
refl 17680
law 17791
subst 17728 17678 9088 17790 17792
subst 17684 17685 17630 17726 17793
spec 8816 9088 9163
subst 17628 17680 17630 17794 17795
subst 17628 17630 17444 17677 17796
* 246 8085
* 8813 1243
= 17799 8814
refl 17798
law 17801
subst 17800 8085 9088 9179 17802
* 1 1243
= 17448 17804
refl 17446
law 17806
subst 17805 208 246 8508 17807
subst 17622 17798 17623 17803 17808
subst 17622 17623 17444 17797 17809
refl 17447
law 17811
subst 17621 17446 17444 17810 17812
subst 17451 17603 17452 17620 17813
subst 17451 17452 17445 17602 17814
subst 17450 17447 17445 17815 17812
+ 51 246
+ 51 9086
* 17817 17818
+ 51 8813
+ 51 17624
* 17820 17821
= 17822 1
+ 1 17629
+ 51 17824
+ 17818 17825
+ 5 17631
+ 51 17827
+ 17821 17828
= 17829 1
+ 9086 17825
+ 51 17831
+ 17624 17828
+ 51 17833
= 17834 246
= 17833 1
+ 7580 17825
+ 1 17837
+ 369 17828
+ 5 17839
= 17840 8
= 17839 1
+ 7580 17824
+ 51 17843
+ 369 17827
+ 51 17845
= 17846 246
= 17845 1
spec 9205 17629 9211
subst 17848 17647 17442 17654 17849
refl 17844
law 17851
subst 17847 17843 17442 17850 17852
spec 17498 17824 17499
subst 17842 17844 17468 17853 17854
refl 17838
law 17856
subst 17841 17837 17468 17855 17857
spec 17656 17825 17657
subst 17836 17838 17469 17858 17859
subst 17836 17469 17444 17470 17860
refl 17832
law 17862
subst 17835 17831 17444 17861 17863
+ 17821 1
+ 51 17655
= 17865 17866
spec 9097 9086 9098
spec 17867 17825 17868
subst 17830 17832 17445 17864 17869
* 51 17818
* 246 17818
+ 17871 17872
* 51 17821
* 8813 17821
+ 17874 17875
= 17876 1
+ 17818 17872
+ 17821 17875
= 17879 17865
= 17875 1
+ 1 17438
+ 17818 17882
+ 5 17453
+ 17821 17884
= 17885 1
+ 9086 17882
+ 51 17887
+ 17624 17884
+ 51 17889
= 17890 246
= 17889 1
+ 7580 17882
+ 1 17893
+ 369 17884
+ 5 17895
= 17896 8
spec 9205 17438 9211
refl 17894
law 17899
subst 17897 17893 17629 17898 17900
spec 17656 17882 17657
subst 17892 17894 17824 17901 17902
refl 17888
law 17904
subst 17891 17887 17824 17903 17905
spec 17867 17882 17868
subst 17886 17888 17825 17906 17907
* 1 17818
+ 17871 17909
* 5 17821
+ 17874 17911
= 17912 1
+ 17818 17909
+ 17821 17911
= 17915 17865
= 17911 1
+ 52 17698
+ 9113 17700
= 17919 1
+ 1 17698
+ 5 17700
= 17922 8
refl 17921
law 17924
subst 17923 17698 17438 17707 17925
+ 1 17700
= 17919 17927
refl 17918
law 17929
subst 17928 52 1 9117 17930
subst 17920 17921 17882 17926 17931
spec 9123 9086 9125
subst 17917 17918 17882 17932 17933
refl 17914
law 17935
subst 17916 17909 17882 17934 17936
+ 1 17911
= 17912 17938
= 17874 1
+ 1233 17739
+ 1233 17741
= 17942 1
+ 51 17739
+ 51 17741
= 17945 246
refl 17944
law 17947
subst 17946 17739 9086 17768 17948
= 17942 17772
refl 17941
law 17951
subst 17950 1233 51 9145 17952
subst 17943 17944 17818 17949 17953
spec 9150 9086 9156
subst 17940 17941 17818 17954 17955
refl 17910
law 17957
subst 17939 17871 17818 17956 17958
subst 17913 17914 17883 17937 17959
spec 8816 17818 9163
subst 17881 17910 17883 17960 17961
subst 17881 17883 17825 17908 17962
refl 17878
law 17964
subst 17880 17872 17825 17963 17965
+ 1 17875
= 17876 17967
refl 17873
law 17969
subst 17968 17871 17818 17956 17970
subst 17877 17878 17826 17966 17971
* 17820 1
+ 55 8814
= 17973 17974
spec 8817 246 8818
spec 17975 17818 17976
subst 17823 17873 17826 17972 17977
subst 17823 17826 17445 17870 17978
* 208 1
s 17980
* 17817 17981
* 17820 17435
= 17983 17973
= 17435 1
+ 9086 51
+ 17624 51
= 17987 1
+ 1 9181
spec 15721 7580 15723
+ 1 9226
+ 5 9228
= 17992 8
refl 17991
law 17994
subst 17993 9226 9181 9227 17995
spec 17656 51 17657
subst 17988 17991 17989 17996 17997
subst 17988 17989 17818 17990 17998
s 9086
= 1 17987
+ 9086 0
s 18002
+ 17624 0
s 18004
= 18005 208
add0 9086
law 18007
refl 18003
law 18009
subst 18006 18002 9086 18008 18010
addS 9086 0
law 18012
subst 17988 18003 18000 18011 18013
refl 17986
law 18015
subst 18001 17986 18000 18014 18016
= 17435 208
= 17434 1
* 246 1
* 8813 5
= 18021 1
+ 55 7580
+ 8445 369
= 18024 9115
refl 18023
law 18026
subst 18025 55 1 8501 18027
spec 8816 1 9163
subst 18022 18023 9086 18028 18029
= 17434 64
refl 17980
law 18032
subst 18031 208 246 8508 18033
subst 18019 18020 9086 18030 18034
refl 17981
law 18036
subst 18018 17980 9086 18035 18037
subst 17985 18000 17986 18017 18038
subst 17985 17986 17818 17999 18039
refl 17982
law 18041
subst 17984 17981 17818 18040 18042
* 1 17435
= 17436 18044
s 208
= 8981 1
+ 246 51
+ 8813 51
= 18049 1
+ 51 8479
+ 51 8482
= 18052 246
refl 18051
law 18054
subst 18053 8479 246 8481 18055
spec 9096 51 9099
subst 18050 18051 17817 18056 18057
s 246
= 1 18049
+ 246 0
s 18061
+ 8813 0
s 18063
= 18064 208
add0 246
law 18066
refl 18062
law 18068
subst 18065 18061 246 18067 18069
addS 246 0
law 18071
subst 18050 18062 18059 18070 18072
refl 18048
law 18074
subst 18060 18048 18059 18073 18075
= 8981 208
refl 18046
law 18078
subst 18077 208 246 8508 18079
subst 18047 18059 18048 18076 18080
subst 18047 18048 17817 18058 18081
* 18046 17981
refl 18083
law 18084
subst 18045 18046 17817 18082 18085
subst 17437 17982 17819 18043 18086
subst 17437 17819 17445 17979 18087
subst 17437 17445 17447 17816 18088
subst 17433 208 5 7034 18089
mp 17427 17428 18090
intro 18091
mp 17424 1985 18092
intro 18093
gen 18094
mp 211 7027 18095
intro 18096
dne 18097
intro 18098
gen 18099
mp 377 17418 18100
intro 18101
spec 213 1 1985
mp 207 18103 5157
intro 18104
gen 18105
mp 368 18102 18106
intro 18107
imp 346 89
all 18109
= 13024 17
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 646 18115
imp 18116 89
imp 18117 89
all 18118
imp 18119 89
* 208 5
spec 330 18121 1985
spec 18120 17 18122
imp 654 89
all 18124
imp 18125 89
spec 18124 1 1985
imp 13031 654
* 411 1
+ 18129 5
= 18130 542
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 1032 18135
imp 18136 89
imp 18137 1041
all 18138
= 339 549
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
imp 337 18144
imp 18145 89
= 549 348
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 337 18151
imp 18152 89
imp 18146 18153
all 18154
all 18155
spec 359 127 1985
spec 18156 17 18157
spec 18139 5 18158
spec 18128 1 18159
mp 346 18160 1985
mp 355 18127 18161
intro 18162
mp 18126 1985 18163
intro 18164
gen 18165
mp 18110 18123 18166
intro 18167
dne 18168
gen 18169
gen 18170
gen 18171
mp 366 18108 18172
intro 18173
mp 345 1985 13154
intro 18175
dne 18176
mp 337 1985 18177
mp 343 1985 1985
intro 18179
intro 18180
mp 345 1985 18181
intro 18182
dne 18183
spec 494 1 1985
= 1 13167
subst 18186 339 142 1985 13175
subst 3144 339 348 13176 18187
mp 349 18185 18188
intro 18189
mp 496 1985 18190
intro 18191
gen 18192
mp 342 18184 18193
intro 18194
dne 18195
mp 352 18178 18196
intro 18197
intro 18198
gen 18199
gen 18200
gen 18201
gen 18202
mp 360 18174 18203
intro 18204
= 319 183
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
imp 317 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 329 18215
all 18216
= 7040 0
imp 18218 89
all 18219
imp 18220 89
imp 18221 89
imp 7038 18222
imp 18223 89
imp 18224 89
all 18225
imp 18226 89
ind 329
+ 58 0
= 18229 0
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 250 18234
imp 18235 89
spec 18225 0 1985
mp 250 1985 16709
* 208 0
+ 18239 0
= 18240 0
spec 18231 0 1985
* 6 0
+ 18243 0
= 18244 1
mul0 208
law 18246
add0 18239
law 18248
subst 18245 18239 0 18247 18249
mp 18241 18242 18250
intro 18251
mp 18233 18238 18252
intro 18253
mp 18236 18237 18254
intro 18255
mp 18227 18228 18256
+ 601 5
= 18258 313
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
imp 2435 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
mp 323 1985 1985
intro 18269
intro 18270
mp 325 1985 18271
intro 18272
dne 18273
+ 13205 5
= 18275 591
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 2511 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
= 6 313
imp 18286 89
= 8915 591
imp 18288 89
all 18289
imp 18290 89
+ 601 183
= 18292 313
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
imp 18291 18297
imp 18298 89
spec 18283 6 1985
imp 9575 89
imp 18301 9011
imp 3081 18302
spec 225 6 1985
spec 18303 313 18304
mp 9782 18305 1985
mp 18287 18306 1985
mp 18291 1985 18307
+ 318 6
= 18309 183
spec 18294 1 1985
+ 598 183
= 18312 1
s 319
s 13197
= 18315 208
refl 18314
law 18317
subst 18316 319 17 1985 18318
addS 318 5
law 18320
subst 18313 18314 183 18319 18321
mp 18310 18311 18322
intro 18323
mp 18296 18308 18324
intro 18325
mp 18299 18300 18326
intro 18327
mp 18285 1985 18328
intro 18329
+ 601 0
= 18331 313
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 11779 18336
imp 18337 89
spec 18283 0 1985
spec 250 127 1985
mp 11779 1985 18340
* 313 208
+ 18342 0
= 18343 183
spec 18333 208 1985
+ 13611 0
= 18346 1
+ 318 313
= 13457 1
+ 64 1
+ 64 183
= 18350 18351
= 1 591
= 1 183
refl 6
law 18355
subst 18354 6 313 1985 18356
refl 313
law 18358
subst 18353 313 6 18357 18359
+ 58 6
refl 18361
law 18362
subst 18352 6 313 18360 18363
subst 18349 18309 183 18322 18364
mulS 313 1
law 18366
add0 18342
law 18368
subst 18347 18342 18348 18367 18369
subst 18347 18348 183 18365 18370
mp 18344 18345 18371
intro 18372
mp 18335 18341 18373
intro 18374
mp 18338 18339 18375
intro 18376
mp 18285 1985 18377
intro 18378
mp 18287 18330 18379
intro 18380
dne 18381
mp 18285 1985 18382
intro 18383
gen 18384
mp 322 18274 18385
intro 18386
dne 18387
intro 18388
mp 325 1985 13348
intro 18390
dne 18391
mp 317 18389 18392
mp 18268 1985 18393
intro 18394
gen 18395
mp 328 1985 18396
intro 18397
dne 18398
intro 18399
gen 18400
mp 18217 18257 18401
gen 18402
mp 331 18205 18403
intro 18404
imp 9016 298
imp 259 18406
all 18407
imp 18408 302
imp 18409 89
imp 18410 89
imp 259 18411
imp 18412 89
imp 18413 89
all 18414
imp 18415 89
imp 310 18416
all 18417
imp 1479 298
imp 259 18419
all 18420
imp 18421 215
imp 18422 89
imp 18423 89
imp 259 18424
imp 18425 89
imp 18426 89
all 18427
imp 18428 89
ind 310
= 59 183
imp 18431 89
all 18432
imp 18433 89
imp 1479 18434
imp 259 18435
all 18436
imp 117 89
imp 18437 18438
imp 18439 89
imp 18440 89
imp 250 18441
imp 18442 89
spec 18427 208 1985
= 246 0
imp 18445 89
all 18446
imp 18447 89
spec 196 0 1985
spec 6988 1 6989
spec 6987 0 18450
mp 259 18451 1985
mp 1479 18452 1985
mp 18448 18449 18453
intro 18454
dne 18455
intro 18456
intro 18457
gen 18458
mp 18437 1985 18459
mp 117 18460 13006
intro 18461
mp 18440 18238 18462
intro 18463
mp 18443 18444 18464
intro 18465
mp 18429 18430 18466
= 8 591
imp 18468 89
all 18469
imp 18470 89
imp 18471 298
imp 259 18472
all 18473
imp 18474 7906
imp 18475 89
imp 18476 89
imp 259 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
* 5 183
= 246 18483
imp 18484 89
all 18485
imp 18486 89
* 17 313
= 59 18488
imp 18489 89
all 18490
imp 18491 89
imp 9016 18492
imp 259 18493
all 18494
= 128 18483
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18495 18500
imp 18501 89
imp 18502 89
imp 18487 18503
imp 18504 89
spec 18480 9173 1985
spec 266 1 1985
spec 265 6 18507
mp 259 18508 1985
spec 250 5 1985
mp 6983 18509 18510
mp 18487 1985 18511
imp 18354 89
spec 3435 183 3437
imp 393 446
imp 259 18515
spec 18516 1 1985
mp 259 18517 1985
spec 281 17 4226
spec 224 183 8199
mp 9016 18520 1985
mp 18513 18521 1985
mp 317 18519 18522
mp 294 18518 18523
mp 298 18514 18524
mp 18492 1985 18525
intro 18526
= 64 18483
spec 18490 5 1985
= 3328 18488
subst 1205 1 183 1985 5154
* 1 313
= 318 18532
spec 66 183 1985
spec 18533 5 18534
subst 18530 183 1 18531 18535
mp 18528 18529 18536
intro 18537
mp 18492 1985 18538
intro 18539
mp 18513 18527 18540
intro 18541
dne 18542
intro 18543
intro 18544
gen 18545
mp 18495 1985 18546
= 8 18483
imp 18548 89
all 18549
imp 18550 89
spec 8270 1 8271
spec 13851 9173 18552
mp 136 18553 1985
spec 289 1 1985
spec 288 6 18555
mp 6983 18556 18510
mp 18551 18554 18557
mp 18499 18547 18558
intro 18559
mp 18502 18512 18560
intro 18561
mp 18505 18506 18562
intro 18563
intro 18564
mp 136 1985 1985
intro 18566
intro 18567
mp 303 1985 18568
intro 18569
dne 18570
mp 136 18565 18571
intro 18572
mp 301 1985 1985
intro 18574
intro 18575
mp 303 1985 18576
intro 18577
dne 18578
mp 301 18573 18579
intro 18580
mp 304 1985 1985
intro 18582
intro 18583
mp 306 1985 18584
intro 18585
dne 18586
mp 304 18581 18587
intro 18588
mp 306 1985 12498
intro 18590
dne 18591
mp 259 18589 18592
intro 18593
mp 307 18594 1985
mp 18482 1985 18595
intro 18596
gen 18597
mp 309 1985 18598
intro 18599
dne 18600
intro 18601
gen 18602
mp 18418 18467 18603
gen 18604
mp 312 18405 18605
intro 18606
+ 3450 1
= 18608 69
imp 18609 89
all 18610
imp 18611 89
= 25 3450
imp 18613 89
all 18614
imp 18615 89
= 128 15126
imp 18617 89
all 18618
imp 18619 89
+ 15126 1
= 18621 5
imp 18622 89
all 18623
imp 18624 89
imp 18625 136
imp 18620 18626
spec 13852 9113 13853
spec 18627 59 18628
= 5 9113
spec 13711 9113 13712
= 1 3450
refl 9113
law 18633
subst 18632 9113 5 7787 18634
mp 18630 18631 18635
mp 18616 18629 18636
= 18621 163
imp 18638 89
all 18639
imp 18640 89
imp 259 18641
imp 2175 18642
= 162 761
imp 18644 89
all 18645
imp 18646 89
imp 123 18647
imp 7972 18648
all 18649
spec 7900 5 7901
spec 18650 51 18651
spec 18643 1 18652
mp 4118 18653 4140
mp 259 18654 1985
mp 18612 18637 18655
intro 18656
gen 18657
gen 18658
mp 290 18607 18659
intro 18660
+ 9421 1
= 18662 8482
imp 18663 89
all 18664
imp 18665 89
= 6524 18
imp 18667 89
all 18668
imp 18669 89
imp 18670 13849
all 18671
spec 181 5 1985
spec 18672 1 18673
spec 179 51 18674
= 184 8482
imp 18676 89
all 18677
imp 18678 89
= 18662 183
imp 18680 89
all 18681
imp 18682 89
+ 8824 1
= 18684 313
imp 18685 89
all 18686
imp 18687 89
= 18684 5
imp 18689 89
all 18690
imp 18691 89
imp 3081 18692
imp 18688 18693
+ 8826 1
= 18695 17
imp 18696 89
all 18697
imp 18698 89
= 18695 5
imp 18700 89
all 18701
imp 18702 89
imp 123 18703
imp 18699 18704
all 18705
spec 140 8482 1985
spec 18706 6 18707
spec 18694 8479 18708
= 8482 6
imp 9577 18692
spec 125 8482 1985
spec 18711 6 18712
subst 18354 6 8813 9590 18356
subst 9577 8813 6 18714 9424
mp 18710 18713 18715
mp 18683 18709 18716
= 7 8482
imp 18718 89
all 18719
imp 18720 89
spec 7708 8479 7713
mp 188 18722 1985
= 208 8479
spec 8474 8479 8475
subst 8483 8479 246 8481 8498
subst 8473 246 8479 18726 8508
mp 18724 18725 18727
mp 18721 18723 18728
mp 18679 18717 18729
mp 18666 18675 18730
intro 18731
gen 18732
gen 18733
mp 283 18661 18734
intro 18735
= 1620 378
imp 18737 89
all 18738
imp 18739 89
* 127 64
= 18741 69
spec 18738 64 1985
* 142 1069
= 18744 1
* 268 5
* 761 17
= 18747 3328
refl 18746
law 18749
subst 18748 268 17 1985 18750
= 1 18747
spec 4049 5 4050
subst 18752 18746 18741 18753 18750
subst 18745 18746 69 18751 18754
mp 18742 18743 18755
intro 18756
mp 18740 1985 18757
intro 18758
gen 18759
mp 271 1985 18760
intro 18761
dne 18762
intro 18763
gen 18764
gen 18765
gen 18766
mp 280 18736 18767
intro 18768
+ 1233 1
= 18770 69
imp 18771 89
all 18772
imp 18773 89
= 18770 5
imp 18775 89
all 18776
imp 18777 89
imp 18778 259
imp 1237 18779
spec 6988 1233 6989
spec 18780 59 18781
= 51 1233
imp 3238 259
spec 125 51 1985
spec 18784 1233 18785
mp 18783 18786 9282
mp 1237 18782 18787
= 18770 163
imp 18789 89
all 18790
imp 18791 89
imp 259 18792
imp 523 18793
= 13898 761
imp 18795 89
all 18796
imp 18797 89
imp 123 18798
imp 389 18799
all 18800
spec 13913 5 13914
spec 18801 51 18802
spec 18794 1 18803
mp 255 18804 1985
mp 259 18805 1985
mp 18774 18788 18806
intro 18807
intro 18808
gen 18809
gen 18810
mp 267 18769 18811
intro 18812
gen 6995
mp 251 18813 18814
intro 18815
= 236 235
= 235 2045
imp 18818 4278
imp 7871 18819
= 2045 236
imp 18821 767
imp 13849 18822
all 18823
spec 241 5 1985
spec 18824 17 18825
spec 18820 1 18826
mp 405 18827 7910
* 127 6
= 1 18829
refl 235
law 18831
subst 18830 235 236 1985 18832
mp 18817 18828 18833
subst 1399 5 17 18834 3251
mp 37 1985 18835
intro 18836
imp 147 2048
imp 6543 2052
all 18839
spec 241 17 1985
spec 18840 5 18841
spec 18838 1 18842
mp 132 18843 1985
mp 237 18844 1985
mp 37 1985 18845
intro 18846
mp 7905 18837 18847
intro 18848
dne 18849
intro 18850
gen 18851
gen 18852
gen 18853
mp 245 18816 18854
intro 18855
= 9173 0
= 142 143
= 1 8830
refl 4620
law 18860
subst 18859 4620 127 4622 18861
subst 18858 0 1 5155 18862
subst 6633 128 17 1985 18863
intro 18864
= 18350 0
= 14959 0
imp 18867 206
spec 233 64 1985
spec 18868 1 18869
+ 1069 5
= 18871 1
= 1 18483
mulS 1 5
law 18874
refl 9173
law 18876
subst 18873 9173 18350 18875 18877
subst 18872 9173 0 1985 18878
mp 18866 18870 18879
mp 206 18865 18880
intro 18881
+ 18829 9173
+ 18829 0
= 18883 18884
+ 1 18483
= 18886 8485
= 18483 0
imp 18887 18888
+ 1 18488
= 18890 13
= 18488 5
imp 18891 18892
all 18893
spec 46 9173 1985
spec 18894 0 18895
spec 18889 18829 18896
* 142 183
+ 18898 18483
= 18899 1
* 128 6
* 6395 183
= 18902 1
* 17 6
* 127 183
= 18905 1
+ 18898 0
= 1 18907
add0 18829
law 18909
refl 18884
law 18911
subst 18908 18884 18829 18910 18912
= 1 18898
refl 18829
law 18915
subst 18914 18829 18904 1985 18916
subst 18906 18829 18884 18913 18917
= 18902 9594
refl 18901
law 18920
subst 18919 128 17 1985 18921
subst 18903 18904 18884 18918 18922
+ 2060 127
+ 64 18924
+ 1 18925
= 1 18902
* 6047 8813
+ 5 142
* 18929 9520
= 18930 1
+ 1 64
+ 18932 18924
+ 16955 1
+ 5 14959
= 18934 18935
spec 22 64 14290
spec 18936 18924 18937
* 1 8813
* 127 8813
+ 18939 18940
* 5 9520
* 142 9520
+ 18942 18943
= 18944 1
+ 18932 18940
+ 16955 18943
= 18947 18934
= 18943 1
+ 127 2060
spec 5630 2060 5631
+ 15126 163
+ 3482 161
= 18953 1
+ 127 163
+ 142 161
= 18956 143
refl 18955
law 18958
subst 18957 163 2060 2065 18959
= 18953 8803
spec 53 127 1985
refl 18952
law 18963
subst 18961 15126 127 18962 18964
subst 18954 18955 18950 18960 18965
* 142 246
+ 3482 1620
= 18967 18968
spec 17022 51 17023
spec 18969 5 18970
subst 18949 18952 18950 18966 18971
subst 18949 18950 18924 18951 18972
refl 18946
law 18974
subst 18948 18940 18924 18973 18975
+ 1 18943
= 18944 18977
= 18942 1
+ 52 64
+ 9113 1069
+ 1 1069
= 18981 18982
refl 18980
law 18984
subst 18983 52 1 9117 18985
spec 9123 5 9125
subst 18979 18980 18932 18986 18987
refl 18941
law 18989
subst 18978 18939 18932 18988 18990
subst 18945 18946 18933 18976 18991
* 18929 1
+ 59 1620
= 18993 18994
spec 79 127 14411
spec 18995 8813 18996
subst 18931 18941 18933 18992 18997
subst 18931 18933 18926 18938 18998
* 6047 6
* 18929 183
= 19001 18993
refl 19000
law 19003
subst 19002 6 8813 9590 19004
spec 5630 1 5631
subst 18919 128 6047 19006 18921
subst 18903 19000 18928 19005 19007
subst 18903 18928 18926 18999 19008
subst 18927 18901 18926 19009 18921
+ 18924 18932
+ 945 142
+ 19012 16955
= 19013 1
+ 64 127
+ 1 19015
+ 2060 19016
+ 1069 142
+ 5 19018
+ 945 19019
= 19020 1
+ 2060 19015
+ 1 19022
+ 945 19018
+ 5 19024
= 19025 8
+ 945 14959
+ 1069 8648
= 19027 19028
spec 17145 64 17146
spec 19029 127 19030
refl 19023
law 19032
subst 19026 19022 18925 19031 19033
spec 17145 1 17146
spec 16206 19015 19035
subst 19021 19023 18926 19034 19036
+ 127 18932
+ 2060 19038
+ 142 16955
+ 945 19040
= 19041 8648
= 19040 1
+ 127 64
+ 1 19044
+ 142 1069
+ 5 19046
= 19047 8
spec 5630 64 5631
refl 19045
law 19050
subst 19048 19044 19015 19049 19051
spec 14733 64 14734
subst 19043 19045 19016 19052 19053
refl 19039
law 19055
subst 19042 19038 19016 19054 19056
+ 19012 1
+ 945 143
= 19058 19059
+ 3597 5
+ 19061 1
= 19062 17141
all 19063
spec 23 2060 1985
spec 19064 127 19065
spec 19060 18932 19066
subst 19014 19039 19017 19057 19067
subst 19014 19017 18926 19037 19068
+ 18924 9173
+ 19012 18483
= 19071 19058
= 18483 1
= 18483 59
subst 19074 6 8813 9590 18877
subst 19073 18939 18932 18988 19075
refl 19070
law 19077
subst 19072 9173 18932 19076 19078
= 18899 18886
= 18898 1
= 18898 1620
subst 19082 6 8813 9590 18916
subst 19081 18940 18924 18973 19083
refl 18883
law 19085
subst 19080 18829 18924 19084 19086
subst 18900 19070 19011 19079 19087
subst 18900 19011 18926 19069 19088
subst 18900 18926 18901 19010 19089
subst 18900 18901 18884 18923 19090
mp 18885 18897 19091
mp 18857 18882 19092
mp 2047 1985 19093
intro 19094
gen 19095
mp 131 1985 19096
intro 19097
dne 19098
intro 19099
intro 19100
gen 19101
gen 19102
gen 19103
mp 242 18856 19104
intro 19105
+ 5 208
= 19107 0
= 208 0
imp 19108 19109
imp 232 19110
all 19111
= 8485 0
imp 19113 5133
ind 232
mp 19114 19115 5149
= 9 0
nz 8
law 19118
s 18
= 19120 1
+ 17 6
= 1 19122
addS 5 1
law 19124
refl 19107
law 19126
subst 19123 19107 9 19125 19127
subst 19121 19107 0 1985 19128
mp 19117 19119 19129
intro 19130
dne 19131
intro 19132
intro 19133
gen 19134
mp 19112 19116 19135
gen 19136
mp 234 19106 19137
intro 19138
spec 7711 1 7712
spec 3083 5 19140
spec 12866 1 12867
mp 123 19142 1985
mp 202 19143 1985
mp 201 19141 19144
mp 219 19145 1985
mp 8383 8384 19146
intro 19147
dne 19148
intro 19149
intro 19150
gen 19151
gen 19152
mp 230 19139 19153
intro 19154
mp 207 18103 1985
spec 1292 1 1985
+ 591 5
= 19158 1
= 1 148
refl 150
law 19161
subst 19160 150 17 1985 19162
subst 1501 17 150 19163 2040
= 19158 143
+ 51 6047
+ 127 208
+ 142 6
= 1 19168
= 19168 1
+ 127 246
+ 142 8813
= 19172 1
+ 51 128
+ 51 6395
= 19175 246
refl 19174
law 19177
subst 19176 128 6047 19006 19178
+ 142 246
+ 51 143
= 19180 19181
spec 14723 51 14724
spec 19182 1 19183
subst 19173 19174 19166 19179 19184
= 19168 143
refl 19167
law 19187
subst 19186 208 246 8508 19188
subst 19170 19171 19166 19185 19189
subst 19169 19167 19166 19190 19188
+ 8789 1
+ 8791 5
= 19193 1
+ 8791 1
= 19195 19181
spec 9097 127 9098
spec 19196 1 19197
subst 19194 19174 19166 19179 19198
= 19158 13
refl 695
law 19201
subst 19200 313 8789 8842 19202
subst 19159 19192 19166 19199 19203
subst 19159 19166 19167 19191 19204
subst 19165 208 5 7034 19205
subst 19159 150 17 19164 19206
mp 3074 19157 19207
intro 19208
mp 1294 1985 19209
intro 19210
gen 19211
mp 211 19156 19212
intro 19213
dne 19214
mp 3077 1985 19215
intro 19216
= 127 128
= 1 4620
refl 9578
law 19220
subst 19219 9578 17 17092 19221
subst 19218 0 1 5155 19222
subst 4876 25 5 1985 19223
mp 37 1985 19224
intro 19225
dne 19226
mp 3077 1985 19227
intro 19228
mp 207 19217 19229
intro 19230
dne 19231
mp 3077 1985 19232
intro 19233
gen 19234
mp 122 1985 19235
intro 19236
dne 19237
intro 19238
intro 19239
gen 19240
gen 19241
mp 226 19155 19242
intro 19243
= 8 183
imp 19245 89
all 19246
imp 19247 89
imp 1160 19248
all 19249
imp 221 19250
all 19251
imp 112 89
imp 19253 1479
all 19254
ind 221
mp 112 1985 5086
intro 19257
dne 19258
intro 19259
gen 19260
mp 19255 19256 19261
spec 189 17 7450
spec 7907 1 1985
imp 665 11801
spec 190 17 1985
spec 19265 1 19266
mp 136 19267 1985
subst 7591 208 5 7034 19268
mp 3077 1985 19269
intro 19270
mp 302 19264 19271
mp 294 19263 19272
subst 18471 208 5 7034 19273
mp 4149 1985 19274
intro 19275
gen 19276
mp 211 19156 19277
intro 19278
dne 19279
mp 19248 1985 19280
intro 19281
spec 112 6 1985
subst 9016 0 1 5155 19283
mp 19248 1985 19284
intro 19285
mp 207 19282 19286
intro 19287
dne 19288
intro 19289
gen 19290
intro 19291
gen 19292
mp 19252 19262 19293
mp 222 19244 19294
intro 19295
imp 19109 89
= 6 208
imp 19298 89
all 19299
imp 19300 89
imp 19297 19301
imp 213 19302
all 19303
imp 5133 89
= 0 208
imp 19306 89
all 19307
imp 19308 89
imp 19305 19309
ind 213
mp 5133 1985 4250
intro 19312
dne 19313
intro 19314
mp 19310 19311 19315
= 208 208
spec 19299 1 1985
refl 208
law 19319
mp 19317 19318 19320
intro 19321
intro 19322
intro 19323
gen 19324
mp 19304 19316 19325
mp 214 19296 19326
intro 19327
mp 201 19141 1985
spec 125 1 1985
spec 124 5 19330
subst 1399 5 1 1985 3251
mp 1205 19331 19332
mp 219 19329 19333
mp 8383 8384 19334
intro 19335
intro 19336
gen 19337
gen 19338
mp 205 19328 19339
intro 19340
nz 1
law 19342
= 19107 5545
+ 1 6
= 19345 8485
= 6 0
imp 19346 19347
+ 1 183
= 19349 13
= 183 5
imp 19350 19351
all 19352
spec 46 208 1985
spec 19353 0 19354
spec 19348 5 19355
= 19122 1
= 1 9578
refl 5545
law 19359
subst 19358 5545 5 5547 19360
subst 16720 5 5545 19361 1985
+ 17 8813
= 19363 1
spec 9412 1 9418
subst 19364 9095 16717 16727 19365
= 19122 25
subst 19367 208 246 8508 19127
subst 19357 15720 16717 19366 19368
subst 19357 16717 7 16735 19369
subst 19357 7 5545 19362 19370
mp 19344 19356 19371
mp 19109 19343 19372
mp 89 1985 19373
intro 19374
gen 19375
mp 194 1985 19376
intro 19377
dne 19378
intro 19379
gen 19380
mp 197 19341 19381
intro 19382
spec 7704 1 1985
+ 313 5
= 19385 208
= 1 150
refl 25
law 19388
subst 19387 25 5 1985 19389
subst 1399 5 25 19390 3251
= 19385 1
+ 51 42
s 25
s 150
= 1 19395
= 19395 1
+ 42 51
+ 6012 51
= 19399 1
+ 1 9520
spec 15721 17 15723
+ 1 9421
+ 5 8824
= 19404 8
refl 19403
law 19406
subst 19405 9421 9520 17087 19407
+ 6012 1
= 19409 9414
spec 22 17 14290
spec 19410 51 19411
subst 19400 19403 19401 19408 19412
subst 19400 19401 19393 19402 19413
s 42
= 1 19399
+ 42 0
s 19417
+ 6012 0
s 19419
= 19420 208
add0 42
law 19422
refl 19418
law 19424
subst 19421 19417 42 19423 19425
addS 42 0
law 19427
subst 19400 19418 19415 19426 19428
refl 19398
law 19430
subst 19416 19398 19415 19429 19431
= 19395 208
refl 19394
law 19434
subst 19433 25 42 6050 19435
subst 19397 19415 19398 19432 19436
subst 19397 19398 19393 19414 19437
subst 19396 19394 19393 19438 19435
+ 8789 5
= 19440 1
+ 51 150
= 19442 246
refl 9411
law 19444
subst 19443 25 42 6050 19445
= 19192 19174
spec 9097 17 9098
spec 19447 1 19448
subst 19441 9411 19393 19446 19449
= 19385 13
refl 184
law 19452
subst 19451 183 9520 17102 19453
subst 19392 9533 19393 19450 19454
subst 19392 19393 19394 19439 19455
subst 19386 25 5 19391 19456
mp 185 19384 19457
intro 19458
mp 7706 1985 19459
intro 19460
gen 19461
mp 122 1985 19462
intro 19463
dne 19464
intro 19465
gen 19466
gen 19467
mp 191 19383 19468
intro 19469
spec 145 1 1985
+ 128 5
= 19472 18
= 6524 128
= 6395 127
imp 19474 19475
= 12022 8
= 12021 5
imp 19477 19478
all 19479
spec 40 128 1985
spec 19480 17 19481
spec 19476 5 19482
+ 6395 17
= 19484 1
+ 1 6012
+ 148 5
= 1 19487
= 19487 1
+ 6314 5
= 19490 1
+ 5 6047
spec 32 127 14583
+ 17 6395
= 19494 25
refl 9414
law 19496
subst 19495 128 6047 19006 19497
+ 6314 1
+ 17 143
= 19499 19500
spec 9432 127 9433
spec 19501 1 19502
subst 19491 9414 19492 19498 19503
subst 19491 19492 19486 19493 19504
= 19487 13
refl 174
law 19507
subst 19506 150 6012 6339 19508
subst 19489 19409 19486 19505 19509
subst 19488 174 19486 19510 19508
+ 6047 5
+ 18929 17
= 19513 1
+ 1 150
+ 5 148
= 19516 8
refl 19515
law 19518
subst 19517 150 6012 6339 19519
+ 18929 1
= 19521 14732
spec 22 127 14290
spec 19522 5 19523
subst 19514 19515 19486 19520 19524
= 19484 42
refl 19472
law 19527
subst 19526 128 6047 19006 19528
subst 19485 19512 19486 19525 19529
subst 19485 19486 174 19511 19530
subst 19485 174 18 1985 19531
mp 19473 19483 19532
mp 129 19471 19533
intro 19534
mp 147 1985 19535
intro 19536
gen 19537
mp 177 1985 19538
intro 19539
dne 19540
intro 19541
gen 19542
gen 19543
gen 19544
mp 182 19470 19545
intro 19546
= 8730 161
imp 19548 89
all 19549
imp 19550 89
= 8742 3902
imp 19552 89
all 19553
imp 19554 89
+ 2060 1620
+ 3902 19556
= 19557 161
spec 19553 19556 1985
+ 945 64
+ 8596 19560
= 19561 3415
= 1 14141
refl 505
law 19564
subst 19563 505 142 1985 19565
subst 4689 142 505 19566 11942
* 14141 5
+ 945 19568
+ 8596 19569
* 14141 1
= 19570 19571
= 1 6395
refl 128
law 19574
subst 19573 128 17 1985 19575
subst 1501 17 128 19576 2040
= 19570 1
+ 2060 3597
+ 3919 19579
+ 64 19580
* 505 128
* 14141 6395
= 1 19583
= 19583 1
+ 5 394
* 19586 6047
+ 17 542
* 19588 18929
= 19589 1
+ 64 2060
+ 3919 3597
+ 19591 19592
+ 1069 945
+ 5763 3607
+ 19594 19595
= 19596 1
+ 2060 19592
+ 64 19598
+ 945 19595
+ 1069 19600
= 19601 14959
+ 945 14222
+ 5763 8648
= 19603 19604
spec 17145 3919 17146
spec 19605 3597 19606
refl 19599
law 19608
subst 19602 19598 19580 19607 19609
+ 19594 1
= 19611 19028
spec 15073 2060 15074
spec 19612 19592 19613
subst 19597 19599 19581 19610 19614
* 5 6047
* 394 6047
+ 19616 19617
* 17 18929
* 542 18929
+ 19619 19620
= 19621 1
+ 19591 19617
+ 19594 19620
= 19624 19611
= 19620 1
+ 1588 3902
+ 3761 8596
= 19628 1
+ 3919 3902
+ 5763 8596
= 19631 14222
spec 14795 127 14796
refl 19630
law 19634
subst 19632 3902 3597 19633 19635
+ 1 8596
= 19628 19637
refl 19627
law 19639
subst 19638 1588 3919 14797 19640
subst 19629 19630 19592 19636 19641
* 542 8
+ 3761 2535
= 19643 19644
spec 6815 1 6816
spec 19645 127 19646
subst 19626 19627 19592 19642 19647
refl 19623
law 19649
subst 19625 19617 19592 19648 19650
+ 1 19620
= 19621 19652
= 19619 1
+ 59 2060
+ 69 945
= 19656 8649
refl 19655
law 19658
subst 19657 59 64 3331 19659
spec 14355 1 14356
spec 72 127 19661
subst 19654 19655 19591 19660 19662
refl 19618
law 19664
subst 19653 19616 19591 19663 19665
subst 19622 19623 19593 19651 19666
* 19588 1
+ 70 2535
= 19668 19669
* 150 1
+ 268 59
= 19671 19672
all 19673
spec 80 5 1985
spec 19674 394 19675
spec 19670 6047 19676
subst 19590 19618 19593 19667 19677
subst 19590 19593 19581 19615 19678
* 19586 128
* 19588 6395
= 19681 19668
refl 19680
law 19683
subst 19682 128 6047 19006 19684
* 1 6395
= 19583 19686
spec 6119 5 6120
refl 19582
law 19689
subst 19687 505 19586 19688 19690
subst 19585 19680 19587 19685 19691
subst 19585 19587 19581 19679 19692
subst 19584 19582 19581 19693 19690
+ 3919 2060
+ 64 19695
+ 3597 19696
+ 5763 945
+ 1069 19698
+ 3607 19699
= 19700 1
+ 3597 19695
+ 64 19702
+ 3607 19698
+ 1069 19704
= 19705 14959
= 19704 1
+ 3597 2060
+ 3919 19708
+ 3607 945
+ 5763 19710
= 19711 14222
+ 3607 1
+ 1 3607
= 19713 19714
spec 15 3597 1985
spec 19715 2060 19716
refl 19709
law 19718
subst 19712 19708 19579 19717 19719
+ 3607 14222
+ 5763 19713
= 19721 19722
+ 3710 8
+ 3710 1
+ 5 19725
= 19724 19726
all 19727
spec 34 3597 1985
spec 19728 3919 19729
spec 19723 2060 19730
subst 19707 19709 19580 19720 19731
refl 19703
law 19733
subst 19706 19702 19580 19732 19734
+ 3607 14959
+ 1069 19713
= 19736 19737
spec 19728 64 19729
spec 19738 19695 19739
subst 19701 19703 19581 19735 19740
* 505 1
+ 2060 19742
+ 3597 19743
+ 3607 19569
= 19745 19713
= 19569 1
+ 64 3919
+ 2060 19748
+ 1069 5763
+ 945 19750
= 19751 1
+ 2060 3919
+ 64 19753
+ 945 5763
+ 1069 19755
= 19756 14959
spec 8650 3919 8651
refl 19754
law 19759
subst 19757 19753 19695 19758 19760
spec 19029 3919 19030
subst 19752 19754 19696 19761 19762
= 19569 8648
= 19568 1
* 19586 1
* 19588 5
= 19767 1
+ 59 1588
+ 69 3761
= 19770 1
+ 64 1588
+ 1069 3761
= 19773 14959
refl 19772
law 19775
subst 19774 1588 3919 14797 19776
= 19770 6784
refl 19769
law 19779
subst 19778 59 64 3331 19780
subst 19771 19772 19748 19777 19781
spec 19670 1 19676
subst 19768 19769 19748 19782 19783
= 19568 64
refl 19742
law 19786
subst 19785 505 19586 19688 19787
subst 19765 19766 19748 19784 19788
refl 19743
law 19790
subst 19764 19742 19748 19789 19791
subst 19747 19749 19696 19763 19792
refl 19744
law 19794
subst 19746 19743 19696 19793 19795
+ 1 19569
= 19570 19797
+ 3902 19743
refl 19799
law 19800
subst 19798 3902 3597 19633 19801
subst 19578 19744 19697 19796 19802
subst 19578 19697 19581 19741 19803
subst 19578 19581 19582 19694 19804
subst 19572 128 17 19577 19805
subst 19562 505 142 19567 19806
mp 19558 19559 19807
intro 19808
mp 19555 1985 19809
intro 19810
gen 19811
mp 131 1985 19812
intro 19813
dne 19814
mp 19551 1985 19815
intro 19816
gen 19817
mp 146 1985 19818
intro 19819
dne 19820
intro 19821
intro 19822
gen 19823
gen 19824
gen 19825
gen 19826
mp 173 19547 19827
intro 19828
+ 394 127
+ 19830 1
= 19831 148
imp 19832 89
all 19833
imp 19834 89
+ 542 142
+ 19836 1
= 19837 19830
imp 19838 89
all 19839
imp 19840 89
+ 19830 8
= 19842 148
spec 19839 8 1985
+ 19836 18
= 19845 6047
+ 14141 1
= 19845 19847
= 19845 1
+ 127 394
+ 5 19850
+ 1 19851
+ 505 128
+ 14141 6395
= 1 19854
= 19854 1
+ 19586 6047
+ 19588 18929
= 19858 1
+ 1 19850
+ 5 19860
spec 32 19850 14583
+ 394 6047
+ 5 19863
+ 542 18929
+ 17 19865
= 19866 25
= 19865 1
+ 1 19830
+ 5 19836
= 19870 8
spec 6119 127 6120
refl 19869
law 19873
subst 19871 19830 19850 19872 19874
+ 549 8
+ 5 6248
= 19876 19877
all 19878
spec 34 394 1985
spec 19879 1 19880
spec 6003 127 19881
subst 19868 19869 19860 19875 19882
refl 19864
law 19884
subst 19867 19863 19860 19883 19885
+ 19588 1
+ 17 2640
= 19887 19888
spec 9432 394 9433
spec 19889 6047 19890
subst 19859 19864 19861 19886 19891
subst 19859 19861 19852 19862 19892
+ 19586 128
+ 19588 6395
= 19895 19887
refl 19894
law 19897
subst 19896 128 6047 19006 19898
+ 1 6395
= 19854 19900
refl 19853
law 19902
subst 19901 505 19586 19688 19903
subst 19856 19894 19857 19899 19904
subst 19856 19857 19852 19893 19905
subst 19855 19853 19852 19906 19903
+ 19850 13
+ 142 542
+ 19909 6463
= 19910 1
+ 1 19586
+ 127 19912
+ 5 19588
+ 142 19914
= 19915 1
+ 127 19586
+ 1 19917
+ 142 19588
+ 5 19919
= 19920 8
+ 142 25
= 19922 19500
spec 14723 5 14724
spec 19923 394 19924
refl 19918
law 19926
subst 19921 19917 19851 19925 19927
spec 14733 19586 14734
subst 19916 19918 19852 19928 19929
+ 394 13
+ 127 19931
+ 542 6463
+ 142 19933
= 19934 143
= 19933 1
+ 1 505
+ 5 14141
= 19938 8
refl 19937
law 19940
subst 19939 505 19586 19688 19941
spec 6003 5 19881
subst 19936 19937 19912 19942 19943
refl 19932
law 19945
subst 19935 19931 19912 19944 19946
+ 19909 1
+ 142 2640
= 19948 19949
= 6535 14720
all 19951
spec 23 127 1985
spec 19952 394 19953
spec 19950 13 19954
subst 19911 19932 19913 19947 19955
subst 19911 19913 19852 19930 19956
+ 19850 8
+ 19909 18
= 19959 19948
refl 19958
law 19961
subst 19960 8 13 6485 19962
+ 1 18
= 19845 19964
refl 19842
law 19966
subst 19965 19830 19850 19872 19967
subst 19849 19958 19908 19963 19968
subst 19849 19908 19852 19957 19969
subst 19849 19852 19853 19907 19970
subst 19848 128 17 19577 19971
subst 19846 505 142 19567 19972
mp 19843 19844 19973
intro 19974
mp 19841 1985 19975
intro 19976
gen 19977
mp 131 1985 19978
intro 19979
dne 19980
mp 19835 1985 19981
intro 19982
gen 19983
mp 146 1985 19984
intro 19985
dne 19986
intro 19987
intro 19988
gen 19989
gen 19990
gen 19991
gen 19992
mp 160 19829 19993
intro 19994
= 14731 17
spec 7890 8 1985
+ 394 18
= 19998 1
= 19998 13
= 1 12021
subst 20001 6395 127 1985 12162
subst 3290 127 6395 20002 11242
+ 1 18929
+ 12021 5
= 1 20005
= 20005 1
+ 12346 5
= 20008 1
+ 5 5629
spec 32 142 14583
+ 17 505
= 20012 25
spec 5755 1 5756
refl 14732
law 20015
subst 20013 143 5629 20014 20016
+ 12346 1
+ 17 2625
= 20018 20019
spec 9432 142 9433
spec 20020 1 20021
subst 20009 14732 20010 20017 20022
subst 20009 20010 20004 20011 20023
= 20005 13
spec 5755 5 5756
refl 6524
law 20027
subst 20025 6395 18929 20026 20028
subst 20007 19521 20004 20024 20029
subst 20006 6524 20004 20030 20028
+ 142 13
+ 394 6463
= 20033 1
+ 5 12021
= 20035 8
refl 19900
law 20037
subst 20036 6395 18929 20026 20038
spec 6004 1 6005
spec 14722 5 20040
subst 20034 19900 20004 20039 20041
= 19998 2625
refl 14731
law 20044
subst 20043 8 13 6485 20045
subst 19999 20032 20004 20042 20046
subst 19999 20004 6524 20031 20047
subst 20000 6395 127 20003 20048
subst 19999 128 17 19577 20049
mp 19996 19997 20050
intro 20051
mp 7892 1985 20052
intro 20053
gen 20054
mp 131 1985 20055
intro 20056
dne 20057
mp 13849 1985 20058
intro 20059
gen 20060
mp 131 1985 20061
intro 20062
dne 20063
intro 20064
intro 20065
gen 20066
gen 20067
gen 20068
mp 141 19995 20069
intro 20070
= 5545 1
spec 121 0 1985
= 9578 1
subst 20074 5 1 1985 5547
mp 20072 20073 20075
intro 20076
intro 20077
gen 20078
gen 20079
mp 126 20071 20080
intro 20081
= 8479 208
spec 115 51 1985
= 1 6
subst 20085 208 246 8508 19320
subst 8484 246 208 20086 8481
mp 20083 20084 20087
intro 20088
gen 20089
mp 118 20082 20090
intro 20091
spec 110 1 1985
mp 3 20093 4825
intro 20094
gen 20095
mp 113 20092 20096
intro 20097
= 8485 1
spec 105 0 1985
mp 20099 20100 8490
intro 20101
gen 20102
mp 108 20098 20103
intro 20104
* 1 0
= 20106 0
spec 100 0 1985
mul0 1
law 20109
mp 20107 20108 20110
intro 20111
gen 20112
mp 103 20105 20113
intro 20114
spec 95 1 1985
mp 56 20116 8501
intro 20117
gen 20118
mp 98 20115 20119
intro 20120
spec 90 51 1985
mp 53 20122 9117
intro 20123
gen 20124
mp 93 20121 20125
intro 20126
* 69 208
* 17 236
= 20128 20129
imp 84 20130
all 20131
* 59 0
* 5 20106
= 20133 20134
ind 84
* 69 0
= 20137 1
= 4609 70
= 1 5135
refl 20106
law 20141
subst 20140 20106 0 20110 20142
refl 5135
law 20144
subst 20139 0 20106 20143 20145
= 1 4609
mul0 5
law 20148
subst 20147 5135 0 20149 20145
subst 2033 5135 20134 20146 20150
mul0 59
law 20152
subst 20138 0 20134 20151 20153
mp 20135 20136 20154
* 378 6
= 20156 1
+ 82 69
* 378 5
+ 20159 378
= 20160 1
+ 83 69
+ 17360 378
= 20163 1
+ 59 5
* 17 20165
+ 69 17
* 127 20167
= 20168 268
= 1 18904
mulS 5 1
law 20171
refl 236
law 20173
subst 20170 236 20165 20172 20174
refl 20166
law 20176
subst 20169 20165 236 20175 20177
= 1 20168
* 127 818
+ 17360 268
= 20180 20181
spec 15138 59 15139
spec 20182 5 20183
subst 20179 20166 20162 20184 20177
subst 20164 20166 20129 20178 20185
= 20160 16533
refl 20158
law 20188
subst 20187 82 83 1985 20189
subst 20161 20162 20129 20186 20190
mulS 69 1
law 20192
subst 20157 20158 20129 20191 20193
intro 20194
gen 20195
mp 20132 20155 20196
gen 20197
gen 20198
mp 87 20127 20199
intro 20200
* 6495 5
= 20202 1
* 1 18
* 5 6495
= 20205 1
+ 3328 64
+ 2060 1069
= 20208 1
+ 70 64
+ 163 1069
= 20211 800
spec 66 1 1985
spec 65 5 20213
refl 20210
law 20215
subst 20212 64 59 20214 20216
= 20208 18982
spec 65 17 20213
refl 20207
law 20220
subst 20218 3328 70 20219 20221
subst 20209 20210 77 20217 20222
* 5 128
+ 2060 59
= 20224 20225
spec 73 17 9124
spec 20226 5 20227
subst 20206 20207 77 20223 20228
* 6495 1
* 1 6495
= 20230 20231
spec 66 18 1985
spec 20232 1 20233
subst 20203 20204 77 20229 20234
gen 20235
gen 20236
gen 20237
mp 81 20201 20238
intro 20239
* 17 19107
+ 69 235
= 20241 20242
imp 72 20243
all 20244
* 5 8485
+ 59 5135
= 20246 20247
ind 72
* 17 5545
= 20250 1
= 69 1
+ 59 0
+ 69 0
= 20254 818
refl 20253
law 20256
subst 20255 0 5135 20150 20257
= 1 20254
add0 59
law 20260
subst 20259 20253 59 20261 20257
subst 20252 20253 20247 20258 20262
= 20250 70
refl 20246
law 20265
subst 20264 8485 1 8490 20266
subst 20251 59 20247 20263 20267
mp 20248 20249 20268
* 127 19122
= 20270 1
* 17 9
* 127 19120
= 20273 1
+ 68 17
* 127 18
+ 20276 127
= 20277 1
+ 71 17
+ 378 163
+ 20280 127
= 20281 1
+ 70 17
+ 69 20283
+ 163 127
+ 378 20285
= 20286 787
mulS 17 1
law 20288
subst 18830 235 20283 20289 18832
refl 20284
law 20291
subst 20287 20283 235 20290 20292
+ 20280 1
+ 378 800
= 20294 20295
+ 4879 1
+ 751 8
= 20297 20298
all 20299
spec 23 69 1985
spec 20300 70 20301
spec 20296 17 20302
subst 20282 20284 20242 20293 20303
= 20277 6047
refl 20275
law 20306
subst 20305 68 71 1985 20307
subst 20278 20279 20242 20304 20308
mulS 17 8
law 20310
subst 20274 20275 20242 20309 20311
= 20270 268
refl 20241
law 20314
subst 20313 19107 9 19125 20315
subst 20271 20272 20242 20312 20316
intro 20317
gen 20318
mp 20245 20269 20319
gen 20320
gen 20321
mp 75 20240 20322
intro 20323
= 236 18121
imp 65 20325
all 20326
= 20106 48
ind 65
= 5135 1
subst 20330 0 48 11639 20110
mp 20328 20329 20331
= 18904 1
= 20167 1
+ 64 5
* 6 17
= 1 20336
spec 62 1 1985
spec 61 5 20338
refl 18121
law 20340
subst 20337 18121 20335 20339 20341
= 20167 42
refl 20165
law 20344
subst 20343 59 64 1985 20345
subst 20334 20335 18121 20342 20346
subst 20333 20165 18121 20347 20172
intro 20348
gen 20349
mp 20327 20332 20350
gen 20351
mp 67 20324 20352
intro 20353
* 6 208
+ 236 208
= 20355 20356
imp 61 20357
all 20358
+ 20106 0
= 18239 20360
ind 61
= 18243 1
+ 5135 0
= 1 20364
add0 20106
law 20366
refl 20360
law 20368
subst 20365 20360 20106 20367 20369
subst 2033 20106 20360 20370 20143
subst 20363 0 20360 20371 18247
mp 20361 20362 20372
* 183 6
= 20374 1
+ 11838 183
= 20376 1
+ 60 6
+ 69 5
+ 20379 183
= 20380 1
+ 60 5
s 20382
+ 20379 17
s 20384
= 20385 1
+ 20165 1
s 20387
+ 20167 5
s 20389
= 20390 1
+ 20165 208
+ 20167 6
= 20393 19345
refl 20392
law 20395
subst 20394 20165 236 20175 20396
= 1 20393
addS 20165 1
law 20399
subst 20398 20392 20388 20400 20396
subst 20391 20392 20356 20397 20401
= 20385 208
+ 20379 1
+ 818 5
= 20404 20405
+ 475 1
+ 787 5
= 20407 20408
all 20409
spec 29 59 1985
spec 20410 1 20411
spec 20406 5 20412
refl 20383
law 20414
subst 20403 20382 20387 20413 20415
subst 20386 20388 20356 20402 20416
addS 60 5
law 20418
subst 20381 20383 20356 20417 20419
= 20376 19349
subst 20421 58 60 1985 18363
subst 20377 20378 20356 20420 20422
mulS 6 1
law 20424
subst 20375 18361 20356 20423 20425
intro 20426
gen 20427
mp 20359 20373 20428
gen 20429
mp 63 20354 20430
intro 20431
* 51 208
= 20433 208
imp 56 20434
all 20435
* 51 0
= 20437 0
ind 56
mul0 51
law 20440
mp 20438 20439 20441
* 51 6
= 20443 1
+ 55 51
+ 8445 51
= 20446 1
+ 55 0
s 20448
+ 8445 0
s 20450
= 20451 1
subst 8500 55 1 1985 8503
= 20451 208
add0 55
law 20455
refl 20449
law 20457
subst 20454 20448 55 20456 20458
subst 20452 8469 208 20453 20459
addS 55 0
law 20461
subst 20447 20449 208 20460 20462
mulS 51 1
law 20464
subst 20444 20445 208 20463 20465
intro 20466
gen 20467
mp 20436 20442 20468
mp 57 20432 20469
intro 20470
= 9113 1
+ 20106 1
+ 5135 5
= 20474 1
= 20474 13
refl 20473
law 20477
subst 20476 20106 0 20110 20478
subst 20475 2 1 4825 20479
mulS 1 0
law 20481
subst 20472 20473 1 20480 20482
gen 20483
mp 54 20471 20484
intro 20485
* 0 208
= 20487 0
imp 49 20488
all 20489
= 1227 0
ind 49
mp 20491 20492 9267
* 0 6
= 20494 1
+ 48 0
+ 4828 0
= 20497 1
add0 48
law 20499
subst 20498 48 0 1985 20500
mulS 0 1
law 20502
subst 20495 20496 0 20501 20503
intro 20504
gen 20505
mp 20490 20493 20506
mp 50 20486 20507
intro 20508
= 128 25
imp 20510 2047
= 143 8
imp 20512 2051
all 20513
spec 40 17 1985
spec 20514 5 20515
spec 20511 1 20516
= 150 1
= 6012 1
spec 14 5 8480
subst 20519 13 8 20520 1985
subst 20518 42 8 20521 6050
mp 36 20517 20522
intro 20523
gen 20524
gen 20525
gen 20526
mp 47 20509 20527
intro 20528
+ 17 208
= 20530 19107
imp 20531 37
imp 38 20532
all 20533
= 5545 8485
imp 20535 119
ind 38
subst 20074 8485 1 8490 1985
subst 768 5545 1 20538 19361
intro 20539
mp 20536 20537 20540
= 19394 9
inj 25 8
law 20543
+ 127 6
= 20545 1
subst 20546 19107 9 19125 1985
= 1 20545
addS 17 1
law 20549
refl 20530
law 20551
subst 20548 20530 19394 20550 20552
subst 19397 20530 9 20547 20553
mp 20542 20544 20554
mp 36 1985 20555
intro 20556
intro 20557
gen 20558
mp 20534 20541 20559
gen 20560
gen 20561
mp 41 20529 20562
intro 20563
+ 127 18
= 20565 1
+ 6495 5
= 20567 1
+ 6463 1
+ 6589 1
= 20570 14986
spec 9432 17 9433
spec 20571 1 20572
= 20567 13
spec 6048 5 6049
refl 19
law 20576
subst 20574 18 6463 20575 20577
subst 20568 20569 31 20573 20578
= 1 20567
+ 6495 1
= 20581 14985
spec 15009 5 15010
spec 20582 1 20583
subst 20580 19 20 20584 20577
subst 20566 19 31 20579 20585
gen 20586
gen 20587
gen 20588
mp 35 20564 20589
intro 20590
+ 17 13
+ 150 17
= 1 20593
spec 15009 1 15010
spec 9431 5 20595
refl 26
law 20597
subst 20594 26 20592 20596 20598
= 20565 128
refl 20
law 20601
subst 20600 8 13 6485 20602
subst 20566 20592 26 20599 20603
subst 20568 20 26 20604 20584
gen 20605
gen 20606
gen 20607
mp 30 20591 20608
intro 20609
+ 18 208
+ 17 19107
= 20611 20612
imp 21 20613
all 20614
+ 8 0
+ 5 8485
= 20616 20617
ind 21
+ 18 0
= 20620 1
= 18 25
= 1 5545
refl 8485
law 20624
subst 20623 8485 1 8490 20625
refl 8
law 20627
subst 20622 1 8485 20626 20628
add0 8
law 20630
subst 20621 8 20617 20629 20631
mp 20618 20619 20632
+ 6495 6
= 20634 1
s 19
s 20567
= 20637 1
s 20
s 20565
= 20640 1
+ 17 9
+ 127 19120
= 20643 128
refl 20642
law 20645
subst 20644 9 19107 19128 20646
= 1 20643
addS 17 8
law 20649
subst 20648 20642 20639 20650 20646
subst 20641 20642 20612 20647 20651
= 20637 208
refl 20636
law 20654
subst 20653 19 20 1985 20655
subst 20638 20639 20612 20652 20656
addS 18 1
law 20658
subst 20635 20636 20612 20657 20659
intro 20660
gen 20661
mp 20615 20633 20662
gen 20663
gen 20664
mp 24 20610 20665
intro 20666
= 19107 16712
imp 14 20668
all 20669
= 8485 2
ind 14
= 1 6525
refl 2
law 20674
subst 20673 2 1 4825 20675
subst 20072 1 2 20676 8490
mp 20671 20672 20677
s 13
= 1 16715
spec 11 1 1985
spec 10 5 20681
subst 20680 16712 20679 20682 16740
= 19120 208
refl 9
law 20685
subst 20684 8 13 1985 20686
subst 19121 20679 16712 20683 20687
subst 19357 9 16712 20688 19125
intro 20689
gen 20690
mp 20670 20678 20691
gen 20692
mp 16 20667 20693
intro 20694
+ 6 208
s 19107
= 20696 20697
imp 10 20698
all 20699
+ 208 0
= 20701 8486
ind 10
+ 6 0
= 20704 1
subst 19298 1 8485 20626 19320
add0 208
law 20707
subst 20705 208 8486 20706 20708
mp 20702 20703 20709
+ 183 6
= 20711 1
s 7
s 16718
= 20714 1
s 9
s 19120
= 20717 208
refl 20716
law 20719
subst 20718 9 19107 19128 20720
= 20714 208
refl 20713
law 20723
subst 20722 7 9 1985 20724
subst 20715 20716 20697 20721 20725
addS 6 1
law 20727
subst 20712 20713 20697 20726 20728
intro 20729
gen 20730
mp 20700 20710 20731
gen 20732
mp 12 20695 20733
intro 20734
+ 0 208
= 20736 208
imp 3 20737
all 20738
= 9262 0
ind 3
mp 20740 20741 9264
+ 0 6
= 20743 1
s 2
s 6525
= 20746 208
refl 20745
law 20748
subst 20747 2 1 1985 20749
addS 0 1
law 20751
subst 20744 20745 208 20750 20752
intro 20753
gen 20754
mp 20739 20742 20755
mp 4 20735 20756"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 10 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))))))))))))) :=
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
