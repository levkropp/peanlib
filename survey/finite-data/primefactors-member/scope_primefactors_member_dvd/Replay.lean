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
imp 391 10
imp 283 392
imp 393 10
imp 394 10
imp 81 395
imp 396 10"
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
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
imp 750 191
+ 148 1
= 770 127
imp 771 89
imp 756 772
imp 773 89
imp 774 89
all 775
imp 776 89
imp 493 777
imp 778 89
imp 769 779
imp 780 89
imp 781 104
imp 768 782
all 783
all 784
all 785
all 786
+ 69 1
= 788 112
imp 789 89
imp 423 790
imp 791 89
imp 792 768
all 793
all 794
all 795
all 796
= 770 17
imp 798 89
imp 756 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 493 804
imp 805 89
imp 769 806
imp 807 89
= 70 5
imp 808 809
imp 242 810
all 811
all 812
all 813
s 51
+ 815 1
* 51 512
s 817
= 816 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 51
= 519 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
* 51 127
s 832
= 816 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 51
= 364 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
* 283 512
s 847
= 169 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 17
= 519 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
= 665 512
imp 862 89
all 863
imp 864 89
v n9
* 283 866
s 867
= 169 868
imp 869 89
all 870
imp 871 89
v n10
* 1 868
+ 874 17
= 873 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 872 880
imp 881 89
* 283 519
s 883
= 7 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 5
= 690 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 751 750
* 17 112
+ 899 1
= 900 5
imp 901 89
imp 423 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 225 907
imp 908 89
imp 898 909
imp 910 89
imp 809 89
all 912
imp 913 89
* 17 127
s 915
+ 916 1
s 563
v n11
* 918 919
s 920
= 917 921
imp 922 89
all 923
imp 924 89
v n12
* 1 921
+ 927 915
= 926 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 925 933
imp 934 89
* 918 866
s 936
= 7 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 5
= 873 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 950 89
imp 935 951
imp 952 89
imp 953 89
imp 914 954
imp 955 89
imp 956 89
imp 911 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 897 965
imp 882 966
imp 865 967
all 968
all 969
all 970
imp 971 104
imp 624 972
imp 861 973
imp 846 974
imp 831 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
* 51 364
s 984
= 816 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 51
= 512 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
= 7 381
imp 999 89
all 1000
imp 1001 89
* 1 381
+ 1003 5
= 512 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1002 1009
imp 1010 89
* 283 690
s 1012
= 169 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 17
= 866 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
= 7 848
imp 1027 89
all 1028
imp 1029 89
+ 853 5
= 519 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1030 1036
imp 1037 89
* 5 17
s 1039
+ 1040 1
s 283
* 1042 690
s 1043
= 1041 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 1039
= 866 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
imp 1038 1057
imp 1026 1058
imp 720 1059
all 1060
all 1061
all 1062
= 169 127
imp 1064 89
all 1065
imp 1066 89
imp 1011 416
imp 1067 1068
all 1069
all 1070
imp 1063 1071
imp 1011 1072
imp 998 1073
all 1074
all 1075
all 1076
all 1077
all 1078
all 1079
imp 1080 89
imp 983 1081
imp 1082 89
hyp
mp 716 1084 1084
mp 983 1084 1084
mp 1080 1086 1084
intro 1087
mp 1083 1085 1088
intro 1089
intro 1090
imp 699 416
imp 1067 1092
all 1093
all 1094
imp 699 1095
all 1096
imp 264 1097
all 1098
imp 528 416
imp 511 1100
all 1101
all 1102
imp 1038 1103
= 25 17
imp 1105 89
all 1106
imp 1107 89
spec 1098 5 1084
spec 92 5 1084
mp 1108 1109 1110
spec 1104 1 1111
mp 1011 1112 1084
intro 1113
s 168
* 1115 519
s 1116
= 7 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 5
= 690 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
= 169 561
imp 1131 89
all 1132
imp 1133 89
imp 1134 1092
all 1135
all 1136
imp 1130 1137
all 1138
imp 423 1139
imp 1098 1140
all 1141
= 2 17
imp 1143 89
all 1144
imp 1145 89
= 7 818
imp 1147 89
all 1148
imp 1149 89
+ 823 5
= 519 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1150 1156
imp 1157 89
= 169 0
imp 1159 89
all 1160
imp 1161 89
imp 1162 1100
all 1163
all 1164
imp 1158 1165
all 1166
imp 1146 1167
ind 1098
= 169 17
imp 1170 89
all 1171
imp 1172 89
spec 181 5 1084
= 665 0
imp 1175 89
all 1176
imp 1177 89
= 665 5
imp 1179 89
all 1180
imp 1181 89
imp 97 1182
imp 1178 1183
= 562 17
imp 1185 89
all 1186
imp 1187 89
= 562 5
imp 1189 89
all 1190
imp 1191 89
imp 108 1192
imp 1188 1193
all 1194
spec 125 6 1084
spec 1195 0 1196
spec 1184 5 1197
mp 1162 1198 1084
spec 97 5 1084
mp 1146 1199 1200
mp 1173 1174 1201
intro 1202
dne 1203
intro 1204
intro 1205
gen 1206
gen 1207
intro 1208
gen 1209
intro 1210
mp 1168 1169 1211
* 563 873
s 1213
= 7 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 5
= 919 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
imp 1227 89
all 1228
* 168 919
s 1230
= 7 1231
imp 1232 89
all 1233
imp 1234 89
* 1 1231
+ 1236 5
= 926 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1235 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n13
= 1248 318
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 307 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
all 1258
spec 335 866 1084
spec 1259 690 1260
spec 1247 112 1261
= 70 127
imp 1263 89
all 1264
imp 1265 89
s 512
* 1267 866
s 1268
= 7 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 5
= 873 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
all 1283
* 168 873
s 1285
= 7 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 5
= 919 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 926 318
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 307 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
all 1312
spec 335 690 1084
spec 1313 519 1314
spec 1302 127 1315
= 238 364
imp 1317 89
all 1318
imp 1319 89
= 112 364
imp 1321 89
* 127 1
= 1323 5
imp 1324 89
all 1325
imp 1326 89
+ 563 1
s 1267
* 1329 919
s 1330
= 1328 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 364
= 926 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
= 1041 1331
imp 1345 89
all 1346
imp 1347 89
+ 1336 1039
= 926 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
s 899
+ 1357 1
s 519
s 1359
* 1360 926
s 1361
= 1358 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 899
= 1248 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
= 7 1362
imp 1376 89
all 1377
imp 1378 89
+ 1367 5
= 1248 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
= 1039 1
imp 1387 1388
imp 1375 1389
s 690
s 1391
* 1392 1248
s 1393
= 169 1394
imp 1395 89
all 1396
imp 1397 89
v n14
* 1 1394
+ 1400 17
= 1399 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1398 1406
imp 1407 89
= 7 1394
imp 1409 89
all 1410
imp 1411 89
+ 1400 5
= 1399 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1412 1418
imp 1419 89
imp 1420 104
imp 1408 1421
all 1422
* 283 1399
s 1424
= 169 1425
imp 1426 89
all 1427
imp 1428 89
v n15
* 1 1425
+ 1431 17
= 1430 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1429 1437
imp 1438 89
= 7 1425
imp 1440 89
all 1441
imp 1442 89
+ 1431 5
= 1430 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1443 1449
imp 1450 89
imp 1451 104
imp 1439 1452
all 1453
all 1454
v n16
= 1456 462
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 460 1461
imp 1462 89
= 1456 617
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 616 1468
imp 1469 89
imp 1470 104
imp 1463 1471
all 1472
all 1473
all 1474
spec 630 919 1084
spec 1475 873 1476
spec 1455 563 1477
spec 1423 64 1478
spec 1390 127 1479
* 1267 919
s 1481
= 169 1482
imp 1483 89
all 1484
imp 1485 89
* 1 1482
+ 1487 17
= 926 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
+ 1267 1
= 1496 690
imp 1497 89
all 1498
imp 1499 89
+ 1359 1
= 1501 866
imp 1502 89
all 1503
imp 1504 89
* 1359 926
s 1506
= 665 1507
imp 1508 89
all 1509
imp 1510 89
* 1 1507
+ 1512 112
= 1248 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 1511 1518
imp 1519 89
* 1359 873
s 1521
= 7 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 5
= 919 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
* 5 112
s 1536
+ 1537 1
= 1538 1362
imp 1539 89
all 1540
imp 1541 89
+ 1367 1536
= 1248 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 1535 1550
imp 1520 1551
imp 1505 1552
+ 1391 1
= 1554 873
imp 1555 89
all 1556
imp 1557 89
* 1391 1248
s 1559
= 169 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 17
= 1399 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
* 1391 919
s 1574
= 7 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 5
= 926 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
= 1041 1394
imp 1589 89
all 1590
imp 1591 89
+ 1400 1039
= 1399 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
imp 1588 1600
imp 1573 1601
imp 1558 1602
all 1603
= 665 919
imp 1605 89
all 1606
imp 1607 89
* 283 926
s 1609
= 7 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 5
= 1248 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
* 1042 1399
s 1624
= 1041 1625
imp 1626 89
all 1627
imp 1628 89
* 1 1625
+ 1630 1039
= 1430 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1629 1636
imp 1637 89
imp 1623 1638
imp 1439 1639
imp 1608 1640
all 1641
all 1642
spec 1643 364 1084
spec 1604 5 1644
spec 1553 1 1645
mp 1500 1646 1084
mp 1495 1647 1084
mp 1282 1648 1084
mp 1356 1480 1649
mp 1344 1650 1084
* 1 17
= 70 1652
spec 66 5 1084
spec 1653 1 1654
= 1323 112
imp 1656 89
all 1657
imp 1658 89
= 1323 148
imp 1660 89
all 1661
imp 1662 89
imp 1659 1663
* 364 1
= 1665 17
imp 1666 89
all 1667
imp 1668 89
= 1665 69
imp 1670 89
all 1671
imp 1672 89
imp 1669 1673
all 1674
spec 249 17 1084
spec 1675 5 1676
spec 1664 1 1677
* 561 866
s 1679
= 665 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 112
= 873 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
= 562 512
imp 1694 89
all 1695
imp 1696 89
= 1328 519
imp 1698 89
all 1699
imp 1700 89
imp 1227 416
imp 1701 1702
= 169 690
imp 1704 89
all 1705
imp 1706 89
imp 1244 497
imp 1707 1708
all 1709
= 7 1507
imp 1711 89
all 1712
imp 1713 89
+ 1512 5
= 1248 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
= 169 866
imp 1723 89
all 1724
imp 1725 89
* 168 926
s 1727
= 7 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 5
= 1248 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
imp 1741 416
imp 1726 1742
all 1743
all 1744
imp 1722 1745
+ 512 1
= 1747 690
imp 1748 89
all 1749
imp 1750 89
= 1747 1267
imp 1752 89
all 1753
imp 1754 89
+ 519 1
= 1756 1359
imp 1757 89
all 1758
imp 1759 89
= 1501 5
imp 1761 89
all 1762
imp 1763 89
= 1756 5
imp 1765 89
all 1766
imp 1767 89
imp 1764 1768
imp 1760 1769
+ 690 1
= 1771 17
imp 1772 89
all 1773
imp 1774 89
= 1771 5
imp 1776 89
all 1777
imp 1778 89
imp 108 1779
imp 1775 1780
all 1781
spec 125 364 1084
spec 1782 563 1783
spec 1770 519 1784
spec 102 364 1084
mp 1755 1785 1786
mp 1500 1787 1084
mp 1751 1084 1788
spec 1746 5 1789
mp 1495 1790 1084
spec 1710 112 1791
spec 1703 17 1792
= 128 512
imp 1794 89
all 1795
imp 1796 89
+ 364 1
= 1798 5
imp 1799 89
all 1800
imp 1801 89
= 127 1
imp 1803 89
= 1328 5
imp 1805 89
all 1806
imp 1807 89
imp 1804 1808
imp 1802 1809
spec 210 112 1084
spec 1810 364 1811
= 562 1267
imp 1813 89
all 1814
imp 1815 89
= 1328 6
imp 1817 89
all 1818
imp 1819 89
imp 1820 1802
spec 252 112 1084
spec 1821 364 1822
mp 1816 1823 1084
mp 1797 1812 1824
mp 1322 1825 1084
mp 1697 1793 1826
mp 1693 1827 1084
mp 242 1678 1828
subst 1327 59 64 1655 1829
subst 1327 64 127 1651 1830
mp 1320 1084 1831
intro 1832
= 59 512
imp 1834 89
all 1835
imp 1836 89
= 1 112
= 665 1269
imp 1839 89
all 1840
imp 1841 89
+ 1274 112
= 873 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
imp 1842 1848
imp 1849 89
= 562 1522
imp 1851 89
all 1852
imp 1853 89
+ 1527 127
= 919 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1854 1860
imp 1861 89
= 112 1
imp 1535 1863
imp 1862 1864
= 169 1575
imp 1866 89
all 1867
imp 1868 89
+ 1580 17
= 926 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1869 1875
imp 1876 89
imp 1588 104
imp 1877 1878
all 1879
= 169 1610
imp 1881 89
all 1882
imp 1883 89
+ 1615 17
= 1248 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1623 104
imp 1892 1893
all 1894
all 1895
= 1399 462
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 460 1901
imp 1902 89
= 1399 617
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 616 1908
imp 1909 89
imp 1910 104
imp 1903 1911
all 1912
all 1913
all 1914
spec 630 866 1084
spec 1915 690 1916
spec 1896 364 1917
spec 1880 17 1918
spec 1865 1 1919
* 6 873
s 1921
= 562 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 127
= 919 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
subst 1935 112 364 1084 1084
mp 1850 1920 1936
mp 1282 1937 1084
refl 17
law 1939
subst 1838 17 1 1938 1940
= 64 64
= 59 1039
imp 1943 89
spec 1944 5 1084
refl 64
law 1946
mp 1942 1945 1947
intro 1948
subst 914 64 127 1651 1949
subst 1837 1 17 1941 1950
mp 1320 1084 1951
intro 1952
mp 1322 1833 1953
intro 1954
dne 1955
mp 1320 1084 1956
intro 1957
gen 1958
mp 1284 1316 1959
intro 1960
dne 1961
mp 1266 1084 1962
intro 1963
gen 1964
mp 1229 1262 1965
intro 1966
dne 1967
intro 1968
intro 1969
gen 1970
gen 1971
intro 1972
gen 1973
intro 1974
intro 1975
gen 1976
mp 1142 1212 1977
mp 1099 1114 1978
intro 1979
intro 1980
intro 1981
gen 1982
gen 1983
gen 1984
gen 1985
gen 1986
gen 1987
mp 1080 1091 1988
intro 1989
imp 897 104
imp 882 1991
all 1992
all 1993
imp 363 1994
all 1995
* 561 519
s 1997
= 665 1998
imp 1999 89
all 2000
imp 2001 89
* 1 1998
+ 2003 112
= 690 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2002 2009
imp 2010 89
* 561 364
s 2012
= 7 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 5
= 512 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
imp 2026 738
imp 2011 2027
* 563 690
s 2029
= 169 2030
imp 2031 89
all 2032
imp 2033 89
* 1 2030
+ 2035 17
= 866 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2034 2041
imp 2042 89
* 563 512
s 2044
= 7 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 5
= 519 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 104
imp 2043 2059
all 2060
= 113 112
imp 2062 89
all 2063
imp 2064 89
spec 1995 17 1084
spec 92 17 1084
mp 2065 2066 2067
spec 2061 5 2068
spec 2028 1 2069
mp 861 2070 1084
mp 624 2071 1084
intro 2072
* 1042 866
s 2074
= 169 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 17
= 873 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
* 1042 519
s 2089
= 7 2090
imp 2091 89
all 2092
imp 2093 89
* 1 2090
+ 2095 5
= 690 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
imp 2103 104
imp 2088 2104
all 2105
all 2106
imp 756 2107
imp 1995 2108
all 2109
= 2 112
imp 2111 89
all 2112
imp 2113 89
* 51 690
s 2115
= 169 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 17
= 866 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 1158 104
imp 2129 2130
all 2131
all 2132
imp 2114 2133
ind 1995
= 1 5
* 51 519
s 2137
= 169 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 17
= 690 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
= 7 2138
imp 2152 89
all 2153
imp 2154 89
+ 2143 5
= 690 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 104
imp 2151 2164
= 7 2116
imp 2166 89
all 2167
imp 2168 89
+ 2121 5
= 866 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
imp 2177 104
imp 2129 2178
all 2179
= 7 868
imp 2181 89
all 2182
imp 2183 89
+ 874 5
= 873 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 104
imp 882 2193
all 2194
all 2195
= 919 462
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 460 2201
imp 2202 89
= 919 617
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
imp 616 2208
imp 2209 89
imp 2210 104
imp 2203 2211
all 2212
all 2213
all 2214
spec 630 512 1084
spec 2215 364 2216
spec 2196 0 2217
spec 2180 1 2218
spec 2165 51 2219
mp 1158 2220 1084
mp 831 2221 1084
refl 1
law 2223
subst 2136 1 51 2222 2224
= 816 2116
imp 2226 89
all 2227
imp 2228 89
+ 2121 51
= 866 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
* 51 866
s 2238
= 665 2239
imp 2240 89
all 2241
imp 2242 89
* 1 2239
+ 2244 112
= 873 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
imp 2243 2250
imp 2251 89
= 7 2239
imp 2253 89
all 2254
imp 2255 89
+ 2244 5
= 873 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 738
imp 2252 2265
* 51 873
s 2267
= 169 2268
imp 2269 89
all 2270
imp 2271 89
* 1 2268
+ 2273 17
= 919 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2272 2279
imp 2280 89
= 7 2268
imp 2282 89
all 2283
imp 2284 89
+ 2273 5
= 919 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2285 2291
imp 2292 89
imp 2293 104
imp 2281 2294
all 2295
* 283 919
s 2297
= 169 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 17
= 926 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
= 7 2298
imp 2312 89
all 2313
imp 2314 89
+ 2303 5
= 926 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2315 2321
imp 2322 89
imp 2323 104
imp 2311 2324
all 2325
all 2326
= 1248 462
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 460 2332
imp 2333 89
= 1248 617
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 616 2339
imp 2340 89
imp 2341 104
imp 2334 2342
all 2343
all 2344
all 2345
spec 630 690 1084
spec 2346 519 2347
spec 2327 0 2348
spec 2296 5 2349
spec 2266 51 2350
mp 2129 2351 1084
mp 2237 2352 1084
subst 738 51 1 2225 2353
intro 2354
intro 2355
gen 2356
gen 2357
intro 2358
mp 2134 2135 2359
* 561 873
s 2361
= 7 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 5
= 919 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
imp 2375 89
all 2376
spec 1247 17 1261
* 563 866
s 2379
= 7 2380
imp 2381 89
all 2382
imp 2383 89
* 1 2380
+ 2385 5
= 873 2386
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
imp 2384 2391
imp 2392 89
imp 2393 89
all 2394
spec 1302 112 1315
= 112 17
* 1360 1248
s 2398
= 917 2399
imp 2400 89
all 2401
imp 2402 89
* 1 2399
+ 2404 915
= 1399 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2403 2410
imp 2411 89
* 1360 919
s 2413
= 7 2414
imp 2415 89
all 2416
imp 2417 89
* 1 2414
+ 2419 5
= 926 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2418 2425
imp 2426 89
imp 2427 89
imp 2412 2428
imp 2429 89
imp 2430 89
imp 914 2431
imp 2432 89
imp 2433 89
imp 911 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
* 563 919
s 2442
= 169 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 17
= 926 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
= 1328 690
imp 2457 89
all 2458
imp 2459 89
= 1496 866
imp 2461 89
all 2462
imp 2463 89
* 1267 926
s 2465
= 665 2466
imp 2467 89
all 2468
imp 2469 89
* 1 2466
+ 2471 112
= 1248 2472
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
imp 2470 2477
imp 2478 89
* 1267 873
s 2480
= 7 2481
imp 2482 89
all 2483
imp 2484 89
* 1 2481
+ 2486 5
= 919 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2485 2492
imp 2493 89
* 17 364
s 2495
+ 2496 1
* 1392 1399
s 2498
= 2497 2499
imp 2500 89
all 2501
imp 2502 89
* 1 2499
+ 2504 2495
= 1430 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2503 2510
imp 2511 89
* 1392 926
s 2513
= 7 2514
imp 2515 89
all 2516
imp 2517 89
* 1 2514
+ 2519 5
= 1248 2520
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
imp 2512 2528
imp 2529 89
imp 2530 89
imp 914 2531
imp 2532 89
imp 2533 89
imp 911 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2494 2542
imp 2479 2543
imp 2464 2544
= 1501 873
imp 2546 89
all 2547
imp 2548 89
* 1359 1248
s 2550
= 169 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 17
= 1399 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
* 1359 919
s 2565
= 7 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 5
= 926 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
s 866
s 2580
* 2581 1430
s 2582
= 917 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 915
= 1456 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
* 2581 1248
s 2597
= 7 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 5
= 1399 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2596 2612
imp 2613 89
imp 2614 89
imp 914 2615
imp 2616 89
imp 2617 89
imp 911 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2579 2626
imp 2564 2627
imp 2549 2628
all 2629
* 918 1456
s 2631
= 917 2632
imp 2633 89
all 2634
imp 2635 89
v n17
* 1 2632
+ 2638 915
= 2637 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2636 2644
imp 2645 89
* 918 1399
s 2647
= 7 2648
imp 2649 89
all 2650
imp 2651 89
* 1 2648
+ 2653 5
= 1430 2654
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
imp 2652 2659
imp 2660 89
imp 2661 89
imp 2646 2662
imp 2663 89
imp 2664 89
imp 914 2665
imp 2666 89
imp 2667 89
imp 911 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 1623 2676
imp 1439 2677
imp 1608 2678
all 2679
all 2680
spec 2681 127 1084
spec 2630 5 2682
spec 2545 1 2683
mp 2460 2684 1084
mp 2456 2685 1084
mp 2393 2686 1084
= 127 112
= 364 127
= 512 1
= 915 1
= 899 1
= 1328 2414
imp 2693 89
all 2694
imp 2695 89
+ 2419 364
= 926 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
= 169 2514
imp 2705 89
all 2706
imp 2707 89
+ 2519 17
= 1248 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2527 104
imp 2716 2717
= 169 2598
imp 2719 89
all 2720
imp 2721 89
+ 2603 17
= 1399 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 2611 104
imp 2730 2731
all 2732
spec 1455 1267 1477
spec 2733 1 2734
spec 2718 127 2735
mp 2427 2736 1084
mp 2704 2737 1084
= 1323 17
imp 2739 89
all 2740
imp 2741 89
= 112 0
imp 2743 191
= 732 17
imp 2745 89
imp 730 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 359 2751
imp 2752 89
imp 2744 2753
imp 2754 89
= 238 5
imp 2755 2756
imp 2742 2757
all 2758
spec 813 5 1084
spec 2759 1 2760
spec 811 17 2761
mp 914 2762 1084
mp 911 2763 1084
subst 2692 1 127 2738 2764
= 70 899
= 1 127
= 665 2566
imp 2768 89
all 2769
imp 2770 89
+ 2571 112
= 926 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
= 562 2551
imp 2780 89
all 2781
imp 2782 89
+ 2556 127
= 1399 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
* 1391 1399
s 2792
= 1328 2793
imp 2794 89
all 2795
imp 2796 89
* 1 2793
+ 2798 364
= 1430 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2797 2804
imp 2805 89
* 1391 926
s 2807
= 7 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 5
= 1248 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
imp 2821 1803
imp 2806 2822
* 2580 1430
s 2824
= 169 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 17
= 1456 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
* 2580 1248
s 2839
= 7 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 5
= 1399 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 104
imp 2838 2854
all 2855
= 1756 873
imp 2857 89
all 2858
imp 2859 89
= 1771 1391
imp 2861 89
all 2862
imp 2863 89
= 1554 5
imp 2865 89
all 2866
imp 2867 89
imp 2868 1779
imp 2864 2869
+ 866 1
= 2871 17
imp 2872 89
all 2873
imp 2874 89
= 2871 5
imp 2876 89
all 2877
imp 2878 89
imp 108 2879
imp 2875 2880
all 2881
spec 125 512 1084
spec 2882 1267 2883
spec 2870 866 2884
spec 102 512 1084
mp 1760 2885 2886
mp 2549 2887 1084
mp 2860 1084 2888
spec 2856 112 2889
spec 2823 17 2890
mp 2791 2891 1084
mp 2779 2892 1084
refl 112
law 2894
subst 2767 112 17 2893 2895
refl 1039
law 2897
subst 2766 17 112 2896 2898
subst 2691 1039 127 2765 2899
= 1496 2399
imp 2901 89
all 2902
imp 2903 89
+ 2404 512
= 1399 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2911 89
= 1501 2499
imp 2913 89
all 2914
imp 2915 89
+ 2504 519
= 1430 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
= 7 2499
imp 2925 89
all 2926
imp 2927 89
+ 2504 5
= 1430 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 2936 2690
imp 2924 2937
= 169 2583
imp 2939 89
all 2940
imp 2941 89
+ 2588 17
= 1456 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
= 7 2583
imp 2951 89
all 2952
imp 2953 89
+ 2588 5
= 1456 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 104
imp 2950 2963
all 2964
* 283 1456
s 2966
= 169 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 17
= 2637 2973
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
= 2637 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 104
imp 2980 2993
all 2994
all 2995
v n18
= 2997 462
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 460 3002
imp 3003 89
= 2997 617
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
imp 616 3009
imp 3010 89
imp 3011 104
imp 3004 3012
all 3013
all 3014
all 3015
spec 630 1248 1084
spec 3016 926 3017
spec 2996 1267 3018
spec 2965 364 3019
spec 2938 1536 3020
mp 2912 3021 1084
mp 2412 3022 1084
subst 2690 1536 127 2900 3023
intro 3024
mp 2427 1084 1084
intro 3026
intro 3027
mp 2429 1084 3028
intro 3029
dne 3030
mp 2427 3025 3031
intro 3032
mp 2412 1084 1084
intro 3034
intro 3035
mp 2429 1084 3036
intro 3037
dne 3038
mp 2412 3033 3039
intro 3040
mp 2430 1084 1084
intro 3042
intro 3043
mp 2432 1084 3044
intro 3045
dne 3046
mp 2430 3041 3047
intro 3048
mp 914 1084 1084
intro 3050
intro 3051
mp 2432 1084 3052
intro 3053
dne 3054
mp 914 3049 3055
intro 3056
mp 2433 1084 1084
intro 3058
intro 3059
mp 2435 1084 3060
intro 3061
dne 3062
mp 2433 3057 3063
intro 3064
mp 911 1084 1084
intro 3066
intro 3067
mp 2435 1084 3068
intro 3069
dne 3070
mp 911 3065 3071
intro 3072
mp 2436 3073 1084
mp 2689 1084 3074
intro 3075
gen 3076
mp 2438 1084 3077
intro 3078
dne 3079
mp 2688 1084 3080
intro 3081
gen 3082
mp 2441 2687 3083
intro 3084
dne 3085
mp 2397 1084 3086
intro 3087
gen 3088
mp 2395 2396 3089
intro 3090
dne 3091
mp 37 1084 3092
intro 3093
gen 3094
mp 2377 2378 3095
intro 3096
dne 3097
intro 3098
intro 3099
gen 3100
gen 3101
intro 3102
intro 3103
gen 3104
mp 2110 2360 3105
mp 1996 2073 3106
intro 3107
intro 3108
intro 3109
intro 3110
intro 3111
gen 3112
gen 3113
gen 3114
gen 3115
gen 3116
gen 3117
gen 3118
mp 983 1990 3119
intro 3120
= 148 17
imp 2743 89
= 146 1
= 146 1323
= 732 112
imp 3126 89
imp 730 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 359 3132
imp 3133 89
imp 2744 3134
imp 3135 89
imp 2743 751
= 147 112
imp 3138 89
imp 730 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 359 3144
imp 3145 89
imp 3137 3146
imp 3147 89
= 127 0
imp 3149 750
= 216 364
imp 3151 89
all 3152
imp 3153 89
= 7 512
imp 3155 89
all 3156
imp 3157 89
* 364 112
+ 3159 1
= 3160 127
imp 3161 89
imp 3158 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3154 3167
imp 3168 89
imp 3150 3169
imp 3170 89
imp 3149 191
* 364 5
+ 3173 1
= 3174 127
imp 3175 89
imp 3158 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3154 3181
imp 3182 89
imp 3172 3183
imp 3184 89
imp 3185 738
imp 3171 3186
= 364 0
imp 3188 751
= 216 512
imp 3190 89
all 3191
imp 3192 89
= 7 519
imp 3194 89
all 3195
imp 3196 89
* 512 17
+ 3198 1
= 3199 364
imp 3200 89
imp 3197 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3193 3206
imp 3207 89
imp 3189 3208
imp 3209 89
imp 3188 191
* 512 5
+ 3212 1
= 3213 364
imp 3214 89
imp 3197 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3193 3220
imp 3221 89
imp 3211 3222
imp 3223 89
imp 3224 104
imp 3210 3225
all 3226
= 757 512
imp 3228 89
imp 756 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 493 3234
imp 3235 89
imp 752 3236
imp 3237 89
= 770 512
imp 3239 89
imp 756 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 493 3245
imp 3246 89
imp 769 3247
imp 3248 89
imp 3249 104
imp 3238 3250
all 3251
all 3252
spec 786 17 1084
spec 3253 112 3254
spec 3227 5 3255
spec 3187 1 3256
mp 3148 3257 1084
+ 238 0
= 3259 17
imp 3260 89
imp 359 3261
imp 3262 89
imp 3149 751
* 364 17
+ 3265 1
= 3266 127
imp 3267 89
imp 3158 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3154 3273
imp 3274 89
imp 3264 3275
imp 3276 89
imp 3129 3277
imp 3178 3210
all 3279
= 788 364
imp 3281 89
imp 423 3282
imp 3283 89
imp 3284 3238
all 3285
all 3286
spec 796 17 1084
spec 3287 112 3288
spec 3280 1 3289
spec 3278 0 3290
= 0 112
imp 3292 89
= 2 127
imp 3294 89
all 3295
imp 3296 89
= 0 1
imp 3298 89
imp 3299 229
imp 97 3300
spec 210 0 1084
spec 3301 112 3302
spec 97 112 1084
mp 3297 3303 3304
refl 0
law 3306
subst 191 0 112 1084 3307
mp 2743 1084 3308
intro 3309
mp 3293 3305 3310
mp 359 1084 3311
+ 731 0
= 3313 1
* 1 112
= 1 731
* 1 127
= 1323 3317
spec 66 112 1084
spec 3318 1 3319
refl 238
law 3321
subst 3316 238 3315 3320 3322
+ 3315 0
add0 3315
law 3325
+ 1 0
= 3313 3327
refl 3259
law 3329
subst 3328 238 3315 3320 3330
subst 3314 3324 3315 3326 3331
subst 3314 3315 238 3323 3332
subst 3314 238 17 1084 3333
mp 3260 3312 3334
intro 3335
mp 3263 3291 3336
mp 3136 3258 3337
refl 148
law 3339
subst 3125 5 1 3338 3340
subst 3124 238 17 1084 3341
mp 3122 1084 3342
intro 3343
* 0 5
* 0 17
= 3346 1
= 3345 1
= 3345 64
subst 2767 112 0 1084 2895
refl 48
law 3351
subst 3349 0 112 3350 3352
subst 3348 238 17 1084 3353
= 1 3345
spec 49 1 1084
subst 3355 48 0 3356 3352
spec 49 5 1084
subst 3347 0 48 3357 3358
subst 3347 48 17 3354 3359
= 146 1652
subst 3361 112 0 1084 3340
subst 3124 3345 17 3360 3362
mp 3122 1084 3363
intro 3364
mp 3123 3344 3365
intro 3366
dne 3367
mp 3122 1084 3368
intro 3369
gen 3370
mp 241 1084 3371
intro 3372
dne 3373
intro 3374
intro 3375
gen 3376
gen 3377
gen 3378
mp 814 3121 3379
intro 3380
= 0 17
imp 229 3299
spec 189 0 1084
spec 3383 17 3384
= 216 168
imp 3386 89
all 3387
imp 3388 89
imp 186 229
imp 3389 3390
imp 108 229
imp 225 3392
all 3393
spec 125 51 1084
spec 3394 193 3395
spec 3391 17 3396
imp 97 220
spec 175 0 1084
spec 3398 1 3399
spec 97 1 1084
mp 97 3400 3401
mp 220 3397 3402
mp 423 1084 1084
intro 3404
intro 3405
mp 791 1084 3406
intro 3407
dne 3408
mp 423 3403 3409
mp 493 3385 3410
subst 1838 17 0 1084 1940
mp 3382 3411 3412
intro 3413
dne 3414
intro 3415
mp 752 1084 3416
spec 762 1 1084
mp 792 3418 1084
intro 3419
intro 3420
mp 765 3417 3421
intro 3422
intro 3423
gen 3424
gen 3425
gen 3426
gen 3427
mp 797 3381 3428
intro 3429
imp 750 89
mp 765 1084 1084
intro 3432
intro 3433
mp 767 1084 3434
intro 3435
dne 3436
imp 3382 89
spec 3301 17 3302
spec 97 17 1084
mp 2114 3439 3440
subst 191 0 17 1084 3307
mp 750 1084 3442
intro 3443
mp 3438 3441 3444
mp 493 3437 3445
= 147 364
imp 3447 89
imp 730 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 359 3453
imp 3454 89
imp 3137 3455
mp 3454 1084 1084
intro 3457
intro 3458
mp 3456 1084 3459
intro 3460
dne 3461
mp 359 3462 3311
imp 2397 187
+ 721 5
= 3465 364
imp 3466 89
imp 511 3467
imp 3468 89
* 364 127
+ 3470 17
= 3471 512
imp 3472 89
imp 865 3473
imp 3474 89
= 3160 512
imp 3476 89
imp 3158 3477
imp 3478 89
imp 2688 739
imp 3480 89
imp 3479 3481
imp 3475 3482
= 562 519
imp 3484 89
all 3485
imp 3486 89
* 512 364
+ 3488 112
= 3489 519
imp 3490 89
imp 3487 3491
imp 3492 89
= 3213 519
imp 3494 89
imp 3197 3495
imp 3496 89
= 364 5
imp 1863 89
imp 3498 3499
imp 3500 89
imp 3497 3501
imp 3493 3502
all 3503
= 665 690
imp 3505 89
all 3506
imp 3507 89
* 519 512
+ 3509 17
= 3510 690
imp 3511 89
imp 3508 3512
imp 3513 89
= 7 690
imp 3515 89
all 3516
imp 3517 89
* 519 5
+ 3519 1
= 3520 690
imp 3521 89
imp 3518 3522
imp 3523 89
= 512 5
imp 3525 739
imp 3526 89
imp 3524 3527
imp 3514 3528
all 3529
all 3530
= 665 866
imp 3532 89
all 3533
imp 3534 89
* 690 112
+ 3536 17
= 3537 866
imp 3538 89
imp 3535 3539
imp 3540 89
= 7 866
imp 3542 89
all 3543
imp 3544 89
* 690 5
+ 3546 1
= 3547 866
imp 3548 89
imp 3545 3549
imp 3550 89
imp 3551 741
imp 3541 3552
all 3553
all 3554
all 3555
= 722 873
imp 3557 89
imp 720 3558
imp 3559 89
= 732 873
imp 3561 89
imp 730 3562
imp 3563 89
imp 3564 741
imp 3560 3565
all 3566
all 3567
all 3568
all 3569
spec 748 364 1084
spec 3570 127 3571
spec 3556 112 3572
spec 3531 5 3573
spec 3504 17 3574
spec 3483 1 3575
mp 3469 3576 1084
mp 3450 3577 1084
mp 2397 1084 1084
intro 3579
intro 3580
mp 3464 3578 3581
intro 3582
dne 3583
intro 3584
mp 3447 1084 1084
intro 3586
intro 3587
mp 3449 1084 3588
intro 3589
dne 3590
mp 3447 3585 3591
intro 3592
mp 730 1084 1084
intro 3594
intro 3595
mp 3449 1084 3596
intro 3597
dne 3598
mp 730 3593 3599
intro 3600
mp 3450 3601 1084
mp 2397 1084 3602
intro 3603
gen 3604
mp 3452 3463 3605
intro 3606
dne 3607
intro 3608
mp 758 1084 1084
intro 3610
intro 3611
mp 760 1084 3612
intro 3613
dne 3614
mp 758 3609 3615
intro 3616
mp 756 1084 1084
intro 3618
intro 3619
mp 760 1084 3620
intro 3621
dne 3622
mp 756 3617 3623
intro 3624
mp 761 3625 1084
mp 37 1084 3626
intro 3627
gen 3628
mp 763 3446 3629
intro 3630
dne 3631
mp 104 1084 3632
intro 3633
mp 769 1084 1084
intro 3635
intro 3636
mp 780 1084 3637
intro 3638
dne 3639
mp 750 3640 1084
subst 2136 1 0 3641 2224
mp 752 1084 1084
intro 3643
intro 3644
mp 767 1084 3645
intro 3646
dne 3647
mp 750 3648 1084
subst 738 0 1 3642 3649
mp 104 1084 3650
intro 3651
mp 3431 3634 3652
intro 3653
dne 3654
intro 3655
intro 3656
gen 3657
gen 3658
gen 3659
gen 3660
mp 787 3430 3661
intro 3662
= 364 193
imp 3664 89
all 3665
spec 337 127 1084
= 216 283
imp 3668 89
all 3669
imp 3670 89
= 216 561
imp 3672 89
all 3673
imp 3674 89
imp 1192 229
imp 3675 3676
spec 3394 168 3395
spec 3677 127 3678
spec 3398 17 3399
mp 2114 3680 3440
mp 3671 3679 3681
mp 720 1084 1084
intro 3683
intro 3684
mp 725 1084 3685
intro 3686
dne 3687
mp 720 3682 3688
mp 3154 3667 3689
= 127 17
imp 737 89
imp 3691 3692
imp 3693 89
= 562 6
imp 3695 89
all 3696
imp 3697 89
* 193 127
+ 3699 112
= 3700 512
imp 3701 89
imp 3698 3702
imp 3703 89
* 193 17
+ 3705 5
= 3706 512
imp 3707 89
imp 173 3708
imp 3709 89
= 113 364
imp 3711 89
all 3712
imp 3713 89
= 1798 112
imp 3715 89
all 3716
imp 3717 89
= 1747 5
imp 3719 89
all 3720
imp 3721 89
= 8 512
imp 3723 89
all 3724
imp 3725 89
= 364 1
imp 3726 3727
imp 3722 3728
spec 214 127 1084
spec 3729 17 3730
= 665 168
imp 3732 89
all 3733
imp 3734 89
* 6 112
+ 3736 17
= 3737 519
+ 58 127
= 3739 519
imp 3740 363
imp 3738 3741
imp 3735 3742
= 562 283
imp 3744 89
all 3745
imp 3746 89
* 168 5
+ 3748 112
= 3749 690
* 168 1
+ 3751 364
= 3752 690
imp 3753 204
imp 3750 3754
imp 3747 3755
all 3756
= 1328 561
imp 3758 89
all 3759
imp 3760 89
* 283 5
+ 3762 127
= 3763 866
= 587 866
imp 3765 204
imp 3764 3766
imp 3761 3767
all 3768
all 3769
= 569 873
= 572 873
imp 3772 204
imp 3771 3773
imp 567 3774
all 3775
all 3776
all 3777
= 569 919
= 572 919
imp 3780 204
imp 3779 3781
imp 567 3782
all 3783
all 3784
all 3785
all 3786
spec 581 512 1084
spec 3787 1 3788
spec 3778 5 3789
spec 3770 112 3790
spec 3757 17 3791
spec 3743 127 3792
mp 173 3793 1084
mp 3707 3794 1084
mp 3701 3795 1084
mp 3718 3731 3796
= 1328 168
imp 3798 89
all 3799
imp 3800 89
* 6 364
+ 3802 127
= 3803 519
+ 58 17
= 3805 519
imp 3806 3726
imp 3804 3807
imp 3801 3808
= 1496 283
imp 3810 89
all 3811
imp 3812 89
+ 3748 364
= 3814 690
+ 3751 112
= 3816 690
imp 3817 204
imp 3815 3818
imp 3813 3819
all 3820
= 1501 561
imp 3822 89
all 3823
imp 3824 89
+ 3762 512
= 3826 866
imp 3827 3766
imp 3825 3828
all 3829
all 3830
spec 3778 112 3789
spec 3831 5 3832
spec 3821 127 3833
spec 3809 17 3834
mp 3698 3835 1084
mp 3701 3836 1084
mp 3707 3837 1084
mp 3714 3797 3838
mp 3691 1084 3839
+ 3699 5
= 3700 3841
+ 1 127
= 3843 42
imp 3844 3691
+ 1 364
= 3846 13
imp 3847 3498
all 3848
spec 46 112 1084
spec 3849 5 3850
spec 3845 3699 3851
= 3803 1
= 519 1
= 3737 3805
= 1 364
refl 127
law 3857
subst 3856 127 17 3839 3858
refl 3706
law 3860
subst 3855 17 127 3859 3861
= 1 3737
subst 3863 3706 512 1084 3861
subst 3854 3706 3841 3862 3864
subst 3853 512 3841 3865 1084
mp 3842 3852 3866
mp 737 3840 3867
intro 3868
intro 3869
mp 3707 1084 1084
intro 3871
intro 3872
mp 3709 1084 3873
intro 3874
dne 3875
mp 3707 3870 3876
intro 3877
mp 173 1084 1084
intro 3879
intro 3880
mp 3709 1084 3881
intro 3882
dne 3883
mp 173 3878 3884
intro 3885
+ 3315 17
= 3887 519
imp 3888 89
imp 1182 3889
imp 3890 89
subst 3891 364 193 1084 1084
mp 3710 3886 3892
intro 3893
mp 3701 1084 1084
intro 3895
intro 3896
mp 3703 1084 3897
intro 3898
dne 3899
mp 3701 3894 3900
intro 3901
mp 3698 1084 1084
intro 3903
intro 3904
mp 3703 1084 3905
intro 3906
dne 3907
mp 3698 3902 3908
intro 3909
* 1 364
+ 3911 127
= 3912 519
imp 3913 89
imp 1808 3914
imp 3915 89
subst 3916 364 193 1084 1084
mp 3704 3910 3917
mp 3694 1084 3918
intro 3919
gen 3920
mp 3666 3690 3921
intro 3922
dne 3923
intro 3924
intro 3925
gen 3926
gen 3927
gen 3928
gen 3929
gen 3930
gen 3931
mp 749 3663 3932
intro 3933
imp 363 268
imp 229 3935
all 3936
+ 364 17
+ 3938 1
= 3939 5
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
imp 3937 3944
imp 3945 89
imp 3946 89
imp 229 3947
imp 3948 89
imp 3949 89
all 3950
+ 512 112
+ 3952 1
= 3953 5
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 271 3958
imp 3959 89
imp 3960 89
imp 229 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
spec 281 113 1084
spec 3966 5 3967
* 563 5
s 3969
= 562 3970
imp 3971 89
all 3972
imp 3973 89
* 1 3970
+ 3975 127
= 17 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 3974 3981
imp 3982 89
= 169 519
imp 3984 89
all 3985
imp 3986 89
* 168 690
s 3988
= 7 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 5
= 866 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
imp 4002 325
imp 3987 4003
all 4004
all 4005
imp 4006 89
imp 3983 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 699 650
imp 683 4016
all 4017
all 4018
imp 4019 89
all 4020
= 8 364
imp 4022 89
all 4023
imp 4024 89
imp 4025 268
imp 229 4026
all 4027
imp 4002 650
imp 3987 4029
all 4030
all 4031
imp 4032 89
all 4033
imp 4034 89
imp 3722 4035
imp 4028 4036
imp 229 4037
* 168 866
s 4039
= 7 4040
imp 4041 89
all 4042
imp 4043 89
* 1 4040
+ 4045 5
= 873 4046
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
imp 4044 4051
imp 4052 89
imp 4053 650
imp 511 4054
all 4055
all 4056
imp 4057 89
all 4058
imp 4059 89
imp 1768 4060
imp 271 4061
imp 229 4062
all 4063
= 919 521
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 518 4069
imp 4070 89
imp 4071 650
imp 511 4072
all 4073
all 4074
imp 4075 89
all 4076
imp 4077 89
imp 1779 4078
imp 271 4079
imp 229 4080
all 4081
all 4082
spec 663 127 1084
spec 4083 112 4084
spec 4064 17 4085
spec 4038 1 4086
mp 229 4087 1084
mp 3937 4088 1084
= 1798 3938
imp 4090 89
all 4091
imp 4092 89
= 1747 3952
imp 4094 89
all 4095
imp 4096 89
imp 3957 3722
imp 4097 4098
= 1756 17
imp 4100 89
all 4101
imp 4102 89
imp 108 1768
imp 4103 4104
all 4105
+ 127 5
spec 125 127 1084
spec 4106 4107 4108
spec 4099 1 4109
= 4107 4107
spec 4091 5 1084
refl 4107
law 4113
mp 4111 4112 4114
intro 4115
mp 4093 4110 4116
mp 3943 4117 1084
mp 1802 4089 4118
* 1267 5
s 4120
= 1328 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 364
= 17 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
imp 4053 325
imp 1707 4135
all 4136
all 4137
imp 4138 89
imp 4134 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
* 563 112
s 4148
= 562 4149
imp 4150 89
all 4151
imp 4152 89
* 1 4149
+ 4154 127
= 5 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4153 4160
imp 4161 89
= 127 1004
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 1002 4167
imp 4168 89
= 112 1004
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 1002 4174
imp 4175 89
imp 4169 4176
imp 3987 4177
all 4178
all 4179
imp 4180 89
imp 4162 4181
imp 4182 89
imp 4183 89
all 4184
imp 4025 416
imp 229 4186
all 4187
imp 3726 497
imp 229 4189
all 4190
* 1267 127
s 4192
= 169 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 17
= 5 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
= 364 521
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 518 4211
imp 4212 89
imp 4213 535
imp 1707 4214
all 4215
all 4216
imp 4217 89
imp 4206 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 264 4223
imp 4191 4224
imp 493 4225
imp 264 368
imp 229 4227
all 4228
= 169 384
imp 4230 89
all 4231
imp 4232 89
* 1 384
+ 4234 17
= 5 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
= 512 692
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 689 4247
imp 4248 89
= 112 692
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 689 4254
imp 4255 89
imp 4249 4256
imp 511 4257
all 4258
all 4259
imp 4260 89
imp 4242 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 363 4266
imp 4229 4267
imp 359 4268
all 4269
spec 551 1 1084
spec 550 5 4271
spec 4270 112 4272
spec 4226 17 4273
mp 225 4274 1084
mp 4188 4275 1084
= 3953 17
imp 4277 89
all 4278
imp 4279 89
= 113 3952
imp 4281 89
all 4282
imp 4283 89
+ 519 127
= 128 4285
imp 4286 89
all 4287
imp 4288 89
+ 4285 1
= 4290 5
imp 4291 89
all 4292
imp 4293 89
imp 4294 635
imp 4289 4295
= 1798 17
imp 4297 89
all 4298
imp 4299 89
imp 108 1802
imp 4300 4301
all 4302
spec 125 17 1084
spec 4303 3938 4304
spec 4296 5 4305
+ 17 364
= 4307 3938
spec 4282 364 1084
+ 1 112
= 113 4310
spec 15 17 1084
spec 4311 364 4312
mp 4308 4309 4313
intro 4314
mp 4284 4306 4315
mp 4280 4316 1084
mp 117 4276 4317
* 1359 5
s 4319
= 1496 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 512
= 17 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
imp 1299 325
imp 1726 4334
all 4335
all 4336
imp 4337 89
imp 4333 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
spec 4344 1 1084
imp 4002 4176
imp 3987 4348
all 4349
all 4350
imp 4351 89
imp 4162 4352
imp 4353 89
spec 4142 17 1084
mp 4162 1084 1084
= 364 1031
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
imp 1030 4361
imp 4362 89
= 127 1031
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 1030 4368
imp 4369 89
imp 4363 4370
imp 3508 4371
= 364 692
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 689 4377
imp 4378 89
imp 4249 4379
imp 1726 4380
all 4381
spec 4382 5 1084
spec 4372 1 4383
mp 3987 4384 1084
imp 2192 4363
imp 3508 4386
imp 1299 4249
imp 1726 4388
all 4389
spec 4390 5 1084
spec 4387 1 4391
mp 3987 4392 1084
mp 4002 4393 1084
mp 4169 4385 4394
intro 4395
intro 4396
gen 4397
gen 4398
mp 4351 4356 4399
intro 4400
mp 4354 4355 4401
intro 4402
mp 4144 4347 4403
intro 4404
intro 4405
mp 4180 1084 1084
intro 4407
intro 4408
mp 4182 1084 4409
intro 4410
dne 4411
mp 4180 4406 4412
intro 4413
intro 4356
intro 4415
mp 4182 1084 4416
intro 4417
dne 4418
mp 4162 4414 4419
intro 4420
mp 4183 4421 1084
mp 4346 1084 4422
intro 4423
gen 4424
mp 4185 4318 4425
intro 4426
dne 4427
mp 4147 1084 4428
intro 4429
gen 4430
mp 4021 4119 4431
intro 4432
dne 4433
intro 4434
mp 3943 1084 1084
intro 4436
intro 4437
mp 3945 1084 4438
intro 4439
dne 4440
mp 3943 4435 4441
intro 4442
mp 3937 1084 1084
intro 4444
intro 4445
mp 3945 1084 4446
intro 4447
dne 4448
mp 3937 4443 4449
intro 4450
mp 3946 1084 1084
intro 4452
intro 4453
mp 3948 1084 4454
intro 4455
dne 4456
mp 3946 4451 4457
intro 4458
mp 229 1084 1084
intro 4460
intro 4461
mp 3948 1084 4462
intro 4463
dne 4464
mp 229 4459 4465
intro 4466
mp 3949 4467 1084
mp 4015 1084 4468
intro 4469
gen 4470
mp 3951 3968 4471
intro 4472
dne 4473
gen 4474
gen 4475
gen 4476
gen 4477
mp 716 3934 4478
intro 4479
imp 699 4176
imp 1067 4481
all 4482
all 4483
imp 4484 89
all 4485
imp 4486 89
imp 264 4487
all 4488
spec 4488 5 1084
mp 1108 4490 1110
intro 4491
imp 1134 4481
all 4493
all 4494
imp 4495 89
all 4496
imp 4497 89
imp 423 4498
imp 4488 4499
all 4500
imp 1162 651
all 4502
all 4503
imp 4504 89
all 4505
imp 4506 89
imp 1146 4507
ind 4488
= 0 318
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 307 4514
imp 4515 89
imp 1011 4516
imp 1162 4517
all 4518
all 4519
spec 4505 0 1084
mp 4520 4521 1208
intro 4522
intro 4523
mp 4508 4509 4524
mp 264 1084 1084
= 169 563
imp 4527 89
all 4528
imp 4529 89
imp 4002 535
imp 4530 4531
all 4532
all 4533
imp 4534 89
all 4535
imp 4536 89
imp 1038 89
all 4538
imp 699 89
all 4540
imp 4541 89
= 866 318
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 307 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
all 4552
spec 335 364 1084
spec 4553 127 4554
spec 4542 5 4555
= 169 1267
imp 4557 89
all 4558
imp 4559 89
imp 4053 4256
imp 4560 4561
all 4562
all 4563
imp 4564 89
all 4565
imp 4566 89
= 169 2013
imp 4568 89
all 4569
imp 4570 89
+ 2018 17
= 5 4572
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4379 4256
imp 683 4580
all 4581
all 4582
imp 4583 89
imp 4579 4584
imp 4585 89
imp 4586 89
all 4587
imp 4025 1837
imp 229 4589
all 4590
= 169 2045
imp 4592 89
all 4593
imp 4594 89
+ 2050 17
= 5 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4595 4601
imp 4602 89
= 512 3995
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 3993 4608
imp 4609 89
= 112 3995
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 3993 4615
imp 4616 89
imp 4610 4617
imp 3987 4618
all 4619
all 4620
imp 4621 89
imp 4603 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4025 4627
imp 4591 4628
imp 3154 4629
= 59 519
imp 4631 89
all 4632
imp 4633 89
imp 264 4634
imp 229 4635
all 4636
= 169 884
imp 4638 89
all 4639
imp 4640 89
+ 889 17
= 5 4642
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
= 519 4046
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4044 4654
imp 4655 89
= 112 4046
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
imp 4044 4661
imp 4662 89
imp 4656 4663
imp 511 4664
all 4665
all 4666
imp 4667 89
imp 4649 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 3726 4673
imp 4637 4674
imp 3193 4675
all 4676
= 690 521
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
imp 518 4682
imp 4683 89
imp 4684 535
imp 511 4685
all 4686
all 4687
imp 4688 89
imp 507 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 264 4694
imp 500 4695
imp 493 4696
all 4697
all 4698
spec 551 5 1084
spec 4699 112 4700
spec 4677 17 4701
spec 4630 1 4702
mp 359 4703 1084
= 8 519
imp 4705 89
all 4706
imp 4707 89
imp 4708 1837
imp 229 4709
spec 4710 1 1084
mp 229 4711 1084
= 25 364
imp 4713 89
all 4714
imp 4715 89
imp 1802 108
imp 4716 4717
spec 125 1 1084
spec 124 112 4719
spec 4718 364 4720
mp 363 4721 1084
mp 1797 4722 1084
mp 3726 4712 4723
intro 4724
intro 4725
gen 4726
mp 371 4704 4727
= 1756 127
imp 4729 89
all 4730
imp 4731 89
= 25 690
imp 4733 89
all 4734
imp 4735 89
imp 1779 108
imp 4736 4737
spec 124 512 4719
spec 4738 112 4739
= 7 1998
imp 4741 89
all 4742
imp 4743 89
+ 2003 5
= 690 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
= 8 690
imp 4753 89
all 4754
imp 4755 89
imp 4752 4756
= 8 866
imp 4758 89
all 4759
imp 4760 89
imp 4002 4761
all 4762
= 873 318
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 307 4768
imp 4769 89
= 8 873
imp 4771 89
all 4772
imp 4773 89
imp 4770 4774
all 4775
all 4776
spec 556 512 1084
spec 4777 364 4778
spec 4763 17 4779
spec 4757 1 4780
mp 1038 4781 1084
mp 4708 4740 4782
mp 4732 4783 1084
mp 363 4728 4784
= 169 1359
imp 4786 89
all 4787
imp 4788 89
imp 1299 4617
imp 4789 4790
all 4791
all 4792
imp 4793 89
all 4794
imp 4795 89
spec 4794 1 1084
= 5 364
imp 4798 89
= 665 519
imp 4800 89
all 4801
imp 4802 89
= 7 1013
imp 4804 89
all 4805
imp 4806 89
+ 1018 5
= 512 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
= 127 4808
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4807 4820
imp 4821 89
imp 4815 4822
imp 4803 4823
= 364 4046
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4044 4829
imp 4830 89
imp 4656 4831
imp 1707 4832
all 4833
spec 4834 5 1084
spec 4824 1 4835
mp 683 4836 1084
* 283 873
s 4838
= 7 4839
imp 4840 89
all 4841
imp 4842 89
* 1 4839
+ 4844 5
= 919 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4843 4850
imp 4851 89
imp 4852 4815
imp 4803 4853
imp 1244 4656
imp 1707 4855
all 4856
spec 4857 5 1084
spec 4854 1 4858
mp 683 4859 1084
mp 4053 4860 1084
mp 4379 4837 4861
intro 4862
= 25 512
imp 4864 89
all 4865
imp 4866 89
imp 739 1182
imp 121 4868
spec 210 5 1084
spec 4869 364 4870
= 665 6
imp 4872 89
all 4873
imp 4874 89
imp 4875 121
spec 252 5 1084
spec 4876 364 4877
mp 4560 4878 1084
mp 4867 4871 4879
mp 4799 4880 1084
mp 683 4863 4881
mp 4256 1084 4882
intro 4883
* 6 690
s 4885
= 169 4886
imp 4887 89
all 4888
imp 4889 89
* 1 4886
+ 4891 17
= 127 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4890 4897
imp 4898 89
= 1 17
refl 5
law 4901
subst 4900 5 364 1084 4902
* 1359 690
s 4904
= 7 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 5
= 127 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
= 562 1269
imp 4919 89
all 4920
imp 4921 89
+ 1274 127
= 873 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
= 1328 1522
imp 4931 89
all 4932
imp 4933 89
+ 1527 364
= 919 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4934 4940
imp 4941 89
imp 1535 1803
imp 4942 4943
spec 1880 112 1918
spec 4944 1 4945
mp 4930 4946 1084
mp 1282 4947 1084
subst 4918 112 1 4948 1084
intro 4949
= 169 1922
imp 4951 89
all 4952
imp 4953 89
+ 1927 17
= 919 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4954 4960
imp 4961 89
= 1 512
refl 364
law 4964
subst 4963 364 5 4903 4965
subst 4962 5 364 4966 1084
mp 1282 4950 4967
subst 4899 364 5 4903 4968
mp 4256 1084 4969
intro 4970
mp 4799 4884 4971
intro 4972
dne 4973
intro 4974
intro 4975
gen 4976
gen 4977
mp 4564 4797 4978
intro 4979
intro 4980
mp 4583 1084 1084
intro 4982
intro 4983
mp 4585 1084 4984
intro 4985
dne 4986
mp 4583 4981 4987
intro 4988
mp 4579 1084 1084
intro 4990
intro 4991
mp 4585 1084 4992
intro 4993
dne 4994
mp 4579 4989 4995
intro 4996
mp 4586 4997 1084
mp 4796 1084 4998
intro 4999
gen 5000
mp 4588 4785 5001
intro 5002
dne 5003
mp 4567 1084 5004
intro 5005
gen 5006
mp 4539 4556 5007
intro 5008
dne 5009
mp 4537 1084 5010
intro 5011
gen 5012
mp 4486 4526 5013
intro 5014
dne 5015
intro 5016
= 25 168
imp 5018 89
all 5019
imp 5020 89
imp 186 108
imp 5021 5022
spec 124 193 4719
spec 5023 17 5024
spec 102 1 1084
mp 102 5025 5026
mp 423 5027 1084
mp 264 5017 5028
intro 5029
intro 5030
gen 5031
mp 4501 4525 5032
mp 4489 4492 5033
intro 5034
intro 5035
intro 5036
gen 5037
gen 5038
gen 5039
gen 5040
mp 664 4480 5041
intro 5042
+ 470 5
= 5044 364
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 616 5049
imp 5050 89
+ 470 17
= 5052 364
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 460 5057
imp 5058 89
= 665 2013
imp 5060 89
all 5061
imp 5062 89
* 2013 1
+ 5064 112
= 5065 512
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
+ 5064 5
= 5073 512
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 2017 5078
imp 5079 89
imp 5080 738
imp 5072 5081
* 2045 1
+ 5083 17
= 5084 519
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 4595 5089
imp 5090 89
+ 5083 5
= 5092 519
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 2049 5097
imp 5098 89
imp 5099 104
imp 5091 5100
all 5101
= 587 690
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 586 5107
imp 5108 89
= 289 690
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 287 5114
imp 5115 89
imp 5116 104
imp 5109 5117
all 5118
all 5119
spec 606 127 1084
spec 5120 302 5121
spec 5102 5 5122
spec 5082 1 5123
imp 2026 5080
* 514 1
+ 5126 5
= 5127 519
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 518 5132
imp 5133 89
imp 528 5134
all 5135
= 690 318
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 307 5141
imp 5142 89
= 309 690
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 307 5148
imp 5149 89
imp 5143 5150
all 5151
all 5152
spec 611 127 1084
spec 5153 112 5154
spec 5136 17 5155
spec 5125 5 5156
mp 469 5157 1084
mp 5059 5124 5158
spec 5125 1 5156
mp 624 5160 1084
mp 5051 5159 5161
intro 5162
intro 5163
gen 5164
gen 5165
gen 5166
gen 5167
gen 5168
mp 631 5043 5169
intro 5170
mp 307 1084 1084
intro 5172
intro 5173
mp 324 1084 5174
intro 5175
dne 5176
mp 307 1084 5177
mp 322 1084 1084
intro 5179
intro 5180
mp 324 1084 5181
intro 5182
dne 5183
spec 5054 1 1084
* 428 5
+ 5186 17
= 5187 1
subst 3856 127 318 1084 3858
= 5187 42
= 470 461
spec 66 303 1084
spec 5191 1 5192
refl 309
law 5194
subst 5190 308 317 5193 5195
subst 5188 318 127 5189 5196
mp 310 5185 5197
intro 5198
mp 5056 1084 5199
intro 5200
gen 5201
mp 321 5184 5202
intro 5203
dne 5204
mp 313 5178 5205
intro 5206
intro 5207
gen 5208
gen 5209
gen 5210
gen 5211
mp 612 5171 5212
intro 5213
imp 573 89
all 5215
+ 568 17
= 569 5217
= 3843 4310
imp 5219 2688
spec 3849 17 3850
spec 5220 568 5221
* 563 17
+ 5223 127
= 5224 1
* 563 1
+ 5226 112
+ 5223 112
= 5227 5228
imp 264 738
imp 121 5230
spec 214 5 1084
spec 5231 1 5232
= 665 563
imp 5234 89
all 5235
imp 5236 89
+ 3969 112
= 5238 512
+ 5226 127
= 5240 512
imp 5241 204
imp 5239 5242
imp 1816 5243
= 1328 1359
imp 5245 89
all 5246
imp 5247 89
+ 4120 127
= 5249 519
* 1267 1
+ 5251 364
= 5252 519
imp 5253 204
imp 5250 5254
imp 5248 5255
all 5256
= 1496 1391
imp 5258 89
all 5259
imp 5260 89
+ 4319 364
= 5262 690
* 1359 1
+ 5264 17
= 5265 690
imp 5266 204
imp 5263 5267
imp 5261 5268
all 5269
all 5270
= 562 2580
imp 5272 89
all 5273
imp 5274 89
* 1391 5
+ 5276 112
= 5277 866
* 1391 1
+ 5279 17
= 5280 866
imp 5281 204
imp 5278 5282
imp 5275 5283
all 5284
all 5285
all 5286
all 3778
spec 581 364 1084
spec 5288 127 5289
spec 5287 17 5290
spec 5271 112 5291
spec 5257 1 5292
spec 5244 5 5293
mp 5237 5294 1084
mp 573 5295 1084
mp 570 5296 1084
mp 108 5233 5297
= 1328 1267
imp 5299 89
all 5300
imp 5301 89
= 5224 512
= 5227 512
imp 5304 264
imp 5303 5305
imp 5302 5306
= 1496 1359
imp 5308 89
all 5309
imp 5310 89
+ 4120 364
= 5312 519
+ 5251 127
= 5314 519
imp 5315 204
imp 5313 5316
imp 5311 5317
all 5318
= 1501 1391
imp 5320 89
all 5321
imp 5322 89
+ 4319 512
= 5324 690
imp 5325 5267
imp 5323 5326
all 5327
all 5328
spec 5287 112 5290
spec 5329 17 5330
spec 5319 5 5331
spec 5307 1 5332
mp 567 5333 1084
mp 570 5334 1084
mp 573 5335 1084
mp 204 5298 5336
subst 4900 5 1 5337 4902
subst 2136 1 5 5338 2224
refl 5217
law 5340
subst 5229 5 1 5339 5341
= 1 5238
refl 572
law 5344
subst 5343 572 364 1084 5345
subst 2690 572 5217 5342 5346
subst 5225 364 5217 5347 1084
mp 5218 5222 5348
mp 2397 1084 5349
intro 5350
gen 5351
mp 5216 1084 5352
intro 5353
dne 5354
mp 37 1084 5355
intro 5356
gen 5357
mp 590 1084 5358
intro 5359
dne 5360
intro 5361
mp 598 1084 1084
intro 5363
intro 5364
mp 600 1084 5365
intro 5366
dne 5367
mp 598 5362 5368
intro 5369
mp 287 1084 1084
intro 5371
intro 5372
mp 600 1084 5373
intro 5374
dne 5375
mp 287 5370 5376
intro 5377
mp 601 5378 1084
intro 5379
mp 591 1084 1084
intro 5381
intro 5382
mp 593 1084 5383
intro 5384
dne 5385
mp 591 5380 5386
intro 5387
mp 586 1084 1084
intro 5389
intro 5390
mp 593 1084 5391
intro 5392
dne 5393
mp 586 5388 5394
intro 5395
mp 594 5396 1084
intro 5397
intro 5398
gen 5399
gen 5400
gen 5401
gen 5402
mp 607 5214 5403
intro 5404
s 5224
+ 5406 1
= 5407 5224
imp 5408 89
all 5409
imp 5410 89
spec 181 569 1084
+ 5238 1
= 5413 5224
imp 5414 89
all 5415
imp 5416 89
= 5407 5238
imp 5418 89
all 5419
imp 5420 89
* 1267 112
+ 5422 364
s 5423
+ 5424 1
* 1267 17
+ 5426 127
= 5425 5427
imp 5428 89
all 5429
imp 5430 89
+ 5427 1
= 5432 5
imp 5433 89
all 5434
imp 5435 89
= 5425 5
imp 5437 89
all 5438
imp 5439 89
imp 5436 5440
imp 5431 5441
* 1359 127
+ 5443 512
s 5444
+ 5445 1
= 5446 17
imp 5447 89
all 5448
imp 5449 89
= 5446 5
imp 5451 89
all 5452
imp 5453 89
imp 108 5454
imp 5450 5455
all 5456
s 569
spec 125 5458 1084
spec 5457 572 5459
spec 5442 569 5460
+ 5223 563
+ 5462 1
= 5463 5238
imp 5464 89
all 5465
imp 5466 89
= 5407 5462
imp 5468 89
all 5469
imp 5470 89
+ 5422 1267
= 5425 5472
imp 5473 89
all 5474
imp 5475 89
+ 5472 1
= 5477 5
imp 5478 89
all 5479
imp 5480 89
imp 5481 5440
imp 5476 5482
+ 568 561
spec 5457 5484 5459
spec 5483 572 5485
+ 5223 561
+ 5487 1
= 5488 5462
imp 5489 89
all 5490
imp 5491 89
= 5407 5487
imp 5493 89
all 5494
imp 5495 89
+ 5422 563
= 5425 5497
imp 5498 89
all 5499
imp 5500 89
+ 5497 1
= 5502 5
imp 5503 89
all 5504
imp 5505 89
imp 5506 5440
imp 5501 5507
+ 568 283
spec 5457 5509 5459
spec 5508 5484 5510
= 5458 5509
= 5406 1
imp 5513 5440
spec 110 5458 1084
spec 5514 5509 5515
= 1 5487
addS 568 112
law 5518
refl 5509
law 5520
subst 5517 5509 5458 5519 5521
mp 5512 5516 5522
mp 5496 5511 5523
+ 5223 1
= 5525 5223
imp 5526 89
all 5527
imp 5528 89
+ 5422 1
= 5530 5422
imp 5531 89
all 5532
imp 5533 89
+ 5422 5
= 5502 5535
imp 5536 89
all 5537
imp 5538 89
imp 1808 5539
imp 5534 5540
+ 5443 1
= 5542 5443
imp 5543 89
all 5544
imp 5545 89
+ 5443 17
+ 5547 1
+ 5443 5
= 5548 5549
imp 5550 89
all 5551
imp 5552 89
imp 108 5553
imp 5546 5554
all 5555
* 1391 364
+ 5557 1
= 5558 112
imp 5559 89
all 5560
imp 5561 89
+ 5557 17
+ 5563 1
= 5564 135
imp 5565 89
all 5566
imp 5567 89
imp 108 5568
imp 5562 5569
all 5570
all 5571
spec 144 568 1084
spec 5572 568 5573
spec 5556 283 5574
spec 5541 561 5575
spec 92 568 1084
mp 5529 5576 5577
mp 567 5578 1084
mp 5492 5524 5579
mp 5471 5486 5580
+ 3969 1
= 5582 5238
imp 5583 89
all 5584
imp 5585 89
= 5463 3969
imp 5587 89
all 5588
imp 5589 89
= 5477 5426
imp 5591 89
all 5592
imp 5593 89
+ 5426 1
= 5595 5
imp 5596 89
all 5597
imp 5598 89
imp 5599 5481
imp 5594 5600
+ 5443 1359
+ 5602 1
= 5603 17
imp 5604 89
all 5605
imp 5606 89
= 5603 5
imp 5608 89
all 5609
imp 5610 89
imp 108 5611
imp 5607 5612
all 5613
spec 125 5484 1084
spec 5614 571 5615
spec 5601 572 5616
* 563 168
+ 5618 1
= 5619 3969
imp 5620 89
all 5621
imp 5622 89
= 5463 5618
imp 5624 89
all 5625
imp 5626 89
* 1267 283
= 5477 5628
imp 5629 89
all 5630
imp 5631 89
+ 5628 1
= 5633 5
imp 5634 89
all 5635
imp 5636 89
imp 5637 5481
imp 5632 5638
* 561 6
spec 5614 5640 5615
spec 5639 571 5641
= 5484 5640
= 5462 1
imp 5644 5481
spec 110 5484 1084
spec 5645 5640 5646
= 1 5618
mulS 561 5
law 5649
refl 5640
law 5651
subst 5648 5640 5484 5650 5652
mp 5643 5647 5653
mp 5627 5642 5654
= 1328 563
imp 5656 89
all 5657
imp 5658 89
= 1496 1267
imp 5660 89
all 5661
imp 5662 89
= 5633 4120
imp 5664 89
all 5665
imp 5666 89
imp 1182 5667
imp 5663 5668
= 1501 1359
imp 5670 89
all 5671
imp 5672 89
* 1359 17
+ 5674 1
= 5675 4319
imp 5676 89
all 5677
imp 5678 89
imp 108 5679
imp 5673 5680
all 5681
= 1554 112
imp 5683 89
all 5684
imp 5685 89
* 1391 17
+ 5687 1
= 5688 148
imp 5689 89
all 5690
imp 5691 89
imp 108 5692
imp 5686 5693
all 5694
all 5695
spec 157 561 1084
spec 5696 561 5697
spec 5682 6 5698
spec 5669 1 5699
spec 92 561 1084
mp 5659 5700 5701
mp 186 5702 1084
mp 5623 5655 5703
mp 5590 5617 5704
= 572 572
spec 5584 17 1084
mp 5706 5707 5345
intro 5708
mp 5586 5705 5709
mp 5467 5581 5710
mp 5421 5461 5711
= 572 569
= 5238 1
imp 5714 5436
spec 110 572 1084
spec 5715 569 5716
= 1 5224
refl 569
law 5719
subst 5718 569 364 1084 5720
subst 5714 364 569 5721 1084
mp 5713 5717 5722
mp 5417 5712 5723
mp 5411 5412 5724
intro 5725
imp 204 89
spec 559 1 1084
spec 558 5 5728
mp 5727 5729 1084
mp 186 5726 5730
intro 5731
dne 5732
intro 5733
intro 5734
intro 5735
gen 5736
gen 5737
gen 5738
gen 5739
gen 5740
gen 5741
mp 582 5405 5742
intro 5743
imp 2136 89
spec 210 1 1084
spec 209 5 5746
imp 272 264
spec 206 5 1084
spec 5748 1 5749
mp 200 5750 1084
mp 204 5747 5751
imp 738 121
spec 110 5 1084
spec 5753 1 5754
subst 2136 1 5 1084 2224
mp 104 5755 5756
mp 108 1084 5757
intro 5758
mp 5745 5752 5759
intro 5760
gen 5761
gen 5762
mp 560 5744 5763
intro 5764
+ 5 317
= 5766 127
spec 4714 317 1084
* 5 428
+ 17 5769
= 5770 1
= 25 42
spec 15 5 1084
spec 5772 317 5773
subst 5771 318 127 5189 5774
mp 5767 5768 5775
intro 5776
mp 4716 1084 5777
intro 5778
gen 5779
mp 321 5184 5780
intro 5781
dne 5782
intro 5783
gen 5784
gen 5785
gen 5786
gen 5787
mp 557 5765 5788
intro 5789
s 3802
* 5791 1
* 2013 17
s 5793
= 5792 5794
imp 5795 89
all 5796
imp 5797 89
imp 756 5798
all 5799
imp 5800 89
all 5801
imp 204 368
imp 229 5803
all 5804
* 6 512
s 5806
* 5807 1
* 848 17
s 5809
= 5808 5810
imp 5811 89
all 5812
imp 5813 89
imp 423 5814
all 5815
imp 5816 89
all 5817
imp 5818 89
imp 5805 5819
imp 359 5820
spec 442 17 1084
spec 5821 5 5822
mp 493 5823 1084
mp 500 5824 1084
+ 2018 112
= 5 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5063 5831
imp 5832 89
imp 699 4256
imp 683 5834
all 5835
all 5836
imp 5837 89
imp 5833 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
s 5186
* 427 364
+ 5845 17
* 5844 5846
+ 364 5847
= 5848 462
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 460 5853
imp 5854 89
* 2045 112
s 5856
* 2044 519
+ 5858 127
* 5857 5859
+ 519 5860
= 5861 521
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 518 5866
imp 5867 89
imp 528 5868
imp 511 5869
all 5870
all 5871
imp 5872 89
imp 5855 5873
imp 5874 89
s 308
* 302 127
+ 5877 5
* 5876 5878
+ 127 5879
spec 5841 5880 1084
= 25 427
imp 5882 89
all 5883
imp 5884 89
imp 121 4875
spec 175 5 1084
spec 5886 302 5887
= 128 427
imp 5889 89
all 5890
imp 5891 89
= 25 127
imp 5893 89
all 5894
imp 5895 89
imp 1802 121
imp 3714 5897
= 128 17
imp 5899 89
all 5900
imp 5901 89
imp 108 635
imp 5902 5903
all 5904
spec 125 5 1084
spec 5905 112 5906
spec 5898 302 5907
mp 5896 5908 1084
+ 832 1
= 5910 427
imp 5911 89
all 5912
imp 5913 89
= 128 832
imp 5915 89
all 5916
imp 5917 89
= 1798 984
imp 5919 89
all 5920
imp 5921 89
+ 984 1
= 5923 5
imp 5924 89
all 5925
imp 5926 89
imp 5927 1802
imp 5922 5928
= 1747 17
imp 5930 89
all 5931
imp 5932 89
imp 108 3722
imp 5933 5934
all 5935
* 51 112
spec 125 112 1084
spec 5936 5937 5938
spec 5929 302 5939
= 112 5937
imp 1803 1802
spec 110 112 1084
spec 5942 5937 5943
= 1 832
spec 56 112 1084
refl 5937
law 5947
subst 5945 5937 112 5946 5948
mp 5941 5944 5949
mp 5918 5940 5950
= 128 127
imp 5952 89
all 5953
imp 5954 89
= 5923 568
imp 5956 89
all 5957
imp 5958 89
imp 1802 5959
imp 3675 5960
= 216 563
imp 5962 89
all 5963
imp 5964 89
* 51 17
+ 5966 1
= 5967 3969
imp 5968 89
all 5969
imp 5970 89
imp 108 5971
imp 5965 5972
all 5973
= 5967 148
imp 5975 89
all 5976
imp 5977 89
imp 108 5978
imp 493 5979
all 5980
all 5981
spec 157 51 1084
spec 5982 168 5983
spec 5974 112 5984
spec 5961 112 5985
spec 220 17 1084
mp 3671 5986 5987
spec 92 112 1084
mp 5955 5988 5989
mp 5914 5951 5990
mp 5892 5909 5991
mp 5885 5888 5992
mp 460 1084 5993
* 1 5878
+ 5995 127
* 5996 303
+ 5997 5
= 5880 5998
spec 5850 5996 1084
s 470
* 6001 5846
+ 364 6002
* 1 5846
+ 6004 364
* 6005 428
+ 6006 17
= 6003 6007
s 5064
* 2012 512
+ 6010 5
* 6009 6011
+ 512 6012
* 1 6011
+ 6014 512
* 6015 2013
+ 6016 5
= 6013 6017
all 6018
s 5083
* 2044 17
+ 6021 5
* 6020 6022
+ 17 6023
* 1 6022
+ 6025 17
* 6026 2045
+ 6027 5
= 6024 6028
all 6029
all 6030
spec 455 302 1084
spec 6031 127 6032
spec 6019 5 6033
spec 6008 1 6034
mp 5999 6000 6035
intro 6036
mp 5852 5994 6037
intro 6038
mp 5855 1084 6039
= 5126 5860
imp 6041 89
all 6042
imp 6043 89
= 690 4642
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 4641 6049
imp 6050 89
* 884 1
= 6052 5
imp 6053 89
all 6054
imp 6055 89
+ 690 5
= 6057 4642
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 4641 6062
imp 6063 89
imp 6056 6064
imp 6051 6065
+ 6010 112
* 5794 6067
* 561 690
s 6069
= 169 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 17
= 866 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
* 6070 1
= 6084 5
imp 6085 89
all 6086
imp 6087 89
+ 866 5
= 6089 6076
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6074 6094
imp 6095 89
imp 6088 6096
imp 6083 6097
all 6098
* 868 1
= 6100 5
imp 6101 89
all 6102
imp 6103 89
+ 873 5
= 6105 875
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 872 6110
imp 6111 89
imp 6104 6112
imp 882 6113
all 6114
all 6115
+ 919 5
= 6117 462
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 460 6122
imp 6123 89
imp 474 6124
imp 2203 6125
all 6126
all 6127
all 6128
spec 488 512 1084
spec 6129 364 6130
spec 6116 5 6131
spec 6099 1 6132
spec 6066 6068 6133
mp 528 6134 1084
= 5126 5857
imp 6136 89
all 6137
imp 6138 89
* 1267 519
s 6140
* 6141 127
s 6142
= 6052 6143
imp 6144 89
all 6145
imp 6146 89
* 6143 5
= 6052 6148
imp 6149 89
all 6150
imp 6151 89
imp 6147 6152
= 6084 17
imp 6154 89
all 6155
imp 6156 89
= 6084 69
imp 6158 89
all 6159
imp 6160 89
imp 6157 6161
all 6162
spec 249 5791 1084
spec 6163 5794 6164
spec 6153 6067 6165
* 6 519
s 6167
* 6168 1
= 6169 6143
imp 6170 89
all 6171
imp 6172 89
imp 3158 6173
spec 6174 5 1084
mp 511 6175 1084
mp 6139 6166 6176
mp 6044 6135 6177
intro 6178
intro 6179
gen 6180
gen 6181
mp 5872 6040 6182
intro 6183
mp 5875 5881 6184
intro 6185
mp 5843 1084 6186
intro 6187
gen 6188
mp 5802 5825 6189
intro 6190
dne 6191
intro 6192
intro 6193
intro 6194
gen 6195
gen 6196
gen 6197
gen 6198
mp 552 5790 6199
intro 6200
mp 460 1084 1084
intro 6202
intro 6203
mp 468 1084 6204
intro 6205
dne 6206
mp 460 1084 6207
mp 466 1084 1084
intro 6209
intro 6210
mp 468 1084 6211
intro 6212
dne 6213
+ 512 17
= 6215 5826
imp 6216 89
all 6217
imp 6218 89
= 5064 17
imp 6220 89
all 6221
+ 519 112
+ 2050 127
= 6223 6224
imp 6225 89
all 6226
imp 6227 89
* 8 2013
+ 6229 112
= 6215 6230
spec 6226 8 1084
* 18 2045
+ 6233 127
= 4310 6234
* 5 2013
+ 6236 112
= 1 519
refl 512
law 6239
subst 6238 512 6237 1084 6240
* 17 2045
+ 6242 127
+ 6243 1
= 6244 6234
* 2045 5
= 1 6246
refl 5064
law 6248
subst 6247 5064 17 1084 6249
subst 1838 17 5064 6250 1940
+ 6243 6246
= 6252 1
* 127 364
* 1 6254
* 5 6254
* 5 364
+ 6257 112
+ 6256 6258
+ 5 6259
+ 3911 6260
+ 6255 6261
+ 1 6262
= 1 6234
= 6234 1
+ 6256 6257
+ 5 6266
+ 3911 6267
+ 6255 6268
+ 1 6269
+ 6270 112
* 364 512
* 5 6272
* 5 512
* 17 6272
* 17 512
+ 6275 6276
+ 17 6277
+ 6274 6278
+ 6273 6279
+ 5 6280
+ 6281 127
= 6282 1
+ 6269 112
+ 1 6284
+ 6280 127
+ 5 6286
= 6287 8
= 6286 1
+ 6268 112
+ 6255 6290
+ 6279 127
+ 6273 6292
+ 6273 1
= 6293 6294
= 6292 1
+ 6267 112
+ 3911 6297
+ 6278 127
+ 6274 6299
+ 6274 1
= 6300 6301
= 6299 1
+ 6266 112
+ 5 6304
+ 6277 127
+ 17 6306
= 6307 25
+ 6277 1
+ 6276 1
+ 6275 6310
= 6309 6311
* 512 519
* 112 6313
+ 6314 5
+ 6315 1
+ 6314 8
= 6316 6317
all 6318
spec 23 6256 1084
spec 6319 6257 6320
spec 6312 112 6321
refl 6305
law 6323
subst 6308 6304 6259 6322 6324
+ 6278 1
+ 17 6309
= 6326 6327
+ 112 8
= 159 6329
all 6330
spec 23 5 1084
spec 6331 6266 6332
spec 6328 112 6333
subst 6303 6305 6260 6325 6334
refl 6298
law 6336
subst 6302 6297 6260 6335 6337
+ 6279 1
+ 6274 6326
= 6339 6340
* 17 519
+ 6342 5
+ 6343 1
+ 6342 8
= 6344 6345
all 6346
spec 23 3911 1084
spec 6347 6267 6348
spec 6341 112 6349
subst 6296 6298 6261 6338 6350
refl 6291
law 6352
subst 6295 6290 6261 6351 6353
+ 6280 1
+ 6273 6339
= 6355 6356
* 17 6313
+ 6358 5
+ 6359 1
+ 6358 8
= 6360 6361
all 6362
spec 23 6255 1084
spec 6363 6268 6364
spec 6357 112 6365
subst 6289 6291 6262 6354 6366
refl 6285
law 6368
subst 6288 6284 6262 6367 6369
+ 6281 1
+ 5 6355
= 6371 6372
spec 23 1 1084
spec 22 6269 6374
spec 6373 112 6375
subst 6283 6285 6263 6370 6376
= 6234 3843
= 6233 1
+ 6254 364
+ 51 6380
* 13 6381
+ 5 17
+ 6272 512
+ 51 6384
* 6383 6385
= 6386 1
+ 6255 3911
+ 1 6388
+ 6389 6267
+ 6273 6274
+ 5 6391
+ 6392 6278
= 6393 1
+ 6388 6267
+ 1 6395
+ 6391 6278
+ 5 6397
= 6398 8
+ 6391 1
+ 6273 6301
= 6400 6401
spec 6363 3911 6364
spec 6402 6267 6403
refl 6396
law 6405
subst 6399 6395 6269 6404 6406
+ 6392 1
+ 5 6400
= 6408 6409
spec 22 6388 6374
spec 6410 6267 6411
subst 6394 6396 6270 6407 6412
* 1 6381
* 5 6381
+ 6414 6415
* 5 6385
* 17 6385
+ 6417 6418
= 6419 1
+ 6389 6415
+ 6392 6418
= 6422 6408
= 6418 1
* 5 51
* 5 6380
+ 6425 6426
* 17 51
* 17 6384
+ 6428 6429
= 6430 1
+ 5 6426
+ 17 6429
= 6433 25
+ 6272 1
* 17 6435
+ 6275 70
= 6436 6437
* 112 8
+ 148 238
= 6439 6440
all 6441
spec 74 5 1084
spec 6442 6254 6443
spec 6438 364 6444
refl 6432
law 6446
subst 6434 6426 6266 6445 6447
+ 1 6429
= 6430 6449
spec 53 5 1084
refl 6427
law 6452
subst 6450 6425 5 6451 6453
subst 6431 6432 6267 6448 6454
* 17 216
+ 6428 70
= 6456 6457
spec 6442 51 6443
spec 6458 6380 6459
subst 6424 6427 6267 6455 6460
refl 6421
law 6462
subst 6423 6415 6267 6461 6463
+ 1 6418
= 6419 6465
= 6417 1
* 1 6380
+ 52 6468
* 5 6384
+ 6425 6470
= 6471 1
+ 1 6468
+ 5 6470
= 6474 8
* 5 6435
+ 6273 59
= 6476 6477
spec 74 1 1084
spec 73 6254 6479
spec 6478 364 6480
refl 6473
law 6482
subst 6475 6468 6388 6481 6483
+ 1 6470
= 6471 6485
spec 53 1 1084
refl 6469
law 6488
subst 6486 52 1 6487 6489
subst 6472 6473 6389 6484 6490
* 5 216
+ 6425 59
= 6492 6493
spec 73 51 6479
spec 6494 6380 6495
subst 6467 6469 6389 6491 6496
refl 6416
law 6498
subst 6466 6414 6389 6497 6499
subst 6420 6421 6390 6464 6500
* 6383 1
+ 59 70
= 6502 6503
spec 80 1 1084
spec 79 5 6505
spec 6504 6381 6506
subst 6387 6416 6390 6501 6507
subst 6387 6390 6270 6413 6508
* 13 2013
* 6383 2045
= 6511 6502
= 2045 1
+ 6380 51
+ 6384 51
= 6515 1
+ 51 364
+ 6254 6517
+ 6272 216
+ 51 6435
= 6519 6520
+ 6313 8
+ 6313 1
+ 5 6523
= 6522 6524
all 6525
spec 34 6254 1084
spec 6526 51 6527
spec 6521 364 6528
+ 364 51
+ 6254 6530
+ 512 51
+ 6272 6532
= 6533 6435
+ 1 512
= 1747 6535
spec 15 364 1084
spec 6536 51 6537
refl 6531
law 6539
subst 6534 6530 6517 6538 6540
+ 6384 1
+ 6272 1747
= 6542 6543
+ 6313 5
+ 6545 1
= 6546 6522
all 6547
spec 23 6254 1084
spec 6548 364 6549
spec 6544 51 6550
subst 6516 6531 6518 6541 6551
subst 6516 6518 6381 6529 6552
s 6380
= 1 6515
+ 6380 0
s 6556
+ 6384 0
s 6558
= 6559 193
add0 6380
law 6561
refl 6557
law 6563
subst 6560 6556 6380 6562 6564
addS 6380 0
law 6566
subst 6516 6557 6554 6565 6567
refl 6514
law 6569
subst 6555 6514 6554 6568 6570
= 2045 193
= 2044 1
+ 51 127
* 6574 364
* 6517 512
= 6576 1
+ 364 6254
spec 6536 6254 6537
+ 984 6254
+ 817 6272
+ 1 6272
= 6581 6582
spec 56 364 1084
refl 6580
law 6585
subst 6583 984 364 6584 6586
* 6517 1
+ 55 1665
= 6588 6589
+ 51 5
* 6591 1
+ 55 59
= 6592 6593
all 6594
spec 80 51 1084
spec 6595 127 6596
spec 6590 364 6597
subst 6577 6580 6578 6587 6598
subst 6577 6578 6380 6579 6599
* 1 512
= 2044 6601
= 563 1
+ 127 51
= 1798 3846
spec 15 127 1084
spec 6605 51 6606
= 1 6530
= 6530 1
+ 127 0
s 6610
+ 364 0
s 6612
= 6613 193
add0 127
law 6615
refl 6611
law 6617
subst 6614 6610 127 6616 6618
addS 127 0
law 6620
subst 6609 6611 561 6619 6621
refl 6604
law 6623
subst 6608 6604 561 6622 6624
subst 6603 6604 6574 6607 6625
refl 2012
law 6627
subst 6602 561 6574 6626 6628
subst 6573 6575 6380 6600 6629
refl 2013
law 6631
subst 6572 2012 6380 6630 6632
subst 6513 6554 6514 6571 6633
subst 6513 6514 6381 6553 6634
refl 6510
law 6636
subst 6512 2013 6381 6635 6637
= 6233 2050
spec 5772 1 5773
refl 6229
law 6641
subst 6639 8 13 6640 6642
subst 6379 6510 6382 6638 6643
subst 6379 6382 6270 6509 6644
refl 6230
law 6646
subst 6378 6229 6270 6645 6647
subst 6265 6271 6263 6377 6648
subst 6264 6230 6263 6649 6647
+ 6260 6389
+ 6276 127
+ 6275 6652
+ 17 6653
+ 6654 6392
= 6655 1
+ 3911 6259
+ 6255 6657
+ 1 6658
+ 5 6659
+ 6274 6653
+ 6273 6661
+ 5 6662
+ 17 6663
= 6664 1
+ 5 6658
+ 1 6666
+ 17 6662
+ 5 6668
= 6669 8
= 6668 1
+ 5 6657
+ 6255 6672
+ 17 6661
+ 6273 6674
= 6675 6294
+ 17 6301
+ 6274 25
= 6677 6678
+ 5 113
= 6329 6680
all 6681
spec 34 5 1084
spec 6682 3911 6683
spec 6679 6259 6684
refl 6673
law 6686
subst 6676 6672 6261 6685 6687
+ 17 6294
+ 6273 25
= 6689 6690
spec 6682 6255 6683
spec 6691 6657 6692
subst 6671 6673 6262 6688 6693
refl 6667
law 6695
subst 6670 6666 6262 6694 6696
spec 6682 1 6683
spec 32 6658 6698
subst 6665 6667 6263 6697 6699
+ 6259 6389
+ 5 6701
+ 6653 6392
+ 17 6703
= 6704 25
= 6703 1
+ 3911 6258
+ 6255 6707
+ 1 6708
+ 6256 6709
+ 6274 6652
+ 6273 6711
+ 5 6712
+ 6275 6713
= 6714 1
+ 6256 6708
+ 1 6716
+ 6275 6712
+ 5 6718
= 6719 8
= 6718 1
+ 6256 6707
+ 6255 6722
+ 6275 6711
+ 6273 6724
= 6725 6294
+ 6275 6301
+ 6275 1
+ 6274 6728
= 6727 6729
+ 6314 1
+ 5 6731
= 6317 6732
all 6733
spec 34 6256 1084
spec 6734 3911 6735
spec 6730 6258 6736
refl 6723
law 6738
subst 6726 6722 6657 6737 6739
+ 6275 6294
+ 6273 6728
= 6741 6742
spec 6734 6255 6735
spec 6743 6707 6744
subst 6721 6723 6658 6740 6745
refl 6717
law 6747
subst 6720 6716 6658 6746 6748
+ 6275 8
+ 5 6728
= 6750 6751
spec 6734 1 6735
spec 6752 6708 6753
subst 6715 6717 6659 6749 6754
+ 6258 6389
+ 6256 6756
+ 6652 6392
+ 6275 6758
= 6759 6728
= 6758 1
+ 3911 112
+ 6255 6762
+ 1 6763
+ 6257 6764
+ 6274 127
+ 6273 6766
+ 5 6767
+ 6276 6768
= 6769 1
+ 6257 6763
+ 1 6771
+ 6276 6767
+ 5 6773
= 6774 8
= 6773 1
+ 6257 6762
+ 6255 6777
+ 6276 6766
+ 6273 6779
= 6780 6294
+ 6276 6301
+ 6274 6310
= 6782 6783
* 112 519
+ 6785 8
+ 6785 1
+ 5 6787
= 6786 6788
all 6789
spec 34 6257 1084
spec 6790 3911 6791
spec 6784 112 6792
refl 6778
law 6794
subst 6781 6777 6707 6793 6795
+ 6276 6294
+ 6273 6310
= 6797 6798
spec 6790 6255 6791
spec 6799 6762 6800
subst 6776 6778 6708 6796 6801
refl 6772
law 6803
subst 6775 6771 6708 6802 6804
+ 6276 8
+ 5 6310
= 6806 6807
spec 6790 1 6791
spec 6808 6763 6809
subst 6770 6772 6709 6805 6810
+ 112 6389
+ 6257 6812
+ 127 6392
+ 6276 6814
= 6815 6310
= 6814 1
+ 112 6388
+ 1 6818
+ 127 6391
+ 5 6820
= 6821 8
= 6820 1
+ 112 3911
+ 6255 6824
+ 127 6274
+ 6273 6826
= 6827 6294
= 128 3843
spec 15 112 1084
spec 6829 3911 6830
refl 6825
law 6832
subst 6828 6824 6762 6831 6833
+ 127 6294
+ 6273 128
= 6835 6836
+ 364 8
+ 5 1798
= 6838 6839
all 6840
spec 34 112 1084
spec 6841 6255 6842
spec 6837 3911 6843
subst 6823 6825 6763 6834 6844
refl 6819
law 6846
subst 6822 6818 6763 6845 6847
+ 127 8
+ 5 128
= 6849 6850
spec 6841 1 6842
spec 6851 6388 6852
subst 6817 6819 6764 6848 6853
refl 6813
law 6855
subst 6816 6812 6764 6854 6856
+ 6652 1
+ 6276 128
= 6858 6859
+ 6785 5
+ 6861 1
= 6862 6786
all 6863
spec 23 6257 1084
spec 6864 112 6865
spec 6860 6389 6866
subst 6761 6813 6765 6857 6867
subst 6761 6765 6709 6811 6868
refl 6757
law 6870
subst 6760 6756 6709 6869 6871
+ 6653 1
+ 6275 6858
= 6873 6874
spec 6319 6258 6320
spec 6875 6389 6876
subst 6706 6757 6710 6872 6877
subst 6706 6710 6659 6755 6878
refl 6702
law 6880
subst 6705 6701 6659 6879 6881
+ 6654 1
+ 17 6873
= 6883 6884
spec 6331 6259 6332
spec 6885 6389 6886
subst 6656 6702 6660 6882 6887
subst 6656 6660 6263 6700 6888
+ 6260 5064
+ 6654 6246
= 6891 6883
= 6246 1
* 6381 1
* 6385 5
= 6895 1
* 6380 1
+ 55 6897
* 51 5
* 6384 5
+ 6899 6900
= 6901 1
+ 1 6897
+ 5 6900
= 6904 8
= 6900 1
* 6254 1
+ 6907 1665
* 6272 5
+ 6909 3212
= 6910 1
+ 6255 1665
+ 6273 3212
= 6913 6294
* 512 1
= 6915 6601
spec 66 364 1084
spec 6916 1 6917
refl 6912
law 6919
subst 6914 1665 3911 6918 6920
+ 1 3212
= 6910 6922
= 6909 1
* 127 3911
* 364 6274
= 6926 1
* 3317 364
* 6257 1
* 5 1665
= 6929 6930
spec 86 1 1084
spec 85 127 6932
spec 6931 364 6933
* 1323 364
* 3173 512
= 6936 6601
= 1665 3911
spec 66 127 1084
spec 6938 1 6939
refl 6935
law 6941
subst 6937 1323 3317 6940 6942
= 1 6936
* 3173 1
* 364 59
= 6945 6946
* 3212 1
* 512 59
= 6948 6949
all 6950
spec 86 127 1084
spec 6951 1 6952
spec 6947 364 6953
subst 6944 6935 6925 6954 6942
subst 6927 6935 6928 6943 6955
subst 6927 6928 6255 6934 6956
* 127 1665
* 364 3212
= 6959 1665
refl 6958
law 6961
subst 6960 1665 3911 6918 6962
* 6272 1
* 364 6915
= 6964 6965
spec 6951 364 6952
spec 6966 1 6967
subst 6924 6958 6925 6963 6968
subst 6924 6925 6255 6957 6969
refl 6908
law 6971
subst 6923 6907 6255 6970 6972
subst 6911 6912 6388 6921 6973
* 6384 1
+ 6964 6915
= 6975 6976
* 6545 1
* 6313 1
+ 6979 59
= 6978 6980
all 6981
spec 80 6254 1084
spec 6982 364 6983
spec 6977 1 6984
subst 6906 6908 6388 6974 6985
refl 6903
law 6987
subst 6905 6897 6388 6986 6988
+ 1 6900
= 6901 6990
spec 56 1 1084
refl 6898
law 6993
subst 6991 55 1 6992 6994
subst 6902 6903 6389 6989 6995
* 6385 1
+ 55 6975
= 6997 6998
spec 6595 6380 6596
spec 6999 1 7000
subst 6896 6898 6389 6996 7001
= 6246 64
subst 7003 2013 6381 6635 6249
subst 6893 6894 6389 7002 7004
refl 6890
law 7006
subst 6892 5064 6389 7005 7007
+ 1 6246
= 6252 7009
= 6243 1
= 6243 3843
= 6242 1
= 6242 70
refl 6236
law 7015
subst 7014 2013 6381 6635 7016
subst 7013 6415 6267 6461 7017
refl 6237
law 7019
subst 7012 6236 6267 7018 7020
subst 7011 6297 6260 6335 7021
+ 6237 5064
refl 7023
law 7024
subst 7010 6237 6260 7022 7025
subst 6253 6890 6651 7008 7026
subst 6253 6651 6263 6889 7027
subst 6253 6263 6230 6650 7028
subst 6245 5064 17 6251 7029
subst 6235 6237 512 6241 7030
mp 6231 6232 7031
intro 7032
mp 6228 1084 7033
intro 7034
gen 7035
mp 6222 1084 7036
intro 7037
dne 7038
mp 6219 1084 7039
intro 7040
gen 7041
mp 465 6214 7042
intro 7043
dne 7044
mp 479 6208 7045
intro 7046
intro 7047
intro 7048
gen 7049
gen 7050
gen 7051
gen 7052
gen 7053
mp 489 6201 7054
intro 7055
* 666 722
+ 112 7057
= 7058 1
* 1 1536
* 1 899
* 112 112
* 17 7062
* 1 7063
+ 17 899
+ 5 7065
+ 7064 7066
+ 7061 7067
+ 7060 7068
+ 64 7069
* 5 722
+ 7071 112
* 7072 561
+ 7073 17
= 1 7074
= 7074 1
+ 7064 7065
+ 7061 7077
+ 7060 7078
+ 64 7079
+ 7080 5
* 5 915
* 112 127
* 5 7083
* 127 127
* 112 7085
* 5 7086
+ 112 7083
+ 7087 7088
+ 7084 7089
+ 7082 7090
+ 1039 7091
+ 7092 17
= 7093 1
+ 7079 5
+ 64 7095
+ 7091 17
+ 1039 7097
+ 1039 1
= 7098 7099
= 7097 1
+ 7078 5
+ 7060 7102
+ 7090 17
+ 7082 7104
+ 7082 1
= 7105 7106
= 7104 1
+ 7077 5
+ 7061 7109
+ 7089 17
+ 7084 7111
+ 7084 1
= 7112 7113
= 7111 1
+ 7065 5
+ 7064 7116
+ 7088 17
+ 7087 7118
+ 7087 1
= 7119 7120
= 7118 1
+ 5 899
+ 17 7123
+ 112 25
+ 17 113
= 7125 7126
all 6851
spec 34 17 1084
spec 7128 5 7129
spec 7127 899 7130
+ 899 5
+ 17 7132
+ 7083 17
+ 112 7134
= 7135 113
+ 7083 1
+ 1 7083
= 7137 7138
spec 15 899 1084
spec 7139 5 7140
refl 7133
law 7142
subst 7136 7132 7123 7141 7143
+ 7088 1
+ 112 7137
= 7145 7146
+ 4107 1
= 7148 6849
all 7149
spec 23 17 1084
spec 7150 899 7151
spec 7147 5 7152
subst 7122 7133 7124 7144 7153
subst 7122 7124 7066 7131 7154
refl 7117
law 7156
subst 7121 7116 7066 7155 7157
+ 7089 1
+ 7087 7145
= 7159 7160
* 364 364
* 127 7162
* 17 7163
+ 7164 5
+ 7165 1
+ 7164 8
= 7166 7167
all 7168
spec 23 7064 1084
spec 7169 7065 7170
spec 7161 5 7171
subst 7115 7117 7067 7158 7172
refl 7110
law 7174
subst 7114 7109 7067 7173 7175
+ 7090 1
+ 7084 7159
= 7177 7178
* 17 6254
+ 7180 5
+ 7181 1
+ 7180 8
= 7182 7183
all 7184
spec 23 7061 1084
spec 7185 7077 7186
spec 7179 5 7187
subst 7108 7110 7068 7176 7188
refl 7103
law 7190
subst 7107 7102 7068 7189 7191
+ 7091 1
+ 7082 7177
= 7193 7194
* 112 364
* 17 7196
+ 7197 5
+ 7198 1
+ 7197 8
= 7199 7200
all 7201
spec 23 7060 1084
spec 7202 7078 7203
spec 7195 5 7204
subst 7101 7103 7069 7192 7205
refl 7096
law 7207
subst 7100 7095 7069 7206 7208
+ 7092 1
+ 1039 7193
= 7210 7211
+ 7132 1
+ 899 8
= 7213 7214
all 7215
spec 23 64 1084
spec 7216 7079 7217
spec 7212 5 7218
subst 7094 7096 7070 7209 7219
= 7074 42
= 7073 1
+ 7061 17
+ 64 7223
+ 51 112
* 7224 7225
+ 7084 112
+ 1039 7227
* 7228 6574
= 7229 1
+ 64 7060
+ 7231 7078
+ 1039 7082
+ 7233 1
+ 1039 7106
= 7234 7235
spec 7216 7060 7217
spec 7236 7078 7237
* 64 7225
* 7223 7225
+ 7239 7240
* 1039 6574
* 7227 6574
+ 7242 7243
= 7244 1
+ 7231 7240
+ 7233 7243
= 7247 7234
= 7243 1
+ 7061 7064
+ 7250 7065
+ 7084 7087
+ 7252 1
+ 7084 7120
= 7253 7254
spec 7185 7064 7186
spec 7255 7065 7256
* 7061 7225
* 17 7225
+ 7258 7259
* 7084 6574
* 112 6574
+ 7261 7262
= 7263 1
+ 7250 7259
+ 7252 7262
= 7266 7253
= 7262 1
+ 6428 899
* 112 51
+ 7270 7083
= 7271 7138
spec 53 17 1084
refl 7269
law 7274
subst 7272 6428 17 7273 7275
* 112 216
+ 7270 238
= 7277 7278
* 127 8
+ 731 1323
= 7280 7281
all 7282
spec 74 17 1084
spec 7283 51 7284
spec 7279 112 7285
subst 7268 7269 7065 7276 7286
refl 7265
law 7288
subst 7267 7259 7065 7287 7289
+ 1 7262
= 7263 7291
= 7261 1
* 7061 51
* 7061 112
+ 7294 7295
* 7084 51
* 7084 127
+ 7297 7298
= 7299 1
+ 7061 7295
+ 7084 7298
= 7302 7113
= 7298 1
* 899 112
* 1 7305
* 7083 127
* 5 7307
= 7308 59
* 7083 1
* 112 1323
= 7310 7311
* 731 1
* 127 59
= 7313 7314
all 7315
spec 86 17 1084
spec 7316 112 7317
spec 7312 112 7318
refl 7306
law 7320
subst 7309 7305 7063 7319 7321
* 7084 1
* 5 7310
= 7323 7324
spec 85 899 6932
spec 7325 112 7326
subst 7304 7306 7064 7322 7327
refl 7301
law 7329
subst 7303 7295 7064 7328 7330
+ 1 7298
= 7299 7332
spec 53 7061 1084
refl 7296
law 7335
subst 7333 7294 7061 7334 7336
subst 7300 7301 7250 7331 7337
* 7084 216
+ 7297 7323
= 7339 7340
* 7180 8
* 7180 5
* 7180 1
+ 7343 7344
= 7342 7345
all 7346
spec 74 7061 1084
spec 7347 51 7348
spec 7341 112 7349
subst 7293 7296 7250 7338 7350
refl 7260
law 7352
subst 7292 7258 7250 7351 7353
subst 7264 7265 7251 7290 7354
* 7227 1
+ 7323 238
= 7356 7357
* 7181 1
+ 7344 59
= 7359 7360
all 7361
spec 80 7061 1084
spec 7362 17 7363
spec 7358 7225 7364
subst 7249 7260 7251 7355 7365
subst 7249 7251 7078 7257 7366
refl 7246
law 7368
subst 7248 7240 7078 7367 7369
+ 1 7243
= 7244 7371
= 7242 1
* 64 51
* 64 112
+ 7374 7375
* 1039 51
* 1039 127
+ 7377 7378
= 7379 1
+ 64 7375
+ 1039 7378
= 7382 7099
* 1039 1
* 5 70
= 7384 7385
spec 85 5 6932
spec 7386 112 7387
refl 7381
law 7389
subst 7383 7375 7060 7388 7390
+ 1 7378
= 7379 7392
spec 53 64 1084
refl 7376
law 7395
subst 7393 7374 64 7394 7396
subst 7380 7381 7231 7391 7397
* 1039 216
+ 7377 7384
= 7399 7400
* 899 8
* 899 5
* 899 1
+ 7403 7404
= 7402 7405
all 7406
spec 74 64 1084
spec 7407 51 7408
spec 7401 112 7409
subst 7373 7376 7231 7398 7410
refl 7241
law 7412
subst 7372 7239 7231 7411 7413
subst 7245 7246 7232 7370 7414
* 7228 1
+ 7384 7356
= 7416 7417
* 7132 1
+ 7404 59
= 7419 7420
all 7421
spec 80 64 1084
spec 7422 7223 7423
spec 7418 7225 7424
subst 7230 7241 7232 7415 7425
subst 7230 7232 7080 7238 7426
* 7224 283
* 7228 561
= 7429 7416
= 561 1
+ 112 51
spec 6829 51 6830
= 1 6604
= 6604 1
+ 112 0
s 7436
= 6611 193
add0 112
law 7439
refl 7437
law 7441
subst 7438 7436 112 7440 7442
addS 112 0
law 7444
subst 7435 7437 283 7443 7445
refl 7432
law 7447
subst 7434 7432 283 7446 7448
subst 7431 7432 7225 7433 7449
refl 7428
law 7451
subst 7430 283 7225 7450 7452
* 1 561
= 7073 7454
= 7072 1
+ 64 7061
+ 7457 17
+ 1039 7084
+ 7459 1
+ 1039 7113
= 7460 7461
spec 7216 7061 7217
spec 7462 17 7463
= 7072 4310
= 7071 1
* 1 7123
* 5 25
+ 1039 59
= 7468 7469
spec 73 5 6479
spec 7470 899 7471
= 7071 59
= 722 1
= 722 42
spec 3318 17 3319
refl 445
law 7477
subst 7475 348 899 7476 7478
subst 7474 7132 7123 7141 7479
refl 448
law 7481
subst 7473 445 7123 7480 7482
subst 7466 7467 7457 7472 7483
refl 449
law 7485
subst 7465 448 7457 7484 7486
subst 7456 7458 7224 7464 7487
refl 450
law 7489
subst 7455 449 7224 7488 7490
subst 7222 7428 7226 7453 7491
subst 7222 7226 7080 7427 7492
refl 451
law 7494
subst 7221 450 7080 7493 7495
subst 7076 7081 7070 7220 7496
subst 7075 451 7070 7497 7495
+ 7064 7123
+ 7061 7499
+ 7060 7500
+ 64 7501
+ 17 7502
+ 17 7083
+ 7087 7504
+ 7084 7505
+ 7082 7506
+ 1039 7507
+ 112 7508
= 7509 1
+ 17 7501
+ 64 7511
+ 112 7507
+ 1039 7513
= 7514 7099
= 7513 1
+ 17 7500
+ 7060 7517
+ 112 7506
+ 7082 7519
= 7520 7106
= 7519 1
+ 17 7499
+ 7061 7523
+ 112 7505
+ 7084 7525
= 7526 7113
= 7525 1
+ 7064 7124
+ 112 7504
+ 7087 7530
= 7531 7120
refl 7529
law 7533
subst 7532 7124 7066 7131 7534
+ 112 7120
+ 7087 113
= 7536 7537
spec 7128 7064 7129
spec 7538 7123 7539
subst 7528 7529 7067 7535 7540
refl 7524
law 7542
subst 7527 7523 7067 7541 7543
+ 112 7113
+ 7084 113
= 7545 7546
spec 7128 7061 7129
spec 7547 7499 7548
subst 7522 7524 7068 7544 7549
refl 7518
law 7551
subst 7521 7517 7068 7550 7552
+ 112 7106
+ 7082 113
= 7554 7555
spec 7128 7060 7129
spec 7556 7500 7557
subst 7516 7518 7069 7553 7558
refl 7512
law 7560
subst 7515 7511 7069 7559 7561
+ 112 7099
+ 1039 113
= 7563 7564
spec 7128 64 7129
spec 7565 7501 7566
subst 7510 7512 7070 7562 7567
= 7058 113
= 7057 1
+ 1 3315
+ 51 7571
* 7572 7123
* 5 127
+ 5 7574
+ 51 7575
* 7576 7504
= 7577 1
+ 7060 7250
+ 64 7579
+ 7123 7580
+ 7082 7252
+ 1039 7582
+ 7504 7583
= 7584 1
+ 7064 899
+ 7061 7586
+ 7060 7587
+ 64 7588
+ 5 7589
+ 7087 7083
+ 7084 7591
+ 7082 7592
+ 1039 7593
+ 17 7594
= 7595 1
+ 5 7588
+ 64 7597
+ 17 7593
+ 1039 7599
= 7600 7099
= 7599 1
+ 5 7587
+ 7060 7603
+ 17 7592
+ 7082 7605
= 7606 7106
= 7605 1
+ 5 7586
+ 7061 7609
+ 17 7591
+ 7084 7611
= 7612 7113
+ 17 7120
+ 7087 25
= 7614 7615
spec 6682 7064 6683
spec 7616 899 7617
refl 7610
law 7619
subst 7613 7609 7499 7618 7620
+ 17 7113
+ 7084 25
= 7622 7623
spec 6682 7061 6683
spec 7624 7586 7625
subst 7608 7610 7500 7621 7626
refl 7604
law 7628
subst 7607 7603 7500 7627 7629
+ 17 7106
+ 7082 25
= 7631 7632
spec 6682 7060 6683
spec 7633 7587 7634
subst 7602 7604 7501 7630 7635
refl 7598
law 7637
subst 7601 7597 7501 7636 7638
+ 17 7099
+ 1039 25
= 7640 7641
spec 6682 64 6683
spec 7642 7588 7643
subst 7596 7598 7502 7639 7644
+ 899 7580
+ 5 7646
+ 7083 7583
+ 17 7648
= 7649 25
= 7648 1
+ 899 7579
+ 64 7652
+ 7083 7582
+ 1039 7654
= 7655 7099
= 7654 1
+ 899 7250
+ 7060 7658
+ 7083 7252
+ 7082 7660
= 7661 7106
= 7660 1
+ 899 7064
+ 7061 7664
+ 7083 7087
+ 7084 7666
= 7667 7113
spec 7139 7064 7140
refl 7665
law 7670
subst 7668 7664 7586 7669 7671
+ 7083 7113
+ 7084 7137
= 7673 7674
+ 6254 8
+ 6254 1
+ 5 7677
= 7676 7678
all 7679
spec 34 899 1084
spec 7680 7061 7681
spec 7675 7064 7682
subst 7663 7665 7587 7672 7683
refl 7659
law 7685
subst 7662 7658 7587 7684 7686
+ 7083 7106
+ 7082 7137
= 7688 7689
spec 7680 7060 7681
spec 7690 7250 7691
subst 7657 7659 7588 7687 7692
refl 7653
law 7694
subst 7656 7652 7588 7693 7695
+ 7083 7099
+ 1039 7137
= 7697 7698
spec 7680 64 7681
spec 7699 7579 7700
subst 7651 7653 7589 7696 7701
refl 7647
law 7703
subst 7650 7646 7589 7702 7704
+ 7504 1
+ 17 7137
= 7706 7707
spec 6331 899 6332
spec 7708 7580 7709
subst 7585 7647 7590 7705 7710
subst 7585 7590 7502 7645 7711
* 51 7123
* 7571 7123
+ 7713 7714
* 51 7504
* 7575 7504
+ 7716 7717
= 7718 1
+ 7123 7714
+ 7504 7717
= 7721 7706
= 7717 1
+ 7060 7064
+ 7457 7724
+ 7082 7087
+ 7459 7726
= 7727 1
+ 7061 7724
+ 64 7729
+ 7084 7726
+ 1039 7731
= 7732 7099
+ 7084 7106
+ 7082 7113
= 7734 7735
+ 7180 1
+ 5 7737
= 7183 7738
all 7739
spec 34 7061 1084
spec 7740 7060 7741
spec 7736 7064 7742
refl 7730
law 7744
subst 7733 7729 7579 7743 7745
spec 7462 7724 7463
subst 7728 7730 7580 7746 7747
* 3315 7123
+ 7467 7749
* 5 7504
* 7574 7504
+ 7751 7752
= 7753 1
+ 7457 7749
+ 7459 7752
= 7756 7460
= 7752 1
* 3315 5
* 3315 899
+ 7759 7760
* 7574 17
* 7574 7083
+ 7762 7763
= 7764 1
+ 7060 7760
+ 7082 7763
= 7767 7106
= 7763 1
* 112 899
* 1 7770
* 127 7083
* 5 7772
= 7773 59
= 7772 1
* 348 112
* 721 127
= 7777 3317
refl 7776
law 7779
subst 7778 348 899 7476 7780
= 1 7777
* 721 1
* 127 238
= 7783 7784
all 6947
spec 86 112 1084
spec 7786 17 7787
spec 7785 112 7788
subst 7782 7776 7770 7789 7780
subst 7775 7776 7305 7781 7790
subst 7775 7305 7063 7319 7791
refl 7771
law 7793
subst 7774 7770 7063 7792 7794
* 7574 1
* 5 1323
= 7796 7797
spec 85 112 6932
spec 7798 899 7799
subst 7769 7771 7064 7795 7800
refl 7766
law 7802
subst 7768 7760 7064 7801 7803
+ 1 7763
= 7764 7805
= 7762 1
* 1 148
* 5 146
= 7809 59
spec 3318 5 3319
refl 7808
law 7812
subst 7810 148 1536 7811 7813
spec 7798 5 7799
subst 7807 7808 7060 7814 7815
refl 7761
law 7817
subst 7806 7759 7060 7816 7818
subst 7765 7766 7724 7804 7819
* 7574 25
+ 7762 7796
= 7821 7822
* 2495 8
* 2495 5
* 2495 1
+ 7825 7826
= 7824 7827
all 7828
spec 74 3315 1084
spec 7829 5 7830
spec 7823 899 7831
subst 7758 7761 7724 7820 7832
refl 7755
law 7834
subst 7757 7749 7724 7833 7835
+ 1 7752
= 7753 7837
refl 7750
law 7839
subst 7838 7467 7457 7472 7840
subst 7754 7755 7725 7836 7841
* 7575 1
+ 59 7796
= 7843 7844
spec 79 3315 6505
spec 7845 7123 7846
subst 7723 7750 7725 7842 7847
subst 7723 7725 7580 7748 7848
refl 7720
law 7850
subst 7722 7714 7580 7849 7851
+ 1 7717
= 7718 7853
= 7716 1
* 51 899
+ 6899 7856
* 51 7083
+ 5966 7858
= 7859 1
+ 5 7856
+ 17 7858
= 7862 25
spec 56 899 1084
refl 7861
law 7865
subst 7863 7856 899 7864 7866
+ 1 7858
= 7859 7868
spec 56 5 1084
refl 7857
law 7871
subst 7869 6899 5 7870 7872
subst 7860 7861 7123 7867 7873
* 51 25
+ 5966 55
= 7875 7876
* 51 8
+ 6899 55
= 7878 7879
all 7880
spec 74 51 1084
spec 7881 5 7882
spec 7877 899 7883
subst 7855 7857 7123 7874 7884
refl 7715
law 7886
subst 7854 7713 7123 7885 7887
subst 7719 7720 7581 7852 7888
* 7576 1
+ 55 7843
= 7890 7891
spec 6595 7571 6596
spec 7892 7123 7893
subst 7578 7715 7581 7889 7894
subst 7578 7581 7502 7712 7895
* 7572 445
* 7576 722
= 7898 7890
refl 7897
law 7900
subst 7899 445 7123 7480 7901
* 1 722
= 7057 7903
= 666 1
+ 7571 51
+ 7575 51
= 7907 1
+ 51 3315
+ 1 7909
+ 5 216
+ 51 8
= 7911 7912
spec 34 1 1084
spec 33 51 7914
spec 7913 3315 7915
+ 3315 51
+ 1 7917
+ 7574 51
+ 5 7919
= 7920 8
+ 7574 1
+ 1 7574
= 7922 7923
spec 15 3315 1084
spec 7924 51 7925
refl 7918
law 7927
subst 7921 7917 7909 7926 7928
+ 7575 1
+ 5 7922
= 7930 7931
spec 22 3315 6374
spec 7932 51 7933
subst 7908 7918 7910 7929 7934
subst 7908 7910 7572 7916 7935
s 7571
= 1 7907
+ 7571 0
s 7939
+ 7575 0
s 7941
= 7942 193
add0 7571
law 7944
refl 7940
law 7946
subst 7943 7939 7571 7945 7947
addS 7571 0
law 7949
subst 7908 7940 7937 7948 7950
refl 7906
law 7952
subst 7938 7906 7937 7951 7953
= 666 193
= 568 1
* 7225 1
* 6574 5
= 7958 1
+ 55 238
+ 6899 731
= 7961 1
+ 1 238
+ 5 731
= 7964 8
refl 7963
law 7966
subst 7965 238 3315 3320 7967
+ 1 731
= 7961 7969
refl 7960
law 7971
subst 7970 55 1 6992 7972
subst 7962 7963 7571 7968 7973
* 6574 1
+ 55 1323
= 7975 7976
spec 6595 112 6596
spec 7977 1 7978
subst 7959 7960 7571 7974 7979
= 568 64
refl 288
law 7982
subst 7981 283 7225 7450 7983
subst 7956 7957 7571 7980 7984
refl 444
law 7986
subst 7955 288 7571 7985 7987
subst 7905 7937 7906 7954 7988
subst 7905 7906 7572 7936 7989
refl 446
law 7991
subst 7904 444 7572 7990 7992
subst 7570 7897 7573 7902 7993
subst 7570 7573 7502 7896 7994
refl 447
law 7996
subst 7569 446 7502 7995 7997
subst 7059 7503 7070 7568 7998
subst 7059 7070 451 7498 7999
gen 8000
gen 8001
gen 8002
gen 8003
mp 456 7056 8004
intro 8005
imp 423 5798
all 8007
imp 8008 89
all 8009
imp 8010 89
imp 204 8011
all 8012
spec 8012 1 1084
spec 92 1 1084
mp 92 8014 8015
intro 8016
imp 287 5798
all 8018
imp 8019 89
all 8020
imp 8021 89
imp 379 8022
imp 8012 8023
all 8024
= 7 0
imp 8026 89
all 8027
imp 8028 89
imp 8029 434
all 8030
imp 8031 89
all 8032
imp 8033 89
imp 97 8034
ind 8012
s 3736
* 8037 1
* 303 0
s 8039
= 8038 8040
imp 8041 89
all 8042
imp 8043 89
imp 8029 8044
all 8045
spec 8032 0 1084
spec 181 1 1084
imp 97 186
imp 1162 8049
= 665 17
imp 8051 89
all 8052
imp 8053 89
imp 108 1182
imp 8054 8055
all 8056
spec 125 193 1084
spec 8057 0 8058
spec 8050 1 8059
mp 8029 8060 1084
mp 97 8061 3401
mp 180 8048 8062
intro 8063
dne 8064
intro 8065
gen 8066
mp 8046 8047 8067
intro 8068
intro 8069
mp 8035 8036 8070
spec 5023 5 5024
mp 102 8072 5026
mp 379 8073 1084
mp 204 1084 8074
= 7 561
imp 8076 89
all 8077
imp 8078 89
* 2045 17
s 8080
= 5808 8081
imp 8082 89
all 8083
imp 8084 89
imp 8079 8085
all 8086
imp 8087 89
all 8088
imp 8089 89
* 384 5
= 8091 6009
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
= 169 112
imp 8098 89
all 8099
imp 8100 89
* 514 5
= 8102 6020
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 756 8109
imp 5955 8110
imp 4591 8111
imp 3154 8112
imp 3726 4634
imp 229 8114
all 8115
* 685 5
s 6052
= 8117 8118
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 379 8125
imp 4716 8126
imp 8116 8127
imp 3193 8128
all 8129
= 216 519
imp 8131 89
all 8132
imp 8133 89
= 59 690
imp 8135 89
all 8136
imp 8137 89
imp 363 8138
imp 229 8139
all 8140
* 3989 5
* 1013 1
s 8143
= 8142 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 379 8151
imp 375 8152
imp 8141 8153
imp 8134 8154
all 8155
all 8156
spec 400 112 1084
spec 8157 17 8158
spec 8130 17 8159
spec 8113 5 8160
mp 359 8161 1084
mp 371 8162 1084
mp 2065 8163 2067
mp 8101 8164 1084
= 7 563
imp 8166 89
all 8167
imp 8168 89
* 6141 17
s 8170
= 6169 8171
imp 8172 89
all 8173
imp 8174 89
imp 8169 8175
all 8176
imp 8177 89
all 8178
imp 8179 89
= 7 1267
imp 8181 89
all 8182
imp 8183 89
* 4886 1
* 4905 17
s 8186
= 8185 8187
imp 8188 89
all 8189
imp 8190 89
imp 8184 8191
all 8192
imp 8193 89
all 8194
imp 8195 89
* 127 8171
+ 8197 17
* 6141 8198
s 8199
= 6169 8200
imp 8201 89
all 8202
imp 8203 89
imp 8169 8204
all 8205
* 17 6009
+ 8207 1
spec 8194 8208 1084
* 3989 1
= 8210 5
imp 8211 89
all 8212
imp 8213 89
s 6246
* 5857 8215
* 112 8215
+ 8217 5
* 2045 8218
s 8219
= 1 8200
* 6141 1
s 8222
* 127 8223
+ 8224 1
* 6141 8225
s 8226
* 6143 8223
= 8227 8228
* 4905 1
s 8230
* 5 8231
+ 8232 1
* 4905 8233
s 8234
* 4905 5
s 8236
* 8237 8231
= 8235 8238
all 8239
spec 411 2045 1084
spec 8240 112 8241
spec 8229 5 8242
refl 8220
law 8244
subst 8221 8220 8216 8243 8245
imp 2767 89
* 6143 8171
= 6169 8248
imp 8249 89
all 8250
imp 8251 89
* 4905 364
s 8253
= 8210 8254
imp 8255 89
all 8256
imp 8257 89
* 8254 5
= 8210 8259
imp 8260 89
all 8261
imp 8262 89
imp 8258 8263
= 6100 17
imp 8265 89
all 8266
imp 8267 89
= 6100 69
imp 8269 89
all 8270
imp 8271 89
imp 8268 8272
all 8273
* 193 512
s 8275
spec 249 8276 1084
spec 8274 5857 8277
spec 8264 8215 8278
= 8185 8254
imp 8280 89
all 8281
imp 8282 89
imp 3158 8283
spec 8284 1 1084
spec 209 127 5746
spec 252 1 1084
spec 251 127 8287
mp 8169 8288 1084
mp 4025 8286 8289
mp 8247 8290 1084
mp 730 8285 8291
mp 6173 8279 8292
mp 8252 1084 8293
intro 8294
* 4905 112
s 8296
* 8254 8297
= 8185 8298
imp 8299 89
all 8300
imp 8301 89
subst 2136 1 127 1084 2224
* 1267 690
s 8304
* 8305 1
= 8306 5
imp 8307 89
all 8308
imp 8309 89
* 8215 5857
= 1 8248
* 6143 1
* 1 6143
= 8313 8314
spec 66 5857 1084
spec 8315 8215 8316
refl 8216
law 8318
subst 8312 8216 8311 8317 8319
* 563 519
s 8321
* 8322 1
= 8323 8171
imp 8324 89
all 8325
imp 8326 89
= 8306 8297
imp 8328 89
all 8329
imp 8330 89
* 8297 5
= 8306 8332
imp 8333 89
all 8334
imp 8335 89
imp 8331 8336
* 1359 866
s 8338
* 8339 1
= 8340 17
imp 8341 89
all 8342
imp 8343 89
= 8340 69
imp 8345 89
all 8346
imp 8347 89
imp 8344 8348
all 8349
* 561 512
s 8351
spec 249 8352 1084
spec 8350 8215 8353
spec 8337 5857 8354
* 8352 17
= 8356 8215
spec 8325 17 1084
mp 8357 8358 1084
intro 8359
mp 8327 8355 8360
subst 8310 8311 8216 8320 8361
subst 8302 127 1 8303 8362
mp 8252 1084 8363
intro 8364
mp 8247 8295 8365
intro 8366
dne 8367
subst 8214 8216 8220 8246 8368
intro 8369
gen 8370
mp 8206 8209 8371
intro 8372
mp 8196 1084 8373
intro 8374
gen 8375
mp 8094 1084 8376
intro 8377
dne 8378
mp 8180 1084 8379
intro 8380
gen 8381
mp 8097 8165 8382
intro 8383
dne 8384
mp 8090 1084 8385
intro 8386
gen 8387
mp 8010 8075 8388
intro 8389
dne 8390
intro 8391
intro 8392
gen 8393
mp 8025 8071 8394
mp 8013 8017 8395
intro 8396
intro 8397
gen 8398
gen 8399
mp 443 8006 8400
intro 8401
s 148
* 17 8403
+ 8404 5
* 112 8405
s 8406
= 8407 1
* 17 17
* 5 8409
* 1 8410
+ 1652 1039
+ 8411 8412
+ 51 8413
s 348
* 8415 8403
= 1 8416
= 8416 1
+ 51 1039
+ 51 1652
* 8419 8420
+ 51 899
+ 51 1536
* 8422 8423
= 8424 1
+ 8411 1039
+ 8420 8426
* 5 7063
+ 8428 899
+ 8423 8429
= 8430 1
+ 1652 8426
+ 51 8432
+ 1536 8429
+ 51 8434
= 8435 216
+ 8428 1
+ 1536 8437
+ 1536 1
+ 8428 8439
= 8438 8440
+ 915 8
+ 915 1
+ 5 8443
= 8442 8444
all 8445
spec 34 1652 1084
spec 8446 8411 8447
spec 8441 1039 8448
refl 8433
law 8450
subst 8436 8432 8413 8449 8451
+ 8423 1
+ 51 8439
= 8453 8454
+ 6591 1
= 8456 7912
all 8457
spec 23 51 1084
spec 8458 1652 8459
spec 8455 8426 8460
subst 8431 8433 8414 8452 8461
* 51 8420
* 1039 8420
+ 8463 8464
* 51 8423
* 899 8423
+ 8466 8467
= 8468 1
+ 8420 8464
+ 8423 8467
= 8471 8453
= 8467 1
+ 1039 8411
+ 1 899
= 900 8475
spec 15 1039 1084
spec 8476 8411 8477
* 1039 1652
+ 7377 8479
* 899 51
* 899 1536
+ 8481 8482
= 8483 1
+ 1039 8479
+ 899 8482
= 8486 900
= 8482 1
* 1 8409
* 5 8489
* 5 7062
* 17 8491
= 8492 1
* 64 8409
spec 7386 8409 7387
* 59 8409
* 69 7062
* 1 7062
= 8497 8498
refl 8496
law 8500
subst 8499 59 64 1655 8501
= 1 8497
* 148 1
* 112 59
= 8504 8505
all 8506
spec 86 5 1084
spec 8507 1 8508
spec 84 8409 8509
subst 8503 8496 8490 8510 8501
subst 8493 8496 8494 8502 8511
subst 8493 8494 8411 8495 8512
* 17 1652
* 5 8514
* 112 1536
* 17 8516
= 8517 70
= 8516 1
* 1652 17
* 1536 1
* 5 238
= 8521 8522
spec 85 17 6932
spec 8523 17 8524
* 70 17
* 148 112
= 8527 3315
= 238 3315
spec 66 17 1084
spec 8529 1 8530
refl 8526
law 8532
subst 8528 70 1652 8531 8533
= 1 8527
spec 7316 1 7317
spec 8506 17 8536
subst 8535 8526 8514 8537 8533
subst 8519 8526 8520 8534 8538
subst 8519 8520 8489 8525 8539
refl 8515
law 8541
subst 8518 8514 8489 8540 8542
* 17 238
= 7404 8544
spec 8507 17 8508
spec 8545 1652 8546
subst 8488 8515 8490 8543 8547
subst 8488 8490 8411 8513 8548
refl 8485
law 8550
subst 8487 8479 8411 8549 8551
+ 1 8482
= 8483 8553
spec 53 1039 1084
refl 8480
law 8556
subst 8554 7377 1039 8555 8557
subst 8484 8485 8474 8552 8558
* 899 216
+ 8481 7404
= 8560 8561
* 7083 8
* 7083 5
+ 8564 7310
= 8563 8565
all 8566
spec 74 1039 1084
spec 8567 51 8568
spec 8562 1652 8569
subst 8473 8480 8474 8559 8570
subst 8473 8474 8426 8478 8571
refl 8470
law 8573
subst 8472 8464 8426 8572 8574
+ 1 8467
= 8468 8576
= 8466 1
* 51 51
* 51 1652
+ 8579 8580
* 51 1536
+ 8579 8582
= 8583 1
+ 51 8580
+ 51 8582
= 8586 216
spec 56 1652 1084
refl 8585
law 8589
subst 8587 8580 1652 8588 8590
+ 1 8582
= 8583 8592
spec 56 51 1084
refl 8581
law 8595
subst 8593 8579 51 8594 8596
subst 8584 8585 8420 8591 8597
* 51 216
+ 8579 55
= 8599 8600
spec 7881 51 7882
spec 8601 1652 8602
subst 8578 8581 8420 8598 8603
refl 8465
law 8605
subst 8577 8463 8420 8604 8606
subst 8469 8470 8427 8575 8607
* 8422 1
+ 55 7404
= 8609 8610
spec 6595 1039 6596
spec 8611 8420 8612
subst 8425 8465 8427 8608 8613
subst 8425 8427 8414 8462 8614
* 8419 402
* 8422 8403
= 8617 8609
= 8403 1
+ 1652 51
+ 1 1536
= 8439 8621
spec 15 1652 1084
spec 8622 51 8623
s 1652
+ 1536 51
= 1 8626
= 8626 1
+ 1652 0
s 8629
+ 1536 0
s 8631
= 8632 193
add0 1652
law 8634
refl 8630
law 8636
subst 8633 8629 1652 8635 8637
addS 1652 0
law 8639
subst 8628 8630 8625 8638 8640
refl 8620
law 8642
subst 8627 8620 8625 8641 8643
= 8403 193
refl 402
law 8646
subst 8645 70 1652 8531 8647
subst 8619 8625 8620 8644 8648
subst 8619 8620 8420 8624 8649
refl 8616
law 8651
subst 8618 402 8420 8650 8652
* 1 8403
= 8416 8654
= 8415 1
+ 1039 51
spec 8476 51 8477
+ 899 51
= 1 8659
= 8659 1
+ 1039 0
s 8662
+ 899 0
s 8664
= 8665 193
add0 1039
law 8667
refl 8663
law 8669
subst 8666 8662 1039 8668 8670
addS 1039 0
law 8672
subst 8661 8663 1040 8671 8673
refl 8657
law 8675
subst 8660 8657 1040 8674 8676
= 8415 193
spec 8529 5 8530
refl 407
law 8680
subst 8678 69 1039 8679 8681
subst 8656 1040 8657 8677 8682
subst 8656 8657 8419 8658 8683
refl 408
law 8685
subst 8655 407 8419 8684 8686
subst 8418 8616 8421 8653 8687
subst 8418 8421 8414 8615 8688
subst 8417 408 8414 8689 8686
+ 8413 51
+ 1536 899
+ 8428 8692
+ 8693 51
= 8694 1
+ 51 8412
+ 8411 8696
+ 8428 216
+ 51 8437
= 8698 8699
* 17 7086
+ 8701 8
+ 8701 1
+ 5 8703
= 8702 8704
all 8705
spec 34 8411 1084
spec 8706 51 8707
spec 8700 8412 8708
+ 8412 51
+ 8411 8710
+ 8692 51
+ 8428 8712
= 8713 8437
= 8712 1
+ 1652 8419
+ 1536 216
= 8717 8454
spec 8446 51 8447
spec 8718 1039 8719
+ 1652 8657
+ 1536 8659
= 8722 8439
refl 8721
law 8724
subst 8723 8657 8419 8658 8725
+ 8692 1
+ 1536 900
= 8727 8728
+ 915 5
+ 8730 1
= 8731 8442
all 8732
spec 23 1652 1084
spec 8733 1039 8734
spec 8729 51 8735
subst 8715 8721 8716 8726 8736
subst 8715 8716 8696 8720 8737
refl 8711
law 8739
subst 8714 8710 8696 8738 8740
+ 8693 1
+ 8428 8727
= 8742 8743
+ 8701 5
+ 8745 1
= 8746 8702
all 8747
spec 23 8411 1084
spec 8748 8412 8749
spec 8744 51 8750
subst 8695 8711 8697 8741 8751
subst 8695 8697 8414 8709 8752
s 8413
= 1 8694
+ 8413 0
s 8756
+ 8693 0
s 8758
= 8759 193
add0 8413
law 8761
refl 8757
law 8763
subst 8760 8756 8413 8762 8764
addS 8413 0
law 8766
subst 8695 8757 8754 8765 8767
refl 8691
law 8769
subst 8755 8691 8754 8768 8770
= 8407 193
= 8406 1
* 1 1039
+ 8774 5
+ 1 8775
* 17 8776
* 5 899
+ 8778 17
+ 5 8779
* 112 8780
= 8781 1
* 17 8775
+ 70 8783
* 112 8779
+ 148 8785
= 8786 1
+ 1652 8783
+ 1536 8785
= 8789 8439
= 8785 1
* 17 8774
+ 8792 69
* 112 8778
+ 8794 348
= 8795 1
+ 8411 69
+ 8428 348
= 8798 8437
refl 8797
law 8800
subst 8799 69 1039 8679 8801
+ 1 348
= 8795 8803
= 8794 1
* 17 1039
* 1 8806
* 5 7770
= 8808 59
= 7770 1
* 1039 17
spec 8545 17 8546
* 69 17
= 7776 3315
refl 8813
law 8815
subst 8814 69 1039 8679 8816
= 1 7776
* 348 1
* 112 70
= 8819 8820
spec 7316 5 7317
spec 8821 17 8822
subst 8818 8813 8806 8823 8816
subst 8810 8813 8811 8817 8824
subst 8810 8811 8410 8812 8825
refl 8807
law 8827
subst 8809 8806 8410 8826 8828
* 1652 1039
spec 8523 1039 8524
* 70 1039
* 148 899
= 8833 7061
refl 8832
law 8835
subst 8834 70 1652 8531 8836
= 1 8833
spec 8506 1039 8536
subst 8838 8832 8792 8839 8836
subst 8805 8832 8830 8837 8840
subst 8805 8830 8807 8831 8841
subst 8805 8807 8411 8829 8842
refl 8793
law 8844
subst 8804 8792 8411 8843 8845
subst 8796 8797 8426 8802 8846
+ 8778 1
* 112 8848
+ 8794 238
= 8849 8850
spec 7283 8774 7284
spec 8851 5 8852
subst 8791 8793 8426 8847 8853
refl 8788
law 8855
subst 8790 8783 8426 8854 8856
+ 1 8785
= 8786 8858
refl 8784
law 8860
subst 8859 70 1652 8531 8861
subst 8787 8788 8432 8857 8862
spec 7283 1 7284
spec 6441 8775 8864
subst 8782 8784 8432 8863 8865
subst 8782 8432 8413 8449 8866
= 8406 238
= 8405 1
+ 8775 1
+ 8779 5
= 8871 1
+ 8774 13
+ 8778 8
+ 5 8848
= 8874 8875
* 17 7083
+ 8877 8
+ 8877 1
+ 5 8879
= 8878 8880
all 8881
spec 34 8774 1084
spec 8882 1 8883
spec 8876 5 8884
+ 8774 8
+ 8778 18
= 8887 8848
refl 8886
law 8889
subst 8888 8 13 6640 8890
+ 8779 1
+ 8778 25
= 8892 8893
+ 8877 5
+ 8895 1
= 8896 8878
all 8897
spec 23 8774 1084
spec 8898 5 8899
spec 8894 1 8900
subst 8872 8886 8873 8891 8901
subst 8872 8873 8776 8885 8902
= 8405 13
= 8404 1
* 5 8420
* 17 8423
= 8907 1
+ 5 8774
spec 5772 8774 5773
* 5 1652
+ 6425 8911
* 17 1536
+ 6428 8913
= 8914 1
+ 5 8911
+ 17 8913
= 8917 25
= 8913 1
* 64 17
spec 7386 17 7387
* 59 17
* 69 112
= 8923 3315
refl 8922
law 8925
subst 8924 59 64 1655 8926
= 1 8923
spec 84 17 8509
subst 8928 8922 8911 8929 8926
subst 8919 8922 8920 8927 8930
subst 8919 8920 8774 8921 8931
refl 8916
law 8933
subst 8918 8911 8774 8932 8934
+ 1 8913
= 8914 8936
refl 8912
law 8938
subst 8937 6425 5 6451 8939
subst 8915 8916 8909 8935 8940
spec 6458 1652 6459
subst 8908 8912 8909 8941 8942
subst 8908 8909 8775 8910 8943
= 8404 70
refl 403
law 8946
subst 8945 402 8420 8650 8947
subst 8905 8906 8775 8944 8948
refl 404
law 8950
subst 8904 403 8775 8949 8951
subst 8869 8870 8776 8903 8952
refl 405
law 8954
subst 8868 404 8776 8953 8955
subst 8773 8777 8413 8867 8956
refl 406
law 8958
subst 8772 405 8413 8957 8959
subst 8408 8754 8691 8771 8960
subst 8408 8691 8414 8753 8961
subst 8408 8414 408 8690 8962
gen 8963
gen 8964
gen 8965
mp 412 8402 8966
intro 8967
* 848 5
* 8352 1
s 8970
= 8969 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
= 58 364
imp 8979 89
all 8980
spec 4590 193 1084
spec 220 1 1084
mp 220 8982 8983
= 113 127
imp 8985 89
all 8986
imp 8987 89
imp 635 186
imp 1067 8989
spec 8057 17 8058
spec 8990 112 8991
+ 193 5
= 8993 17
spec 421 5 1084
+ 6 17
= 8996 1
+ 51 13
+ 168 5
= 1 8999
= 8999 1
+ 51 17
+ 9002 5
= 9003 1
+ 51 18
= 9005 216
refl 7912
law 9007
subst 9006 8 13 6640 9008
+ 9002 1
+ 51 25
= 9010 9011
spec 8458 5 8459
spec 9012 1 9013
subst 9004 7912 8998 9009 9014
= 8999 13
= 168 1
+ 5 51
spec 5772 51 5773
+ 17 51
= 1 9020
= 9020 1
+ 5 0
s 9023
+ 17 0
s 9025
= 9026 193
add0 5
law 9028
refl 9024
law 9030
subst 9027 9023 5 9029 9031
addS 5 0
law 9033
subst 9022 9024 6 9032 9034
refl 9018
law 9036
subst 9021 9018 6 9035 9037
subst 9017 9018 6591 9019 9038
refl 7
law 9040
subst 9016 6 6591 9039 9041
subst 9001 8456 8998 9015 9042
subst 9000 7 8998 9043 9041
+ 216 5
spec 8458 1 8459
spec 8457 5 9046
= 8996 42
= 6 1
+ 1 51
spec 15 1 1084
spec 14 51 9051
= 1 9018
= 9018 1
s 3327
= 9024 193
add0 1
law 9057
refl 9055
law 9059
subst 9056 3327 1 9058 9060
addS 1 0
law 9062
subst 9054 9055 193 9061 9063
refl 9050
law 9065
subst 9053 9050 193 9064 9066
subst 9049 9050 216 9052 9067
refl 8993
law 9069
subst 9048 193 216 9068 9070
subst 8997 9045 8998 9047 9071
subst 8997 8998 7 9044 9072
subst 8997 7 17 1084 9073
mp 8994 8995 9074
intro 9075
mp 423 8992 9076
mp 8988 9077 1084
mp 756 8984 9078
* 1998 5
s 8323
= 9080 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
* 848 1
* 847 847
* 847 9090
s 9091
= 9089 9092
imp 9093 89
all 9094
= 216 847
imp 9096 89
all 9097
imp 9098 89
spec 346 380 1084
= 216 568
imp 9101 89
all 9102
imp 9103 89
imp 229 9104
imp 3675 9105
spec 236 168 1084
spec 9106 364 9107
mp 3671 9108 5987
mp 3193 9109 1084
mp 9099 9100 9110
* 2030 5
s 8306
= 9112 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
* 561 17
* 561 1997
* 9121 9122
+ 9123 5
* 1998 9124
= 9125 9081
imp 9126 89
all 9127
imp 9128 89
* 283 847
* 3762 9130
+ 9131 1
spec 9118 9132 1084
* 848 9132
* 8352 9131
s 9135
= 9134 9136
spec 9127 9131 1084
= 9125 1
* 848 9131
+ 9140 9089
* 1998 9123
+ 9142 9080
= 9143 1
+ 9140 9092
* 1997 1997
* 1997 9146
s 9147
+ 9142 9148
= 9149 1
* 513 9131
s 9151
+ 9140 9152
* 883 9123
s 9154
+ 9142 9155
= 9156 1
+ 848 513
* 9158 9131
s 9159
+ 1998 883
* 9161 9123
s 9162
* 1 9123
s 9164
= 9163 9165
= 1 8322
= 8322 1
+ 283 168
* 9169 512
s 9170
+ 561 283
* 9172 519
s 9173
= 9174 1
+ 847 513
s 9176
= 1 9161
+ 1998 1
+ 1997 1
s 9180
= 9179 9181
spec 11 847 1084
spec 9182 513 9183
refl 9158
law 9185
subst 9178 9158 9177 9184 9186
= 9174 193
* 9172 1
+ 571 288
= 9189 9190
+ 563 5
* 9192 1
+ 5226 59
= 9193 9194
all 9195
spec 80 283 1084
spec 9196 168 9197
spec 9191 512 9198
refl 9171
law 9200
subst 9188 9170 9176 9199 9201
subst 9175 9177 9158 9187 9202
* 1 519
s 9204
= 8322 9205
+ 283 17
s 9207
= 1 9172
addS 283 17
law 9210
refl 9169
law 9212
subst 9209 9169 9208 9211 9213
= 563 193
+ 561 112
= 1 9216
refl 9207
law 9218
subst 9217 9207 127 1084 9219
refl 561
law 9221
subst 9215 127 9207 9220 9222
subst 6603 9208 9169 9214 9223
refl 8352
law 9225
subst 9206 561 9169 9224 9226
subst 9168 9171 9158 9203 9227
subst 9167 8352 9158 9228 9226
refl 9160
law 9230
subst 9166 9158 8352 9229 9231
+ 9140 9151
s 9233
+ 9142 9154
s 9235
= 9236 193
= 1 9162
* 9161 1
* 1998 1
* 883 1
+ 9240 9241
= 9239 9242
+ 2030 5
* 9244 1
* 2030 1
+ 9246 59
= 9245 9247
all 9248
spec 80 848 1084
spec 9249 513 9250
spec 9243 9131 9251
refl 9159
law 9253
subst 9238 9159 9233 9252 9254
refl 9234
law 9256
subst 9237 9233 9159 9255 9257
addS 9140 9151
law 9259
subst 9157 9234 9160 9258 9260
subst 9157 9160 9136 9232 9261
+ 9142 193
= 9149 9263
= 1 9154
= 9154 1
* 168 3762
* 512 9130
* 9267 9268
* 519 9122
* 1 9270
= 9271 9147
* 283 9121
= 1 9273
= 9273 1
* 283 3748
* 283 17
* 561 9277
= 9278 571
refl 9276
law 9280
subst 9279 3748 512 1084 9281
+ 8778 1536
+ 1039 9283
+ 5 9284
= 1 9278
= 9278 1
+ 5 1039
* 7225 9288
* 6574 7065
= 9290 1
+ 9288 9283
+ 7065 1
+ 17 900
= 9293 9294
spec 6331 1039 6332
spec 9295 9283 9296
* 51 9288
* 112 9288
+ 9298 9299
* 51 7065
* 127 7065
+ 9301 9302
= 9303 1
+ 9288 9299
+ 7065 9302
= 9306 9293
= 9302 1
+ 1536 8778
+ 1 915
= 8443 9310
spec 15 1536 1084
spec 9311 8778 9312
* 112 1039
+ 148 9314
* 127 899
+ 146 9316
= 9317 1
+ 1536 9314
+ 915 9316
= 9320 8443
= 9316 1
* 5 348
* 17 721
= 9324 70
refl 9323
law 9326
subst 9325 348 899 7476 9327
* 1536 17
* 915 1
* 17 1323
= 9330 9331
spec 8507 112 8508
spec 9332 17 9333
* 148 17
* 146 112
= 9336 3315
refl 9335
law 9338
subst 9337 148 1536 7811 9339
= 1 9336
* 146 1
* 127 70
= 9342 9343
spec 7786 5 7787
spec 9344 17 9345
subst 9341 9335 9314 9346 9339
subst 9322 9335 9329 9340 9347
subst 9322 9329 9323 9334 9348
subst 9322 9323 8778 9328 9349
refl 9319
law 9351
subst 9321 9314 8778 9350 9352
+ 1 9316
= 9317 9354
refl 9315
law 9356
subst 9355 148 1536 7811 9357
subst 9318 9319 9309 9353 9358
* 127 25
+ 146 1323
= 9360 9361
* 364 8
+ 3173 1665
= 9363 9364
all 9365
spec 74 112 1084
spec 9366 5 9367
spec 9362 1039 9368
subst 9308 9315 9309 9359 9369
subst 9308 9309 9283 9313 9370
refl 9305
law 9372
subst 9307 9299 9283 9371 9373
+ 1 9302
= 9303 9375
= 9301 1
* 51 1039
+ 6899 9378
+ 5966 7856
= 9380 1
+ 5 9378
+ 17 7856
= 9383 25
spec 56 1039 1084
refl 9382
law 9386
subst 9384 9378 1039 9385 9387
+ 1 7856
= 9380 9389
refl 9379
law 9391
subst 9390 6899 5 7870 9392
subst 9381 9382 9288 9388 9393
spec 7877 1039 7883
subst 9377 9379 9288 9394 9395
refl 9300
law 9397
subst 9376 9298 9288 9396 9398
subst 9304 9305 9292 9374 9399
spec 7977 9288 7978
subst 9291 9300 9292 9400 9401
subst 9291 9292 9285 9297 9402
* 7225 3748
* 6574 9277
= 9405 7975
= 9277 1
* 9002 5
* 7225 17
= 9409 1
+ 6899 69
+ 5966 348
= 9412 1
+ 5 69
+ 17 348
= 9415 25
refl 9414
law 9417
subst 9416 69 1039 8679 9418
= 9412 8803
refl 9411
law 9421
subst 9420 6899 5 7870 9422
subst 9413 9414 9288 9419 9423
= 7957 7960
spec 6595 17 6596
spec 9425 5 9426
subst 9410 9411 9288 9424 9427
= 9277 1652
= 283 1
spec 4311 51 4312
= 1 7432
= 7432 1
= 7437 193
add0 17
law 9435
refl 9026
law 9437
subst 9434 9025 17 9436 9438
addS 17 0
law 9440
subst 9433 9026 168 9439 9441
refl 9020
law 9443
subst 9432 9020 168 9442 9444
subst 9430 9020 9002 9431 9445
refl 3748
law 9447
subst 9429 168 9002 9446 9448
subst 9407 9408 9288 9428 9449
refl 9404
law 9451
subst 9406 3748 9288 9450 9452
* 1 9277
= 9278 9454
subst 9455 283 7225 7450 9281
subst 9287 9404 9289 9453 9456
subst 9287 9289 9285 9403 9457
subst 9286 9276 9285 9458 9281
+ 5 1536
* 9002 9460
+ 17 915
* 7225 9462
= 9463 1
+ 1039 8778
+ 9460 9465
+ 899 8877
+ 9462 9467
= 9468 1
+ 1536 9465
+ 5 9470
+ 915 9467
+ 17 9472
= 9473 25
= 9472 1
+ 1039 9309
+ 915 8877
+ 899 9477
= 9478 900
refl 9476
law 9480
subst 9479 9309 9283 9313 9481
+ 915 900
+ 899 8443
= 9483 9484
+ 7196 8
+ 7196 1
+ 5 9487
= 9486 9488
all 9489
spec 34 1536 1084
spec 9490 1039 9491
spec 9485 8778 9492
subst 9475 9476 9284 9482 9493
refl 9471
law 9495
subst 9474 9470 9284 9494 9496
+ 9462 1
+ 17 8443
= 9498 9499
spec 6331 1536 6332
spec 9500 9465 9501
subst 9469 9471 9285 9497 9502
* 51 9460
* 17 9460
+ 9504 9505
* 51 9462
* 112 9462
+ 9507 9508
= 9509 1
+ 9460 9505
+ 9462 9508
= 9512 9498
= 9508 1
+ 69 8913
* 112 915
+ 348 9516
= 9517 1
+ 1039 8913
+ 899 9516
= 9520 900
= 9516 1
* 1039 112
spec 8545 112 8546
* 348 127
= 9525 3317
refl 8923
law 9527
subst 9526 69 1039 8679 9528
= 1 9525
spec 8821 112 8822
subst 9530 8923 8913 9531 9528
subst 9522 8923 9523 9529 9532
subst 9522 9523 8778 9524 9533
refl 9519
law 9535
subst 9521 8913 8778 9534 9536
+ 1 9516
= 9517 9538
refl 9515
law 9540
subst 9539 69 1039 8679 9541
subst 9518 9519 9465 9537 9542
* 112 25
+ 348 238
= 9544 9545
spec 7283 5 7284
spec 9546 1536 9547
subst 9514 9515 9465 9543 9548
refl 9511
law 9550
subst 9513 9505 9465 9549 9551
+ 1 9508
= 9509 9553
= 9507 1
+ 6899 8582
* 51 915
+ 5966 9557
= 9558 1
+ 5 8582
+ 17 9557
= 9561 25
spec 56 1536 1084
refl 9560
law 9564
subst 9562 8582 1536 9563 9565
+ 1 9557
= 9558 9567
refl 9556
law 9569
subst 9568 6899 5 7870 9570
subst 9559 9560 9460 9566 9571
spec 7877 1536 7883
subst 9555 9556 9460 9572 9573
refl 9506
law 9575
subst 9554 9504 9460 9574 9576
subst 9510 9511 9466 9552 9577
spec 9425 9460 9426
subst 9464 9506 9466 9578 9579
subst 9464 9466 9285 9503 9580
* 9002 3762
* 7225 9121
= 9583 7957
= 9121 1
* 7225 5
* 6574 17
= 9587 1
+ 6899 148
+ 5966 146
= 9590 1
+ 5 148
+ 17 146
= 9593 25
refl 9592
law 9595
subst 9594 148 1536 7811 9596
+ 1 146
= 9590 9598
refl 9589
law 9600
subst 9599 6899 5 7870 9601
subst 9591 9592 9460 9597 9602
spec 7977 5 7978
subst 9588 9589 9460 9603 9604
= 9121 1652
refl 3762
law 9607
subst 9606 283 7225 7450 9608
subst 9585 9586 9460 9605 9609
refl 9582
law 9611
subst 9584 3762 9460 9610 9612
* 1 9121
= 9273 9614
refl 9267
law 9616
subst 9615 168 9002 9446 9617
subst 9275 9582 9461 9613 9618
subst 9275 9461 9285 9581 9619
subst 9275 9285 9276 9459 9620
subst 9275 9276 847 9282 9621
subst 9274 9267 847 9622 9617
* 1997 1
= 9624 9147
= 1 9270
= 9270 1
* 512 283
* 9628 847
* 519 561
* 9630 1997
* 1 1997
= 9631 9632
* 519 1
= 9634 9204
spec 66 512 1084
spec 9635 283 9636
refl 9629
law 9638
subst 9633 9628 847 9637 9639
= 1 9631
* 9630 1
* 519 571
= 9642 9643
* 3546 1
* 690 59
= 9645 9646
all 9647
spec 86 512 1084
spec 9648 283 9649
spec 9644 847 9650
subst 9641 9629 9268 9651 9639
subst 9627 9629 9090 9640 9652
refl 9268
law 9654
subst 9626 9268 9090 9653 9655
refl 9091
law 9657
subst 9625 9090 9268 9656 9658
subst 9272 847 9267 9623 9659
* 9121 1
* 883 9661
* 9273 9634
= 9662 9663
* 6069 59
* 690 1
* 568 9666
= 9665 9667
all 9668
* 5223 59
* 3969 70
= 9670 9671
all 9672
all 9673
spec 354 168 1084
spec 9674 512 9675
spec 9669 3762 9676
spec 9664 9130 9677
subst 9266 9269 9091 9660 9678
refl 9151
law 9680
subst 9265 9151 9091 9679 9681
refl 9145
law 9683
subst 9264 9091 9151 9682 9684
subst 9150 9153 9136 9262 9685
+ 9142 1
= 9143 9687
refl 9141
law 9689
subst 9688 9089 9092 1084 9690
subst 9144 9145 9136 9686 9691
+ 9123 1
* 1998 9693
+ 9142 9240
= 9694 9695
* 2030 8
+ 9112 9246
= 9697 9698
all 9699
spec 74 848 1084
spec 9700 9131 9701
spec 9696 1 9702
subst 9139 9141 9136 9692 9703
mp 9137 9138 9704
intro 9705
mp 9129 9133 9706
intro 9707
mp 9120 1084 9708
intro 9709
gen 9710
mp 9095 9111 9711
intro 9712
dne 9713
mp 9088 1084 9714
intro 9715
gen 9716
mp 8981 9079 9717
intro 9718
dne 9719
mp 8978 1084 9720
intro 9721
gen 9722
mp 378 1084 9723
intro 9724
dne 9725
intro 9726
intro 9727
intro 9728
intro 9729
gen 9730
gen 9731
gen 9732
gen 9733
mp 401 8968 9734
intro 9735
* 721 69
= 9737 1
* 112 83
* 112 69
* 127 9740
= 9741 1
* 112 7385
* 146 148
= 1 9744
spec 9344 70 9345
refl 350
law 9747
subst 9745 350 9743 9746 9748
= 9741 1323
= 9740 1
* 17 148
= 1 9752
= 9752 1
= 9752 70
refl 7385
law 9756
subst 9755 70 1652 8531 9757
subst 9754 8911 8774 8932 9758
subst 9753 7385 8774 9759 9757
* 17 64
= 9314 1
* 1 69
= 9323 59
refl 9763
law 9765
subst 9764 69 1039 8679 9766
* 1652 5
spec 8523 5 8524
* 70 5
= 9335 1652
refl 9770
law 9772
subst 9771 70 1652 8531 9773
= 1 9335
spec 8506 5 8536
subst 9775 9770 9761 9776 9773
subst 9762 9770 9768 9774 9777
subst 9762 9768 9763 9769 9778
subst 9762 9763 8774 9767 9779
= 9740 238
refl 83
law 9782
subst 9781 59 64 1655 9783
subst 9751 9761 8774 9780 9784
subst 9751 8774 7385 9760 9785
refl 9739
law 9787
subst 9750 83 7385 9786 9788
subst 9742 9743 350 9749 9789
spec 7785 59 7788
subst 9738 9739 350 9790 9791
gen 9792
gen 9793
gen 9794
gen 9795
mp 355 9736 9796
intro 9797
spec 337 1 1084
mp 229 9799 1084
* 17 8409
s 9801
= 3751 9802
imp 9803 89
all 9804
imp 9805 89
s 59
* 6 9807
= 9808 341
spec 9804 9807 1084
s 64
* 193 9811
* 1 1
* 1 9813
s 9814
= 9812 9815
subst 4900 5 193 1084 4902
s 6
* 6 5
s 9819
* 9818 9820
= 9821 1
+ 9813 9814
+ 9813 9823
+ 9813 9824
+ 1 9825
+ 1 9826
+ 1 9827
+ 51 9828
+ 51 9829
* 193 193
* 193 9831
s 9832
* 6 6
* 6 9834
s 9835
= 1 9836
= 9836 1
+ 9829 51
+ 339 340
+ 339 9840
+ 339 9841
+ 5 9842
+ 5 9843
+ 5 9844
+ 51 9845
+ 9846 51
= 9847 1
+ 9828 51
+ 51 9849
+ 9845 51
+ 51 9851
= 9852 216
= 9851 1
+ 51 9827
+ 1 9855
spec 7913 9827 7915
+ 9827 51
+ 1 9858
+ 9844 51
+ 5 9860
= 9861 8
= 9860 1
+ 51 9826
+ 1 9864
spec 7913 9826 7915
+ 9826 51
+ 1 9867
+ 9843 51
+ 5 9869
= 9870 8
= 9869 1
+ 51 9825
+ 1 9873
spec 7913 9825 7915
+ 9825 51
+ 1 9876
+ 9842 51
+ 5 9878
= 9879 8
= 9878 1
+ 51 9824
+ 9813 9882
+ 339 216
+ 339 1
+ 51 9885
= 9884 9886
+ 8409 8
+ 8409 1
+ 5 9889
= 9888 9890
all 9891
spec 34 9813 1084
spec 9892 51 9893
spec 9887 9824 9894
+ 9824 51
+ 9813 9896
+ 9841 51
+ 339 9898
= 9899 9885
= 9898 1
+ 51 9823
+ 9813 9902
spec 9887 9823 9894
+ 9823 51
+ 9813 9905
+ 9840 51
+ 339 9907
= 9908 9885
= 9907 1
+ 51 9814
+ 9813 9911
spec 9887 9814 9894
+ 9814 51
+ 9813 9914
+ 340 51
+ 339 9916
= 9917 9885
+ 340 1
+ 1 340
= 9919 9920
spec 15 9814 1084
spec 9921 51 9922
refl 9915
law 9924
subst 9918 9914 9911 9923 9925
+ 9840 1
+ 339 9919
= 9927 9928
+ 8409 5
+ 9930 1
= 9931 9888
all 9932
spec 23 9813 1084
spec 9933 9814 9934
spec 9929 51 9935
subst 9910 9915 9912 9926 9936
subst 9910 9912 9902 9913 9937
refl 9906
law 9939
subst 9909 9905 9902 9938 9940
+ 9841 1
+ 339 9927
= 9942 9943
spec 9933 9823 9934
spec 9944 51 9945
subst 9901 9906 9903 9941 9946
subst 9901 9903 9882 9904 9947
refl 9897
law 9949
subst 9900 9896 9882 9948 9950
+ 9842 1
+ 339 9942
= 9952 9953
spec 9933 9824 9934
spec 9954 51 9955
subst 9881 9897 9883 9951 9956
subst 9881 9883 9873 9895 9957
refl 9877
law 9959
subst 9880 9876 9873 9958 9960
+ 9843 1
+ 5 9952
= 9962 9963
spec 22 9825 6374
spec 9964 51 9965
subst 9872 9877 9874 9961 9966
subst 9872 9874 9864 9875 9967
refl 9868
law 9969
subst 9871 9867 9864 9968 9970
+ 9844 1
+ 5 9962
= 9972 9973
spec 22 9826 6374
spec 9974 51 9975
subst 9863 9868 9865 9971 9976
subst 9863 9865 9855 9866 9977
refl 9859
law 9979
subst 9862 9858 9855 9978 9980
+ 9845 1
+ 5 9972
= 9982 9983
spec 22 9827 6374
spec 9984 51 9985
subst 9854 9859 9856 9981 9986
subst 9854 9856 9829 9857 9987
refl 9850
law 9989
subst 9853 9849 9829 9988 9990
+ 9846 1
+ 51 9982
= 9992 9993
spec 8458 9828 8459
spec 9994 51 9995
subst 9848 9850 9830 9991 9996
s 9829
= 1 9847
+ 9829 0
s 10000
+ 9846 0
s 10002
= 10003 193
add0 9829
law 10005
refl 10001
law 10007
subst 10004 10000 9829 10006 10008
addS 9829 0
law 10010
subst 9848 10001 9998 10009 10011
refl 9839
law 10013
subst 9999 9839 9998 10012 10014
= 9836 193
= 9835 1
+ 1 9813
+ 1 10018
+ 51 10019
* 216 10020
+ 5 339
+ 5 10022
+ 51 10023
* 6591 10024
= 10025 1
+ 1 9824
+ 10020 10027
+ 5 9841
+ 10024 10029
= 10030 1
+ 10019 10027
+ 51 10032
+ 10023 10029
+ 51 10034
= 10035 216
= 10034 1
+ 10018 10027
+ 1 10038
+ 10022 10029
+ 5 10040
= 10041 8
= 10040 1
+ 9813 10027
+ 1 10044
+ 339 10029
+ 5 10046
= 10047 8
+ 339 8
+ 5 9885
= 10049 10050
spec 9892 1 9893
spec 10051 9824 10052
refl 10045
law 10054
subst 10048 10044 9826 10053 10055
+ 10022 1
= 10057 10050
spec 22 9813 6374
spec 10058 10027 10059
subst 10043 10045 9827 10056 10060
refl 10039
law 10062
subst 10042 10038 9827 10061 10063
+ 10023 1
+ 5 10057
= 10065 10066
spec 22 10018 6374
spec 10067 10027 10068
subst 10037 10039 9828 10064 10069
refl 10033
law 10071
subst 10036 10032 9828 10070 10072
+ 10024 1
+ 51 10065
= 10074 10075
spec 8458 10019 8459
spec 10076 10027 10077
subst 10031 10033 9829 10073 10078
* 51 10020
* 1 10020
+ 10080 10081
* 51 10024
* 5 10024
+ 10083 10084
= 10085 1
+ 10020 10081
+ 10024 10084
= 10088 10074
= 10084 1
* 1 10019
+ 52 10091
* 5 10023
+ 6425 10093
= 10094 1
+ 1 10091
+ 5 10093
= 10097 8
= 10093 1
* 1 10018
+ 9813 10100
* 5 10022
+ 339 10102
= 10103 9885
* 5 8
+ 339 59
= 10105 10106
spec 73 1 6479
spec 10107 9813 10108
refl 10101
law 10110
subst 10104 10100 9823 10109 10111
spec 10107 10018 10108
subst 10099 10101 9824 10112 10113
refl 10096
law 10115
subst 10098 10091 9824 10114 10116
+ 1 10093
= 10094 10118
refl 10092
law 10120
subst 10119 52 1 6487 10121
subst 10095 10096 10027 10117 10122
spec 6494 10019 6495
subst 10090 10092 10027 10123 10124
refl 10087
law 10126
subst 10089 10081 10027 10125 10127
+ 1 10084
= 10085 10129
= 10083 1
* 51 10019
+ 8579 10132
* 51 10023
+ 8579 10134
= 10135 1
+ 51 10132
+ 51 10134
= 10138 216
= 10134 1
* 51 10018
+ 55 10141
* 51 10022
+ 6899 10143
= 10144 1
+ 1 10141
+ 5 10143
= 10147 8
= 10143 1
* 51 9813
+ 55 10150
* 51 339
+ 6899 10152
= 10153 1
+ 1 10150
+ 5 10152
= 10156 8
spec 56 9813 1084
refl 10155
law 10159
subst 10157 10150 9813 10158 10160
+ 1 10152
= 10153 10162
refl 10151
law 10164
subst 10163 55 1 6992 10165
subst 10154 10155 10018 10161 10166
spec 7881 1 7882
spec 7880 9813 10168
subst 10149 10151 10018 10167 10169
refl 10146
law 10171
subst 10148 10141 10018 10170 10172
+ 1 10143
= 10144 10174
refl 10142
law 10176
subst 10175 55 1 6992 10177
subst 10145 10146 10019 10173 10178
spec 7880 10018 10168
subst 10140 10142 10019 10179 10180
refl 10137
law 10182
subst 10139 10132 10019 10181 10183
+ 1 10134
= 10135 10185
refl 10133
law 10187
subst 10186 8579 51 8594 10188
subst 10136 10137 10020 10184 10189
spec 8601 10019 8602
subst 10131 10133 10020 10190 10191
refl 10082
law 10193
subst 10130 10080 10020 10192 10194
subst 10086 10087 10028 10128 10195
spec 6595 1 6596
spec 6594 10020 10197
subst 10026 10082 10028 10196 10198
subst 10026 10028 9829 10079 10199
* 216 9831
* 6591 9834
= 10202 6592
= 9834 1
* 216 216
* 6591 6591
= 10206 1
+ 216 10018
spec 8457 10018 9046
* 1 216
+ 8599 10210
* 51 6591
* 5 6591
+ 10212 10213
= 10214 1
+ 216 10210
+ 6591 10213
= 10217 8456
= 10213 1
+ 52 9813
+ 6425 339
+ 1 339
= 10221 10222
refl 10220
law 10224
subst 10223 52 1 6487 10225
spec 6494 1 6495
subst 10219 10220 10018 10226 10227
refl 10216
law 10229
subst 10218 10210 10018 10228 10230
+ 1 10213
= 10214 10232
= 10212 1
+ 8579 6899
= 10235 1
+ 51 55
+ 51 6899
= 10238 216
refl 10237
law 10240
subst 10239 55 1 6992 10241
+ 1 6899
= 10235 10243
refl 8600
law 10245
subst 10244 8579 51 8594 10246
subst 10236 10237 216 10242 10247
spec 8601 1 8602
subst 10234 8600 216 10248 10249
refl 10211
law 10251
subst 10233 8599 216 10250 10252
subst 10215 10216 10208 10231 10253
spec 6594 216 10197
subst 10207 10211 10208 10254 10255
subst 10207 10208 10020 10209 10256
* 216 193
* 6591 6
= 10259 6592
refl 10258
law 10261
subst 10260 193 216 9068 10262
* 1 6
= 9834 10264
refl 9831
law 10266
subst 10265 193 216 9068 10267
subst 10204 10258 10205 10263 10268
subst 10204 10205 10020 10257 10269
refl 10201
law 10271
subst 10203 9831 10020 10270 10272
* 1 9834
= 9835 10274
refl 9832
law 10276
subst 10275 193 216 9068 10277
subst 10017 10201 10021 10273 10278
subst 10017 10021 9829 10200 10279
refl 9833
law 10281
subst 10016 9832 9829 10280 10282
subst 9838 9998 9839 10015 10283
subst 9838 9839 9830 9997 10284
subst 9837 9833 9830 10285 10282
+ 51 216
+ 51 10018
* 10287 10288
+ 51 6591
+ 51 10022
* 10290 10291
= 10292 1
+ 1 10027
+ 51 10294
+ 10288 10295
+ 5 10029
+ 51 10297
+ 10291 10298
= 10299 1
+ 10018 10295
+ 51 10301
+ 10022 10298
+ 51 10303
= 10304 216
= 10303 1
+ 9813 10295
+ 1 10307
+ 339 10298
+ 5 10309
= 10310 8
= 10309 1
+ 9813 10294
+ 51 10313
+ 339 10297
+ 51 10315
= 10316 216
= 10315 1
spec 10051 10027 10052
subst 10318 10045 9827 10056 10319
refl 10314
law 10321
subst 10317 10313 9827 10320 10322
spec 9887 10294 9894
subst 10312 10314 9855 10323 10324
refl 10308
law 10326
subst 10311 10307 9855 10325 10327
spec 10058 10295 10059
subst 10306 10308 9856 10328 10329
subst 10306 9856 9829 9857 10330
refl 10302
law 10332
subst 10305 10301 9829 10331 10333
+ 10291 1
+ 51 10057
= 10335 10336
spec 8458 10018 8459
spec 10337 10295 10338
subst 10300 10302 9830 10334 10339
* 51 10288
* 216 10288
+ 10341 10342
* 51 10291
* 6591 10291
+ 10344 10345
= 10346 1
+ 10288 10342
+ 10291 10345
= 10349 10335
= 10345 1
+ 1 9823
+ 10288 10352
+ 5 9840
+ 10291 10354
= 10355 1
+ 10018 10352
+ 51 10357
+ 10022 10354
+ 51 10359
= 10360 216
= 10359 1
+ 9813 10352
+ 1 10363
+ 339 10354
+ 5 10365
= 10366 8
spec 10051 9823 10052
refl 10364
law 10369
subst 10367 10363 10027 10368 10370
spec 10058 10352 10059
subst 10362 10364 10294 10371 10372
refl 10358
law 10374
subst 10361 10357 10294 10373 10375
spec 10337 10352 10338
subst 10356 10358 10295 10376 10377
* 1 10288
+ 10341 10379
* 5 10291
+ 10344 10381
= 10382 1
+ 10288 10379
+ 10291 10381
= 10385 10335
= 10381 1
+ 52 10100
+ 6425 10102
= 10389 1
+ 1 10100
+ 5 10102
= 10392 8
refl 10391
law 10394
subst 10393 10100 9823 10109 10395
+ 1 10102
= 10389 10397
refl 10388
law 10399
subst 10398 52 1 6487 10400
subst 10390 10391 10352 10396 10401
spec 6494 10018 6495
subst 10387 10388 10352 10402 10403
refl 10384
law 10405
subst 10386 10379 10352 10404 10406
+ 1 10381
= 10382 10408
= 10344 1
+ 8579 10141
+ 8579 10143
= 10412 1
+ 51 10141
+ 51 10143
= 10415 216
refl 10414
law 10417
subst 10416 10141 10018 10170 10418
= 10412 10174
refl 10411
law 10421
subst 10420 8579 51 8594 10422
subst 10413 10414 10288 10419 10423
spec 8601 10018 8602
subst 10410 10411 10288 10424 10425
refl 10380
law 10427
subst 10409 10341 10288 10426 10428
subst 10383 10384 10353 10407 10429
spec 6594 10288 10197
subst 10351 10380 10353 10430 10431
subst 10351 10353 10295 10378 10432
refl 10348
law 10434
subst 10350 10342 10295 10433 10435
+ 1 10345
= 10346 10437
refl 10343
law 10439
subst 10438 10341 10288 10426 10440
subst 10347 10348 10296 10436 10441
* 10290 1
+ 55 6592
= 10443 10444
spec 6595 216 6596
spec 10445 10288 10446
subst 10293 10343 10296 10442 10447
subst 10293 10296 9830 10340 10448
* 193 1
s 10450
* 10287 10451
* 10290 9820
= 10453 10443
= 9820 1
+ 10018 51
+ 10022 51
= 10457 1
+ 51 9813
+ 1 10459
spec 7913 9813 7915
+ 9813 51
+ 1 10462
+ 339 51
+ 5 10464
= 10465 8
= 9885 10222
spec 15 9813 1084
spec 10467 51 10468
refl 10463
law 10470
subst 10466 10462 10459 10469 10471
spec 10058 51 10059
subst 10458 10463 10460 10472 10473
subst 10458 10460 10288 10461 10474
s 10018
= 1 10457
+ 10018 0
s 10478
+ 10022 0
s 10480
= 10481 193
add0 10018
law 10483
refl 10479
law 10485
subst 10482 10478 10018 10484 10486
addS 10018 0
law 10488
subst 10458 10479 10476 10487 10489
refl 10456
law 10491
subst 10477 10456 10476 10490 10492
= 9820 193
= 9819 1
* 216 1
* 6591 5
= 10497 1
+ 55 9813
+ 6899 339
= 10500 10222
refl 10499
law 10502
subst 10501 55 1 6992 10503
spec 6594 1 10197
subst 10498 10499 10018 10504 10505
= 9819 64
refl 10450
law 10508
subst 10507 193 216 9068 10509
subst 10495 10496 10018 10506 10510
refl 10451
law 10512
subst 10494 10450 10018 10511 10513
subst 10455 10476 10456 10493 10514
subst 10455 10456 10288 10475 10515
refl 10452
law 10517
subst 10454 10451 10288 10516 10518
* 1 9820
= 9821 10520
s 193
= 9818 1
+ 216 51
+ 6591 51
= 10525 1
+ 51 9050
+ 51 9018
= 10528 216
refl 10527
law 10530
subst 10529 9050 216 9052 10531
spec 8457 51 9046
subst 10526 10527 10287 10532 10533
s 216
= 1 10525
+ 216 0
s 10537
+ 6591 0
s 10539
= 10540 193
add0 216
law 10542
refl 10538
law 10544
subst 10541 10537 216 10543 10545
addS 216 0
law 10547
subst 10526 10538 10535 10546 10548
refl 10524
law 10550
subst 10536 10524 10535 10549 10551
= 9818 193
refl 10522
law 10554
subst 10553 193 216 9068 10555
subst 10523 10535 10524 10552 10556
subst 10523 10524 10287 10534 10557
* 10522 10451
refl 10559
law 10560
subst 10521 10522 10287 10558 10561
subst 9822 10452 10289 10519 10562
subst 9822 10289 9830 10449 10563
subst 9822 9830 9833 10286 10564
subst 9816 193 5 9817 10565
mp 9809 9810 10566
intro 10567
mp 9806 1084 10568
intro 10569
gen 10570
mp 196 9800 10571
intro 10572
dne 10573
intro 10574
gen 10575
mp 347 9798 10576
intro 10577
spec 198 1 1084
spec 3383 1 3384
mp 229 10580 1084
subst 2136 1 0 1084 2224
mp 3298 10581 10582
intro 10583
mp 192 10579 10584
intro 10585
gen 10586
mp 338 10578 10587
intro 10588
imp 316 89
all 10590
= 5044 17
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 616 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
* 193 5
spec 300 10602 1084
spec 10601 17 10603
imp 624 89
all 10605
imp 10606 89
spec 10605 1 1084
imp 5051 624
* 381 1
+ 10610 5
= 10611 512
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 1002 10616
imp 10617 89
imp 10618 1011
all 10619
= 309 519
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 307 10625
imp 10626 89
= 519 318
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
imp 307 10632
imp 10633 89
imp 10627 10634
all 10635
all 10636
spec 329 112 1084
spec 10637 17 10638
spec 10620 5 10639
spec 10609 1 10640
mp 316 10641 1084
mp 325 10608 10642
intro 10643
mp 10607 1084 10644
intro 10645
gen 10646
mp 10591 10604 10647
intro 10648
dne 10649
gen 10650
gen 10651
gen 10652
mp 336 10589 10653
intro 10654
mp 315 1084 5174
intro 10656
dne 10657
mp 307 1084 10658
mp 313 1084 1084
intro 10660
intro 10661
mp 315 1084 10662
intro 10663
dne 10664
spec 464 1 1084
= 1 5187
subst 10667 309 127 1084 5195
subst 3727 309 318 5196 10668
mp 319 10666 10669
intro 10670
mp 466 1084 10671
intro 10672
gen 10673
mp 312 10665 10674
intro 10675
dne 10676
mp 322 10659 10677
intro 10678
intro 10679
gen 10680
gen 10681
gen 10682
gen 10683
mp 330 10655 10684
intro 10685
= 289 168
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 287 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 299 10696
all 10697
= 7 168
imp 10699 89
all 10700
imp 10701 89
+ 3751 5
= 10703 0
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10702 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
ind 299
+ 58 0
= 10715 0
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 220 10720
imp 10721 89
spec 10711 0 1084
mp 220 1084 8983
* 193 0
+ 10725 0
= 10726 0
spec 10717 0 1084
* 6 0
+ 10729 0
= 10730 1
mul0 193
law 10732
add0 10725
law 10734
subst 10731 10725 0 10733 10735
mp 10727 10728 10736
intro 10737
mp 10719 10724 10738
intro 10739
mp 10722 10723 10740
intro 10741
mp 10713 10714 10742
+ 571 5
= 10744 283
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 8079 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
mp 293 1084 1084
intro 10755
intro 10756
mp 295 1084 10757
intro 10758
dne 10759
+ 5226 5
= 10761 561
imp 10762 89
all 10763
imp 10764 89
imp 10765 89
imp 8169 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
= 6 283
imp 10772 89
+ 1115 1
= 10774 561
imp 10775 89
all 10776
imp 10777 89
+ 571 168
= 10779 283
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10778 10784
imp 10785 89
spec 10769 6 1084
imp 9017 89
+ 1042 1
= 10789 5
imp 10790 89
all 10791
imp 10792 89
imp 10788 10793
imp 1182 10794
spec 210 6 1084
spec 10795 283 10796
mp 1134 10797 1084
mp 10773 10798 1084
mp 10778 1084 10799
+ 288 6
= 10801 168
spec 10781 1 1084
+ 568 168
= 10804 1
s 289
s 5217
= 10807 193
refl 10806
law 10809
subst 10808 289 17 1084 10810
addS 288 5
law 10812
subst 10805 10806 168 10811 10813
mp 10802 10803 10814
intro 10815
mp 10783 10800 10816
intro 10817
mp 10786 10787 10818
intro 10819
mp 10771 1084 10820
intro 10821
+ 571 0
= 10823 283
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 3675 10828
imp 10829 89
spec 10769 0 1084
spec 220 112 1084
mp 3675 1084 10832
* 283 193
+ 10834 0
= 10835 168
spec 10825 193 1084
+ 5640 0
= 10838 1
+ 288 283
= 5484 1
+ 64 1
+ 64 168
= 10842 10843
= 1 561
= 1 168
refl 6
law 10847
subst 10846 6 283 1084 10848
refl 283
law 10850
subst 10845 283 6 10849 10851
+ 58 6
refl 10853
law 10854
subst 10844 6 283 10852 10855
subst 10841 10801 168 10814 10856
mulS 283 1
law 10858
add0 10834
law 10860
subst 10839 10834 10840 10859 10861
subst 10839 10840 168 10857 10862
mp 10836 10837 10863
intro 10864
mp 10827 10833 10865
intro 10866
mp 10830 10831 10867
intro 10868
mp 10771 1084 10869
intro 10870
mp 10773 10822 10871
intro 10872
dne 10873
mp 10771 1084 10874
intro 10875
gen 10876
mp 292 10760 10877
intro 10878
dne 10879
intro 10880
mp 295 1084 5373
intro 10882
dne 10883
mp 287 10881 10884
mp 10754 1084 10885
intro 10886
gen 10887
mp 298 1084 10888
intro 10889
dne 10890
intro 10891
gen 10892
mp 10698 10743 10893
gen 10894
mp 301 10686 10895
intro 10896
= 8 283
imp 10898 89
all 10899
imp 10900 89
imp 10901 268
imp 229 10902
all 10903
imp 10904 272
imp 10905 89
imp 10906 89
imp 229 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 280 10912
all 10913
= 8 0
imp 10915 89
all 10916
imp 10917 89
imp 10918 268
imp 229 10919
all 10920
imp 10921 200
imp 10922 89
imp 10923 89
imp 229 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
ind 280
= 59 168
imp 10931 89
all 10932
imp 10933 89
imp 10918 10934
imp 229 10935
all 10936
imp 102 89
imp 10937 10938
imp 10939 89
imp 10940 89
imp 220 10941
imp 10942 89
spec 10927 193 1084
= 216 0
imp 10945 89
all 10946
imp 10947 89
spec 181 0 1084
spec 3394 1 3395
spec 3393 0 10950
mp 229 10951 1084
mp 10918 10952 1084
mp 10948 10949 10953
intro 10954
dne 10955
intro 10956
intro 10957
gen 10958
mp 10937 1084 10959
mp 102 10960 5026
intro 10961
mp 10940 10724 10962
intro 10963
mp 10943 10944 10964
intro 10965
mp 10929 10930 10966
= 8 561
imp 10968 89
all 10969
imp 10970 89
imp 10971 268
imp 229 10972
all 10973
imp 635 89
imp 10974 10975
imp 10976 89
imp 10977 89
imp 229 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
* 5 168
= 216 10984
imp 10985 89
all 10986
imp 10987 89
* 17 283
= 59 10989
imp 10990 89
all 10991
imp 10992 89
imp 10901 10993
imp 229 10994
all 10995
= 113 10984
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10996 11001
imp 11002 89
imp 11003 89
imp 10988 11004
imp 11005 89
spec 10981 10264 1084
spec 236 1 1084
spec 235 6 11008
mp 229 11009 1084
spec 220 5 1084
mp 3389 11010 11011
mp 10988 1084 11012
imp 10846 89
= 70 112
imp 11015 89
all 11016
imp 11017 89
= 70 148
imp 11019 89
all 11020
imp 11021 89
imp 11018 11022
spec 249 1 1084
spec 248 5 11024
spec 11023 168 11025
imp 363 416
imp 229 11027
spec 11028 1 1084
mp 229 11029 1084
spec 251 17 8287
spec 209 168 5746
mp 10901 11032 1084
mp 11014 11033 1084
mp 287 11031 11034
mp 264 11030 11035
mp 268 11026 11036
mp 10993 1084 11037
intro 11038
= 64 10984
spec 10991 5 1084
= 1652 10989
subst 2136 1 168 1084 2224
* 1 283
= 288 11044
spec 66 168 1084
spec 11045 5 11046
subst 11042 168 1 11043 11047
mp 11040 11041 11048
intro 11049
mp 10993 1084 11050
intro 11051
mp 11014 11039 11052
intro 11053
dne 11054
intro 11055
intro 11056
gen 11057
mp 10996 1084 11058
= 8 10984
imp 11060 89
all 11061
imp 11062 89
spec 4303 1 4304
spec 5904 10264 11064
mp 121 11065 1084
spec 259 1 1084
spec 258 6 11067
mp 3389 11068 11011
mp 11063 11066 11069
mp 11000 11059 11070
intro 11071
mp 11003 11013 11072
intro 11073
mp 11006 11007 11074
intro 11075
intro 11076
mp 121 1084 1084
intro 11078
intro 11079
mp 273 1084 11080
intro 11081
dne 11082
mp 121 11077 11083
intro 11084
mp 271 1084 1084
intro 11086
intro 11087
mp 273 1084 11088
intro 11089
dne 11090
mp 271 11085 11091
intro 11092
mp 274 1084 1084
intro 11094
intro 11095
mp 276 1084 11096
intro 11097
dne 11098
mp 274 11093 11099
intro 11100
mp 276 1084 4462
intro 11102
dne 11103
mp 229 11101 11104
intro 11105
mp 277 11106 1084
mp 10983 1084 11107
intro 11108
gen 11109
mp 279 1084 11110
intro 11111
dne 11112
intro 11113
gen 11114
mp 10914 10967 11115
gen 11116
mp 282 10897 11117
intro 11118
+ 6428 1
= 11120 69
imp 11121 89
all 11122
imp 11123 89
= 25 6428
imp 11125 89
all 11126
imp 11127 89
= 113 7270
imp 11129 89
all 11130
imp 11131 89
+ 7270 1
= 11133 5
imp 11134 89
all 11135
imp 11136 89
imp 11137 121
imp 11132 11138
spec 5905 6425 5906
spec 11139 59 11140
= 5 6425
spec 5753 6425 5754
= 1 6428
refl 6425
law 11145
subst 11144 6425 5 6451 11146
mp 11142 11143 11147
mp 11128 11141 11148
= 11133 148
imp 11150 89
all 11151
imp 11152 89
imp 229 11153
imp 2065 11154
= 147 731
imp 11156 89
all 11157
imp 11158 89
imp 108 11159
imp 5955 11160
all 11161
= 3266 148
imp 11163 89
all 11164
imp 11165 89
imp 108 11166
imp 3718 11167
all 11168
all 11169
spec 157 5 1084
spec 11170 5 11171
spec 11162 51 11172
spec 11155 1 11173
mp 1108 11174 1110
mp 229 11175 1084
mp 11124 11149 11176
intro 11177
gen 11178
gen 11179
mp 260 11119 11180
intro 11181
+ 9020 1
= 11183 9018
imp 11184 89
all 11185
imp 11186 89
= 7148 18
imp 11188 89
all 11189
imp 11190 89
imp 11191 5902
all 11192
spec 166 5 1084
spec 11193 1 11194
spec 164 51 11195
= 169 9018
imp 11197 89
all 11198
imp 11199 89
= 11183 168
imp 11201 89
all 11202
imp 11203 89
+ 7432 1
= 11205 283
imp 11206 89
all 11207
imp 11208 89
= 11205 5
imp 11210 89
all 11211
imp 11212 89
imp 1182 11213
imp 11209 11214
+ 6604 1
= 11216 17
imp 11217 89
all 11218
imp 11219 89
= 11216 5
imp 11221 89
all 11222
imp 11223 89
imp 108 11224
imp 11220 11225
all 11226
spec 125 9018 1084
spec 11227 6 11228
spec 11215 9050 11229
= 9018 6
imp 9022 11213
spec 110 9018 1084
spec 11232 6 11233
subst 10846 6 6591 9039 10848
subst 9022 6591 6 11235 9019
mp 11231 11234 11236
mp 11204 11230 11237
= 7 9018
imp 11239 89
all 11240
imp 11241 89
imp 186 1182
imp 3735 11243
spec 1195 193 1196
spec 11244 9050 11245
mp 173 11246 1084
= 193 9050
imp 9049 186
spec 110 193 1084
spec 11249 9050 11250
subst 9053 9050 216 9052 9066
subst 9049 216 9050 11252 9068
mp 11248 11251 11253
mp 11242 11247 11254
mp 11200 11238 11255
mp 11187 11196 11256
intro 11257
gen 11258
gen 11259
mp 253 11182 11260
intro 11261
= 1323 348
imp 11263 89
all 11264
imp 11265 89
* 112 64
= 11267 69
spec 11264 64 1084
* 127 1039
= 11270 1
* 238 5
* 731 17
= 11273 1652
refl 11272
law 11275
subst 11274 238 17 1084 11276
= 1 11273
spec 7786 1 7787
spec 7315 5 11279
subst 11278 11272 11267 11280 11276
subst 11271 11272 69 11277 11281
mp 11268 11269 11282
intro 11283
mp 11266 1084 11284
intro 11285
gen 11286
mp 241 1084 11287
intro 11288
dne 11289
intro 11290
gen 11291
gen 11292
gen 11293
mp 250 11262 11294
intro 11295
+ 8579 1
= 11297 69
imp 11298 89
all 11299
imp 11300 89
= 216 8579
imp 11302 89
all 11303
imp 11304 89
= 11297 5
imp 11306 89
all 11307
imp 11308 89
imp 11309 229
imp 11305 11310
spec 3394 8579 3395
spec 11311 59 11312
= 51 8579
= 51 1
imp 11315 229
spec 110 51 1084
spec 11316 8579 11317
= 1 8579
refl 8579
law 11320
subst 11319 8579 51 8594 11321
mp 11314 11318 11322
mp 11305 11313 11323
= 11297 148
imp 11325 89
all 11326
imp 11327 89
imp 229 11328
imp 493 11329
= 5967 731
imp 11331 89
all 11332
imp 11333 89
imp 108 11334
imp 359 11335
all 11336
spec 5982 5 5983
spec 11337 51 11338
spec 11330 1 11339
mp 225 11340 1084
mp 229 11341 1084
mp 11301 11324 11342
intro 11343
intro 11344
gen 11345
gen 11346
mp 237 11296 11347
intro 11348
gen 3402
mp 221 11349 11350
intro 11351
spec 1195 1 1196
spec 8056 5 11353
spec 4869 1 4870
mp 108 11355 1084
mp 187 11356 1084
mp 186 11354 11357
mp 204 11358 1084
mp 1173 1174 11359
intro 11360
dne 11361
intro 11362
intro 11363
gen 11364
gen 11365
mp 215 11352 11366
intro 11367
mp 192 10579 1084
= 562 112
imp 11370 89
all 11371
imp 11372 89
spec 11371 1 1084
+ 561 5
= 11375 1
= 1 133
refl 135
law 11378
subst 11377 135 17 1084 11379
subst 1838 17 135 11380 1940
= 11375 128
+ 51 4310
+ 112 193
+ 127 6
= 1 11385
= 11385 1
+ 112 216
+ 127 6591
= 11389 1
+ 51 113
+ 51 4107
= 11392 216
spec 6829 1 6830
refl 11391
law 11395
subst 11393 113 4310 11394 11396
+ 127 216
+ 51 128
= 11398 11399
spec 6841 51 6842
spec 11400 1 11401
subst 11390 11391 11383 11397 11402
= 11385 128
refl 11384
law 11405
subst 11404 193 216 9068 11406
subst 11387 11388 11383 11403 11407
subst 11386 11384 11383 11408 11406
+ 7225 1
+ 6574 5
= 11411 1
+ 6574 1
= 11413 11399
spec 8458 112 8459
spec 11414 1 11415
subst 11412 11391 11383 11397 11416
= 11375 13
refl 665
law 11419
subst 11418 283 7225 7450 11420
subst 11376 11410 11383 11417 11421
subst 11376 11383 11384 11409 11422
subst 11382 193 5 9817 11423
subst 11376 135 17 11381 11424
mp 8051 11374 11425
intro 11426
mp 11373 1084 11427
intro 11428
gen 11429
mp 196 11369 11430
intro 11431
dne 11432
mp 8054 1084 11433
intro 11434
= 112 113
= 1 7436
refl 9025
law 11438
subst 11437 9025 17 9436 11439
subst 11436 0 1 10582 11440
subst 1863 25 5 1084 11441
mp 37 1084 11442
intro 11443
dne 11444
mp 8054 1084 11445
intro 11446
mp 192 11435 11447
intro 11448
dne 11449
mp 8054 1084 11450
intro 11451
gen 11452
mp 107 1084 11453
intro 11454
dne 11455
intro 11456
intro 11457
gen 11458
gen 11459
mp 211 11368 11460
intro 11461
imp 186 89
= 8 168
imp 11464 89
all 11465
imp 11466 89
imp 11463 11467
all 11468
imp 206 11469
all 11470
imp 97 89
imp 11472 10918
all 11473
ind 206
mp 97 1084 3401
intro 11476
dne 11477
intro 11478
gen 11479
mp 11474 11475 11480
= 25 283
imp 11482 89
all 11483
imp 11484 89
spec 175 1 1084
spec 174 17 11486
imp 10975 363
spec 11488 1 1084
imp 635 3698
spec 175 17 1084
spec 11490 1 11491
mp 121 11492 1084
subst 1192 193 5 9817 11493
mp 8054 1084 11494
intro 11495
mp 272 11489 11496
mp 264 11487 11497
subst 10971 193 5 9817 11498
mp 11485 1084 11499
intro 11500
gen 11501
mp 196 11369 11502
intro 11503
dne 11504
mp 11467 1084 11505
intro 11506
spec 97 6 1084
subst 10901 0 1 10582 11508
mp 11467 1084 11509
intro 11510
mp 192 11507 11511
intro 11512
dne 11513
intro 11514
gen 11515
intro 11516
gen 11517
mp 11471 11481 11518
mp 207 11462 11519
intro 11520
= 193 0
imp 11522 89
= 6 193
imp 11524 89
all 11525
imp 11526 89
imp 11523 11527
imp 198 11528
all 11529
= 0 0
imp 11531 89
= 0 193
imp 11533 89
all 11534
imp 11535 89
imp 11532 11536
ind 198
mp 11531 1084 3307
intro 11539
dne 11540
intro 11541
mp 11537 11538 11542
= 193 193
spec 11525 1 1084
refl 193
law 11546
mp 11544 11545 11547
intro 11548
intro 11549
intro 11550
gen 11551
mp 11530 11543 11552
mp 199 11521 11553
intro 11554
mp 186 11354 1084
spec 110 1 1084
spec 109 5 11557
subst 4900 5 1 1084 4902
mp 2136 11558 11559
mp 204 11556 11560
mp 1173 1174 11561
intro 11562
intro 11563
gen 11564
gen 11565
mp 190 11555 11566
intro 11567
nz 1
law 11569
+ 5 193
= 11571 9023
+ 1 6
= 11573 3327
= 6 0
imp 11574 11575
+ 1 168
= 11577 13
= 168 5
imp 11578 11579
all 11580
spec 46 193 1084
spec 11581 0 11582
spec 11576 5 11583
+ 17 6
= 11585 1
= 1 9025
refl 9023
law 11588
subst 11587 9023 5 9029 11589
subst 9001 5 9023 11590 1084
+ 17 6591
= 11592 1
+ 17 216
= 11594 9011
spec 6682 51 6683
spec 11595 1 11596
subst 11593 7912 8998 9009 11597
= 11585 25
refl 11571
law 11600
subst 11599 193 216 9068 11601
subst 11586 7911 8998 11598 11602
subst 11586 8998 7 9044 11603
subst 11586 7 9023 11591 11604
mp 11572 11584 11605
mp 11522 11570 11606
mp 89 1084 11607
intro 11608
gen 11609
mp 179 1084 11610
intro 11611
dne 11612
intro 11613
gen 11614
mp 182 11568 11615
intro 11616
spec 3733 1 1084
+ 283 5
= 11619 193
= 1 135
refl 25
law 11622
subst 11621 25 5 1084 11623
subst 4900 5 25 11624 4902
= 11619 1
+ 51 42
s 25
s 135
= 1 11629
= 11629 1
+ 42 51
+ 5 112
+ 11633 51
= 11634 1
+ 1 9002
spec 7913 17 7915
+ 1 9020
+ 5 7432
= 11639 8
refl 11638
law 11641
subst 11640 9020 9002 9431 11642
+ 11633 1
= 11644 6680
spec 22 17 6374
spec 11645 51 11646
subst 11635 11638 11636 11643 11647
subst 11635 11636 11627 11637 11648
s 42
= 1 11634
+ 42 0
s 11652
+ 11633 0
s 11654
= 11655 193
add0 42
law 11657
refl 11653
law 11659
subst 11656 11652 42 11658 11660
addS 42 0
law 11662
subst 11635 11653 11650 11661 11663
refl 11632
law 11665
subst 11651 11632 11650 11664 11666
= 11629 193
spec 4311 1 4312
refl 11628
law 11670
subst 11668 25 42 11669 11671
subst 11631 11650 11632 11667 11672
subst 11631 11632 11627 11649 11673
subst 11630 11628 11627 11674 11671
+ 7225 5
= 11676 1
+ 51 135
= 11678 216
refl 9011
law 11680
subst 11679 25 42 11669 11681
= 11410 11391
spec 8458 17 8459
spec 11683 1 11684
subst 11677 9011 11627 11682 11685
= 11619 13
refl 169
law 11688
subst 11687 168 9002 9446 11689
subst 11626 9010 11627 11686 11690
subst 11626 11627 11628 11675 11691
subst 11620 25 5 11625 11692
mp 170 11618 11693
intro 11694
mp 3735 1084 11695
intro 11696
gen 11697
mp 107 1084 11698
intro 11699
dne 11700
intro 11701
gen 11702
gen 11703
mp 176 11617 11704
intro 11705
spec 130 1 1084
+ 113 5
= 11708 18
= 7148 113
= 4107 112
imp 11710 11711
= 3939 8
= 3938 5
imp 11713 11714
all 11715
spec 40 113 1084
spec 11716 17 11717
spec 11712 5 11718
+ 4107 17
= 11720 1
+ 1 11633
+ 133 5
= 1 11723
= 11723 1
+ 17 127
+ 11726 5
= 11727 1
+ 5 4310
spec 32 112 6698
+ 17 4107
= 11731 25
refl 6680
law 11733
subst 11732 113 4310 11394 11734
+ 11726 1
+ 17 128
= 11736 11737
spec 6331 112 6332
spec 11738 1 11739
subst 11728 6680 11729 11735 11740
subst 11728 11729 11722 11730 11741
= 11723 13
spec 6829 5 6830
refl 159
law 11745
subst 11743 135 11633 11744 11746
subst 11725 11644 11722 11742 11747
subst 11724 159 11722 11748 11746
+ 4310 5
+ 5 127
+ 11751 17
= 11752 1
+ 1 135
+ 5 133
= 11755 8
refl 11754
law 11757
subst 11756 135 11633 11744 11758
+ 11751 1
= 11760 6850
spec 22 112 6374
spec 11761 5 11762
subst 11753 11754 11722 11759 11763
= 11720 42
refl 11708
law 11766
subst 11765 113 4310 11394 11767
subst 11721 11750 11722 11764 11768
subst 11721 11722 159 11749 11769
subst 11721 159 18 1084 11770
mp 11709 11719 11771
mp 114 11707 11772
intro 11773
mp 132 1084 11774
intro 11775
gen 11776
mp 162 1084 11777
intro 11778
dne 11779
intro 11780
gen 11781
gen 11782
gen 11783
mp 167 11706 11784
intro 11785
= 3160 146
imp 11787 89
all 11788
imp 11789 89
* 512 127
+ 11791 1
= 11792 3159
imp 11793 89
all 11794
imp 11795 89
+ 1536 1323
+ 3159 11797
= 11798 146
spec 11794 11797 1084
+ 915 64
+ 11791 11801
= 11802 3315
= 1 6215
refl 475
law 11805
subst 11804 475 127 1084 11806
subst 3856 127 475 11807 3858
* 6215 5
+ 915 11809
+ 11791 11810
* 6215 1
= 11811 11812
= 1 4107
refl 113
law 11815
subst 11814 113 17 1084 11816
subst 1838 17 113 11817 1940
= 11811 1
+ 1536 7196
+ 3911 11820
+ 64 11821
* 475 113
* 6215 4107
= 1 11824
= 11824 1
+ 5 364
* 11827 4310
+ 17 512
* 11829 11751
= 11830 1
+ 64 1536
+ 3911 7196
+ 11832 11833
+ 1039 915
* 127 512
+ 6274 11836
+ 11835 11837
= 11838 1
+ 1536 11833
+ 64 11840
+ 915 11837
+ 1039 11842
= 11843 7099
+ 915 6301
+ 6274 8443
= 11845 11846
spec 9490 3911 9491
spec 11847 7196 11848
refl 11841
law 11850
subst 11844 11840 11821 11849 11851
+ 11835 1
+ 1039 8443
= 11853 11854
spec 7216 1536 7217
spec 11855 11833 11856
subst 11839 11841 11822 11852 11857
* 5 4310
* 364 4310
+ 11859 11860
* 17 11751
* 512 11751
+ 11862 11863
= 11864 1
+ 11832 11860
+ 11835 11863
= 11867 11853
= 11863 1
+ 1665 3159
+ 3212 11791
= 11871 1
+ 3911 3159
+ 6274 11791
= 11874 6301
spec 6916 112 6917
refl 11873
law 11877
subst 11875 3159 7196 11876 11878
+ 1 11791
= 11871 11880
refl 11870
law 11882
subst 11881 1665 3911 6918 11883
subst 11872 11873 11833 11879 11884
* 512 8
+ 3212 6915
= 11886 11887
* 519 8
+ 3519 9634
= 11889 11890
all 11891
spec 74 364 1084
spec 11892 1 11893
spec 11888 112 11894
subst 11869 11870 11833 11885 11895
refl 11866
law 11897
subst 11868 11860 11833 11896 11898
+ 1 11863
= 11864 11900
= 11862 1
+ 59 1536
+ 69 915
= 11904 9310
refl 11903
law 11906
subst 11905 59 64 1655 11907
spec 6442 1 6443
spec 72 112 11909
subst 11902 11903 11832 11908 11910
refl 11861
law 11912
subst 11901 11859 11832 11911 11913
subst 11865 11866 11834 11899 11914
* 11829 1
+ 70 6915
= 11916 11917
* 135 1
+ 238 59
= 11919 11920
all 11921
spec 80 5 1084
spec 11922 364 11923
spec 11918 4310 11924
subst 11831 11861 11834 11915 11925
subst 11831 11834 11822 11858 11926
* 11827 113
* 11829 4107
= 11929 11916
refl 11928
law 11931
subst 11930 113 4310 11394 11932
* 1 4107
= 11824 11934
spec 6536 5 6537
refl 11823
law 11937
subst 11935 475 11827 11936 11938
subst 11826 11928 11828 11933 11939
subst 11826 11828 11822 11927 11940
subst 11825 11823 11822 11941 11938
+ 3911 1536
+ 64 11943
+ 7196 11944
+ 6274 915
+ 1039 11946
+ 11836 11947
= 11948 1
+ 7196 11943
+ 64 11950
+ 11836 11946
+ 1039 11952
= 11953 7099
= 11952 1
+ 7196 1536
+ 3911 11956
+ 11836 915
+ 6274 11958
= 11959 6301
+ 11836 1
+ 1 11836
= 11961 11962
spec 15 7196 1084
spec 11963 1536 11964
refl 11957
law 11966
subst 11960 11956 11820 11965 11967
+ 11836 6301
+ 6274 11961
= 11969 11970
* 364 519
+ 11972 8
+ 11972 1
+ 5 11974
= 11973 11975
all 11976
spec 34 7196 1084
spec 11977 3911 11978
spec 11971 1536 11979
subst 11955 11957 11821 11968 11980
refl 11951
law 11982
subst 11954 11950 11821 11981 11983
+ 11836 7099
+ 1039 11961
= 11985 11986
spec 11977 64 11978
spec 11987 11943 11988
subst 11949 11951 11822 11984 11989
* 475 1
+ 1536 11991
+ 7196 11992
+ 11836 11810
= 11994 11961
= 11810 1
+ 64 3911
+ 1536 11997
+ 1039 6274
+ 915 11999
= 12000 1
+ 1536 3911
+ 64 12002
+ 915 6274
+ 1039 12004
= 12005 7099
spec 9311 3911 9312
refl 12003
law 12008
subst 12006 12002 11943 12007 12009
+ 915 7099
= 12011 11854
spec 9490 64 9491
spec 12012 3911 12013
subst 12001 12003 11944 12010 12014
= 11810 8443
= 11809 1
* 11827 1
* 11829 5
= 12019 1
+ 59 1665
+ 69 3212
= 12022 1
+ 64 1665
+ 1039 3212
= 12025 7099
refl 12024
law 12027
subst 12026 1665 3911 6918 12028
= 12022 6922
refl 12021
law 12031
subst 12030 59 64 1655 12032
subst 12023 12024 11997 12029 12033
spec 11918 1 11924
subst 12020 12021 11997 12034 12035
= 11809 64
refl 11991
law 12038
subst 12037 475 11827 11936 12039
subst 12017 12018 11997 12036 12040
refl 11992
law 12042
subst 12016 11991 11997 12041 12043
subst 11996 11998 11944 12015 12044
refl 11993
law 12046
subst 11995 11992 11944 12045 12047
+ 1 11810
= 11811 12049
+ 3159 11992
refl 12051
law 12052
subst 12050 3159 7196 11876 12053
subst 11819 11993 11945 12048 12054
subst 11819 11945 11822 11990 12055
subst 11819 11822 11823 11942 12056
subst 11813 113 17 11818 12057
subst 11803 475 127 11808 12058
mp 11799 11800 12059
intro 12060
mp 11796 1084 12061
intro 12062
gen 12063
mp 116 1084 12064
intro 12065
dne 12066
mp 11790 1084 12067
intro 12068
gen 12069
mp 131 1084 12070
intro 12071
dne 12072
intro 12073
intro 12074
gen 12075
gen 12076
gen 12077
gen 12078
mp 158 11786 12079
intro 12080
+ 364 112
+ 12082 1
= 12083 133
imp 12084 89
all 12085
imp 12086 89
+ 512 127
+ 12088 1
= 12089 12082
imp 12090 89
all 12091
imp 12092 89
+ 12082 8
= 12094 133
spec 12091 8 1084
+ 12088 18
= 12097 4310
+ 6215 1
= 12097 12099
= 12097 1
+ 112 364
+ 5 12102
+ 1 12103
+ 475 113
+ 6215 4107
= 1 12106
= 12106 1
+ 11827 4310
+ 11829 11751
= 12110 1
+ 1 12102
+ 5 12112
spec 32 12102 6698
+ 364 4310
+ 5 12115
+ 512 11751
+ 17 12117
= 12118 25
= 12117 1
+ 1 12082
+ 5 12088
= 12122 8
spec 6536 112 6537
refl 12121
law 12125
subst 12123 12082 12102 12124 12126
+ 512 8
+ 5 1747
= 12128 12129
+ 519 8
+ 5 1756
= 12131 12132
all 12133
spec 34 364 1084
spec 12134 1 12135
spec 12130 112 12136
subst 12120 12121 12112 12127 12137
refl 12116
law 12139
subst 12119 12115 12112 12138 12140
+ 11829 1
+ 17 1747
= 12142 12143
spec 6331 364 6332
spec 12144 4310 12145
subst 12111 12116 12113 12141 12146
subst 12111 12113 12104 12114 12147
+ 11827 113
+ 11829 4107
= 12150 12142
refl 12149
law 12152
subst 12151 113 4310 11394 12153
+ 1 4107
= 12106 12155
refl 12105
law 12157
subst 12156 475 11827 11936 12158
subst 12108 12149 12109 12154 12159
subst 12108 12109 12104 12148 12160
subst 12107 12105 12104 12161 12158
+ 12102 13
+ 127 512
+ 12164 6383
= 12165 1
+ 1 11827
+ 112 12167
+ 5 11829
+ 127 12169
= 12170 1
+ 112 11827
+ 1 12172
+ 127 11829
+ 5 12174
= 12175 8
+ 127 25
= 12177 11737
spec 6841 5 6842
spec 12178 364 12179
refl 12173
law 12181
subst 12176 12172 12103 12180 12182
spec 6851 11827 6852
subst 12171 12173 12104 12183 12184
+ 364 13
+ 112 12186
+ 512 6383
+ 127 12188
= 12189 128
= 12188 1
+ 1 475
+ 5 6215
= 12193 8
refl 12192
law 12195
subst 12194 475 11827 11936 12196
spec 12130 5 12136
subst 12191 12192 12167 12197 12198
refl 12187
law 12200
subst 12190 12186 12167 12199 12201
+ 12164 1
+ 127 1747
= 12203 12204
+ 475 1
= 12206 6838
all 12207
spec 23 112 1084
spec 12208 364 12209
spec 12205 13 12210
subst 12166 12187 12168 12202 12211
subst 12166 12168 12104 12185 12212
+ 12102 8
+ 12164 18
= 12215 12203
refl 12214
law 12217
subst 12216 8 13 6640 12218
+ 1 18
= 12097 12220
refl 12094
law 12222
subst 12221 12082 12102 12124 12223
subst 12101 12214 12163 12219 12224
subst 12101 12163 12104 12213 12225
subst 12101 12104 12105 12162 12226
subst 12100 113 17 11818 12227
subst 12098 475 127 11808 12228
mp 12095 12096 12229
intro 12230
mp 12093 1084 12231
intro 12232
gen 12233
mp 116 1084 12234
intro 12235
dne 12236
mp 12087 1084 12237
intro 12238
gen 12239
mp 131 1084 12240
intro 12241
dne 12242
intro 12243
intro 12244
gen 12245
gen 12246
gen 12247
gen 12248
mp 145 12081 12249
intro 12250
= 6849 17
spec 3716 8 1084
+ 364 18
= 12254 1
= 12254 13
= 1 3938
subst 12257 4107 112 1084 4114
subst 2767 112 4107 12258 2895
+ 1 11751
+ 3938 5
= 1 12261
= 12261 1
+ 4307 5
= 12264 1
+ 5 3843
spec 32 127 6698
+ 17 475
= 12268 25
spec 6605 1 6606
refl 6850
law 12271
subst 12269 128 3843 12270 12272
+ 4307 1
+ 17 1798
= 12274 12275
spec 6331 127 6332
spec 12276 1 12277
subst 12265 6850 12266 12273 12278
subst 12265 12266 12260 12267 12279
= 12261 13
spec 6605 5 6606
refl 7148
law 12283
subst 12281 4107 11751 12282 12284
subst 12263 11760 12260 12280 12285
subst 12262 7148 12260 12286 12284
+ 127 13
+ 364 6383
= 12289 1
+ 5 3938
= 12291 8
refl 12155
law 12293
subst 12292 4107 11751 12282 12294
all 12130
spec 34 127 1084
spec 12296 1 12297
spec 6840 5 12298
subst 12290 12155 12260 12295 12299
= 12254 1798
refl 6849
law 12302
subst 12301 8 13 6640 12303
subst 12255 12288 12260 12300 12304
subst 12255 12260 7148 12287 12305
subst 12256 4107 112 12259 12306
subst 12255 113 17 11818 12307
mp 12252 12253 12308
intro 12309
mp 3718 1084 12310
intro 12311
gen 12312
mp 116 1084 12313
intro 12314
dne 12315
mp 5902 1084 12316
intro 12317
gen 12318
mp 116 1084 12319
intro 12320
dne 12321
intro 12322
intro 12323
gen 12324
gen 12325
gen 12326
mp 126 12251 12327
intro 12328
= 9023 1
spec 106 0 1084
= 9025 1
subst 12332 5 1 1084 9029
mp 12330 12331 12333
intro 12334
intro 12335
gen 12336
gen 12337
mp 111 12329 12338
intro 12339
= 9050 193
spec 100 51 1084
= 1 6
subst 12343 193 216 9068 11547
subst 9054 216 193 12344 9052
mp 12341 12342 12345
intro 12346
gen 12347
mp 103 12340 12348
intro 12349
spec 95 1 1084
spec 3 1 1084
mp 3 12351 12352
intro 12353
gen 12354
mp 98 12350 12355
intro 12356
= 3327 1
spec 90 0 1084
mp 12358 12359 9058
intro 12360
gen 12361
mp 93 12357 12362
intro 12363
* 69 193
* 5 193
* 17 12366
= 12365 12367
imp 84 12368
all 12369
* 59 0
* 1 0
* 5 12372
= 12371 12373
ind 84
* 69 0
= 12376 1
* 5 0
* 17 0
= 12379 70
= 1 12378
mul0 1
law 12382
refl 12372
law 12384
subst 12381 12372 0 12383 12385
refl 12378
law 12387
subst 12380 0 12372 12386 12388
= 1 12379
mul0 5
law 12391
subst 12390 12378 0 12392 12388
subst 3298 12378 12373 12389 12393
mul0 59
law 12395
subst 12377 0 12373 12394 12396
mp 12374 12375 12397
* 348 6
= 12399 1
+ 82 69
* 348 5
+ 12402 348
= 12403 1
+ 83 69
+ 9740 348
= 12406 1
+ 59 5
* 17 12408
+ 69 17
* 112 12410
= 12411 238
* 17 6
= 1 12413
mulS 5 1
law 12415
refl 12366
law 12417
subst 12414 12366 12408 12416 12418
refl 12409
law 12420
subst 12412 12408 12366 12419 12421
= 1 12411
* 112 788
+ 9740 238
= 12424 12425
spec 7283 59 7284
spec 12426 5 12427
subst 12423 12409 12405 12428 12421
subst 12407 12409 12367 12422 12429
= 12403 8803
refl 12401
law 12432
subst 12431 82 83 1084 12433
subst 12404 12405 12367 12430 12434
mulS 69 1
law 12436
subst 12400 12401 12367 12435 12437
intro 12438
gen 12439
mp 12370 12398 12440
gen 12441
gen 12442
mp 87 12364 12443
intro 12444
+ 112 17
* 12446 5
= 12447 1
* 1 18
* 5 12446
= 12450 1
+ 1652 64
+ 1536 1039
= 12453 1
+ 70 64
+ 148 1039
= 12456 770
spec 66 1 1084
spec 65 5 12458
refl 12455
law 12460
subst 12457 64 59 12459 12461
+ 1 1039
= 12453 12463
spec 65 17 12458
refl 12452
law 12466
subst 12464 1652 70 12465 12467
subst 12454 12455 77 12462 12468
* 5 113
+ 1536 59
= 12470 12471
spec 73 17 6479
spec 12472 5 12473
subst 12451 12452 77 12469 12474
* 12446 1
* 1 12446
= 12476 12477
spec 66 18 1084
spec 12478 1 12479
subst 12448 12449 77 12475 12480
gen 12481
gen 12482
gen 12483
mp 81 12445 12484
intro 12485
* 17 11571
* 17 193
+ 69 12488
= 12487 12489
imp 72 12490
all 12491
* 5 3327
+ 59 12378
= 12493 12494
ind 72
* 17 9023
= 12497 1
= 69 1
+ 59 0
+ 69 0
= 12501 788
refl 12500
law 12503
subst 12502 0 12378 12393 12504
= 1 12501
add0 59
law 12507
subst 12506 12500 59 12508 12504
subst 12499 12500 12494 12505 12509
= 12497 70
refl 12493
law 12512
subst 12511 3327 1 9058 12513
subst 12498 59 12494 12510 12514
mp 12495 12496 12515
* 112 11585
= 12517 1
* 17 9
s 18
* 112 12520
= 12521 1
+ 68 17
* 112 18
+ 12524 112
= 12525 1
+ 71 17
+ 348 148
+ 12528 112
= 12529 1
+ 70 17
+ 69 12531
+ 148 112
+ 348 12533
= 12534 757
* 112 6
= 1 12536
mulS 17 1
law 12538
refl 12488
law 12540
subst 12537 12488 12531 12539 12541
refl 12532
law 12543
subst 12535 12531 12488 12542 12544
+ 12528 1
+ 348 770
= 12546 12547
+ 3465 1
+ 721 8
= 12549 12550
all 12551
spec 23 69 1084
spec 12552 70 12553
spec 12548 17 12554
subst 12530 12532 12489 12545 12555
= 12525 4310
refl 12523
law 12558
subst 12557 68 71 1084 12559
subst 12526 12527 12489 12556 12560
mulS 17 8
law 12562
subst 12522 12523 12489 12561 12563
= 12517 238
addS 5 1
law 12566
refl 12487
law 12568
subst 12565 11571 9 12567 12569
subst 12518 12519 12489 12564 12570
intro 12571
gen 12572
mp 12492 12516 12573
gen 12574
gen 12575
mp 75 12486 12576
intro 12577
= 12366 10602
imp 65 12579
all 12580
= 12372 48
ind 65
= 12378 1
subst 12584 0 48 3357 12383
mp 12582 12583 12585
= 12413 1
= 12410 1
+ 64 5
* 6 17
= 1 12590
spec 62 1 1084
spec 61 5 12592
refl 10602
law 12594
subst 12591 10602 12589 12593 12595
= 12410 42
refl 12408
law 12598
subst 12597 59 64 1084 12599
subst 12588 12589 10602 12596 12600
subst 12587 12408 10602 12601 12416
intro 12602
gen 12603
mp 12581 12586 12604
gen 12605
mp 67 12578 12606
intro 12607
* 6 193
+ 12366 193
= 12609 12610
imp 61 12611
all 12612
+ 12372 0
= 10725 12614
ind 61
= 10729 1
+ 12378 0
= 1 12618
add0 12372
law 12620
refl 12614
law 12622
subst 12619 12614 12372 12621 12623
subst 3298 12372 12614 12624 12386
subst 12617 0 12614 12625 10733
mp 12615 12616 12626
* 168 6
= 12628 1
+ 3748 168
= 12630 1
+ 60 6
+ 69 5
+ 12633 168
= 12634 1
+ 60 5
s 12636
+ 12633 17
s 12638
= 12639 1
+ 12408 1
s 12641
+ 12410 5
s 12643
= 12644 1
+ 12408 193
+ 12410 6
= 12647 11573
refl 12646
law 12649
subst 12648 12408 12366 12419 12650
= 1 12647
addS 12408 1
law 12653
subst 12652 12646 12642 12654 12650
subst 12645 12646 12610 12651 12655
= 12639 193
+ 12633 1
+ 788 5
= 12658 12659
+ 445 1
+ 757 5
= 12661 12662
all 12663
spec 29 59 1084
spec 12664 1 12665
spec 12660 5 12666
refl 12637
law 12668
subst 12657 12636 12641 12667 12669
subst 12640 12642 12610 12656 12670
addS 60 5
law 12672
subst 12635 12637 12610 12671 12673
= 12630 11577
subst 12675 58 60 1084 10855
subst 12631 12632 12610 12674 12676
mulS 6 1
law 12678
subst 12629 10853 12610 12677 12679
intro 12680
gen 12681
mp 12613 12627 12682
gen 12683
mp 63 12608 12684
intro 12685
* 51 193
= 12687 193
imp 56 12688
all 12689
* 51 0
= 12691 0
ind 56
mul0 51
law 12694
mp 12692 12693 12695
* 51 6
= 12697 1
+ 55 51
+ 6899 51
= 12700 1
+ 55 0
s 12702
+ 6899 0
s 12704
= 12705 1
s 55
s 6899
= 12708 193
refl 12707
law 12710
subst 12709 55 1 1084 12711
= 12705 193
add0 55
law 12714
refl 12703
law 12716
subst 12713 12702 55 12715 12717
subst 12706 12707 193 12712 12718
addS 55 0
law 12720
subst 12701 12703 193 12719 12721
mulS 51 1
law 12723
subst 12698 12699 193 12722 12724
intro 12725
gen 12726
mp 12690 12696 12727
mp 57 12686 12728
intro 12729
= 6425 1
+ 12372 1
+ 12378 5
= 12733 1
= 12733 13
refl 12732
law 12736
subst 12735 12372 0 12383 12737
subst 12734 2 1 12352 12738
mulS 1 0
law 12740
subst 12731 12732 1 12739 12741
gen 12742
mp 54 12730 12743
intro 12744
* 0 193
= 12746 0
imp 49 12747
all 12748
* 0 0
= 12750 0
ind 49
mul0 0
law 12753
mp 12751 12752 12754
* 0 6
= 12756 1
+ 48 0
+ 3345 0
= 12759 1
add0 48
law 12761
subst 12760 48 0 1084 12762
mulS 0 1
law 12764
subst 12757 12758 0 12763 12765
intro 12766
gen 12767
mp 12749 12755 12768
mp 50 12745 12769
intro 12770
= 113 25
imp 12772 2397
= 128 8
= 127 5
imp 12774 12775
all 12776
spec 40 17 1084
spec 12777 5 12778
spec 12773 1 12779
= 135 1
= 11633 1
spec 14 5 9051
subst 12782 13 8 12783 1084
subst 12781 42 8 12784 11669
mp 36 12780 12785
intro 12786
gen 12787
gen 12788
gen 12789
mp 47 12771 12790
intro 12791
+ 17 193
= 12793 11571
imp 12794 37
imp 38 12795
all 12796
= 9023 3327
imp 12798 104
ind 38
subst 12332 3327 1 9058 1084
subst 738 9023 1 12801 11590
intro 12802
mp 12799 12800 12803
= 11628 9
inj 25 8
law 12806
+ 112 6
= 12808 1
subst 12809 11571 9 12567 1084
= 1 12808
addS 17 1
law 12812
refl 12793
law 12814
subst 12811 12793 11628 12813 12815
subst 11631 12793 9 12810 12816
mp 12805 12807 12817
mp 36 1084 12818
intro 12819
intro 12820
gen 12821
mp 12797 12804 12822
gen 12823
gen 12824
mp 41 12792 12825
intro 12826
+ 112 18
= 12828 1
+ 12446 5
= 12830 1
+ 6383 1
+ 17 112
+ 12833 1
= 12834 7126
spec 6331 17 6332
spec 12835 1 12836
= 12830 13
spec 4311 5 4312
refl 19
law 12840
subst 12838 18 6383 12839 12841
subst 12831 12832 31 12837 12842
= 1 12830
+ 12446 1
= 12845 7125
spec 7150 5 7151
spec 12846 1 12847
subst 12844 19 20 12848 12841
subst 12829 19 31 12843 12849
gen 12850
gen 12851
gen 12852
mp 35 12827 12853
intro 12854
+ 17 13
+ 135 17
= 1 12857
spec 7150 1 7151
spec 6330 5 12859
refl 26
law 12861
subst 12858 26 12856 12860 12862
= 12828 113
refl 20
law 12865
subst 12864 8 13 6640 12866
subst 12829 12856 26 12863 12867
subst 12831 20 26 12868 12848
gen 12869
gen 12870
gen 12871
mp 30 12855 12872
intro 12873
+ 18 193
+ 17 11571
= 12875 12876
imp 21 12877
all 12878
+ 8 0
+ 5 3327
= 12880 12881
ind 21
+ 18 0
= 12884 1
= 18 25
= 1 9023
refl 3327
law 12888
subst 12887 3327 1 9058 12889
refl 8
law 12891
subst 12886 1 3327 12890 12892
add0 8
law 12894
subst 12885 8 12881 12893 12895
mp 12882 12883 12896
+ 12446 6
= 12898 1
s 19
s 12830
= 12901 1
s 20
s 12828
= 12904 1
+ 17 9
+ 112 12520
= 12907 113
= 1 11585
subst 12909 11571 9 12567 11601
refl 12906
law 12911
subst 12908 9 11571 12910 12912
= 1 12907
addS 17 8
law 12915
subst 12914 12906 12903 12916 12912
subst 12905 12906 12876 12913 12917
= 12901 193
refl 12900
law 12920
subst 12919 19 20 1084 12921
subst 12902 12903 12876 12918 12922
addS 18 1
law 12924
subst 12899 12900 12876 12923 12925
intro 12926
gen 12927
mp 12879 12897 12928
gen 12929
gen 12930
mp 24 12874 12931
intro 12932
= 11571 8993
imp 14 12934
all 12935
= 3327 2
ind 14
+ 0 5
= 1 12939
refl 2
law 12941
subst 12940 2 1 12352 12942
subst 12330 1 2 12943 9058
mp 12937 12938 12944
= 12520 1
s 13
= 1 8996
spec 11 1 1084
spec 10 5 12949
subst 12948 8993 12947 12950 9070
= 12520 193
refl 9
law 12953
subst 12952 8 13 1084 12954
subst 12946 12947 8993 12951 12955
subst 11586 9 8993 12956 12567
intro 12957
gen 12958
mp 12936 12945 12959
gen 12960
mp 16 12933 12961
intro 12962
+ 6 193
s 11571
= 12964 12965
imp 10 12966
all 12967
+ 193 0
= 12969 9055
ind 10
+ 6 0
= 12972 1
subst 11524 1 3327 12890 11547
add0 193
law 12975
subst 12973 193 9055 12974 12976
mp 12970 12971 12977
+ 168 6
= 12979 1
s 7
s 8999
= 12982 1
s 9
s 12520
= 12985 193
refl 12984
law 12987
subst 12986 9 11571 12910 12988
= 12982 193
refl 12981
law 12991
subst 12990 7 9 1084 12992
subst 12983 12984 12965 12989 12993
addS 6 1
law 12995
subst 12980 12981 12965 12994 12996
intro 12997
gen 12998
mp 12968 12978 12999
gen 13000
mp 12 12963 13001
intro 13002
+ 0 193
= 13004 193
imp 3 13005
all 13006
+ 0 0
= 13008 0
ind 3
add0 0
law 13011
mp 13009 13010 13012
+ 0 6
= 13014 1
s 2
s 12939
= 13017 193
refl 13016
law 13019
subst 13018 2 1 1084 13020
addS 0 1
law 13022
subst 13015 13016 193 13021 13023
intro 13024
gen 13025
mp 13007 13013 13026
mp 4 13003 13027"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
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
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))))) :=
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
