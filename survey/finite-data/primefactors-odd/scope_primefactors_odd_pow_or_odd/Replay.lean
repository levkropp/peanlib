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
= 2 84
imp 626 10
+ 392 83
= 6 628
imp 629 10
all 630
imp 631 10
imp 627 632
imp 522 633
all 634
+ 402 2
= 636 6
imp 637 10
all 638
imp 639 10
s 402
* 641 2
= 642 6
imp 643 10
all 644
imp 645 10
imp 646 10
imp 632 10
imp 410 648
imp 649 10
imp 650 10
imp 522 651
imp 652 10
imp 653 10
all 654
imp 655 10
imp 647 656
imp 640 657
all 658
imp 659 10
imp 635 660
imp 661 10
imp 662 10
imp 625 663
imp 664 10
imp 665 10
imp 614 666
imp 667 10
imp 668 10
imp 525 669
imp 670 10
imp 671 10
imp 507 672
imp 673 10
imp 674 10
imp 472 675
imp 676 10
imp 677 10
imp 435 678
imp 679 10
imp 680 10
imp 416 681
imp 682 10
imp 683 10
imp 391 684
imp 685 10
imp 686 10
imp 283 687
imp 688 10
imp 689 10
imp 81 690
imp 691 10"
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
= 845 0
imp 1952 1205
= 246 845
imp 1954 89
all 1955
imp 1956 89
+ 1111 5
= 1958 17
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1139 1963
imp 1964 89
imp 1957 1965
imp 1966 89
imp 1953 1967
imp 1968 89
imp 207 1203
imp 1969 1970
all 1971
all 1972
+ 1 1
= 5 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 1115
imp 1115 1978
imp 1980 89
imp 1979 1981
imp 1982 89
all 1983
+ 17 142
+ 1985 1586
+ 17 127
+ 1987 1588
= 1986 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 1596
all 1996
all 1997
all 1998
all 1999
imp 1596 1995
all 2001
all 2002
all 2003
all 2004
+ 127 17
+ 2006 1620
= 1619 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 1154
imp 1154 2014
imp 2016 89
imp 2015 2017
imp 2018 89
all 2019
all 2020
all 2021
+ 1987 1
= 2023 5
imp 2024 89
all 2025
imp 2026 89
imp 201 2027
imp 1628 2028
all 2029
all 2030
all 2031
+ 5 127
= 184 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 123
imp 1628 2038
all 2039
all 2040
all 2041
= 184 127
imp 2043 89
all 2044
imp 2045 89
imp 453 119
imp 2046 2047
imp 1628 2048
all 2049
all 2050
all 2051
+ 17 268
= 1574 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
all 2060
all 2061
* 0 5
+ 127 2063
+ 17 48
= 2064 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 119
imp 119 2072
imp 2074 89
imp 2073 2075
imp 2076 89
all 2077
all 2078
= 142 0
= 5 127
imp 2080 2081
= 246 394
imp 2083 89
all 2084
imp 2085 89
+ 1588 17
= 2087 142
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 541 2092
imp 2093 89
imp 2086 2094
imp 2095 89
imp 2082 2096
imp 2097 89
imp 2080 1399
+ 1588 5
= 2100 127
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 760 2105
imp 2106 89
imp 2086 2107
imp 2108 89
imp 2099 2109
imp 2110 89
* 542 5
+ 394 2112
* 542 1
+ 142 2114
= 2113 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 119
imp 119 2122
imp 2124 89
imp 2123 2125
imp 2126 89
imp 2111 2127
imp 2098 2128
all 2129
all 2130
all 2131
all 2132
all 2133
imp 780 2081
+ 268 17
= 2136 142
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2046 2141
imp 2142 89
imp 523 2143
imp 2144 89
imp 2135 2145
imp 2146 89
imp 1514 119
imp 2147 2148
all 2149
all 2150
all 2151
all 2152
= 1521 0
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 409 2158
imp 2159 89
imp 255 2160
imp 2161 89
imp 1678 2162
imp 2163 89
imp 2164 206
all 2165
all 2166
= 70 127
imp 2168 89
all 2169
imp 2170 89
imp 206 2171
imp 2171 206
imp 2173 89
imp 2172 2174
imp 2175 89
imp 1532 2176
all 2177
all 2178
all 2179
+ 142 69
+ 127 70
= 2181 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 781 1501
= 1521 142
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
imp 409 2195
imp 2196 89
imp 255 2197
imp 2198 89
imp 2190 2199
imp 2200 89
imp 2201 1399
all 2202
imp 201 2203
imp 2189 2204
all 2205
all 2206
all 2207
imp 1969 206
all 2209
imp 1978 2210
imp 2210 1978
imp 2212 89
imp 2211 2213
imp 2214 89
all 2215
imp 1978 89
imp 1969 1203
all 2218
imp 2217 2219
imp 2219 2217
imp 2221 89
imp 2220 2222
imp 2223 89
all 2224
= 1111 1175
imp 2226 89
all 2227
all 2228
imp 2228 89
imp 2230 89
all 2231
= 1175 1974
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
+ 1111 51
= 5 2239
imp 2240 89
all 2241
imp 2242 89
imp 2217 2243
imp 2243 2217
imp 2245 89
imp 2244 2246
imp 2247 89
all 2248
= 59 845
imp 2250 89
all 2251
imp 2252 89
= 1 845
imp 1204 2254
imp 2253 2255
all 2256
imp 2257 89
imp 1135 2258
imp 2259 89
imp 2254 89
imp 2261 2243
imp 1211 2262
all 2263
imp 1211 1126
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 1204 2269
all 2270
imp 2243 1116
all 2272
= 17 2239
imp 2274 89
all 2275
imp 2276 89
imp 944 2277
imp 2243 2278
all 2279
all 2280
+ 1121 1
= 2282 5
imp 2283 89
all 2284
imp 2285 89
s 1121
* 2287 1
= 2288 5
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2243 89
imp 298 2294
imp 2295 89
imp 2296 89
imp 1211 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2293 2302
imp 2286 2303
all 2304
imp 2305 89
imp 2264 2306
imp 2307 89
imp 2308 89
imp 1951 2309
imp 2310 89
imp 2311 89
imp 1945 2312
imp 2313 89
imp 2314 89
imp 1463 2315
imp 2316 89
imp 2317 89
imp 1442 2318
imp 2319 89
imp 2320 89
imp 1200 2321
imp 2322 89
imp 2323 89
imp 1150 2324
imp 2325 89
imp 2326 89
imp 1131 2327
imp 2328 89
imp 2329 89
imp 1110 2330
imp 2331 89
imp 2332 89
imp 1013 2333
imp 2334 89
hyp
mp 746 2336 2336
mp 1013 2336 2336
mp 1110 2336 2336
mp 1131 2336 2336
mp 1150 2336 2336
mp 1200 2336 2336
mp 1442 2336 2336
mp 1463 2336 2336
mp 1945 2336 2336
mp 1951 2336 2336
mp 2264 2336 2336
mp 2305 2347 2336
intro 2348
mp 2308 2346 2349
intro 2350
mp 2311 2345 2351
intro 2352
mp 2314 2344 2353
intro 2354
mp 2317 2343 2355
intro 2356
mp 2320 2342 2357
intro 2358
mp 2323 2341 2359
intro 2360
mp 2326 2340 2361
intro 2362
mp 2329 2339 2363
intro 2364
mp 2332 2338 2365
intro 2366
mp 2335 2337 2367
intro 2368
intro 2369
spec 2270 1 2336
= 51 1
imp 2372 89
imp 1120 2373
spec 204 51 2336
spec 2374 1 2375
= 846 1121
imp 2377 89
all 2378
imp 2379 89
imp 2286 1120
imp 2380 2381
imp 123 1120
imp 1221 2383
all 2384
spec 140 845 2336
spec 2385 1121 2386
spec 2382 1 2387
= 846 6
imp 2389 89
all 2390
imp 2391 89
imp 259 2392
spec 190 51 2336
spec 2393 845 2394
spec 117 51 2336
mp 1957 2395 2396
mp 2380 2388 2397
mp 2286 2398 2336
mp 1120 2376 2399
refl 1
law 2401
subst 1205 1 51 2336 2402
mp 2372 2400 2403
intro 2404
mp 1204 2371 2405
imp 446 2294
imp 2407 89
imp 2408 89
imp 1211 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
spec 2412 1 2336
mp 1211 2336 2336
mp 298 2336 2336
spec 2280 1 2336
spec 2279 5 2418
= 17 1974
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2424 2277
imp 2277 2424
imp 2426 89
imp 2425 2427
spec 2248 5 2336
mp 2425 2336 2336
intro 2430
intro 2431
mp 2428 2429 2432
intro 2433
dne 2434
imp 2423 1185
imp 1185 2423
imp 2437 89
imp 2436 2438
spec 1983 5 2336
mp 2436 2336 2336
intro 2441
intro 2442
mp 2439 2440 2443
intro 2444
dne 2445
mp 2423 2446 2336
mp 1185 2336 2447
intro 2448
mp 2424 2435 2449
mp 2277 2419 2450
mp 298 2451 2336
mp 2243 2417 2452
intro 2453
mp 2296 2416 2454
intro 2455
mp 2299 2415 2456
intro 2457
intro 2458
intro 2417
intro 2460
mp 2265 2336 2461
intro 2462
dne 2463
mp 298 2459 2464
intro 2465
intro 2416
intro 2467
mp 2265 2336 2468
intro 2469
dne 2470
mp 1211 2466 2471
intro 2472
mp 2266 2473 2336
mp 2414 2336 2474
intro 2475
gen 2476
mp 2268 2406 2477
intro 2478
dne 2479
mp 2302 2336 2480
intro 2481
= 845 5
= 2282 17
imp 2484 89
all 2485
imp 2486 89
= 845 1
imp 2488 89
imp 2286 2489
spec 204 845 2336
spec 2490 5 2491
mp 2487 2492 2336
= 1 1174
= 1111 845
* 845 51
= 2496 1
+ 51 51
= 1 2498
= 2498 1
+ 51 0
s 2501
= 2502 208
add0 51
law 2504
refl 2502
law 2506
subst 2503 2501 51 2505 2507
addS 51 0
law 2509
subst 2500 2502 845 2508 2510
refl 2498
law 2512
subst 2499 2498 845 2511 2513
refl 845
law 2515
subst 2254 845 2498 2514 2516
* 2498 51
= 2518 1
+ 1233 1233
= 2520 1
+ 51 1233
= 2522 246
spec 56 51 2336
refl 2522
law 2525
subst 2523 1233 51 2524 2526
+ 1 1233
= 2520 2528
refl 2520
law 2530
subst 2529 1233 51 2524 2531
subst 2521 2522 2498 2527 2532
* 2498 1
+ 55 55
= 2534 2535
+ 51 5
* 2537 1
+ 55 59
= 2538 2539
all 2540
spec 80 51 2336
spec 2541 51 2542
spec 2536 51 2543
subst 2519 2520 2498 2533 2544
= 2496 52
refl 2496
law 2547
subst 2546 845 2498 2514 2548
subst 2497 2518 2498 2545 2549
subst 2497 2498 845 2517 2550
subst 2495 51 1 2403 2551
refl 1111
law 2553
subst 2494 1111 845 2552 2554
subst 2488 1111 5 2336 2555
mp 2483 2493 2556
intro 2557
mp 1204 2371 2558
imp 527 2294
imp 2560 89
imp 2561 89
imp 1211 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
spec 2565 1 2336
imp 1154 944
imp 2171 2569
spec 1158 1 2336
spec 1157 5 2571
spec 2570 17 2572
mp 298 2573 2336
* 5 845
= 2575 17
spec 2169 845 2336
* 17 845
= 2578 1
+ 5 5
= 1 1164
= 1164 1
* 2498 5
* 2498 17
= 2584 1
* 51 5
+ 2586 2586
* 51 17
+ 2588 2588
= 2589 1
+ 5 2586
+ 17 2588
= 2592 25
spec 56 5 2336
refl 2591
law 2595
subst 2593 2586 5 2594 2596
+ 1 2588
= 2589 2598
refl 2587
law 2600
subst 2599 2586 5 2594 2601
subst 2590 2591 2580 2597 2602
spec 2536 5 2543
subst 2585 2587 2580 2603 2604
* 1 17
= 1164 2606
refl 1174
law 2608
subst 2607 845 2498 2514 2609
subst 2582 2583 2580 2605 2610
subst 2581 1174 2580 2611 2609
* 5 2498
* 17 2498
= 2614 1
* 5 51
+ 2616 2616
* 17 51
+ 2618 2618
= 2619 1
+ 5 2616
+ 17 2618
= 2622 25
spec 53 5 2336
refl 2621
law 2625
subst 2623 2616 5 2624 2626
+ 1 2618
= 2619 2628
refl 2617
law 2630
subst 2629 2616 5 2624 2631
subst 2620 2621 2580 2627 2632
* 17 246
+ 2618 70
= 2634 2635
* 127 8
+ 163 268
= 2637 2638
all 2639
spec 74 5 2336
spec 2640 51 2641
spec 2636 51 2642
subst 2615 2617 2580 2633 2643
= 2578 70
refl 2575
law 2646
subst 2645 845 2498 2514 2647
subst 2579 2613 2580 2644 2648
subst 2579 2580 1174 2612 2649
subst 2579 1174 17 2336 2650
mp 2576 2577 2651
intro 2652
mp 2171 2574 2653
mp 446 2336 2654
spec 2263 1 2336
mp 1211 2656 2336
= 2288 127
imp 2658 89
all 2659
imp 2660 89
= 2288 142
imp 2662 89
all 2663
imp 2664 89
spec 2663 1 2336
* 2287 5
= 2667 1
* 845 59
* 845 69
= 2670 1
= 2670 1111
refl 2669
law 2673
subst 2672 59 17 2336 2674
subst 2671 1164 127 2336 2675
= 1 2670
* 845 64
= 2678 2667
refl 5
law 2680
subst 1399 5 845 2336 2681
* 845 1174
= 2683 1
+ 1 1974
+ 1 2685
= 1 2667
+ 51 2498
+ 51 2688
* 2689 1
* 2689 5
= 2691 1
* 2688 1
+ 55 2693
* 2688 5
+ 2586 2695
= 2696 1
+ 1 2693
+ 5 2695
= 2699 8
= 2695 1
+ 55 2534
+ 2586 2583
= 2703 1
+ 1 2534
+ 5 2583
= 2706 8
= 2583 1
= 2587 1
+ 1 55
= 2591 8
spec 56 1 2336
refl 2710
law 2713
subst 2711 55 1 2712 2714
+ 1 2586
= 2587 2716
refl 2535
law 2718
subst 2717 55 1 2712 2719
subst 2709 2710 1974 2715 2720
spec 2536 1 2543
subst 2708 2535 1974 2721 2722
refl 2705
law 2724
subst 2707 2534 1974 2723 2725
+ 1 2583
= 2703 2727
refl 2702
law 2729
subst 2728 55 1 2712 2730
subst 2704 2705 2685 2726 2731
= 2693 2702
spec 2541 2498 2542
spec 2733 1 2734
subst 2701 2702 2685 2732 2735
refl 2698
law 2737
subst 2700 2693 2685 2736 2738
+ 1 2695
= 2696 2740
refl 2694
law 2742
subst 2741 55 1 2712 2743
subst 2697 2698 2686 2739 2744
= 2690 2694
spec 2541 2688 2542
spec 2746 1 2747
subst 2692 2694 2686 2745 2748
= 2667 64
= 2287 1
+ 2688 51
= 2752 1
+ 2498 51
+ 51 2754
= 2755 246
+ 2498 1
+ 51 246
= 2757 2758
+ 2537 1
+ 51 8
= 2760 2761
all 2762
spec 23 51 2336
spec 2763 51 2764
spec 2759 51 2765
refl 2755
law 2767
subst 2756 2754 2688 2766 2768
+ 2688 1
+ 51 2757
= 2770 2771
spec 2763 2498 2764
spec 2772 51 2773
subst 2753 2755 2689 2769 2774
s 2688
= 1 2752
+ 2688 0
s 2778
= 2779 208
add0 2688
law 2781
refl 2779
law 2783
subst 2780 2778 2688 2782 2784
addS 2688 0
law 2786
subst 2753 2779 2776 2785 2787
refl 2752
law 2789
subst 2777 2752 2776 2788 2790
= 2287 208
= 1121 1
s 2498
= 1 2754
= 2754 1
+ 2498 0
s 2797
= 2798 208
add0 2498
law 2800
refl 2798
law 2802
subst 2799 2797 2498 2801 2803
addS 2498 0
law 2805
subst 2796 2798 2794 2804 2806
refl 2754
law 2808
subst 2795 2754 2794 2807 2809
= 1121 208
refl 1121
law 2812
subst 2811 845 2498 2514 2813
subst 2793 2794 2754 2810 2814
subst 2793 2754 2688 2766 2815
refl 2287
law 2817
subst 2792 1121 2688 2816 2818
subst 2751 2776 2752 2791 2819
subst 2751 2752 2689 2775 2820
refl 2288
law 2822
subst 2750 2287 2689 2821 2823
subst 2668 2690 2686 2749 2824
subst 2687 2288 2686 2825 2823
* 2498 1974
* 2498 2580
= 2828 1
+ 1974 1974
+ 2580 1
+ 5 8
= 2831 2832
spec 23 1 2336
spec 22 1 2834
spec 2833 1974 2835
* 51 1974
+ 2837 2837
* 51 2580
+ 2839 2839
= 2840 1
+ 1974 2837
+ 2580 2839
= 2843 2831
= 2839 1
* 51 8
+ 2586 55
= 2846 2847
all 2848
spec 74 51 2336
spec 2849 1 2850
spec 2848 1 2851
subst 2845 2535 1974 2721 2852
refl 2842
law 2854
subst 2844 2837 1974 2853 2855
+ 1 2839
= 2840 2857
refl 2838
law 2859
subst 2858 2837 1974 2853 2860
subst 2841 2842 2830 2856 2861
spec 2536 1974 2543
subst 2829 2838 2830 2862 2863
subst 2829 2830 2686 2836 2864
* 2498 1111
* 2498 1174
= 2867 2534
= 1174 1
= 1174 64
subst 2870 845 2498 2514 2554
subst 2869 2534 1974 2723 2871
refl 2866
law 2873
subst 2868 1111 1974 2872 2874
* 1 1174
= 2683 2876
* 845 1111
refl 2878
law 2879
subst 2877 845 2498 2514 2880
subst 2684 2866 2827 2875 2881
subst 2684 2827 2686 2865 2882
subst 2684 2686 2288 2826 2883
subst 2679 845 5 2682 2884
subst 2677 2669 2288 2885 2674
subst 2668 2669 127 2676 2886
mp 2658 2666 2887
intro 2888
mp 2665 2336 2889
intro 2890
gen 2891
mp 297 2336 2892
intro 2893
dne 2894
mp 2661 2336 2895
intro 2896
mp 2261 2657 2897
mp 2243 2655 2898
intro 2899
mp 2408 2416 2900
intro 2901
mp 2411 2568 2902
intro 2903
intro 2904
mp 298 2905 2464
intro 2906
mp 1211 2907 2471
intro 2908
mp 2266 2909 2336
mp 2567 2336 2910
intro 2911
gen 2912
mp 2268 2559 2913
intro 2914
dne 2915
mp 2414 2336 2916
intro 2917
gen 2918
mp 1114 2336 2919
intro 2920
dne 2921
mp 2302 2336 2922
intro 2923
mp 1116 2482 2924
intro 2925
dne 2926
intro 2927
intro 2928
gen 2929
mp 2305 2370 2930
intro 2931
spec 2272 1 2336
mp 2243 2933 2336
= 1111 127
imp 2935 89
all 2936
imp 2937 89
imp 1154 1115
imp 2938 2939
imp 944 1115
imp 1185 2941
all 2942
spec 1158 845 2336
spec 2943 5 2944
spec 2940 1 2945
mp 1185 2946 2447
mp 944 2947 2336
mp 1115 2934 2948
intro 2949
mp 2424 2435 2950
intro 2951
intro 2952
gen 2953
gen 2954
mp 2281 2932 2955
intro 2956
spec 2248 1 2336
mp 2245 2336 2336
intro 2959
intro 2960
mp 2247 2958 2961
intro 2962
dne 2963
mp 2243 2964 2336
spec 1983 1 2336
mp 1980 2336 2336
intro 2967
intro 2968
mp 1982 2966 2969
intro 2970
dne 2971
mp 1115 2972 2336
mp 1978 2965 2973
intro 2974
intro 2975
gen 2976
mp 2273 2957 2977
intro 2978
imp 409 2270
all 2980
all 2981
= 7 6
imp 2983 89
all 2984
imp 2985 89
= 7 183
imp 2987 89
all 2988
imp 2989 89
imp 2990 2270
spec 2981 208 2336
spec 2991 1 2992
spec 107 208 2336
mp 2986 2993 2994
gen 2995
intro 2996
all 2991
imp 2981 2998
all 2999
= 7 0
imp 3001 89
all 3002
imp 3003 89
imp 3004 2270
all 3005
ind 2981
spec 196 1 2336
= 184 0
imp 3009 89
all 3010
imp 3011 89
imp 112 201
imp 3012 3013
= 695 17
imp 3015 89
all 3016
imp 3017 89
= 695 5
imp 3019 89
all 3020
imp 3021 89
imp 123 3022
imp 3018 3023
all 3024
spec 140 208 2336
spec 3025 0 3026
spec 3014 1 3027
mp 3004 3028 2336
spec 112 1 2336
mp 112 3029 3030
mp 195 3008 3031
intro 3032
dne 3033
intro 3034
gen 3035
mp 3006 3007 3036
spec 1359 1 2336
imp 2373 1120
imp 259 3039
spec 225 51 2336
spec 3040 1 3041
= 0 1
imp 3043 89
imp 3044 259
imp 112 3045
spec 225 0 2336
spec 3046 1 3047
mp 112 3048 3030
refl 0
law 3050
subst 206 0 1 2336 3051
mp 206 2336 3052
intro 3053
mp 3044 3049 3054
mp 259 3042 3055
refl 51
law 3057
subst 1203 51 1 2336 3058
mp 1203 2336 3059
intro 3060
mp 2373 3056 3061
mp 1120 3038 3062
mp 1212 3063 2336
imp 1211 1170
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 453 2270
spec 3070 1 2336
mp 409 3071 2336
mp 1120 2376 2336
mp 2372 3073 2403
intro 3074
mp 1204 3072 3075
imp 527 89
imp 1211 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
spec 3080 1 2336
mp 2171 2574 2336
mp 446 2416 3084
intro 3085
mp 3066 3083 3086
intro 3087
intro 3088
mp 298 3089 2464
intro 3090
mp 1211 3091 2471
intro 3092
mp 2266 3093 2336
mp 3082 2336 3094
intro 3095
gen 3096
mp 2268 3076 3097
intro 3098
dne 3099
intro 3100
mp 409 2336 2336
intro 3102
intro 3103
mp 1350 2336 3104
intro 3105
dne 3106
mp 409 3101 3107
intro 3108
mp 1120 2336 2336
intro 3110
intro 3111
mp 1350 2336 3112
intro 3113
dne 3114
mp 1120 3109 3115
intro 3116
mp 1351 2336 2336
intro 3118
intro 3119
mp 1353 2336 3120
intro 3121
dne 3122
mp 1351 3117 3123
intro 3124
mp 1353 2336 2461
intro 3126
dne 3127
mp 298 3125 3128
intro 3129
mp 1354 3130 2336
mp 3069 2336 3131
intro 3132
gen 3133
mp 1356 3064 3134
intro 3135
dne 3136
mp 2269 2336 3137
intro 3138
imp 92 89
imp 1211 3140
imp 3141 89
spec 2267 1 2336
spec 92 1 2336
mp 92 2416 3144
intro 3145
mp 3142 3143 3146
intro 3147
mp 2269 2336 3148
intro 3149
mp 1212 3139 3150
intro 3151
dne 3152
mp 2269 2336 3153
intro 3154
imp 2260 1116
imp 3156 89
spec 2267 845 2336
mp 2260 2336 2336
subst 1205 1 0 2336 2402
spec 102 845 2336
subst 1115 0 1 3160 3161
mp 1115 3159 3162
intro 3163
mp 3157 3158 3164
intro 3165
mp 2269 2336 3166
intro 3167
mp 207 3155 3168
intro 3169
dne 3170
intro 3171
intro 3172
imp 786 2270
spec 3174 1 2336
imp 136 201
imp 2046 3176
spec 3025 5 3026
spec 3177 17 3178
mp 409 3179 2336
= 695 6
imp 3181 89
all 3182
imp 3183 89
imp 3184 136
spec 282 5 2336
spec 3185 17 3186
mp 616 3187 2336
mp 405 3180 3188
mp 453 3175 3189
intro 3190
gen 3191
mp 2981 3173 3192
intro 3193
gen 3194
intro 3195
gen 3196
mp 3000 3037 3197
mp 2982 2997 3198
mp 2271 2979 3199
intro 3200
mp 2244 2336 2336
intro 3202
intro 3203
mp 2247 2958 3204
intro 3205
dne 3206
= 845 51
imp 3208 89
mp 1208 2336 2336
intro 3210
intro 3211
mp 1210 2336 3212
intro 3213
dne 3214
spec 1207 845 3215
mp 1979 2336 2336
intro 3217
intro 3218
mp 1982 2966 3219
intro 3220
dne 3221
mp 1978 3222 2336
mp 1115 3216 3223
= 51 845
spec 2374 845 2375
mp 1135 2336 2336
intro 3227
intro 3228
mp 2259 2336 3229
intro 3230
dne 3231
mp 1135 3226 3232
subst 2254 845 51 2336 2516
mp 3225 3233 3234
intro 3235
mp 3209 3224 3236
subst 2254 845 1 3237 2516
mp 2254 2336 3238
intro 3239
mp 2217 3207 3240
intro 3241
intro 3242
gen 3243
mp 2264 3201 3244
intro 3245
= 8 51
imp 3247 89
all 3248
imp 3249 89
imp 2253 89
imp 3250 3251
imp 1120 3252
all 3253
* 845 845
= 2282 3255
imp 3256 89
all 3257
imp 3258 89
= 2282 1243
imp 3260 89
all 3261
imp 3262 89
imp 219 3251
imp 1120 3264
all 3265
imp 3266 2260
imp 3263 3267
imp 1135 3268
spec 1409 845 2336
spec 3269 51 3270
+ 845 0
= 3272 845
spec 1133 0 2336
= 3272 1
+ 1 0
= 3272 3276
refl 3272
law 3278
subst 3277 845 2498 2514 3279
subst 3275 2797 2498 2801 3280
subst 3275 2498 845 2517 3281
mp 3273 3274 3282
intro 3283
mp 1135 3271 3284
+ 1121 51
= 3286 3255
spec 3257 51 2336
= 3286 1
= 1 3255
= 3255 1
* 2498 2498
= 3292 1
+ 2498 2498
spec 2759 2498 2765
* 51 2498
+ 3296 3296
= 3297 1
+ 2498 3296
= 3299 2757
= 3296 1
* 51 246
+ 1233 55
= 3302 3303
spec 2849 51 2850
spec 3304 51 3305
subst 3301 2520 2498 2533 3306
refl 3299
law 3308
subst 3300 3296 2498 3307 3309
+ 1 3296
= 3297 3311
refl 3297
law 3313
subst 3312 3296 2498 3307 3314
subst 3298 3299 3294 3310 3315
spec 2536 2498 2543
subst 3293 3297 3294 3316 3317
subst 3293 3294 2689 3295 3318
* 2498 845
= 3320 2534
refl 3320
law 3322
subst 3321 845 2498 2514 3323
* 1 845
= 3255 3325
refl 3255
law 3327
subst 3326 845 2498 2514 3328
subst 3291 3320 3292 3324 3329
subst 3291 3292 2689 3319 3330
subst 3290 3255 2689 3331 3328
+ 1 51
= 3286 3333
refl 3286
law 3335
subst 3334 1121 2688 2816 3336
subst 3289 2752 2689 2775 3337
subst 3289 2689 3255 3332 3338
mp 3287 3288 3339
intro 3340
mp 3259 3285 3341
= 846 51
imp 3343 89
all 3344
imp 3345 89
spec 196 51 2336
spec 2385 1 2386
spec 2384 51 3348
mp 1120 3349 2336
mp 3250 3350 2336
mp 3346 3347 3351
intro 3352
intro 3353
intro 3354
gen 3355
mp 3254 3342 3356
mp 2260 3246 3357
intro 3358
imp 1952 206
+ 1174 1
= 3361 17
imp 3362 89
imp 1139 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 1957 3368
imp 3369 89
imp 3360 3370
imp 3371 89
imp 3372 89
all 3373
spec 1686 1 2336
spec 1685 845 3375
imp 1952 1399
= 1958 127
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 1139 3382
imp 3383 89
imp 1957 3384
imp 3385 89
imp 3377 3386
imp 3387 89
imp 3388 89
all 3389
imp 2201 89
all 3391
imp 3392 89
spec 1536 5 2336
spec 3393 845 3394
= 127 2239
imp 3396 89
all 3397
imp 3398 89
= 17 1175
spec 3397 5 2336
= 1 1165
= 1165 1
imp 1952 781
+ 1164 1
= 3405 127
imp 3406 89
imp 1139 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 1957 3412
imp 3413 89
imp 3404 3414
imp 3415 89
imp 1952 780
* 845 127
+ 3418 1
= 3419 142
imp 3420 89
imp 1139 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 1957 3426
imp 3427 89
imp 3417 3428
imp 3429 89
imp 1952 1501
= 1958 142
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 1139 3436
imp 3437 89
imp 1957 3438
imp 3439 89
imp 3431 3440
imp 3441 89
imp 3442 3406
imp 3430 3443
= 3405 394
imp 3445 89
imp 1139 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 1957 3451
imp 3452 89
imp 3404 3453
imp 3454 89
= 1 142
imp 1952 3456
= 1958 394
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 1139 3462
imp 3463 89
imp 1957 3464
imp 3465 89
imp 3457 3466
imp 3467 89
= 3361 142
imp 3468 3469
imp 3455 3470
all 3471
= 787 542
imp 3473 89
imp 786 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 523 3479
imp 3480 89
imp 782 3481
imp 3482 89
= 1 394
imp 780 3484
= 1503 542
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 453 3490
imp 3491 89
imp 523 3492
imp 3493 89
imp 3485 3494
imp 3495 89
= 818 394
imp 3496 3497
imp 3483 3498
all 3499
all 3500
spec 1699 17 2336
spec 3501 845 3502
spec 3472 5 3503
spec 3444 1 3504
mp 3416 3505 2336
mp 3388 3506 2336
= 1165 3405
imp 3442 1203
= 127 1974
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3509
imp 3514 3515
imp 3515 3514
imp 3517 89
imp 3516 3518
spec 2224 17 2336
mp 3516 2336 2336
intro 3521
intro 3522
mp 3519 3520 3523
intro 3524
dne 3525
mp 3514 3526 2336
spec 3509 1 3527
mp 3388 3528 2336
subst 1205 1 51 3529 2402
refl 1175
law 3531
subst 3508 51 1 3530 3532
subst 3403 3361 17 3507 3533
subst 3402 1175 17 3534 3532
mp 3400 3401 3535
intro 3536
mp 3399 2336 3537
intro 3538
gen 3539
mp 3390 3395 3540
intro 3541
dne 3542
mp 2277 2336 3543
intro 3544
gen 3545
mp 3374 3376 3546
intro 3547
dne 3548
intro 3549
mp 2244 2336 3550
subst 1399 5 2239 2336 2681
spec 2237 1 2336
subst 2217 2239 5 3552 3553
mp 2424 2336 3554
intro 3555
gen 3556
mp 2242 2336 3557
intro 3558
dne 3559
intro 3560
mp 2245 3551 3561
intro 3562
gen 3563
mp 2249 3359 3564
intro 3565
spec 2231 1 2336
imp 2236 2230
imp 2230 2236
imp 3569 89
imp 3568 3570
spec 1983 2239 2336
mp 3568 2336 2336
intro 3573
intro 3574
mp 3571 3572 3575
intro 3576
dne 3577
mp 2236 3578 2336
mp 2230 3567 3579
intro 3580
gen 3581
mp 2238 3566 3582
intro 3583
= 1111 1165
imp 3585 89
spec 2228 5 2336
spec 3586 1 3587
mp 2226 3588 2336
mp 89 2336 3589
intro 3590
gen 3591
mp 2228 2336 3592
intro 3593
dne 3594
intro 3595
gen 3596
mp 2232 3584 3597
intro 3598
imp 219 89
+ 1187 1
= 3601 1165
imp 3602 89
all 3603
imp 3604 89
spec 196 1175 2336
+ 1165 1
= 3607 1165
imp 3608 89
all 3609
imp 3610 89
+ 3418 51
s 3612
+ 3613 1
= 3614 3612
imp 3615 89
all 3616
imp 3617 89
+ 3612 1
= 3619 5
imp 3620 89
all 3621
imp 3622 89
= 3614 5
imp 3624 89
all 3625
imp 3626 89
imp 3623 3627
imp 3618 3628
* 845 142
+ 3630 51
s 3631
+ 3632 1
= 3633 17
imp 3634 89
all 3635
imp 3636 89
= 3633 5
imp 3638 89
all 3639
imp 3640 89
imp 123 3641
imp 3637 3642
all 3643
s 1175
spec 140 3645 2336
spec 3644 1175 3646
spec 3629 1175 3647
* 845 183
+ 3649 1
= 3650 1165
imp 3651 89
all 3652
imp 3653 89
= 3601 3649
imp 3655 89
all 3656
imp 3657 89
* 845 313
= 3614 3659
imp 3660 89
all 3661
imp 3662 89
+ 3659 1
= 3664 5
imp 3665 89
all 3666
imp 3667 89
imp 3668 3627
imp 3663 3669
* 845 6
spec 3644 3671 3646
spec 3670 1175 3672
= 3645 3671
= 1187 1
imp 3675 3627
spec 125 3645 2336
spec 3676 3671 3677
+ 51 2580
+ 51 3679
= 1 3649
= 3649 1
* 2498 2537
+ 51 17
* 2498 3684
= 3685 1
+ 2537 2537
+ 3684 3684
= 3688 1
+ 5 2537
+ 51 3690
+ 17 3684
+ 51 3692
= 3693 246
+ 17 246
+ 51 25
= 3695 3696
+ 127 8
+ 5 128
= 3698 3699
all 3700
spec 34 5 2336
spec 3701 51 3702
spec 3697 5 3703
refl 3691
law 3705
subst 3694 3690 3679 3704 3706
+ 3684 1
= 3708 3696
spec 2763 5 2764
spec 3709 2537 3710
subst 3689 3691 3680 3707 3711
* 51 2537
+ 3713 3713
* 51 3684
+ 3715 3715
= 3716 1
+ 2537 3713
+ 3684 3715
= 3719 3708
= 3715 1
+ 1233 2586
+ 1233 2588
= 3723 1
+ 51 2586
+ 51 2588
= 3726 246
refl 3725
law 3728
subst 3727 2586 5 2594 3729
= 3723 2598
refl 3722
law 3732
subst 3731 1233 51 2524 3733
subst 3724 3725 2537 3730 3734
spec 3304 5 3305
subst 3721 3722 2537 3735 3736
refl 3718
law 3738
subst 3720 3713 2537 3737 3739
+ 1 3715
= 3716 3741
refl 3714
law 3743
subst 3742 3713 2537 3737 3744
subst 3717 3718 3687 3740 3745
spec 2536 2537 2543
subst 3686 3714 3687 3746 3747
subst 3686 3687 3680 3712 3748
* 2498 6
* 2498 183
= 3751 2534
= 183 1
+ 5 51
= 25 42
spec 15 5 2336
spec 3755 51 3756
+ 17 51
= 1 3758
= 3758 1
+ 5 0
s 3761
+ 17 0
s 3763
= 3764 208
add0 5
law 3766
refl 3762
law 3768
subst 3765 3761 5 3767 3769
addS 5 0
law 3771
subst 3760 3762 6 3770 3772
refl 3754
law 3774
subst 3759 3754 6 3773 3775
subst 3753 3754 2537 3757 3776
refl 3750
law 3778
subst 3752 6 2537 3777 3779
* 1 183
= 3649 3781
refl 3671
law 3783
subst 3782 845 2498 2514 3784
subst 3682 3750 3683 3780 3785
subst 3682 3683 3680 3749 3786
subst 3681 3671 3680 3787 3784
+ 3679 51
+ 17 17
+ 51 3790
+ 3791 51
= 3792 1
+ 2580 51
+ 51 3794
+ 3790 51
+ 51 3796
= 3797 246
= 3796 1
+ 5 3754
+ 17 3758
= 3801 25
refl 3800
law 3803
subst 3802 3754 2537 3757 3804
+ 3790 1
+ 17 25
= 3806 3807
= 174 3698
all 3809
spec 23 5 2336
spec 3810 5 3811
spec 3808 51 3812
subst 3799 3800 3690 3805 3813
subst 3799 3690 3679 3704 3814
refl 3795
law 3816
subst 3798 3794 3679 3815 3817
+ 3791 1
+ 51 3806
= 3819 3820
spec 2763 2580 2764
spec 3821 51 3822
subst 3793 3795 3680 3818 3823
s 3679
= 1 3792
+ 3679 0
s 3827
+ 3791 0
s 3829
= 3830 208
add0 3679
law 3832
refl 3828
law 3834
subst 3831 3827 3679 3833 3835
addS 3679 0
law 3837
subst 3793 3828 3825 3836 3838
refl 3789
law 3840
subst 3826 3789 3825 3839 3841
= 1187 208
= 1165 3333
subst 3844 1174 2580 2611 3532
subst 3403 3794 3679 3815 3845
refl 3645
law 3847
subst 3843 1175 3679 3846 3848
subst 3675 3825 3789 3842 3849
subst 3675 3789 3680 3824 3850
subst 3675 3680 3671 3788 3851
mp 3674 3678 3852
mp 3658 3673 3853
= 3361 1165
imp 3855 89
all 3856
imp 3857 89
= 3650 1174
imp 3859 89
all 3860
imp 3861 89
= 3664 1164
imp 3863 89
all 3864
imp 3865 89
= 3405 5
imp 3867 89
all 3868
imp 3869 89
imp 3870 3668
imp 3866 3871
* 845 591
+ 3873 1
= 3874 17
imp 3875 89
all 3876
imp 3877 89
= 3874 5
imp 3879 89
all 3880
imp 3881 89
imp 123 3882
imp 3878 3883
all 3884
spec 140 3671 2336
spec 3885 1111 3886
spec 3872 1175 3887
= 3664 1174
imp 3889 89
all 3890
imp 3891 89
imp 3022 3892
imp 1135 3893
= 3405 1174
imp 3895 89
all 3896
imp 3897 89
imp 123 3898
imp 1135 3899
all 3900
= 3405 163
imp 3902 89
all 3903
imp 3904 89
imp 123 3905
imp 1861 3906
all 3907
all 3908
spec 172 845 2336
spec 3909 845 3910
spec 3901 6 3911
spec 3894 1 3912
spec 107 845 2336
mp 1135 3913 3914
spec 589 1 2336
spec 588 5 3916
mp 3600 3917 2336
mp 201 3915 3918
mp 3862 3888 3919
imp 2869 3870
spec 125 1111 2336
spec 3921 1175 3922
mp 2226 3923 2336
mp 3858 3920 3924
mp 3654 3854 3925
mp 3605 3648 3926
spec 107 1175 2336
mp 3611 3927 3928
mp 3605 3606 3929
mp 89 2336 3930
intro 3931
s 1164
+ 3933 1
= 3934 1164
imp 3935 89
all 3936
imp 3937 89
spec 196 1174 2336
= 3405 1164
imp 3940 89
all 3941
imp 3942 89
s 3418
+ 3944 1
= 3945 3418
imp 3946 89
all 3947
imp 3948 89
= 3419 5
imp 3950 89
all 3951
imp 3952 89
= 3945 5
imp 3954 89
all 3955
imp 3956 89
imp 3953 3957
imp 3949 3958
s 3630
+ 3960 1
= 3961 17
imp 3962 89
all 3963
imp 3964 89
= 3961 5
imp 3966 89
all 3967
imp 3968 89
imp 123 3969
imp 3965 3970
all 3971
s 1174
spec 140 3973 2336
spec 3972 1174 3974
spec 3959 1174 3975
= 3361 1164
imp 3977 89
all 3978
imp 3979 89
= 3934 1174
imp 3981 89
all 3982
imp 3983 89
= 3945 1164
imp 3985 89
all 3986
imp 3987 89
imp 3870 3957
imp 3988 3989
spec 3972 1111 3974
spec 3990 1174 3991
= 3973 1111
= 3933 1
imp 3994 3957
spec 125 3973 2336
spec 3995 1111 3996
subst 2494 1111 1175 2336 2554
subst 3402 1175 3679 3846 3532
s 2580
= 1 3796
+ 2580 0
s 4002
+ 3790 0
s 4004
= 4005 208
add0 2580
law 4007
refl 4003
law 4009
subst 4006 4002 2580 4008 4010
addS 2580 0
law 4012
subst 3799 4003 4000 4011 4013
refl 3794
law 4015
subst 4001 3794 4000 4014 4016
= 3933 208
refl 3973
law 4019
subst 4018 1174 2580 2611 4020
subst 3994 4000 3794 4017 4021
subst 3994 3794 3679 3815 4022
subst 3994 3679 1175 3999 4023
subst 3994 1175 1111 3998 4024
mp 3993 3997 4025
mp 3984 3992 4026
spec 3901 1 3911
spec 3900 5 4028
mp 1135 4029 3914
mp 219 4030 2336
mp 3980 4027 4031
mp 3938 3976 4032
spec 107 1174 2336
mp 3943 4033 4034
mp 3938 3939 4035
mp 89 2336 4036
intro 4037
mp 3600 3932 4038
intro 4039
dne 4040
intro 4041
gen 4042
gen 4043
mp 2229 3599 4044
intro 4045
imp 3388 1970
spec 1972 5 2336
spec 4047 1 4048
mp 1969 4049 2336
mp 2437 2336 2336
intro 4051
intro 4052
mp 2439 2440 4053
intro 4054
dne 4055
imp 206 1185
imp 1185 206
imp 4058 89
imp 4057 4059
imp 206 2938
imp 2938 206
imp 4062 89
imp 4061 4063
imp 4064 89
imp 3388 4065
= 70 142
imp 4067 89
all 4068
imp 4069 89
imp 206 4070
imp 4070 206
imp 4072 89
imp 4071 4073
imp 4074 89
imp 2201 4075
all 4076
spec 2179 5 2336
spec 4077 845 4078
spec 4066 1 4079
mp 1969 4080 2336
mp 4057 2336 2336
intro 4082
intro 4083
mp 4060 4081 4084
intro 4085
dne 4086
mp 206 4087 2336
mp 1185 4056 4088
mp 2423 2336 4089
intro 4090
mp 207 4050 4091
intro 4092
gen 4093
intro 4094
mp 2220 2336 4095
imp 1969 89
all 4097
spec 1536 1 2336
spec 1535 845 4099
= 0 51
= 246 51
imp 4102 89
all 4103
imp 4104 89
imp 259 3044
spec 204 0 2336
spec 4106 51 4107
spec 250 0 2336
mp 4105 4108 4109
imp 3388 1203
spec 4111 1 2336
mp 1969 4112 2336
imp 3388 206
all 4114
imp 2423 4115
imp 4115 2423
imp 4117 89
imp 4116 4118
spec 2215 5 2336
mp 4116 2336 2336
intro 4121
intro 4122
mp 4119 4120 4123
intro 4124
dne 4125
mp 2423 4126 2336
spec 4114 1 4127
mp 1969 4128 2336
subst 1205 1 0 4129 2402
subst 3043 1 51 4113 4130
mp 4101 4110 4131
mp 89 2336 4132
intro 4133
gen 4134
mp 4098 4100 4135
intro 4136
dne 4137
intro 4138
intro 4139
mp 2221 4096 4140
intro 4141
gen 4142
mp 2225 4046 4143
intro 4144
+ 17 1174
+ 0 1111
= 4146 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
+ 127 69
+ 0 70
= 4155 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 1532 206
all 4164
imp 259 4165
imp 4163 4166
spec 2207 1 2336
spec 2206 0 4168
spec 4167 845 4169
imp 1115 4154
spec 1653 845 2336
spec 4171 1 4172
mp 1115 4173 3223
mp 4154 4170 4174
= 2498 845
spec 1955 51 2336
mp 4176 4177 2517
intro 4178
mp 1957 4175 4179
intro 4180
mp 2211 2336 4181
imp 4154 1115
spec 1584 845 2336
spec 4183 1 4184
+ 127 1174
= 4186 4147
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
+ 142 1174
+ 17 1111
= 4194 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
spec 4114 1 2336
mp 1969 4203 2336
+ 127 1111
= 4146 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 4186 4195
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 4212
all 4220
spec 1640 845 2336
spec 4221 1 4222
spec 4220 5 4223
+ 142 1111
= 4146 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 3388 4232
+ 394 268
= 1574 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 2201 4241
all 4242
spec 1711 5 2336
spec 4243 845 4244
spec 4233 1 4245
mp 1969 4246 2336
mp 4212 4224 4247
subst 4202 1 0 4204 4248
mp 4193 2336 4249
intro 4250
gen 4251
mp 4098 4100 4252
intro 4253
dne 4254
mp 4154 4185 4255
mp 1115 2972 4256
intro 4257
mp 2212 4182 4258
intro 4259
gen 4260
mp 2216 4145 4261
intro 4262
imp 786 119
imp 1097 4264
imp 1605 4265
all 4266
spec 2051 5 2336
spec 4267 1 4268
spec 2049 17 4269
+ 394 163
= 4271 1701
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
+ 542 1620
= 1619 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
+ 542 761
= 4287 1621
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 1628
imp 4286 4295
+ 142 2112
+ 127 2114
= 4297 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
+ 127 2112
+ 17 2114
= 4306 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
= 4297 4307
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4314 4321
imp 4305 4322
all 4323
all 4324
spec 1617 5 2336
spec 4325 1 4326
spec 1615 127 4327
spec 4296 17 4328
imp 780 3456
= 1503 394
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 453 4335
imp 4336 89
imp 523 4337
imp 4338 89
imp 4330 4339
imp 4340 89
= 1629 4279
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4341 4348
imp 781 3484
= 1521 542
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 409 4355
imp 4356 89
imp 255 4357
imp 4358 89
imp 4350 4359
imp 4360 89
+ 549 268
= 1574 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4361 4369
all 4370
spec 1711 127 2336
spec 4371 5 4372
spec 4349 1 4373
mp 2201 4374 2336
mp 4241 4329 4375
mp 4278 4376 2336
mp 1708 4270 4377
mp 2198 2336 2336
intro 4379
intro 4380
mp 2200 2336 4381
intro 4382
dne 4383
= 246 313
imp 4385 89
all 4386
imp 4387 89
= 246 591
imp 4389 89
all 4390
imp 4391 89
= 592 5
imp 4393 89
all 4394
imp 4395 89
imp 4396 259
imp 4392 4397
imp 123 259
imp 255 4399
all 4400
spec 140 51 2336
spec 4401 183 4402
spec 4398 5 4403
= 2 127
imp 4405 89
all 4406
imp 4407 89
imp 112 250
spec 190 0 2336
spec 4409 17 4410
spec 112 17 2336
mp 4408 4411 4412
mp 4388 4404 4413
mp 3018 4414 2336
mp 255 4384 4415
mp 2196 4416 3104
intro 4417
dne 4418
mp 409 4378 4419
mp 3018 4420 2336
intro 4421
gen 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
mp 2208 4263 4428
intro 4429
+ 142 163
= 4431 1575
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
+ 0 1620
= 1629 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 1154
spec 1584 5 2336
spec 4447 17 4448
+ 394 761
= 4450 1621
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
+ 17 1586
= 4458 1589
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 1605 4465
all 4466
spec 1640 5 2336
spec 4467 1 4468
spec 1638 17 4469
+ 394 1620
= 1629 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 1514 4478
imp 781 3456
= 1521 394
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 409 4485
imp 4486 89
imp 255 4487
imp 4488 89
imp 4480 4489
imp 4490 89
+ 542 268
= 1574 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4491 4499
all 4500
spec 1711 17 2336
spec 4501 5 4502
spec 4479 1 4503
mp 1532 4504 2336
mp 1708 4470 4505
subst 4457 1 0 2336 4506
mp 4438 4449 4507
intro 4508
mp 2172 2336 4509
= 1503 0
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 453 4515
imp 4516 89
imp 523 4517
imp 4518 89
imp 799 4519
imp 4520 89
imp 4521 89
all 4522
imp 2164 89
all 4524
imp 4525 89
spec 1536 0 2336
spec 4526 5 4527
imp 1713 206
+ 1620 5
= 4530 0
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 786 4535
imp 4536 89
imp 389 4537
imp 4538 89
imp 4529 4539
imp 4540 89
imp 4541 206
spec 2166 17 2336
spec 4542 1 4543
mp 4521 4544 2336
= 4450 4439
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 119
imp 119 4552
imp 4554 89
imp 4553 4555
= 17 142
imp 1713 4557
= 695 142
imp 4559 89
all 4560
imp 4561 89
+ 1620 127
= 4563 394
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4562 4568
imp 4569 89
imp 389 4570
imp 4571 89
imp 4558 4572
imp 4573 89
+ 542 1586
+ 0 1588
= 4575 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 768
imp 768 4583
imp 4585 89
imp 4584 4586
imp 4587 89
imp 4541 4588
imp 4574 4589
= 5 394
imp 2080 4591
= 2087 542
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 541 4597
imp 4598 89
imp 2086 4599
imp 4600 89
imp 4592 4601
imp 4602 89
imp 2080 206
= 2100 0
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 760 4609
imp 4610 89
imp 2086 4611
imp 4612 89
imp 4604 4613
imp 4614 89
+ 549 2112
+ 0 2114
= 4616 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 119
imp 119 4624
imp 4626 89
imp 4625 4627
imp 4628 89
imp 4615 4629
imp 4603 4630
all 4631
= 394 0
= 5 542
imp 4633 4634
= 246 542
imp 4636 89
all 4637
imp 4638 89
+ 2114 17
= 4640 549
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 713 4645
imp 4646 89
imp 4639 4647
imp 4648 89
imp 4635 4649
imp 4650 89
imp 4633 1399
= 7 542
imp 4653 89
all 4654
imp 4655 89
+ 2114 5
= 4657 127
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4639 4664
imp 4665 89
imp 4652 4666
imp 4667 89
* 549 5
+ 720 4669
* 549 1
+ 142 4671
= 4670 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 119
imp 119 4679
imp 4681 89
imp 4680 4682
imp 4683 89
imp 4668 4684
imp 4651 4685
all 4686
all 4687
= 542 0
imp 4689 2081
= 246 549
imp 4691 89
all 4692
imp 4693 89
= 184 549
imp 4695 89
all 4696
imp 4697 89
+ 4671 17
= 4699 142
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
imp 4694 4706
imp 4707 89
imp 4690 4708
imp 4709 89
imp 4689 1399
= 7 549
imp 4712 89
all 4713
imp 4714 89
+ 4671 5
= 4716 127
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4715 4721
imp 4722 89
imp 4694 4723
imp 4724 89
imp 4711 4725
imp 4726 89
* 720 5
+ 394 4728
* 720 1
+ 142 4730
= 4729 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 119
imp 119 4738
imp 4740 89
imp 4739 4741
imp 4742 89
imp 4727 4743
imp 4710 4744
all 4745
all 4746
all 4747
spec 2133 17 2336
spec 4748 127 4749
spec 4688 0 4750
spec 4632 5 4751
spec 4590 1 4752
mp 2147 4753 2336
mp 4521 4754 2336
mp 4553 2336 2336
intro 4756
intro 4757
mp 4556 4755 4758
intro 4759
dne 4760
= 1620 5
imp 4762 89
all 4763
imp 4764 89
= 4458 4576
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4765 4772
spec 1653 17 2336
spec 4773 127 4774
mp 1773 4775 2336
mp 4552 4761 4776
subst 768 1 0 4545 4777
mp 781 2336 4778
intro 4779
gen 4780
mp 4523 4528 4781
intro 4782
dne 4783
intro 4784
mp 2173 4510 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
mp 2180 4430 4791
intro 4792
= 0 0
imp 781 4794
+ 70 0
= 4796 0
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 255 4801
imp 4802 89
imp 255 4803
imp 4804 89
imp 4795 4805
imp 4806 89
= 2136 0
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 2046 4812
imp 4813 89
imp 523 4814
imp 4815 89
imp 782 4816
imp 4817 89
imp 4521 119
imp 4818 4819
imp 1713 781
= 1716 0
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 1097 4826
imp 4827 89
imp 389 4828
imp 4829 89
imp 4821 4830
imp 4831 89
imp 4541 119
imp 4832 4833
all 4834
all 4820
all 4836
spec 2152 0 2336
spec 4837 5 4838
spec 4835 1 4839
spec 4820 0 4840
mp 2164 4841 2336
intro 3051
mp 4795 2336 4843
mp 255 2336 2336
* 5 0
+ 4846 0
= 4847 0
spec 4798 0 2336
* 17 0
+ 4850 0
= 4851 1
+ 0 0
add0 0
law 4854
= 4851 3276
mul0 5
law 4857
refl 4847
law 4859
subst 4856 4846 0 4858 4860
subst 4852 4853 0 4855 4861
mp 4848 4849 4862
intro 4863
mp 4800 4845 4864
intro 4865
intro 4866
mp 4804 4844 4867
intro 4868
mp 4807 4842 4869
intro 4870
gen 4871
gen 4872
mp 2167 4793 4873
intro 4874
imp 4562 2138
imp 4876 89
= 1716 394
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 1097 4882
imp 4883 89
= 127 17
imp 750 4879
imp 4886 89
imp 4885 89
imp 119 4888
= 592 394
imp 4890 89
all 4891
imp 4892 89
+ 761 127
= 4894 394
imp 4895 89
imp 4893 4896
imp 4897 89
+ 593 1
= 4899 542
imp 4900 89
all 4901
imp 4902 89
* 394 17
+ 4904 142
= 4905 542
imp 4906 89
imp 4903 4907
imp 4908 89
+ 1586 1
= 4910 542
imp 4911 89
imp 4656 4912
imp 4913 89
= 142 1
imp 4915 89
imp 37 4916
imp 4917 89
imp 4914 4918
imp 4909 4919
s 542
+ 4921 1
= 4922 549
imp 4923 89
all 4924
imp 4925 89
* 542 127
+ 4927 394
= 4928 549
imp 4929 89
imp 4926 4930
imp 4931 89
+ 2112 1
= 4933 549
imp 4934 89
imp 4715 4935
imp 4936 89
= 394 1
imp 4938 89
imp 767 4939
imp 4940 89
imp 4937 4941
imp 4932 4942
all 4943
= 695 720
imp 4945 89
all 4946
imp 4947 89
* 549 142
+ 4949 17
= 4950 720
imp 4951 89
imp 4948 4952
imp 4953 89
= 7 720
imp 4955 89
all 4956
imp 4957 89
+ 4669 1
= 4959 720
imp 4960 89
imp 4958 4961
imp 4962 89
= 142 5
imp 4964 769
imp 4965 89
imp 4963 4966
imp 4954 4967
all 4968
all 4969
= 695 896
imp 4971 89
all 4972
imp 4973 89
* 720 127
+ 4975 17
= 4976 896
imp 4977 89
imp 4974 4978
imp 4979 89
= 7 896
imp 4981 89
all 4982
imp 4983 89
+ 4728 1
= 4985 896
imp 4986 89
imp 4984 4987
imp 4988 89
imp 4989 771
imp 4980 4990
all 4991
all 4992
all 4993
= 752 903
imp 4995 89
imp 750 4996
imp 4997 89
= 762 903
imp 4999 89
imp 760 5000
imp 5001 89
imp 5002 771
imp 4998 5003
all 5004
all 5005
all 5006
all 5007
spec 778 394 2336
spec 5008 142 5009
spec 4994 5 5010
spec 4970 127 5011
spec 4944 1 5012
spec 4920 17 5013
mp 4898 5014 2336
mp 4887 5015 2336
mp 4885 2336 2336
intro 5017
intro 5018
mp 4889 5016 5019
intro 5020
dne 5021
intro 5022
mp 750 2336 2336
mp 4878 5024 2336
intro 5025
mp 4887 5023 5026
mp 4885 2336 5027
intro 5028
gen 5029
mp 4880 2336 5030
intro 5031
dne 5032
intro 5033
mp 4881 2336 2336
intro 5035
intro 5036
mp 4883 2336 5037
intro 5038
dne 5039
mp 4881 5034 5040
intro 5041
mp 1097 2336 2336
intro 5043
intro 5044
mp 4883 2336 5045
intro 5046
dne 5047
mp 1097 5042 5048
intro 5049
= 5 142
imp 1713 5051
imp 389 4884
imp 5053 89
imp 5052 5054
mp 5053 2336 2336
intro 5056
intro 5057
mp 5055 2336 5058
intro 5059
dne 5060
= 0 127
imp 5062 89
= 2 142
imp 5064 89
all 5065
imp 5066 89
spec 3046 127 3047
spec 112 127 2336
mp 5067 5068 5069
subst 206 0 127 2336 3051
mp 1713 2336 5071
intro 5072
mp 5063 5070 5073
mp 389 5061 5074
mp 4884 5050 5075
intro 5076
mp 4562 2336 2336
mp 2137 5078 2336
intro 5079
mp 4877 5077 5080
mp 37 2336 5081
intro 5082
gen 5083
mp 2139 2336 5084
intro 5085
dne 5086
intro 5087
mp 2140 2336 2336
intro 5089
intro 5090
mp 2142 2336 5091
intro 5092
dne 5093
mp 2140 5088 5094
intro 5095
mp 2046 2336 2336
intro 5097
intro 5098
mp 2142 2336 5099
intro 5100
dne 5101
mp 2046 5096 5102
intro 5103
mp 2144 2336 2336
intro 5105
intro 5106
mp 2146 2336 5107
intro 5108
dne 5109
= 0 17
imp 5111 89
spec 3046 17 3047
mp 4408 5113 4412
subst 206 0 17 2336 3051
mp 780 2336 5115
intro 5116
mp 5112 5114 5117
mp 523 5110 5118
mp 2143 5104 5119
mp 119 2336 5120
intro 5121
mp 1502 2336 2336
intro 5123
intro 5124
mp 1513 2336 5125
intro 5126
dne 5127
mp 780 5128 2336
subst 1205 1 127 5129 2402
mp 2135 2336 2336
intro 5131
intro 5132
mp 2146 2336 5133
intro 5134
dne 5135
mp 780 5136 2336
subst 768 127 1 5130 5137
mp 119 2336 5138
intro 5139
mp 1760 5122 5140
intro 5141
dne 5142
intro 5143
intro 5144
gen 5145
gen 5146
gen 5147
gen 5148
mp 2153 4875 5149
intro 5150
imp 2080 89
+ 142 4669
+ 17 4671
= 5153 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 4656 768
imp 895 5162
imp 5161 5163
+ 127 4728
+ 17 4730
= 5165 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 4715 119
imp 4698 5174
imp 5173 5175
all 5176
spec 2051 142 2336
spec 5177 5 5178
spec 5164 1 5179
= 2113 4307
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
+ 394 2114
= 4306 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
+ 542 4671
= 5153 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
+ 542 4669
= 5204 5154
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 5161
imp 5203 5212
+ 127 4730
= 4729 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
= 4729 5166
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 5173 5228
imp 5221 5229
all 5230
* 896 5
+ 142 5232
* 896 1
+ 127 5234
= 5233 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
+ 127 5232
+ 17 5234
= 5243 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
= 5233 5244
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5251 5258
imp 5242 5259
all 5260
all 5261
spec 1617 142 2336
spec 5262 5 5263
spec 5231 127 5264
spec 5213 1 5265
imp 4633 3456
= 4657 394
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 4656 5272
imp 5273 89
imp 4639 5274
imp 5275 89
imp 5267 5276
imp 5277 89
+ 17 4669
= 5279 5196
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5278 5286
spec 4371 142 4372
spec 5287 5 5288
mp 2098 5289 2336
mp 5195 5266 5290
+ 394 4671
= 5204 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
+ 394 4669
= 5300 5154
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 5211
imp 5299 5308
+ 549 4728
= 5310 5214
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 5310 5166
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5173 5324
imp 5317 5325
all 5326
spec 5262 127 5263
spec 5327 17 5328
spec 5309 1 5329
mp 2122 5330 2336
+ 17 2112
= 5332 2115
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
+ 127 4669
= 5340 5154
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
+ 127 4671
= 5279 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5347 5355
+ 17 4728
= 5357 5214
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5173 5364
all 5365
spec 1640 142 2336
spec 5366 1 5367
spec 5356 17 5368
imp 4633 1501
= 4657 142
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 4656 5375
imp 5376 89
imp 4639 5377
imp 5378 89
imp 5370 5379
imp 5380 89
= 5279 5292
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5381 5388
spec 4501 142 4502
spec 5389 1 5390
mp 2111 5391 2336
mp 5339 5369 5392
mp 4321 5331 5393
mp 5187 5291 5394
mp 4314 5180 5395
mp 2095 2336 2336
intro 5397
intro 5398
mp 2097 2336 5399
intro 5400
dne 5401
= 0 142
imp 5403 89
= 2 394
imp 5405 89
all 5406
imp 5407 89
spec 3046 142 3047
spec 112 142 2336
mp 5408 5409 5410
subst 206 0 142 2336 3051
mp 2080 2336 5412
intro 5413
mp 5404 5411 5414
mp 2086 5402 5415
mp 541 2336 2336
intro 5417
intro 5418
mp 2093 5416 5419
intro 5420
dne 5421
mp 541 5396 5422
mp 2108 2336 2336
intro 5424
intro 5425
mp 2110 2336 5426
intro 5427
dne 5428
mp 2086 5429 5415
mp 760 2336 2336
intro 5431
intro 5432
mp 2106 5430 5433
intro 5434
dne 5435
mp 760 5423 5436
mp 119 2336 5437
intro 5438
mp 2099 2336 2336
intro 5440
intro 5441
mp 2110 2336 5442
intro 5443
dne 5444
mp 2080 5445 2336
subst 1205 1 17 5446 2402
+ 394 2063
+ 142 48
= 5448 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 4885
imp 4885 5456
imp 5458 89
imp 5457 5459
+ 542 2063
= 5461 2065
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 4915
imp 4915 5468
imp 5470 89
imp 5469 5471
imp 5472 89
spec 2078 127 2336
spec 5473 17 5474
mp 5457 2336 2336
intro 5476
intro 5477
mp 5460 5475 5478
intro 5479
dne 5480
+ 542 69
+ 394 70
= 5482 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
subst 5490 142 0 2336 2336
mp 5456 5481 5491
subst 4915 17 1 5447 5492
mp 2082 2336 2336
intro 5494
intro 5495
mp 2097 2336 5496
intro 5497
dne 5498
mp 2080 5499 2336
subst 768 127 1 5493 5500
mp 119 2336 5501
intro 5502
mp 5152 5439 5503
intro 5504
dne 5505
intro 5506
mp 2123 2336 5507
= 4306 2115
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
= 2113 4298
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 5204 4672
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5161 5211
imp 5529 5530
spec 5327 5 5328
spec 5531 17 5532
= 5279 4672
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5161 5540
spec 5366 5 5367
spec 5541 127 5542
mp 5195 5543 5290
mp 5522 5533 5544
subst 1399 5 1 2336 2681
subst 5388 1 5 5546 5392
mp 5515 5545 5547
intro 5548
mp 2124 5508 5549
intro 5550
intro 5551
intro 5552
gen 5553
gen 5554
gen 5555
gen 5556
gen 5557
mp 2134 5151 5558
intro 5559
* 0 17
+ 142 5561
= 5562 1
= 2064 1
add0 17
law 5565
= 2064 128
spec 49 1 2336
refl 2065
law 5569
subst 5567 48 0 5568 5570
subst 5564 3763 17 5566 5571
subst 5563 2065 17 5572 2336
= 1 5562
+ 127 0
add0 127
law 5576
= 5562 143
spec 49 5 2336
refl 2064
law 5580
subst 5578 2063 0 5579 5581
subst 5563 5575 127 5577 5582
subst 5574 2064 127 5583 5581
subst 4915 2064 17 5573 5584
mp 4885 2336 5585
intro 5586
gen 5587
mp 2068 2336 5588
intro 5589
dne 5590
mp 37 2336 5591
intro 5592
gen 5593
mp 2071 2336 5594
intro 5595
dne 5596
intro 5597
mp 2073 2336 5598
+ 142 2063
= 5600 2065
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
+ 17 2063
= 5608 2065
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
spec 2061 0 2336
spec 5615 5 5616
subst 5607 5 1 2336 5617
intro 5618
mp 2074 5599 5619
intro 5620
gen 5621
gen 5622
mp 2079 5560 5623
intro 5624
+ 5 4850
+ 5 70
= 5626 5627
imp 5628 89
all 5629
imp 5630 89
spec 2058 0 2336
+ 1 4846
= 5633 5633
spec 5629 0 2336
refl 5633
law 5636
mp 5634 5635 5637
intro 5638
mp 5631 5632 5639
intro 5640
gen 5641
gen 5642
mp 2062 5625 5643
intro 5644
imp 294 768
imp 136 5646
spec 229 5 2336
spec 5647 1 5648
+ 5 142
= 695 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 136
imp 1612 5655
+ 5 394
= 184 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 123
imp 4314 5662
all 5663
spec 2041 17 2336
spec 5664 5 5665
spec 5656 1 5666
mp 1628 5667 2336
= 128 2033
imp 5669 89
all 5670
imp 5671 89
imp 665 3022
imp 4562 5673
= 592 17
imp 5675 89
all 5676
imp 5677 89
imp 123 4396
imp 5678 5679
all 5680
spec 140 6 2336
spec 5681 17 5682
spec 5674 42 5683
mp 2046 5684 2336
spec 5670 1 2336
+ 1 127
= 128 5687
spec 15 17 2336
spec 5688 1 5689
mp 3755 5686 5690
intro 5691
mp 5672 5685 5692
mp 2037 5668 5693
mp 123 5649 5694
= 7 1987
imp 5696 89
all 5697
imp 5698 89
= 184 5650
imp 5700 89
all 5701
imp 5702 89
imp 5703 123
imp 1605 5704
spec 5664 1 5665
spec 5705 5 5706
+ 142 1588
= 4458 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 1612 5715
= 5332 4298
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 4314 5723
all 5724
spec 1640 17 2336
spec 5725 5 5726
spec 5716 1 5727
mp 1628 5728 2336
mp 1637 5707 5729
= 128 1987
imp 5731 89
all 5732
imp 5733 89
imp 665 201
imp 1097 5735
+ 5 17
spec 3025 17 3026
spec 5736 5737 5738
mp 453 5739 2336
= 18 5737
spec 5732 5 2336
spec 5688 5 5689
mp 5741 5742 5743
intro 5744
mp 5734 5740 5745
mp 5699 5730 5746
mp 219 5695 5747
intro 5748
intro 5749
intro 5750
gen 5751
gen 5752
gen 5753
mp 2052 5645 5754
intro 5755
= 184 17
imp 5757 89
all 5758
imp 5759 89
spec 196 5 2336
+ 2033 1
= 5762 17
imp 5763 89
all 5764
imp 5765 89
= 695 1985
imp 5767 89
all 5768
imp 5769 89
+ 1985 1
= 5771 5
imp 5772 89
all 5773
imp 5774 89
imp 5775 3022
imp 5770 5776
spec 5681 42 5682
spec 5777 5 5778
mp 2037 5779 2336
imp 201 5775
imp 1605 5781
+ 17 394
+ 5783 1
= 5784 5
imp 5785 89
all 5786
imp 5787 89
imp 201 5788
imp 4314 5789
all 5790
spec 2031 17 2336
spec 5791 1 5792
spec 5782 5 5793
mp 1637 5794 5729
imp 302 453
spec 589 5 2336
spec 5796 1 5797
mp 215 5798 2336
mp 409 5795 5799
mp 5766 5780 5800
mp 5760 5761 5801
intro 5802
dne 5803
intro 5804
intro 5805
gen 5806
gen 5807
gen 5808
mp 2042 5756 5809
intro 5810
= 25 183
imp 5812 89
all 5813
imp 5814 89
= 128 313
imp 5816 89
all 5817
imp 5818 89
imp 3022 136
imp 5819 5820
= 143 17
imp 5822 89
all 5823
imp 5824 89
imp 123 665
imp 5825 5826
all 5827
spec 140 5 2336
spec 5828 6 5829
spec 5821 1 5830
spec 117 5 2336
mp 5815 5831 5832
mp 201 5833 2336
+ 127 142
+ 5835 1
= 5836 17
imp 5837 89
all 5838
imp 5839 89
= 174 17
imp 5841 89
all 5842
imp 5843 89
= 5836 150
imp 5845 89
all 5846
imp 5847 89
+ 142 394
+ 5849 1
= 5850 148
imp 5851 89
all 5852
imp 5853 89
= 149 5
imp 5855 89
all 5856
imp 5857 89
= 5850 5
imp 5859 89
all 5860
imp 5861 89
imp 5858 5862
imp 5854 5863
+ 394 542
+ 5865 1
= 5866 17
imp 5867 89
all 5868
imp 5869 89
= 5866 5
imp 5871 89
all 5872
imp 5873 89
imp 123 5874
imp 5870 5875
all 5876
spec 140 1987 2336
spec 5877 25 5878
spec 5864 5 5879
= 128 127
imp 5881 89
all 5882
imp 5883 89
= 143 142
imp 5885 89
all 5886
imp 5887 89
+ 394 1
= 5889 5
imp 5890 89
all 5891
imp 5892 89
+ 142 5
= 5850 5894
imp 5895 89
all 5896
imp 5897 89
imp 5893 5898
imp 5888 5899
= 5889 394
imp 5901 89
all 5902
imp 5903 89
+ 394 17
+ 5905 1
= 5906 505
imp 5907 89
all 5908
imp 5909 89
imp 123 5910
imp 5904 5911
all 5912
+ 542 1
= 5914 127
imp 5915 89
all 5916
imp 5917 89
+ 542 17
+ 5919 1
= 5920 150
imp 5921 89
all 5922
imp 5923 89
imp 123 5924
imp 5918 5925
all 5926
all 5927
spec 159 17 2336
spec 5928 17 5929
spec 5913 127 5930
spec 5900 1 5931
spec 107 17 2336
mp 5884 5932 5933
= 1588 5
imp 5935 89
all 5936
imp 5937 89
imp 207 5893
imp 5938 5939
spec 1347 127 2336
spec 5940 1 5941
+ 148 1588
= 1587 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 4765
imp 4765 5950
imp 5952 89
imp 5951 5953
+ 5905 2114
= 2113 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 5938
imp 5938 5962
imp 5964 89
imp 5963 5965
imp 5966 89
+ 2006 4671
= 5340 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
= 2114 5
imp 5976 89
all 5977
imp 5978 89
imp 5975 5979
imp 5979 5975
imp 5981 89
imp 5980 5982
imp 5983 89
all 5984
spec 2021 127 2336
spec 5985 17 5986
spec 5967 1 5987
mp 5951 2336 2336
intro 5989
intro 5990
mp 5954 5988 5991
intro 5992
dne 5993
= 1 150
refl 25
law 5996
subst 5995 25 5 2336 5997
subst 5187 5 25 5998 2336
mp 5950 5994 5999
mp 4765 5942 6000
mp 207 6001 2336
mp 665 5934 6002
mp 5848 5880 6003
= 150 1
imp 6005 5858
spec 125 25 2336
spec 6006 5 6007
mp 120 6008 2336
mp 5844 6004 6009
intro 6010
= 127 1
imp 6012 89
imp 4396 6013
spec 204 17 2336
spec 6014 5 6015
mp 3018 6016 2336
= 5575 1
= 5575 128
refl 3763
law 6020
subst 6019 0 1 3160 6021
subst 6018 25 5 2336 6022
= 1 5575
subst 6024 3763 17 5566 6021
subst 6012 3763 5 6023 6025
mp 37 6017 6026
intro 6027
mp 207 6011 6028
mp 5840 2336 6029
intro 6030
gen 6031
mp 122 5834 6032
intro 6033
dne 6034
intro 6035
intro 6036
gen 6037
gen 6038
gen 6039
mp 2032 5811 6040
intro 6041
imp 4772 4765
spec 1584 17 2336
spec 6043 1 6044
+ 2006 761
+ 5575 1620
= 6046 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
+ 1987 1586
+ 3763 1588
= 6055 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
= 1597 4576
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6063 6070
+ 1985 2112
+ 1987 2114
= 6072 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 4305
all 6081
+ 1985 4669
+ 1987 4671
= 6083 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
= 5153 5348
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6091 6098
all 6099
all 6100
spec 1999 17 2336
spec 6101 1 6102
spec 6082 0 6103
spec 6071 5 6104
+ 142 127
+ 6106 1586
= 6107 1598
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
= 1 3763
refl 3761
law 6116
subst 6115 3761 5 3767 6117
refl 8
law 6119
spec 5716 8 5727
mp 2014 6121 2336
subst 5715 8 8 6120 6122
subst 6114 5 3761 6118 6123
mp 6054 6105 6124
mp 4446 6045 6125
intro 6126
mp 2015 2336 6127
= 6046 1630
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
+ 6106 1588
= 4458 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6114 6143
spec 5725 8 5726
spec 6144 5 6145
+ 142 0
+ 6147 1588
= 4458 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6070 6063
imp 4305 6080
all 6157
imp 6098 6091
all 6159
all 6160
spec 2004 17 2336
spec 6161 1 6162
spec 6158 0 6163
spec 6156 5 6164
spec 4773 1 4774
mp 1154 6166 2336
mp 4446 6165 6167
subst 6155 8 8 6120 6168
subst 6114 3761 5 3767 6169
mp 6135 6146 6170
intro 6171
mp 2016 6128 6172
intro 6173
gen 6174
gen 6175
gen 6176
mp 2022 6042 6177
intro 6178
+ 127 394
+ 6180 2112
+ 5835 2114
= 6181 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
+ 142 542
+ 6190 4669
+ 5849 4671
= 6191 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
* 542 17
+ 6180 6200
= 6201 6182
imp 6202 89
all 6203
imp 6204 89
spec 6197 5 2336
spec 6203 1 2336
= 6201 1
+ 17 1587
+ 394 6200
+ 127 6210
= 6211 1
+ 17 1589
+ 127 4297
= 6214 1
* 1 394
+ 6216 1987
+ 5835 2112
= 1 6218
= 6218 1
+ 1987 6216
* 5 542
+ 5835 6222
= 6223 1
+ 6216 127
+ 17 6225
+ 6222 1
+ 127 6227
+ 6222 128
= 6228 6229
+ 142 8
+ 5 143
= 6231 6232
all 6233
spec 34 17 2336
spec 6234 6216 6235
spec 6230 127 6236
+ 127 6216
+ 17 6238
+ 142 6222
+ 127 6240
= 6241 128
+ 1 142
= 143 6243
spec 15 127 2336
spec 6244 6216 6245
refl 6239
law 6247
subst 6242 6238 6225 6246 6248
+ 127 143
= 5836 6250
+ 5894 1
= 6252 6231
all 6253
spec 23 17 2336
spec 6254 127 6255
spec 6251 6216 6256
subst 6224 6239 6226 6249 6257
subst 6224 6226 6217 6237 6258
= 6218 5836
* 1 542
= 2114 6261
spec 66 394 2336
spec 6262 1 6263
refl 1988
law 6265
subst 6260 1588 6216 6264 6266
subst 6220 6221 6217 6259 6267
subst 6219 1988 6217 6268 6266
= 6214 128
= 4297 1
= 4297 143
refl 1589
law 6273
subst 6272 1588 6216 6264 6274
subst 6271 6238 6225 6246 6275
refl 6213
law 6277
subst 6270 1589 6225 6276 6278
subst 6215 6226 6217 6237 6279
subst 6215 6217 1988 6269 6280
= 6211 128
refl 6209
law 6283
subst 6282 1587 1589 2336 6284
subst 6212 6213 1988 6281 6285
* 5 394
+ 6287 1985
= 1 6211
+ 6287 142
+ 17 6290
* 17 542
+ 6292 1
+ 127 6293
+ 6292 128
= 6294 6295
spec 6234 6287 6235
spec 6296 142 6297
= 6210 1
+ 142 6287
+ 1 394
= 5889 6301
spec 15 142 2336
spec 6302 6287 6303
= 6210 5889
spec 6262 5 6263
refl 1587
law 6307
subst 6305 1586 6287 6306 6308
subst 6299 6300 6290 6304 6309
subst 6282 1587 6290 6310 6284
subst 6212 6291 6288 6298 6311
subst 6289 6209 6288 6312 6284
+ 1985 6287
+ 6180 6292
= 6315 1
+ 17 6300
+ 394 6292
+ 127 6318
= 6319 128
refl 6317
law 6321
subst 6320 6300 6290 6304 6322
+ 6180 1
+ 127 5889
= 6324 6325
spec 6254 142 6255
spec 6326 6287 6327
subst 6316 6317 6291 6323 6328
subst 6316 6291 6288 6298 6329
= 6201 6324
refl 1986
law 6332
subst 6331 1586 6287 6306 6333
subst 6208 6314 6288 6330 6334
subst 6208 6288 6209 6313 6335
subst 6208 6209 1988 6286 6336
mp 1989 6207 6337
intro 6338
mp 6205 6206 6339
intro 6340
mp 6199 2336 6341
intro 6342
gen 6343
mp 1592 2336 6344
intro 6345
dne 6346
mp 6189 2336 6347
intro 6348
gen 6349
mp 1595 2336 6350
intro 6351
dne 6352
intro 6353
gen 6354
gen 6355
gen 6356
gen 6357
mp 2005 6179 6358
intro 6359
= 6210 2115
imp 6361 89
all 6362
imp 6363 89
spec 5297 5 2336
spec 6362 1 2336
= 6209 6213
+ 1 6210
+ 1 4297
= 6368 6369
= 6210 4297
imp 6370 6371
* 549 127
+ 542 6373
+ 1 6374
= 6375 13
= 6374 5
imp 6376 6377
all 6378
spec 46 1587 2336
spec 6379 1589 6380
spec 6372 17 6381
= 1 6214
subst 6383 6213 6217 6280 6278
subst 6220 6217 6213 6384 6268
subst 6208 1988 6213 6385 2336
= 1 6201
subst 6387 1986 6288 6335 6333
subst 6212 6288 1986 6388 6312
subst 6212 1986 6213 6386 6389
mp 6367 6382 6390
mp 1590 6366 6391
intro 6392
mp 6364 6365 6393
intro 6394
mp 5299 2336 6395
intro 6396
gen 6397
mp 1991 2336 6398
intro 6399
dne 6400
mp 2122 2336 6401
intro 6402
gen 6403
mp 1994 2336 6404
intro 6405
dne 6406
intro 6407
gen 6408
gen 6409
gen 6410
gen 6411
mp 2000 6360 6412
intro 6413
spec 1183 1 2336
subst 1399 5 1974 2336 2681
subst 2869 1974 5 6416 2872
mp 1112 6415 6417
intro 6418
mp 1185 2336 6419
intro 6420
gen 6421
mp 1977 2336 6422
intro 6423
dne 6424
intro 6425
mp 1979 2336 6426
spec 2421 1 2336
subst 2494 1111 5 2336 2554
subst 768 1111 1974 2872 6429
mp 1975 6428 6430
intro 6431
mp 2423 2336 6432
intro 6433
gen 6434
mp 1114 2336 6435
intro 6436
dne 6437
intro 6438
mp 1980 6427 6439
intro 6440
gen 6441
mp 1984 6414 6442
intro 6443
spec 229 1 2336
spec 228 51 6445
spec 282 1 2336
spec 281 51 6447
mp 1966 2336 2336
intro 6449
intro 6450
mp 1968 2336 6451
intro 6452
dne 6453
spec 250 51 2336
mp 1957 6454 6455
mp 1139 2336 2336
intro 6457
intro 6458
mp 1964 6456 6459
intro 6460
dne 6461
mp 1139 6448 6462
mp 3250 6446 6463
mp 259 6464 3055
intro 6465
intro 6466
gen 6467
gen 6468
mp 1973 6444 6469
intro 6470
= 127 208
imp 6472 89
all 6473
spec 213 17 2336
spec 4106 17 4107
mp 523 6476 2336
refl 17
law 6478
subst 1501 17 0 2336 6479
mp 5111 6477 6480
intro 6481
mp 1760 6475 6482
* 127 208
= 6484 235
imp 6485 4885
* 142 208
= 6487 236
imp 6488 4964
all 6489
spec 244 17 2336
spec 6490 5 6491
spec 6486 1 6492
= 268 70
* 127 142
= 6495 1
* 5 127
= 751 1
* 1 142
= 1620 6499
spec 66 127 2336
spec 6500 5 6501
subst 6498 163 6497 6502 2336
= 1 751
spec 6500 17 6501
refl 378
law 6506
subst 6504 378 929 6505 6507
subst 6496 378 6497 6503 6508
subst 6494 127 208 2336 6509
mp 237 6493 6510
mp 37 2336 6511
intro 6512
gen 6513
mp 6474 6483 6514
intro 6515
dne 6516
intro 6517
intro 6518
gen 6519
gen 6520
gen 6521
mp 1951 6471 6522
intro 6523
* 183 720
s 6525
= 7 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 5
= 896 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
* 6 549
s 6540
= 4899 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 394
= 720 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
imp 6554 89
imp 453 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 4765 6560
imp 6539 6561
all 6562
imp 393 6563
all 6564
* 591 549
s 6566
= 7 6567
imp 6568 89
all 6569
imp 6570 89
* 1 6567
+ 6572 5
= 720 6573
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 6571 6578
imp 6579 89
* 6 542
s 6581
= 592 6582
imp 6583 89
all 6584
imp 6585 89
* 1 6582
+ 6587 142
= 549 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6586 6593
imp 6594 89
imp 6595 89
imp 760 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 1154 6601
imp 6580 6602
spec 6564 17 2336
mp 5884 6604 5933
spec 6603 1 6605
mp 1068 6606 2336
mp 944 6607 2336
intro 6608
s 183
* 6610 720
s 6611
= 7 6612
imp 6613 89
all 6614
imp 6615 89
* 1 6612
+ 6617 5
= 896 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
imp 317 6555
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 4765 6630
imp 6625 6631
all 6632
imp 786 6633
imp 6564 6634
all 6635
* 51 549
s 6637
= 7 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 5
= 720 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
imp 3004 6596
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 1154 6656
imp 6651 6657
all 6658
imp 4408 6659
ind 6564
= 268 51
imp 6662 89
all 6663
imp 6664 89
spec 1475 17 2336
mp 1867 6666 2336
= 846 6638
imp 6668 89
all 6669
imp 6670 89
+ 6643 51
= 720 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6671 6677
imp 6678 89
* 51 720
s 6680
= 184 6681
imp 6682 89
all 6683
imp 6684 89
* 1 6681
+ 6686 17
= 896 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6685 6692
imp 6693 89
= 7 6681
imp 6695 89
all 6696
imp 6697 89
+ 6686 5
= 896 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 119
imp 6694 6707
* 51 896
s 6709
= 184 6710
imp 6711 89
all 6712
imp 6713 89
* 1 6710
+ 6715 17
= 903 6716
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 6714 6721
imp 6722 89
= 7 6710
imp 6724 89
all 6725
imp 6726 89
+ 6715 5
= 903 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6727 6733
imp 6734 89
imp 6735 119
imp 6723 6736
all 6737
* 313 903
s 6739
= 184 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 17
= 949 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
= 7 6740
imp 6754 89
all 6755
imp 6756 89
+ 6745 5
= 949 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
imp 6765 119
imp 6753 6766
all 6767
all 6768
= 956 492
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 490 6774
imp 6775 89
= 956 647
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 646 6781
imp 6782 89
imp 6783 119
imp 6776 6784
all 6785
all 6786
all 6787
spec 660 549 2336
spec 6788 542 6789
spec 6769 0 6790
spec 6738 1 6791
spec 6708 51 6792
mp 6651 6793 2336
mp 6679 6794 2336
subst 4765 1 51 6795 2336
mp 6665 6667 6796
intro 6797
dne 6798
intro 6799
intro 6800
gen 6801
intro 6802
mp 6660 6661 6803
= 7 898
imp 6805 89
all 6806
imp 6807 89
+ 904 5
= 903 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 89
all 6817
* 183 903
s 6819
= 7 6820
imp 6821 89
all 6822
imp 6823 89
* 1 6820
+ 6825 5
= 949 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
= 956 348
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
imp 337 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
all 6846
spec 365 720 2336
spec 6847 549 6848
spec 6836 5 6849
= 7 591
imp 6851 89
all 6852
imp 6853 89
* 6 720
s 6855
= 4922 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 542
= 896 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 89
imp 6854 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
* 591 720
s 6876
= 7 6877
imp 6878 89
all 6879
imp 6880 89
* 1 6877
+ 6882 5
= 896 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6881 6888
imp 6889 89
imp 6890 89
all 6891
* 183 896
s 6893
= 7 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 5
= 903 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
= 949 348
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 337 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
all 6920
spec 365 549 2336
spec 6921 542 6922
spec 6910 17 6923
= 7 593
imp 6925 89
all 6926
imp 6927 89
s 549
+ 6929 1
* 6 896
s 6931
= 6930 6932
imp 6933 89
all 6934
imp 6935 89
* 1 6932
+ 6937 549
= 903 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 6936 6943
imp 6944 89
imp 6945 89
imp 6928 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 5979 89
imp 760 6946
imp 6953 89
imp 6954 89
all 6955
= 2114 17
imp 6957 89
all 6958
imp 6959 89
* 591 903
s 6961
= 184 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 17
= 949 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
* 593 949
s 6976
= 7 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 5
= 956 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
= 4671 5
imp 6991 89
all 6992
imp 6993 89
s 720
+ 6995 1
* 6 903
s 6997
= 6996 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 720
= 949 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 89
imp 4656 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 6994 7017
imp 6990 7018
= 143 549
imp 7020 89
all 7021
imp 7022 89
= 592 549
imp 7024 89
all 7025
imp 7026 89
= 143 591
imp 7028 89
all 7029
imp 7030 89
= 5889 593
imp 7032 89
all 7033
imp 7034 89
= 4899 5
imp 7036 89
all 7037
imp 7038 89
imp 7039 5893
imp 7035 7040
= 5914 17
imp 7042 89
all 7043
imp 7044 89
= 5914 5
imp 7046 89
all 7047
imp 7048 89
imp 123 7049
imp 7045 7050
all 7051
spec 140 127 2336
spec 7052 313 7053
spec 7041 542 7054
spec 117 127 2336
mp 7031 7055 7056
mp 7027 7057 2336
mp 7023 2336 7058
spec 7019 5 7059
mp 6975 7060 2336
= 2114 1069
imp 7062 89
all 7063
imp 7064 89
imp 6952 6960
imp 7065 7066
imp 7066 7065
imp 7068 89
imp 7067 7069
= 846 542
imp 7071 89
all 7072
imp 7073 89
= 59 549
imp 7075 89
all 7076
imp 7077 89
= 1 542
imp 1204 7079
imp 7078 7080
all 7081
imp 7082 89
imp 7074 7083
imp 7084 89
= 846 549
imp 7086 89
all 7087
imp 7088 89
= 59 720
imp 7090 89
all 7091
imp 7092 89
= 1 549
imp 1204 7094
imp 7093 7095
all 7096
imp 7097 89
imp 7089 7098
imp 7099 89
= 4671 69
imp 7101 89
all 7102
imp 7103 89
= 4671 17
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 7109 6994
imp 7104 7110
imp 7110 7104
imp 7112 89
imp 7111 7113
imp 7114 89
imp 7100 7115
= 846 720
imp 7117 89
all 7118
imp 7119 89
= 59 896
imp 7121 89
all 7122
imp 7123 89
= 1 720
imp 1204 7125
imp 7124 7126
all 7127
imp 7128 89
imp 7120 7129
imp 7130 89
= 4730 69
imp 7132 89
all 7133
imp 7134 89
= 4730 17
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
= 4730 5
imp 7141 89
all 7142
imp 7143 89
imp 7140 7144
imp 7135 7145
imp 7145 7135
imp 7147 89
imp 7146 7148
imp 7149 89
imp 7131 7150
all 7151
spec 1877 394 2336
spec 7152 1 7153
spec 7116 5 7154
mp 7085 7155 2336
mp 7067 2336 2336
intro 7157
intro 7158
mp 7070 7156 7159
intro 7160
dne 7161
= 1 1069
s 591
* 7164 903
s 7165
= 695 7166
imp 7167 89
all 7168
imp 7169 89
* 1 7166
+ 7171 127
= 949 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7170 7177
imp 7178 89
= 1071 7166
imp 7180 89
all 7181
imp 7182 89
+ 7171 1069
= 949 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7183 7189
imp 7190 89
s 929
+ 7192 1
= 7193 951
imp 7194 89
all 7195
imp 7196 89
+ 957 929
= 956 7198
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
imp 7197 7203
imp 7204 89
= 7 951
imp 7206 89
all 7207
imp 7208 89
+ 957 5
= 956 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7209 7215
imp 7216 89
= 1069 1
imp 7217 7218
imp 7205 7219
s 4921
* 7221 956
s 7222
= 184 7223
imp 7224 89
all 7225
imp 7226 89
v n13
* 1 7223
+ 7229 17
= 7228 7230
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
imp 7227 7235
imp 7236 89
= 7 7223
imp 7238 89
all 7239
imp 7240 89
+ 7229 5
= 7228 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7241 7247
imp 7248 89
imp 7249 119
imp 7237 7250
all 7251
* 313 7228
s 7253
= 184 7254
imp 7255 89
all 7256
imp 7257 89
v n14
* 1 7254
+ 7260 17
= 7259 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7258 7266
imp 7267 89
= 7 7254
imp 7269 89
all 7270
imp 7271 89
+ 7260 5
= 7259 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7272 7278
imp 7279 89
imp 7280 119
imp 7268 7281
all 7282
all 7283
v n15
= 7285 492
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 490 7290
imp 7291 89
= 7285 647
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 646 7297
imp 7298 89
imp 7299 119
imp 7292 7300
all 7301
all 7302
all 7303
spec 660 903 2336
spec 7304 896 7305
spec 7284 313 7306
spec 7252 64 7307
spec 7220 17 7308
= 4899 720
imp 7310 89
all 7311
imp 7312 89
= 695 6977
imp 7314 89
all 7315
imp 7316 89
+ 6982 127
= 956 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
* 593 896
s 7326
= 7 7327
imp 7328 89
all 7329
imp 7330 89
* 1 7327
+ 7332 5
= 903 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
s 6497
+ 7341 1
= 7342 951
imp 7343 89
all 7344
imp 7345 89
+ 957 6497
= 956 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7346 7352
imp 7353 89
imp 7340 7354
imp 7325 7355
imp 7313 7356
= 4922 896
imp 7358 89
all 7359
imp 7360 89
* 4921 956
s 7362
= 184 7363
imp 7364 89
all 7365
imp 7366 89
* 1 7363
+ 7368 17
= 7228 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7367 7374
imp 7375 89
* 4921 903
s 7377
= 7 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 5
= 949 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
= 1071 7223
imp 7392 89
all 7393
imp 7394 89
+ 7229 1069
= 7228 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7391 7403
imp 7376 7404
imp 7361 7405
all 7406
= 695 903
imp 7408 89
all 7409
imp 7410 89
* 313 949
s 7412
= 7 7413
imp 7414 89
all 7415
imp 7416 89
* 1 7413
+ 7418 5
= 956 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7417 7424
imp 7425 89
* 1072 7228
s 7427
= 1071 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 1069
= 7259 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7426 7441
imp 7268 7442
imp 7411 7443
all 7444
all 7445
spec 7446 127 2336
spec 7407 5 7447
spec 7357 1 7448
mp 7027 7449 2336
mp 6975 7450 2336
mp 6890 7451 2336
mp 7191 7309 7452
mp 7179 7453 2336
refl 64
law 7455
subst 7163 64 17 7454 7456
subst 6994 17 64 7457 2336
mp 7065 7162 7458
mp 6952 7459 2336
mp 6960 7061 7460
= 7 4921
imp 7462 89
all 7463
imp 7464 89
imp 7465 7012
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
spec 7468 1 2336
imp 7049 201
imp 713 7472
spec 3025 142 3026
spec 7473 591 7474
mp 760 7475 2336
spec 117 142 2336
mp 7035 7476 7477
mp 6928 2336 7478
mp 6945 7479 2336
intro 7480
mp 6948 7471 7481
intro 7482
intro 7483
mp 6945 2336 2336
intro 7485
intro 7486
mp 6953 2336 7487
intro 7488
dne 7489
mp 6945 7484 7490
intro 7491
mp 6953 2336 5433
intro 7493
dne 7494
mp 760 7492 7495
intro 7496
mp 6954 7497 2336
mp 7470 2336 7498
intro 7499
gen 7500
mp 6956 7461 7501
intro 7502
dne 7503
mp 6951 2336 7504
intro 7505
= 592 591
imp 7507 89
all 7508
imp 7509 89
= 4922 6877
imp 7511 89
all 7512
imp 7513 89
+ 6882 542
= 896 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 89
imp 7510 7523
imp 7524 89
spec 6949 127 2336
spec 107 313 2336
mp 7510 2336 7527
imp 5979 4938
imp 4938 5979
imp 7530 89
imp 7529 7531
= 542 1
imp 6994 7533
imp 7533 6994
imp 7535 89
imp 7534 7536
imp 7537 89
imp 1211 7538
imp 7100 7539
spec 1885 394 2336
spec 7540 1 7541
mp 7085 7542 2336
imp 7340 1211
imp 7313 7544
= 184 896
imp 7546 89
all 7547
imp 7548 89
imp 6833 1211
imp 7549 7550
all 7551
spec 7552 127 2336
spec 7545 1 7553
mp 7027 7554 2336
mp 6890 7555 2336
mp 1211 7543 7556
mp 7529 2336 2336
intro 7558
intro 7559
mp 7532 7557 7560
intro 7561
dne 7562
mp 5979 7563 2336
refl 394
law 7565
subst 7079 394 1 7564 7566
subst 7340 1 394 7567 2336
mp 7522 7528 7568
intro 7569
mp 7525 7526 7570
intro 7571
mp 6951 2336 7572
intro 7573
mp 6952 7506 7574
intro 7575
dne 7576
mp 6951 2336 7577
intro 7578
gen 7579
mp 6892 6924 7580
intro 7581
dne 7582
mp 6875 2336 7583
intro 7584
gen 7585
mp 6818 6850 7586
intro 7587
dne 7588
intro 7589
intro 7590
gen 7591
intro 7592
intro 7593
gen 7594
mp 6636 6804 7595
mp 6565 6609 7596
intro 7597
intro 7598
intro 7599
intro 7600
intro 7601
intro 7602
gen 7603
gen 7604
gen 7605
gen 7606
gen 7607
gen 7608
gen 7609
mp 1945 6524 7610
intro 7611
spec 1207 5 3215
mp 944 7613 2336
= 51 5
spec 2374 5 2375
mp 1221 2336 2336
intro 7617
intro 7618
mp 1404 2336 7619
intro 7620
dne 7621
mp 1221 7616 7622
subst 1399 5 51 2336 2681
mp 7615 7623 7624
intro 7625
mp 1202 7614 7626
intro 7627
mp 1879 2336 7628
spec 92 5 2336
subst 1154 5 1 2336 7630
intro 7631
mp 1808 7629 7632
intro 7633
intro 7634
intro 7635
gen 7636
gen 7637
mp 1886 7612 7638
intro 7639
imp 276 1154
imp 1154 276
imp 7642 89
imp 7641 7643
imp 527 1830
all 7645
imp 398 1203
imp 298 7647
all 7648
= 59 161
imp 7650 89
all 7651
imp 7652 89
imp 7653 298
imp 298 7653
imp 7655 89
imp 7654 7656
imp 7657 89
imp 7649 7658
all 7659
spec 1856 5 2336
spec 7660 1 7661
spec 1854 17 7662
imp 1204 3456
imp 398 7664
= 846 142
imp 7666 89
all 7667
imp 7668 89
all 7665
imp 7670 89
imp 7669 7671
mp 7670 2336 2336
intro 7673
intro 7674
mp 7672 2336 7675
intro 7676
dne 7677
spec 7665 1 7678
mp 527 7679 2336
mp 1204 7680 2336
subst 527 1 127 7681 2336
mp 1645 2336 7682
intro 7683
dne 7684
intro 7685
intro 7686
gen 7687
mp 7646 7663 7688
mp 7641 2336 2336
intro 7690
intro 7691
mp 7644 7689 7692
intro 7693
dne 7694
mp 276 7695 2336
intro 7696
intro 7697
mp 1870 2336 7698
= 1 69
= 70 2606
spec 66 5 2336
spec 7701 1 7702
refl 59
law 7704
subst 7700 59 64 7703 7705
= 1620 17
imp 7707 89
all 7708
imp 7709 89
= 1620 69
imp 7711 89
all 7712
imp 7713 89
imp 7710 7714
= 1588 17
imp 7716 89
all 7717
imp 7718 89
= 1588 69
imp 7720 89
all 7721
imp 7722 89
imp 7719 7723
all 7724
spec 279 17 2336
spec 7725 1 7726
spec 7715 5 7727
mp 1868 2336 2336
mp 1154 7728 7729
subst 4765 64 59 7706 7730
mp 276 2336 7731
intro 7732
= 1620 163
imp 7734 89
all 7735
imp 7736 89
imp 1645 7737
spec 7725 5 7726
spec 7738 1 7739
mp 272 7740 2336
mp 276 2336 7741
intro 7742
mp 1868 7733 7743
intro 7744
dne 7745
intro 7746
mp 1871 7699 7747
intro 7748
intro 7749
gen 7750
gen 7751
gen 7752
mp 1878 7640 7753
intro 7754
imp 1799 298
imp 298 1799
imp 7757 89
imp 7756 7758
= 59 6495
imp 7760 89
all 7761
imp 7762 89
imp 7763 446
imp 446 7763
imp 7765 89
imp 7764 7766
imp 7767 89
imp 7649 7768
imp 7653 527
imp 527 7653
imp 7771 89
imp 7770 7772
imp 7773 89
imp 1832 7774
all 7775
spec 1844 5 2336
spec 7776 17 7777
spec 7769 1 7778
mp 1848 7779 2336
mp 7756 2336 2336
intro 7781
intro 7782
mp 7759 7780 7783
intro 7784
dne 7785
* 1 127
= 268 7787
spec 66 17 2336
spec 7788 5 7789
subst 944 69 1069 7790 2336
mp 1799 7786 7791
intro 7792
mp 1849 2336 7793
= 1 378
refl 69
law 7796
subst 7795 69 1069 7790 7797
= 70 163
imp 7799 89
all 7800
imp 7801 89
imp 2171 7802
spec 279 1 2336
spec 278 5 7804
spec 7803 17 7805
mp 298 7806 2336
subst 944 1069 69 7798 7807
intro 7808
mp 1850 7794 7809
intro 7810
intro 7811
gen 7812
gen 7813
gen 7814
mp 1857 7755 7815
intro 7816
spec 53 17 2336
= 59 163
imp 7819 89
all 7820
imp 7821 89
imp 446 1471
imp 298 7823
all 7824
imp 7825 89
imp 1817 7826
imp 7827 89
imp 7828 89
imp 97 7829
imp 7830 89
= 55 127
imp 7832 89
all 7833
imp 7834 89
imp 527 1471
imp 446 7836
all 7837
imp 7838 89
imp 7835 7839
imp 7840 89
imp 7841 89
imp 1817 7842
imp 7843 89
= 59 751
imp 7845 89
all 7846
imp 7847 89
* 142 51
= 59 7849
imp 7850 89
all 7851
imp 7852 89
imp 7848 7853
imp 7653 7854
imp 7844 7855
= 55 142
imp 7857 89
all 7858
imp 7859 89
imp 398 1471
imp 527 7861
all 7862
imp 7863 89
imp 7860 7864
imp 7865 89
imp 7866 89
imp 7835 7867
imp 7868 89
= 59 2618
imp 7870 89
all 7871
imp 7872 89
imp 1795 7873
imp 1799 7874
imp 7869 7875
all 7876
imp 1777 527
imp 398 7878
all 7879
imp 7880 89
imp 1769 7881
imp 7882 89
imp 7883 89
imp 1773 7884
imp 7885 89
imp 1791 1799
imp 1795 7887
imp 7886 7888
all 7889
all 7890
spec 1806 1 2336
spec 1805 5 7892
spec 7891 51 7893
spec 7877 17 7894
spec 7856 1 7895
spec 1828 1 2336
spec 1827 5 7897
mp 1832 7898 2336
mp 7831 7896 7899
= 2606 70
spec 7820 17 2336
= 1 163
spec 7788 1 7789
refl 70
law 7905
subst 7903 70 2606 7904 7906
mp 7901 7902 7907
intro 7908
mp 7822 7900 7909
mp 1836 7910 2336
subst 944 2618 17 7818 7911
intro 7912
mp 1837 2336 7913
= 70 761
imp 7915 89
all 7916
imp 7917 89
imp 4070 7918
spec 278 17 7804
spec 7919 5 7920
mp 446 7921 2336
intro 7922
mp 1838 7914 7923
intro 7924
intro 7925
gen 7926
gen 7927
gen 7928
mp 1845 7817 7929
intro 7930
spec 97 5 2336
mp 1817 2336 7932
spec 97 1 2336
mp 97 2336 7934
spec 1809 1 2336
spec 1808 51 7936
spec 7645 1 2336
mp 446 7938 2336
mp 298 7939 2336
mp 1203 7937 7940
intro 7941
intro 7942
gen 7943
mp 1820 7935 7944
intro 7945
mp 1823 7933 7946
intro 7947
intro 7948
gen 7949
gen 7950
mp 1829 7931 7951
intro 7952
gen 7632
gen 7954
mp 1810 7953 7955
intro 7956
* 127 542
= 59 7958
imp 7959 89
all 7960
imp 7961 89
* 127 394
= 59 7963
imp 7964 89
all 7965
imp 7966 89
* 142 549
= 59 7968
imp 7969 89
all 7970
imp 7971 89
* 142 542
= 59 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 298
imp 7972 7978
all 7979
imp 7980 89
imp 7967 7981
imp 7982 89
imp 7983 89
imp 7962 7984
imp 7985 89
imp 7986 89
all 7987
* 394 720
= 59 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 1538
all 7994
imp 7995 89
imp 298 7996
imp 7997 89
imp 7998 89
imp 7972 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
* 5 142
spec 1749 8005 2336
spec 8004 6497 8006
= 70 6495
imp 8008 89
all 8009
imp 8010 89
= 268 7963
imp 8012 89
all 8013
imp 8014 89
= 268 7958
imp 8016 89
all 8017
imp 8018 89
mp 7983 2336 2336
intro 8020
intro 8021
mp 7985 2336 8022
intro 8023
dne 8024
mp 7980 2336 2336
intro 8026
intro 8027
mp 7982 8025 8028
intro 8029
dne 8030
spec 7979 17 8031
= 1787 1787
spec 8017 394 2336
refl 1787
law 8035
mp 8033 8034 8036
intro 8037
mp 8019 8032 8038
= 945 945
spec 8013 142 2336
refl 945
law 8042
mp 8040 8041 8043
intro 8044
mp 8015 8039 8045
* 142 394
= 268 8047
imp 8048 89
all 8049
imp 8050 89
= 70 8047
imp 8052 89
all 8053
imp 8054 89
imp 1154 4765
imp 1645 8056
imp 944 5938
imp 7719 8058
all 8059
spec 1158 17 2336
spec 8060 5 8061
spec 8057 6495 8062
= 268 7973
imp 8064 89
all 8065
imp 8066 89
= 268 7968
imp 8068 89
all 8069
imp 8070 89
* 394 549
= 59 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 446
imp 7993 8077
= 70 7973
imp 8079 89
all 8080
imp 8081 89
all 8078
imp 8083 89
imp 8082 8084
= 70 7968
imp 8086 89
all 8087
imp 8088 89
imp 8085 89
imp 8090 89
imp 8089 8091
mp 8090 2336 2336
intro 8093
intro 8094
mp 8092 2336 8095
intro 8096
dne 8097
mp 8083 2336 2336
intro 8099
intro 8100
mp 8085 8098 8101
intro 8102
dne 8103
spec 8078 17 8104
mp 8071 8105 2336
mp 8067 8106 2336
mp 272 8063 8107
* 394 542
= 59 8109
imp 8110 89
all 8111
imp 8112 89
* 4904 1
= 8114 1586
imp 8115 89
all 8116
imp 8117 89
imp 944 8118
* 6200 1
= 8120 2112
imp 8121 89
all 8122
imp 8123 89
imp 944 8124
all 8125
spec 1758 127 2336
spec 8126 1 8127
spec 8119 142 8128
imp 7078 1777
imp 7093 8130
= 1588 542
imp 8132 89
all 8133
imp 8134 89
all 8131
imp 8136 89
imp 8135 8137
= 1588 549
imp 8139 89
all 8140
imp 8141 89
imp 8138 89
imp 8143 89
imp 8142 8144
mp 8143 2336 2336
intro 8146
intro 8147
mp 8145 2336 8148
intro 8149
dne 8150
mp 8136 2336 2336
intro 8152
intro 8153
mp 8138 8151 8154
intro 8155
dne 8156
spec 8131 1 8157
* 761 1
= 8159 7968
imp 8160 89
all 8161
imp 8162 89
imp 1713 89
imp 8118 944
imp 5152 8165
imp 4633 89
imp 8124 944
imp 8167 8168
all 8169
spec 1764 127 2336
spec 8170 1 8171
spec 8166 542 8172
mp 8164 8173 2336
= 1 761
refl 268
law 8176
subst 8175 268 5 2336 8177
mp 8089 2336 2336
intro 8179
intro 8180
mp 8092 2336 8181
intro 8182
dne 8183
subst 7993 5 268 8178 8184
mp 8163 8174 8185
mp 7078 8158 8186
= 8159 7973
imp 8188 89
all 8189
imp 8190 89
spec 8166 394 8172
mp 8164 8192 2336
mp 8082 2336 2336
intro 8194
intro 8195
mp 8085 8098 8196
intro 8197
dne 8198
subst 8076 5 268 8178 8199
mp 8191 8193 8200
mp 1777 8187 8201
mp 398 8129 8202
subst 8113 268 5 2336 8203
mp 8055 8108 8204
mp 8051 2336 8205
intro 8206
gen 8207
mp 1153 8046 8208
intro 8209
dne 8210
mp 8011 2336 8211
intro 8212
gen 8213
mp 7988 8007 8214
intro 8215
dne 8216
mp 1799 2336 8217
intro 8218
= 1 929
= 7787 0
subst 1399 5 0 2336 2681
spec 49 17 2336
subst 8221 0 5 8222 8223
refl 1069
law 8225
subst 8220 1069 0 8224 8226
spec 102 1 2336
subst 944 0 1069 8227 8228
mp 1799 2336 8229
intro 8230
mp 1340 8219 8231
intro 8232
dne 8233
intro 8234
intro 8235
intro 8236
gen 8237
gen 8238
gen 8239
gen 8240
gen 8241
mp 1807 7957 8242
intro 8243
spec 270 1 2336
= 142 208
imp 8246 89
all 8247
spec 213 127 2336
mp 8164 8249 2336
= 163 17
* 163 208
= 8252 235
* 161 208
= 8254 6484
= 161 127
imp 8255 8256
* 394 127
* 8258 208
= 8259 236
= 8258 5
imp 8260 8261
all 8262
spec 244 163 2336
spec 8263 17 8264
spec 8257 1 8265
* 161 1
= 8267 268
* 161 394
= 8269 1
* 751 5
* 394 142
* 8272 17
= 8273 1
= 1588 6216
spec 66 142 2336
spec 8275 17 8276
subst 8274 161 945 8277 2336
* 5 6495
= 1 8273
* 6495 5
* 8047 17
= 8282 1
* 127 8005
* 142 1787
= 8285 1
* 6497 142
* 945 1
* 17 1620
= 8288 8289
* 163 1
* 127 59
= 8291 8292
all 8293
spec 86 5 2336
spec 8294 127 8295
spec 8290 142 8296
* 163 142
= 8269 6216
refl 8298
law 8300
subst 8299 163 6497 6502 8301
= 1 8269
* 142 70
= 8267 8304
* 1586 1
* 394 59
= 8306 8307
all 8308
spec 86 127 2336
spec 8309 5 8310
spec 8305 142 8311
subst 8303 8298 8284 8312 8301
subst 8286 8298 8287 8302 8313
subst 8286 8287 8279 8297 8314
* 127 761
* 142 4904
= 8317 1620
spec 8275 5 8276
refl 8316
law 8320
subst 8318 761 8005 8319 8321
* 8047 1
* 142 1588
= 8323 8324
spec 8309 142 8310
spec 8325 5 8326
subst 8283 8316 8284 8322 8327
subst 8283 8284 8279 8315 8328
= 8273 2606
spec 8275 127 8276
refl 8271
law 8332
subst 8330 751 6495 8331 8333
subst 8274 8281 8279 8329 8334
subst 8280 8271 8279 8335 8333
subst 8270 8287 8279 8297 8302
subst 8270 8279 8271 8336 8337
subst 8270 8271 945 8278 8338
subst 8268 142 208 2336 8339
mp 8253 8266 8340
mp 8251 2336 8341
intro 8342
gen 8343
mp 8248 8250 8344
intro 8345
dne 8346
mp 839 8245 8347
intro 8348
mp 272 2336 8349
intro 8350
gen 8351
mp 1754 2336 8352
intro 8353
dne 8354
intro 8355
intro 8356
gen 8357
gen 8358
gen 8359
mp 1765 8244 8360
intro 8361
* 751 1
= 8363 161
imp 8364 89
all 8365
imp 8366 89
spec 8365 1 2336
= 8271 1
* 127 70
* 142 163
= 8371 1620
refl 8370
law 8373
subst 8372 70 5 2336 8374
* 1 929
= 1 8371
= 8371 1
* 127 2606
* 142 6497
= 8380 1
* 1 378
* 5 751
= 8383 59
refl 8382
law 8385
subst 8384 378 929 6505 8386
* 7787 17
* 8005 1
* 5 1620
= 8389 8390
spec 86 1 2336
spec 85 127 8392
spec 8391 17 8393
* 268 17
* 761 127
= 8396 7787
spec 6500 1 6501
refl 8395
law 8399
subst 8397 268 7787 8398 8400
= 1 8396
* 142 59
= 8159 8403
spec 8309 1 8310
spec 8404 17 8405
subst 8402 8395 8379 8406 8400
subst 8381 8395 8388 8401 8407
subst 8381 8388 8382 8394 8408
subst 8381 8382 8376 8387 8409
subst 8372 70 2606 7904 8374
subst 8378 8379 8376 8410 8411
subst 8377 8370 8376 8412 8374
* 929 1
= 8281 1
* 17 7787
= 8284 1
* 2606 127
* 6497 1
* 5 268
= 8419 8420
spec 85 17 8392
spec 8421 127 8422
* 70 127
= 8298 6499
refl 8424
law 8426
subst 8425 70 2606 7904 8427
= 1 8298
all 8404
spec 86 17 2336
spec 8430 1 8431
spec 8293 127 8432
subst 8429 8424 8416 8433 8427
subst 8417 8424 8418 8428 8434
subst 8417 8418 8376 8423 8435
* 17 268
= 8316 268
refl 8437
law 8439
subst 8438 268 7787 8398 8440
* 6495 1
* 127 1620
= 8442 8443
spec 8430 127 8431
spec 8444 1 8445
subst 8415 8437 8416 8441 8446
subst 8415 8416 8376 8436 8447
= 8271 64
refl 1751
law 8450
subst 8449 378 929 6505 8451
subst 8369 8414 8376 8448 8452
subst 8369 8376 8370 8413 8453
subst 8369 8370 163 8375 8454
mp 1752 8368 8455
intro 8456
mp 8367 2336 8457
intro 8458
gen 8459
mp 943 2336 8460
intro 8461
dne 8462
intro 8463
gen 8464
gen 8465
gen 8466
mp 1759 8362 8467
intro 8468
= 25 17
imp 8470 89
all 8471
imp 8472 89
imp 398 1538
all 8474
imp 8475 89
imp 298 8476
imp 8477 89
imp 8478 89
imp 527 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 5884 8484
= 25 142
imp 8486 89
all 8487
imp 8488 89
imp 8489 1744
all 8490
spec 1747 5 2336
spec 8491 5 8492
spec 8485 1 8493
spec 107 5 2336
mp 8473 8494 8495
gen 8496
gen 8497
mp 1750 8469 8498
intro 8499
= 25 313
imp 8501 89
all 8502
imp 8503 89
imp 8504 1744
all 8505
all 8506
imp 1747 8507
all 8508
= 25 0
imp 8510 89
all 8511
imp 8512 89
imp 8513 1744
all 8514
all 8515
ind 1747
imp 446 1482
all 8518
imp 8519 89
imp 92 8520
imp 8521 89
imp 8522 89
imp 298 8523
imp 8524 89
spec 1742 1 2336
imp 446 446
imp 298 8527
all 8528
imp 8529 89
imp 1427 8530
imp 8531 89
imp 8532 89
imp 944 8533
imp 8534 89
spec 1480 5 2336
mp 8513 8536 2336
subst 1399 5 0 8537 2681
spec 1490 1 2336
subst 8535 0 5 8538 8539
mp 8525 8526 8540
intro 8541
intro 8542
gen 8543
gen 8544
mp 8516 8517 8545
imp 780 1205
= 1503 17
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 453 8552
imp 8553 89
imp 523 8554
imp 8555 89
imp 8547 8556
imp 8557 89
imp 8558 89
all 8559
spec 1535 5 4099
imp 1735 89
all 8562
imp 8563 89
imp 1671 89
all 8565
= 25 394
imp 8567 89
all 8568
imp 8569 89
imp 8570 1744
= 25 542
imp 8572 89
all 8573
imp 8574 89
imp 8575 1744
all 8576
spec 8577 1 2336
spec 8571 17 8578
spec 281 127 6447
= 128 591
imp 8581 89
all 8582
imp 8583 89
spec 5736 313 5738
mp 8555 2336 2336
intro 8586
intro 8587
mp 8557 2336 8588
intro 8589
dne 8590
mp 523 8591 5118
mp 453 2336 2336
intro 8593
intro 8594
mp 8553 8592 8595
intro 8596
dne 8597
mp 453 8585 8598
mp 8584 8599 2336
mp 6854 8580 8600
mp 393 8579 8601
imp 1777 1655
all 8603
imp 8604 89
imp 527 8605
imp 8606 89
imp 8607 89
imp 398 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
spec 8611 1 2336
= 17 127
imp 2080 8615
+ 1588 127
= 8617 142
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 750 8622
imp 8623 89
imp 2086 8624
imp 8625 89
imp 8616 8626
imp 8627 89
imp 1777 298
imp 527 8629
all 8630
imp 8631 89
imp 398 8632
imp 8633 89
imp 8634 89
imp 446 8635
imp 8636 89
imp 8637 8610
imp 8628 8638
imp 4633 5051
= 4640 394
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
imp 713 8645
imp 8646 89
imp 4639 8647
imp 8648 89
imp 8640 8649
imp 8650 89
imp 7078 298
imp 446 8652
all 8653
imp 8654 89
imp 1777 8655
imp 8656 89
imp 8657 89
imp 298 8658
imp 8659 89
imp 7078 8629
all 8661
imp 8662 89
imp 398 8663
imp 8664 89
imp 8665 89
imp 1777 8666
imp 8667 89
imp 8660 8668
imp 8651 8669
all 8670
imp 4689 1714
= 4699 127
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 4698 8677
imp 8678 89
imp 4694 8679
imp 8680 89
imp 8672 8681
imp 8682 89
imp 7093 298
imp 446 8684
all 8685
imp 8686 89
imp 7078 8687
imp 8688 89
imp 8689 89
imp 298 8690
imp 8691 89
imp 7093 1547
all 8693
imp 8694 89
imp 446 8695
imp 8696 89
imp 8697 89
imp 7078 8698
imp 8699 89
imp 8692 8700
imp 8683 8701
all 8702
all 8703
spec 1740 127 2336
spec 8704 17 8705
spec 8671 5 8706
spec 8639 1 8707
mp 1727 8708 2336
mp 1671 8709 2336
mp 1735 8614 8710
intro 8711
mp 8613 2336 8712
intro 8713
gen 8714
mp 8566 8602 8715
intro 8716
dne 8717
mp 8564 2336 8718
intro 8719
gen 8720
mp 8560 8561 8721
intro 8722
dne 8723
mp 1744 2336 8724
intro 8725
subst 8535 0 5 8222 8539
mp 8525 8526 8727
intro 8728
mp 1744 2336 8729
intro 8730
mp 1340 8726 8731
intro 8732
dne 8733
intro 8734
gen 8735
gen 8736
intro 8737
gen 8738
mp 8509 8546 8739
mp 1748 8500 8740
intro 8741
imp 398 8629
all 8743
imp 8744 89
imp 398 8745
imp 8746 89
imp 8747 89
imp 527 8748
imp 8749 89
imp 8750 8610
imp 1777 1538
all 8752
imp 8753 89
imp 298 8754
imp 8755 89
imp 8756 89
imp 398 8757
imp 8758 89
imp 446 8629
all 8760
imp 8761 89
imp 398 8762
imp 8763 89
imp 8764 89
imp 298 8765
imp 8766 89
imp 8759 8767
all 8768
spec 1558 17 2336
spec 8769 127 8770
spec 8751 1 8771
= 1597 5708
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
= 4297 5188
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8637 8750
imp 8786 8787
= 5300 5348
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 398 8652
all 8796
imp 8797 89
imp 1777 8798
imp 8799 89
imp 8800 89
imp 527 8801
imp 8802 89
imp 8803 8660
imp 8795 8804
all 8805
+ 142 4728
= 8807 5214
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 527 8684
all 8815
imp 8816 89
imp 7078 8817
imp 8818 89
imp 8819 89
imp 446 8820
imp 8821 89
imp 8822 8692
imp 8814 8823
all 8824
all 8825
spec 1676 127 2336
spec 8826 5 8827
spec 8806 17 8828
spec 8788 1 8829
imp 2080 1501
= 2100 142
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 760 8836
imp 8837 89
imp 2086 8838
imp 8839 89
imp 8831 8840
imp 8841 89
= 5332 5188
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8842 8849
spec 4501 127 4502
spec 8850 5 8851
mp 1727 8852 2336
mp 8779 8830 8853
mp 1671 8854 2336
mp 1663 8772 8855
intro 8856
intro 8857
gen 8858
gen 8859
gen 8860
gen 8861
mp 1741 8742 8862
intro 8863
imp 811 89
all 8865
imp 3497 89
imp 453 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 255 8872
imp 8873 89
imp 1678 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
spec 1686 17 2336
spec 8879 5 8880
= 1619 4471
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
spec 8886 1 2336
+ 127 4850
= 5627 8890
spec 1703 0 2336
= 1574 1
+ 163 17
= 8894 1
* 127 0
+ 142 8896
= 1 8897
= 8897 1
= 8897 143
mul0 17
law 8901
refl 8890
law 8903
subst 8900 4850 0 8902 8904
subst 8899 5575 127 5577 8905
subst 8898 8890 127 8906 8904
= 162 394
imp 8908 89
imp 760 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 389 8914
imp 8915 89
imp 4821 8916
imp 8917 89
imp 1713 3456
= 4530 394
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 786 8924
imp 8925 89
imp 389 8926
imp 8927 89
imp 8919 8928
imp 8929 89
imp 8930 801
imp 8918 8931
imp 2080 781
+ 4904 1
= 8934 542
imp 8935 89
imp 4656 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 2086 8941
imp 8942 89
imp 8933 8943
imp 8944 89
imp 2080 3484
= 2100 542
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 760 8951
imp 8952 89
imp 2086 8953
imp 8954 89
imp 8946 8955
imp 8956 89
imp 8957 763
imp 8945 8958
all 8959
= 787 549
imp 8961 89
imp 786 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 523 8967
imp 8968 89
imp 782 8969
imp 8970 89
imp 780 7079
= 1503 549
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 453 8977
imp 8978 89
imp 523 8979
imp 8980 89
imp 8972 8981
imp 8982 89
= 818 542
imp 8983 8984
imp 8971 8985
all 8986
all 8987
spec 1699 127 2336
spec 8988 17 8989
spec 8960 1 8990
spec 8932 5 8991
mp 811 8992 2336
mp 2147 8993 2336
subst 8895 127 8890 8907 8994
+ 2606 5
= 1 8894
= 8894 42
refl 1521
law 8999
subst 8998 70 2606 7904 9000
subst 8997 1521 8996 9001 9000
+ 5 2606
spec 3755 2606 3756
= 1574 25
refl 5627
law 9006
subst 9005 70 2606 7904 9007
subst 8893 9003 8996 9004 9008
subst 8893 8996 1521 9002 9009
subst 8893 1521 8890 8995 9010
mp 8891 8892 9011
intro 9012
mp 1705 8889 9013
intro 9014
mp 8888 2336 9015
intro 9016
gen 9017
mp 8866 8881 9018
intro 9019
dne 9020
intro 9021
gen 9022
gen 9023
gen 9024
mp 1712 8864 9025
intro 9026
imp 1713 780
+ 751 1
= 9029 394
imp 9030 89
imp 760 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 389 9036
imp 9037 89
imp 9028 9038
imp 9039 89
imp 8930 791
imp 9040 9041
imp 389 9042
imp 8957 766
imp 8945 9044
imp 2086 9045
all 9046
imp 8984 89
imp 453 9048
imp 9049 89
imp 8983 9050
imp 8971 9051
imp 523 9052
all 9053
all 9054
spec 1693 127 2336
spec 9055 17 9056
spec 9047 5 9057
spec 9043 1 9058
mp 523 9059 5118
mp 798 9060 2336
mp 1514 9061 2336
mp 819 2336 2336
intro 9063
intro 9064
mp 821 9062 9065
intro 9066
dne 9067
mp 819 2336 9068
intro 9069
= 475 1
spec 3 1 2336
= 475 13
= 378 1
= 378 2606
subst 9075 17 0 2336 7797
subst 9074 2063 0 5579 9076
refl 818
law 9078
subst 9073 69 0 9077 9079
subst 9071 2 1 9072 9080
subst 9071 1 127 5129 9081
mp 819 2336 9082
intro 9083
mp 1760 9070 9084
intro 9085
dne 9086
intro 9087
intro 9088
gen 9089
gen 9090
gen 9091
gen 9092
mp 1700 9027 9093
intro 9094
mp 795 2336 2336
intro 9096
intro 9097
mp 797 2336 9098
intro 9099
dne 9100
mp 523 9101 2336
= 475 142
imp 9103 89
imp 1097 9104
imp 9105 89
+ 8272 1
= 9107 542
imp 9108 89
imp 4656 9109
imp 9110 89
imp 1714 89
imp 6012 9112
+ 751 5
= 9114 394
imp 9115 89
imp 541 9116
imp 9117 89
+ 8272 17
= 9119 542
imp 9120 89
imp 895 9121
imp 9122 89
imp 4914 4966
imp 9123 9124
* 542 394
+ 9126 127
= 9127 549
imp 9128 89
imp 7027 9129
imp 9130 89
= 394 5
imp 9132 6013
imp 9133 89
imp 4937 9134
imp 9131 9135
all 9136
* 549 542
+ 9138 17
= 9139 720
imp 9140 89
imp 4948 9141
imp 9142 89
= 542 5
imp 9144 769
imp 9145 89
imp 4963 9146
imp 9143 9147
all 9148
all 9149
spec 4994 127 5010
spec 9150 5 9151
spec 9137 1 9152
spec 9125 17 9153
mp 9118 9154 2336
mp 4887 9155 2336
mp 1714 2336 2336
intro 9157
intro 9158
mp 9113 9156 9159
intro 9160
dne 9161
subst 9111 5 17 9162 2336
intro 9163
mp 4887 9164 5026
mp 756 2336 9165
intro 9166
gen 9167
mp 4880 2336 9168
intro 9169
dne 9170
intro 9171
mp 4881 9172 5040
intro 9173
mp 1097 9174 5048
intro 9175
mp 389 5061 2336
mp 4884 9176 9177
intro 9178
mp 788 2336 2336
intro 9180
intro 9181
mp 790 2336 9182
intro 9183
dne 9184
mp 788 9179 9185
intro 9186
mp 786 2336 2336
intro 9188
intro 9189
mp 790 2336 9190
intro 9191
dne 9192
mp 786 9187 9193
intro 9194
mp 791 9195 2336
mp 9106 2336 9196
intro 9197
gen 9198
mp 793 9102 9199
intro 9200
dne 9201
intro 9202
intro 9203
intro 9204
gen 9205
gen 9206
gen 9207
gen 9208
mp 1694 9095 9209
intro 9210
= 818 142
imp 9212 89
imp 453 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 259 9221
spec 1499 5 2336
spec 9222 1 9223
mp 259 9224 3055
imp 8866 89
imp 766 89
all 9227
imp 9228 89
imp 389 9229
imp 9230 89
imp 4529 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
spec 9234 5 2336
imp 791 9040
imp 766 8945
all 9239
imp 9050 8971
all 9241
all 9242
spec 826 127 2336
spec 9243 17 9244
spec 9240 5 9245
spec 9238 1 9246
mp 822 9247 2336
mp 798 9237 9248
intro 9249
mp 9236 2336 9250
intro 9251
gen 9252
mp 1493 2336 9253
intro 9254
dne 9255
mp 9226 2336 9256
intro 9257
gen 9258
mp 1496 9225 9259
intro 9260
dne 9261
mp 1685 2336 9262
intro 9263
imp 206 4794
+ 4846 1
= 9266 17
imp 9267 89
imp 409 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 259 9273
imp 9274 89
imp 9265 9275
imp 9276 89
spec 1683 0 2336
mp 9265 2336 4843
spec 4106 1 4107
mp 259 9280 2336
mp 3043 9281 3160
intro 9282
dne 9283
intro 9284
mp 9274 9279 9285
intro 9286
mp 9277 9278 9287
intro 9288
mp 1685 2336 9289
intro 9290
mp 207 9264 9291
intro 9292
dne 9293
gen 9294
gen 9295
mp 1687 9211 9296
intro 9297
spec 1584 1 2336
spec 1583 5 9299
= 2181 4156
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
+ 142 70
= 4155 9308
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
= 4431 4234
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
= 4271 2053
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
= 4431 2053
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9329 9336
imp 9322 9337
= 4450 1630
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 1628 4457
imp 9345 9346
all 9347
spec 1617 1 2336
spec 1616 5 9349
spec 9348 17 9350
spec 9338 0 9351
imp 9329 4241
spec 1640 1 2336
spec 1639 17 9354
spec 9353 5 9355
= 70 394
imp 9357 89
all 9358
imp 9359 89
imp 5187 9329
imp 9360 9361
= 268 542
imp 9363 89
all 9364
imp 9365 89
imp 5347 1628
imp 9366 9367
all 9368
spec 1650 1 2336
spec 1649 127 9370
spec 9369 17 9371
spec 9362 5 9372
mp 1660 2336 2336
intro 9374
intro 9375
mp 1662 2336 9376
intro 9377
dne 9378
mp 527 2336 2336
intro 9380
intro 9381
mp 1659 9379 9382
intro 9383
dne 9384
mp 527 9373 9385
mp 1596 9386 2336
mp 2189 9356 9387
mp 9315 9352 9388
spec 1653 1 2336
spec 1652 17 9390
mp 446 2336 2336
intro 9392
intro 9393
mp 1662 2336 9394
intro 9395
dne 9396
mp 446 9391 9397
mp 9307 9389 9398
mp 4163 9300 9399
mp 298 2336 9400
mp 527 2336 9385
imp 1777 446
imp 398 9403
all 9404
imp 9405 89
imp 9360 9406
imp 9407 89
imp 9408 89
imp 4070 9409
mp 9408 2336 2336
intro 9411
intro 9412
mp 9410 2336 9413
intro 9414
dne 9415
mp 9405 2336 2336
intro 9417
intro 9418
mp 9407 9416 9419
intro 9420
dne 9421
spec 9404 1 9422
+ 394 69
= 9424 4156
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
spec 1583 127 9299
= 9424 9308
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
+ 542 163
= 9440 4234
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
= 9440 2053
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9329 9454
imp 9447 9455
+ 549 761
= 9457 1630
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
= 9457 1621
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 1628 9471
imp 9464 9472
all 9473
spec 1616 127 9349
spec 9474 17 9475
spec 9456 0 9476
= 2181 5483
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
spec 9353 127 9355
= 70 542
imp 9486 89
all 9487
imp 9488 89
imp 5307 9329
imp 9489 9490
= 268 549
imp 9492 89
all 9493
imp 9494 89
imp 5173 1628
imp 9495 9496
all 9497
spec 1649 142 9370
spec 9498 17 9499
spec 9491 127 9500
mp 398 9501 2336
imp 5211 5286
spec 5366 127 5367
spec 9503 17 9504
mp 2122 9505 2336
mp 8786 9502 9506
mp 9484 9485 9507
mp 9439 9477 9508
mp 446 9391 2336
mp 9307 9509 9510
mp 9431 9432 9511
mp 527 9423 9512
mp 398 9513 2336
intro 9514
intro 9515
gen 9516
mp 1665 9402 9517
intro 9518
mp 1668 9401 9519
intro 9520
intro 9521
intro 9522
gen 9523
gen 9524
gen 9525
gen 9526
mp 1677 9298 9527
intro 9528
= 1619 4439
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
+ 17 8896
= 9537 1575
imp 9538 89
all 9539
imp 9540 89
spec 9534 0 2336
= 5626 4156
spec 9539 1 2336
= 9537 1
= 163 1
+ 0 163
= 1 9547
= 9547 1
+ 0 2606
spec 3 2606 2336
= 9547 2
refl 4156
law 9553
subst 9552 70 2606 7904 9554
subst 9549 9550 2606 9551 9555
subst 9548 4156 2606 9556 9554
subst 9546 2606 4156 9557 7904
subst 7903 70 5 2336 7906
subst 768 70 4156 9558 9559
= 9537 25
refl 5626
law 9562
subst 9561 4850 0 8902 9563
subst 9545 3761 5 3767 9564
subst 9545 5 4156 9560 9565
mp 9543 9544 9566
intro 9567
mp 9541 9542 9568
intro 9569
mp 9536 2336 9570
intro 9571
gen 9572
mp 943 2336 9573
intro 9574
dne 9575
intro 9576
gen 9577
gen 9578
mp 1654 9529 9579
intro 9580
= 5300 4672
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
+ 542 4728
+ 394 4730
= 9589 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
* 549 378
+ 394 9598
= 9599 4672
imp 9600 89
all 9601
imp 9602 89
spec 9595 69 2336
* 542 69
+ 142 9605
* 542 70
+ 127 9607
= 9606 9608
spec 9601 70 2336
= 9599 1
* 6200 5
+ 142 9612
* 6373 17
+ 394 9614
= 9615 1
+ 127 8120
* 6373 5
+ 142 9618
= 9619 1
* 1 6292
+ 9621 127
* 549 163
+ 142 9623
= 1 9624
= 9624 1
+ 127 9621
spec 6244 9621 6245
= 9624 143
= 9623 1
* 542 2606
* 549 6497
= 9632 1
* 1 6200
* 5 6373
= 9635 59
* 1 549
= 4671 9637
spec 66 542 2336
spec 9638 17 9639
refl 9634
law 9641
subst 9636 6200 6292 9640 9642
* 6261 17
* 5 549
* 9645 1
* 5 4671
= 9646 9647
spec 85 542 8392
spec 9648 17 9649
* 2114 17
* 4669 127
= 9652 7787
spec 9638 1 9639
refl 9651
law 9655
subst 9653 2114 6261 9654 9656
= 1 9652
* 4669 1
* 549 59
= 9659 9660
* 4728 1
* 720 59
= 9662 9663
all 9664
spec 86 542 2336
spec 9665 1 9666
spec 9661 17 9667
subst 9658 9651 9631 9668 9656
subst 9633 9651 9644 9657 9669
subst 9633 9644 9634 9650 9670
subst 9633 9634 9621 9643 9671
= 9623 4671
refl 9607
law 9674
subst 9673 70 2606 7904 9675
subst 9630 9631 9621 9672 9676
refl 9608
law 9678
subst 9629 9607 9621 9677 9679
subst 9626 9627 9622 9628 9680
subst 9625 9608 9622 9681 9679
= 9619 143
= 9618 1
* 6292 1
* 127 549
* 9686 5
= 9687 1
* 17 6261
* 127 9645
= 9690 1
* 2606 542
spec 8421 542 8422
* 70 542
* 163 549
= 9695 9637
refl 9694
law 9697
subst 9696 70 2606 7904 9698
= 1 9695
spec 8293 542 8432
subst 9700 9694 9689 9701 9698
subst 9691 9694 9692 9699 9702
subst 9691 9692 9621 9693 9703
* 17 2114
* 127 4669
= 9706 268
refl 9705
law 9708
subst 9707 2114 6261 9654 9709
* 9686 1
* 127 4671
= 9711 9712
spec 8430 542 8431
spec 9713 1 9714
subst 9688 9705 9689 9710 9715
subst 9688 9689 9621 9704 9716
= 9618 64
refl 8120
law 9719
subst 9718 6200 6292 9640 9720
subst 9684 9685 9621 9717 9721
refl 9617
law 9723
subst 9683 8120 9621 9722 9724
subst 9620 9627 9622 9628 9725
subst 9620 9622 9608 9682 9726
+ 142 64
= 4297 9728
= 1 6373
refl 6200
law 9731
subst 9730 6200 394 2336 9732
subst 9729 394 6200 9733 6274
subst 6271 9617 9608 9727 9734
subst 6299 1589 9608 9735 2336
+ 394 2606
= 9615 9737
refl 9613
law 9739
subst 9738 6200 394 2336 9740
subst 9616 1587 9608 9736 9741
* 5 6292
+ 9743 142
= 1 9615
+ 142 9743
spec 6302 9743 6303
= 9615 5889
= 9614 1
* 6292 5
* 9686 17
= 9751 1
* 17 6222
* 17 549
* 127 9754
= 9755 1
* 1069 542
= 8414 8437
spec 8294 17 8295
spec 9758 542 9759
* 69 542
* 378 549
= 9762 9637
refl 9761
law 9764
subst 9763 69 1069 7790 9765
= 1 9762
= 1751 8370
spec 8430 5 8431
spec 9768 542 9769
subst 9767 9761 9753 9770 9765
subst 9756 9761 9757 9766 9771
subst 9756 9757 9743 9760 9772
* 17 2112
* 549 17
* 127 9775
= 9776 268
spec 9638 5 9639
refl 9774
law 9779
subst 9777 2112 6222 9778 9780
spec 9713 5 9714
subst 9752 9774 9753 9781 9782
subst 9752 9753 9743 9773 9783
= 9614 2606
refl 9612
law 9786
subst 9785 6200 6292 9640 9787
subst 9749 9750 9743 9784 9788
subst 9748 9612 9743 9789 9740
subst 9616 9746 9744 9747 9790
subst 9745 9613 9744 9791 9740
= 9599 5889
= 9598 1
* 542 1069
* 549 929
= 9796 1
* 5 6200
* 17 6373
= 9799 70
refl 9798
law 9801
subst 9800 6200 6292 9640 9802
* 6222 17
* 9754 1
* 17 4671
= 9805 9806
spec 8294 542 8295
spec 9807 17 9808
* 2112 17
* 9775 127
= 9811 7787
refl 9810
law 9813
subst 9812 2112 6222 9778 9814
= 1 9811
* 9775 1
* 549 70
= 9817 9818
spec 9665 5 9666
spec 9819 17 9820
subst 9816 9810 9795 9821 9814
subst 9797 9810 9804 9815 9822
subst 9797 9804 9798 9809 9823
subst 9797 9798 9743 9803 9824
= 9598 4671
refl 9605
law 9827
subst 9826 69 1069 7790 9828
subst 9794 9795 9743 9825 9829
refl 9606
law 9831
subst 9793 9605 9743 9830 9832
subst 9611 9746 9744 9747 9833
subst 9611 9744 9613 9792 9834
subst 9611 9613 9608 9742 9835
mp 9609 9610 9836
intro 9837
mp 9603 9604 9838
intro 9839
mp 9597 2336 9840
intro 9841
gen 9842
mp 1592 2336 9843
intro 9844
dne 9845
mp 9588 2336 9846
intro 9847
gen 9848
mp 1595 2336 9849
intro 9850
dne 9851
mp 4305 2336 9852
intro 9853
gen 9854
mp 1644 2336 9855
intro 9856
dne 9857
intro 9858
intro 9859
gen 9860
gen 9861
gen 9862
gen 9863
mp 1651 9581 9864
intro 9865
spec 8784 1 2336
= 1621 1619
spec 8774 5 2336
+ 142 4904
= 1 9870
refl 1619
law 9872
subst 9871 1619 1621 2336 9873
mp 9868 9869 9874
intro 9875
mp 8776 9867 9876
intro 9877
mp 8786 2336 9878
intro 9879
gen 9880
mp 1624 2336 9881
intro 9882
dne 9883
mp 8779 2336 9884
intro 9885
gen 9886
mp 1627 2336 9887
intro 9888
dne 9889
intro 9890
gen 9891
gen 9892
gen 9893
mp 1641 9866 9894
intro 9895
= 5310 9590
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
+ 720 5232
+ 542 5234
= 9904 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
* 720 148
+ 549 9913
= 9914 9590
imp 9915 89
all 9916
imp 9917 89
spec 9910 150 2336
* 549 150
+ 542 9920
* 549 25
+ 142 9922
= 9921 9923
spec 9916 25 2336
= 9914 1
+ 6374 4669
* 720 142
+ 549 9928
* 720 17
+ 9929 9930
= 9931 1
+ 394 9775
+ 9933 4669
+ 542 4975
+ 9935 9930
= 9936 1
+ 5300 9775
+ 542 9930
+ 9939 4975
= 9940 1
+ 4672 9775
+ 4729 4975
= 9943 1
+ 9754 142
+ 9637 9945
* 720 150
+ 394 9947
= 1 9948
= 9948 1
+ 9637 9754
+ 142 9951
* 5 720
* 127 720
+ 9953 9954
+ 394 9955
= 9956 1
+ 142 9754
+ 9637 9958
+ 394 9954
+ 9953 9960
+ 9953 1
= 9961 9962
spec 6302 9754 6303
refl 9959
law 9965
subst 9963 9958 9945 9964 9966
+ 394 9962
+ 9953 5889
= 9968 9969
+ 542 8
+ 5 5914
= 9971 9972
all 9973
spec 34 142 2336
spec 9974 9637 9975
spec 9970 9754 9976
subst 9957 9959 9946 9967 9977
= 9948 5889
= 9947 1
* 549 42
* 720 2033
= 9982 1
+ 4671 9775
+ 4728 4975
= 9985 1
+ 9637 9775
+ 9953 4975
= 9988 9962
* 1 720
= 4730 9990
spec 66 549 2336
spec 9991 17 9992
refl 9987
law 9994
subst 9989 9775 9754 9993 9995
+ 1 4975
= 9985 9997
spec 9991 1 9992
refl 9984
law 10000
subst 9998 4671 9637 9999 10001
subst 9986 9987 9951 9996 10002
* 720 8
+ 4728 4730
= 10004 10005
* 896 8
+ 5232 5234
= 10007 10008
all 10009
spec 74 549 2336
spec 10010 1 10011
spec 10006 17 10012
subst 9983 9984 9951 10003 10013
= 9947 4730
refl 9922
law 10016
subst 10015 25 42 5690 10017
subst 9980 9981 9951 10014 10018
refl 9923
law 10020
subst 9979 9922 9951 10019 10021
subst 9950 9952 9946 9978 10022
subst 9949 9923 9946 10023 10021
+ 9637 142
+ 10025 9754
+ 9953 394
+ 10027 9954
= 10028 1
+ 10027 1
= 10030 9969
* 17 896
+ 10032 5
+ 10033 1
+ 10032 8
= 10034 10035
all 10036
spec 23 9637 2336
spec 10037 142 10038
spec 10031 9754 10039
subst 10029 9959 9946 9967 10040
+ 10025 9775
+ 10027 4975
= 10043 10030
refl 10042
law 10045
subst 10044 9775 9754 9993 10046
= 9943 9997
= 4729 1
+ 142 9637
spec 6302 9637 6303
= 4729 5889
refl 4672
law 10053
subst 10052 4671 9637 9999 10054
subst 10049 10050 10025 10051 10055
refl 9942
law 10057
subst 10048 4672 10025 10056 10058
subst 9944 10042 10026 10047 10059
subst 9944 10026 9946 10041 10060
subst 9944 9946 9923 10024 10061
= 9940 9997
refl 9938
law 10064
subst 10063 5300 4672 2336 10065
subst 9941 9942 9923 10062 10066
+ 9754 394
+ 9645 10068
= 1 9940
+ 9645 394
+ 10071 9754
* 17 720
+ 10073 542
+ 10074 9954
= 10075 1
+ 394 9754
+ 9645 10077
+ 542 9954
+ 10073 10079
+ 10073 1
= 10080 10081
+ 1 542
= 5914 10083
spec 15 394 2336
spec 10084 9754 10085
refl 10078
law 10087
subst 10082 10077 10068 10086 10088
+ 10074 1
+ 10073 5914
= 10090 10091
* 127 896
+ 10093 5
+ 10094 1
+ 10093 8
= 10095 10096
all 10097
spec 23 9645 2336
spec 10098 394 10099
spec 10092 9754 10100
subst 10076 10078 10069 10089 10101
+ 10071 9775
+ 10074 4975
= 10104 10090
refl 10103
law 10106
subst 10105 9775 9754 9993 10107
= 9939 1
+ 394 9645
spec 10084 9645 10085
= 9939 5914
spec 9991 5 9992
refl 5300
law 10114
subst 10112 4669 9645 10113 10115
subst 10109 10110 10071 10111 10116
subst 10063 5300 10071 10117 10065
subst 9941 10103 10072 10108 10118
subst 9941 10072 10069 10102 10119
subst 10070 9938 10069 10120 10065
+ 10068 9645
+ 9954 542
+ 10123 10073
= 10124 1
+ 9754 10071
+ 9954 10081
+ 9954 1
+ 10073 10128
= 10127 10129
* 142 896
+ 10131 8
+ 10131 1
+ 5 10133
= 10132 10134
all 10135
spec 34 9754 2336
spec 10136 9645 10137
spec 10130 394 10138
+ 9754 10110
+ 542 10073
+ 9954 10141
= 10142 10128
refl 10140
law 10144
subst 10143 10110 10071 10111 10145
+ 10123 1
+ 9954 5914
= 10147 10148
+ 10131 5
+ 10150 1
= 10151 10132
all 10152
spec 23 9754 2336
spec 10153 394 10154
spec 10149 9645 10155
subst 10125 10140 10126 10146 10156
subst 10125 10126 10069 10139 10157
+ 10068 4669
+ 10123 9930
= 10160 10147
refl 10159
law 10162
subst 10161 4669 9645 10113 10163
+ 1 9930
= 9936 10165
= 9935 1
= 9935 5914
refl 9933
law 10169
subst 10168 9775 9754 9993 10170
subst 10167 10077 10068 10086 10171
refl 9934
law 10173
subst 10166 9933 10068 10172 10174
subst 9937 10159 10122 10164 10175
subst 9937 10122 10069 10158 10176
subst 9937 10069 9938 10121 10177
subst 9937 9938 9923 10067 10178
= 9931 10165
refl 9927
law 10181
subst 10180 6374 9933 2336 10182
subst 9932 9934 9923 10179 10183
+ 9686 542
+ 9645 10185
= 1 9931
+ 10185 9645
* 142 720
+ 10189 549
+ 10190 10073
= 10191 1
+ 9645 542
+ 9686 10193
+ 10189 10081
+ 10189 1
+ 10073 10196
= 10195 10197
* 394 896
+ 10199 8
+ 10199 1
+ 5 10201
= 10200 10202
all 10203
spec 34 9686 2336
spec 10204 9645 10205
spec 10198 542 10206
+ 542 9645
+ 9686 10208
+ 549 10073
+ 10189 10210
= 10211 10196
+ 549 1
+ 1 549
= 10213 10214
spec 15 542 2336
spec 10215 9645 10216
refl 10209
law 10218
subst 10212 10208 10193 10217 10219
+ 10190 1
+ 10189 10213
= 10221 10222
+ 10199 5
+ 10224 1
= 10225 10200
all 10226
spec 23 9686 2336
spec 10227 542 10228
spec 10223 9645 10229
subst 10192 10209 10194 10220 10230
subst 10192 10194 10186 10207 10231
+ 10185 4669
+ 10190 9930
= 10234 10221
refl 10233
law 10236
subst 10235 4669 9645 10113 10237
= 9929 1
+ 542 9686
spec 10215 9686 10216
= 9929 10213
spec 9991 127 9992
refl 6374
law 10244
subst 10242 6373 9686 10243 10245
subst 10239 10240 10185 10241 10246
subst 10180 6374 10185 10247 10182
subst 9932 10233 10188 10238 10248
subst 9932 10188 10186 10232 10249
subst 10187 9927 10186 10250 10182
+ 9645 9686
+ 542 10252
+ 10073 10189
+ 549 10254
= 10255 1
+ 9645 10240
+ 549 10189
+ 10073 10258
= 10259 10081
refl 10257
law 10261
subst 10260 10240 10185 10241 10262
+ 549 10081
+ 10073 10213
= 10264 10265
+ 720 8
+ 720 1
+ 5 10268
= 10267 10269
all 10270
spec 34 542 2336
spec 10271 9645 10272
spec 10266 9686 10273
subst 10256 10257 10186 10263 10274
= 9914 10213
= 9913 1
* 549 2033
* 720 1985
= 10279 1
+ 4669 6373
+ 9930 9928
= 10282 1
+ 9645 6373
+ 10073 9928
= 10285 10081
refl 10284
law 10287
subst 10286 6373 9686 10243 10288
+ 1 9928
= 10282 10290
refl 10281
law 10292
subst 10291 4669 9645 10113 10293
subst 10283 10284 10252 10289 10294
* 720 25
+ 9930 4730
= 10296 10297
spec 10010 5 10011
spec 10298 127 10299
subst 10280 10281 10252 10295 10300
= 9913 4730
spec 6244 5 6245
refl 9920
law 10304
subst 10302 150 2033 10303 10305
subst 10277 10278 10252 10301 10306
refl 9921
law 10308
subst 10276 9920 10252 10307 10309
subst 9926 10253 10186 10275 10310
subst 9926 10186 9927 10251 10311
subst 9926 9927 9923 10184 10312
mp 9924 9925 10313
intro 10314
mp 9918 9919 10315
intro 10316
mp 9912 2336 10317
intro 10318
gen 10319
mp 9584 2336 10320
intro 10321
dne 10322
mp 9903 2336 10323
intro 10324
gen 10325
mp 9587 2336 10326
intro 10327
dne 10328
mp 5529 2336 10329
intro 10330
gen 10331
mp 1592 2336 10332
intro 10333
dne 10334
mp 5522 2336 10335
intro 10336
gen 10337
mp 1595 2336 10338
intro 10339
dne 10340
intro 10341
intro 10342
gen 10343
gen 10344
gen 10345
gen 10346
mp 1618 9896 10347
intro 10348
+ 127 161
= 1620 10350
imp 10351 89
all 10352
imp 10353 89
= 1620 161
imp 10355 89
all 10356
imp 10357 89
= 1588 5894
imp 10359 89
all 10360
imp 10361 89
= 1588 142
imp 10363 89
all 10364
imp 10365 89
imp 10362 10366
imp 5938 10367
= 2114 18
imp 10369 89
all 10370
imp 10371 89
imp 10372 6960
imp 5979 10373
all 10374
spec 1572 127 2336
spec 10375 17 10376
spec 10368 163 10377
= 163 163
spec 10356 5 2336
refl 163
law 10381
mp 10379 10380 10382
intro 10383
mp 10358 10378 10384
= 268 1574
spec 10352 1 2336
= 761 1
= 1 10350
refl 1574
law 10390
subst 10389 1574 1575 2336 10391
+ 0 761
= 1 10393
= 10393 1
+ 0 7787
spec 3 7787 2336
= 10393 2
refl 1575
law 10399
subst 10398 268 7787 8398 10400
subst 10395 10396 7787 10397 10401
subst 10394 1575 7787 10402 10400
subst 10388 7787 1575 10403 8398
subst 10388 1575 1574 10392 10404
mp 10386 10387 10405
intro 10406
mp 10354 10385 10407
mp 1645 2336 10408
intro 10409
gen 10410
mp 1578 2336 10411
intro 10412
dne 10413
mp 272 2336 10414
intro 10415
gen 10416
mp 1581 2336 10417
intro 10418
dne 10419
intro 10420
gen 10421
gen 10422
mp 1585 10349 10423
intro 10424
= 268 5737
imp 10426 89
all 10427
imp 10428 89
= 1620 18
imp 10430 89
all 10431
imp 10432 89
imp 10433 4765
imp 7710 10434
= 1588 18
imp 10436 89
all 10437
imp 10438 89
imp 10439 5938
imp 7719 10440
all 10441
spec 1567 17 2336
spec 10442 1 10443
spec 10435 5 10444
mp 1154 10445 2336
spec 3755 1 3756
subst 4765 8 13 10447 2336
mp 10429 10446 10448
intro 10449
intro 10450
gen 10451
gen 10452
gen 10453
mp 1573 10425 10454
intro 10455
= 1620 2006
imp 10457 89
all 10458
= 1588 127
imp 10460 89
all 10461
imp 10462 89
+ 6106 1
= 10464 142
imp 10465 89
all 10466
imp 10467 89
spec 102 142 2336
subst 5979 0 17 6480 10469
intro 10470
= 128 0
imp 10472 89
all 10473
imp 10474 89
spec 1480 17 2336
+ 0 142
= 5836 10477
imp 10478 89
all 10479
imp 10480 89
+ 0 5
= 6252 10482
imp 10483 89
all 10484
imp 10485 89
= 143 0
imp 10487 89
all 10488
imp 10489 89
imp 10486 10490
+ 505 1
= 10492 18
imp 10493 89
all 10494
imp 10495 89
= 5889 17
imp 10497 89
all 10498
imp 10499 89
imp 10496 10500
all 10501
spec 181 17 2336
spec 10502 0 10503
spec 10491 127 10504
= 10464 10477
imp 10506 89
all 10507
imp 10508 89
= 5836 6106
imp 10510 89
all 10511
imp 10512 89
+ 394 142
= 5850 10514
imp 10515 89
all 10516
imp 10517 89
+ 10514 1
= 10519 5
imp 10520 89
all 10521
imp 10522 89
imp 10523 5862
imp 10518 10524
+ 0 127
spec 5877 2006 5878
spec 10525 10526 10527
= 1987 2006
= 5835 1
imp 10530 5862
spec 125 1987 2336
spec 10531 2006 10532
= 1 6106
spec 6244 17 6245
refl 2006
law 10536
subst 10534 2006 1987 10535 10537
mp 10529 10533 10538
mp 10513 10528 10539
= 143 10477
imp 10541 89
all 10542
imp 10543 89
= 10519 394
imp 10545 89
all 10546
imp 10547 89
imp 5893 10523
imp 10548 10549
+ 542 394
+ 10551 1
= 10552 17
imp 10553 89
all 10554
imp 10555 89
= 10552 5
imp 10557 89
all 10558
imp 10559 89
imp 123 10560
imp 10556 10561
all 10562
spec 140 2006 2336
spec 10563 127 10564
spec 10550 10526 10565
mp 10468 10566 2336
= 127 10526
imp 4915 5893
spec 125 127 2336
spec 10569 10526 10570
= 1 10477
spec 3 127 2336
refl 10526
law 10574
subst 10572 10526 127 10573 10575
mp 10568 10571 10576
mp 10544 10567 10577
mp 10509 10540 10578
mp 10481 10505 10579
mp 10475 10476 10580
mp 780 10471 10581
intro 10582
= 4910 142
imp 10584 89
all 10585
imp 10586 89
= 10464 1586
imp 10588 89
all 10589
imp 10590 89
= 10519 6200
imp 10592 89
all 10593
imp 10594 89
+ 6200 1
= 10596 5
imp 10597 89
all 10598
imp 10599 89
imp 10600 10523
imp 10595 10601
spec 10563 1620 10564
spec 10602 127 10603
= 2006 1620
= 6106 1
imp 10606 10523
spec 125 2006 2336
spec 10607 1620 10608
= 1 1586
refl 1620
law 10611
subst 10610 1620 2006 2336 10612
mp 10605 10609 10613
mp 10591 10604 10614
= 8934 142
imp 10616 89
all 10617
imp 10618 89
= 4910 4904
imp 10620 89
all 10621
imp 10622 89
= 10596 4927
imp 10624 89
all 10625
imp 10626 89
+ 4927 1
= 10628 5
imp 10629 89
all 10630
imp 10631 89
imp 10632 10600
imp 10627 10633
+ 6373 1
= 10635 17
imp 10636 89
all 10637
imp 10638 89
= 10635 5
imp 10640 89
all 10641
imp 10642 89
imp 123 10643
imp 10639 10644
all 10645
spec 140 1620 2336
spec 10646 761 10647
spec 10634 127 10648
= 5914 542
imp 10650 89
all 10651
imp 10652 89
= 10596 2112
imp 10654 89
all 10655
imp 10656 89
imp 123 10657
imp 10653 10658
= 10213 549
imp 10660 89
all 10661
imp 10662 89
+ 9775 1
= 10664 4669
imp 10665 89
all 10666
imp 10667 89
imp 123 10668
imp 10663 10669
all 10670
= 10268 127
imp 10672 89
all 10673
imp 10674 89
+ 9930 1
= 10676 163
imp 10677 89
all 10678
imp 10679 89
imp 123 10680
imp 10675 10681
all 10682
all 10683
spec 172 142 2336
spec 10684 142 10685
spec 10671 1 10686
spec 10659 5 10687
spec 107 142 2336
mp 5904 10688 10689
imp 302 294
spec 221 5 2336
spec 10691 1 10692
mp 215 10693 2336
mp 219 10690 10694
mp 10623 10649 10695
= 761 127
= 4904 1
imp 10698 10632
spec 125 761 2336
spec 10699 127 10700
mp 10697 10701 2336
mp 10619 10696 10702
mp 10587 10615 10703
mp 10468 10583 10704
mp 10463 2336 10705
intro 10706
= 2114 142
imp 10708 89
all 10709
imp 10710 89
spec 10709 1 2336
= 5708 6106
+ 1 2112
= 10714 6243
= 2112 142
imp 10715 10716
+ 1 9775
= 10718 13
= 9775 5
imp 10719 10720
all 10721
spec 46 1588 2336
spec 10722 127 10723
spec 10717 142 10724
= 2113 1
+ 4904 1588
+ 4927 2112
= 10728 1
* 394 25
* 542 150
= 10731 1
= 10731 2114
refl 10730
law 10734
subst 10733 25 5 2336 10735
subst 10732 1586 6106 2336 10736
= 1 10731
* 542 128
+ 4927 2114
= 10739 10740
* 549 8
+ 4669 4671
= 10742 10743
all 10744
spec 74 394 2336
spec 10745 17 10746
spec 10741 1 10747
subst 10738 10730 10727 10748 10735
subst 10729 10730 6106 10737 10749
= 2113 10714
= 1 4927
refl 4904
law 10753
subst 10752 4904 142 2336 10754
refl 5708
law 10756
subst 10751 142 4904 10755 10757
subst 10726 10727 6106 10750 10758
mp 10713 10725 10759
mp 10460 10712 10760
intro 10761
mp 10711 2336 10762
intro 10763
gen 10764
mp 122 2336 10765
intro 10766
dne 10767
mp 10463 2336 10768
intro 10769
mp 215 10707 10770
intro 10771
dne 10772
mp 10463 2336 10773
intro 10774
gen 10775
mp 10459 2336 10776
intro 10777
dne 10778
mp 7710 2336 10779
intro 10780
gen 10781
mp 271 2336 10782
intro 10783
dne 10784
intro 10785
intro 10786
gen 10787
gen 10788
gen 10789
mp 1568 10456 10790
intro 10791
mp 1543 2336 2336
intro 10793
intro 10794
mp 1545 2336 10795
intro 10796
dne 10797
mp 1542 10798 2461
intro 10799
dne 10800
mp 298 2336 10801
mp 1545 2336 9394
intro 10803
dne 10804
mp 446 2336 10805
imp 527 446
imp 398 10807
all 10808
imp 10809 89
imp 2171 10810
imp 10811 89
imp 10812 89
imp 4070 10813
mp 10812 2336 2336
intro 10815
intro 10816
mp 10814 2336 10817
intro 10818
dne 10819
mp 10809 2336 2336
intro 10821
intro 10822
mp 10811 10820 10823
intro 10824
dne 10825
spec 10808 1 10826
mp 527 10827 2336
mp 446 10828 2336
intro 10829
intro 10830
gen 10831
mp 1549 10806 10832
intro 10833
mp 1552 10802 10834
intro 10835
intro 10836
gen 10837
gen 10838
gen 10839
mp 1559 10792 10840
intro 10841
imp 1514 89
all 10843
imp 10844 89
imp 8930 89
all 10846
imp 10847 89
spec 10846 1 2336
imp 791 8930
imp 766 8957
all 10851
imp 9050 8983
all 10853
all 10854
spec 1518 127 2336
spec 10855 17 10856
spec 10852 5 10857
spec 10850 1 10858
mp 822 10859 2336
mp 1514 10849 10860
intro 10861
mp 10848 2336 10862
intro 10863
gen 10864
mp 1493 2336 10865
intro 10866
dne 10867
mp 10845 2336 10868
intro 10869
gen 10870
mp 1496 9225 10871
intro 10872
dne 10873
mp 1535 2336 10874
intro 10875
= 5 5
imp 206 10877
+ 59 17
= 10879 17
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 201 10884
imp 10885 89
imp 259 10886
imp 10887 89
imp 10878 10888
imp 10889 89
spec 1533 5 2336
intro 2681
mp 10878 2336 10892
mp 10887 10893 9285
intro 10894
mp 10890 10891 10895
intro 10896
mp 1535 2336 10897
intro 10898
mp 207 10876 10899
intro 10900
dne 10901
gen 10902
gen 10903
mp 1537 10842 10904
intro 10905
= 246 183
imp 10907 89
all 10908
imp 10909 89
imp 201 259
imp 10910 10911
spec 4401 208 4402
spec 10912 17 10913
spec 4409 1 4410
mp 112 10915 3030
mp 250 10914 10916
mp 821 2336 8595
intro 10918
dne 10919
mp 453 10917 10920
mp 523 6476 10921
mp 5111 10922 6480
intro 10923
dne 10924
intro 10925
mp 1502 2336 10926
mp 453 2336 10920
spec 1505 5 2336
mp 821 2336 9065
intro 10930
dne 10931
mp 819 10929 10932
intro 10933
mp 1507 10928 10934
intro 10935
intro 10936
mp 1511 10927 10937
intro 10938
intro 10939
gen 10940
gen 10941
gen 10942
gen 10943
mp 1519 10906 10944
intro 10945
spec 367 1 2336
mp 259 10947 2336
imp 807 89
all 10949
imp 10950 89
imp 8872 89
all 10952
imp 10953 89
subst 1399 5 208 2336 2681
* 183 1
+ 10956 5
= 10957 142
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 2990 10962
imp 10963 89
imp 10964 89
all 10965
spec 330 1 2336
spec 329 17 10967
* 313 5
+ 10969 1
= 10970 394
imp 10971 89
imp 6854 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
+ 598 1
= 10981 542
imp 10982 89
imp 6928 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
spec 10989 1 2336
imp 616 10959
imp 10993 89
spec 10975 5 2336
mp 616 2336 2336
mp 10958 10996 2336
intro 10997
mp 10994 10995 10998
intro 10999
mp 10977 10992 11000
intro 11001
mp 10991 2336 11002
intro 11003
gen 11004
mp 10960 2336 11005
intro 11006
dne 11007
intro 11008
mp 10961 2336 2336
intro 11010
intro 11011
mp 10963 2336 11012
intro 11013
dne 11014
mp 10961 11009 11015
intro 11016
mp 2990 2336 2336
intro 11018
intro 11019
mp 10963 2336 11020
intro 11021
dne 11022
mp 2990 11017 11023
intro 11024
mp 10964 11025 2336
mp 10980 2336 11026
intro 11027
gen 11028
mp 10966 10968 11029
intro 11030
dne 11031
subst 10954 208 5 10955 11032
mp 10951 2336 11033
intro 11034
gen 11035
mp 211 10948 11036
intro 11037
dne 11038
intro 11039
gen 11040
gen 11041
mp 1500 10946 11042
intro 11043
mp 102 2336 8228
mp 92 2336 3144
intro 2336
intro 11047
gen 11048
mp 1484 11046 11049
intro 11050
mp 1487 11045 11051
intro 11052
gen 11053
mp 1491 11044 11054
intro 11055
spec 228 0 6445
mp 1479 11057 2336
mp 112 11058 3030
intro 11059
gen 11060
mp 1481 11056 11061
intro 11062
mp 1210 2336 3112
intro 11064
dne 11065
mp 1120 2376 11066
mp 2372 11067 2403
intro 11068
spec 1472 1 2336
mp 1471 11070 2336
mp 1203 11069 11071
intro 11072
intro 11073
gen 11074
mp 1476 11063 11075
intro 11076
spec 1466 1 2336
spec 1465 51 11078
mp 1471 11079 2336
mp 97 11080 7934
intro 11081
gen 11082
mp 1473 11077 11083
intro 11084
imp 207 136
imp 1154 11086
spec 1347 5 2336
spec 11087 1 11088
mp 944 11089 2336
mp 207 11090 2336
mp 123 5649 11091
spec 1347 1 2336
spec 1346 5 11093
mp 298 11094 2336
mp 1340 11095 2336
mp 219 11092 11096
mp 119 2336 11097
intro 11098
subst 119 0 5 8222 2336
intro 11100
= 48 17
imp 11102 89
all 11103
imp 11104 89
spec 1338 5 2336
subst 446 1 0 2336 2336
mp 11105 11106 11107
mp 781 11101 11108
subst 1205 1 5 11109 2402
mp 119 2336 11110
intro 11111
mp 207 11099 11112
intro 11113
dne 11114
mp 119 2336 11115
intro 11116
subst 768 0 1 3160 2336
intro 11118
spec 1338 1 2336
subst 298 5 0 2336 2336
mp 1337 11120 11121
mp 206 11119 11122
mp 119 2336 11123
intro 11124
mp 1340 11117 11125
intro 11126
dne 11127
intro 11128
intro 11129
gen 11130
gen 11131
mp 1467 11085 11132
intro 11133
spec 1453 1 2336
mp 1450 2336 2336
intro 11136
intro 11137
mp 1452 11135 11138
intro 11139
dne 11140
imp 453 3077
imp 1120 11142
spec 11143 1 2336
mp 1120 11144 2336
mp 409 11145 2336
mp 446 11146 3084
intro 11147
intro 11148
intro 11149
gen 11150
mp 1445 3110 11151
intro 11152
mp 1448 11141 11153
intro 11154
mp 1417 2336 2336
intro 11156
intro 11157
mp 1456 2336 11158
intro 11159
dne 11160
mp 1417 11155 11161
intro 11162
mp 1456 2336 2461
intro 11164
dne 11165
mp 298 11163 11166
intro 11167
mp 1457 2336 2336
intro 11169
intro 11170
mp 1459 2336 11171
intro 11172
dne 11173
mp 1457 11168 11174
intro 11175
mp 1459 2336 3112
intro 11177
dne 11178
mp 1120 11176 11179
intro 11180
mp 1460 11181 2336
intro 11182
gen 11183
gen 11184
mp 1463 11134 11185
intro 11186
mp 1120 2336 11066
spec 1225 1 2336
spec 1224 5 11189
mp 298 11190 2336
mp 1120 11191 2336
mp 409 11192 2336
mp 1405 11193 2336
intro 11194
intro 11195
intro 11196
gen 11197
mp 1445 11188 11198
intro 11199
intro 11200
mp 1449 2336 11201
mp 1120 3038 2336
mp 1212 11203 2336
spec 1429 1 2336
mp 1120 11205 2336
mp 409 11206 2336
mp 298 11207 2336
intro 11208
mp 409 11209 3107
intro 11210
mp 1120 11211 3115
intro 11212
mp 1351 11213 3123
intro 11214
mp 298 11215 3128
intro 11216
mp 1354 11217 2336
mp 89 2336 11218
intro 11219
gen 11220
mp 1356 11204 11221
intro 11222
dne 11223
intro 11224
dne 11225
intro 11226
mp 1445 2336 2336
intro 11228
intro 11229
mp 1447 2336 11230
intro 11231
dne 11232
mp 1445 11227 11233
intro 11234
mp 1447 2336 3112
intro 11236
dne 11237
mp 1120 11235 11238
intro 11239
mp 1448 11240 2336
intro 11241
mp 1450 11202 11242
intro 11243
gen 11244
mp 1454 11187 11245
intro 11246
mp 1427 2336 7630
spec 1224 17 11189
mp 446 11249 2336
mp 1120 11250 2336
mp 453 11251 2336
all 11143
= 695 1361
imp 11254 89
all 11255
imp 11256 89
= 592 369
imp 11258 89
all 11259
imp 11260 89
imp 398 89
imp 409 11262
imp 1120 11263
all 11264
imp 7672 89
imp 11265 11266
imp 11261 11267
imp 1120 11268
imp 7669 11269
spec 1422 17 2336
spec 11270 5 11271
mp 1861 11272 2336
mp 1221 11273 2336
mp 11257 11274 2336
mp 11253 11275 2336
mp 1867 11252 11276
intro 11277
intro 11278
intro 11279
gen 11280
mp 1430 11248 11281
intro 11282
mp 1433 7617 11283
intro 11284
intro 11285
intro 11286
intro 11287
intro 11288
gen 11289
gen 11290
mp 1442 11247 11291
intro 11292
imp 1120 259
imp 1957 11294
spec 4401 845 4402
spec 11295 1 11296
mp 1957 11297 2396
mp 1120 11298 2336
mp 259 10947 11299
imp 219 3077
imp 1120 11301
all 11302
= 592 1243
imp 11304 89
all 11305
imp 11306 89
imp 219 11262
imp 1120 11308
all 11309
imp 11310 11266
imp 11307 11311
imp 7669 11312
spec 1409 17 2336
spec 11313 1 11314
mp 1861 11315 2336
subst 11261 5 208 2336 2336
mp 1374 11316 11317
imp 786 11262
imp 1120 11319
spec 11320 1 2336
mp 1120 11321 2336
subst 1501 17 6 2336 6479
spec 190 1 2336
spec 189 5 11324
mp 219 11325 2336
subst 201 6 17 11323 11326
mp 453 11322 11327
intro 11328
intro 11329
gen 11330
mp 11303 11318 11331
mp 1867 2336 11332
intro 11333
gen 11334
mp 211 11300 11335
intro 11336
dne 11337
intro 11338
intro 11339
intro 11340
intro 11341
gen 11342
gen 11343
mp 1423 11293 11344
intro 11345
= 1249 142
imp 11347 89
all 11348
imp 11349 89
imp 11307 89
imp 11350 11351
imp 11352 89
imp 11353 123
all 11354
imp 11355 1170
imp 1120 11356
all 11357
imp 11358 89
imp 1221 11359
imp 11360 89
imp 1405 11361
imp 11361 1405
imp 11363 89
imp 11362 11364
spec 1394 5 2336
mp 11363 2336 2336
intro 11367
intro 11368
mp 11365 11366 11369
intro 11370
dne 11371
imp 294 3077
imp 1120 11373
spec 11374 1 2336
mp 1120 11375 2336
imp 3022 89
imp 11377 294
spec 1162 5 2336
spec 11378 1 11379
imp 11353 89
all 11381
spec 1289 17 2336
= 592 142
imp 11384 89
all 11385
imp 11386 89
spec 196 127 2336
* 313 313
+ 11389 1
= 11390 142
imp 11391 89
all 11392
imp 11393 89
= 592 11389
imp 11395 89
all 11396
imp 11397 89
* 591 591
= 4899 11399
imp 11400 89
all 11401
imp 11402 89
+ 11399 1
= 11404 5
imp 11405 89
all 11406
imp 11407 89
imp 11408 7039
imp 11403 11409
= 4922 17
imp 11411 89
all 11412
imp 11413 89
= 4922 5
imp 11415 89
all 11416
imp 11417 89
imp 123 11418
imp 11414 11419
all 11420
* 183 183
spec 140 313 2336
spec 11421 11422 11423
spec 11410 127 11424
mp 11398 11425 2336
= 11390 369
imp 11427 89
all 11428
imp 11429 89
= 11404 1361
imp 11431 89
all 11432
imp 11433 89
= 1362 5
imp 11435 89
all 11436
imp 11437 89
imp 11438 11408
imp 11434 11439
* 593 593
+ 11441 1
= 11442 17
imp 11443 89
all 11444
imp 11445 89
= 11442 5
imp 11447 89
all 11448
imp 11449 89
imp 123 11450
imp 11446 11451
all 11452
* 1 1
spec 140 11422 2336
spec 11453 11454 11455
spec 11440 127 11456
= 11404 69
imp 11458 89
all 11459
imp 11460 89
imp 4396 11461
imp 5678 11462
= 4899 127
imp 11464 89
all 11465
imp 11466 89
* 593 17
+ 11468 1
= 11469 163
imp 11470 89
all 11471
imp 11472 89
imp 123 11473
imp 11467 11474
all 11475
= 4922 127
imp 11477 89
all 11478
imp 11479 89
* 4921 17
+ 11481 1
= 11482 163
imp 11483 89
all 11484
imp 11485 89
imp 123 11486
imp 11480 11487
all 11488
all 11489
spec 172 183 2336
spec 11490 1 11491
spec 11476 183 11492
spec 11463 1 11493
imp 136 4396
imp 1294 11495
= 4899 17
imp 11497 89
all 11498
imp 11499 89
imp 123 7039
imp 11500 11501
all 11502
spec 140 183 2336
spec 11503 5 11504
spec 11496 1 11505
mp 3018 11506 2336
= 1249 394
imp 11508 89
all 11509
imp 11510 89
= 4899 1243
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11511 11516
imp 11517 89
imp 11518 136
spec 11519 1 2336
mp 11353 11520 2336
mp 123 11507 11521
mp 3022 11494 11522
mp 3022 11523 11522
mp 11430 11457 11524
mp 11350 2336 2336
intro 11526
intro 11527
mp 11352 2336 11528
intro 11529
dne 11530
mp 11350 11525 11531
mp 11394 11426 11532
mp 11387 11388 11533
mp 89 2336 11534
intro 11535
gen 11536
mp 11382 11383 11537
intro 11538
dne 11539
intro 11540
mp 1160 11380 11541
mp 219 11376 11542
mp 446 11543 2336
intro 11544
intro 11545
intro 11546
gen 11547
mp 11358 7617 11548
intro 11549
mp 11361 11372 11550
intro 11551
intro 11552
intro 11553
gen 11554
gen 11555
mp 1410 11346 11556
intro 11557
imp 1377 89
all 11559
spec 1289 5 2336
imp 3022 1212
imp 1861 11562
imp 1154 11563
spec 1225 5 2336
spec 11564 17 11565
mp 2171 11566 2336
mp 1221 11567 2336
= 695 183
imp 11569 89
all 11570
imp 11571 89
imp 201 3022
imp 11572 11573
spec 5681 208 5682
spec 11574 17 11575
imp 136 3184
spec 190 5 2336
spec 11577 1 11578
imp 11353 136
spec 11580 1 2336
mp 1377 11581 2336
mp 123 11579 11582
mp 188 11576 11583
imp 11353 786
spec 1319 17 2336
mp 1861 2336 2336
intro 11587
intro 11588
mp 1866 2336 11589
intro 11590
dne 11591
mp 1861 11586 11592
spec 11585 1 11593
mp 1377 11594 2336
mp 453 11584 11595
mp 2046 11568 11596
mp 1867 11597 2336
mp 89 2336 11598
intro 11599
gen 11600
mp 11560 11561 11601
intro 11602
dne 11603
intro 11604
intro 11605
intro 11606
gen 11607
mp 1386 11188 11608
intro 11609
intro 11610
mp 1390 2336 11611
imp 11518 123
all 11613
imp 11614 3077
imp 1120 11615
spec 11616 1 2336
spec 1343 1 2336
spec 1342 17 11618
= 64 17
spec 444 5 2336
subst 7218 59 17 2336 7706
mp 11620 11621 11622
intro 11623
mp 446 11619 11624
spec 11295 17 11296
mp 1957 11626 2396
mp 1861 11627 2336
mp 523 6476 11628
mp 5111 11629 6480
intro 11630
mp 1760 11625 11631
mp 206 11632 3052
intro 11633
mp 3044 3049 11634
mp 259 3042 11635
imp 3022 769
spec 204 5 2336
spec 11637 17 11638
mp 2046 11639 2336
subst 1424 51 1 2403 2624
subst 7700 59 5 11641 7705
subst 768 59 17 2336 11642
mp 1714 11640 11643
intro 11644
mp 1203 11645 3059
intro 11646
mp 2373 11636 11647
mp 1120 11617 11648
= 1362 142
imp 11650 89
all 11651
imp 11652 89
* 127 127
+ 11654 1
= 11655 394
imp 11656 89
all 11657
imp 11658 89
imp 11659 11519
= 1362 542
imp 11661 89
all 11662
imp 11663 89
= 1249 542
imp 11665 89
all 11666
imp 11667 89
= 4922 1243
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11668 11673
imp 11674 89
imp 11675 123
imp 11664 11676
all 11677
spec 1381 127 2336
spec 11678 5 11679
spec 11660 1 11680
all 789
imp 11682 89
= 1362 378
imp 11684 89
all 11685
imp 11686 89
= 11655 751
imp 11688 89
all 11689
imp 11690 89
= 9029 5
imp 11692 89
all 11693
imp 11694 89
= 11655 5
imp 11696 89
all 11697
imp 11698 89
imp 11695 11699
imp 11691 11700
* 142 142
+ 11702 1
= 11703 17
imp 11704 89
all 11705
imp 11706 89
= 11703 5
imp 11708 89
all 11709
imp 11710 89
imp 123 11711
imp 11707 11712
all 11713
spec 140 369 2336
spec 11714 69 11715
spec 11701 127 11716
= 128 142
imp 11718 89
all 11719
imp 11720 89
= 11655 761
imp 11722 89
all 11723
imp 11724 89
imp 136 11725
imp 11721 11726
= 143 394
imp 11728 89
all 11729
imp 11730 89
= 162 1586
imp 11732 89
all 11733
imp 11734 89
imp 123 11735
imp 11731 11736
all 11737
= 5889 127
imp 11739 89
all 11740
imp 11741 89
= 8934 163
imp 11743 89
all 11744
imp 11745 89
imp 123 11746
imp 11742 11747
all 11748
all 11749
spec 172 5 2336
spec 11750 17 11751
spec 11738 5 11752
spec 11727 5 11753
imp 132 89
imp 665 89
imp 11756 393
spec 221 17 2336
spec 11757 5 11758
mp 11755 11759 2336
mp 405 11754 11760
mp 8473 11761 8495
mp 11687 11717 11762
= 69 127
imp 9074 11695
spec 125 69 2336
spec 11765 127 11766
mp 11764 11767 2336
mp 11683 11763 11768
mp 11653 11681 11769
mp 11353 11770 2336
intro 11771
gen 11772
mp 11355 11649 11773
mp 446 11774 11624
mp 89 2336 11775
intro 11776
all 11580
spec 11616 5 2336
mp 1221 11779 2336
= 11655 142
imp 11781 89
all 11782
imp 11783 89
= 11703 394
imp 11785 89
all 11786
imp 11787 89
imp 11518 665
imp 11788 11789
spec 11678 17 11679
spec 11790 1 11791
= 11655 378
imp 11793 89
all 11794
imp 11795 89
= 11703 751
imp 11797 89
all 11798
imp 11799 89
imp 11695 11711
imp 11800 11801
* 394 394
+ 11803 1
= 11804 17
imp 11805 89
all 11806
imp 11807 89
= 11804 5
imp 11809 89
all 11810
imp 11811 89
imp 123 11812
imp 11808 11813
all 11814
spec 140 1361 2336
spec 11815 69 11816
spec 11802 127 11817
= 11703 761
imp 11819 89
all 11820
imp 11821 89
imp 665 11822
imp 5888 11823
= 8934 1586
imp 11825 89
all 11826
imp 11827 89
imp 123 11828
imp 5904 11829
all 11830
= 10596 163
imp 11832 89
all 11833
imp 11834 89
imp 123 11835
imp 5918 11836
all 11837
all 11838
spec 172 17 2336
spec 11839 17 11840
spec 11831 17 11841
spec 11824 5 11842
mp 5884 11843 5933
mp 132 11844 2336
mp 11796 11818 11845
mp 11683 11846 11768
mp 11784 11792 11847
mp 11353 11848 2336
intro 11849
gen 11850
mp 11778 11780 11851
mp 2171 11852 2336
mp 89 2336 11853
intro 11854
mp 215 11777 11855
intro 11856
dne 11857
mp 89 2336 11858
intro 11859
gen 11860
mp 297 2336 11861
intro 11862
dne 11863
intro 11864
mp 409 11865 3107
intro 11866
mp 1120 11867 3115
intro 11868
mp 1351 11869 3123
intro 11870
mp 298 11871 3128
intro 11872
mp 1354 11873 2336
mp 89 2336 11874
intro 11875
gen 11876
mp 1356 11204 11877
intro 11878
dne 11879
intro 11880
dne 11881
intro 11882
mp 1386 2336 2336
intro 11884
intro 11885
mp 1388 2336 11886
intro 11887
dne 11888
mp 1386 11883 11889
intro 11890
mp 1388 2336 3112
intro 11892
dne 11893
mp 1120 11891 11894
intro 11895
mp 1389 11896 2336
intro 11897
mp 1391 11612 11898
intro 11899
gen 11900
mp 1395 11558 11901
intro 11902
spec 1162 1 2336
spec 1161 5 11904
= 695 127
imp 11906 89
all 11907
imp 11908 89
spec 196 17 2336
+ 1243 1
= 11911 127
imp 11912 89
all 11913
imp 11914 89
= 592 11422
imp 11916 89
all 11917
imp 11918 89
+ 11422 1
= 11920 5
imp 11921 89
all 11922
imp 11923 89
imp 11924 4396
imp 11919 11925
* 208 208
spec 11503 11927 11504
spec 11926 17 11928
mp 1374 2336 2336
intro 11930
intro 11931
mp 1376 2336 11932
intro 11933
dne 11934
mp 1374 11929 11935
= 11911 1361
imp 11937 89
all 11938
imp 11939 89
= 11920 11654
imp 11941 89
all 11942
imp 11943 89
imp 11699 11924
imp 11944 11945
= 11390 17
imp 11947 89
all 11948
imp 11949 89
= 11390 5
imp 11951 89
all 11952
imp 11953 89
imp 123 11954
imp 11950 11955
all 11956
spec 140 11927 2336
spec 11957 369 11958
spec 11946 17 11959
= 11920 163
imp 11961 89
all 11962
imp 11963 89
imp 201 11964
imp 2046 11965
* 313 17
+ 11967 1
= 11968 761
imp 11969 89
all 11970
imp 11971 89
imp 123 11972
imp 4562 11973
all 11974
* 591 17
+ 11976 1
= 11977 163
imp 11978 89
all 11979
imp 11980 89
imp 123 11981
imp 1294 11982
all 11983
all 11984
spec 172 208 2336
spec 11985 5 11986
spec 11975 208 11987
spec 11966 5 11988
mp 409 11989 2336
mp 409 11990 2336
mp 11940 11960 11991
mp 1366 11992 2336
mp 11915 11936 11993
mp 11909 11910 11994
intro 11995
mp 1349 11905 11996
intro 11997
intro 11998
gen 11999
gen 12000
gen 12001
mp 1382 11903 12002
intro 12003
spec 1332 1 2336
mp 1120 12005 2336
mp 1212 12006 2336
imp 453 89
imp 1120 12008
imp 12009 89
imp 12010 89
imp 446 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
spec 12014 1 2336
spec 1342 5 11618
mp 298 12018 2336
= 0 5
spec 4106 5 4107
spec 11295 5 11296
mp 1957 12022 2396
mp 1221 12023 2336
mp 255 12021 12024
mp 12020 12025 8222
intro 12026
mp 1340 12019 12027
mp 206 12028 3052
intro 12029
mp 3044 3049 12030
mp 259 3042 12031
mp 2373 12032 3061
mp 1120 2336 12033
spec 225 1 2336
spec 224 5 12035
mp 1340 11095 12027
mp 219 12036 12037
mp 1321 12038 2336
mp 409 12034 12039
intro 12040
mp 1351 2417 12041
intro 12042
mp 1354 12017 12043
intro 12044
intro 12045
mp 1321 2336 2336
intro 12047
intro 12048
mp 1323 2336 12049
intro 12050
dne 12051
mp 1321 12046 12052
intro 12053
mp 1204 2336 2336
intro 12055
intro 12056
mp 1323 2336 12057
intro 12058
dne 12059
mp 1204 12054 12060
intro 12061
mp 1324 2336 2336
intro 12063
intro 12064
mp 1326 2336 12065
intro 12066
dne 12067
mp 1324 12062 12068
intro 12069
mp 1326 2336 2461
intro 12071
dne 12072
mp 298 12070 12073
intro 12074
mp 1327 12075 2336
mp 12016 2336 12076
intro 12077
gen 12078
mp 1329 12007 12079
intro 12080
dne 12081
intro 12082
intro 12083
gen 12084
mp 1360 12004 12085
intro 12086
all 829
imp 12088 89
= 128 163
imp 12090 89
all 12091
imp 12092 89
= 143 161
imp 12094 89
all 12095
imp 12096 89
= 162 5
imp 12098 89
all 12099
imp 12100 89
imp 12101 665
imp 12097 12102
imp 123 5893
imp 10500 12104
all 12105
spec 140 17 2336
spec 12106 70 12107
spec 12103 5 12108
= 143 761
imp 12110 89
all 12111
imp 12112 89
imp 259 12113
spec 289 17 2336
spec 12114 1 12115
mp 259 12116 3055
mp 12093 12109 12117
imp 9546 12101
spec 125 70 2336
spec 12119 5 12120
mp 839 12121 2336
mp 12089 12118 12122
intro 12123
= 163 268
subst 12125 1 0 2336 7906
subst 9546 4850 0 8902 12126
subst 768 70 0 12127 9559
mp 781 2336 12128
intro 12129
mp 207 12124 12130
mp 132 2336 12131
intro 12132
gen 12133
mp 943 2336 12134
intro 12135
dne 12136
intro 12137
intro 12138
gen 12139
gen 12140
mp 1348 12087 12141
intro 12142
mp 206 2336 11122
intro 12144
intro 12145
intro 12146
gen 12147
gen 12148
mp 1344 12143 12149
intro 12150
= 1 2063
refl 48
law 12153
subst 12152 48 5 2336 12154
subst 768 48 0 5568 12155
mp 781 2336 12156
intro 12157
gen 12158
mp 1336 2336 12159
intro 12160
dne 12161
intro 12162
gen 12163
mp 1339 12151 12164
intro 12165
imp 1399 89
imp 12167 89
imp 1204 12168
imp 12169 89
imp 12170 89
imp 446 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
spec 12174 1 2336
mp 1321 12055 2336
intro 12178
mp 1324 2417 12179
intro 12180
mp 1327 12177 12181
intro 12182
mp 12176 2336 12183
intro 12184
dne 12185
intro 12186
intro 12187
gen 12188
mp 1208 3110 12189
intro 12190
mp 1211 2336 12191
intro 12192
dne 12193
intro 12194
intro 12195
gen 12196
mp 1333 12166 12197
intro 12198
imp 1377 453
imp 1861 12200
spec 1316 5 2336
spec 12201 1 12202
mp 1221 12203 2336
mp 1268 12204 2336
intro 12205
gen 12206
intro 12207
gen 12208
mp 1320 12199 12209
intro 12210
= 1362 17
imp 12212 89
all 12213
imp 12214 89
= 184 1361
imp 12216 89
all 12217
imp 12218 89
= 695 11654
imp 12220 89
all 12221
imp 12222 89
imp 11699 3022
imp 12223 12224
spec 5681 369 5682
spec 12225 5 12226
spec 1312 5 2336
mp 1221 12228 2336
mp 12219 12227 12229
= 1362 369
imp 12231 89
all 12232
imp 12233 89
= 11655 1361
imp 12235 89
all 12236
imp 12237 89
imp 11438 11699
imp 12238 12239
spec 11714 11454 11715
spec 12240 5 12241
= 11655 69
imp 12243 89
all 12244
imp 12245 89
imp 136 12246
imp 132 12247
spec 11750 1 11751
spec 170 5 12249
spec 12248 1 12250
mp 123 12251 2336
mp 123 12252 2336
mp 12234 12242 12253
mp 1261 2336 2336
intro 12255
intro 12256
mp 1267 2336 12257
intro 12258
dne 12259
mp 1261 12254 12260
mp 12215 12230 12261
mp 5760 5761 12262
intro 12263
mp 215 5798 12264
intro 12265
intro 12266
gen 12267
gen 12268
mp 1317 12211 12269
intro 12270
s 2586
+ 12272 1
= 12273 369
imp 12274 89
all 12275
imp 12276 89
= 7 12272
imp 12278 89
all 12279
imp 12280 89
s 2588
= 184 12282
imp 12283 89
all 12284
imp 12285 89
+ 12282 1
= 12287 5
imp 12288 89
all 12289
imp 12290 89
imp 12291 201
imp 12286 12292
s 55
spec 3025 12294 3026
spec 12293 11454 12295
= 208 12294
= 6 1
imp 12298 201
spec 125 208 2336
spec 12299 12294 12300
= 1 12272
= 12272 1
spec 15 1 2336
spec 14 51 12304
= 1 3754
= 3754 1
s 3276
= 3762 208
add0 1
law 12310
refl 12308
law 12312
subst 12309 3276 1 12311 12313
addS 1 0
law 12315
subst 12307 12308 208 12314 12316
refl 3333
law 12318
subst 12306 3333 208 12317 12319
= 12272 208
refl 12294
law 12322
subst 12321 55 1 2712 12323
subst 12303 208 3333 12320 12324
subst 12303 3333 246 12305 12325
subst 12302 12294 246 12326 12323
subst 12298 3333 246 12305 12320
subst 12298 246 12294 12327 12328
mp 12297 12301 12329
mp 12281 12296 12330
= 12287 1361
imp 12332 89
all 12333
imp 12334 89
imp 11438 12291
imp 12335 12336
* 51 127
s 12338
+ 12339 1
= 12340 17
imp 12341 89
all 12342
imp 12343 89
= 12340 5
imp 12345 89
all 12346
imp 12347 89
imp 123 12348
imp 12344 12349
all 12350
spec 140 12294 2336
spec 12351 11454 12352
spec 12337 11454 12353
= 12287 69
imp 12355 89
all 12356
imp 12357 89
imp 123 12358
imp 255 12359
imp 1221 12360
= 12287 163
imp 12362 89
all 12363
imp 12364 89
imp 123 12365
imp 255 12366
imp 1861 12367
all 12368
all 12369
spec 1306 51 2336
spec 12370 1 12371
spec 12369 1 12372
spec 12361 1 12373
mp 1120 12374 2336
mp 259 12375 11299
spec 107 1 2336
mp 107 12376 12377
mp 12277 12354 12378
= 11454 11454
= 369 1
imp 12381 11438
spec 125 11454 2336
spec 12382 11454 12383
refl 11454
law 12385
mp 12380 12384 12386
mp 1253 12379 12387
mp 12277 12331 12388
intro 12389
gen 12390
mp 1313 12271 12391
intro 12392
= 1296 11976
imp 12394 89
all 12395
imp 12396 89
s 8258
+ 12398 1
* 593 127
= 12399 12400
imp 12401 89
all 12402
imp 12403 89
+ 12400 1
= 12405 5
imp 12406 89
all 12407
imp 12408 89
= 12399 5
imp 12410 89
all 12411
imp 12412 89
imp 12409 12413
imp 12404 12414
* 542 142
s 12416
+ 12417 1
= 12418 17
imp 12419 89
all 12420
imp 12421 89
= 12418 5
imp 12423 89
all 12424
imp 12425 89
imp 123 12426
imp 12422 12427
all 12428
s 163
spec 140 12430 2336
spec 12429 10969 12431
spec 12415 70 12432
+ 161 51
+ 12434 1
= 12435 11976
imp 12436 89
all 12437
imp 12438 89
= 1296 12434
imp 12440 89
all 12441
imp 12442 89
+ 8258 51
= 12399 12444
imp 12445 89
all 12446
imp 12447 89
+ 12444 1
= 12449 5
imp 12450 89
all 12451
imp 12452 89
imp 12453 12413
imp 12448 12454
+ 163 51
spec 12429 12456 12431
spec 12455 10969 12457
= 12430 12456
= 1295 1
imp 12460 12413
spec 125 12430 2336
spec 12461 12456 12462
+ 51 6497
= 1 12434
= 12434 1
+ 6497 51
+ 945 1
+ 1 945
= 12468 12469
spec 15 6497 2336
spec 12470 51 12471
= 12434 3333
refl 12456
law 12474
subst 12473 163 6497 6502 12475
subst 12466 12467 12464 12472 12476
subst 12465 12456 12464 12477 12475
+ 945 51
= 1 12479
= 12479 1
+ 6497 0
s 12482
+ 945 0
s 12484
= 12485 208
add0 6497
law 12487
refl 12483
law 12489
subst 12486 12482 6497 12488 12490
addS 6497 0
law 12492
subst 12481 12483 7341 12491 12493
refl 12467
law 12495
subst 12480 12467 7341 12494 12496
= 1295 208
refl 12430
law 12499
subst 12498 163 6497 6502 12500
subst 12460 7341 12467 12497 12501
subst 12460 12467 12464 12472 12502
subst 12460 12464 12456 12478 12503
mp 12459 12463 12504
mp 12443 12458 12505
+ 161 17
+ 12507 1
= 12508 11976
imp 12509 89
all 12510
imp 12511 89
= 12435 12507
imp 12513 89
all 12514
imp 12515 89
+ 8258 127
= 12449 12517
imp 12518 89
all 12519
imp 12520 89
+ 12517 1
= 12522 5
imp 12523 89
all 12524
imp 12525 89
imp 12526 12453
imp 12521 12527
+ 12416 51
+ 12529 1
= 12530 17
imp 12531 89
all 12532
imp 12533 89
= 12530 5
imp 12535 89
all 12536
imp 12537 89
imp 123 12538
imp 12534 12539
all 12540
+ 163 5
spec 140 12456 2336
spec 12541 12542 12543
spec 12528 10969 12544
= 162 161
imp 12546 89
all 12547
imp 12548 89
+ 8258 1
= 12550 8258
imp 12551 89
all 12552
imp 12553 89
+ 8258 5
= 12449 12555
imp 12556 89
all 12557
imp 12558 89
imp 259 12559
imp 12554 12560
+ 12416 1
= 12562 12416
imp 12563 89
all 12564
imp 12565 89
+ 12416 17
+ 12567 1
+ 12416 5
= 12568 12569
imp 12570 89
all 12571
imp 12572 89
imp 123 12573
imp 12566 12574
all 12575
* 549 394
+ 12577 1
= 12578 127
imp 12579 89
all 12580
imp 12581 89
+ 12577 17
+ 12583 1
= 12584 150
imp 12585 89
all 12586
imp 12587 89
imp 123 12588
imp 12582 12589
all 12590
all 12591
spec 159 163 2336
spec 12592 163 12593
spec 12576 51 12594
spec 12561 5 12595
spec 107 163 2336
mp 12549 12596 12597
mp 255 12598 2336
mp 12516 12545 12599
= 12542 10969
= 12507 1
imp 12602 12526
spec 125 12542 2336
spec 12603 10969 12604
+ 5 6497
= 1 11976
= 11976 1
+ 51 127
* 12609 5
+ 51 142
* 12611 17
= 12612 1
+ 2586 163
+ 2588 161
= 12615 1
+ 5 163
+ 17 161
= 12618 25
refl 12617
law 12620
subst 12619 163 6497 6502 12621
+ 1 161
= 12615 12623
refl 12614
law 12625
subst 12624 2586 5 2594 12626
subst 12616 12617 12606 12622 12627
* 12611 1
+ 55 1620
= 12629 12630
spec 2541 127 2542
spec 12631 5 12632
subst 12613 12614 12606 12628 12633
= 11976 2606
= 591 1
+ 127 51
spec 6244 51 6245
+ 142 51
= 1 12639
= 12639 1
s 5575
s 6147
= 12643 208
refl 12642
law 12645
subst 12644 5575 127 5577 12646
addS 127 0
law 12648
subst 12641 12642 313 12647 12649
refl 12637
law 12651
subst 12640 12637 313 12650 12652
subst 12636 12637 12609 12638 12653
refl 10969
law 12655
subst 12635 313 12609 12654 12656
subst 12608 12610 12606 12634 12657
subst 12607 10969 12606 12658 12656
+ 6497 5
spec 12470 5 12471
= 12507 42
refl 12542
law 12663
subst 12662 163 6497 6502 12664
subst 12602 12660 12606 12661 12665
subst 12602 12606 10969 12659 12666
mp 12601 12605 12667
mp 12512 12600 12668
mp 12439 12506 12669
mp 12397 12433 12670
= 4899 142
imp 12672 89
all 12673
imp 12674 89
= 12405 761
imp 12676 89
all 12677
imp 12678 89
imp 136 12679
imp 12675 12680
= 4922 394
imp 12682 89
all 12683
imp 12684 89
= 11482 1586
imp 12686 89
all 12687
imp 12688 89
imp 123 12689
imp 12685 12690
all 12691
= 6930 127
imp 12693 89
all 12694
imp 12695 89
* 6929 17
+ 12697 1
= 12698 163
imp 12699 89
all 12700
imp 12701 89
imp 123 12702
imp 12696 12703
all 12704
all 12705
spec 172 313 2336
spec 12706 17 12707
spec 12692 5 12708
spec 12681 1 12709
mp 1294 12710 2336
mp 123 12711 2336
mp 11981 12671 12712
intro 12713
intro 12714
intro 12715
gen 12716
gen 12717
gen 12718
gen 12719
mp 1307 12393 12720
intro 12721
= 1249 183
imp 12723 89
all 12724
imp 12725 89
+ 6610 1
= 12727 1243
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 12726 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
imp 1289 12737
all 12738
= 1249 0
imp 12740 89
all 12741
imp 12742 89
= 246 1243
imp 12744 89
all 12745
imp 12746 89
imp 12747 89
imp 12743 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
ind 1289
spec 12751 0 2336
mp 1240 12755 2336
intro 12756
mp 12753 12754 12757
= 1249 591
imp 12759 89
all 12760
imp 12761 89
+ 7164 1
= 12763 1243
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 12762 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 1377 12773
spec 1285 5 2336
spec 12774 1 12775
mp 1268 12776 2336
mp 1283 2336 12777
intro 12778
gen 12779
mp 1288 2336 12780
intro 12781
dne 12782
intro 12783
gen 12784
mp 12739 12758 12785
mp 1290 12722 12786
intro 12787
= 11911 183
imp 12789 89
all 12790
imp 12791 89
s 6
* 12793 12793
= 12727 12794
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 12792 12799
imp 12800 89
spec 1281 208 2336
* 6610 6610
= 7 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 11924 12808
imp 12809 89
= 8 11422
imp 12811 89
all 12812
imp 12813 89
= 1243 1
imp 12814 12815
imp 11924 12816
spec 229 11927 2336
spec 12817 6 12818
= 1273 5
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
= 8 313
imp 12825 89
all 12826
imp 12827 89
imp 12824 12828
spec 1162 6 2336
spec 12829 11927 12830
mp 12732 12831 2336
mp 12792 12819 12832
mp 1265 2336 2336
intro 12834
intro 12835
mp 1267 2336 12836
intro 12837
dne 12838
mp 1265 12833 12839
spec 1256 208 2336
subst 12810 11927 6 12840 12841
mp 12801 12802 12842
intro 12843
mp 1283 2336 12844
intro 12845
spec 1281 1 2336
imp 136 11438
imp 1366 12848
= 11655 17
imp 12850 89
all 12851
imp 12852 89
imp 123 11699
imp 12853 12854
all 12855
spec 140 11454 2336
spec 12856 5 12857
spec 12849 6 12858
mp 1261 12859 12260
mp 5815 12860 5832
mp 12726 2336 12861
mp 12731 12862 2336
intro 12863
mp 12734 12847 12864
intro 12865
mp 1283 2336 12866
intro 12867
mp 12732 12846 12868
intro 12869
dne 12870
intro 12871
gen 12872
gen 12873
mp 1286 12788 12874
intro 12875
spec 107 11454 2336
mp 1253 2336 12877
spec 1247 1 2336
mp 1247 12878 12879
intro 12880
gen 12881
mp 1257 12876 12882
intro 12883
s 11454
+ 12885 1974
= 12886 11927
spec 1245 1974 2336
+ 1241 2580
= 12889 1
+ 1 11454
+ 1 12891
+ 51 12892
= 1 1243
* 246 246
* 2537 2537
= 12896 1
+ 246 12891
spec 2763 1 2764
spec 2762 12891 12899
* 1 246
+ 3302 12901
* 5 2537
+ 3713 12903
= 12904 1
+ 246 12901
+ 2537 12903
= 12907 2760
= 12903 1
+ 52 11454
+ 2616 369
+ 1 369
= 12911 12912
spec 53 1 2336
refl 12910
law 12915
subst 12913 52 1 12914 12916
* 5 246
+ 2616 59
= 12918 12919
spec 74 1 2336
spec 73 51 12921
spec 12920 1 12922
subst 12909 12910 12891 12917 12923
refl 12906
law 12925
subst 12908 12901 12891 12924 12926
+ 1 12903
= 12904 12928
= 3713 1
= 3722 1
+ 51 55
= 3725 246
refl 12932
law 12934
subst 12933 55 1 2712 12935
= 3722 2716
refl 3303
law 12938
subst 12937 1233 51 2524 12939
subst 12931 12932 246 12936 12940
spec 3304 1 3305
subst 12930 3303 246 12941 12942
refl 12902
law 12944
subst 12929 3302 246 12943 12945
subst 12905 12906 12898 12927 12946
spec 2541 1 2542
spec 2540 246 12948
subst 12897 12902 12898 12947 12949
subst 12897 12898 12893 12900 12950
* 246 208
* 2537 6
= 12953 2538
refl 12952
law 12955
subst 12954 208 246 12328 12956
* 1 6
= 1243 12958
refl 11927
law 12960
subst 12959 208 246 12328 12961
subst 12815 12952 12895 12957 12962
subst 12815 12895 12893 12951 12963
subst 12894 11927 12893 12964 12961
+ 51 11454
+ 12966 1974
+ 51 369
+ 12968 2580
= 12969 1
+ 11454 1974
+ 51 12971
+ 369 2580
+ 51 12973
= 12974 246
= 12973 1
+ 11454 1
+ 1 12977
+ 369 5
+ 5 12979
= 12980 8
= 1249 12912
spec 15 11454 2336
spec 12982 1 12983
refl 12978
law 12985
subst 12981 12977 12891 12984 12986
+ 369 8
+ 5 1249
= 12988 12989
+ 1361 8
+ 5 1362
= 12991 12992
all 12993
spec 34 11454 2336
spec 12994 1 12995
spec 12990 1 12996
subst 12976 12978 12892 12987 12997
refl 12972
law 12999
subst 12975 12971 12892 12998 13000
+ 12968 1
+ 51 1249
= 13002 13003
spec 2763 11454 2764
spec 13004 1974 13005
subst 12970 12972 12893 13001 13006
+ 1 2580
= 12889 13008
= 1241 1
+ 11454 51
spec 12982 51 12983
+ 369 51
= 1 13013
= 13013 1
+ 11454 0
s 13016
+ 369 0
s 13018
= 13019 208
add0 11454
law 13021
refl 13017
law 13023
subst 13020 13016 11454 13022 13024
addS 11454 0
law 13026
subst 13015 13017 12885 13025 13027
refl 13011
law 13029
subst 13014 13011 12885 13028 13030
subst 13010 13011 12966 13012 13031
refl 12886
law 13033
subst 13009 12885 12966 13032 13034
subst 12890 12967 12893 13007 13035
subst 12890 12893 11927 12965 13036
mp 12887 12888 13037
intro 13038
gen 13039
mp 1248 12884 13040
intro 13041
+ 1227 0
= 13043 0
spec 1230 0 2336
= 13043 1
= 13043 3276
mul0 0
law 13048
refl 13043
law 13050
subst 13047 1227 0 13049 13051
subst 13046 4853 0 4855 13052
mp 13044 13045 13053
intro 13054
mp 1232 2336 13055
= 2501 1233
spec 1235 0 2336
= 2501 1
= 1 1233
refl 1233
law 13061
subst 13060 1233 51 2524 13062
subst 13059 51 1233 13063 2505
mp 13057 13058 13064
intro 13065
mp 1237 13056 13066
intro 13067
mp 1240 13042 13068
intro 13069
= 17 51
imp 13071 89
imp 769 1212
imp 13072 13073
imp 1154 13074
spec 1216 5 2336
spec 13075 1 13076
mp 944 13077 2336
mp 1221 7616 2336
mp 7615 13079 7624
intro 13080
mp 1202 13078 13081
spec 11637 1 11638
mp 201 13083 2336
mp 202 13082 13084
intro 13085
intro 13086
intro 13087
gen 13088
gen 13089
mp 1226 13070 13090
intro 13091
mp 1202 7614 2336
mp 119 2336 13093
intro 13094
intro 13095
intro 13096
intro 13097
gen 13098
gen 13099
mp 1217 13092 13100
intro 13101
imp 1169 89
= 1 1175
imp 13104 89
spec 2943 1 2944
spec 2942 17 13106
= 3671 1
spec 1113 6 2336
= 3601 5
imp 13110 89
all 13111
imp 13112 89
= 8 1187
imp 13114 89
all 13115
imp 13116 89
spec 228 3645 6445
spec 281 3645 6447
mp 1192 13119 2336
mp 13117 13118 13120
= 1175 1
imp 13122 89
= 3607 5
imp 13124 89
all 13125
imp 13126 89
imp 3403 89
imp 13128 3627
imp 3623 13129
spec 225 1175 2336
spec 13130 1 13131
spec 1161 1175 11904
mp 13103 13133 2336
mp 13127 13132 13134
subst 3402 1175 1 2336 3532
mp 13104 2336 13136
intro 13137
mp 13123 13135 13138
mp 13113 13121 13139
subst 1205 1 3645 13140 2402
= 1 1187
subst 13142 3645 3680 3851 3848
subst 3682 3680 3645 13143 3787
subst 3682 3645 1 13141 13144
mp 13108 13109 13145
intro 13146
mp 1115 13107 13147
mp 446 13148 2336
mp 2938 2336 13149
intro 13150
mp 1170 2336 13151
intro 13152
subst 1205 1 1175 2336 2402
subst 3077 1175 1 13154 2336
mp 1170 2336 13155
intro 13156
mp 13105 13153 13157
intro 13158
dne 13159
mp 1170 2336 13160
intro 13161
= 7 3612
imp 13163 89
all 13164
imp 13165 89
imp 13166 3077
imp 1120 13167
spec 13168 1 2336
mp 1120 13169 2336
mp 1169 13170 2336
mp 1170 2336 13171
intro 13172
mp 13103 13162 13173
intro 13174
dne 13175
intro 13176
intro 13177
gen 13178
intro 13179
intro 13180
intro 13181
gen 13182
gen 13183
mp 1200 13102 13184
intro 13185
mp 201 2336 3918
intro 13187
dne 13188
intro 13189
gen 13190
gen 13191
mp 1163 13186 13192
intro 13193
= 8403 17
spec 10461 59 2336
* 394 69
= 13197 1
* 4904 5
= 13199 1
= 13199 64
refl 8159
law 13202
subst 13201 761 127 2336 13203
subst 13200 268 17 2336 13204
= 1 13199
* 394 70
= 8114 13207
* 2112 1
* 542 59
= 13209 13210
all 13211
spec 86 142 2336
spec 13212 5 13213
spec 13208 1 13214
subst 13206 8159 8403 13215 13203
subst 13198 8159 17 13205 13216
mp 13195 13196 13217
intro 13218
mp 10463 2336 13219
intro 13220
gen 13221
mp 271 2336 13222
intro 13223
dne 13224
mp 7710 2336 13225
intro 13226
gen 13227
mp 271 2336 13228
intro 13229
dne 13230
intro 13231
intro 13232
gen 13233
gen 13234
gen 13235
mp 1159 13194 13236
intro 13237
mp 1135 2336 3914
mp 1115 2336 2336
= 184 845
imp 13241 89
all 13242
imp 13243 89
imp 1120 201
imp 13244 13245
spec 3025 845 3026
spec 13246 1 13247
mp 1139 13248 2336
mp 1120 13249 2336
mp 195 3008 13250
intro 13251
dne 13252
intro 13253
intro 13254
gen 13255
mp 1142 13240 13256
intro 13257
mp 1145 13239 13258
intro 13259
intro 13260
gen 13261
mp 1150 13238 13262
intro 13263
= 8 845
imp 13265 89
all 13266
imp 13267 89
spec 228 845 6445
spec 281 845 6447
mp 1125 13270 2336
mp 13268 13269 13271
mp 1120 13272 2336
subst 1205 1 845 13273 2402
subst 1170 845 1 13274 2336
intro 13275
intro 13276
gen 13277
intro 13278
gen 13279
mp 1131 13264 13280
intro 13281
imp 729 446
imp 1097 13283
all 13284
all 13285
imp 729 13286
all 13287
imp 294 13288
all 13289
imp 558 446
imp 541 13291
all 13292
all 13293
imp 1068 13294
spec 13289 5 2336
mp 8473 13296 8495
spec 13295 1 13297
mp 1041 13298 2336
intro 13299
* 6610 549
s 13301
= 7 13302
imp 13303 89
all 13304
imp 13305 89
* 1 13302
+ 13307 5
= 720 13308
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 13306 13313
imp 13314 89
= 184 591
imp 13316 89
all 13317
imp 13318 89
imp 13319 13283
all 13320
all 13321
imp 13315 13322
all 13323
imp 453 13324
imp 13289 13325
all 13326
= 2 17
imp 13328 89
all 13329
imp 13330 89
= 7 848
imp 13332 89
all 13333
imp 13334 89
+ 853 5
= 549 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13335 13341
imp 13342 89
imp 3012 13291
all 13344
all 13345
imp 13343 13346
all 13347
imp 13331 13348
ind 13289
= 695 0
imp 13351 89
all 13352
imp 13353 89
imp 112 3022
imp 13354 13355
spec 5681 0 5682
spec 13356 5 13357
mp 3012 13358 2336
spec 112 5 2336
mp 13331 13359 13360
mp 5760 5761 13361
intro 13362
dne 13363
intro 13364
intro 13365
gen 13366
gen 13367
intro 13368
gen 13369
intro 13370
mp 13349 13350 13371
* 593 903
s 13373
= 7 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 5
= 949 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
imp 13387 89
all 13388
* 183 949
s 13390
= 7 13391
imp 13392 89
all 13393
imp 13394 89
* 1 13391
+ 13396 5
= 956 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13395 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
= 7228 348
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 337 13412
imp 13413 89
imp 13414 89
all 13415
imp 13416 89
all 13417
spec 365 896 2336
spec 13418 720 13419
spec 13407 127 13420
* 4921 896
s 13422
= 7 13423
imp 13424 89
all 13425
imp 13426 89
* 1 13423
+ 13428 5
= 903 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13427 13434
imp 13435 89
imp 13436 89
all 13437
spec 6836 142 6849
= 127 394
imp 13440 89
* 7221 949
s 13442
= 4899 13443
imp 13444 89
all 13445
imp 13446 89
* 1 13443
+ 13448 394
= 956 13449
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13447 13454
imp 13455 89
= 1071 13443
imp 13457 89
all 13458
imp 13459 89
+ 13448 1069
= 956 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 13460 13466
imp 13467 89
s 6929
* 13469 956
s 13470
= 7193 13471
imp 13472 89
all 13473
imp 13474 89
* 1 13471
+ 13476 929
= 7228 13477
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 13475 13482
imp 13483 89
= 7 13471
imp 13485 89
all 13486
imp 13487 89
+ 13476 5
= 7228 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13488 13494
imp 13495 89
imp 13496 7218
imp 13484 13497
s 6995
* 13499 7228
s 13500
= 184 13501
imp 13502 89
all 13503
imp 13504 89
* 1 13501
+ 13506 17
= 7259 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13505 13512
imp 13513 89
= 7 13501
imp 13515 89
all 13516
imp 13517 89
+ 13506 5
= 7259 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13518 13524
imp 13525 89
imp 13526 119
imp 13514 13527
all 13528
* 313 7259
s 13530
= 184 13531
imp 13532 89
all 13533
imp 13534 89
* 1 13531
+ 13536 17
= 7285 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13535 13542
imp 13543 89
= 7 13531
imp 13545 89
all 13546
imp 13547 89
+ 13536 5
= 7285 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 13556 119
imp 13544 13557
all 13558
all 13559
v n16
= 13561 492
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 490 13566
imp 13567 89
= 13561 647
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 646 13573
imp 13574 89
imp 13575 119
imp 13568 13576
all 13577
all 13578
all 13579
spec 660 949 2336
spec 13580 903 13581
spec 13560 593 13582
spec 13529 64 13583
spec 13498 142 13584
* 4921 949
s 13586
= 184 13587
imp 13588 89
all 13589
imp 13590 89
* 1 13587
+ 13592 17
= 956 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
= 4922 720
imp 13601 89
all 13602
imp 13603 89
= 6930 896
imp 13605 89
all 13606
imp 13607 89
* 6929 956
s 13609
= 695 13610
imp 13611 89
all 13612
imp 13613 89
* 1 13610
+ 13615 127
= 7228 13616
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 13614 13621
imp 13622 89
* 6929 903
s 13624
= 7 13625
imp 13626 89
all 13627
imp 13628 89
* 1 13625
+ 13630 5
= 949 13631
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13629 13636
imp 13637 89
= 7342 13471
imp 13639 89
all 13640
imp 13641 89
+ 13476 6497
= 7228 13643
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13642 13648
imp 13649 89
imp 13638 13650
imp 13623 13651
imp 13608 13652
= 6996 903
imp 13654 89
all 13655
imp 13656 89
* 6995 7228
s 13658
= 184 13659
imp 13660 89
all 13661
imp 13662 89
* 1 13659
+ 13664 17
= 7259 13665
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13663 13670
imp 13671 89
* 6995 949
s 13673
= 7 13674
imp 13675 89
all 13676
imp 13677 89
* 1 13674
+ 13679 5
= 956 13680
imp 13681 89
all 13682
imp 13683 89
imp 13684 89
imp 13678 13685
imp 13686 89
= 1071 13501
imp 13688 89
all 13689
imp 13690 89
+ 13506 1069
= 7259 13692
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 13691 13697
imp 13698 89
imp 13687 13699
imp 13672 13700
imp 13657 13701
all 13702
= 695 949
imp 13704 89
all 13705
imp 13706 89
* 313 956
s 13708
= 7 13709
imp 13710 89
all 13711
imp 13712 89
* 1 13709
+ 13714 5
= 7228 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13713 13720
imp 13721 89
* 1072 7259
s 13723
= 1071 13724
imp 13725 89
all 13726
imp 13727 89
* 1 13724
+ 13729 1069
= 7285 13730
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13728 13735
imp 13736 89
imp 13722 13737
imp 13544 13738
imp 13707 13739
all 13740
all 13741
spec 13742 394 2336
spec 13703 5 13743
spec 13653 1 13744
mp 13604 13745 2336
mp 13600 13746 2336
mp 13436 13747 2336
mp 13468 13585 13748
mp 13456 13749 2336
* 591 896
s 13751
= 695 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 127
= 903 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
= 592 542
imp 13766 89
all 13767
imp 13768 89
= 4899 549
imp 13770 89
all 13771
imp 13772 89
imp 13387 446
imp 13773 13774
= 184 720
imp 13776 89
all 13777
imp 13778 89
imp 13404 527
imp 13779 13780
all 13781
= 7 13610
imp 13783 89
all 13784
imp 13785 89
+ 13615 5
= 7228 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13786 13792
imp 13793 89
* 183 956
s 13795
= 7 13796
imp 13797 89
all 13798
imp 13799 89
* 1 13796
+ 13801 5
= 7228 13802
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 13800 13807
imp 13808 89
imp 13809 446
imp 7549 13810
all 13811
all 13812
imp 13794 13813
= 5914 720
imp 13815 89
all 13816
imp 13817 89
= 5914 4921
imp 13819 89
all 13820
imp 13821 89
= 10213 6929
imp 13823 89
all 13824
imp 13825 89
= 6930 5
imp 13827 89
all 13828
imp 13829 89
= 10213 5
imp 13831 89
all 13832
imp 13833 89
imp 13830 13834
imp 13826 13835
= 10268 17
imp 13837 89
all 13838
imp 13839 89
= 10268 5
imp 13841 89
all 13842
imp 13843 89
imp 123 13844
imp 13840 13845
all 13846
spec 140 394 2336
spec 13847 593 13848
spec 13836 549 13849
spec 117 394 2336
mp 13822 13850 13851
mp 13604 13852 2336
mp 13818 2336 13853
spec 13814 5 13854
mp 13600 13855 2336
spec 13782 127 13856
spec 13775 17 13857
= 143 542
imp 13859 89
all 13860
imp 13861 89
imp 4916 7039
imp 5893 13863
spec 225 127 2336
spec 13864 394 13865
= 592 4921
imp 13867 89
all 13868
imp 13869 89
= 4899 6
imp 13871 89
all 13872
imp 13873 89
imp 13874 5893
spec 282 127 2336
spec 13875 394 13876
mp 13870 13877 2336
mp 13862 13866 13878
mp 13441 13879 2336
mp 13769 13858 13880
mp 13765 13881 2336
mp 272 7740 13882
subst 4765 59 64 7703 13883
subst 4765 64 142 13750 13884
mp 1769 2336 13885
intro 13886
= 695 13423
imp 13888 89
all 13889
imp 13890 89
+ 13428 127
= 903 13892
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 13891 13897
imp 13898 89
= 592 13625
imp 13900 89
all 13901
imp 13902 89
+ 13630 142
= 949 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13903 13909
imp 13910 89
imp 13638 6012
imp 13911 13912
= 184 13674
imp 13914 89
all 13915
imp 13916 89
+ 13679 17
= 956 13918
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13917 13923
imp 13924 89
imp 13687 119
imp 13925 13926
all 13927
= 184 13709
imp 13929 89
all 13930
imp 13931 89
+ 13714 17
= 7228 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13722 119
imp 13940 13941
all 13942
all 13943
= 7259 492
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 490 13949
imp 13950 89
= 7259 647
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 646 13956
imp 13957 89
imp 13958 119
imp 13951 13959
all 13960
all 13961
all 13962
spec 660 896 2336
spec 13963 720 13964
spec 13944 394 13965
spec 13928 17 13966
spec 13913 1 13967
= 592 6998
imp 13969 89
all 13970
imp 13971 89
+ 7003 142
= 949 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 13972 13978
imp 13979 89
subst 13980 127 394 2336 2336
mp 13899 13968 13981
mp 13436 13982 2336
subst 1501 17 1 13983 6479
= 64 64
= 59 1069
imp 13986 89
spec 13987 5 2336
mp 13985 13988 7456
intro 13989
subst 944 64 142 13750 13990
subst 1777 1 17 13984 13991
mp 1769 2336 13992
intro 13993
mp 13441 13887 13994
intro 13995
dne 13996
mp 1769 2336 13997
intro 13998
gen 13999
mp 13438 13439 14000
intro 14001
dne 14002
mp 4070 2336 14003
intro 14004
gen 14005
mp 13389 13421 14006
intro 14007
dne 14008
intro 14009
intro 14010
gen 14011
gen 14012
intro 14013
gen 14014
intro 14015
intro 14016
gen 14017
mp 13327 13372 14018
mp 13290 13300 14019
intro 14020
intro 14021
intro 14022
gen 14023
gen 14024
gen 14025
gen 14026
gen 14027
gen 14028
mp 1110 13282 14029
intro 14030
imp 927 119
imp 912 14032
all 14033
all 14034
imp 393 14035
all 14036
= 695 6567
imp 14038 89
all 14039
imp 14040 89
+ 6572 127
= 720 14042
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 14041 14047
imp 14048 89
* 591 394
s 14050
= 7 14051
imp 14052 89
all 14053
imp 14054 89
* 1 14051
+ 14056 5
= 542 14057
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 14055 14062
imp 14063 89
imp 14064 768
imp 14049 14065
* 593 720
s 14067
= 184 14068
imp 14069 89
all 14070
imp 14071 89
* 1 14068
+ 14073 17
= 896 14074
imp 14075 89
all 14076
imp 14077 89
imp 14078 89
imp 14072 14079
imp 14080 89
* 593 542
s 14082
= 7 14083
imp 14084 89
all 14085
imp 14086 89
* 1 14083
+ 14088 5
= 549 14089
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 14087 14094
imp 14095 89
imp 14096 119
imp 14081 14097
all 14098
spec 14036 17 2336
mp 5884 14100 5933
spec 14099 5 14101
spec 14066 1 14102
mp 891 14103 2336
mp 654 14104 2336
intro 14105
= 184 1888
imp 14107 89
all 14108
imp 14109 89
+ 1893 17
= 903 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14110 14116
imp 14117 89
* 1072 549
s 14119
= 7 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 5
= 720 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
imp 14133 119
imp 14118 14134
all 14135
all 14136
imp 786 14137
imp 14036 14138
all 14139
imp 13343 119
imp 6694 14141
all 14142
all 14143
imp 4408 14144
ind 14036
= 184 6638
imp 14147 89
all 14148
imp 14149 89
+ 6643 17
= 720 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14150 14156
imp 14157 89
imp 6651 119
imp 14158 14159
all 6708
imp 6816 119
imp 912 14162
all 14163
all 14164
= 949 492
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
imp 490 14170
imp 14171 89
= 949 647
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 646 14177
imp 14178 89
imp 14179 119
imp 14172 14180
all 14181
all 14182
all 14183
spec 660 542 2336
spec 14184 394 14185
spec 14165 0 14186
spec 14161 1 14187
spec 14160 51 14188
mp 13343 14189 2336
mp 861 14190 2336
subst 1205 1 51 14191 2402
= 846 6681
imp 14193 89
all 14194
imp 14195 89
+ 6686 51
= 896 14197
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14196 14202
imp 14203 89
= 695 6710
imp 14205 89
all 14206
imp 14207 89
+ 6715 127
= 903 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14208 14214
imp 14215 89
imp 6735 768
imp 14216 14217
* 51 903
s 14219
= 184 14220
imp 14221 89
all 14222
imp 14223 89
* 1 14220
+ 14225 17
= 949 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
imp 14224 14231
imp 14232 89
= 7 14220
imp 14234 89
all 14235
imp 14236 89
+ 14225 5
= 949 14238
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
imp 14237 14243
imp 14244 89
imp 14245 119
imp 14233 14246
all 14247
= 184 7413
imp 14249 89
all 14250
imp 14251 89
+ 7418 17
= 956 14253
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 14252 14258
imp 14259 89
imp 7426 119
imp 14260 14261
all 14262
all 14263
= 7228 492
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 490 14269
imp 14270 89
= 7228 647
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 646 14276
imp 14277 89
imp 14278 119
imp 14271 14279
all 14280
all 14281
all 14282
spec 660 720 2336
spec 14283 549 14284
spec 14264 0 14285
spec 14248 5 14286
spec 14218 51 14287
mp 6694 14288 2336
mp 14204 14289 2336
subst 768 51 1 14192 14290
intro 14291
intro 14292
gen 14293
gen 14294
intro 14295
mp 14145 14146 14296
= 7 6962
imp 14298 89
all 14299
imp 14300 89
+ 6967 5
= 949 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14301 14307
imp 14308 89
imp 14309 89
all 14310
spec 13407 17 13420
imp 7340 89
all 14313
spec 6836 127 6849
* 13469 7228
s 14316
= 947 14317
imp 14318 89
all 14319
imp 14320 89
* 1 14317
+ 14322 945
= 7259 14323
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 14321 14328
imp 14329 89
* 13469 949
s 14331
= 7 14332
imp 14333 89
all 14334
imp 14335 89
* 1 14332
+ 14337 5
= 956 14338
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 14336 14343
imp 14344 89
imp 14345 89
imp 14330 14346
imp 14347 89
imp 14348 89
imp 944 14349
imp 14350 89
imp 14351 89
imp 941 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
all 14358
= 184 6977
imp 14360 89
all 14361
imp 14362 89
+ 6982 17
= 956 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
= 695 7363
imp 14372 89
all 14373
imp 14374 89
+ 7368 127
= 7228 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14375 14381
imp 14382 89
s 1787
+ 14384 1
* 13499 7259
s 14386
= 14385 14387
imp 14388 89
all 14389
imp 14390 89
* 1 14387
+ 14392 1787
= 7285 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14391 14398
imp 14399 89
* 13499 956
s 14401
= 7 14402
imp 14403 89
all 14404
imp 14405 89
* 1 14402
+ 14407 5
= 7228 14408
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
imp 14406 14413
imp 14414 89
imp 14415 89
imp 14400 14416
imp 14417 89
imp 14418 89
imp 944 14419
imp 14420 89
imp 14421 89
imp 941 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 7391 14430
imp 14383 14431
imp 7361 14432
= 6930 903
imp 14434 89
all 14435
imp 14436 89
* 6929 7228
s 14438
= 184 14439
imp 14440 89
all 14441
imp 14442 89
* 1 14439
+ 14444 17
= 7259 14445
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 14443 14450
imp 14451 89
* 6929 949
s 14453
= 7 14454
imp 14455 89
all 14456
imp 14457 89
* 1 14454
+ 14459 5
= 956 14460
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 14458 14465
imp 14466 89
s 896
s 14468
* 14469 7285
s 14470
= 947 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 945
= 13561 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
* 14469 7228
s 14485
= 7 14486
imp 14487 89
all 14488
imp 14489 89
* 1 14486
+ 14491 5
= 7259 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14490 14497
imp 14498 89
imp 14499 89
imp 14484 14500
imp 14501 89
imp 14502 89
imp 944 14503
imp 14504 89
imp 14505 89
imp 941 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14467 14514
imp 14452 14515
imp 14437 14516
all 14517
* 948 13561
s 14519
= 947 14520
imp 14521 89
all 14522
imp 14523 89
v n17
* 1 14520
+ 14526 945
= 14525 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14524 14532
imp 14533 89
* 948 7259
s 14535
= 7 14536
imp 14537 89
all 14538
imp 14539 89
* 1 14536
+ 14541 5
= 7285 14542
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
imp 14540 14547
imp 14548 89
imp 14549 89
imp 14534 14550
imp 14551 89
imp 14552 89
imp 944 14553
imp 14554 89
imp 14555 89
imp 941 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 13722 14564
imp 13544 14565
imp 13707 14566
all 14567
all 14568
spec 14569 142 2336
spec 14518 5 14570
spec 14433 1 14571
mp 7313 14572 2336
mp 14371 14573 2336
mp 7340 14574 2336
= 142 127
= 394 142
= 945 1
= 929 1
= 4899 14332
imp 14580 89
all 14581
imp 14582 89
+ 14337 394
= 956 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14583 14589
imp 14590 89
= 184 14402
imp 14592 89
all 14593
imp 14594 89
+ 14407 17
= 7228 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14595 14601
imp 14602 89
imp 14415 119
imp 14603 14604
= 184 14486
imp 14606 89
all 14607
imp 14608 89
+ 14491 17
= 7259 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14609 14615
imp 14616 89
imp 14499 119
imp 14617 14618
all 14619
spec 13560 4921 13582
spec 14620 1 14621
spec 14605 142 14622
mp 14345 14623 2336
mp 14591 14624 2336
= 762 17
imp 14626 89
imp 760 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
imp 389 14632
imp 14633 89
imp 4529 14634
imp 14635 89
imp 14636 1151
imp 7710 14637
all 14638
spec 843 5 2336
spec 14639 1 14640
spec 841 17 14641
mp 944 14642 2336
mp 941 14643 2336
subst 14579 1 142 14625 14644
= 70 929
= 695 14454
imp 14647 89
all 14648
imp 14649 89
+ 14459 127
= 956 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14650 14656
imp 14657 89
= 592 14439
imp 14659 89
all 14660
imp 14661 89
+ 14444 142
= 7259 14663
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
imp 14662 14668
imp 14669 89
* 6995 7259
s 14671
= 4899 14672
imp 14673 89
all 14674
imp 14675 89
* 1 14672
+ 14677 394
= 7285 14678
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 14676 14683
imp 14684 89
* 6995 956
s 14686
= 7 14687
imp 14688 89
all 14689
imp 14690 89
* 1 14687
+ 14692 5
= 7228 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14691 14698
imp 14699 89
imp 14700 4915
imp 14685 14701
* 14468 7285
s 14703
= 184 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 17
= 13561 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
* 14468 7228
s 14718
= 7 14719
imp 14720 89
all 14721
imp 14722 89
* 1 14719
+ 14724 5
= 7259 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
imp 14732 119
imp 14717 14733
all 14734
= 10213 903
imp 14736 89
all 14737
imp 14738 89
= 10268 6995
imp 14740 89
all 14741
imp 14742 89
= 6996 5
imp 14744 89
all 14745
imp 14746 89
imp 14747 13844
imp 14743 14748
+ 896 1
= 14750 17
imp 14751 89
all 14752
imp 14753 89
= 14750 5
imp 14755 89
all 14756
imp 14757 89
imp 123 14758
imp 14754 14759
all 14760
spec 140 542 2336
spec 14761 4921 14762
spec 14749 896 14763
spec 117 542 2336
mp 13826 14764 14765
mp 14437 14766 2336
mp 14739 2336 14767
spec 14735 127 14768
spec 14702 17 14769
mp 14670 14770 2336
mp 14658 14771 2336
refl 127
law 14773
subst 3456 127 17 14772 14774
subst 14646 17 127 14775 8226
subst 14578 1069 142 14645 14776
= 4922 14317
imp 14778 89
all 14779
imp 14780 89
+ 14322 542
= 7259 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14781 14787
imp 14788 89
= 6930 14387
imp 14790 89
all 14791
imp 14792 89
+ 14392 549
= 7285 14794
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
imp 14793 14799
imp 14800 89
= 7 14387
imp 14802 89
all 14803
imp 14804 89
+ 14392 5
= 7285 14806
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 14805 14811
imp 14812 89
imp 14813 7533
imp 14801 14814
= 184 14471
imp 14816 89
all 14817
imp 14818 89
+ 14476 17
= 13561 14820
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
imp 14819 14825
imp 14826 89
= 7 14471
imp 14828 89
all 14829
imp 14830 89
+ 14476 5
= 13561 14832
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
imp 14831 14837
imp 14838 89
imp 14839 119
imp 14827 14840
all 14841
* 313 13561
s 14843
= 184 14844
imp 14845 89
all 14846
imp 14847 89
* 1 14844
+ 14849 17
= 14525 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14848 14855
imp 14856 89
= 7 14844
imp 14858 89
all 14859
imp 14860 89
+ 14849 5
= 14525 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14861 14867
imp 14868 89
imp 14869 119
imp 14857 14870
all 14871
all 14872
v n18
= 14874 492
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 490 14879
imp 14880 89
= 14874 647
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 646 14886
imp 14887 89
imp 14888 119
imp 14881 14889
all 14890
all 14891
all 14892
spec 660 7228 2336
spec 14893 956 14894
spec 14873 4921 14895
spec 14842 394 14896
spec 14815 6497 14897
mp 14789 14898 2336
mp 14330 14899 2336
subst 7533 6497 142 14777 14900
intro 14901
mp 14345 2336 2336
intro 14903
intro 14904
mp 14347 2336 14905
intro 14906
dne 14907
mp 14345 14902 14908
intro 14909
mp 14330 2336 2336
intro 14911
intro 14912
mp 14347 2336 14913
intro 14914
dne 14915
mp 14330 14910 14916
intro 14917
mp 14348 2336 2336
intro 14919
intro 14920
mp 14350 2336 14921
intro 14922
dne 14923
mp 14348 14918 14924
intro 14925
mp 944 2336 2336
intro 14927
intro 14928
mp 14350 2336 14929
intro 14930
dne 14931
mp 944 14926 14932
intro 14933
mp 14351 2336 2336
intro 14935
intro 14936
mp 14353 2336 14937
intro 14938
dne 14939
mp 14351 14934 14940
intro 14941
mp 941 2336 2336
intro 14943
intro 14944
mp 14353 2336 14945
intro 14946
dne 14947
mp 941 14942 14948
intro 14949
mp 14354 14950 2336
mp 14577 2336 14951
intro 14952
gen 14953
mp 14356 2336 14954
intro 14955
dne 14956
mp 14576 2336 14957
intro 14958
gen 14959
mp 14359 14575 14960
intro 14961
dne 14962
mp 4885 2336 14963
intro 14964
gen 14965
mp 14314 14315 14966
intro 14967
dne 14968
mp 37 2336 14969
intro 14970
gen 14971
mp 14311 14312 14972
intro 14973
dne 14974
intro 14975
intro 14976
gen 14977
gen 14978
intro 14979
intro 14980
gen 14981
mp 14140 14297 14982
mp 14037 14106 14983
intro 14984
intro 14985
intro 14986
intro 14987
intro 14988
gen 14989
gen 14990
gen 14991
gen 14992
gen 14993
gen 14994
gen 14995
mp 1013 14031 14996
intro 14997
= 161 1
= 161 1620
= 762 127
imp 15001 89
imp 760 15002
imp 15003 89
imp 15004 89
all 15005
imp 15006 89
imp 389 15007
imp 15008 89
imp 4529 15009
imp 15010 89
= 162 127
imp 15012 89
imp 760 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
imp 389 15018
imp 15019 89
imp 4821 15020
imp 15021 89
imp 2080 780
= 12550 142
imp 15024 89
imp 4656 15025
imp 15026 89
imp 15027 89
all 15028
imp 15029 89
imp 2086 15030
imp 15031 89
imp 15023 15032
imp 15033 89
imp 4656 10585
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 2086 15039
imp 15040 89
imp 4604 15041
imp 15042 89
imp 15043 768
imp 15034 15044
imp 4633 781
= 10596 394
imp 15047 89
imp 4715 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 4639 15053
imp 15054 89
imp 15046 15055
imp 15056 89
imp 4633 206
= 4933 394
imp 15059 89
imp 4715 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 4639 15065
imp 15066 89
imp 15058 15067
imp 15068 89
imp 15069 119
imp 15057 15070
all 15071
= 800 542
imp 15073 89
imp 786 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 523 15079
imp 15080 89
imp 799 15081
imp 15082 89
imp 15083 119
imp 3483 15084
all 15085
all 15086
spec 816 17 2336
spec 15087 127 15088
spec 15072 5 15089
spec 15045 1 15090
mp 15022 15091 2336
+ 268 0
= 15093 17
imp 15094 89
imp 389 15095
imp 15096 89
imp 4656 10617
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 2086 15102
imp 15103 89
imp 8933 15104
imp 15105 89
imp 15004 15106
imp 15036 15057
all 15108
imp 8869 3483
all 15110
all 15111
spec 826 17 2336
spec 15112 127 15113
spec 15109 1 15114
spec 15107 0 15115
mp 389 2336 5074
+ 761 0
= 15118 1
subst 8175 268 7787 8398 8177
+ 7787 0
add0 7787
law 15122
= 15118 3276
refl 15093
law 15125
subst 15124 268 7787 8398 15126
subst 15119 15121 7787 15123 15127
subst 15119 7787 268 15120 15128
subst 15119 268 17 2336 15129
mp 15094 15117 15130
intro 15131
mp 15097 15116 15132
mp 15011 15092 15133
subst 15000 5 1 15134 10382
subst 14999 268 17 2336 15135
mp 8251 2336 15136
intro 15137
= 5561 1
= 2063 1
= 2063 64
subst 3456 127 0 2336 14774
subst 15141 0 127 15142 12154
subst 15140 268 17 2336 15143
subst 12152 48 0 5568 12154
subst 15139 0 48 15145 5579
subst 15139 48 17 15144 15146
= 161 2606
subst 15148 127 0 2336 10382
subst 14999 2063 17 15147 15149
mp 8251 2336 15150
intro 15151
mp 8164 15138 15152
intro 15153
dne 15154
mp 8251 2336 15155
intro 15156
gen 15157
mp 271 2336 15158
intro 15159
dne 15160
intro 15161
intro 15162
gen 15163
gen 15164
gen 15165
mp 844 14998 15166
intro 15167
mp 782 2336 10926
spec 792 1 2336
mp 822 15170 2336
intro 15171
intro 15172
mp 795 15169 15173
intro 15174
intro 15175
gen 15176
gen 15177
gen 15178
gen 15179
mp 827 15168 15180
intro 15181
mp 523 9101 5118
mp 8915 2336 2336
intro 15184
intro 15185
mp 8917 2336 15186
intro 15187
dne 15188
mp 389 15189 5074
imp 4885 202
= 12550 542
imp 15192 89
imp 4656 15193
imp 15194 89
imp 14576 769
imp 15196 89
imp 15195 15197
imp 9123 15198
spec 9137 17 9152
spec 15199 1 15200
mp 9118 15201 2336
mp 8911 15202 2336
mp 15191 15203 5019
intro 15204
dne 15205
intro 15206
mp 8908 2336 2336
intro 15208
intro 15209
mp 8910 2336 15210
intro 15211
dne 15212
mp 8908 15207 15213
intro 15214
mp 8910 2336 5433
intro 15216
dne 15217
mp 760 15215 15218
intro 15219
mp 8911 15220 2336
mp 4885 2336 15221
intro 15222
gen 15223
mp 8913 15190 15224
intro 15225
dne 15226
intro 15227
mp 788 15228 9185
intro 15229
mp 786 15230 9193
intro 15231
mp 791 15232 2336
mp 37 2336 15233
intro 15234
gen 15235
mp 793 15183 15236
intro 15237
dne 15238
mp 119 2336 15239
intro 15240
mp 799 2336 2336
intro 15242
intro 15243
mp 810 2336 15244
intro 15245
dne 15246
mp 780 15247 2336
subst 1205 1 0 15248 2402
mp 782 2336 2336
intro 15250
intro 15251
mp 797 2336 15252
intro 15253
dne 15254
mp 780 15255 2336
subst 768 0 1 15249 15256
mp 119 2336 15257
intro 15258
mp 1760 15241 15259
intro 15260
dne 15261
intro 15262
intro 15263
gen 15264
gen 15265
gen 15266
gen 15267
mp 817 15182 15268
intro 15269
= 394 208
imp 15271 89
all 15272
spec 367 142 2336
spec 4398 142 4403
mp 4388 15275 4413
intro 5024
intro 15277
mp 755 2336 15278
intro 15279
dne 15280
mp 750 15276 15281
mp 2086 15274 15282
= 142 17
imp 767 89
imp 15284 15285
imp 15286 89
= 592 6
imp 15288 89
all 15289
imp 15290 89
* 208 142
+ 15292 127
= 15293 542
imp 15294 89
imp 15291 15295
imp 15296 89
* 208 17
+ 15298 5
= 15299 542
imp 15300 89
imp 188 15301
imp 15302 89
= 128 394
imp 15304 89
all 15305
imp 15306 89
= 8 542
imp 15308 89
all 15309
imp 15310 89
imp 15311 4938
imp 7049 15312
spec 229 142 2336
spec 15313 17 15314
* 6 127
+ 15316 17
= 15317 549
+ 58 142
= 15319 549
imp 15320 393
imp 15318 15321
imp 11572 15322
= 592 313
imp 15324 89
all 15325
imp 15326 89
* 183 5
+ 15328 127
= 15329 720
+ 10956 394
= 15331 720
imp 15332 219
imp 15330 15333
imp 15327 15334
all 15335
= 4899 591
imp 15337 89
all 15338
imp 15339 89
+ 10969 142
= 15341 896
= 617 896
imp 15343 219
imp 15342 15344
imp 15340 15345
all 15346
all 15347
= 599 903
= 602 903
imp 15350 219
imp 15349 15351
imp 597 15352
all 15353
all 15354
all 15355
= 599 949
= 602 949
imp 15358 219
imp 15357 15359
imp 597 15360
all 15361
all 15362
all 15363
all 15364
spec 611 542 2336
spec 15365 1 15366
spec 15356 5 15367
spec 15348 127 15368
spec 15336 17 15369
spec 15323 142 15370
mp 188 15371 2336
mp 15300 15372 2336
mp 15294 15373 2336
mp 11742 15315 15374
= 4899 183
imp 15376 89
all 15377
imp 15378 89
+ 1912 142
= 15380 549
+ 58 17
= 15382 549
imp 15383 15311
imp 15381 15384
imp 15379 15385
= 4922 313
imp 15387 89
all 15388
imp 15389 89
+ 15328 394
= 15391 720
+ 10956 127
= 15393 720
imp 15394 219
imp 15392 15395
imp 15390 15396
all 15397
= 6930 591
imp 15399 89
all 15400
imp 15401 89
+ 10969 542
= 15403 896
imp 15404 15344
imp 15402 15405
all 15406
all 15407
spec 15356 127 15367
spec 15408 5 15409
spec 15398 142 15410
spec 15386 17 15411
mp 15291 15412 2336
mp 15294 15413 2336
mp 15300 15414 2336
mp 15307 15375 15415
mp 15284 2336 15416
+ 15292 5
= 15293 15418
= 6243 42
imp 15420 15284
= 6301 13
imp 15422 9132
all 15423
spec 46 127 2336
spec 15424 5 15425
spec 15421 15292 15426
= 15380 1
= 549 1
= 15317 15382
refl 142
law 15431
subst 3484 142 17 15416 15432
refl 15299
law 15434
subst 15430 17 142 15433 15435
= 1 15317
subst 15437 15299 542 2336 15435
subst 15429 15299 15418 15436 15438
subst 15428 542 15418 15439 2336
mp 15419 15427 15440
mp 767 15417 15441
intro 15442
intro 15443
mp 15300 2336 2336
intro 15445
intro 15446
mp 15302 2336 15447
intro 15448
dne 15449
mp 15300 15444 15450
intro 15451
mp 188 2336 2336
intro 15453
intro 15454
mp 15302 2336 15455
intro 15456
dne 15457
mp 188 15452 15458
intro 15459
+ 7787 17
= 15461 549
imp 15462 89
imp 3022 15463
imp 15464 89
subst 15465 394 208 2336 2336
mp 15303 15460 15466
intro 15467
mp 15294 2336 2336
intro 15469
intro 15470
mp 15296 2336 15471
intro 15472
dne 15473
mp 15294 15468 15474
intro 15475
mp 15291 2336 2336
intro 15477
intro 15478
mp 15296 2336 15479
intro 15480
dne 15481
mp 15291 15476 15482
intro 15483
+ 6216 142
= 15485 549
imp 15486 89
imp 7039 15487
imp 15488 89
subst 15489 394 208 2336 2336
mp 15297 15484 15490
mp 15287 2336 15491
intro 15492
gen 15493
mp 15273 15283 15494
intro 15495
dne 15496
intro 15497
intro 15498
gen 15499
gen 15500
gen 15501
gen 15502
gen 15503
gen 15504
mp 779 15270 15505
intro 15506
imp 393 298
imp 259 15508
all 15509
= 5906 5
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 15510 15515
imp 15516 89
imp 15517 89
imp 259 15518
imp 15519 89
imp 15520 89
all 15521
+ 542 127
+ 15523 1
= 15524 5
imp 15525 89
all 15526
imp 15527 89
imp 15528 89
imp 301 15529
imp 15530 89
imp 15531 89
imp 259 15532
imp 15533 89
imp 15534 89
all 15535
imp 15536 89
spec 311 128 2336
spec 15537 5 15538
* 593 5
s 15540
= 592 15541
imp 15542 89
all 15543
imp 15544 89
* 1 15541
+ 15546 142
= 17 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15545 15552
imp 15553 89
imp 6539 355
imp 4698 15555
all 15556
all 15557
imp 15558 89
imp 15554 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
all 15565
imp 15566 89
imp 729 680
imp 713 15568
all 15569
all 15570
imp 15571 89
all 15572
= 8 394
imp 15574 89
all 15575
imp 15576 89
imp 15577 298
imp 259 15578
all 15579
imp 6539 680
imp 4698 15581
all 15582
all 15583
imp 15584 89
all 15585
imp 15586 89
imp 7049 15587
imp 15580 15588
imp 259 15589
imp 6907 680
imp 541 15591
all 15592
all 15593
imp 15594 89
all 15595
imp 15596 89
imp 13834 15597
imp 301 15598
imp 259 15599
all 15600
= 949 551
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 548 15606
imp 15607 89
imp 15608 680
imp 541 15609
all 15610
all 15611
imp 15612 89
all 15613
imp 15614 89
imp 13844 15615
imp 301 15616
imp 259 15617
all 15618
all 15619
spec 693 142 2336
spec 15620 127 15621
spec 15601 17 15622
spec 15590 1 15623
mp 259 15624 2336
mp 15510 15625 2336
= 5889 5905
imp 15627 89
all 15628
imp 15629 89
= 5914 15523
imp 15631 89
all 15632
imp 15633 89
imp 15528 7049
imp 15634 15635
= 10213 17
imp 15637 89
all 15638
imp 15639 89
imp 123 13834
imp 15640 15641
all 15642
spec 140 142 2336
spec 15643 5894 15644
spec 15636 1 15645
= 5894 5894
spec 15628 5 2336
refl 5894
law 15649
mp 15647 15648 15650
intro 15651
mp 15630 15646 15652
mp 15514 15653 2336
mp 5893 15626 15654
* 4921 5
s 15656
= 4899 15657
imp 15658 89
all 15659
imp 15660 89
* 1 15657
+ 15662 394
= 17 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15661 15668
imp 15669 89
imp 6907 355
imp 13779 15671
all 15672
all 15673
imp 15674 89
imp 15670 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
s 12400
= 592 15684
imp 15685 89
all 15686
imp 15687 89
* 1 15684
+ 15689 142
= 5 15690
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 15688 15695
imp 15696 89
= 142 1034
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 1032 15702
imp 15703 89
= 127 1034
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 1032 15709
imp 15710 89
imp 15704 15711
imp 4698 15712
all 15713
all 15714
imp 15715 89
imp 15697 15716
imp 15717 89
imp 15718 89
all 15719
imp 15577 446
imp 259 15721
all 15722
imp 15311 527
imp 259 15724
all 15725
* 4921 142
s 15727
= 184 15728
imp 15729 89
all 15730
imp 15731 89
* 1 15728
+ 15733 17
= 5 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15732 15739
imp 15740 89
= 394 551
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
imp 548 15746
imp 15747 89
imp 15748 565
imp 13779 15749
all 15750
all 15751
imp 15752 89
imp 15741 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 294 15758
imp 15726 15759
imp 523 15760
imp 294 398
imp 259 15762
all 15763
= 184 414
imp 15765 89
all 15766
imp 15767 89
* 1 414
+ 15769 17
= 5 15770
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
imp 15768 15775
imp 15776 89
= 542 722
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 719 15782
imp 15783 89
= 127 722
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 719 15789
imp 15790 89
imp 15784 15791
imp 541 15792
all 15793
all 15794
imp 15795 89
imp 15777 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 393 15801
imp 15764 15802
imp 389 15803
all 15804
spec 581 1 2336
spec 580 5 15806
spec 15805 127 15807
spec 15761 17 15808
mp 255 15809 2336
mp 15723 15810 2336
= 15524 17
imp 15812 89
all 15813
imp 15814 89
= 128 15523
imp 15816 89
all 15817
imp 15818 89
+ 549 142
= 143 15820
imp 15821 89
all 15822
imp 15823 89
+ 15820 1
= 15825 5
imp 15826 89
all 15827
imp 15828 89
imp 15829 665
imp 15824 15830
spec 12106 5905 12107
spec 15831 5 15832
= 5783 5905
spec 15817 394 2336
spec 5688 394 5689
mp 15834 15835 15836
intro 15837
mp 15819 15833 15838
mp 15815 15839 2336
mp 132 15811 15840
* 6929 5
s 15842
= 4922 15843
imp 15844 89
all 15845
imp 15846 89
* 1 15843
+ 15848 542
= 17 15849
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15847 15854
imp 15855 89
imp 6833 355
imp 7549 15857
all 15858
all 15859
imp 15860 89
imp 15856 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
spec 15867 1 2336
imp 6539 15711
imp 4698 15871
all 15872
all 15873
imp 15874 89
imp 15697 15875
imp 15876 89
spec 15678 17 2336
mp 15697 2336 2336
= 394 1061
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 1060 15884
imp 15885 89
= 142 1061
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 1060 15891
imp 15892 89
imp 15886 15893
imp 4948 15894
= 394 722
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 719 15900
imp 15901 89
imp 15784 15902
imp 7549 15903
all 15904
spec 15905 5 2336
spec 15895 1 15906
mp 4698 15907 2336
imp 6816 15886
imp 4948 15909
imp 6833 15784
imp 7549 15911
all 15912
spec 15913 5 2336
spec 15910 1 15914
mp 4698 15915 2336
mp 6539 15916 2336
mp 15704 15908 15917
intro 15918
intro 15919
gen 15920
gen 15921
mp 15874 15879 15922
intro 15923
mp 15877 15878 15924
intro 15925
mp 15680 15870 15926
intro 15927
intro 15928
mp 15715 2336 2336
intro 15930
intro 15931
mp 15717 2336 15932
intro 15933
dne 15934
mp 15715 15929 15935
intro 15936
intro 15879
intro 15938
mp 15717 2336 15939
intro 15940
dne 15941
mp 15697 15937 15942
intro 15943
mp 15718 15944 2336
mp 15869 2336 15945
intro 15946
gen 15947
mp 15720 15841 15948
intro 15949
dne 15950
mp 15683 2336 15951
intro 15952
gen 15953
mp 15573 15655 15954
intro 15955
dne 15956
intro 15957
mp 15514 2336 2336
intro 15959
intro 15960
mp 15516 2336 15961
intro 15962
dne 15963
mp 15514 15958 15964
intro 15965
mp 15510 2336 2336
intro 15967
intro 15968
mp 15516 2336 15969
intro 15970
dne 15971
mp 15510 15966 15972
intro 15973
mp 15517 2336 2336
intro 15975
intro 15976
mp 15519 2336 15977
intro 15978
dne 15979
mp 15517 15974 15980
intro 15981
mp 259 2336 2336
intro 15983
intro 15984
mp 15519 2336 15985
intro 15986
dne 15987
mp 259 15982 15988
intro 15989
mp 15520 15990 2336
mp 15567 2336 15991
intro 15992
gen 15993
mp 15522 15539 15994
intro 15995
dne 15996
gen 15997
gen 15998
gen 15999
gen 16000
mp 746 15507 16001
intro 16002
imp 729 15711
imp 1097 16004
all 16005
all 16006
imp 16007 89
all 16008
imp 16009 89
imp 294 16010
all 16011
spec 16011 5 2336
mp 8473 16013 8495
intro 16014
imp 13319 16004
all 16016
all 16017
imp 16018 89
all 16019
imp 16020 89
imp 453 16021
imp 16011 16022
all 16023
imp 3012 681
all 16025
all 16026
imp 16027 89
all 16028
imp 16029 89
imp 13331 16030
ind 16011
= 0 348
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 337 16037
imp 16038 89
imp 1041 16039
imp 3012 16040
all 16041
all 16042
spec 16028 0 2336
mp 16043 16044 13368
intro 16045
intro 16046
mp 16031 16032 16047
mp 294 2336 2336
= 184 593
imp 16050 89
all 16051
imp 16052 89
imp 6539 565
imp 16053 16054
all 16055
all 16056
imp 16057 89
all 16058
imp 16059 89
imp 1068 89
all 16061
imp 729 89
all 16063
imp 16064 89
= 896 348
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 337 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
all 16075
spec 365 394 2336
spec 16076 142 16077
spec 16065 5 16078
= 184 4921
imp 16080 89
all 16081
imp 16082 89
imp 6907 15791
imp 16083 16084
all 16085
all 16086
imp 16087 89
all 16088
imp 16089 89
= 184 14051
imp 16091 89
all 16092
imp 16093 89
+ 14056 17
= 5 16095
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 16094 16100
imp 16101 89
imp 15902 15791
imp 713 16103
all 16104
all 16105
imp 16106 89
imp 16102 16107
imp 16108 89
imp 16109 89
all 16110
imp 15577 1777
imp 259 16112
all 16113
= 184 14083
imp 16115 89
all 16116
imp 16117 89
+ 14088 17
= 5 16119
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 16118 16124
imp 16125 89
= 542 6532
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 6530 16131
imp 16132 89
= 127 6532
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 6530 16138
imp 16139 89
imp 16133 16140
imp 4698 16141
all 16142
all 16143
imp 16144 89
imp 16126 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 15577 16150
imp 16114 16151
imp 2086 16152
imp 294 7078
imp 259 16154
all 16155
= 184 914
imp 16157 89
all 16158
imp 16159 89
+ 919 17
= 5 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16160 16166
imp 16167 89
= 549 6900
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 6898 16173
imp 16174 89
= 127 6900
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
imp 6898 16180
imp 16181 89
imp 16175 16182
imp 541 16183
all 16184
all 16185
imp 16186 89
imp 16168 16187
imp 16188 89
imp 16189 89
all 16190
imp 16191 89
imp 15311 16192
imp 16156 16193
imp 4639 16194
all 16195
= 720 551
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
imp 548 16201
imp 16202 89
imp 16203 565
imp 541 16204
all 16205
all 16206
imp 16207 89
imp 537 16208
imp 16209 89
imp 16210 89
all 16211
imp 16212 89
imp 294 16213
imp 530 16214
imp 523 16215
all 16216
all 16217
spec 581 5 2336
spec 16218 127 16219
spec 16196 17 16220
spec 16153 1 16221
mp 389 16222 2336
= 8 549
imp 16224 89
all 16225
imp 16226 89
imp 16227 1777
imp 259 16228
spec 16229 1 2336
mp 259 16230 2336
imp 5893 123
imp 8570 16232
spec 140 1 2336
spec 139 127 16234
spec 16233 394 16235
mp 393 16236 2336
mp 13862 16237 2336
mp 15311 16231 16238
intro 16239
intro 16240
gen 16241
mp 401 16223 16242
= 10213 142
imp 16244 89
all 16245
imp 16246 89
= 25 720
imp 16248 89
all 16249
imp 16250 89
imp 13844 123
imp 16251 16252
spec 139 542 16234
spec 16253 127 16254
= 8 720
imp 16256 89
all 16257
imp 16258 89
imp 6580 16259
= 8 896
imp 16261 89
all 16262
imp 16263 89
imp 6539 16264
all 16265
= 903 348
imp 16267 89
all 16268
imp 16269 89
imp 16270 89
imp 337 16271
imp 16272 89
= 8 903
imp 16274 89
all 16275
imp 16276 89
imp 16273 16277
all 16278
all 16279
spec 586 542 2336
spec 16280 394 16281
spec 16266 17 16282
spec 16260 1 16283
mp 1068 16284 2336
mp 16227 16255 16285
mp 16247 16286 2336
mp 393 16243 16287
= 184 6929
imp 16289 89
all 16290
imp 16291 89
imp 6833 16140
imp 16292 16293
all 16294
all 16295
imp 16296 89
all 16297
imp 16298 89
spec 16297 1 2336
imp 4591 89
= 695 549
imp 16302 89
all 16303
imp 16304 89
= 7 1043
imp 16306 89
all 16307
imp 16308 89
+ 1048 5
= 542 16310
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 16309 16315
imp 16316 89
= 142 16310
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 16309 16322
imp 16323 89
imp 16317 16324
imp 16305 16325
= 394 6900
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 6898 16331
imp 16332 89
imp 16175 16333
imp 13779 16334
all 16335
spec 16336 5 2336
spec 16326 1 16337
mp 713 16338 2336
imp 6765 16317
imp 16305 16340
imp 13404 16175
imp 13779 16342
all 16343
spec 16344 5 2336
spec 16341 1 16345
mp 713 16346 2336
mp 6907 16347 2336
mp 15902 16339 16348
intro 16349
imp 769 3022
imp 136 16351
spec 225 5 2336
spec 16352 394 16353
spec 3185 394 3186
mp 16083 16355 2336
mp 8575 16354 16356
mp 16301 16357 2336
mp 713 16350 16358
mp 15791 2336 16359
intro 16360
= 184 6856
imp 16362 89
all 16363
imp 16364 89
+ 6861 17
= 142 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16365 16371
imp 16372 89
subst 1399 5 394 2336 2681
* 6929 720
s 16375
= 7 16376
imp 16377 89
all 16378
imp 16379 89
* 1 16376
+ 16381 5
= 142 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 16380 16387
imp 16388 89
= 592 13423
imp 16390 89
all 16391
imp 16392 89
+ 13428 142
= 903 16394
imp 16395 89
all 16396
imp 16397 89
imp 16398 89
imp 16393 16399
imp 16400 89
= 4899 13625
imp 16402 89
all 16403
imp 16404 89
+ 13630 394
= 949 16406
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 16405 16411
imp 16412 89
imp 13638 4915
imp 16413 16414
spec 13928 127 13966
spec 16415 1 16416
mp 16401 16417 2336
mp 13436 16418 2336
subst 16389 127 1 16419 2336
intro 16420
= 184 6998
imp 16422 89
all 16423
imp 16424 89
+ 7003 17
= 949 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16425 16431
imp 16432 89
subst 7079 394 5 16374 7566
subst 16433 5 394 16434 2336
mp 13436 16421 16435
subst 16373 394 5 16374 16436
mp 15791 2336 16437
intro 16438
mp 16301 16361 16439
intro 16440
dne 16441
intro 16442
intro 16443
gen 16444
gen 16445
mp 16087 16300 16446
intro 16447
intro 16448
mp 16106 2336 2336
intro 16450
intro 16451
mp 16108 2336 16452
intro 16453
dne 16454
mp 16106 16449 16455
intro 16456
mp 16102 2336 2336
intro 16458
intro 16459
mp 16108 2336 16460
intro 16461
dne 16462
mp 16102 16457 16463
intro 16464
mp 16109 16465 2336
mp 16299 2336 16466
intro 16467
gen 16468
mp 16111 16288 16469
intro 16470
dne 16471
mp 16090 2336 16472
intro 16473
gen 16474
mp 16062 16079 16475
intro 16476
dne 16477
mp 16060 2336 16478
intro 16479
gen 16480
mp 16009 16049 16481
intro 16482
dne 16483
intro 16484
imp 201 123
imp 5815 16486
spec 139 208 16234
spec 16487 17 16488
spec 117 1 2336
mp 117 16489 16490
mp 453 16491 2336
mp 294 16485 16492
intro 16493
intro 16494
gen 16495
mp 16024 16048 16496
mp 16012 16015 16497
intro 16498
intro 16499
intro 16500
gen 16501
gen 16502
gen 16503
gen 16504
mp 694 16003 16505
intro 16506
+ 500 5
= 16508 394
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 646 16513
imp 16514 89
+ 500 17
= 16516 394
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 490 16521
imp 16522 89
= 695 14051
imp 16524 89
all 16525
imp 16526 89
* 14051 1
+ 16528 127
= 16529 542
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16527 16534
imp 16535 89
+ 16528 5
= 16537 542
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 14055 16542
imp 16543 89
imp 16544 768
imp 16536 16545
* 14083 1
+ 16547 17
= 16548 549
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16118 16553
imp 16554 89
+ 16547 5
= 16556 549
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 14087 16561
imp 16562 89
imp 16563 119
imp 16555 16564
all 16565
= 617 720
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 616 16571
imp 16572 89
= 319 720
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
imp 317 16578
imp 16579 89
imp 16580 119
imp 16573 16581
all 16582
all 16583
spec 636 142 2336
spec 16584 332 16585
spec 16566 5 16586
spec 16546 1 16587
imp 14064 16544
* 544 1
+ 16590 5
= 16591 549
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 548 16596
imp 16597 89
imp 558 16598
all 16599
= 720 348
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 337 16605
imp 16606 89
= 339 720
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 337 16612
imp 16613 89
imp 16607 16614
all 16615
all 16616
spec 641 142 2336
spec 16617 127 16618
spec 16600 17 16619
spec 16589 5 16620
mp 499 16621 2336
mp 16523 16588 16622
spec 16589 1 16620
mp 654 16624 2336
mp 16515 16623 16625
intro 16626
intro 16627
gen 16628
gen 16629
gen 16630
gen 16631
gen 16632
mp 661 16507 16633
intro 16634
mp 337 2336 2336
intro 16636
intro 16637
mp 354 2336 16638
intro 16639
dne 16640
mp 337 2336 16641
mp 352 2336 2336
intro 16643
intro 16644
mp 354 2336 16645
intro 16646
dne 16647
spec 16518 1 2336
* 458 5
+ 16650 17
= 16651 1
subst 3484 142 348 2336 15432
= 16651 42
= 500 491
spec 66 333 2336
spec 16655 1 16656
refl 339
law 16658
subst 16654 338 347 16657 16659
subst 16652 348 142 16653 16660
mp 340 16649 16661
intro 16662
mp 16520 2336 16663
intro 16664
gen 16665
mp 351 16648 16666
intro 16667
dne 16668
mp 343 16642 16669
intro 16670
intro 16671
gen 16672
gen 16673
gen 16674
gen 16675
mp 642 16635 16676
intro 16677
imp 603 89
all 16679
+ 598 17
= 599 16681
= 6243 5687
imp 16683 14576
spec 15424 17 15425
spec 16684 598 16685
+ 11468 142
= 16687 1
* 593 1
+ 16689 127
+ 11468 127
= 16690 16691
= 695 593
imp 16693 89
all 16694
imp 16695 89
+ 15540 127
= 16697 542
+ 16689 142
= 16699 542
imp 16700 219
imp 16698 16701
imp 13870 16702
= 4899 6929
imp 16704 89
all 16705
imp 16706 89
+ 15656 142
= 16708 549
* 4921 1
+ 16710 394
= 16711 549
imp 16712 219
imp 16709 16713
imp 16707 16714
all 16715
= 4922 6995
imp 16717 89
all 16718
imp 16719 89
+ 15842 394
= 16721 720
* 6929 1
+ 16723 17
= 16724 720
imp 16725 219
imp 16722 16726
imp 16720 16727
all 16728
all 16729
= 592 14468
imp 16731 89
all 16732
imp 16733 89
* 6995 5
+ 16735 127
= 16736 896
* 6995 1
+ 16738 17
= 16739 896
imp 16740 219
imp 16737 16741
imp 16734 16742
all 16743
all 16744
all 16745
all 15356
spec 611 394 2336
spec 16747 142 16748
spec 16746 17 16749
spec 16730 127 16750
spec 16716 1 16751
spec 16703 5 16752
mp 16696 16753 2336
mp 603 16754 2336
mp 600 16755 2336
mp 123 5649 16756
= 4899 4921
imp 16758 89
all 16759
imp 16760 89
= 16687 542
= 16690 542
imp 16763 294
imp 16762 16764
imp 16761 16765
= 4922 6929
imp 16767 89
all 16768
imp 16769 89
+ 15656 394
= 16771 549
+ 16710 142
= 16773 549
imp 16774 219
imp 16772 16775
imp 16770 16776
all 16777
= 6930 6995
imp 16779 89
all 16780
imp 16781 89
+ 15842 542
= 16783 720
imp 16784 16726
imp 16782 16785
all 16786
all 16787
spec 16746 127 16749
spec 16788 17 16789
spec 16778 5 16790
spec 16766 1 16791
mp 597 16792 2336
mp 600 16793 2336
mp 603 16794 2336
mp 219 16757 16795
subst 1399 5 1 16796 2681
subst 1205 1 5 16797 2402
refl 16681
law 16799
subst 16692 5 1 16798 16800
= 1 16697
refl 602
law 16803
subst 16802 602 394 2336 16804
subst 7533 602 16681 16801 16805
subst 16688 394 16681 16806 2336
mp 16682 16686 16807
mp 4885 2336 16808
intro 16809
gen 16810
mp 16680 2336 16811
intro 16812
dne 16813
mp 37 2336 16814
intro 16815
gen 16816
mp 620 2336 16817
intro 16818
dne 16819
intro 16820
mp 628 2336 2336
intro 16822
intro 16823
mp 630 2336 16824
intro 16825
dne 16826
mp 628 16821 16827
intro 16828
mp 317 2336 2336
intro 16830
intro 16831
mp 630 2336 16832
intro 16833
dne 16834
mp 317 16829 16835
intro 16836
mp 631 16837 2336
intro 16838
mp 621 2336 2336
intro 16840
intro 16841
mp 623 2336 16842
intro 16843
dne 16844
mp 621 16839 16845
intro 16846
intro 10996
intro 16848
mp 623 2336 16849
intro 16850
dne 16851
mp 616 16847 16852
intro 16853
mp 624 16854 2336
intro 16855
intro 16856
gen 16857
gen 16858
gen 16859
gen 16860
mp 637 16678 16861
intro 16862
s 16687
+ 16864 1
= 16865 16687
imp 16866 89
all 16867
imp 16868 89
spec 196 599 2336
+ 16697 1
= 16871 16687
imp 16872 89
all 16873
imp 16874 89
= 16865 16697
imp 16876 89
all 16877
imp 16878 89
* 4921 127
+ 16880 394
s 16881
+ 16882 1
+ 11481 142
= 16883 16884
imp 16885 89
all 16886
imp 16887 89
+ 16884 1
= 16889 5
imp 16890 89
all 16891
imp 16892 89
= 16883 5
imp 16894 89
all 16895
imp 16896 89
imp 16893 16897
imp 16888 16898
* 6929 142
+ 16900 542
s 16901
+ 16902 1
= 16903 17
imp 16904 89
all 16905
imp 16906 89
= 16903 5
imp 16908 89
all 16909
imp 16910 89
imp 123 16911
imp 16907 16912
all 16913
s 599
spec 140 16915 2336
spec 16914 602 16916
spec 16899 599 16917
+ 11468 593
+ 16919 1
= 16920 16697
imp 16921 89
all 16922
imp 16923 89
= 16865 16919
imp 16925 89
all 16926
imp 16927 89
+ 16880 4921
= 16883 16929
imp 16930 89
all 16931
imp 16932 89
+ 16929 1
= 16934 5
imp 16935 89
all 16936
imp 16937 89
imp 16938 16897
imp 16933 16939
+ 598 591
spec 16914 16941 16916
spec 16940 602 16942
+ 11468 591
+ 16944 1
= 16945 16919
imp 16946 89
all 16947
imp 16948 89
= 16865 16944
imp 16950 89
all 16951
imp 16952 89
+ 16880 593
= 16883 16954
imp 16955 89
all 16956
imp 16957 89
+ 16954 1
= 16959 5
imp 16960 89
all 16961
imp 16962 89
imp 16963 16897
imp 16958 16964
+ 598 313
spec 16914 16966 16916
spec 16965 16941 16967
= 16915 16966
= 16864 1
imp 16970 16897
spec 125 16915 2336
spec 16971 16966 16972
= 1 16944
addS 598 127
law 16975
refl 16966
law 16977
subst 16974 16966 16915 16976 16978
mp 16969 16973 16979
mp 16953 16968 16980
= 11469 11468
imp 16982 89
all 16983
imp 16984 89
+ 16880 1
= 16986 16880
imp 16987 89
all 16988
imp 16989 89
+ 16880 5
= 16959 16991
imp 16992 89
all 16993
imp 16994 89
imp 7039 16995
imp 16990 16996
+ 16900 1
= 16998 16900
imp 16999 89
all 17000
imp 17001 89
+ 16900 17
+ 17003 1
+ 16900 5
= 17004 17005
imp 17006 89
all 17007
imp 17008 89
imp 123 17009
imp 17002 17010
all 17011
* 6995 394
+ 17013 1
= 17014 127
imp 17015 89
all 17016
imp 17017 89
+ 17013 17
+ 17019 1
= 17020 150
imp 17021 89
all 17022
imp 17023 89
imp 123 17024
imp 17018 17025
all 17026
all 17027
spec 159 598 2336
spec 17028 598 17029
spec 17012 313 17030
spec 16997 591 17031
spec 107 598 2336
mp 16985 17032 17033
mp 597 17034 2336
mp 16949 16981 17035
mp 16928 16943 17036
+ 15540 1
= 17038 16697
imp 17039 89
all 17040
imp 17041 89
= 16920 15540
imp 17043 89
all 17044
imp 17045 89
= 16934 11481
imp 17047 89
all 17048
imp 17049 89
= 11482 5
imp 17051 89
all 17052
imp 17053 89
imp 17054 16938
imp 17050 17055
+ 16900 6929
+ 17057 1
= 17058 17
imp 17059 89
all 17060
imp 17061 89
= 17058 5
imp 17063 89
all 17064
imp 17065 89
imp 123 17066
imp 17062 17067
all 17068
spec 140 16941 2336
spec 17069 601 17070
spec 17056 602 17071
* 593 183
+ 17073 1
= 17074 15540
imp 17075 89
all 17076
imp 17077 89
= 16920 17073
imp 17079 89
all 17080
imp 17081 89
* 4921 313
= 16934 17083
imp 17084 89
all 17085
imp 17086 89
+ 17083 1
= 17088 5
imp 17089 89
all 17090
imp 17091 89
imp 17092 16938
imp 17087 17093
* 591 6
spec 17069 17095 17070
spec 17094 601 17096
= 16941 17095
= 16919 1
imp 17099 16938
spec 125 16941 2336
spec 17100 17095 17101
= 1 17073
mulS 591 5
law 17104
refl 17095
law 17106
subst 17103 17095 16941 17105 17107
mp 17098 17102 17108
mp 17082 17097 17109
= 4899 593
imp 17111 89
all 17112
imp 17113 89
= 4922 4921
imp 17115 89
all 17116
imp 17117 89
= 17088 15656
imp 17119 89
all 17120
imp 17121 89
imp 3022 17122
imp 17118 17123
= 6930 6929
imp 17125 89
all 17126
imp 17127 89
= 12698 15842
imp 17129 89
all 17130
imp 17131 89
imp 123 17132
imp 17128 17133
all 17134
= 6996 127
imp 17136 89
all 17137
imp 17138 89
* 6995 17
+ 17140 1
= 17141 163
imp 17142 89
all 17143
imp 17144 89
imp 123 17145
imp 17139 17146
all 17147
all 17148
spec 172 591 2336
spec 17149 591 17150
spec 17135 6 17151
spec 17124 1 17152
spec 107 591 2336
mp 17114 17153 17154
mp 201 17155 2336
mp 17078 17110 17156
mp 17046 17072 17157
= 602 602
spec 17040 17 2336
mp 17159 17160 16804
intro 17161
mp 17042 17158 17162
mp 16924 17037 17163
mp 16879 16918 17164
= 602 599
= 16697 1
imp 17167 16893
spec 125 602 2336
spec 17168 599 17169
= 1 16687
refl 599
law 17172
subst 17171 599 394 2336 17173
subst 17167 394 599 17174 2336
mp 17166 17170 17175
mp 16875 17165 17176
mp 16869 16870 17177
intro 17178
mp 201 17179 3918
intro 17180
dne 17181
intro 17182
intro 17183
intro 17184
gen 17185
gen 17186
gen 17187
gen 17188
gen 17189
gen 17190
mp 612 16863 17191
intro 17192
mp 219 12036 10694
imp 768 136
spec 125 5 2336
spec 17195 1 17196
subst 1205 1 5 2336 2402
mp 119 17197 17198
mp 123 2336 17199
intro 17200
mp 1321 17194 17201
intro 17202
gen 17203
gen 17204
mp 590 17193 17205
intro 17206
+ 5 347
= 17208 142
spec 8568 347 2336
* 5 458
+ 17 17211
= 17212 1
spec 3755 347 3756
subst 17213 348 142 16653 17214
mp 17209 17210 17215
intro 17216
mp 8570 2336 17217
intro 17218
gen 17219
mp 351 16648 17220
intro 17221
dne 17222
intro 17223
gen 17224
gen 17225
gen 17226
gen 17227
mp 587 17207 17228
intro 17229
* 1913 1
* 14051 17
s 17232
= 17231 17233
imp 17234 89
all 17235
imp 17236 89
imp 786 17237
all 17238
imp 17239 89
all 17240
imp 219 398
imp 259 17242
all 17243
* 6582 1
* 878 17
s 17246
= 17245 17247
imp 17248 89
all 17249
imp 17250 89
imp 453 17251
all 17252
imp 17253 89
all 17254
imp 17255 89
imp 17244 17256
imp 389 17257
spec 472 17 2336
spec 17258 5 17259
mp 523 17260 2336
mp 530 17261 2336
+ 14056 127
= 5 17263
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 16527 17268
imp 17269 89
imp 729 15791
imp 713 17271
all 17272
all 17273
imp 17274 89
imp 17270 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
s 16650
* 457 394
+ 17282 17
* 17281 17283
+ 394 17284
= 17285 492
imp 17286 89
all 17287
imp 17288 89
imp 17289 89
imp 490 17290
imp 17291 89
* 14083 127
s 17293
* 14082 549
+ 17295 142
* 17294 17296
+ 549 17297
= 17298 551
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 548 17303
imp 17304 89
imp 558 17305
imp 541 17306
all 17307
all 17308
imp 17309 89
imp 17292 17310
imp 17311 89
s 338
* 332 142
+ 17314 5
* 17313 17315
+ 142 17316
spec 17278 17317 2336
= 25 457
imp 17319 89
all 17320
imp 17321 89
spec 11577 332 11578
= 143 457
imp 17324 89
all 17325
imp 17326 89
imp 5893 136
imp 15307 17328
spec 5828 127 5829
spec 17329 332 17330
mp 8489 17331 2336
+ 862 1
= 17333 457
imp 17334 89
all 17335
imp 17336 89
= 143 862
imp 17338 89
all 17339
imp 17340 89
= 5889 1014
imp 17342 89
all 17343
imp 17344 89
+ 1014 1
= 17346 5
imp 17347 89
all 17348
imp 17349 89
imp 17350 5893
imp 17345 17351
spec 7052 12338 7053
spec 17352 332 17353
= 127 12338
spec 10569 12338 10570
= 1 862
spec 56 127 2336
refl 12338
law 17359
subst 17357 12338 127 17358 17360
mp 17355 17356 17361
mp 17341 17354 17362
= 17346 598
imp 17364 89
all 17365
imp 17366 89
imp 5893 17367
imp 4392 17368
= 246 593
imp 17370 89
all 17371
imp 17372 89
+ 2588 1
= 17374 15540
imp 17375 89
all 17376
imp 17377 89
imp 123 17378
imp 17373 17379
all 17380
= 17374 163
imp 17382 89
all 17383
imp 17384 89
imp 123 17385
imp 523 17386
all 17387
all 17388
spec 172 51 2336
spec 17389 183 17390
spec 17381 127 17391
spec 17369 127 17392
spec 250 17 2336
mp 4388 17393 17394
spec 107 127 2336
mp 5888 17395 17396
mp 17337 17363 17397
mp 17327 17332 17398
mp 17322 17323 17399
mp 490 2336 17400
* 1 17315
+ 17402 142
* 17403 333
+ 17404 5
= 17317 17405
spec 17287 17403 2336
s 500
* 17408 17283
+ 394 17409
* 1 17283
+ 17411 394
* 17412 458
+ 17413 17
= 17410 17414
s 16528
* 14050 542
+ 17417 5
* 17416 17418
+ 542 17419
* 1 17418
+ 17421 542
* 17422 14051
+ 17423 5
= 17420 17424
all 17425
s 16547
* 14082 17
+ 17428 5
* 17427 17429
+ 17 17430
* 1 17429
+ 17432 17
* 17433 14083
+ 17434 5
= 17431 17435
all 17436
all 17437
spec 485 332 2336
spec 17438 142 17439
spec 17426 5 17440
spec 17415 1 17441
mp 17406 17407 17442
intro 17443
mp 17289 17401 17444
intro 17445
mp 17292 2336 17446
= 16590 17297
imp 17448 89
all 17449
imp 17450 89
= 720 16161
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 16160 17456
imp 17457 89
* 914 1
= 17459 5
imp 17460 89
all 17461
imp 17462 89
+ 720 5
= 17464 16161
imp 17465 89
all 17466
imp 17467 89
imp 17468 89
imp 16160 17469
imp 17470 89
imp 17463 17471
imp 17458 17472
+ 17417 127
* 17233 17474
= 184 6877
imp 17476 89
all 17477
imp 17478 89
+ 6882 17
= 896 17480
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 17479 17485
imp 17486 89
* 6877 1
= 17488 5
imp 17489 89
all 17490
imp 17491 89
+ 896 5
= 17493 17480
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
imp 17479 17498
imp 17499 89
imp 17492 17500
imp 17487 17501
all 17502
* 898 1
= 17504 5
imp 17505 89
all 17506
imp 17507 89
+ 903 5
= 17509 905
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 902 17514
imp 17515 89
imp 17508 17516
imp 912 17517
all 17518
all 17519
+ 949 5
= 17521 492
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 490 17526
imp 17527 89
imp 504 17528
imp 14172 17529
all 17530
all 17531
all 17532
spec 518 542 2336
spec 17533 394 17534
spec 17520 5 17535
spec 17503 1 17536
spec 17473 17475 17537
mp 558 17538 2336
= 16590 17294
imp 17540 89
all 17541
imp 17542 89
* 4921 549
s 17544
* 17545 142
s 17546
= 17459 17547
imp 17548 89
all 17549
imp 17550 89
* 17547 5
= 17459 17552
imp 17553 89
all 17554
imp 17555 89
imp 17551 17556
= 17488 17
imp 17558 89
all 17559
imp 17560 89
= 17488 69
imp 17562 89
all 17563
imp 17564 89
imp 17561 17565
all 17566
spec 279 1913 2336
spec 17567 17233 17568
spec 17557 17474 17569
* 6541 1
= 17571 17547
imp 17572 89
all 17573
imp 17574 89
imp 4656 17575
spec 17576 5 2336
mp 541 17577 2336
mp 17543 17570 17578
mp 17451 17539 17579
intro 17580
intro 17581
gen 17582
gen 17583
mp 17309 17447 17584
intro 17585
mp 17312 17318 17586
intro 17587
mp 17280 2336 17588
intro 17589
gen 17590
mp 17241 17262 17591
intro 17592
dne 17593
intro 17594
intro 17595
intro 17596
gen 17597
gen 17598
gen 17599
gen 17600
mp 582 17230 17601
intro 17602
mp 490 2336 2336
intro 17604
intro 17605
mp 498 2336 17606
intro 17607
dne 17608
mp 490 2336 17609
mp 496 2336 2336
intro 17611
intro 17612
mp 498 2336 17613
intro 17614
dne 17615
= 5919 17263
imp 17617 89
all 17618
imp 17619 89
= 16528 17
imp 17621 89
all 17622
+ 549 127
+ 14088 142
= 17624 17625
imp 17626 89
all 17627
imp 17628 89
* 8 14051
+ 17630 127
= 5919 17631
spec 17627 8 2336
* 18 14083
+ 17634 142
= 5687 17635
* 5 14051
+ 17637 127
refl 542
law 17639
subst 7094 542 17638 2336 17640
* 17 14083
+ 17642 142
+ 17643 1
= 17644 17635
* 14083 5
= 1 17646
refl 16528
law 17648
subst 17647 16528 17 2336 17649
subst 1501 17 16528 17650 6479
+ 17643 17646
= 17652 1
* 1 8047
* 5 8047
+ 6287 127
+ 17655 17656
+ 5 17657
+ 6216 17658
+ 17654 17659
+ 1 17660
= 1 17635
= 17635 1
+ 17655 6287
+ 5 17664
+ 6216 17665
+ 17654 17666
+ 1 17667
+ 17668 127
* 5 8109
* 17 8109
+ 17671 6292
+ 17 17672
+ 6222 17673
+ 17670 17674
+ 5 17675
+ 17676 142
= 17677 1
+ 17667 127
+ 1 17679
+ 17675 142
+ 5 17681
= 17682 8
= 17681 1
+ 17666 127
+ 17654 17685
+ 17674 142
+ 17670 17687
+ 17670 1
= 17688 17689
= 17687 1
+ 17665 127
+ 6216 17692
+ 17673 142
+ 6222 17694
= 17695 6227
= 17694 1
+ 17664 127
+ 5 17698
+ 17672 142
+ 17 17700
= 17701 25
+ 17672 1
+ 17671 6293
= 17703 17704
* 542 549
* 127 17706
+ 17707 5
+ 17708 1
+ 17707 8
= 17709 17710
all 17711
spec 23 17655 2336
spec 17712 6287 17713
spec 17705 127 17714
refl 17699
law 17716
subst 17702 17698 17657 17715 17717
+ 17673 1
+ 17 17703
= 17719 17720
spec 3810 17664 3811
spec 17721 127 17722
subst 17697 17699 17658 17718 17723
refl 17693
law 17725
subst 17696 17692 17658 17724 17726
+ 17674 1
+ 6222 17719
= 17728 17729
+ 9754 5
+ 17731 1
+ 9754 8
= 17732 17733
all 17734
spec 23 6216 2336
spec 17735 17665 17736
spec 17730 127 17737
subst 17691 17693 17659 17727 17738
refl 17686
law 17740
subst 17690 17685 17659 17739 17741
+ 17675 1
+ 17670 17728
= 17743 17744
* 17 17706
+ 17746 5
+ 17747 1
+ 17746 8
= 17748 17749
all 17750
spec 23 17654 2336
spec 17751 17666 17752
spec 17745 127 17753
subst 17684 17686 17660 17742 17754
refl 17680
law 17756
subst 17683 17679 17660 17755 17757
+ 17676 1
+ 5 17743
= 17759 17760
spec 22 17667 2834
spec 17761 127 17762
subst 17678 17680 17661 17758 17763
= 17635 6243
= 17634 1
+ 8047 394
+ 51 17767
* 13 17768
+ 8109 542
+ 51 17770
* 5737 17771
= 17772 1
+ 17654 6216
+ 1 17774
+ 17775 17665
+ 17670 6222
+ 5 17777
+ 17778 17673
= 17779 1
+ 17774 17665
+ 1 17781
+ 17777 17673
+ 5 17783
= 17784 8
+ 17777 1
+ 17670 6227
= 17786 17787
spec 17751 6216 17752
spec 17788 17665 17789
refl 17782
law 17791
subst 17785 17781 17667 17790 17792
+ 17778 1
+ 5 17786
= 17794 17795
spec 22 17774 2834
spec 17796 17665 17797
subst 17780 17782 17668 17793 17798
* 1 17768
* 5 17768
+ 17800 17801
* 5 17771
* 17 17771
+ 17803 17804
= 17805 1
+ 17775 17801
+ 17778 17804
= 17808 17794
= 17804 1
* 5 17767
+ 2616 17811
* 17 17770
+ 2618 17813
= 17814 1
+ 5 17811
+ 17 17813
= 17817 25
+ 8109 1
* 17 17819
+ 17671 70
= 17820 17821
spec 2640 8047 2641
spec 17822 394 17823
refl 17816
law 17825
subst 17818 17811 17664 17824 17826
+ 1 17813
= 17814 17828
refl 17812
law 17830
subst 17829 2616 5 2624 17831
subst 17815 17816 17665 17827 17832
spec 2636 17767 2642
subst 17810 17812 17665 17833 17834
refl 17807
law 17836
subst 17809 17801 17665 17835 17837
+ 1 17804
= 17805 17839
= 17803 1
* 1 17767
+ 52 17842
* 5 17770
+ 2616 17844
= 17845 1
+ 1 17842
+ 5 17844
= 17848 8
* 5 17819
+ 17670 59
= 17850 17851
spec 73 8047 12921
spec 17852 394 17853
refl 17847
law 17855
subst 17849 17842 17774 17854 17856
+ 1 17844
= 17845 17858
refl 17843
law 17860
subst 17859 52 1 12914 17861
subst 17846 17847 17775 17857 17862
spec 12920 17767 12922
subst 17841 17843 17775 17863 17864
refl 17802
law 17866
subst 17840 17800 17775 17865 17867
subst 17806 17807 17776 17838 17868
* 5737 1
+ 59 70
= 17870 17871
spec 80 1 2336
spec 79 5 17873
spec 17872 17768 17874
subst 17773 17802 17776 17869 17875
subst 17773 17776 17668 17799 17876
* 13 14051
* 5737 14083
= 17879 17870
= 14083 1
+ 17767 51
+ 17770 51
= 17883 1
+ 51 394
+ 8047 17885
+ 8109 246
+ 51 17819
= 17887 17888
+ 17706 8
+ 17706 1
+ 5 17891
= 17890 17892
all 17893
spec 34 8047 2336
spec 17894 51 17895
spec 17889 394 17896
+ 394 51
+ 8047 17898
+ 542 51
+ 8109 17900
= 17901 17819
spec 10084 51 10085
refl 17899
law 17904
subst 17902 17898 17885 17903 17905
+ 17770 1
+ 8109 5914
= 17907 17908
+ 17706 5
+ 17910 1
= 17911 17890
all 17912
spec 23 8047 2336
spec 17913 394 17914
spec 17909 51 17915
subst 17884 17899 17886 17906 17916
subst 17884 17886 17768 17897 17917
s 17767
= 1 17883
+ 17767 0
s 17921
+ 17770 0
s 17923
= 17924 208
add0 17767
law 17926
refl 17922
law 17928
subst 17925 17921 17767 17927 17929
addS 17767 0
law 17931
subst 17884 17922 17919 17930 17932
refl 17882
law 17934
subst 17920 17882 17919 17933 17935
= 14083 208
= 14082 1
* 12611 394
* 17885 542
= 17940 1
+ 394 8047
spec 10084 8047 10085
+ 1014 8047
+ 847 8109
+ 1 8109
= 17945 17946
spec 56 394 2336
refl 17944
law 17949
subst 17947 1014 394 17948 17950
* 17885 1
+ 55 1588
= 17952 17953
spec 2541 142 2542
spec 17954 394 17955
subst 17941 17944 17942 17951 17956
subst 17941 17942 17767 17943 17957
= 14082 6261
= 593 1
spec 6302 51 6303
= 1 17898
= 17898 1
+ 394 0
s 17964
= 17965 208
add0 142
law 17967
refl 12643
law 17969
subst 17966 6147 142 17968 17970
addS 142 0
law 17972
subst 17963 12643 591 17971 17973
refl 12639
law 17975
subst 17962 12639 591 17974 17976
subst 17960 12639 12611 17961 17977
refl 14050
law 17979
subst 17959 591 12611 17978 17980
subst 17938 17939 17767 17958 17981
refl 14051
law 17983
subst 17937 14050 17767 17982 17984
subst 17881 17919 17882 17936 17985
subst 17881 17882 17768 17918 17986
refl 17878
law 17988
subst 17880 14051 17768 17987 17989
= 17634 14088
refl 17630
law 17992
subst 17991 8 13 10447 17993
subst 17766 17878 17769 17990 17994
subst 17766 17769 17668 17877 17995
refl 17631
law 17997
subst 17765 17630 17668 17996 17998
subst 17663 17669 17661 17764 17999
subst 17662 17631 17661 18000 17998
+ 17658 17775
+ 6292 142
+ 17671 18003
+ 17 18004
+ 18005 17778
= 18006 1
+ 6216 17657
+ 17654 18008
+ 1 18009
+ 5 18010
+ 6222 18004
+ 17670 18012
+ 5 18013
+ 17 18014
= 18015 1
+ 5 18009
+ 1 18017
+ 17 18013
+ 5 18019
= 18020 8
= 18019 1
+ 5 18008
+ 17654 18023
+ 17 18012
+ 17670 18025
= 18026 17689
+ 17 6227
+ 6222 25
= 18028 18029
spec 3701 6216 3702
spec 18030 17657 18031
refl 18024
law 18033
subst 18027 18023 17659 18032 18034
+ 17 17689
+ 17670 25
= 18036 18037
spec 3701 17654 3702
spec 18038 18008 18039
subst 18022 18024 17660 18035 18040
refl 18018
law 18042
subst 18021 18017 17660 18041 18043
spec 3701 1 3702
spec 32 18009 18045
subst 18016 18018 17661 18044 18046
+ 17657 17775
+ 5 18048
+ 18004 17778
+ 17 18050
= 18051 25
= 18050 1
+ 6216 17656
+ 17654 18054
+ 1 18055
+ 17655 18056
+ 6222 18003
+ 17670 18058
+ 5 18059
+ 17671 18060
= 18061 1
+ 17655 18055
+ 1 18063
+ 17671 18059
+ 5 18065
= 18066 8
= 18065 1
+ 17655 18054
+ 17654 18069
+ 17671 18058
+ 17670 18071
= 18072 17689
+ 17671 6227
+ 17671 1
+ 6222 18075
= 18074 18076
+ 17707 1
+ 5 18078
= 17710 18079
all 18080
spec 34 17655 2336
spec 18081 6216 18082
spec 18077 17656 18083
refl 18070
law 18085
subst 18073 18069 18008 18084 18086
+ 17671 17689
+ 17670 18075
= 18088 18089
spec 18081 17654 18082
spec 18090 18054 18091
subst 18068 18070 18009 18087 18092
refl 18064
law 18094
subst 18067 18063 18009 18093 18095
+ 17671 8
+ 5 18075
= 18097 18098
spec 18081 1 18082
spec 18099 18055 18100
subst 18062 18064 18010 18096 18101
+ 17656 17775
+ 17655 18103
+ 18003 17778
+ 17671 18105
= 18106 18075
= 18105 1
+ 17654 6225
+ 1 18109
+ 6287 18110
+ 6222 142
+ 17670 18112
+ 5 18113
+ 6292 18114
= 18115 1
+ 6287 18109
+ 1 18117
+ 6292 18113
+ 5 18119
= 18120 8
= 18119 1
+ 6287 6225
+ 17654 18123
+ 6292 18112
+ 17670 18125
= 18126 17689
+ 6292 6227
+ 6222 6293
= 18128 18129
+ 9686 8
+ 9686 1
+ 5 18132
= 18131 18133
all 18134
spec 34 6287 2336
spec 18135 6216 18136
spec 18130 127 18137
refl 18124
law 18139
subst 18127 18123 18054 18138 18140
+ 6292 17689
+ 17670 6293
= 18142 18143
spec 18135 17654 18136
spec 18144 6225 18145
subst 18122 18124 18055 18141 18146
refl 18118
law 18148
subst 18121 18117 18055 18147 18149
+ 6292 8
+ 5 6293
= 18151 18152
spec 18135 1 18136
spec 18153 18109 18154
subst 18116 18118 18056 18150 18155
+ 127 17775
+ 6287 18157
+ 142 17778
+ 6292 18159
= 18160 6293
= 18159 1
+ 127 17774
+ 1 18163
+ 142 17777
+ 5 18165
= 18166 8
= 18165 1
+ 17654 6238
+ 17670 6240
= 18170 17689
refl 18169
law 18172
subst 18171 6238 6225 6246 18173
+ 142 17689
+ 17670 143
= 18175 18176
+ 394 8
+ 5 5889
= 18178 18179
all 18180
spec 34 127 2336
spec 18181 17654 18182
spec 18177 6216 18183
subst 18168 18169 18109 18174 18184
refl 18164
law 18186
subst 18167 18163 18109 18185 18187
spec 18181 1 18182
spec 6233 17774 18189
subst 18162 18164 18110 18188 18190
refl 18158
law 18192
subst 18161 18157 18110 18191 18193
+ 18003 1
+ 6292 143
= 18195 18196
+ 9686 5
+ 18198 1
= 18199 18131
all 18200
spec 23 6287 2336
spec 18201 127 18202
spec 18197 17775 18203
subst 18108 18158 18111 18194 18204
subst 18108 18111 18056 18156 18205
refl 18104
law 18207
subst 18107 18103 18056 18206 18208
+ 18004 1
+ 17671 18195
= 18210 18211
spec 17712 17656 17713
spec 18212 17775 18213
subst 18053 18104 18057 18209 18214
subst 18053 18057 18010 18102 18215
refl 18049
law 18217
subst 18052 18048 18010 18216 18218
+ 18005 1
+ 17 18210
= 18220 18221
spec 3810 17657 3811
spec 18222 17775 18223
subst 18007 18049 18011 18219 18224
subst 18007 18011 17661 18047 18225
+ 17658 16528
+ 18005 17646
= 18228 18220
= 17646 1
* 17768 1
* 17771 5
= 18232 1
* 17767 1
+ 55 18234
* 17770 5
+ 2586 18236
= 18237 1
+ 1 18234
+ 5 18236
= 18240 8
= 18236 1
+ 8323 1588
* 8109 5
+ 18244 2112
= 18245 1
+ 17654 1588
+ 17670 2112
= 18248 17689
refl 18247
law 18250
subst 18249 1588 6216 6264 18251
= 18245 10714
= 18244 1
* 142 6216
* 394 6222
= 18256 1
* 6499 394
* 6287 1
* 5 1588
= 18259 18260
spec 85 142 8392
spec 18261 394 18262
* 1620 394
* 1586 542
= 18265 6261
spec 8275 1 8276
refl 18264
law 18268
subst 18266 1620 6499 18267 18269
= 1 18265
spec 13212 1 13213
spec 8308 394 18272
subst 18271 18264 18255 18273 18269
subst 18257 18264 18258 18270 18274
subst 18257 18258 17654 18263 18275
* 394 2112
= 18277 1588
refl 8324
law 18279
subst 18278 1588 6216 6264 18280
* 8109 1
* 394 2114
= 18282 18283
spec 13212 394 13213
spec 18284 1 18285
subst 18254 8324 18255 18281 18286
subst 18254 18255 17654 18276 18287
refl 18243
law 18289
subst 18253 8323 17654 18288 18290
subst 18246 18247 17774 18252 18291
* 17770 1
+ 18282 2114
= 18293 18294
* 17910 1
* 17706 1
+ 18297 59
= 18296 18298
all 18299
spec 80 8047 2336
spec 18300 394 18301
spec 18295 1 18302
subst 18242 18243 17774 18292 18303
refl 18239
law 18305
subst 18241 18234 17774 18304 18306
+ 1 18236
= 18237 18308
refl 18235
law 18310
subst 18309 55 1 2712 18311
subst 18238 18239 17775 18307 18312
* 17771 1
+ 55 18293
= 18314 18315
spec 2541 17767 2542
spec 18316 1 18317
subst 18233 18235 17775 18313 18318
= 17646 64
subst 18320 14051 17768 17987 17649
subst 18230 18231 17775 18319 18321
refl 18227
law 18323
subst 18229 16528 17775 18322 18324
+ 1 17646
= 17652 18326
= 17643 1
= 17643 6243
= 17642 1
= 17642 70
refl 17637
law 18332
subst 18331 14051 17768 17987 18333
subst 18330 17801 17665 17835 18334
refl 17638
law 18336
subst 18329 17637 17665 18335 18337
subst 18328 17692 17658 17724 18338
+ 17638 16528
refl 18340
law 18341
subst 18327 17638 17658 18339 18342
subst 17653 18227 18002 18325 18343
subst 17653 18002 17661 18226 18344
subst 17653 17661 17631 18001 18345
subst 17645 16528 17 17651 18346
subst 17636 17638 542 17641 18347
mp 17632 17633 18348
intro 18349
mp 17629 2336 18350
intro 18351
gen 18352
mp 17623 2336 18353
intro 18354
dne 18355
mp 17620 2336 18356
intro 18357
gen 18358
mp 495 17616 18359
intro 18360
dne 18361
mp 509 17610 18362
intro 18363
intro 18364
intro 18365
gen 18366
gen 18367
gen 18368
gen 18369
gen 18370
mp 519 17603 18371
intro 18372
* 696 752
+ 127 18374
= 18375 1
* 1 6497
* 17 11654
* 1 18378
+ 17 929
+ 5 18380
+ 18379 18381
+ 8376 18382
+ 18377 18383
+ 64 18384
* 5 752
+ 18386 127
* 18387 591
+ 18388 17
= 1 18389
= 18389 1
+ 18379 18380
+ 8376 18392
+ 18377 18393
+ 64 18394
+ 18395 5
* 5 945
* 127 11702
* 5 18398
+ 127 6495
+ 18399 18400
+ 8279 18401
+ 18397 18402
+ 1069 18403
+ 18404 17
= 18405 1
+ 18394 5
+ 64 18407
+ 18403 17
+ 1069 18409
+ 1069 1
= 18410 18411
= 18409 1
+ 18393 5
+ 18377 18414
+ 18402 17
+ 18397 18416
+ 18397 1
= 18417 18418
= 18416 1
+ 18392 5
+ 8376 18421
+ 18401 17
+ 8279 18423
+ 8279 1
= 18424 18425
= 18423 1
+ 18380 5
+ 18379 18428
+ 18400 17
+ 18399 18430
+ 18399 1
= 18431 18432
= 18430 1
+ 5 929
+ 17 18435
+ 127 25
+ 17 128
= 18437 18438
spec 6234 5 6235
spec 18439 929 18440
+ 929 5
+ 17 18442
+ 6495 17
+ 127 18444
= 18445 128
+ 6495 1
+ 1 6495
= 18447 18448
spec 15 929 2336
spec 18449 5 18450
refl 18443
law 18452
subst 18446 18442 18435 18451 18453
+ 18400 1
+ 127 18447
= 18455 18456
spec 6254 929 6255
spec 18457 5 18458
subst 18434 18443 18436 18454 18459
subst 18434 18436 18381 18441 18460
refl 18429
law 18462
subst 18433 18428 18381 18461 18463
+ 18401 1
+ 18399 18455
= 18465 18466
* 142 11803
* 17 18468
+ 18469 5
+ 18470 1
+ 18469 8
= 18471 18472
all 18473
spec 23 18379 2336
spec 18474 18380 18475
spec 18467 5 18476
subst 18427 18429 18382 18464 18477
refl 18422
law 18479
subst 18426 18421 18382 18478 18480
+ 18402 1
+ 8279 18465
= 18482 18483
* 17 8047
+ 18485 5
+ 18486 1
+ 18485 8
= 18487 18488
all 18489
spec 23 8376 2336
spec 18490 18392 18491
spec 18484 5 18492
subst 18420 18422 18383 18481 18493
refl 18415
law 18495
subst 18419 18414 18383 18494 18496
+ 18403 1
+ 18397 18482
= 18498 18499
* 17 7963
+ 18501 5
+ 18502 1
+ 18501 8
= 18503 18504
all 18505
spec 23 18377 2336
spec 18506 18393 18507
spec 18500 5 18508
subst 18413 18415 18384 18497 18509
refl 18408
law 18511
subst 18412 18407 18384 18510 18512
+ 18404 1
+ 1069 18498
= 18514 18515
+ 18442 1
+ 929 8
= 18517 18518
all 18519
spec 23 64 2336
spec 18520 18394 18521
spec 18516 5 18522
subst 18406 18408 18385 18513 18523
= 18389 42
= 18388 1
+ 8376 17
+ 64 18527
* 18528 12609
+ 8279 127
+ 1069 18530
* 18531 12611
= 18532 1
+ 64 18377
+ 18534 18393
+ 1069 18397
+ 18536 1
+ 1069 18418
= 18537 18538
spec 18520 18377 18521
spec 18539 18393 18540
* 64 12609
* 18527 12609
+ 18542 18543
* 1069 12611
* 18530 12611
+ 18545 18546
= 18547 1
+ 18534 18543
+ 18536 18546
= 18550 18537
= 18546 1
+ 8376 18379
+ 18553 18380
+ 8279 18399
+ 18555 1
+ 8279 18432
= 18556 18557
spec 18490 18379 18491
spec 18558 18380 18559
* 8376 12609
* 17 12609
+ 18561 18562
* 8279 12611
* 127 12611
+ 18564 18565
= 18566 1
+ 18553 18562
+ 18555 18565
= 18569 18556
= 18565 1
+ 2618 929
* 127 51
+ 18573 6495
= 18574 18448
refl 18572
law 18576
subst 18575 2618 17 7818 18577
* 127 246
+ 18573 268
= 18579 18580
* 142 8
+ 761 1620
= 18582 18583
all 18584
spec 74 17 2336
spec 18585 51 18586
spec 18581 127 18587
subst 18571 18572 18380 18578 18588
refl 18568
law 18590
subst 18570 18562 18380 18589 18591
+ 1 18565
= 18566 18593
= 18564 1
* 8376 51
* 8376 127
+ 18596 18597
* 8279 51
* 8279 142
+ 18599 18600
= 18601 1
+ 8376 18597
+ 8279 18600
= 18604 18425
= 18600 1
* 929 127
* 1 18607
* 6495 142
* 5 18609
= 18610 59
spec 8444 127 8445
refl 18608
law 18613
subst 18611 18607 18378 18612 18614
* 8279 1
* 5 8442
= 18616 18617
spec 85 929 8392
spec 18618 127 18619
subst 18606 18608 18379 18615 18620
refl 18603
law 18622
subst 18605 18597 18379 18621 18623
+ 1 18600
= 18601 18625
spec 53 8376 2336
refl 18598
law 18628
subst 18626 18596 8376 18627 18629
subst 18602 18603 18553 18624 18630
* 8279 246
+ 18599 18616
= 18632 18633
* 18485 8
* 18485 5
* 18485 1
+ 18636 18637
= 18635 18638
all 18639
spec 74 8376 2336
spec 18640 51 18641
spec 18634 127 18642
subst 18595 18598 18553 18631 18643
refl 18563
law 18645
subst 18594 18561 18553 18644 18646
subst 18567 18568 18554 18592 18647
* 18530 1
+ 18616 268
= 18649 18650
* 18486 1
+ 18637 59
= 18652 18653
all 18654
spec 80 8376 2336
spec 18655 17 18656
spec 18651 12609 18657
subst 18552 18563 18554 18648 18658
subst 18552 18554 18393 18560 18659
refl 18549
law 18661
subst 18551 18543 18393 18660 18662
+ 1 18546
= 18547 18664
= 18545 1
* 64 51
* 64 127
+ 18667 18668
* 1069 51
* 1069 142
+ 18670 18671
= 18672 1
+ 64 18668
+ 1069 18671
= 18675 18411
* 1069 1
* 5 70
= 18677 18678
spec 85 5 8392
spec 18679 127 18680
refl 18674
law 18682
subst 18676 18668 18377 18681 18683
+ 1 18671
= 18672 18685
spec 53 64 2336
refl 18669
law 18688
subst 18686 18667 64 18687 18689
subst 18673 18674 18534 18684 18690
* 1069 246
+ 18670 18677
= 18692 18693
* 929 8
* 929 5
+ 18696 8414
= 18695 18697
all 18698
spec 74 64 2336
spec 18699 51 18700
spec 18694 127 18701
subst 18666 18669 18534 18691 18702
refl 18544
law 18704
subst 18665 18542 18534 18703 18705
subst 18548 18549 18535 18663 18706
* 18531 1
+ 18677 18649
= 18708 18709
* 18442 1
+ 8414 59
= 18711 18712
all 18713
spec 80 64 2336
spec 18714 18527 18715
spec 18710 12609 18716
subst 18533 18544 18535 18707 18717
subst 18533 18535 18395 18541 18718
* 18528 313
* 18531 591
= 18721 18708
refl 18720
law 18723
subst 18722 313 12609 12654 18724
* 1 591
= 18388 18726
= 18387 1
+ 64 8376
+ 18729 17
+ 1069 8279
+ 18731 1
+ 1069 18425
= 18732 18733
spec 18520 8376 18521
spec 18734 17 18735
= 18387 5687
= 18386 1
* 1 18435
* 5 25
+ 1069 59
= 18740 18741
spec 73 5 12921
spec 18742 929 18743
= 18386 59
= 752 1
= 752 42
refl 475
law 18748
subst 18747 378 929 6505 18749
subst 18746 18442 18435 18451 18750
refl 478
law 18752
subst 18745 475 18435 18751 18753
subst 18738 18739 18729 18744 18754
refl 479
law 18756
subst 18737 478 18729 18755 18757
subst 18728 18730 18528 18736 18758
refl 480
law 18760
subst 18727 479 18528 18759 18761
subst 18526 18720 18529 18725 18762
subst 18526 18529 18395 18719 18763
refl 481
law 18765
subst 18525 480 18395 18764 18766
subst 18391 18396 18385 18524 18767
subst 18390 481 18385 18768 18766
+ 18379 18435
+ 8376 18770
+ 18377 18771
+ 64 18772
+ 17 18773
+ 17 6495
+ 18399 18775
+ 8279 18776
+ 18397 18777
+ 1069 18778
+ 127 18779
= 18780 1
+ 17 18772
+ 64 18782
+ 127 18778
+ 1069 18784
= 18785 18411
= 18784 1
+ 17 18771
+ 18377 18788
+ 127 18777
+ 18397 18790
= 18791 18418
= 18790 1
+ 17 18770
+ 8376 18794
+ 127 18776
+ 8279 18796
= 18797 18425
= 18796 1
+ 18379 18436
+ 127 18775
+ 18399 18801
= 18802 18432
refl 18800
law 18804
subst 18803 18436 18381 18441 18805
+ 127 18432
+ 18399 128
= 18807 18808
spec 6234 18379 6235
spec 18809 18435 18810
subst 18799 18800 18382 18806 18811
refl 18795
law 18813
subst 18798 18794 18382 18812 18814
+ 127 18425
+ 8279 128
= 18816 18817
spec 6234 8376 6235
spec 18818 18770 18819
subst 18793 18795 18383 18815 18820
refl 18789
law 18822
subst 18792 18788 18383 18821 18823
+ 127 18418
+ 18397 128
= 18825 18826
spec 6234 18377 6235
spec 18827 18771 18828
subst 18787 18789 18384 18824 18829
refl 18783
law 18831
subst 18786 18782 18384 18830 18832
+ 127 18411
+ 1069 128
= 18834 18835
spec 6234 64 6235
spec 18836 18772 18837
subst 18781 18783 18385 18833 18838
= 18375 128
= 18374 1
+ 1 7787
+ 51 18842
* 18843 18435
+ 5 8005
+ 51 18845
* 18846 18775
= 18847 1
+ 18377 18553
+ 64 18849
+ 18435 18850
+ 18397 18555
+ 1069 18852
+ 18775 18853
= 18854 1
+ 18379 929
+ 8376 18856
+ 18377 18857
+ 64 18858
+ 5 18859
+ 18399 6495
+ 8279 18861
+ 18397 18862
+ 1069 18863
+ 17 18864
= 18865 1
+ 5 18858
+ 64 18867
+ 17 18863
+ 1069 18869
= 18870 18411
= 18869 1
+ 5 18857
+ 18377 18873
+ 17 18862
+ 18397 18875
= 18876 18418
= 18875 1
+ 5 18856
+ 8376 18879
+ 17 18861
+ 8279 18881
= 18882 18425
+ 17 18432
+ 18399 25
= 18884 18885
spec 3701 18379 3702
spec 18886 929 18887
refl 18880
law 18889
subst 18883 18879 18770 18888 18890
+ 17 18425
+ 8279 25
= 18892 18893
spec 3701 8376 3702
spec 18894 18856 18895
subst 18878 18880 18771 18891 18896
refl 18874
law 18898
subst 18877 18873 18771 18897 18899
+ 17 18418
+ 18397 25
= 18901 18902
spec 3701 18377 3702
spec 18903 18857 18904
subst 18872 18874 18772 18900 18905
refl 18868
law 18907
subst 18871 18867 18772 18906 18908
+ 17 18411
+ 1069 25
= 18910 18911
spec 3701 64 3702
spec 18912 18858 18913
subst 18866 18868 18773 18909 18914
+ 929 18850
+ 5 18916
+ 6495 18853
+ 17 18918
= 18919 25
= 18918 1
+ 929 18849
+ 64 18922
+ 6495 18852
+ 1069 18924
= 18925 18411
= 18924 1
+ 929 18553
+ 18377 18928
+ 6495 18555
+ 18397 18930
= 18931 18418
= 18930 1
+ 929 18379
+ 8376 18934
+ 6495 18399
+ 8279 18936
= 18937 18425
spec 18449 18379 18450
refl 18935
law 18940
subst 18938 18934 18856 18939 18941
+ 6495 18425
+ 8279 18447
= 18943 18944
+ 8047 8
+ 8047 1
+ 5 18947
= 18946 18948
all 18949
spec 34 929 2336
spec 18950 8376 18951
spec 18945 18379 18952
subst 18933 18935 18857 18942 18953
refl 18929
law 18955
subst 18932 18928 18857 18954 18956
+ 6495 18418
+ 18397 18447
= 18958 18959
spec 18950 18377 18951
spec 18960 18553 18961
subst 18927 18929 18858 18957 18962
refl 18923
law 18964
subst 18926 18922 18858 18963 18965
+ 6495 18411
+ 1069 18447
= 18967 18968
spec 18950 64 18951
spec 18969 18849 18970
subst 18921 18923 18859 18966 18971
refl 18917
law 18973
subst 18920 18916 18859 18972 18974
+ 18775 1
+ 17 18447
= 18976 18977
spec 3810 929 3811
spec 18978 18850 18979
subst 18855 18917 18860 18975 18980
subst 18855 18860 18773 18915 18981
* 51 18435
* 18842 18435
+ 18983 18984
* 51 18775
* 18845 18775
+ 18986 18987
= 18988 1
+ 18435 18984
+ 18775 18987
= 18991 18976
= 18987 1
+ 18377 18379
+ 18729 18994
+ 18397 18399
+ 18731 18996
= 18997 1
+ 8376 18994
+ 64 18999
+ 8279 18996
+ 1069 19001
= 19002 18411
+ 8279 18418
+ 18397 18425
= 19004 19005
+ 18485 1
+ 5 19007
= 18488 19008
all 19009
spec 34 8376 2336
spec 19010 18377 19011
spec 19006 18379 19012
refl 19000
law 19014
subst 19003 18999 18849 19013 19015
spec 18734 18994 18735
subst 18998 19000 18850 19016 19017
* 7787 18435
+ 18739 19019
* 5 18775
* 8005 18775
+ 19021 19022
= 19023 1
+ 18729 19019
+ 18731 19022
= 19026 18732
= 19022 1
* 7787 5
* 7787 929
+ 19029 19030
* 8005 17
* 8005 6495
+ 19032 19033
= 19034 1
+ 18377 19030
+ 18397 19033
= 19037 18418
= 19033 1
* 127 929
* 1 19040
* 142 6495
* 5 19042
= 19043 59
= 19042 1
* 378 127
* 751 142
= 19047 6499
refl 19046
law 19049
subst 19048 378 929 6505 19050
= 1 19047
* 142 268
= 8363 19053
spec 8309 17 8310
spec 19054 127 19055
subst 19052 19046 19040 19056 19050
subst 19045 19046 18607 19051 19057
subst 19045 18607 18378 18612 19058
refl 19041
law 19060
subst 19044 19040 18378 19059 19061
spec 8391 929 8393
subst 19039 19041 18379 19062 19063
refl 19036
law 19065
subst 19038 19030 18379 19064 19066
+ 1 19033
= 19034 19068
= 19032 1
* 1 163
* 5 161
= 19072 59
refl 19071
law 19074
subst 19073 163 6497 6502 19075
spec 8391 5 8393
subst 19070 19071 18377 19076 19077
refl 19031
law 19079
subst 19069 19029 18377 19078 19080
subst 19035 19036 18994 19067 19081
* 8005 25
+ 19032 8389
= 19083 19084
* 1787 8
* 1787 5
* 1787 1
+ 19087 19088
= 19086 19089
all 19090
spec 74 7787 2336
spec 19091 5 19092
spec 19085 929 19093
subst 19028 19031 18994 19082 19094
refl 19025
law 19096
subst 19027 19019 18994 19095 19097
+ 1 19022
= 19023 19099
refl 19020
law 19101
subst 19100 18739 18729 18744 19102
subst 19024 19025 18995 19098 19103
* 18845 1
+ 59 8389
= 19105 19106
spec 79 7787 17873
spec 19107 18435 19108
subst 18993 19020 18995 19104 19109
subst 18993 18995 18850 19018 19110
refl 18990
law 19112
subst 18992 18984 18850 19111 19113
+ 1 18987
= 18988 19115
= 18986 1
* 51 929
+ 2586 19118
* 51 6495
+ 2588 19120
= 19121 1
+ 5 19118
+ 17 19120
= 19124 25
spec 56 929 2336
refl 19123
law 19127
subst 19125 19118 929 19126 19128
+ 1 19120
= 19121 19130
refl 19119
law 19132
subst 19131 2586 5 2594 19133
subst 19122 19123 18435 19129 19134
* 51 25
+ 2588 55
= 19136 19137
spec 2849 5 2850
spec 19138 929 19139
subst 19117 19119 18435 19135 19140
refl 18985
law 19142
subst 19116 18983 18435 19141 19143
subst 18989 18990 18851 19114 19144
* 18846 1
+ 55 19105
= 19146 19147
spec 2541 18842 2542
spec 19148 18435 19149
subst 18848 18985 18851 19145 19150
subst 18848 18851 18773 18982 19151
* 18843 475
* 18846 752
= 19154 19146
refl 19153
law 19156
subst 19155 475 18435 18751 19157
* 1 752
= 18374 19159
= 696 1
+ 18842 51
+ 18845 51
= 19163 1
+ 51 7787
+ 1 19165
+ 5 246
= 19167 2761
spec 34 1 2336
spec 33 51 19169
spec 19168 7787 19170
+ 7787 51
+ 1 19172
+ 8005 51
+ 5 19174
= 19175 8
+ 8005 1
+ 1 8005
= 19177 19178
spec 15 7787 2336
spec 19179 51 19180
refl 19173
law 19182
subst 19176 19172 19165 19181 19183
+ 18845 1
+ 5 19177
= 19185 19186
spec 22 7787 2834
spec 19187 51 19188
subst 19164 19173 19166 19184 19189
subst 19164 19166 18843 19171 19190
s 18842
= 1 19163
+ 18842 0
s 19194
+ 18845 0
s 19196
= 19197 208
add0 18842
law 19199
refl 19195
law 19201
subst 19198 19194 18842 19200 19202
addS 18842 0
law 19204
subst 19164 19195 19192 19203 19205
refl 19162
law 19207
subst 19193 19162 19192 19206 19208
= 696 208
= 598 1
* 12609 1
* 12611 5
= 19213 1
+ 55 268
+ 2586 761
= 19216 1
+ 1 268
+ 5 761
= 19219 8
refl 19218
law 19221
subst 19220 268 7787 8398 19222
+ 1 761
= 19216 19224
refl 19215
law 19226
subst 19225 55 1 2712 19227
subst 19217 19218 18842 19223 19228
spec 12631 1 12632
subst 19214 19215 18842 19229 19230
= 598 64
refl 318
law 19233
subst 19232 313 12609 12654 19234
subst 19211 19212 18842 19231 19235
refl 474
law 19237
subst 19210 318 18842 19236 19238
subst 19161 19192 19162 19209 19239
subst 19161 19162 18843 19191 19240
refl 476
law 19242
subst 19160 474 18843 19241 19243
subst 18841 19153 18844 19158 19244
subst 18841 18844 18773 19152 19245
refl 477
law 19247
subst 18840 476 18773 19246 19248
subst 18376 18774 18385 18839 19249
subst 18376 18385 481 18769 19250
gen 19251
gen 19252
gen 19253
gen 19254
mp 486 18373 19255
intro 19256
imp 453 17237
all 19258
imp 19259 89
all 19260
imp 19261 89
imp 219 19262
all 19263
spec 19263 1 2336
mp 107 19265 12377
intro 19266
imp 317 17237
all 19268
imp 19269 89
all 19270
imp 19271 89
imp 409 19272
imp 19263 19273
all 19274
imp 3004 464
all 19276
imp 19277 89
all 19278
imp 19279 89
imp 112 19280
ind 19263
s 15316
* 19283 1
* 333 0
s 19285
= 19284 19286
imp 19287 89
all 19288
imp 19289 89
imp 3004 19290
all 19291
spec 19278 0 2336
mp 19292 19293 3036
intro 19294
intro 19295
mp 19281 19282 19296
spec 16487 5 16488
mp 117 19298 16490
mp 409 19299 2336
mp 219 2336 19300
* 14083 17
s 19302
= 17245 19303
imp 19304 89
all 19305
imp 19306 89
imp 6854 19307
all 19308
imp 19309 89
all 19310
imp 19311 89
* 414 5
= 19313 17416
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
* 544 5
= 19320 17427
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
imp 786 19327
imp 5888 19328
imp 16114 19329
imp 2086 19330
imp 15311 7078
imp 259 19332
all 19333
* 715 5
s 17459
= 19335 19336
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
all 19341
imp 19342 89
imp 409 19343
imp 8570 19344
imp 19334 19345
imp 4639 19346
all 19347
imp 393 7093
imp 259 19349
all 19350
* 6526 5
* 1043 1
s 19353
= 19352 19354
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
imp 409 19361
imp 405 19362
imp 19351 19363
imp 4694 19364
all 19365
all 19366
spec 430 127 2336
spec 19367 17 19368
spec 19348 17 19369
spec 19331 5 19370
mp 389 19371 2336
mp 401 19372 2336
mp 5884 19373 5933
mp 2046 19374 2336
* 17545 17
s 19376
= 17571 19377
imp 19378 89
all 19379
imp 19380 89
imp 6928 19381
all 19382
imp 19383 89
all 19384
imp 19385 89
* 6856 1
* 16376 17
s 19388
= 19387 19389
imp 19390 89
all 19391
imp 19392 89
imp 7465 19393
all 19394
imp 19395 89
all 19396
imp 19397 89
* 142 19377
+ 19399 17
* 17545 19400
s 19401
= 17571 19402
imp 19403 89
all 19404
imp 19405 89
imp 6928 19406
all 19407
* 17 17416
+ 19409 1
spec 19396 19410 2336
* 6526 1
= 19412 5
imp 19413 89
all 19414
imp 19415 89
s 17646
* 17294 19417
* 127 19417
+ 19419 5
* 14083 19420
s 19421
= 1 19402
* 17545 1
s 19424
* 142 19425
+ 19426 1
* 17545 19427
s 19428
* 17547 19425
= 19429 19430
* 16376 1
s 19432
* 5 19433
+ 19434 1
* 16376 19435
s 19436
* 16376 5
s 19438
* 19439 19433
= 19437 19440
all 19441
spec 441 14083 2336
spec 19442 127 19443
spec 19431 5 19444
refl 19422
law 19446
subst 19423 19422 19418 19445 19447
imp 3456 89
* 17547 19377
= 17571 19450
imp 19451 89
all 19452
imp 19453 89
* 16376 394
s 19455
= 19412 19456
imp 19457 89
all 19458
imp 19459 89
* 19456 5
= 19412 19461
imp 19462 89
all 19463
imp 19464 89
imp 19460 19465
= 17504 17
imp 19467 89
all 19468
imp 19469 89
= 17504 69
imp 19471 89
all 19472
imp 19473 89
imp 19470 19474
all 19475
* 208 542
s 19477
spec 279 19478 2336
spec 19476 17294 19479
spec 19466 19417 19480
= 19387 19456
imp 19482 89
all 19483
imp 19484 89
imp 4656 19485
spec 19486 1 2336
spec 224 142 12035
spec 281 142 6447
mp 6928 19489 2336
mp 15577 19488 19490
mp 19449 19491 2336
mp 760 19487 19492
mp 17575 19481 19493
mp 19454 2336 19494
intro 19495
* 16376 127
s 19497
* 19456 19498
= 19387 19499
imp 19500 89
all 19501
imp 19502 89
subst 1205 1 142 2336 2402
* 4921 720
s 19505
* 19506 1
= 19507 5
imp 19508 89
all 19509
imp 19510 89
* 19417 17294
= 1 19450
* 17547 1
* 1 17547
= 19514 19515
spec 66 17294 2336
spec 19516 19417 19517
refl 19418
law 19519
subst 19513 19418 19512 19518 19520
* 593 549
s 19522
* 19523 1
= 19524 19377
imp 19525 89
all 19526
imp 19527 89
= 19507 19498
imp 19529 89
all 19530
imp 19531 89
* 19498 5
= 19507 19533
imp 19534 89
all 19535
imp 19536 89
imp 19532 19537
* 6929 896
s 19539
* 19540 1
= 19541 17
imp 19542 89
all 19543
imp 19544 89
= 19541 69
imp 19546 89
all 19547
imp 19548 89
imp 19545 19549
all 19550
* 591 542
s 19552
spec 279 19553 2336
spec 19551 19417 19554
spec 19538 17294 19555
* 19553 17
= 19557 19417
spec 19526 17 2336
mp 19558 19559 2336
intro 19560
mp 19528 19556 19561
subst 19511 19512 19418 19521 19562
subst 19503 142 1 19504 19563
mp 19454 2336 19564
intro 19565
mp 19449 19496 19566
intro 19567
dne 19568
subst 19416 19418 19422 19448 19569
intro 19570
gen 19571
mp 19408 19411 19572
intro 19573
mp 19398 2336 19574
intro 19575
gen 19576
mp 19316 2336 19577
intro 19578
dne 19579
mp 19386 2336 19580
intro 19581
gen 19582
mp 19319 19375 19583
intro 19584
dne 19585
mp 19312 2336 19586
intro 19587
gen 19588
mp 19261 19301 19589
intro 19590
dne 19591
intro 19592
intro 19593
gen 19594
mp 19275 19297 19595
mp 19264 19267 19596
intro 19597
intro 19598
gen 19599
gen 19600
mp 473 19257 19601
intro 19602
* 17 12430
+ 19604 5
* 127 19605
s 19606
= 19607 1
* 5 1361
* 1 19609
+ 2606 1069
+ 19610 19611
+ 51 19612
s 378
* 19614 12430
= 1 19615
= 19615 1
+ 51 1069
+ 51 2606
* 19618 19619
+ 51 929
* 19621 12464
= 19622 1
+ 19610 1069
+ 19619 19624
* 5 18378
+ 19626 929
+ 12464 19627
= 19628 1
+ 2606 19624
+ 51 19630
+ 6497 19627
+ 51 19632
= 19633 246
+ 19626 1
+ 6497 19635
+ 6497 1
+ 19626 19637
= 19636 19638
+ 945 8
+ 5 12468
= 19640 19641
all 19642
spec 34 2606 2336
spec 19643 19610 19644
spec 19639 1069 19645
refl 19631
law 19647
subst 19634 19630 19612 19646 19648
+ 12464 1
+ 51 19637
= 19650 19651
spec 2763 2606 2764
spec 19652 19624 19653
subst 19629 19631 19613 19649 19654
* 51 19619
* 1069 19619
+ 19656 19657
* 51 12464
* 929 12464
+ 19659 19660
= 19661 1
+ 19619 19657
+ 12464 19660
= 19664 19650
= 19660 1
+ 1069 19610
+ 1 929
= 930 19668
spec 15 1069 2336
spec 19669 19610 19670
* 1069 2606
+ 18670 19672
* 929 51
* 929 6497
+ 19674 19675
= 19676 1
+ 1069 19672
+ 929 19675
= 19679 930
= 19675 1
* 1 1361
* 5 19682
* 5 11654
* 17 19684
= 19685 1
* 64 1361
spec 18679 1361 18680
* 59 1361
* 69 11654
* 1 11654
= 19690 19691
refl 19689
law 19693
subst 19692 59 64 7703 19694
= 1 19690
spec 8294 1 8295
spec 84 1361 19697
subst 19696 19689 19683 19698 19694
subst 19686 19689 19687 19695 19699
subst 19686 19687 19610 19688 19700
* 17 2606
* 5 19702
* 127 6497
* 17 19704
= 19705 70
= 19704 1
* 2606 17
spec 8421 17 8422
* 70 17
* 163 127
= 19711 7787
refl 19710
law 19713
subst 19712 70 2606 7904 19714
= 1 19711
spec 8293 17 8432
subst 19716 19710 19702 19717 19714
subst 19707 19710 19708 19715 19718
subst 19707 19708 19682 19709 19719
refl 19703
law 19721
subst 19706 19702 19682 19720 19722
spec 9758 2606 9759
subst 19681 19703 19683 19723 19724
subst 19681 19683 19610 19701 19725
refl 19678
law 19727
subst 19680 19672 19610 19726 19728
+ 1 19675
= 19676 19730
spec 53 1069 2336
refl 19673
law 19733
subst 19731 18670 1069 19732 19734
subst 19677 19678 19667 19729 19735
* 929 246
+ 19674 8414
= 19737 19738
* 6495 8
+ 8281 8442
= 19740 19741
all 19742
spec 74 1069 2336
spec 19743 51 19744
spec 19739 2606 19745
subst 19666 19673 19667 19736 19746
subst 19666 19667 19624 19671 19747
refl 19663
law 19749
subst 19665 19657 19624 19748 19750
+ 1 19660
= 19661 19752
= 19659 1
* 51 2606
+ 1233 19755
* 51 6497
+ 1233 19757
= 19758 1
+ 51 19755
+ 51 19757
= 19761 246
spec 56 2606 2336
refl 19760
law 19764
subst 19762 19755 2606 19763 19765
+ 1 19757
= 19758 19767
refl 19756
law 19769
subst 19768 1233 51 2524 19770
subst 19759 19760 19619 19766 19771
spec 3304 2606 3305
subst 19754 19756 19619 19772 19773
refl 19658
law 19775
subst 19753 19656 19619 19774 19776
subst 19662 19663 19625 19751 19777
* 19621 1
+ 55 8414
= 19779 19780
spec 2541 1069 2542
spec 19781 19619 19782
subst 19623 19658 19625 19778 19783
subst 19623 19625 19613 19655 19784
* 19618 432
* 19621 12430
= 19787 19779
= 12430 1
+ 2606 51
+ 1 6497
= 19637 19791
spec 15 2606 2336
spec 19792 51 19793
s 2606
= 1 12467
= 12467 1
+ 2606 0
s 19798
= 12483 208
add0 2606
law 19801
refl 19799
law 19803
subst 19800 19798 2606 19802 19804
addS 2606 0
law 19806
subst 19797 19799 19795 19805 19807
refl 19790
law 19809
subst 19796 19790 19795 19808 19810
= 12430 208
refl 432
law 19813
subst 19812 70 2606 7904 19814
subst 19789 19795 19790 19811 19815
subst 19789 19790 19619 19794 19816
refl 19786
law 19818
subst 19788 432 19619 19817 19819
* 1 12430
= 19615 19821
= 19614 1
+ 1069 51
spec 19669 51 19670
+ 929 51
= 1 19826
= 19826 1
+ 1069 0
s 19829
+ 929 0
s 19831
= 19832 208
add0 1069
law 19834
refl 19830
law 19836
subst 19833 19829 1069 19835 19837
addS 1069 0
law 19839
subst 19828 19830 1070 19838 19840
refl 19824
law 19842
subst 19827 19824 1070 19841 19843
= 19614 208
refl 437
law 19846
subst 19845 69 1069 7790 19847
subst 19823 1070 19824 19844 19848
subst 19823 19824 19618 19825 19849
refl 438
law 19851
subst 19822 437 19618 19850 19852
subst 19617 19786 19620 19820 19853
subst 19617 19620 19613 19785 19854
subst 19616 438 19613 19855 19852
+ 19612 51
+ 6497 929
+ 19626 19858
+ 19859 51
= 19860 1
+ 51 19611
+ 19610 19862
+ 19626 246
+ 51 19635
= 19864 19865
* 17 18398
+ 19867 8
+ 19867 1
+ 5 19869
= 19868 19870
all 19871
spec 34 19610 2336
spec 19872 51 19873
spec 19866 19611 19874
+ 19611 51
+ 19610 19876
+ 19858 51
+ 19626 19878
= 19879 19635
= 19878 1
+ 2606 19618
+ 6497 246
= 19883 19651
spec 19643 51 19644
spec 19884 1069 19885
+ 2606 19824
+ 6497 19826
= 19888 19637
refl 19887
law 19890
subst 19889 19824 19618 19825 19891
+ 19858 1
+ 6497 930
= 19893 19894
+ 945 5
+ 19896 1
= 19897 19640
all 19898
spec 23 2606 2336
spec 19899 1069 19900
spec 19895 51 19901
subst 19881 19887 19882 19892 19902
subst 19881 19882 19862 19886 19903
refl 19877
law 19905
subst 19880 19876 19862 19904 19906
+ 19859 1
+ 19626 19893
= 19908 19909
+ 19867 5
+ 19911 1
= 19912 19868
all 19913
spec 23 19610 2336
spec 19914 19611 19915
spec 19910 51 19916
subst 19861 19877 19863 19907 19917
subst 19861 19863 19613 19875 19918
s 19612
= 1 19860
+ 19612 0
s 19922
+ 19859 0
s 19924
= 19925 208
add0 19612
law 19927
refl 19923
law 19929
subst 19926 19922 19612 19928 19930
addS 19612 0
law 19932
subst 19861 19923 19920 19931 19933
refl 19857
law 19935
subst 19921 19857 19920 19934 19936
= 19607 208
= 19606 1
* 1 1069
+ 19940 5
+ 1 19941
* 17 19942
* 5 929
+ 19944 17
+ 5 19945
* 127 19946
= 19947 1
* 17 19941
+ 70 19949
* 127 19945
+ 163 19951
= 19952 1
+ 2606 19949
+ 6497 19951
= 19955 19637
= 19951 1
* 17 19940
+ 19958 69
* 127 19944
+ 19960 378
= 19961 1
+ 19610 69
+ 19626 378
= 19964 19635
refl 19963
law 19966
subst 19965 69 1069 7790 19967
+ 1 378
= 19961 19969
= 19960 1
* 17 1069
* 1 19972
* 5 19040
= 19974 59
= 19040 1
* 1069 17
spec 9758 17 9759
* 69 17
= 19046 7787
refl 19979
law 19981
subst 19980 69 1069 7790 19982
= 1 19046
spec 9768 17 9769
subst 19984 19979 19972 19985 19982
subst 19976 19979 19977 19983 19986
subst 19976 19977 19609 19978 19987
refl 19973
law 19989
subst 19975 19972 19609 19988 19990
* 2606 1069
spec 8421 1069 8422
* 70 1069
* 163 929
= 19995 8376
refl 19994
law 19997
subst 19996 70 2606 7904 19998
= 1 19995
spec 8293 1069 8432
subst 20000 19994 19958 20001 19998
subst 19971 19994 19992 19999 20002
subst 19971 19992 19973 19993 20003
subst 19971 19973 19610 19991 20004
refl 19959
law 20006
subst 19970 19958 19610 20005 20007
subst 19962 19963 19624 19968 20008
+ 19944 1
* 127 20010
+ 19960 268
= 20011 20012
spec 18585 19940 18586
spec 20013 5 20014
subst 19957 19959 19624 20009 20015
refl 19954
law 20017
subst 19956 19949 19624 20016 20018
+ 1 19951
= 19952 20020
refl 19950
law 20022
subst 20021 70 2606 7904 20023
subst 19953 19954 19630 20019 20024
spec 18585 1 18586
spec 2639 19941 20026
subst 19948 19950 19630 20025 20027
subst 19948 19630 19612 19646 20028
= 19606 268
= 19605 1
+ 19941 1
+ 19945 5
= 20033 1
+ 19940 13
+ 19944 8
+ 5 20010
= 20036 20037
* 17 6495
+ 20039 8
+ 20039 1
+ 5 20041
= 20040 20042
all 20043
spec 34 19940 2336
spec 20044 1 20045
spec 20038 5 20046
+ 19940 8
+ 19944 18
= 20049 20010
refl 20048
law 20051
subst 20050 8 13 10447 20052
+ 19945 1
+ 19944 25
= 20054 20055
+ 20039 5
+ 20057 1
= 20058 20040
all 20059
spec 23 19940 2336
spec 20060 5 20061
spec 20056 1 20062
subst 20034 20048 20035 20053 20063
subst 20034 20035 19942 20047 20064
= 19605 13
= 19604 1
* 5 19619
* 17 12464
= 20069 1
+ 5 19940
spec 3755 19940 3756
* 5 2606
+ 2616 20073
* 17 6497
+ 2618 20075
= 20076 1
+ 5 20073
+ 17 20075
= 20079 25
= 20075 1
* 64 17
spec 18679 17 18680
* 59 17
* 69 127
= 20085 7787
refl 20084
law 20087
subst 20086 59 64 7703 20088
= 1 20085
spec 84 17 19697
subst 20090 20084 20073 20091 20088
subst 20081 20084 20082 20089 20092
subst 20081 20082 19940 20083 20093
refl 20078
law 20095
subst 20080 20073 19940 20094 20096
+ 1 20075
= 20076 20098
refl 20074
law 20100
subst 20099 2616 5 2624 20101
subst 20077 20078 20071 20097 20102
spec 2636 2606 2642
subst 20070 20074 20071 20103 20104
subst 20070 20071 19941 20072 20105
= 19604 70
refl 433
law 20108
subst 20107 432 19619 19817 20109
subst 20067 20068 19941 20106 20110
refl 434
law 20112
subst 20066 433 19941 20111 20113
subst 20031 20032 19942 20065 20114
refl 435
law 20116
subst 20030 434 19942 20115 20117
subst 19939 19943 19612 20029 20118
refl 436
law 20120
subst 19938 435 19612 20119 20121
subst 19608 19920 19857 19937 20122
subst 19608 19857 19613 19919 20123
subst 19608 19613 438 19856 20124
gen 20125
gen 20126
gen 20127
mp 442 19603 20128
intro 20129
* 878 5
* 19553 1
s 20132
= 20131 20133
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
= 58 394
imp 20141 89
all 20142
spec 16113 208 2336
spec 250 1 2336
mp 250 20144 20145
spec 5736 127 5738
+ 208 5
= 20148 17
spec 451 5 2336
+ 6 17
= 20151 1
+ 51 13
+ 183 5
= 1 20154
= 20154 1
+ 3684 5
= 20157 1
+ 51 18
= 20159 246
refl 2761
law 20161
subst 20160 8 13 10447 20162
spec 3709 1 3710
subst 20158 2761 20153 20163 20164
= 20154 13
refl 7
law 20167
subst 20166 6 2537 3777 20168
subst 20156 2760 20153 20165 20169
subst 20155 7 20153 20170 20168
+ 246 5
spec 2762 5 12899
= 20151 42
refl 20148
law 20175
subst 20174 208 246 12328 20176
subst 20152 20172 20153 20173 20177
subst 20152 20153 7 20171 20178
subst 20152 7 17 2336 20179
mp 20149 20150 20180
intro 20181
mp 453 20147 20182
mp 11721 20183 2336
mp 786 20146 20184
* 6567 5
s 19524
= 20186 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
* 878 1
* 877 877
* 877 20196
s 20197
= 20195 20198
imp 20199 89
all 20200
= 246 877
imp 20202 89
all 20203
imp 20204 89
spec 376 410 2336
= 246 598
imp 20207 89
all 20208
imp 20209 89
imp 259 20210
imp 4392 20211
spec 266 183 2336
spec 20212 394 20213
mp 4388 20214 17394
mp 4639 20215 2336
mp 20205 20206 20216
* 14068 5
s 19507
= 20218 20219
imp 20220 89
all 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
* 591 6566
* 11976 20227
+ 20228 5
* 6567 20229
= 20230 20187
imp 20231 89
all 20232
imp 20233 89
* 313 877
* 10969 20235
+ 20236 1
spec 20224 20237 2336
* 878 20237
* 19553 20236
s 20240
= 20239 20241
spec 20232 20236 2336
= 20230 1
* 878 20236
+ 20245 20195
* 6567 20228
+ 20247 20186
= 20248 1
+ 20245 20198
* 6566 6566
* 6566 20251
s 20252
+ 20247 20253
= 20254 1
* 543 20236
s 20256
+ 20245 20257
* 913 20228
s 20259
+ 20247 20260
= 20261 1
+ 878 543
* 20263 20236
s 20264
+ 6567 913
* 20266 20228
s 20267
* 1 20228
s 20269
= 20268 20270
= 1 19523
= 19523 1
+ 313 183
* 20274 542
s 20275
+ 591 313
* 20277 549
s 20278
= 20279 1
+ 877 543
s 20281
= 1 20266
+ 6567 1
+ 6566 1
s 20285
= 20284 20286
spec 11 877 2336
spec 20287 543 20288
refl 20263
law 20290
subst 20283 20263 20282 20289 20291
= 20279 208
* 20277 1
+ 601 318
= 20294 20295
+ 593 5
* 20297 1
+ 16689 59
= 20298 20299
all 20300
spec 80 313 2336
spec 20301 183 20302
spec 20296 542 20303
refl 20276
law 20305
subst 20293 20275 20281 20304 20306
subst 20280 20282 20263 20292 20307
s 9637
= 19523 20309
+ 313 17
s 20311
= 1 20277
addS 313 17
law 20314
refl 20274
law 20316
subst 20313 20274 20312 20315 20317
= 593 208
+ 591 127
= 1 20320
refl 20311
law 20322
subst 20321 20311 142 2336 20323
refl 591
law 20325
subst 20319 142 20311 20324 20326
subst 17960 20312 20274 20318 20327
refl 19553
law 20329
subst 20310 591 20274 20328 20330
subst 20273 20276 20263 20308 20331
subst 20272 19553 20263 20332 20330
refl 20265
law 20334
subst 20271 20263 19553 20333 20335
+ 20245 20256
s 20337
+ 20247 20259
s 20339
= 20340 208
= 1 20267
* 20266 1
* 6567 1
* 913 1
+ 20344 20345
= 20343 20346
+ 14068 5
* 20348 1
* 14068 1
+ 20350 59
= 20349 20351
all 20352
spec 80 878 2336
spec 20353 543 20354
spec 20347 20236 20355
refl 20264
law 20357
subst 20342 20264 20337 20356 20358
refl 20338
law 20360
subst 20341 20337 20264 20359 20361
addS 20245 20256
law 20363
subst 20262 20338 20265 20362 20364
subst 20262 20265 20241 20336 20365
+ 20247 208
= 20254 20367
= 1 20259
= 20259 1
* 183 10969
* 542 20235
* 20371 20372
* 549 20227
* 1 20374
= 20375 20252
* 313 11976
= 1 20377
= 20377 1
* 313 15328
* 591 11967
= 20381 601
refl 20380
law 20383
subst 20382 15328 542 2336 20384
+ 19944 6497
+ 1069 20386
+ 5 20387
= 1 20381
= 20381 1
+ 5 1069
* 12609 20391
* 12611 18380
= 20393 1
+ 20391 20386
+ 18380 1
+ 17 930
= 20396 20397
spec 3810 1069 3811
spec 20398 20386 20399
* 51 20391
* 127 20391
+ 20401 20402
* 51 18380
* 142 18380
+ 20404 20405
= 20406 1
+ 20391 20402
+ 18380 20405
= 20409 20396
= 20405 1
+ 6497 19944
spec 12470 19944 12471
* 127 1069
+ 163 20414
* 142 929
+ 161 20416
= 20417 1
+ 6497 20414
+ 945 20416
= 20420 12468
= 20416 1
* 5 378
* 17 751
= 20424 70
refl 20423
law 20426
subst 20425 378 929 6505 20427
* 6497 17
spec 8290 17 8296
* 163 17
* 161 127
= 20432 7787
refl 20431
law 20434
subst 20433 163 6497 6502 20435
= 1 20432
spec 8305 17 8311
subst 20437 20431 20414 20438 20435
subst 20422 20431 20429 20436 20439
subst 20422 20429 20423 20430 20440
subst 20422 20423 19944 20428 20441
refl 20419
law 20443
subst 20421 20414 19944 20442 20444
+ 1 20416
= 20417 20446
refl 20415
law 20448
subst 20447 163 6497 6502 20449
subst 20418 20419 20412 20445 20450
* 142 25
+ 161 1620
= 20452 20453
* 394 8
+ 1586 1588
= 20455 20456
all 20457
spec 74 127 2336
spec 20458 5 20459
spec 20454 1069 20460
subst 20411 20415 20412 20451 20461
subst 20411 20412 20386 20413 20462
refl 20408
law 20464
subst 20410 20402 20386 20463 20465
+ 1 20405
= 20406 20467
= 20404 1
* 51 1069
+ 2586 20470
+ 2588 19118
= 20472 1
+ 5 20470
+ 17 19118
= 20475 25
spec 56 1069 2336
refl 20474
law 20478
subst 20476 20470 1069 20477 20479
+ 1 19118
= 20472 20481
refl 20471
law 20483
subst 20482 2586 5 2594 20484
subst 20473 20474 20391 20480 20485
spec 19138 1069 19139
subst 20469 20471 20391 20486 20487
refl 20403
law 20489
subst 20468 20401 20391 20488 20490
subst 20407 20408 20395 20466 20491
spec 12631 20391 12632
subst 20394 20403 20395 20492 20493
subst 20394 20395 20388 20400 20494
* 12609 15328
* 12611 11967
= 20497 12629
= 11967 1
* 3684 5
* 12609 17
= 20501 1
+ 2586 69
+ 2588 378
= 20504 1
+ 5 69
+ 17 378
= 20507 25
refl 20506
law 20509
subst 20508 69 1069 7790 20510
= 20504 19969
refl 20503
law 20513
subst 20512 2586 5 2594 20514
subst 20505 20506 20391 20511 20515
= 19212 19215
spec 2541 17 2542
spec 20517 5 20518
subst 20502 20503 20391 20516 20519
= 11967 2606
= 313 1
spec 5688 51 5689
= 1 12637
= 12637 1
= 12642 208
refl 3764
law 20527
subst 20526 3763 17 5566 20528
addS 17 0
law 20530
subst 20525 3764 183 20529 20531
refl 3758
law 20533
subst 20524 3758 183 20532 20534
subst 20522 3758 3684 20523 20535
refl 15328
law 20537
subst 20521 183 3684 20536 20538
subst 20499 20500 20391 20520 20539
refl 20496
law 20541
subst 20498 15328 20391 20540 20542
* 1 11967
= 20381 20544
subst 20545 313 12609 12654 20384
subst 20390 20496 20392 20543 20546
subst 20390 20392 20388 20495 20547
subst 20389 20380 20388 20548 20384
* 3684 12606
+ 17 945
* 12609 20551
= 20552 1
+ 1069 19944
+ 12606 20554
+ 929 20039
+ 20551 20556
= 20557 1
+ 6497 20554
+ 5 20559
+ 945 20556
+ 17 20561
= 20562 25
= 20561 1
+ 1069 20412
+ 945 20039
+ 929 20566
= 20567 930
refl 20565
law 20569
subst 20568 20412 20386 20413 20570
+ 945 930
+ 929 12468
= 20572 20573
+ 7963 8
+ 7963 1
+ 5 20576
= 20575 20577
all 20578
spec 34 6497 2336
spec 20579 1069 20580
spec 20574 19944 20581
subst 20564 20565 20387 20571 20582
refl 20560
law 20584
subst 20563 20559 20387 20583 20585
+ 20551 1
+ 17 12468
= 20587 20588
spec 3810 6497 3811
spec 20589 20554 20590
subst 20558 20560 20388 20586 20591
* 51 12606
* 17 12606
+ 20593 20594
* 51 20551
* 127 20551
+ 20596 20597
= 20598 1
+ 12606 20594
+ 20551 20597
= 20601 20587
= 20597 1
+ 69 20075
* 127 945
+ 378 20605
= 20606 1
+ 1069 20075
+ 929 20605
= 20609 930
= 20605 1
* 1069 127
spec 9758 127 9759
* 378 142
= 20614 6499
refl 20085
law 20616
subst 20615 69 1069 7790 20617
= 1 20614
spec 9768 127 9769
subst 20619 20085 20075 20620 20617
subst 20611 20085 20612 20618 20621
subst 20611 20612 19944 20613 20622
refl 20608
law 20624
subst 20610 20075 19944 20623 20625
+ 1 20605
= 20606 20627
refl 20604
law 20629
subst 20628 69 1069 7790 20630
subst 20607 20608 20554 20626 20631
* 127 25
+ 378 268
= 20633 20634
spec 18585 5 18586
spec 20635 6497 20636
subst 20603 20604 20554 20632 20637
refl 20600
law 20639
subst 20602 20594 20554 20638 20640
+ 1 20597
= 20598 20642
= 20596 1
+ 2586 19757
* 51 945
+ 2588 20646
= 20647 1
+ 5 19757
+ 17 20646
= 20650 25
spec 56 6497 2336
refl 20649
law 20653
subst 20651 19757 6497 20652 20654
+ 1 20646
= 20647 20656
refl 20645
law 20658
subst 20657 2586 5 2594 20659
subst 20648 20649 12606 20655 20660
spec 19138 6497 19139
subst 20644 20645 12606 20661 20662
refl 20595
law 20664
subst 20643 20593 12606 20663 20665
subst 20599 20600 20555 20641 20666
spec 20517 12606 20518
subst 20553 20595 20555 20667 20668
subst 20553 20555 20388 20592 20669
* 3684 10969
* 12609 11976
= 20672 19212
refl 20671
law 20674
subst 20673 10969 12606 12658 20675
* 1 11976
= 20377 20677
refl 20371
law 20679
subst 20678 183 3684 20536 20680
subst 20379 20671 20550 20676 20681
subst 20379 20550 20388 20670 20682
subst 20379 20388 20380 20549 20683
subst 20379 20380 877 20385 20684
subst 20378 20371 877 20685 20680
* 6566 1
= 20687 20252
= 1 20374
= 20374 1
* 542 313
* 20691 877
* 549 591
* 20693 6566
* 1 6566
= 20694 20695
spec 9638 313 9639
refl 20692
law 20698
subst 20696 20691 877 20697 20699
= 1 20694
* 20693 1
* 549 601
= 20702 20703
spec 9665 313 9666
spec 20704 877 20705
subst 20701 20692 20372 20706 20699
subst 20690 20692 20196 20700 20707
refl 20372
law 20709
subst 20689 20372 20196 20708 20710
refl 20197
law 20712
subst 20688 20196 20372 20711 20713
subst 20376 877 20371 20686 20714
* 11976 1
* 913 20716
* 20377 4671
= 20717 20718
* 6876 59
* 598 4730
= 20720 20721
all 20722
* 11468 59
* 15540 70
= 20724 20725
all 20726
all 20727
spec 384 183 2336
spec 20728 542 20729
spec 20723 10969 20730
spec 20719 20235 20731
subst 20370 20373 20197 20715 20732
refl 20256
law 20734
subst 20369 20256 20197 20733 20735
refl 20250
law 20737
subst 20368 20197 20256 20736 20738
subst 20255 20258 20241 20366 20739
+ 20247 1
= 20248 20741
refl 20246
law 20743
subst 20742 20195 20198 2336 20744
subst 20249 20250 20241 20740 20745
+ 20228 1
* 6567 20747
+ 20247 20344
= 20748 20749
* 14068 8
+ 20218 20350
= 20751 20752
all 20753
spec 74 878 2336
spec 20754 20236 20755
spec 20750 1 20756
subst 20244 20246 20241 20746 20757
mp 20242 20243 20758
intro 20759
mp 20234 20238 20760
intro 20761
mp 20226 2336 20762
intro 20763
gen 20764
mp 20201 20217 20765
intro 20766
dne 20767
mp 20194 2336 20768
intro 20769
gen 20770
mp 20143 20185 20771
intro 20772
dne 20773
mp 20140 2336 20774
intro 20775
gen 20776
mp 408 2336 20777
intro 20778
dne 20779
intro 20780
intro 20781
intro 20782
intro 20783
gen 20784
gen 20785
gen 20786
gen 20787
mp 431 20130 20788
intro 20789
* 751 69
= 20791 1
* 127 83
* 127 69
* 142 20794
= 20795 1
* 127 18678
* 161 163
= 1 20798
spec 8305 70 8311
refl 380
law 20801
subst 20799 380 20797 20800 20802
= 20795 1620
= 20794 1
* 17 163
= 1 20806
= 20806 1
= 20806 70
refl 18678
law 20810
subst 20809 70 2606 7904 20811
subst 20808 20073 19940 20094 20812
subst 20807 18678 19940 20813 20811
* 17 64
= 20414 1
* 1 69
= 20423 59
refl 20817
law 20819
subst 20818 69 1069 7790 20820
* 2606 5
spec 8421 5 8422
* 70 5
= 20431 2606
refl 20824
law 20826
subst 20825 70 2606 7904 20827
= 1 20431
spec 8293 5 8432
subst 20829 20824 20815 20830 20827
subst 20816 20824 20822 20828 20831
subst 20816 20822 20817 20823 20832
subst 20816 20817 19940 20821 20833
= 20794 268
refl 83
law 20836
subst 20835 59 64 7703 20837
subst 20805 20815 19940 20834 20838
subst 20805 19940 18678 20814 20839
refl 20793
law 20841
subst 20804 83 18678 20840 20842
subst 20796 20797 380 20803 20843
spec 19054 59 19055
subst 20792 20793 380 20844 20845
gen 20846
gen 20847
gen 20848
gen 20849
mp 385 20790 20850
intro 20851
* 17 1361
s 20853
= 10956 20854
imp 20855 89
all 20856
imp 20857 89
s 59
* 6 20859
= 20860 371
spec 20856 20859 2336
s 64
* 208 20863
* 1 11454
s 20865
= 20864 20866
* 6 5
s 20868
* 12793 20869
= 20870 1
+ 11454 20865
+ 11454 20872
+ 11454 20873
+ 1 20874
+ 1 20875
+ 1 20876
+ 51 20877
+ 51 20878
* 208 11927
s 20880
* 6 1243
s 20882
= 1 20883
= 20883 1
+ 20878 51
+ 369 370
+ 369 20887
+ 369 20888
+ 5 20889
+ 5 20890
+ 5 20891
+ 51 20892
+ 20893 51
= 20894 1
+ 20877 51
+ 51 20896
+ 20892 51
+ 51 20898
= 20899 246
= 20898 1
+ 51 20876
+ 1 20902
spec 19168 20876 19170
+ 20876 51
+ 1 20905
+ 20891 51
+ 5 20907
= 20908 8
= 20907 1
+ 51 20875
+ 1 20911
spec 19168 20875 19170
+ 20875 51
+ 1 20914
+ 20890 51
+ 5 20916
= 20917 8
= 20916 1
+ 51 20874
+ 1 20920
spec 19168 20874 19170
+ 20874 51
+ 1 20923
+ 20889 51
+ 5 20925
= 20926 8
= 20925 1
+ 51 20873
+ 11454 20929
+ 369 246
= 20931 13003
spec 12994 51 12995
spec 20932 20873 20933
+ 20873 51
+ 11454 20935
+ 20888 51
+ 369 20937
= 20938 1249
= 20937 1
+ 51 20872
+ 11454 20941
spec 20932 20872 20933
+ 20872 51
+ 11454 20944
+ 20887 51
+ 369 20946
= 20947 1249
= 20946 1
+ 51 20865
+ 11454 20950
spec 20932 20865 20933
+ 20865 51
+ 11454 20953
+ 370 51
+ 369 20955
= 20956 1249
+ 370 1
+ 1 370
= 20958 20959
spec 15 20865 2336
spec 20960 51 20961
refl 20954
law 20963
subst 20957 20953 20950 20962 20964
+ 20887 1
+ 369 20958
= 20966 20967
+ 1361 5
+ 20969 1
= 20970 12991
all 20971
spec 23 11454 2336
spec 20972 20865 20973
spec 20968 51 20974
subst 20949 20954 20951 20965 20975
subst 20949 20951 20941 20952 20976
refl 20945
law 20978
subst 20948 20944 20941 20977 20979
+ 20888 1
+ 369 20966
= 20981 20982
spec 20972 20872 20973
spec 20983 51 20984
subst 20940 20945 20942 20980 20985
subst 20940 20942 20929 20943 20986
refl 20936
law 20988
subst 20939 20935 20929 20987 20989
+ 20889 1
+ 369 20981
= 20991 20992
spec 20972 20873 20973
spec 20993 51 20994
subst 20928 20936 20930 20990 20995
subst 20928 20930 20920 20934 20996
refl 20924
law 20998
subst 20927 20923 20920 20997 20999
+ 20890 1
+ 5 20991
= 21001 21002
spec 22 20874 2834
spec 21003 51 21004
subst 20919 20924 20921 21000 21005
subst 20919 20921 20911 20922 21006
refl 20915
law 21008
subst 20918 20914 20911 21007 21009
+ 20891 1
+ 5 21001
= 21011 21012
spec 22 20875 2834
spec 21013 51 21014
subst 20910 20915 20912 21010 21015
subst 20910 20912 20902 20913 21016
refl 20906
law 21018
subst 20909 20905 20902 21017 21019
+ 20892 1
+ 5 21011
= 21021 21022
spec 22 20876 2834
spec 21023 51 21024
subst 20901 20906 20903 21020 21025
subst 20901 20903 20878 20904 21026
refl 20897
law 21028
subst 20900 20896 20878 21027 21029
+ 20893 1
+ 51 21021
= 21031 21032
spec 2763 20877 2764
spec 21033 51 21034
subst 20895 20897 20879 21030 21035
s 20878
= 1 20894
+ 20878 0
s 21039
+ 20893 0
s 21041
= 21042 208
add0 20878
law 21044
refl 21040
law 21046
subst 21043 21039 20878 21045 21047
addS 20878 0
law 21049
subst 20895 21040 21037 21048 21050
refl 20886
law 21052
subst 21038 20886 21037 21051 21053
= 20883 208
= 20882 1
* 246 12893
+ 5 369
+ 5 21058
+ 51 21059
* 2537 21060
= 21061 1
+ 1 20873
+ 12893 21063
+ 5 20888
+ 21060 21065
= 21066 1
+ 12892 21063
+ 51 21068
+ 21059 21065
+ 51 21070
= 21071 246
= 21070 1
+ 12891 21063
+ 1 21074
+ 21058 21065
+ 5 21076
= 21077 8
= 21076 1
+ 11454 21063
+ 1 21080
+ 369 21065
+ 5 21082
= 21083 8
spec 12990 20873 12996
refl 21081
law 21086
subst 21084 21080 20875 21085 21087
+ 21058 1
= 21089 12989
spec 22 11454 2834
spec 21090 21063 21091
subst 21079 21081 20876 21088 21092
refl 21075
law 21094
subst 21078 21074 20876 21093 21095
+ 21059 1
+ 5 21089
= 21097 21098
spec 22 12891 2834
spec 21099 21063 21100
subst 21073 21075 20877 21096 21101
refl 21069
law 21103
subst 21072 21068 20877 21102 21104
+ 21060 1
+ 51 21097
= 21106 21107
spec 2763 12892 2764
spec 21108 21063 21109
subst 21067 21069 20878 21105 21110
* 51 12893
* 1 12893
+ 21112 21113
* 51 21060
* 5 21060
+ 21115 21116
= 21117 1
+ 12893 21113
+ 21060 21116
= 21120 21106
= 21116 1
* 1 12892
+ 52 21123
* 5 21059
+ 2616 21125
= 21126 1
+ 1 21123
+ 5 21125
= 21129 8
= 21125 1
* 1 12891
+ 11454 21132
* 5 21058
+ 369 21134
= 21135 1249
* 5 8
+ 369 59
= 21137 21138
spec 73 1 12921
spec 21139 11454 21140
refl 21133
law 21142
subst 21136 21132 20872 21141 21143
spec 21139 12891 21140
subst 21131 21133 20873 21144 21145
refl 21128
law 21147
subst 21130 21123 20873 21146 21148
+ 1 21125
= 21126 21150
refl 21124
law 21152
subst 21151 52 1 12914 21153
subst 21127 21128 21063 21149 21154
spec 12920 12892 12922
subst 21122 21124 21063 21155 21156
refl 21119
law 21158
subst 21121 21113 21063 21157 21159
+ 1 21116
= 21117 21161
= 21115 1
* 51 12892
+ 1233 21164
* 51 21059
+ 1233 21166
= 21167 1
+ 51 21164
+ 51 21166
= 21170 246
= 21166 1
* 51 12891
+ 55 21173
* 51 21058
+ 2586 21175
= 21176 1
+ 1 21173
+ 5 21175
= 21179 8
= 21175 1
* 51 11454
+ 55 21182
* 51 369
+ 2586 21184
= 21185 1
+ 1 21182
+ 5 21184
= 21188 8
spec 56 11454 2336
refl 21187
law 21191
subst 21189 21182 11454 21190 21192
+ 1 21184
= 21185 21194
refl 21183
law 21196
subst 21195 55 1 2712 21197
subst 21186 21187 12891 21193 21198
spec 2848 11454 2851
subst 21181 21183 12891 21199 21200
refl 21178
law 21202
subst 21180 21173 12891 21201 21203
+ 1 21175
= 21176 21205
refl 21174
law 21207
subst 21206 55 1 2712 21208
subst 21177 21178 12892 21204 21209
spec 2848 12891 2851
subst 21172 21174 12892 21210 21211
refl 21169
law 21213
subst 21171 21164 12892 21212 21214
+ 1 21166
= 21167 21216
refl 21165
law 21218
subst 21217 1233 51 2524 21219
subst 21168 21169 12893 21215 21220
spec 3304 12892 3305
subst 21163 21165 12893 21221 21222
refl 21114
law 21224
subst 21162 21112 12893 21223 21225
subst 21118 21119 21064 21160 21226
spec 2540 12893 12948
subst 21062 21114 21064 21227 21228
subst 21062 21064 20878 21111 21229
* 246 11927
* 2537 1243
= 21232 2538
refl 21231
law 21234
subst 21233 11927 12893 12964 21235
* 1 1243
= 20882 21237
refl 20880
law 21239
subst 21238 208 246 12328 21240
subst 21056 21231 21057 21236 21241
subst 21056 21057 20878 21230 21242
refl 20881
law 21244
subst 21055 20880 20878 21243 21245
subst 20885 21037 20886 21054 21246
subst 20885 20886 20879 21036 21247
subst 20884 20881 20879 21248 21245
+ 51 12891
* 2758 21250
+ 51 2537
+ 51 21058
* 21252 21253
= 21254 1
+ 1 21063
+ 51 21256
+ 21250 21257
+ 5 21065
+ 51 21259
+ 21253 21260
= 21261 1
+ 12891 21257
+ 51 21263
+ 21058 21260
+ 51 21265
= 21266 246
= 21265 1
+ 11454 21257
+ 1 21269
+ 369 21260
+ 5 21271
= 21272 8
= 21271 1
+ 11454 21256
+ 51 21275
+ 369 21259
+ 51 21277
= 21278 246
= 21277 1
spec 12990 21063 12996
subst 21280 21081 20876 21088 21281
refl 21276
law 21283
subst 21279 21275 20876 21282 21284
spec 20932 21256 20933
subst 21274 21276 20902 21285 21286
refl 21270
law 21288
subst 21273 21269 20902 21287 21289
spec 21090 21257 21091
subst 21268 21270 20903 21290 21291
subst 21268 20903 20878 20904 21292
refl 21264
law 21294
subst 21267 21263 20878 21293 21295
+ 21253 1
+ 51 21089
= 21297 21298
spec 2763 12891 2764
spec 21299 21257 21300
subst 21262 21264 20879 21296 21301
* 51 21250
* 246 21250
+ 21303 21304
* 51 21253
* 2537 21253
+ 21306 21307
= 21308 1
+ 21250 21304
+ 21253 21307
= 21311 21297
= 21307 1
+ 1 20872
+ 21250 21314
+ 5 20887
+ 21253 21316
= 21317 1
+ 12891 21314
+ 51 21319
+ 21058 21316
+ 51 21321
= 21322 246
= 21321 1
+ 11454 21314
+ 1 21325
+ 369 21316
+ 5 21327
= 21328 8
spec 12990 20872 12996
refl 21326
law 21331
subst 21329 21325 21063 21330 21332
spec 21090 21314 21091
subst 21324 21326 21256 21333 21334
refl 21320
law 21336
subst 21323 21319 21256 21335 21337
spec 21299 21314 21300
subst 21318 21320 21257 21338 21339
* 1 21250
+ 21303 21341
* 5 21253
+ 21306 21343
= 21344 1
+ 21250 21341
+ 21253 21343
= 21347 21297
= 21343 1
+ 52 21132
+ 2616 21134
= 21351 1
+ 1 21132
+ 5 21134
= 21354 8
refl 21353
law 21356
subst 21355 21132 20872 21141 21357
+ 1 21134
= 21351 21359
refl 21350
law 21361
subst 21360 52 1 12914 21362
subst 21352 21353 21314 21358 21363
spec 12920 12891 12922
subst 21349 21350 21314 21364 21365
refl 21346
law 21367
subst 21348 21341 21314 21366 21368
+ 1 21343
= 21344 21370
= 21306 1
+ 1233 21173
+ 1233 21175
= 21374 1
+ 51 21173
+ 51 21175
= 21377 246
refl 21376
law 21379
subst 21378 21173 12891 21201 21380
= 21374 21205
refl 21373
law 21383
subst 21382 1233 51 2524 21384
subst 21375 21376 21250 21381 21385
spec 3304 12891 3305
subst 21372 21373 21250 21386 21387
refl 21342
law 21389
subst 21371 21303 21250 21388 21390
subst 21345 21346 21315 21369 21391
spec 2540 21250 12948
subst 21313 21342 21315 21392 21393
subst 21313 21315 21257 21340 21394
refl 21310
law 21396
subst 21312 21304 21257 21395 21397
+ 1 21307
= 21308 21399
refl 21305
law 21401
subst 21400 21303 21250 21388 21402
subst 21309 21310 21258 21398 21403
* 21252 1
+ 55 2538
= 21405 21406
spec 2541 246 2542
spec 21407 21250 21408
subst 21255 21305 21258 21404 21409
subst 21255 21258 20879 21302 21410
* 208 1
s 21412
* 2758 21413
* 21252 20869
= 21415 21405
= 20869 1
+ 12891 51
+ 21058 51
= 21419 1
+ 1 12966
spec 19168 11454 19170
+ 1 13011
+ 5 13013
= 21424 8
refl 21423
law 21426
subst 21425 13011 12966 13012 21427
spec 21090 51 21091
subst 21420 21423 21421 21428 21429
subst 21420 21421 21250 21422 21430
s 12891
= 1 21419
+ 12891 0
s 21434
+ 21058 0
s 21436
= 21437 208
add0 12891
law 21439
refl 21435
law 21441
subst 21438 21434 12891 21440 21442
addS 12891 0
law 21444
subst 21420 21435 21432 21443 21445
refl 21418
law 21447
subst 21433 21418 21432 21446 21448
= 20869 208
= 20868 1
* 246 1
* 2537 5
= 21453 1
+ 55 11454
+ 2586 369
= 21456 12912
refl 21455
law 21458
subst 21457 55 1 2712 21459
spec 2540 1 12948
subst 21454 21455 12891 21460 21461
= 20868 64
refl 21412
law 21464
subst 21463 208 246 12328 21465
subst 21451 21452 12891 21462 21466
refl 21413
law 21468
subst 21450 21412 12891 21467 21469
subst 21417 21432 21418 21449 21470
subst 21417 21418 21250 21431 21471
refl 21414
law 21473
subst 21416 21413 21250 21472 21474
* 1 20869
= 20870 21476
s 208
= 12793 1
+ 246 51
+ 2537 51
= 21481 1
+ 51 3333
+ 51 3754
= 21484 246
refl 21483
law 21486
subst 21485 3333 246 12305 21487
spec 2762 51 12899
subst 21482 21483 2758 21488 21489
s 246
= 1 21481
+ 246 0
s 21493
+ 2537 0
s 21495
= 21496 208
add0 246
law 21498
refl 21494
law 21500
subst 21497 21493 246 21499 21501
addS 246 0
law 21503
subst 21482 21494 21491 21502 21504
refl 21480
law 21506
subst 21492 21480 21491 21505 21507
= 12793 208
refl 21478
law 21510
subst 21509 208 246 12328 21511
subst 21479 21491 21480 21508 21512
subst 21479 21480 2758 21490 21513
* 21478 21413
refl 21515
law 21516
subst 21477 21478 2758 21514 21517
subst 20871 21414 21251 21475 21518
subst 20871 21251 20879 21411 21519
subst 20871 20879 20881 21249 21520
subst 20867 208 5 10955 21521
mp 20861 20862 21522
intro 21523
mp 20858 2336 21524
intro 21525
gen 21526
mp 211 10948 21527
intro 21528
dne 21529
intro 21530
gen 21531
mp 377 20852 21532
intro 21533
spec 213 1 2336
mp 207 21535 9283
intro 21536
gen 21537
mp 368 21534 21538
intro 21539
imp 346 89
all 21541
= 16508 17
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
imp 646 21547
imp 21548 89
imp 21549 89
all 21550
imp 21551 89
* 208 5
spec 330 21553 2336
spec 21552 17 21554
imp 654 89
all 21556
imp 21557 89
spec 21556 1 2336
imp 16515 654
* 411 1
+ 21561 5
= 21562 542
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
imp 1032 21567
imp 21568 89
imp 21569 1041
all 21570
= 339 549
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
imp 337 21576
imp 21577 89
= 549 348
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
imp 337 21583
imp 21584 89
imp 21578 21585
all 21586
all 21587
spec 359 127 2336
spec 21588 17 21589
spec 21571 5 21590
spec 21560 1 21591
mp 346 21592 2336
mp 355 21559 21593
intro 21594
mp 21558 2336 21595
intro 21596
gen 21597
mp 21542 21555 21598
intro 21599
dne 21600
gen 21601
gen 21602
gen 21603
mp 366 21540 21604
intro 21605
mp 345 2336 16638
intro 21607
dne 21608
mp 337 2336 21609
mp 343 2336 2336
intro 21611
intro 21612
mp 345 2336 21613
intro 21614
dne 21615
spec 494 1 2336
= 1 16651
subst 21618 339 142 2336 16659
subst 4938 339 348 16660 21619
mp 349 21617 21620
intro 21621
mp 496 2336 21622
intro 21623
gen 21624
mp 342 21616 21625
intro 21626
dne 21627
mp 352 21610 21628
intro 21629
intro 21630
gen 21631
gen 21632
gen 21633
gen 21634
mp 360 21606 21635
intro 21636
= 319 183
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 317 21642
imp 21643 89
imp 21644 89
all 21645
imp 21646 89
imp 329 21647
all 21648
= 10957 0
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
imp 2990 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
ind 329
+ 58 0
= 21661 0
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
imp 250 21666
imp 21667 89
spec 21657 0 2336
mp 250 2336 20145
* 208 0
+ 21671 0
= 21672 0
spec 21663 0 2336
* 6 0
+ 21675 0
= 21676 1
mul0 208
law 21678
add0 21671
law 21680
subst 21677 21671 0 21679 21681
mp 21673 21674 21682
intro 21683
mp 21665 21670 21684
intro 21685
mp 21668 21669 21686
intro 21687
mp 21659 21660 21688
+ 601 5
= 21690 313
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
imp 6854 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
mp 323 2336 2336
intro 21701
intro 21702
mp 325 2336 21703
intro 21704
dne 21705
+ 16689 5
= 21707 591
imp 21708 89
all 21709
imp 21710 89
imp 21711 89
imp 6928 21712
imp 21713 89
imp 21714 89
all 21715
imp 21716 89
= 6 313
imp 21718 89
= 12727 591
imp 21720 89
all 21721
imp 21722 89
+ 601 183
= 21724 313
imp 21725 89
all 21726
imp 21727 89
imp 21728 89
imp 21723 21729
imp 21730 89
spec 21715 6 2336
imp 3753 89
imp 21733 12823
imp 3022 21734
spec 225 6 2336
spec 21735 313 21736
mp 13319 21737 2336
mp 21719 21738 2336
mp 21723 2336 21739
+ 318 6
= 21741 183
spec 21726 1 2336
+ 598 183
= 21744 1
s 319
s 16681
= 21747 208
refl 21746
law 21749
subst 21748 319 17 2336 21750
addS 318 5
law 21752
subst 21745 21746 183 21751 21753
mp 21742 21743 21754
intro 21755
mp 21728 21740 21756
intro 21757
mp 21731 21732 21758
intro 21759
mp 21717 2336 21760
intro 21761
+ 601 0
= 21763 313
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
imp 4392 21768
imp 21769 89
spec 21715 0 2336
spec 250 127 2336
mp 4392 2336 21772
* 313 208
+ 21774 0
= 21775 183
spec 21765 208 2336
+ 17095 0
= 21778 1
+ 318 313
= 16941 1
+ 64 1
+ 64 183
= 21782 21783
= 1 591
= 1 183
refl 6
law 21787
subst 21786 6 313 2336 21788
refl 313
law 21790
subst 21785 313 6 21789 21791
+ 58 6
refl 21793
law 21794
subst 21784 6 313 21792 21795
subst 21781 21741 183 21754 21796
mulS 313 1
law 21798
add0 21774
law 21800
subst 21779 21774 21780 21799 21801
subst 21779 21780 183 21797 21802
mp 21776 21777 21803
intro 21804
mp 21767 21773 21805
intro 21806
mp 21770 21771 21807
intro 21808
mp 21717 2336 21809
intro 21810
mp 21719 21762 21811
intro 21812
dne 21813
mp 21717 2336 21814
intro 21815
gen 21816
mp 322 21706 21817
intro 21818
dne 21819
intro 21820
mp 325 2336 16832
intro 21822
dne 21823
mp 317 21821 21824
mp 21700 2336 21825
intro 21826
gen 21827
mp 328 2336 21828
intro 21829
dne 21830
intro 21831
gen 21832
mp 21649 21689 21833
gen 21834
mp 331 21637 21835
intro 21836
imp 12828 298
imp 259 21838
all 21839
imp 21840 302
imp 21841 89
imp 21842 89
imp 259 21843
imp 21844 89
imp 21845 89
all 21846
imp 21847 89
imp 310 21848
all 21849
imp 1479 298
imp 259 21851
all 21852
imp 21853 215
imp 21854 89
imp 21855 89
imp 259 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
ind 310
= 59 183
imp 21863 89
all 21864
imp 21865 89
imp 1479 21866
imp 259 21867
all 21868
imp 117 89
imp 21869 21870
imp 21871 89
imp 21872 89
imp 250 21873
imp 21874 89
spec 21859 208 2336
= 246 0
imp 21877 89
all 21878
imp 21879 89
spec 196 0 2336
spec 4401 1 4402
spec 4400 0 21882
mp 259 21883 2336
mp 1479 21884 2336
mp 21880 21881 21885
intro 21886
dne 21887
intro 21888
intro 21889
gen 21890
mp 21869 2336 21891
mp 117 21892 16490
intro 21893
mp 21872 21670 21894
intro 21895
mp 21875 21876 21896
intro 21897
mp 21861 21862 21898
= 8 591
imp 21900 89
all 21901
imp 21902 89
imp 21903 298
imp 259 21904
all 21905
imp 21906 11756
imp 21907 89
imp 21908 89
imp 259 21909
imp 21910 89
imp 21911 89
all 21912
imp 21913 89
* 5 183
= 246 21915
imp 21916 89
all 21917
imp 21918 89
* 17 313
= 59 21920
imp 21921 89
all 21922
imp 21923 89
imp 12828 21924
imp 259 21925
all 21926
= 128 21915
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 21927 21932
imp 21933 89
imp 21934 89
imp 21919 21935
imp 21936 89
spec 21912 12958 2336
spec 266 1 2336
spec 265 6 21939
mp 259 21940 2336
spec 250 5 2336
mp 10910 21941 21942
mp 21919 2336 21943
imp 21786 89
spec 7803 183 7805
imp 393 446
imp 259 21947
spec 21948 1 2336
mp 259 21949 2336
spec 281 17 6447
spec 224 183 12035
mp 12828 21952 2336
mp 21945 21953 2336
mp 317 21951 21954
mp 294 21950 21955
mp 298 21946 21956
mp 21924 2336 21957
intro 21958
= 64 21915
spec 21922 5 2336
= 2606 21920
subst 1205 1 183 2336 2402
* 1 313
= 318 21964
spec 66 183 2336
spec 21965 5 21966
subst 21962 183 1 21963 21967
mp 21960 21961 21968
intro 21969
mp 21924 2336 21970
intro 21971
mp 21945 21959 21972
intro 21973
dne 21974
intro 21975
intro 21976
gen 21977
mp 21927 2336 21978
= 8 21915
imp 21980 89
all 21981
imp 21982 89
spec 12106 1 12107
spec 5827 12958 21984
mp 136 21985 2336
spec 289 1 2336
spec 288 6 21987
mp 10910 21988 21942
mp 21983 21986 21989
mp 21931 21979 21990
intro 21991
mp 21934 21944 21992
intro 21993
mp 21937 21938 21994
intro 21995
intro 21996
mp 136 2336 2336
intro 21998
intro 21999
mp 303 2336 22000
intro 22001
dne 22002
mp 136 21997 22003
intro 22004
mp 301 2336 2336
intro 22006
intro 22007
mp 303 2336 22008
intro 22009
dne 22010
mp 301 22005 22011
intro 22012
mp 304 2336 2336
intro 22014
intro 22015
mp 306 2336 22016
intro 22017
dne 22018
mp 304 22013 22019
intro 22020
mp 306 2336 15985
intro 22022
dne 22023
mp 259 22021 22024
intro 22025
mp 307 22026 2336
mp 21914 2336 22027
intro 22028
gen 22029
mp 309 2336 22030
intro 22031
dne 22032
intro 22033
gen 22034
mp 21850 21899 22035
gen 22036
mp 312 21837 22037
intro 22038
+ 2618 1
= 22040 69
imp 22041 89
all 22042
imp 22043 89
= 25 2618
imp 22045 89
all 22046
imp 22047 89
= 128 18573
imp 22049 89
all 22050
imp 22051 89
+ 18573 1
= 22053 5
imp 22054 89
all 22055
imp 22056 89
imp 22057 136
imp 22052 22058
spec 5828 2616 5829
spec 22059 59 22060
= 5 2616
spec 17195 2616 17196
= 1 2618
refl 2616
law 22065
subst 22064 2616 5 2624 22066
mp 22062 22063 22067
mp 22048 22061 22068
= 22053 163
imp 22070 89
all 22071
imp 22072 89
imp 259 22073
imp 5884 22074
= 162 761
imp 22076 89
all 22077
imp 22078 89
imp 123 22079
imp 5888 22080
all 22081
spec 11750 5 11751
spec 22082 51 22083
spec 22075 1 22084
mp 8473 22085 8495
mp 259 22086 2336
mp 22044 22069 22087
intro 22088
gen 22089
gen 22090
mp 290 22039 22091
intro 22092
+ 3758 1
= 22094 3754
imp 22095 89
all 22096
imp 22097 89
= 6252 18
imp 22099 89
all 22100
imp 22101 89
imp 22102 5825
all 22103
spec 181 5 2336
spec 22104 1 22105
spec 179 51 22106
= 184 3754
imp 22108 89
all 22109
imp 22110 89
= 22094 183
imp 22112 89
all 22113
imp 22114 89
+ 12637 1
= 22116 313
imp 22117 89
all 22118
imp 22119 89
= 22116 5
imp 22121 89
all 22122
imp 22123 89
imp 3022 22124
imp 22120 22125
+ 12639 1
= 22127 17
imp 22128 89
all 22129
imp 22130 89
= 22127 5
imp 22132 89
all 22133
imp 22134 89
imp 123 22135
imp 22131 22136
all 22137
spec 140 3754 2336
spec 22138 6 22139
spec 22126 3333 22140
= 3754 6
imp 3760 22124
spec 125 3754 2336
spec 22143 6 22144
subst 21786 6 2537 3777 21788
subst 3760 2537 6 22146 3757
mp 22142 22145 22147
mp 22115 22141 22148
= 7 3754
imp 22150 89
all 22151
imp 22152 89
spec 11574 3333 11575
mp 188 22154 2336
= 208 3333
spec 12299 3333 12300
subst 12306 3333 246 12305 12319
subst 12298 246 3333 22158 12328
mp 22156 22157 22159
mp 22153 22155 22160
mp 22111 22149 22161
mp 22098 22107 22162
intro 22163
gen 22164
gen 22165
mp 283 22093 22166
intro 22167
= 1620 378
imp 22169 89
all 22170
imp 22171 89
* 127 64
= 22173 69
spec 22170 64 2336
* 142 1069
= 22176 1
* 268 5
* 761 17
= 22179 2606
refl 22178
law 22181
subst 22180 268 17 2336 22182
= 1 22179
spec 8404 5 8405
subst 22184 22178 22173 22185 22182
subst 22177 22178 69 22183 22186
mp 22174 22175 22187
intro 22188
mp 22172 2336 22189
intro 22190
gen 22191
mp 271 2336 22192
intro 22193
dne 22194
intro 22195
gen 22196
gen 22197
gen 22198
mp 280 22168 22199
intro 22200
+ 1233 1
= 22202 69
imp 22203 89
all 22204
imp 22205 89
= 22202 5
imp 22207 89
all 22208
imp 22209 89
imp 22210 259
imp 1237 22211
spec 4401 1233 4402
spec 22212 59 22213
= 51 1233
imp 2372 259
spec 125 51 2336
spec 22216 1233 22217
mp 22215 22218 13063
mp 1237 22214 22219
= 22202 163
imp 22221 89
all 22222
imp 22223 89
imp 259 22224
imp 523 22225
= 17374 761
imp 22227 89
all 22228
imp 22229 89
imp 123 22230
imp 389 22231
all 22232
spec 17389 5 17390
spec 22233 51 22234
spec 22226 1 22235
mp 255 22236 2336
mp 259 22237 2336
mp 22206 22220 22238
intro 22239
intro 22240
gen 22241
gen 22242
mp 267 22201 22243
intro 22244
gen 10916
mp 251 22245 22246
intro 22247
= 236 235
= 235 6484
imp 22250 8615
imp 11721 22251
= 6484 236
imp 22253 767
imp 5825 22254
all 22255
spec 241 5 2336
spec 22256 17 22257
spec 22252 1 22258
mp 405 22259 11760
* 127 6
= 1 22261
refl 235
law 22263
subst 22262 235 236 2336 22264
mp 22249 22260 22265
subst 1399 5 17 22266 2681
mp 37 2336 22267
intro 22268
imp 147 6486
imp 10500 6489
all 22271
spec 241 17 2336
spec 22272 5 22273
spec 22270 1 22274
mp 132 22275 2336
mp 237 22276 2336
mp 37 2336 22277
intro 22278
mp 11755 22269 22279
intro 22280
dne 22281
intro 22282
gen 22283
gen 22284
gen 22285
mp 245 22248 22286
intro 22287
= 12958 0
= 142 143
= 1 6147
refl 5575
law 22292
subst 22291 5575 127 5577 22293
subst 22290 0 1 3160 22294
subst 4915 128 17 2336 22295
intro 22296
= 21782 0
= 18411 0
imp 22299 206
spec 233 64 2336
spec 22300 1 22301
+ 1069 5
= 22303 1
= 1 21915
mulS 1 5
law 22306
refl 12958
law 22308
subst 22305 12958 21782 22307 22309
subst 22304 12958 0 2336 22310
mp 22298 22302 22311
mp 206 22297 22312
intro 22313
+ 22261 12958
+ 22261 0
= 22315 22316
+ 1 21915
= 22318 3276
= 21915 0
imp 22319 22320
+ 1 21920
= 22322 13
= 21920 5
imp 22323 22324
all 22325
spec 46 12958 2336
spec 22326 0 22327
spec 22321 22261 22328
* 142 183
+ 22330 21915
= 22331 1
* 128 6
* 5894 183
= 22334 1
* 17 6
* 127 183
= 22337 1
+ 22330 0
= 1 22339
add0 22261
law 22341
refl 22316
law 22343
subst 22340 22316 22261 22342 22344
= 1 22330
refl 22261
law 22347
subst 22346 22261 22336 2336 22348
subst 22338 22261 22316 22345 22349
= 22334 3781
refl 22333
law 22352
subst 22351 128 17 2336 22353
subst 22335 22336 22316 22350 22354
+ 6497 127
+ 64 22356
+ 1 22357
= 1 22334
* 5687 2537
* 5650 3684
= 22361 1
+ 1 64
+ 22363 22356
+ 20391 1
+ 5 18411
= 22365 22366
spec 22 64 2834
spec 22367 22356 22368
* 1 2537
* 127 2537
+ 22370 22371
* 5 3684
* 142 3684
+ 22373 22374
= 22375 1
+ 22363 22371
+ 20391 22374
= 22378 22365
= 22374 1
+ 127 6497
spec 6244 6497 6245
+ 18573 163
+ 7849 161
= 22384 1
+ 127 163
+ 142 161
= 22387 143
refl 22386
law 22389
subst 22388 163 6497 6502 22390
= 22384 12623
spec 53 127 2336
refl 22383
law 22394
subst 22392 18573 127 22393 22395
subst 22385 22386 22381 22391 22396
* 142 246
+ 7849 1620
= 22398 22399
spec 20458 51 20459
spec 22400 5 22401
subst 22380 22383 22381 22397 22402
subst 22380 22381 22356 22382 22403
refl 22377
law 22405
subst 22379 22371 22356 22404 22406
+ 1 22374
= 22375 22408
= 22373 1
+ 52 64
+ 2616 1069
+ 1 1069
= 22412 22413
refl 22411
law 22415
subst 22414 52 1 12914 22416
spec 12920 5 12922
subst 22410 22411 22363 22417 22418
refl 22372
law 22420
subst 22409 22370 22363 22419 22421
subst 22376 22377 22364 22407 22422
* 5650 1
+ 59 1620
= 22424 22425
spec 79 127 17873
spec 22426 2537 22427
subst 22362 22372 22364 22423 22428
subst 22362 22364 22358 22369 22429
* 5687 6
* 5650 183
= 22432 22424
refl 22431
law 22434
subst 22433 6 2537 3777 22435
spec 6244 1 6245
subst 22351 128 5687 22437 22353
subst 22335 22431 22360 22436 22438
subst 22335 22360 22358 22430 22439
subst 22359 22333 22358 22440 22353
+ 22356 22363
+ 945 142
+ 22443 20391
= 22444 1
+ 64 127
+ 1 22446
+ 6497 22447
+ 1069 142
+ 5 22449
+ 945 22450
= 22451 1
+ 6497 22446
+ 1 22453
+ 945 22449
+ 5 22455
= 22456 8
+ 945 18411
+ 1069 12468
= 22458 22459
spec 20579 64 20580
spec 22460 127 22461
refl 22454
law 22463
subst 22457 22453 22357 22462 22464
spec 20579 1 20580
spec 19642 22446 22466
subst 22452 22454 22358 22465 22467
+ 127 22363
+ 6497 22469
+ 142 20391
+ 945 22471
= 22472 12468
= 22471 1
+ 127 64
+ 1 22475
+ 142 1069
+ 5 22477
= 22478 8
spec 6244 64 6245
refl 22476
law 22481
subst 22479 22475 22446 22480 22482
spec 6233 64 18189
subst 22474 22476 22447 22483 22484
refl 22470
law 22486
subst 22473 22469 22447 22485 22487
+ 22443 1
+ 945 143
= 22489 22490
+ 7963 5
+ 22492 1
= 22493 20575
all 22494
spec 23 6497 2336
spec 22495 127 22496
spec 22491 22363 22497
subst 22445 22470 22448 22488 22498
subst 22445 22448 22358 22468 22499
+ 22356 12958
+ 22443 21915
= 22502 22489
= 21915 1
= 21915 59
subst 22505 6 2537 3777 22309
subst 22504 22370 22363 22419 22506
refl 22501
law 22508
subst 22503 12958 22363 22507 22509
= 22331 22318
= 22330 1
= 22330 1620
subst 22513 6 2537 3777 22348
subst 22512 22371 22356 22404 22514
refl 22315
law 22516
subst 22511 22261 22356 22515 22517
subst 22332 22501 22442 22510 22518
subst 22332 22442 22358 22500 22519
subst 22332 22358 22333 22441 22520
subst 22332 22333 22316 22355 22521
mp 22317 22329 22522
mp 22289 22314 22523
mp 4885 2336 22524
intro 22525
gen 22526
mp 131 2336 22527
intro 22528
dne 22529
intro 22530
intro 22531
gen 22532
gen 22533
gen 22534
mp 242 22288 22535
intro 22536
+ 5 208
= 22538 0
= 208 0
imp 22539 22540
imp 232 22541
all 22542
= 3276 0
imp 22544 4794
ind 232
mp 22545 22546 4843
= 9 0
nz 8
law 22549
s 18
= 22551 1
+ 17 6
= 1 22553
addS 5 1
law 22555
refl 22538
law 22557
subst 22554 22538 9 22556 22558
subst 22552 22538 0 2336 22559
mp 22548 22550 22560
intro 22561
dne 22562
intro 22563
intro 22564
gen 22565
mp 22543 22547 22566
gen 22567
mp 234 22537 22568
intro 22569
spec 5681 1 5682
spec 3024 5 22571
spec 16352 1 16353
mp 123 22573 2336
mp 202 22574 2336
mp 201 22572 22575
mp 219 22576 2336
mp 5760 5761 22577
intro 22578
dne 22579
intro 22580
intro 22581
gen 22582
gen 22583
mp 230 22570 22584
intro 22585
mp 207 21535 2336
spec 1292 1 2336
+ 591 5
= 22589 1
= 1 148
refl 150
law 22592
subst 22591 150 17 2336 22593
subst 1501 17 150 22594 6479
= 22589 143
+ 51 5687
+ 127 208
+ 142 6
= 1 22599
= 22599 1
+ 127 246
+ 142 2537
= 22603 1
+ 51 128
+ 51 5894
= 22606 246
refl 22605
law 22608
subst 22607 128 5687 22437 22609
+ 142 246
+ 51 143
= 22611 22612
spec 18181 51 18182
spec 22613 1 22614
subst 22604 22605 22597 22610 22615
= 22599 143
refl 22598
law 22618
subst 22617 208 246 12328 22619
subst 22601 22602 22597 22616 22620
subst 22600 22598 22597 22621 22619
+ 12609 1
+ 12611 5
= 22624 1
+ 12611 1
= 22626 22612
spec 2763 127 2764
spec 22627 1 22628
subst 22625 22605 22597 22610 22629
= 22589 13
refl 695
law 22632
subst 22631 313 12609 12654 22633
subst 22590 22623 22597 22630 22634
subst 22590 22597 22598 22622 22635
subst 22596 208 5 10955 22636
subst 22590 150 17 22595 22637
mp 3015 22588 22638
intro 22639
mp 1294 2336 22640
intro 22641
gen 22642
mp 211 22587 22643
intro 22644
dne 22645
mp 3018 2336 22646
intro 22647
= 127 128
subst 22649 0 1 3160 6025
subst 6012 25 5 2336 22650
mp 37 2336 22651
intro 22652
dne 22653
mp 3018 2336 22654
intro 22655
mp 207 22648 22656
intro 22657
dne 22658
mp 3018 2336 22659
intro 22660
gen 22661
mp 122 2336 22662
intro 22663
dne 22664
intro 22665
intro 22666
gen 22667
gen 22668
mp 226 22586 22669
intro 22670
= 8 183
imp 22672 89
all 22673
imp 22674 89
imp 1160 22675
all 22676
imp 221 22677
all 22678
imp 112 89
imp 22680 1479
all 22681
ind 221
mp 112 2336 3030
intro 22684
dne 22685
intro 22686
gen 22687
mp 22682 22683 22688
spec 189 17 11324
spec 11757 1 2336
imp 665 15291
spec 190 17 2336
spec 22692 1 22693
mp 136 22694 2336
subst 4396 208 5 10955 22695
mp 3018 2336 22696
intro 22697
mp 302 22691 22698
mp 294 22690 22699
subst 21903 208 5 10955 22700
mp 8504 2336 22701
intro 22702
gen 22703
mp 211 22587 22704
intro 22705
dne 22706
mp 22675 2336 22707
intro 22708
spec 112 6 2336
subst 12828 0 1 3160 22710
mp 22675 2336 22711
intro 22712
mp 207 22709 22713
intro 22714
dne 22715
intro 22716
gen 22717
intro 22718
gen 22719
mp 22679 22689 22720
mp 222 22671 22721
intro 22722
imp 22540 89
= 6 208
imp 22725 89
all 22726
imp 22727 89
imp 22724 22728
imp 213 22729
all 22730
imp 4794 89
= 0 208
imp 22733 89
all 22734
imp 22735 89
imp 22732 22736
ind 213
mp 4794 2336 3051
intro 22739
dne 22740
intro 22741
mp 22737 22738 22742
= 208 208
spec 22726 1 2336
refl 208
law 22746
mp 22744 22745 22747
intro 22748
intro 22749
intro 22750
gen 22751
mp 22731 22743 22752
mp 214 22723 22753
intro 22754
mp 201 22572 2336
spec 125 1 2336
spec 124 5 22757
mp 1205 22758 5546
mp 219 22756 22759
mp 5760 5761 22760
intro 22761
intro 22762
gen 22763
gen 22764
mp 205 22755 22765
intro 22766
nz 1
law 22768
= 22538 3761
+ 1 6
= 22771 3276
= 6 0
imp 22772 22773
+ 1 183
= 22775 13
= 183 5
imp 22776 22777
all 22778
spec 46 208 2336
spec 22779 0 22780
spec 22774 5 22781
= 22553 1
subst 20156 5 3761 6118 2336
+ 17 2537
= 22785 1
spec 3697 1 3703
subst 22786 2761 20153 20163 22787
= 22553 25
subst 22789 208 246 12328 22558
subst 22783 19167 20153 22788 22790
subst 22783 20153 7 20171 22791
subst 22783 7 3761 22784 22792
mp 22770 22782 22793
mp 22540 22769 22794
mp 89 2336 22795
intro 22796
gen 22797
mp 194 2336 22798
intro 22799
dne 22800
intro 22801
gen 22802
mp 197 22767 22803
intro 22804
spec 11570 1 2336
+ 313 5
= 22807 208
subst 1399 5 25 5998 2681
= 22807 1
+ 51 42
s 25
s 150
= 1 22813
= 22813 1
+ 42 51
+ 2033 51
= 22817 1
+ 1 3684
spec 19168 17 19170
+ 1 3758
+ 5 12637
= 22822 8
refl 22821
law 22824
subst 22823 3758 3684 20523 22825
= 5762 3699
spec 22 17 2834
spec 22827 51 22828
subst 22818 22821 22819 22826 22829
subst 22818 22819 22811 22820 22830
s 42
= 1 22817
+ 42 0
s 22834
+ 2033 0
s 22836
= 22837 208
add0 42
law 22839
refl 22835
law 22841
subst 22838 22834 42 22840 22842
addS 42 0
law 22844
subst 22818 22835 22832 22843 22845
refl 22816
law 22847
subst 22833 22816 22832 22846 22848
= 22813 208
refl 22812
law 22851
subst 22850 25 42 5690 22852
subst 22815 22832 22816 22849 22853
subst 22815 22816 22811 22831 22854
subst 22814 22812 22811 22855 22852
+ 12609 5
= 22857 1
+ 51 150
= 22859 246
refl 3696
law 22861
subst 22860 25 42 5690 22862
= 22623 22605
spec 2763 17 2764
spec 22864 1 22865
subst 22858 3696 22811 22863 22866
= 22807 13
refl 184
law 22869
subst 22868 183 3684 20536 22870
subst 22810 3708 22811 22867 22871
subst 22810 22811 22812 22856 22872
subst 22808 25 5 22809 22873
mp 185 22806 22874
intro 22875
mp 11572 2336 22876
intro 22877
gen 22878
mp 122 2336 22879
intro 22880
dne 22881
intro 22882
gen 22883
gen 22884
mp 191 22805 22885
intro 22886
spec 145 1 2336
+ 128 5
= 22889 18
= 6252 128
= 5894 127
imp 22891 22892
= 5906 8
= 5905 5
imp 22894 22895
all 22896
spec 40 128 2336
spec 22897 17 22898
spec 22893 5 22899
+ 5894 17
= 22901 1
+ 1 2033
+ 148 5
= 1 22904
= 22904 1
+ 1985 5
= 22907 1
+ 5 5687
spec 32 127 18045
+ 17 5894
= 22911 25
refl 3699
law 22913
subst 22912 128 5687 22437 22914
+ 17 143
= 5771 22916
spec 3810 127 3811
spec 22917 1 22918
subst 22908 3699 22909 22915 22919
subst 22908 22909 22903 22910 22920
= 22904 13
refl 174
law 22923
subst 22922 150 2033 10303 22924
subst 22906 5762 22903 22921 22925
subst 22905 174 22903 22926 22924
+ 5687 5
+ 5650 17
= 22929 1
+ 1 150
+ 5 148
= 22932 8
refl 22931
law 22934
subst 22933 150 2033 10303 22935
+ 5650 1
= 22937 6232
spec 22 127 2834
spec 22938 5 22939
subst 22930 22931 22903 22936 22940
= 22901 42
refl 22889
law 22943
subst 22942 128 5687 22437 22944
subst 22902 22928 22903 22941 22945
subst 22902 22903 174 22927 22946
subst 22902 174 18 2336 22947
mp 22890 22900 22948
mp 129 22888 22949
intro 22950
mp 147 2336 22951
intro 22952
gen 22953
mp 177 2336 22954
intro 22955
dne 22956
intro 22957
gen 22958
gen 22959
gen 22960
mp 182 22887 22961
intro 22962
= 12550 161
imp 22964 89
all 22965
imp 22966 89
= 12562 8258
imp 22968 89
all 22969
imp 22970 89
+ 6497 1620
+ 8258 22972
= 22973 161
spec 22969 22972 2336
+ 945 64
+ 12416 22976
= 22977 7787
= 1 5919
refl 505
law 22980
subst 22979 505 142 2336 22981
subst 3484 142 505 22982 15432
* 5919 5
+ 945 22984
+ 12416 22985
* 5919 1
= 22986 22987
= 1 5894
refl 128
law 22990
subst 22989 128 17 2336 22991
subst 1501 17 128 22992 6479
= 22986 1
+ 6497 7963
+ 6216 22995
+ 64 22996
* 505 128
* 5919 5894
= 1 22999
= 22999 1
* 5657 5687
+ 17 542
* 23003 5650
= 23004 1
+ 64 6497
+ 6216 7963
+ 23006 23007
+ 1069 945
+ 6222 7973
+ 23009 23010
= 23011 1
+ 6497 23007
+ 64 23013
+ 945 23010
+ 1069 23015
= 23016 18411
+ 945 6227
+ 6222 12468
= 23018 23019
spec 20579 6216 20580
spec 23020 7963 23021
refl 23014
law 23023
subst 23017 23013 22996 23022 23024
+ 23009 1
= 23026 22459
spec 18520 6497 18521
spec 23027 23007 23028
subst 23012 23014 22997 23025 23029
* 5 5687
* 394 5687
+ 23031 23032
* 17 5650
* 542 5650
+ 23034 23035
= 23036 1
+ 23006 23032
+ 23009 23035
= 23039 23026
= 23035 1
+ 1588 8258
+ 2112 12416
= 23043 1
+ 6216 8258
+ 6222 12416
= 23046 6227
spec 6262 127 6263
refl 23045
law 23049
subst 23047 8258 7963 23048 23050
+ 1 12416
= 23043 23052
refl 23042
law 23054
subst 23053 1588 6216 6264 23055
subst 23044 23045 23007 23051 23056
* 542 8
+ 2112 2114
= 23058 23059
spec 10745 1 10746
spec 23060 127 23061
subst 23041 23042 23007 23057 23062
refl 23038
law 23064
subst 23040 23032 23007 23063 23065
+ 1 23035
= 23036 23067
= 23034 1
+ 59 6497
+ 69 945
= 23071 12469
refl 23070
law 23073
subst 23072 59 64 7703 23074
spec 2640 1 2641
spec 72 127 23076
subst 23069 23070 23006 23075 23077
refl 23033
law 23079
subst 23068 23031 23006 23078 23080
subst 23037 23038 23008 23066 23081
* 23003 1
+ 70 2114
= 23083 23084
* 150 1
+ 268 59
= 23086 23087
all 23088
spec 80 5 2336
spec 23089 394 23090
spec 23085 5687 23091
subst 23005 23033 23008 23082 23092
subst 23005 23008 22997 23030 23093
* 5657 128
* 23003 5894
= 23096 23083
refl 23095
law 23098
subst 23097 128 5687 22437 23099
* 1 5894
= 22999 23101
spec 10084 5 10085
refl 22998
law 23104
subst 23102 505 5657 23103 23105
subst 23001 23095 23002 23100 23106
subst 23001 23002 22997 23094 23107
subst 23000 22998 22997 23108 23105
+ 6216 6497
+ 64 23110
+ 7963 23111
+ 6222 945
+ 1069 23113
+ 7973 23114
= 23115 1
+ 7963 23110
+ 64 23117
+ 7973 23113
+ 1069 23119
= 23120 18411
= 23119 1
+ 7963 6497
+ 6216 23123
+ 7973 945
+ 6222 23125
= 23126 6227
+ 7973 1
+ 1 7973
= 23128 23129
spec 15 7963 2336
spec 23130 6497 23131
refl 23124
law 23133
subst 23127 23123 22995 23132 23134
+ 7973 6227
+ 6222 23128
= 23136 23137
+ 8072 8
+ 8072 1
+ 5 23140
= 23139 23141
all 23142
spec 34 7963 2336
spec 23143 6216 23144
spec 23138 6497 23145
subst 23122 23124 22996 23135 23146
refl 23118
law 23148
subst 23121 23117 22996 23147 23149
+ 7973 18411
+ 1069 23128
= 23151 23152
spec 23143 64 23144
spec 23153 23110 23154
subst 23116 23118 22997 23150 23155
* 505 1
+ 6497 23157
+ 7963 23158
+ 7973 22985
= 23160 23128
= 22985 1
+ 64 6216
+ 6497 23163
+ 1069 6222
+ 945 23165
= 23166 1
+ 6497 6216
+ 64 23168
+ 945 6222
+ 1069 23170
= 23171 18411
spec 12470 6216 12471
refl 23169
law 23174
subst 23172 23168 23110 23173 23175
spec 22460 6216 22461
subst 23167 23169 23111 23176 23177
= 22985 12468
= 22984 1
* 5657 1
* 23003 5
= 23182 1
+ 59 1588
+ 69 2112
= 23185 1
+ 64 1588
+ 1069 2112
= 23188 18411
refl 23187
law 23190
subst 23189 1588 6216 6264 23191
= 23185 10714
refl 23184
law 23194
subst 23193 59 64 7703 23195
subst 23186 23187 23163 23192 23196
spec 23085 1 23091
subst 23183 23184 23163 23197 23198
= 22984 64
refl 23157
law 23201
subst 23200 505 5657 23103 23202
subst 23180 23181 23163 23199 23203
refl 23158
law 23205
subst 23179 23157 23163 23204 23206
subst 23162 23164 23111 23178 23207
refl 23159
law 23209
subst 23161 23158 23111 23208 23210
+ 1 22985
= 22986 23212
+ 8258 23158
refl 23214
law 23215
subst 23213 8258 7963 23048 23216
subst 22994 23159 23112 23211 23217
subst 22994 23112 22997 23156 23218
subst 22994 22997 22998 23109 23219
subst 22988 128 17 22993 23220
subst 22978 505 142 22983 23221
mp 22974 22975 23222
intro 23223
mp 22971 2336 23224
intro 23225
gen 23226
mp 131 2336 23227
intro 23228
dne 23229
mp 22967 2336 23230
intro 23231
gen 23232
mp 146 2336 23233
intro 23234
dne 23235
intro 23236
intro 23237
gen 23238
gen 23239
gen 23240
gen 23241
mp 173 22963 23242
intro 23243
+ 394 127
+ 23245 1
= 23246 148
imp 23247 89
all 23248
imp 23249 89
+ 542 142
+ 23251 1
= 23252 23245
imp 23253 89
all 23254
imp 23255 89
+ 23245 8
= 23257 148
spec 23254 8 2336
+ 23251 18
= 23260 5687
= 23260 5920
= 23260 1
+ 5 6180
+ 1 23264
+ 505 128
+ 5919 5894
= 1 23267
= 23267 1
+ 5657 5687
+ 23003 5650
= 23271 1
+ 1 6180
+ 5 23273
spec 32 6180 18045
+ 394 5687
+ 5 23276
+ 542 5650
+ 17 23278
= 23279 25
= 23278 1
+ 1 23245
+ 5 23251
= 23283 8
spec 10084 127 10085
refl 23282
law 23286
subst 23284 23245 6180 23285 23287
+ 549 8
+ 5 10213
= 23289 23290
all 23291
spec 34 394 2336
spec 23292 1 23293
spec 9973 127 23294
subst 23281 23282 23273 23288 23295
refl 23277
law 23297
subst 23280 23276 23273 23296 23298
+ 23003 1
+ 17 5914
= 23300 23301
spec 3810 394 3811
spec 23302 5687 23303
subst 23272 23277 23274 23299 23304
subst 23272 23274 23265 23275 23305
+ 5657 128
+ 23003 5894
= 23308 23300
refl 23307
law 23310
subst 23309 128 5687 22437 23311
+ 1 5894
= 23267 23313
refl 23266
law 23315
subst 23314 505 5657 23103 23316
subst 23269 23307 23270 23312 23317
subst 23269 23270 23265 23306 23318
subst 23268 23266 23265 23319 23316
+ 6180 13
+ 6190 5737
= 23322 1
+ 1 5657
+ 127 23324
+ 5 23003
+ 142 23326
= 23327 1
+ 127 5657
+ 1 23329
+ 142 23003
+ 5 23331
= 23332 8
+ 142 25
= 23334 22916
spec 18181 5 18182
spec 23335 394 23336
refl 23330
law 23338
subst 23333 23329 23264 23337 23339
spec 6233 5657 18189
subst 23328 23330 23265 23340 23341
+ 394 13
+ 127 23343
+ 542 5737
+ 142 23345
= 23346 143
= 23345 1
+ 1 505
+ 5 5919
= 23350 8
refl 23349
law 23352
subst 23351 505 5657 23103 23353
spec 9973 5 23294
subst 23348 23349 23324 23354 23355
refl 23344
law 23357
subst 23347 23343 23324 23356 23358
+ 6190 1
+ 142 5914
= 23360 23361
= 10492 18178
all 23363
spec 23 127 2336
spec 23364 394 23365
spec 23362 13 23366
subst 23323 23344 23325 23359 23367
subst 23323 23325 23265 23342 23368
+ 6180 8
+ 6190 18
= 23371 23360
refl 23370
law 23373
subst 23372 8 13 10447 23374
+ 1 18
= 23260 23376
refl 23257
law 23378
subst 23377 23245 6180 23285 23379
subst 23263 23370 23321 23375 23380
subst 23263 23321 23265 23369 23381
subst 23263 23265 23266 23320 23382
subst 23262 128 17 22993 23383
subst 23261 505 142 22983 23384
mp 23258 23259 23385
intro 23386
mp 23256 2336 23387
intro 23388
gen 23389
mp 131 2336 23390
intro 23391
dne 23392
mp 23250 2336 23393
intro 23394
gen 23395
mp 146 2336 23396
intro 23397
dne 23398
intro 23399
intro 23400
gen 23401
gen 23402
gen 23403
gen 23404
mp 160 23244 23405
intro 23406
= 6231 17
spec 11740 8 2336
+ 394 18
= 23410 1
= 23410 13
= 1 5905
subst 23413 5894 127 2336 15650
subst 3456 127 5894 23414 14774
+ 1 5650
+ 5905 5
= 1 23417
= 23417 1
+ 5783 5
= 23420 1
+ 5 6243
spec 32 142 18045
+ 17 505
= 23424 25
spec 6302 1 6303
refl 6232
law 23427
subst 23425 143 6243 23426 23428
+ 17 5889
= 5784 23430
spec 3810 142 3811
spec 23431 1 23432
subst 23421 6232 23422 23429 23433
subst 23421 23422 23416 23423 23434
= 23417 13
spec 6302 5 6303
refl 6252
law 23438
subst 23436 5894 5650 23437 23439
subst 23419 22937 23416 23435 23440
subst 23418 6252 23416 23441 23439
+ 142 13
+ 394 5737
= 23444 1
+ 5 5905
= 23446 8
refl 23313
law 23448
subst 23447 5894 5650 23437 23449
spec 9974 1 9975
spec 18180 5 23451
subst 23445 23313 23416 23450 23452
= 23410 5889
refl 6231
law 23455
subst 23454 8 13 10447 23456
subst 23411 23443 23416 23453 23457
subst 23411 23416 6252 23442 23458
subst 23412 5894 127 23415 23459
subst 23411 128 17 22993 23460
mp 23408 23409 23461
intro 23462
mp 11742 2336 23463
intro 23464
gen 23465
mp 131 2336 23466
intro 23467
dne 23468
mp 5825 2336 23469
intro 23470
gen 23471
mp 131 2336 23472
intro 23473
dne 23474
intro 23475
intro 23476
gen 23477
gen 23478
gen 23479
mp 141 23407 23480
intro 23481
= 3761 1
spec 121 0 2336
= 3763 1
subst 23485 5 1 2336 3767
mp 23483 23484 23486
intro 23487
intro 23488
gen 23489
gen 23490
mp 126 23482 23491
intro 23492
= 3333 208
spec 115 51 2336
= 1 6
subst 23496 208 246 12328 22747
subst 12307 246 208 23497 12305
mp 23494 23495 23498
intro 23499
gen 23500
mp 118 23493 23501
intro 23502
spec 110 1 2336
mp 3 23504 9072
intro 23505
gen 23506
mp 113 23503 23507
intro 23508
= 3276 1
spec 105 0 2336
mp 23510 23511 12311
intro 23512
gen 23513
mp 108 23509 23514
intro 23515
* 1 0
= 23517 0
spec 100 0 2336
mul0 1
law 23520
mp 23518 23519 23521
intro 23522
gen 23523
mp 103 23516 23524
intro 23525
spec 95 1 2336
mp 56 23527 2712
intro 23528
gen 23529
mp 98 23526 23530
intro 23531
spec 90 51 2336
mp 53 23533 12914
intro 23534
gen 23535
mp 93 23532 23536
intro 23537
* 69 208
* 17 236
= 23539 23540
imp 84 23541
all 23542
* 59 0
* 5 23517
= 23544 23545
ind 84
* 69 0
= 23548 1
= 4850 70
= 1 4846
refl 23517
law 23552
subst 23551 23517 0 23521 23553
refl 4846
law 23555
subst 23550 0 23517 23554 23556
= 1 4850
subst 23558 4846 0 4858 23556
subst 3043 4846 23545 23557 23559
mul0 59
law 23561
subst 23549 0 23545 23560 23562
mp 23546 23547 23563
* 378 6
= 23565 1
+ 82 69
* 378 5
+ 23568 378
= 23569 1
+ 83 69
+ 20794 378
= 23572 1
+ 59 5
* 17 23574
+ 69 17
* 127 23576
= 23577 268
= 1 22336
mulS 5 1
law 23580
refl 236
law 23582
subst 23579 236 23574 23581 23583
refl 23575
law 23585
subst 23578 23574 236 23584 23586
= 1 23577
* 127 818
+ 20794 268
= 23589 23590
spec 18585 59 18586
spec 23591 5 23592
subst 23588 23575 23571 23593 23586
subst 23573 23575 23540 23587 23594
= 23569 19969
refl 23567
law 23597
subst 23596 82 83 2336 23598
subst 23570 23571 23540 23595 23599
mulS 69 1
law 23601
subst 23566 23567 23540 23600 23602
intro 23603
gen 23604
mp 23543 23564 23605
gen 23606
gen 23607
mp 87 23538 23608
intro 23609
* 2006 5
= 23611 1
* 1 18
* 5 2006
= 23614 1
+ 2606 64
+ 6497 1069
= 23617 1
+ 70 64
+ 163 1069
= 23620 800
spec 66 1 2336
spec 65 5 23622
refl 23619
law 23624
subst 23621 64 59 23623 23625
= 23617 22413
spec 65 17 23622
refl 23616
law 23629
subst 23627 2606 70 23628 23630
subst 23618 23619 77 23626 23631
* 5 128
+ 6497 59
= 23633 23634
spec 73 17 12921
spec 23635 5 23636
subst 23615 23616 77 23632 23637
* 2006 1
* 1 2006
= 23639 23640
spec 66 18 2336
spec 23641 1 23642
subst 23612 23613 77 23638 23643
gen 23644
gen 23645
gen 23646
mp 81 23610 23647
intro 23648
* 17 22538
+ 69 235
= 23650 23651
imp 72 23652
all 23653
* 5 3276
+ 59 4846
= 23655 23656
ind 72
* 17 3761
= 23659 1
= 69 1
+ 59 0
+ 69 0
= 23663 818
refl 23662
law 23665
subst 23664 0 4846 23559 23666
= 1 23663
add0 59
law 23669
subst 23668 23662 59 23670 23666
subst 23661 23662 23656 23667 23671
= 23659 70
refl 23655
law 23674
subst 23673 3276 1 12311 23675
subst 23660 59 23656 23672 23676
mp 23657 23658 23677
* 127 22553
= 23679 1
* 17 9
* 127 22551
= 23682 1
+ 68 17
* 127 18
+ 23685 127
= 23686 1
+ 71 17
+ 378 163
+ 23689 127
= 23690 1
+ 70 17
+ 69 23692
+ 163 127
+ 378 23694
= 23695 787
mulS 17 1
law 23697
subst 22262 235 23692 23698 22264
refl 23693
law 23700
subst 23696 23692 235 23699 23701
+ 23689 1
+ 378 800
= 23703 23704
+ 9114 1
+ 751 8
= 23706 23707
all 23708
spec 23 69 2336
spec 23709 70 23710
spec 23705 17 23711
subst 23691 23693 23651 23702 23712
= 23686 5687
refl 23684
law 23715
subst 23714 68 71 2336 23716
subst 23687 23688 23651 23713 23717
mulS 17 8
law 23719
subst 23683 23684 23651 23718 23720
= 23679 268
refl 23650
law 23723
subst 23722 22538 9 22556 23724
subst 23680 23681 23651 23721 23725
intro 23726
gen 23727
mp 23654 23678 23728
gen 23729
gen 23730
mp 75 23649 23731
intro 23732
= 236 21553
imp 65 23734
all 23735
= 23517 48
ind 65
= 4846 1
subst 23739 0 48 15145 23521
mp 23737 23738 23740
= 22336 1
= 23576 1
+ 64 5
* 6 17
= 1 23745
spec 62 1 2336
spec 61 5 23747
refl 21553
law 23749
subst 23746 21553 23744 23748 23750
= 23576 42
refl 23574
law 23753
subst 23752 59 64 2336 23754
subst 23743 23744 21553 23751 23755
subst 23742 23574 21553 23756 23581
intro 23757
gen 23758
mp 23736 23741 23759
gen 23760
mp 67 23733 23761
intro 23762
* 6 208
+ 236 208
= 23764 23765
imp 61 23766
all 23767
+ 23517 0
= 21671 23769
ind 61
= 21675 1
= 1 4847
add0 23517
law 23774
refl 23769
law 23776
subst 23773 23769 23517 23775 23777
subst 3043 23517 23769 23778 23554
subst 23772 0 23769 23779 21679
mp 23770 23771 23780
* 183 6
= 23782 1
+ 15328 183
= 23784 1
+ 60 6
+ 69 5
+ 23787 183
= 23788 1
+ 60 5
s 23790
+ 23787 17
s 23792
= 23793 1
+ 23574 1
s 23795
+ 23576 5
s 23797
= 23798 1
+ 23574 208
+ 23576 6
= 23801 22771
refl 23800
law 23803
subst 23802 23574 236 23584 23804
= 1 23801
addS 23574 1
law 23807
subst 23806 23800 23796 23808 23804
subst 23799 23800 23765 23805 23809
= 23793 208
+ 23787 1
+ 818 5
= 23812 23813
+ 475 1
+ 787 5
= 23815 23816
all 23817
spec 29 59 2336
spec 23818 1 23819
spec 23814 5 23820
refl 23791
law 23822
subst 23811 23790 23795 23821 23823
subst 23794 23796 23765 23810 23824
addS 60 5
law 23826
subst 23789 23791 23765 23825 23827
= 23784 22775
subst 23829 58 60 2336 21795
subst 23785 23786 23765 23828 23830
mulS 6 1
law 23832
subst 23783 21793 23765 23831 23833
intro 23834
gen 23835
mp 23768 23781 23836
gen 23837
mp 63 23763 23838
intro 23839
* 51 208
= 23841 208
imp 56 23842
all 23843
* 51 0
= 23845 0
ind 56
mul0 51
law 23848
mp 23846 23847 23849
* 51 6
= 23851 1
+ 55 51
+ 2586 51
= 23854 1
+ 55 0
s 23856
+ 2586 0
s 23858
= 23859 1
subst 12321 55 1 2336 12323
= 23859 208
add0 55
law 23863
refl 23857
law 23865
subst 23862 23856 55 23864 23866
subst 23860 12294 208 23861 23867
addS 55 0
law 23869
subst 23855 23857 208 23868 23870
mulS 51 1
law 23872
subst 23852 23853 208 23871 23873
intro 23874
gen 23875
mp 23844 23850 23876
mp 57 23840 23877
intro 23878
= 2616 1
+ 23517 1
+ 4846 5
= 23882 1
= 23882 13
refl 23881
law 23885
subst 23884 23517 0 23521 23886
subst 23883 2 1 9072 23887
mulS 1 0
law 23889
subst 23880 23881 1 23888 23890
gen 23891
mp 54 23879 23892
intro 23893
* 0 208
= 23895 0
imp 49 23896
all 23897
= 1227 0
ind 49
mp 23899 23900 13049
* 0 6
= 23902 1
+ 48 0
+ 2063 0
= 23905 1
add0 48
law 23907
subst 23906 48 0 2336 23908
mulS 0 1
law 23910
subst 23903 23904 0 23909 23911
intro 23912
gen 23913
mp 23898 23901 23914
mp 50 23894 23915
intro 23916
= 128 25
imp 23918 4885
= 143 8
imp 23920 4964
all 23921
spec 40 17 2336
spec 23922 5 23923
spec 23919 1 23924
= 2033 1
spec 14 5 12304
subst 23926 13 8 23927 2336
subst 6005 42 8 23928 5690
mp 36 23925 23929
intro 23930
gen 23931
gen 23932
gen 23933
mp 47 23917 23934
intro 23935
+ 17 208
= 23937 22538
imp 23938 37
imp 38 23939
all 23940
= 3761 3276
imp 23942 119
ind 38
subst 23485 3276 1 12311 2336
subst 768 3761 1 23945 6118
intro 23946
mp 23943 23944 23947
= 22812 9
inj 25 8
law 23950
+ 127 6
= 23952 1
subst 23953 22538 9 22556 2336
= 1 23952
addS 17 1
law 23956
refl 23937
law 23958
subst 23955 23937 22812 23957 23959
subst 22815 23937 9 23954 23960
mp 23949 23951 23961
mp 36 2336 23962
intro 23963
intro 23964
gen 23965
mp 23941 23948 23966
gen 23967
gen 23968
mp 41 23936 23969
intro 23970
+ 127 18
= 23972 1
+ 2006 5
= 23974 1
+ 5737 1
= 2023 18438
spec 3810 17 3811
spec 23977 1 23978
= 23974 13
refl 19
law 23981
subst 23980 18 5737 5743 23982
subst 23975 23976 31 23979 23983
= 1 23974
+ 2006 1
= 23986 18437
spec 6254 5 6255
spec 23987 1 23988
subst 23985 19 20 23989 23982
subst 23973 19 31 23984 23990
gen 23991
gen 23992
gen 23993
mp 35 23971 23994
intro 23995
+ 17 13
+ 150 17
= 1 23998
spec 6254 1 6255
spec 3809 5 24000
refl 26
law 24002
subst 23999 26 23997 24001 24003
= 23972 128
refl 20
law 24006
subst 24005 8 13 10447 24007
subst 23973 23997 26 24004 24008
subst 23975 20 26 24009 23989
gen 24010
gen 24011
gen 24012
mp 30 23996 24013
intro 24014
+ 18 208
+ 17 22538
= 24016 24017
imp 21 24018
all 24019
+ 8 0
+ 5 3276
= 24021 24022
ind 21
+ 18 0
= 24025 1
= 18 25
= 1 3761
refl 3276
law 24029
subst 24028 3276 1 12311 24030
subst 24027 1 3276 24031 6120
add0 8
law 24033
subst 24026 8 24022 24032 24034
mp 24023 24024 24035
+ 2006 6
= 24037 1
s 19
s 23974
= 24040 1
s 20
s 23972
= 24043 1
+ 17 9
+ 127 22551
= 24046 128
refl 24045
law 24048
subst 24047 9 22538 22559 24049
= 1 24046
addS 17 8
law 24052
subst 24051 24045 24042 24053 24049
subst 24044 24045 24017 24050 24054
= 24040 208
refl 24039
law 24057
subst 24056 19 20 2336 24058
subst 24041 24042 24017 24055 24059
addS 18 1
law 24061
subst 24038 24039 24017 24060 24062
intro 24063
gen 24064
mp 24020 24036 24065
gen 24066
gen 24067
mp 24 24015 24068
intro 24069
= 22538 20148
imp 14 24071
all 24072
= 3276 2
ind 14
= 1 10482
refl 2
law 24077
subst 24076 2 1 9072 24078
subst 23483 1 2 24079 12311
mp 24074 24075 24080
s 13
= 1 20151
spec 11 1 2336
spec 10 5 24084
subst 24083 20148 24082 24085 20176
= 22551 208
refl 9
law 24088
subst 24087 8 13 2336 24089
subst 22552 24082 20148 24086 24090
subst 22783 9 20148 24091 22556
intro 24092
gen 24093
mp 24073 24081 24094
gen 24095
mp 16 24070 24096
intro 24097
+ 6 208
s 22538
= 24099 24100
imp 10 24101
all 24102
+ 208 0
= 24104 12308
ind 10
+ 6 0
= 24107 1
subst 22725 1 3276 24031 22747
add0 208
law 24110
subst 24108 208 12308 24109 24111
mp 24105 24106 24112
+ 183 6
= 24114 1
s 7
s 20154
= 24117 1
s 9
s 22551
= 24120 208
refl 24119
law 24122
subst 24121 9 22538 22559 24123
= 24117 208
refl 24116
law 24126
subst 24125 7 9 2336 24127
subst 24118 24119 24100 24124 24128
addS 6 1
law 24130
subst 24115 24116 24100 24129 24131
intro 24132
gen 24133
mp 24103 24113 24134
gen 24135
mp 12 24098 24136
intro 24137
+ 0 208
= 24139 208
imp 3 24140
all 24141
= 4853 0
ind 3
mp 24143 24144 4855
+ 0 6
= 24146 1
s 2
s 10482
= 24149 208
refl 24148
law 24151
subst 24150 2 1 2336 24152
addS 0 1
law 24154
subst 24147 24148 208 24153 24155
intro 24156
gen 24157
mp 24142 24145 24158
mp 4 24138 24159"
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
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 6
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 4
theorem result18 : part18.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part18.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 6 result16
    (link Peanis.Theory.pa target part16.rest 6 result17
    (link Peanis.Theory.pa target part17.rest 4 result18 bodyOk)))))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)))) → ((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) = n0) → False)) → False) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n1) = n0)) → (((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) = n0)) → False) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))))))))))))))))) :=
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
