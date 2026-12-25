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
= 4 0
bot
imp 5 6
all 7
imp 8 6
imp 9 6
= 4 1
imp 11 6
all 12
imp 13 6
imp 14 6
v n3
= 4 16
imp 17 6
all 18
imp 19 6
v n2
= 4 21
imp 22 6
all 23
imp 24 6
v n1
= 26 0
= 3 0
imp 27 28
+ 1 3
= 30 21
imp 31 6
all 32
imp 33 6
s 26
+ 35 3
= 36 16
imp 37 6
all 38
imp 39 6
* 21 26
+ 41 3
= 42 16
imp 43 6
imp 40 44
imp 45 6
imp 46 6
all 47
imp 48 6
imp 34 49
imp 50 6
imp 29 51
imp 52 6
imp 53 40
imp 25 54
imp 20 55
all 56
all 57
all 58
imp 59 6
imp 15 60
imp 61 6
imp 62 6
imp 10 63
imp 64 6"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 151 5
imp 165 80
all 166
imp 167 80
imp 95 80
imp 168 169
all 170
all 171
= 1 0
imp 173 80
s 1
= 5 175
imp 176 80
all 177
imp 178 80
imp 174 179
all 180
imp 99 80
= 8 17
imp 183 80
all 184
imp 185 80
imp 182 186
all 187
all 188
imp 169 168
imp 99 190
all 191
all 192
imp 186 95
imp 99 194
all 195
all 196
s 51
+ 198 1
= 199 0
imp 200 80
all 201
imp 202 80
imp 203 80
= 199 51
imp 205 80
all 206
imp 207 80
imp 208 80
= 7 17
imp 210 80
all 211
imp 212 80
imp 182 213
all 214
all 215
s 118
+ 217 1
= 218 103
imp 219 80
all 220
imp 221 80
+ 51 1
= 223 17
imp 224 80
all 225
imp 226 80
s 137
+ 228 1
= 229 139
imp 230 80
all 231
imp 232 80
imp 99 233
imp 227 234
imp 222 235
all 236
all 237
all 238
all 239
= 223 5
imp 241 80
all 242
imp 243 80
imp 244 179
all 245
= 223 6
imp 247 80
all 248
imp 249 80
all 250
s 103
= 7 252
imp 253 80
all 254
imp 255 80
* 252 1
+ 257 5
= 258 17
imp 259 80
all 260
imp 261 80
imp 262 80
imp 256 263
imp 264 80
imp 265 80
all 266
imp 267 80
all 268
all 269
= 7 103
imp 271 80
all 272
imp 273 80
+ 66 1
= 275 103
imp 276 80
imp 274 277
imp 278 80
imp 279 80
all 280
imp 281 80
imp 282 80
all 283
imp 284 80
imp 244 285
all 286
all 287
= 17 0
= 1 103
imp 289 290
= 223 103
imp 292 80
all 293
imp 294 80
* 103 1
+ 296 5
= 297 118
imp 298 80
all 299
imp 300 80
imp 301 80
imp 274 302
imp 303 80
imp 295 304
imp 305 80
imp 291 306
imp 307 80
imp 279 308
all 309
all 310
all 311
all 312
= 5 0
= 1 17
imp 314 315
+ 67 5
= 317 103
imp 318 80
all 319
imp 320 80
imp 321 80
imp 213 322
imp 323 80
imp 227 324
imp 325 80
imp 316 326
imp 327 80
imp 328 80
all 329
imp 330 80
all 331
all 332
v n5
s 334
= 218 335
imp 336 80
all 337
imp 338 80
* 217 5
+ 340 103
= 341 334
* 217 1
+ 343 17
= 344 334
imp 345 186
imp 342 346
imp 339 347
all 348
all 349
all 350
all 351
all 352
all 353
+ 252 1
= 355 334
imp 356 80
all 357
imp 358 80
* 118 103
+ 360 17
= 361 334
imp 362 80
imp 359 363
imp 364 80
= 7 334
imp 366 80
all 367
imp 368 80
* 118 5
+ 370 1
= 371 334
imp 372 80
imp 369 373
imp 374 80
= 103 5
= 17 1
imp 377 80
imp 376 378
imp 379 80
imp 375 380
imp 365 381
all 382
all 383
all 384
all 385
all 386
all 387
imp 289 314
= 7 118
imp 390 80
all 391
imp 392 80
* 103 17
+ 394 1
= 395 118
imp 396 80
imp 393 397
imp 398 80
imp 399 80
all 400
imp 401 80
imp 295 402
imp 403 80
imp 389 404
imp 405 80
imp 308 279
imp 406 407
imp 295 408
all 409
all 410
all 411
all 412
imp 308 276
imp 406 414
all 415
all 416
all 417
all 418
imp 314 173
imp 227 282
imp 421 80
imp 420 422
imp 423 80
all 277
imp 425 80
imp 424 426
all 427
all 428
all 429
= 199 103
imp 431 80
all 432
imp 433 80
= 199 17
imp 435 80
all 436
imp 437 80
imp 424 274
imp 438 439
imp 434 440
all 441
all 442
all 443
imp 444 80
imp 209 445
imp 446 80
hyp
mp 204 448 448
mp 209 448 448
mp 444 450 448
intro 451
mp 447 449 452
intro 453
intro 454
imp 112 80
= 119 5
imp 457 80
all 458
imp 459 80
imp 460 80
imp 461 393
spec 215 17 448
spec 462 1 463
= 355 103
imp 465 80
all 466
imp 467 80
spec 163 17 448
= 355 66
imp 470 80
all 471
imp 472 80
= 218 394
imp 474 80
all 475
imp 476 80
= 395 5
imp 478 80
all 479
imp 480 80
= 218 5
imp 482 80
all 483
imp 484 80
imp 481 485
imp 477 486
+ 335 1
= 488 17
imp 489 80
all 490
imp 491 80
= 488 5
imp 493 80
all 494
imp 495 80
imp 99 496
imp 492 497
all 498
spec 116 150 448
spec 499 56 500
spec 487 17 501
* 51 103
s 503
+ 504 1
= 505 66
imp 506 80
all 507
imp 508 80
= 355 504
imp 510 80
all 511
imp 512 80
* 51 118
s 514
= 218 515
imp 516 80
all 517
imp 518 80
+ 515 1
= 520 5
imp 521 80
all 522
imp 523 80
imp 524 485
imp 519 525
* 51 17
s 527
spec 499 528 500
spec 526 56 529
= 150 528
= 252 1
imp 532 485
spec 101 150 448
spec 533 528 534
+ 51 17
= 1 504
= 504 1
+ 17 51
+ 1 103
= 104 540
spec 15 17 448
spec 541 51 542
+ 103 51
= 1 544
= 544 1
+ 17 0
s 547
+ 103 0
s 549
= 550 175
add0 17
law 552
refl 548
law 554
subst 551 547 17 553 555
addS 17 0
law 557
subst 546 548 150 556 558
refl 539
law 560
subst 545 539 150 559 561
= 504 175
spec 53 17 448
refl 528
law 565
subst 563 527 17 564 566
subst 538 150 539 562 567
subst 538 539 536 543 568
subst 537 528 536 569 566
subst 532 539 536 543 562
subst 532 536 528 570 571
mp 531 535 572
mp 513 530 573
= 275 66
imp 575 80
all 576
imp 577 80
= 520 394
imp 579 80
all 580
imp 581 80
imp 481 524
imp 582 583
* 51 334
s 585
+ 586 1
= 587 17
imp 588 80
all 589
imp 590 80
= 587 5
imp 592 80
all 593
imp 594 80
imp 99 595
imp 591 596
all 597
spec 116 528 448
spec 598 56 599
spec 584 56 600
= 223 118
imp 602 80
all 603
imp 604 80
= 520 139
imp 606 80
all 607
imp 608 80
imp 460 609
imp 605 610
imp 434 611
= 199 118
imp 613 80
all 614
imp 615 80
+ 528 1
= 617 370
imp 618 80
all 619
imp 620 80
imp 99 621
imp 227 622
imp 616 623
all 624
= 617 139
imp 626 80
all 627
imp 628 80
imp 99 629
imp 227 630
imp 434 631
all 632
all 633
spec 239 51 448
spec 634 5 635
spec 625 17 636
spec 612 1 637
mp 438 638 448
= 223 51
imp 640 80
all 641
imp 642 80
imp 244 244
imp 643 644
imp 99 244
imp 227 646
all 647
spec 116 51 448
spec 648 51 649
spec 645 17 650
spec 83 51 448
mp 643 651 652
= 223 198
imp 654 80
all 655
imp 656 80
= 199 5
imp 658 80
all 659
imp 660 80
imp 661 244
imp 657 662
spec 648 198 649
spec 663 17 664
spec 93 51 448
mp 657 665 666
mp 434 667 448
mp 295 653 668
mp 295 639 669
mp 112 670 448
mp 509 601 671
= 56 56
= 66 1
imp 674 481
spec 101 56 448
spec 675 56 676
refl 56
law 678
mp 673 677 679
mp 578 672 680
mp 509 574 681
mp 473 502 682
imp 289 173
+ 139 1
= 685 118
imp 686 80
imp 393 687
imp 688 80
imp 689 80
all 690
imp 691 80
imp 295 692
imp 693 80
imp 684 694
imp 695 80
all 687
imp 697 80
imp 696 698
= 275 334
imp 700 80
imp 274 701
imp 702 80
imp 703 80
all 704
imp 705 80
imp 227 706
imp 707 80
imp 420 708
imp 709 80
all 701
imp 711 80
imp 710 712
all 713
spec 429 17 448
spec 714 5 715
spec 699 1 716
mp 424 717 448
mp 426 683 718
mp 468 469 719
intro 720
mp 456 464 721
intro 722
intro 723
intro 724
gen 725
gen 726
gen 727
mp 444 455 728
intro 729
imp 308 80
all 731
= 1 118
imp 314 733
= 317 334
imp 735 80
all 736
imp 737 80
imp 738 80
imp 213 739
imp 740 80
imp 227 741
imp 742 80
imp 734 743
imp 744 80
imp 745 80
all 746
imp 747 80
spec 332 17 448
spec 748 5 749
all 397
imp 751 80
spec 397 1 448
= 103 0
imp 754 289
+ 360 1
= 756 334
imp 757 80
imp 369 758
imp 759 80
imp 760 80
all 761
imp 762 80
imp 605 763
imp 764 80
imp 755 765
imp 766 80
imp 754 733
* 118 1
+ 769 5
= 770 334
imp 771 80
all 772
imp 773 80
imp 774 80
imp 393 775
imp 776 80
imp 605 777
imp 778 80
imp 768 779
imp 780 80
imp 781 396
imp 767 782
= 118 0
imp 784 314
= 223 334
imp 786 80
all 787
imp 788 80
v n6
= 7 790
imp 791 80
all 792
imp 793 80
* 334 17
+ 795 1
= 796 790
imp 797 80
imp 794 798
imp 799 80
imp 800 80
all 801
imp 802 80
imp 789 803
imp 804 80
imp 785 805
imp 806 80
= 1 334
imp 784 808
* 334 1
+ 810 5
= 811 790
imp 812 80
all 813
imp 814 80
imp 815 80
imp 369 816
imp 817 80
imp 789 818
imp 819 80
imp 809 820
imp 821 80
imp 822 372
imp 807 823
all 824
v n7
= 395 826
imp 827 80
imp 393 828
imp 829 80
imp 830 80
all 831
imp 832 80
imp 295 833
imp 834 80
imp 389 835
imp 836 80
= 1 790
imp 289 838
= 297 826
imp 840 80
all 841
imp 842 80
imp 843 80
imp 274 844
imp 845 80
imp 295 846
imp 847 80
imp 839 848
imp 849 80
= 275 790
imp 850 851
imp 837 852
all 853
all 854
spec 418 103 448
spec 855 17 856
spec 825 5 857
spec 783 1 858
mp 406 859 448
mp 308 860 448
mp 276 753 861
intro 862
mp 752 448 863
intro 864
gen 865
mp 732 750 866
intro 867
dne 868
intro 869
gen 870
gen 871
gen 872
mp 430 730 873
intro 874
imp 289 80
imp 781 399
imp 767 877
imp 605 878
imp 822 375
imp 807 880
imp 789 881
all 882
imp 851 80
imp 274 884
imp 885 80
imp 850 886
imp 837 887
imp 295 888
all 889
all 890
spec 412 103 448
spec 891 17 892
spec 883 5 893
spec 879 1 894
= 0 17
imp 896 80
= 2 103
imp 898 80
all 899
imp 900 80
= 0 1
imp 902 80
imp 903 244
imp 88 904
spec 192 0 448
spec 905 17 906
spec 88 17 448
mp 901 907 908
refl 0
law 910
subst 173 0 17 448 911
mp 289 448 912
intro 913
mp 897 909 914
mp 295 895 915
mp 406 916 448
mp 308 917 448
mp 276 448 448
intro 919
intro 920
mp 278 918 921
intro 922
dne 923
mp 276 448 924
intro 925
+ 394 5
= 927 1
mp 291 448 448
intro 929
intro 930
mp 307 448 931
intro 932
dne 933
mp 289 934 448
spec 3 1 448
= 927 13
= 394 1
* 0 5
spec 49 5 448
* 1 17
= 394 941
refl 66
law 943
subst 942 17 0 448 944
subst 938 939 0 940 945
refl 275
law 947
subst 937 66 0 946 948
subst 928 2 1 936 949
subst 928 1 103 935 950
mp 276 448 951
intro 952
mp 876 926 953
intro 954
dne 955
intro 956
intro 957
gen 958
gen 959
gen 960
gen 961
mp 419 875 962
intro 963
mp 403 448 448
intro 965
intro 966
mp 405 448 967
intro 968
dne 969
mp 295 970 448
= 151 118
imp 972 80
all 973
imp 974 80
= 927 118
imp 976 80
imp 975 977
imp 978 80
+ 769 17
= 980 334
imp 981 80
all 982
imp 983 80
imp 984 80
imp 975 985
imp 986 80
imp 359 982
imp 988 80
* 334 118
+ 990 1
= 991 790
imp 992 80
imp 794 993
imp 994 80
= 103 1
= 5 17
imp 997 80
imp 996 998
= 151 334
imp 1000 80
all 1001
imp 1002 80
+ 360 5
= 1004 334
imp 1005 80
imp 1003 1006
imp 1007 80
= 355 790
imp 1009 80
all 1010
imp 1011 80
+ 990 17
= 1013 790
imp 1014 80
imp 1012 1015
imp 1016 80
* 334 5
+ 1018 1
= 1019 790
imp 1020 80
imp 794 1021
imp 1022 80
= 118 5
imp 1024 378
imp 1025 80
imp 1023 1026
imp 1017 1027
= 218 826
imp 1029 80
all 1030
imp 1031 80
* 790 334
+ 1033 103
= 1034 826
imp 1035 80
imp 1032 1036
imp 1037 80
= 7 826
imp 1039 80
all 1040
imp 1041 80
* 790 5
+ 1043 1
= 1044 826
imp 1045 80
imp 1042 1046
imp 1047 80
= 334 5
imp 996 80
imp 1049 1050
imp 1051 80
imp 1048 1052
imp 1038 1053
all 1054
v n8
= 355 1056
imp 1057 80
all 1058
imp 1059 80
* 826 790
+ 1061 17
= 1062 1056
imp 1063 80
imp 1060 1064
imp 1065 80
= 7 1056
imp 1067 80
all 1068
imp 1069 80
* 826 5
+ 1071 1
= 1072 1056
imp 1073 80
imp 1070 1074
imp 1075 80
= 790 5
imp 1077 378
imp 1078 80
imp 1076 1079
imp 1066 1080
all 1081
all 1082
v n9
= 355 1084
imp 1085 80
all 1086
imp 1087 80
* 1056 103
+ 1089 17
= 1090 1084
imp 1091 80
imp 1088 1092
imp 1093 80
= 7 1084
imp 1095 80
all 1096
imp 1097 80
* 1056 5
+ 1099 1
= 1100 1084
imp 1101 80
imp 1098 1102
imp 1103 80
imp 1104 380
imp 1094 1105
all 1106
all 1107
all 1108
v n10
= 361 1110
imp 1111 80
imp 359 1112
imp 1113 80
= 371 1110
imp 1115 80
imp 369 1116
imp 1117 80
imp 1118 380
imp 1114 1119
all 1120
all 1121
all 1122
all 1123
spec 387 334 448
spec 1124 118 1125
spec 1109 103 1126
spec 1083 5 1127
spec 1055 1 1128
spec 1028 17 1129
mp 1008 1130 448
mp 989 1131 448
mp 997 448 448
intro 1133
intro 1134
mp 999 1132 1135
intro 1136
dne 1137
subst 995 5 17 1138 448
intro 1139
mp 359 448 448
mp 981 1141 448
intro 1142
mp 989 1140 1143
mp 365 448 1144
intro 1145
gen 1146
mp 983 448 1147
intro 1148
dne 1149
intro 1150
mp 984 448 448
intro 1152
intro 1153
mp 986 448 1154
intro 1155
dne 1156
mp 984 1151 1157
intro 1158
mp 975 448 448
intro 1160
intro 1161
mp 986 448 1162
intro 1163
dne 1164
mp 975 1159 1165
intro 1166
= 5 118
imp 754 1168
imp 605 987
imp 1170 80
imp 1169 1171
mp 1170 448 448
intro 1173
intro 1174
mp 1172 448 1175
intro 1176
dne 1177
mp 605 1178 448
mp 987 1167 1179
intro 1180
mp 396 448 448
intro 1182
intro 1183
mp 398 448 1184
intro 1185
dne 1186
mp 396 1181 1187
intro 1188
mp 393 448 448
intro 1190
intro 1191
mp 398 448 1192
intro 1193
dne 1194
mp 393 1189 1195
intro 1196
mp 399 1197 448
mp 979 448 1198
intro 1199
gen 1200
mp 401 971 1201
intro 1202
dne 1203
intro 1204
intro 1205
intro 1206
gen 1207
gen 1208
gen 1209
gen 1210
mp 413 964 1211
intro 1212
= 334 175
imp 1214 80
all 1215
spec 245 118 448
= 223 252
imp 1218 80
all 1219
imp 1220 80
= 223 217
imp 1222 80
all 1223
imp 1224 80
imp 485 244
imp 1225 1226
spec 648 150 649
spec 1227 118 1228
imp 88 250
spec 157 0 448
spec 1230 17 1231
mp 901 1232 908
mp 1221 1229 1233
intro 1141
intro 1235
mp 364 448 1236
intro 1237
dne 1238
mp 359 1234 1239
mp 789 1217 1240
= 118 17
imp 376 80
imp 1242 1243
imp 1244 80
= 218 6
imp 1246 80
all 1247
imp 1248 80
* 175 118
+ 1250 103
= 1251 790
imp 1252 80
imp 1249 1253
imp 1254 80
* 175 17
+ 1256 5
= 1257 790
imp 1258 80
imp 155 1259
imp 1260 80
= 104 334
imp 1262 80
all 1263
imp 1264 80
+ 334 1
= 1266 103
imp 1267 80
all 1268
imp 1269 80
+ 790 1
= 1271 5
imp 1272 80
all 1273
imp 1274 80
= 8 790
imp 1276 80
all 1277
imp 1278 80
= 334 1
imp 1279 1280
imp 1275 1281
spec 196 118 448
spec 1282 17 1283
= 355 150
imp 1285 80
all 1286
imp 1287 80
* 6 103
+ 1289 17
= 1290 826
+ 55 118
= 1292 826
= 8 118
imp 1294 80
all 1295
imp 1296 80
imp 1293 1297
imp 1291 1298
imp 1288 1299
= 218 252
imp 1301 80
all 1302
imp 1303 80
* 150 5
+ 1305 103
= 1306 1056
* 150 1
+ 1308 334
= 1309 1056
imp 1310 186
imp 1307 1311
imp 1304 1312
all 1313
= 488 217
imp 1315 80
all 1316
imp 1317 80
* 252 5
+ 1319 118
= 1320 1084
+ 257 17
= 1322 1084
imp 1323 186
imp 1321 1324
imp 1318 1325
all 1326
all 1327
= 341 1110
= 344 1110
imp 1330 186
imp 1329 1331
imp 339 1332
all 1333
all 1334
all 1335
v n11
= 341 1337
= 344 1337
imp 1339 186
imp 1338 1340
imp 339 1341
all 1342
all 1343
all 1344
all 1345
spec 353 790 448
spec 1346 1 1347
spec 1336 5 1348
spec 1328 103 1349
spec 1314 17 1350
spec 1300 118 1351
mp 155 1352 448
mp 1258 1353 448
mp 1252 1354 448
mp 1270 1284 1355
= 488 150
imp 1357 80
all 1358
imp 1359 80
* 6 334
+ 1361 118
= 1362 826
+ 55 17
= 1364 826
imp 1365 1279
imp 1363 1366
imp 1360 1367
s 790
+ 1369 1
= 1370 252
imp 1371 80
all 1372
imp 1373 80
+ 1305 334
= 1375 1056
+ 1308 103
= 1377 1056
imp 1378 186
imp 1376 1379
imp 1374 1380
all 1381
s 826
+ 1383 1
= 1384 217
imp 1385 80
all 1386
imp 1387 80
+ 1319 790
= 1389 1084
imp 1390 1324
imp 1388 1391
all 1392
all 1393
spec 1336 103 1348
spec 1394 5 1395
spec 1382 118 1396
spec 1368 17 1397
mp 1249 1398 448
mp 1252 1399 448
mp 1258 1400 448
mp 1265 1356 1401
mp 1242 448 1402
+ 1250 5
= 1251 1404
+ 1 118
= 1406 42
imp 1407 1242
+ 1 334
= 1409 13
imp 1410 1049
all 1411
spec 46 103 448
spec 1412 5 1413
spec 1408 1250 1414
= 1362 1
= 826 1
= 1290 1364
refl 118
law 1419
subst 808 118 17 1402 1420
refl 1257
law 1422
subst 1418 17 118 1421 1423
= 1 1290
subst 1425 1257 790 448 1423
subst 1417 1257 1404 1424 1426
subst 1416 790 1404 1427 448
mp 1405 1415 1428
mp 376 1403 1429
intro 1430
intro 1431
mp 1258 448 448
intro 1433
intro 1434
mp 1260 448 1435
intro 1436
dne 1437
mp 1258 1432 1438
intro 1439
mp 155 448 448
intro 1441
intro 1442
mp 1260 448 1443
intro 1444
dne 1445
mp 155 1440 1446
intro 1447
= 355 5
imp 1449 80
all 1450
imp 1451 80
* 1 103
+ 1453 17
= 1454 826
imp 1455 80
imp 1452 1456
imp 1457 80
subst 1458 334 175 448 448
mp 1261 1448 1459
intro 1460
mp 1252 448 448
intro 1462
intro 1463
mp 1254 448 1464
intro 1465
dne 1466
mp 1252 1461 1467
intro 1468
mp 1249 448 448
intro 1470
intro 1471
mp 1254 448 1472
intro 1473
dne 1474
mp 1249 1469 1475
intro 1476
* 1 334
+ 1478 118
= 1479 826
imp 1480 80
imp 496 1481
imp 1482 80
subst 1483 334 175 448 448
mp 1255 1477 1484
mp 1245 448 1485
intro 1486
gen 1487
mp 1216 1241 1488
intro 1489
dne 1490
intro 1491
intro 1492
gen 1493
gen 1494
gen 1495
gen 1496
gen 1497
gen 1498
mp 388 1213 1499
intro 1500
* 335 17
+ 1502 118
s 1503
+ 1504 1
= 1505 1503
imp 1506 80
all 1507
imp 1508 80
spec 163 341 448
* 335 5
+ 1511 103
+ 1512 1
= 1513 1503
imp 1514 80
all 1515
imp 1516 80
= 1505 1512
imp 1518 80
all 1519
imp 1520 80
* 1369 103
+ 1522 334
s 1523
+ 1524 1
* 1369 17
+ 1526 118
= 1525 1527
imp 1528 80
all 1529
imp 1530 80
+ 1527 1
= 1532 5
imp 1533 80
all 1534
imp 1535 80
= 1525 5
imp 1537 80
all 1538
imp 1539 80
imp 1536 1540
imp 1531 1541
* 1383 118
+ 1543 790
s 1544
+ 1545 1
= 1546 17
imp 1547 80
all 1548
imp 1549 80
= 1546 5
imp 1551 80
all 1552
imp 1553 80
imp 99 1554
imp 1550 1555
all 1556
s 341
spec 116 1558 448
spec 1557 344 1559
spec 1542 341 1560
+ 1502 335
+ 1562 1
= 1563 1512
imp 1564 80
all 1565
imp 1566 80
= 1505 1562
imp 1568 80
all 1569
imp 1570 80
+ 1522 1369
= 1525 1572
imp 1573 80
all 1574
imp 1575 80
+ 1572 1
= 1577 5
imp 1578 80
all 1579
imp 1580 80
imp 1581 1540
imp 1576 1582
+ 340 217
spec 1557 1584 1559
spec 1583 344 1585
+ 1502 217
+ 1587 1
= 1588 1562
imp 1589 80
all 1590
imp 1591 80
= 1505 1587
imp 1593 80
all 1594
imp 1595 80
+ 1522 335
= 1525 1597
imp 1598 80
all 1599
imp 1600 80
+ 1597 1
= 1602 5
imp 1603 80
all 1604
imp 1605 80
imp 1606 1540
imp 1601 1607
+ 340 252
spec 1557 1609 1559
spec 1608 1584 1610
= 1558 1609
= 1504 1
imp 1613 1540
spec 101 1558 448
spec 1614 1609 1615
= 1 1587
addS 340 103
law 1618
refl 1609
law 1620
subst 1617 1609 1558 1619 1621
mp 1612 1616 1622
mp 1596 1611 1623
+ 1502 1
= 1625 1502
imp 1626 80
all 1627
imp 1628 80
+ 1522 1
= 1630 1522
imp 1631 80
all 1632
imp 1633 80
+ 1522 5
= 1602 1635
imp 1636 80
all 1637
imp 1638 80
imp 496 1639
imp 1634 1640
+ 1543 1
= 1642 1543
imp 1643 80
all 1644
imp 1645 80
+ 1543 17
+ 1647 1
+ 1543 5
= 1648 1649
imp 1650 80
all 1651
imp 1652 80
imp 99 1653
imp 1646 1654
all 1655
s 1056
* 1657 334
+ 1658 1
= 1659 103
imp 1660 80
all 1661
imp 1662 80
+ 1658 17
+ 1664 1
= 1665 126
imp 1666 80
all 1667
imp 1668 80
imp 99 1669
imp 1663 1670
all 1671
all 1672
spec 135 340 448
spec 1673 340 1674
spec 1656 252 1675
spec 1641 217 1676
spec 83 340 448
mp 1629 1677 1678
mp 339 1679 448
mp 1592 1624 1680
mp 1571 1586 1681
+ 1511 1
= 1683 1512
imp 1684 80
all 1685
imp 1686 80
= 1563 1511
imp 1688 80
all 1689
imp 1690 80
= 1577 1526
imp 1692 80
all 1693
imp 1694 80
+ 1526 1
= 1696 5
imp 1697 80
all 1698
imp 1699 80
imp 1700 1581
imp 1695 1701
+ 1543 1383
+ 1703 1
= 1704 17
imp 1705 80
all 1706
imp 1707 80
= 1704 5
imp 1709 80
all 1710
imp 1711 80
imp 99 1712
imp 1708 1713
all 1714
spec 116 1584 448
spec 1715 343 1716
spec 1702 344 1717
* 335 150
+ 1719 1
= 1720 1511
imp 1721 80
all 1722
imp 1723 80
= 1563 1719
imp 1725 80
all 1726
imp 1727 80
* 1369 252
= 1577 1729
imp 1730 80
all 1731
imp 1732 80
+ 1729 1
= 1734 5
imp 1735 80
all 1736
imp 1737 80
imp 1738 1581
imp 1733 1739
* 217 6
spec 1715 1741 1716
spec 1740 343 1742
= 1584 1741
= 1562 1
imp 1745 1581
spec 101 1584 448
spec 1746 1741 1747
= 1 1719
mulS 217 5
law 1750
refl 1741
law 1752
subst 1749 1741 1584 1751 1753
mp 1744 1748 1754
mp 1728 1743 1755
= 488 335
imp 1757 80
all 1758
imp 1759 80
= 1370 1369
imp 1761 80
all 1762
imp 1763 80
* 1369 5
= 1734 1765
imp 1766 80
all 1767
imp 1768 80
imp 1452 1769
imp 1764 1770
= 1384 1383
imp 1772 80
all 1773
imp 1774 80
* 1383 17
+ 1776 1
* 1383 5
= 1777 1778
imp 1779 80
all 1780
imp 1781 80
imp 99 1782
imp 1775 1783
all 1784
+ 1657 1
= 1786 103
imp 1787 80
all 1788
imp 1789 80
* 1657 17
+ 1791 1
= 1792 139
imp 1793 80
all 1794
imp 1795 80
imp 99 1796
imp 1790 1797
all 1798
all 1799
spec 148 217 448
spec 1800 217 1801
spec 1785 6 1802
spec 1771 1 1803
spec 83 217 448
mp 1760 1804 1805
mp 168 1806 448
mp 1724 1756 1807
mp 1691 1718 1808
= 344 344
spec 1685 17 448
refl 344
law 1812
mp 1810 1811 1813
intro 1814
mp 1687 1809 1815
mp 1567 1682 1816
mp 1521 1561 1817
= 344 341
= 1512 1
imp 1820 1536
spec 101 344 448
spec 1821 341 1822
= 1 1503
refl 341
law 1825
subst 1824 341 334 448 1826
subst 1820 334 341 1827 448
mp 1819 1823 1828
mp 1517 1818 1829
mp 1509 1510 1830
intro 1831
imp 186 80
spec 215 1 448
spec 214 5 1834
mp 1833 1835 448
mp 168 1832 1836
intro 1837
dne 1838
intro 1839
intro 1840
intro 1841
gen 1842
gen 1843
gen 1844
gen 1845
gen 1846
gen 1847
mp 354 1501 1848
intro 1849
= 275 118
imp 1851 80
imp 274 1852
imp 1853 80
imp 1854 80
all 1855
imp 1856 80
imp 1857 80
all 1858
imp 1859 80
imp 244 1860
spec 287 5 448
spec 1861 1 1862
spec 905 1 906
spec 88 1 448
mp 88 1864 1865
subst 173 0 1 448 911
mp 173 448 1867
intro 1868
mp 903 1866 1869
mp 244 1863 1870
imp 732 80
imp 781 80
all 1873
imp 1874 80
spec 1873 1 448
imp 399 781
imp 375 822
all 1878
imp 886 850
all 1880
all 1881
spec 312 103 448
spec 1882 17 1883
spec 1879 5 1884
spec 1877 1 1885
mp 279 1886 448
mp 308 1876 1887
intro 1888
mp 1875 448 1889
intro 1890
gen 1891
mp 281 448 1892
intro 1893
dne 1894
mp 1872 448 1895
intro 1896
gen 1897
mp 284 1871 1898
intro 1899
dne 1900
mp 331 448 1901
intro 1902
= 5 5
imp 173 1904
+ 56 17
= 1906 17
imp 1907 80
all 1908
imp 1909 80
imp 1910 80
imp 168 1911
imp 1912 80
imp 244 1913
imp 1914 80
imp 1905 1915
imp 1916 80
spec 329 5 448
refl 5
law 1919
intro 1920
mp 1905 448 1921
imp 244 903
spec 171 0 448
spec 1923 1 1924
mp 244 1925 448
= 1 5
refl 1
law 1928
subst 1927 1 0 448 1929
mp 902 1926 1930
intro 1931
dne 1932
intro 1933
mp 1914 1922 1934
intro 1935
mp 1917 1918 1936
intro 1937
mp 331 448 1938
intro 1939
mp 174 1903 1940
intro 1941
dne 1942
gen 1943
gen 1944
mp 333 1850 1945
intro 1946
spec 1923 17 1924
= 223 150
imp 1949 80
all 1950
imp 1951 80
imp 168 244
imp 1952 1953
spec 648 175 649
spec 1954 17 1955
spec 1230 1 1231
mp 88 1957 1865
mp 250 1956 1958
mp 274 448 448
intro 1960
intro 1961
mp 278 448 1962
intro 1963
dne 1964
mp 274 1959 1965
mp 295 1948 1966
refl 17
law 1968
subst 290 17 0 448 1969
mp 896 1967 1970
intro 1971
dne 1972
intro 1973
mp 291 448 1974
mp 274 448 1965
spec 299 5 448
mp 278 448 921
intro 1978
dne 1979
mp 276 1977 1980
intro 1981
mp 301 1976 1982
intro 1983
intro 1984
mp 305 1975 1985
intro 1986
intro 1987
gen 1988
gen 1989
gen 1990
gen 1991
mp 313 1947 1992
intro 1993
spec 245 1 448
mp 244 1995 448
imp 692 80
all 1997
imp 1998 80
imp 706 80
all 2000
imp 2001 80
subst 315 5 175 448 1920
= 7 150
imp 2004 80
all 2005
imp 2006 80
+ 1308 5
= 2008 118
imp 2009 80
all 2010
imp 2011 80
imp 2012 80
imp 2007 2013
imp 2014 80
imp 2015 80
all 2016
spec 269 1 448
spec 268 17 2018
= 7 217
imp 2020 80
all 2021
imp 2022 80
+ 1319 1
= 2024 334
imp 2025 80
imp 2023 2026
imp 2027 80
imp 2028 80
all 2029
imp 2030 80
imp 2031 80
all 2032
imp 2033 80
= 7 335
imp 2035 80
all 2036
imp 2037 80
+ 340 1
= 2039 790
imp 2040 80
imp 2038 2041
imp 2042 80
imp 2043 80
all 2044
imp 2045 80
imp 2046 80
all 2047
imp 2048 80
spec 2047 1 448
= 151 252
imp 2051 80
all 2052
imp 2053 80
imp 2054 2010
imp 2055 80
spec 2029 5 448
mp 2054 448 448
mp 2009 2058 448
intro 2059
mp 2056 2057 2060
intro 2061
mp 2031 2050 2062
intro 2063
mp 2049 448 2064
intro 2065
gen 2066
mp 2011 448 2067
intro 2068
dne 2069
intro 2070
mp 2012 448 448
intro 2072
intro 2073
mp 2014 448 2074
intro 2075
dne 2076
mp 2012 2071 2077
intro 2078
mp 2007 448 448
intro 2080
intro 2081
mp 2014 448 2082
intro 2083
dne 2084
mp 2007 2079 2085
intro 2086
mp 2015 2087 448
mp 2034 448 2088
intro 2089
gen 2090
mp 2017 2019 2091
intro 2092
dne 2093
subst 2002 175 5 2003 2094
mp 1999 448 2095
intro 2096
gen 2097
mp 178 1996 2098
intro 2099
dne 2100
intro 2101
gen 2102
gen 2103
mp 288 1994 2104
intro 2105
= 258 150
imp 2107 80
all 2108
imp 2109 80
imp 2110 80
imp 256 2111
imp 2112 80
imp 2113 80
all 2114
imp 2115 80
imp 268 2116
all 2117
= 2008 0
imp 2119 80
all 2120
imp 2121 80
imp 2122 80
imp 2007 2123
imp 2124 80
imp 2125 80
all 2126
imp 2127 80
ind 268
+ 55 0
= 2130 0
imp 2131 80
all 2132
imp 2133 80
imp 2134 80
imp 250 2135
imp 2136 80
spec 2126 0 448
spec 250 1 448
mp 250 448 2139
* 175 0
+ 2141 0
= 2142 0
spec 2132 0 448
* 6 0
+ 2145 0
= 2146 1
mul0 175
law 2148
add0 2141
law 2150
subst 2147 2141 0 2149 2151
mp 2143 2144 2152
intro 2153
mp 2134 2140 2154
intro 2155
mp 2137 2138 2156
intro 2157
mp 2128 2129 2158
+ 343 5
= 2160 252
imp 2161 80
all 2162
imp 2163 80
imp 2164 80
imp 2023 2165
imp 2166 80
imp 2167 80
all 2168
imp 2169 80
mp 262 448 448
intro 2171
intro 2172
mp 264 448 2173
intro 2174
dne 2175
* 335 1
+ 2177 5
= 2178 217
imp 2179 80
all 2180
imp 2181 80
imp 2182 80
imp 2038 2183
imp 2184 80
imp 2185 80
all 2186
imp 2187 80
= 6 252
imp 2189 80
s 150
+ 2191 1
= 2192 217
imp 2193 80
all 2194
imp 2195 80
+ 343 150
= 2197 252
imp 2198 80
all 2199
imp 2200 80
imp 2201 80
imp 2196 2202
imp 2203 80
spec 2186 6 448
= 151 217
imp 2206 80
all 2207
imp 2208 80
= 150 1
imp 2210 80
s 252
+ 2212 1
= 2213 5
imp 2214 80
all 2215
imp 2216 80
imp 2211 2217
imp 1452 2218
spec 192 6 448
spec 2219 252 2220
mp 2209 2221 448
mp 2190 2222 448
mp 2196 448 2223
+ 257 6
= 2225 150
spec 2199 1 448
+ 340 150
= 2228 1
s 258
+ 340 17
s 2231
= 2232 175
refl 2230
law 2234
subst 2233 258 17 448 2235
addS 257 5
law 2237
subst 2229 2230 150 2236 2238
mp 2226 2227 2239
intro 2240
mp 2201 2224 2241
intro 2242
mp 2204 2205 2243
intro 2244
mp 2188 448 2245
intro 2246
+ 343 0
= 2248 252
imp 2249 80
all 2250
imp 2251 80
imp 2252 80
imp 1225 2253
imp 2254 80
spec 2186 0 448
spec 250 103 448
mp 1225 448 2257
* 252 175
+ 2259 0
= 2260 150
spec 2250 175 448
+ 1741 0
= 2263 1
+ 257 252
= 1584 1
+ 61 1
+ 61 150
= 2267 2268
= 1 217
= 1 150
refl 6
law 2272
subst 2271 6 252 448 2273
refl 252
law 2275
subst 2270 252 6 2274 2276
+ 55 6
refl 2278
law 2279
subst 2269 6 252 2277 2280
subst 2266 2225 150 2239 2281
mulS 252 1
law 2283
add0 2259
law 2285
subst 2264 2259 2265 2284 2286
subst 2264 2265 150 2282 2287
mp 2261 2262 2288
intro 2289
mp 2252 2258 2290
intro 2291
mp 2255 2256 2292
intro 2293
mp 2188 448 2294
intro 2295
mp 2190 2247 2296
intro 2297
dne 2298
mp 2188 448 2299
intro 2300
gen 2301
mp 261 2176 2302
intro 2303
dne 2304
intro 2305
mp 256 448 448
intro 2307
intro 2308
mp 264 448 2309
intro 2310
dne 2311
mp 256 2306 2312
mp 2170 448 2313
intro 2314
gen 2315
mp 267 448 2316
intro 2317
dne 2318
intro 2319
gen 2320
mp 2118 2159 2321
gen 2322
mp 270 2106 2323
intro 2324
gen 1958
mp 251 2325 2326
intro 2327
spec 180 1 448
mp 174 2329 1932
intro 2330
gen 2331
mp 246 2328 2332
intro 2333
* 217 17
+ 2335 1
= 2336 139
imp 2337 80
all 2338
imp 2339 80
= 229 2335
imp 2341 80
all 2342
imp 2343 80
* 334 103
s 2345
+ 2346 1
* 335 103
= 2347 2348
imp 2349 80
all 2350
imp 2351 80
+ 2348 1
= 2353 5
imp 2354 80
all 2355
imp 2356 80
= 2347 5
imp 2358 80
all 2359
imp 2360 80
imp 2357 2361
imp 2352 2362
* 790 118
s 2364
+ 2365 1
= 2366 17
imp 2367 80
all 2368
imp 2369 80
= 2366 5
imp 2371 80
all 2372
imp 2373 80
imp 99 2374
imp 2370 2375
all 2376
s 139
spec 116 2378 448
spec 2377 1319 2379
spec 2363 67 2380
+ 137 51
+ 2382 1
= 2383 2335
imp 2384 80
all 2385
imp 2386 80
= 229 2382
imp 2388 80
all 2389
imp 2390 80
+ 2345 51
= 2347 2392
imp 2393 80
all 2394
imp 2395 80
+ 2392 1
= 2397 5
imp 2398 80
all 2399
imp 2400 80
imp 2401 2361
imp 2396 2402
+ 139 51
spec 2377 2404 2379
spec 2403 1319 2405
= 2378 2404
= 228 1
imp 2408 2361
spec 101 2378 448
spec 2409 2404 2410
* 5 103
+ 51 2412
= 1 2382
= 2382 1
+ 2412 51
* 17 118
+ 2417 1
+ 1 2417
= 2418 2419
spec 15 2412 448
spec 2420 51 2421
+ 1 51
= 2382 2423
* 1 118
= 769 2425
spec 63 103 448
spec 2426 5 2427
refl 2404
law 2429
subst 2424 139 2412 2428 2430
subst 2415 2416 2413 2422 2431
subst 2414 2404 2413 2432 2430
s 2412
+ 2417 51
= 1 2435
= 2435 1
+ 2412 0
s 2438
+ 2417 0
s 2440
= 2441 175
add0 2412
law 2443
refl 2439
law 2445
subst 2442 2438 2412 2444 2446
addS 2412 0
law 2448
subst 2437 2439 2434 2447 2449
refl 2416
law 2451
subst 2436 2416 2434 2450 2452
= 228 175
refl 2378
law 2455
subst 2454 139 2412 2428 2456
subst 2408 2434 2416 2453 2457
subst 2408 2416 2413 2422 2458
subst 2408 2413 2404 2433 2459
mp 2407 2411 2460
mp 2391 2406 2461
+ 137 17
+ 2463 1
= 2464 2335
imp 2465 80
all 2466
imp 2467 80
= 2383 2463
imp 2469 80
all 2470
imp 2471 80
+ 2345 103
= 2397 2473
imp 2474 80
all 2475
imp 2476 80
+ 2473 1
= 2478 5
imp 2479 80
all 2480
imp 2481 80
imp 2482 2401
imp 2477 2483
+ 2364 51
+ 2485 1
= 2486 17
imp 2487 80
all 2488
imp 2489 80
= 2486 5
imp 2491 80
all 2492
imp 2493 80
imp 99 2494
imp 2490 2495
all 2496
+ 139 5
spec 116 2404 448
spec 2497 2498 2499
spec 2484 1319 2500
= 138 137
imp 2502 80
all 2503
imp 2504 80
+ 2345 1
= 2506 2345
imp 2507 80
all 2508
imp 2509 80
+ 2345 5
= 2397 2511
imp 2512 80
all 2513
imp 2514 80
imp 244 2515
imp 2510 2516
+ 2364 1
= 2518 2364
imp 2519 80
all 2520
imp 2521 80
+ 2364 17
+ 2523 1
+ 2364 5
= 2524 2525
imp 2526 80
all 2527
imp 2528 80
imp 99 2529
imp 2522 2530
all 2531
* 826 334
+ 2533 1
= 2534 103
imp 2535 80
all 2536
imp 2537 80
+ 2533 17
+ 2539 1
= 2540 126
imp 2541 80
all 2542
imp 2543 80
imp 99 2544
imp 2538 2545
all 2546
all 2547
spec 135 139 448
spec 2548 139 2549
spec 2532 51 2550
spec 2517 5 2551
spec 83 139 448
mp 2505 2552 2553
mp 227 2554 448
mp 2472 2501 2555
= 2498 1319
= 2463 1
imp 2558 2482
spec 101 2498 448
spec 2559 1319 2560
+ 5 2412
= 1 2335
= 2335 1
+ 51 103
* 2565 5
+ 51 118
* 2567 17
= 2568 1
* 51 5
+ 2570 139
+ 527 137
= 2572 1
+ 5 139
+ 17 137
= 2575 25
refl 2574
law 2577
subst 2576 139 2412 2428 2578
+ 1 137
= 2572 2580
spec 53 5 448
refl 2571
law 2583
subst 2581 2570 5 2582 2584
subst 2573 2574 2562 2579 2585
* 2567 1
+ 52 769
= 2587 2588
+ 51 5
* 2590 1
+ 52 56
= 2591 2592
all 2593
spec 77 51 448
spec 2594 103 2595
spec 2589 5 2596
subst 2569 2571 2562 2586 2597
= 2335 941
= 217 1
= 119 1406
spec 15 103 448
spec 2601 51 2602
+ 118 51
= 1 2604
= 2604 1
+ 118 0
s 2607
= 2608 175
add0 103
law 2610
refl 550
law 2612
subst 2609 549 103 2611 2613
addS 103 0
law 2615
subst 2606 550 252 2614 2616
refl 544
law 2618
subst 2605 544 252 2617 2619
subst 2600 544 2565 2603 2620
refl 1319
law 2622
subst 2599 252 2565 2621 2623
subst 2564 2566 2562 2598 2624
subst 2563 1319 2562 2625 2623
+ 2412 5
spec 2420 5 2421
= 2463 42
refl 2498
law 2630
subst 2629 139 2412 2428 2631
subst 2558 2627 2562 2628 2632
subst 2558 2562 1319 2626 2633
mp 2557 2561 2634
mp 2468 2556 2635
mp 2387 2462 2636
mp 2344 2381 2637
= 488 118
imp 2639 80
all 2640
imp 2641 80
= 2353 370
imp 2643 80
all 2644
imp 2645 80
imp 112 2646
imp 2642 2647
= 1370 334
imp 2649 80
all 2650
imp 2651 80
= 1696 1018
imp 2653 80
all 2654
imp 2655 80
imp 99 2656
imp 2652 2657
all 2658
= 1384 103
imp 2660 80
all 2661
imp 2662 80
= 1777 139
imp 2664 80
all 2665
imp 2666 80
imp 99 2667
imp 2663 2668
all 2669
all 2670
spec 148 252 448
spec 2671 17 2672
spec 2659 5 2673
spec 2648 1 2674
mp 222 2675 448
mp 99 2676 448
mp 2340 2638 2677
intro 2678
intro 2679
intro 2680
gen 2681
gen 2682
gen 2683
gen 2684
mp 240 2334 2685
intro 2686
imp 1927 80
spec 192 1 448
spec 191 5 2689
= 8 103
imp 2691 80
all 2692
imp 2693 80
imp 456 2694
spec 188 5 448
spec 2695 1 2696
mp 182 2697 448
mp 186 2690 2698
imp 377 112
spec 101 5 448
spec 2700 1 2701
subst 1927 1 5 448 1929
mp 95 2702 2703
mp 99 448 2704
intro 2705
mp 2688 2699 2706
intro 2707
gen 2708
gen 2709
mp 216 2687 2710
intro 2711
spec 163 51 448
mp 208 2713 448
intro 2714
mp 209 2712 2715
intro 2716
= 2 51
imp 2718 80
all 2719
imp 2720 80
imp 88 661
imp 203 2722
imp 99 661
imp 438 2724
all 2725
spec 116 198 448
spec 2726 0 2727
spec 2723 51 2728
mp 203 2729 448
spec 88 51 448
mp 2721 2730 2731
mp 208 2713 2732
intro 2733
mp 204 2717 2734
intro 2735
= 151 17
imp 2737 80
all 2738
imp 2739 80
spec 163 5 448
= 355 17
imp 2742 80
all 2743
imp 2744 80
imp 99 1452
imp 2745 2746
= 218 17
imp 2748 80
all 2749
imp 2750 80
imp 99 485
imp 2751 2752
all 2753
spec 116 6 448
spec 2754 1 2755
spec 2747 5 2756
imp 378 1452
imp 112 2758
spec 192 5 448
spec 2759 1 2760
mp 99 2761 448
mp 169 2762 448
mp 168 2757 2763
mp 186 2764 448
mp 2740 2741 2765
intro 2766
dne 2767
intro 2768
intro 2769
gen 2770
gen 2771
mp 197 2736 2772
intro 2773
mp 174 2329 448
spec 220 1 448
+ 217 5
= 2777 1
= 1 124
refl 126
law 2780
subst 2779 126 17 448 2781
subst 290 17 126 2782 1969
= 2777 119
+ 51 540
+ 103 175
+ 118 6
= 1 2787
= 2787 1
+ 103 223
+ 118 2590
= 2791 1
+ 51 104
+ 118 5
+ 51 2794
= 2795 223
spec 2601 1 2602
refl 2793
law 2798
subst 2796 104 540 2797 2799
+ 118 223
+ 51 119
= 2801 2802
+ 334 8
+ 5 1266
= 2804 2805
all 2806
spec 34 103 448
spec 2807 51 2808
spec 2803 1 2809
subst 2792 2793 2785 2800 2810
= 2787 119
= 6 1
spec 15 1 448
spec 14 51 2814
+ 5 51
= 1 2816
= 2816 1
+ 1 0
s 2819
+ 5 0
s 2821
= 2822 175
add0 1
law 2824
refl 2820
law 2826
subst 2823 2819 1 2825 2827
addS 1 0
law 2829
subst 2818 2820 175 2828 2830
refl 2423
law 2832
subst 2817 2423 175 2831 2833
subst 2813 2423 223 2815 2834
refl 2786
law 2836
subst 2812 175 223 2835 2837
subst 2789 2790 2785 2811 2838
subst 2788 2786 2785 2839 2837
+ 2565 1
+ 2567 5
= 2842 1
+ 2567 1
= 2844 2802
+ 2590 1
+ 51 8
= 2846 2847
all 2848
spec 23 51 448
spec 2849 103 2850
spec 2845 1 2851
subst 2843 2793 2785 2800 2852
= 2777 13
refl 355
law 2855
subst 2854 252 2565 2621 2856
subst 2778 2841 2785 2853 2857
subst 2778 2785 2786 2840 2858
subst 2784 175 5 2003 2859
subst 2778 126 17 2783 2860
mp 2742 2776 2861
intro 2862
mp 222 448 2863
intro 2864
gen 2865
mp 178 2775 2866
intro 2867
dne 2868
mp 2745 448 2869
intro 2870
= 103 104
= 1 549
refl 547
law 2874
subst 2873 547 17 553 2875
subst 2872 0 1 1930 2876
subst 996 25 5 448 2877
mp 37 448 2878
intro 2879
dne 2880
mp 2745 448 2881
intro 2882
mp 174 2871 2883
intro 2884
dne 2885
mp 2745 448 2886
intro 2887
gen 2888
mp 98 448 2889
intro 2890
dne 2891
intro 2892
intro 2893
gen 2894
gen 2895
mp 193 2774 2896
intro 2897
imp 168 80
= 8 150
imp 2900 80
all 2901
imp 2902 80
imp 2899 2903
all 2904
imp 188 2905
all 2906
imp 88 80
= 8 0
imp 2909 80
all 2910
imp 2911 80
imp 2908 2912
all 2913
ind 188
mp 88 448 1865
intro 2916
dne 2917
intro 2918
gen 2919
mp 2914 2915 2920
= 25 252
imp 2922 80
all 2923
imp 2924 80
= 8 217
imp 2926 80
all 2927
imp 2928 80
spec 157 1 448
spec 156 17 2930
imp 461 1297
spec 2932 1 448
imp 460 1249
spec 157 17 448
spec 2934 1 2935
mp 112 2936 448
subst 485 175 5 2003 2937
mp 2745 448 2938
intro 2939
mp 456 2933 2940
mp 2694 2931 2941
subst 2929 175 5 2003 2942
mp 2925 448 2943
intro 2944
gen 2945
mp 178 2775 2946
intro 2947
dne 2948
mp 2903 448 2949
intro 2950
= 8 252
imp 2952 80
all 2953
imp 2954 80
spec 88 6 448
subst 2955 0 1 1930 2956
mp 2903 448 2957
intro 2958
mp 174 2951 2959
intro 2960
dne 2961
intro 2962
gen 2963
intro 2964
gen 2965
mp 2907 2921 2966
mp 189 2898 2967
intro 2968
= 175 0
imp 2970 80
= 6 175
imp 2972 80
all 2973
imp 2974 80
imp 2971 2975
imp 180 2976
all 2977
= 0 0
imp 2979 80
= 0 175
imp 2981 80
all 2982
imp 2983 80
imp 2980 2984
ind 180
mp 2979 448 911
intro 2987
dne 2988
intro 2989
mp 2985 2986 2990
= 175 175
spec 2973 1 448
refl 175
law 2994
mp 2992 2993 2995
intro 2996
intro 2997
intro 2998
gen 2999
mp 2978 2991 3000
mp 181 2969 3001
intro 3002
mp 168 2757 448
spec 101 1 448
spec 100 5 3005
subst 315 5 1 448 1920
mp 1927 3006 3007
mp 186 3004 3008
mp 2740 2741 3009
intro 3010
intro 3011
gen 3012
gen 3013
mp 172 3003 3014
intro 3015
nz 1
law 3017
+ 5 175
= 3019 2821
+ 1 6
= 3021 2819
= 6 0
imp 3022 3023
+ 1 150
= 3025 13
= 150 5
imp 3026 3027
all 3028
spec 46 175 448
spec 3029 0 3030
spec 3024 5 3031
+ 17 6
= 3033 1
+ 150 5
= 3035 1
= 1 547
add0 5
law 3038
refl 2821
law 3040
subst 3037 2821 5 3039 3041
subst 3036 5 2821 3042 448
+ 51 13
= 1 3035
+ 536 5
= 3046 1
+ 51 18
= 3048 223
= 25 42
spec 15 5 448
spec 3050 1 3051
refl 2847
law 3053
subst 3049 8 13 3052 3054
+ 536 1
+ 51 25
= 3056 3057
spec 2849 5 2850
spec 3058 1 3059
subst 3047 2847 3044 3055 3060
= 3035 13
spec 3050 51 3051
= 1 539
= 539 1
= 548 175
refl 2822
law 3067
subst 3066 2821 5 3039 3068
addS 5 0
law 3070
subst 3065 2822 6 3069 3071
refl 2816
law 3073
subst 3064 2816 6 3072 3074
subst 2210 2816 2590 3063 3075
refl 7
law 3077
subst 3062 6 2590 3076 3078
subst 3036 2846 3044 3061 3079
subst 3045 7 3044 3080 3078
+ 5 223
+ 17 2590
= 3083 1
+ 17 223
= 3085 3057
+ 103 8
+ 5 104
= 3087 3088
all 3089
spec 34 5 448
spec 3090 51 3091
spec 3086 1 3092
subst 3084 2847 3044 3055 3093
= 3033 25
refl 3019
law 3096
subst 3095 175 223 2835 3097
subst 3034 3082 3044 3094 3098
subst 3034 3044 7 3081 3099
subst 3034 7 2821 3043 3100
mp 3020 3032 3101
mp 2970 3018 3102
mp 80 448 3103
intro 3104
gen 3105
mp 161 448 3106
intro 3107
dne 3108
intro 3109
gen 3110
mp 164 3016 3111
intro 3112
spec 1286 1 448
+ 252 5
= 3115 175
= 1 126
refl 25
law 3118
subst 3117 25 5 448 3119
subst 315 5 25 3120 1920
= 3115 1
+ 51 42
s 25
s 126
= 1 3125
= 3125 1
+ 42 51
+ 5 103
+ 3129 51
= 3130 1
+ 1 536
= 3082 2847
spec 34 1 448
spec 33 51 3134
spec 3133 17 3135
+ 1 539
+ 5 544
= 3138 8
refl 3137
law 3140
subst 3139 539 536 543 3141
+ 3129 1
= 3143 3088
spec 23 1 448
spec 22 17 3145
spec 3144 51 3146
subst 3131 3137 3132 3142 3147
subst 3131 3132 3123 3136 3148
s 42
= 1 3130
+ 42 0
s 3152
+ 3129 0
s 3154
= 3155 175
add0 42
law 3157
refl 3153
law 3159
subst 3156 3152 42 3158 3160
addS 42 0
law 3162
subst 3131 3153 3150 3161 3163
refl 3128
law 3165
subst 3151 3128 3150 3164 3166
= 3125 175
spec 541 1 542
refl 3124
law 3170
subst 3168 25 42 3169 3171
subst 3127 3150 3128 3167 3172
subst 3127 3128 3123 3149 3173
subst 3126 3124 3123 3174 3171
+ 2565 5
= 3176 1
+ 51 126
= 3178 223
refl 3057
law 3180
subst 3179 25 42 3169 3181
= 2841 2793
spec 2849 17 2850
spec 3183 1 3184
subst 3177 3057 3123 3182 3185
= 3115 13
refl 151
law 3188
subst 3187 150 536 571 3189
subst 3122 3056 3123 3186 3190
subst 3122 3123 3124 3175 3191
subst 3116 25 5 3121 3192
mp 152 3114 3193
intro 3194
mp 1288 448 3195
intro 3196
gen 3197
mp 98 448 3198
intro 3199
dne 3200
intro 3201
gen 3202
gen 3203
mp 158 3113 3204
intro 3205
= 2506 137
imp 3207 80
all 3208
imp 3209 80
= 2518 2345
imp 3211 80
all 3212
imp 3213 80
+ 2412 769
+ 2345 3215
= 3216 137
spec 3212 3215 448
+ 2417 61
+ 2364 3219
= 3220 1453
+ 334 5
+ 790 17
= 1 3223
refl 3222
law 3225
subst 3224 3222 118 448 3226
subst 808 118 3222 3227 1420
* 3223 5
+ 2417 3229
+ 2364 3230
* 3223 1
= 3231 3232
= 1 2794
refl 104
law 3235
subst 3234 104 17 448 3236
subst 290 17 104 3237 1969
= 3231 1
* 103 334
+ 2412 3240
+ 1478 3241
+ 61 3242
* 3222 104
* 3223 2794
= 1 3245
= 3245 1
+ 5 334
* 3248 540
+ 17 790
+ 5 118
* 3250 3251
= 3252 1
+ 61 2412
+ 1478 3240
+ 3254 3255
* 5 17
+ 3257 2417
* 5 790
* 118 790
+ 3259 3260
+ 3258 3261
= 3262 1
+ 2412 3255
+ 61 3264
+ 2417 3261
+ 3257 3266
+ 3257 1
= 3267 3268
+ 3259 1
+ 2417 3270
+ 3259 2418
= 3271 3272
+ 3240 8
+ 3240 1
+ 5 3275
= 3274 3276
all 3277
spec 34 2412 448
spec 3278 1478 3279
spec 3273 3240 3280
refl 3265
law 3282
subst 3269 3264 3242 3281 3283
+ 3258 1
+ 3257 2418
= 3285 3286
* 17 103
+ 3288 5
+ 3289 1
+ 3288 8
= 3290 3291
all 3292
spec 23 61 448
spec 3293 2412 3294
spec 3287 3255 3295
subst 3263 3265 3243 3284 3296
* 5 540
* 334 540
+ 3298 3299
* 17 3251
* 790 3251
+ 3301 3302
= 3303 1
+ 3254 3299
+ 3258 3302
= 3306 3285
= 3302 1
+ 810 2345
+ 1043 2364
= 3310 1
+ 1478 2345
+ 3259 2364
= 3313 3270
* 790 1
* 1 790
= 3315 3316
spec 63 334 448
spec 3317 103 3318
refl 3312
law 3320
subst 3314 2345 3240 3319 3321
+ 1 2364
= 3310 3323
spec 3317 1 3318
refl 3309
law 3326
subst 3324 810 1478 3325 3327
subst 3311 3312 3255 3322 3328
* 790 8
+ 1043 3315
= 3330 3331
* 826 8
* 826 1
+ 1071 3334
= 3333 3335
all 3336
spec 71 334 448
spec 3337 1 3338
spec 3332 103 3339
subst 3308 3309 3255 3329 3340
refl 3305
law 3342
subst 3307 3299 3255 3341 3343
+ 1 3302
= 3303 3345
= 3301 1
+ 56 2412
+ 66 2417
= 3349 2419
= 67 941
spec 63 5 448
spec 3351 1 3352
refl 3348
law 3354
subst 3350 56 61 3353 3355
* 103 8
+ 139 296
= 3357 3358
all 3359
spec 71 5 448
spec 3360 1 3361
spec 69 103 3362
subst 3347 3348 3254 3356 3363
refl 3300
law 3365
subst 3346 3298 3254 3364 3366
subst 3304 3305 3256 3344 3367
* 3250 1
+ 67 3315
= 3369 3370
* 126 1
+ 296 56
= 3372 3373
all 3374
spec 77 5 448
spec 3375 334 3376
spec 3371 540 3377
subst 3253 3300 3256 3368 3378
subst 3253 3256 3243 3297 3379
* 3248 104
* 3250 2794
= 3382 3369
refl 3381
law 3384
subst 3383 104 540 2797 3385
* 1 2794
= 3245 3387
+ 1 790
= 1271 3389
spec 15 334 448
spec 3390 5 3391
refl 3244
law 3393
subst 3388 3222 3248 3392 3394
subst 3247 3381 3249 3386 3395
subst 3247 3249 3243 3380 3396
subst 3246 3244 3243 3397 3394
+ 1478 2412
+ 61 3399
+ 3240 3400
+ 3259 2417
+ 3257 3402
+ 3260 3403
= 3404 1
+ 3240 3399
+ 61 3406
+ 3260 3402
+ 3257 3408
= 3409 3268
= 3408 1
+ 3240 2412
+ 1478 3412
+ 3260 2417
+ 3259 3414
= 3415 3270
+ 3260 1
+ 1 3260
= 3417 3418
spec 15 3240 448
spec 3419 2412 3420
refl 3413
law 3422
subst 3416 3412 3241 3421 3423
+ 3260 3270
+ 3259 3417
= 3425 3426
* 334 826
+ 3428 8
+ 3428 1
+ 5 3430
= 3429 3431
all 3432
spec 34 3240 448
spec 3433 1478 3434
spec 3427 2412 3435
subst 3411 3413 3242 3424 3436
refl 3407
law 3438
subst 3410 3406 3242 3437 3439
+ 3260 3268
+ 3257 3417
= 3441 3442
spec 3433 61 3434
spec 3443 3399 3444
subst 3405 3407 3243 3440 3445
* 3222 1
+ 2412 3447
+ 3240 3448
+ 3260 3230
= 3450 3417
= 3230 1
+ 61 1478
+ 2412 3453
+ 3257 3259
+ 2417 3455
= 3456 1
+ 2412 1478
+ 61 3458
+ 2417 3259
+ 3257 3460
= 3461 3268
spec 2420 1478 2421
refl 3459
law 3464
subst 3462 3458 3399 3463 3465
+ 2417 3268
= 3467 3286
spec 3278 61 3279
spec 3468 1478 3469
subst 3457 3459 3400 3466 3470
= 3230 2418
= 3229 1
* 3248 1
* 3250 5
= 3475 1
+ 56 810
+ 66 1043
= 3478 1
+ 61 810
+ 3257 1043
= 3481 3268
refl 3480
law 3483
subst 3482 810 1478 3325 3484
+ 1 1043
= 3478 3486
refl 3477
law 3488
subst 3487 56 61 3353 3489
subst 3479 3480 3453 3485 3490
spec 3371 1 3377
subst 3476 3477 3453 3491 3492
= 3229 61
refl 3447
law 3495
subst 3494 3222 3248 3392 3496
subst 3473 3474 3453 3493 3497
refl 3448
law 3499
subst 3472 3447 3453 3498 3500
subst 3452 3454 3400 3471 3501
refl 3449
law 3503
subst 3451 3448 3400 3502 3504
+ 1 3230
= 3231 3506
+ 2345 3448
refl 3508
law 3509
subst 3507 2345 3240 3319 3510
subst 3239 3449 3401 3505 3511
subst 3239 3401 3243 3446 3512
subst 3239 3243 3244 3398 3513
subst 3233 104 17 3238 3514
subst 3221 3222 118 3228 3515
mp 3217 3218 3516
intro 3517
mp 3214 448 3518
intro 3519
gen 3520
mp 107 448 3521
intro 3522
dne 3523
mp 3210 448 3524
intro 3525
gen 3526
mp 122 448 3527
intro 3528
dne 3529
intro 3530
intro 3531
gen 3532
gen 3533
gen 3534
gen 3535
mp 149 3206 3536
intro 3537
+ 334 103
+ 3539 1
= 3540 124
imp 3541 80
all 3542
imp 3543 80
+ 790 118
+ 3545 1
= 3546 3539
imp 3547 80
all 3548
imp 3549 80
+ 3539 8
= 3551 124
spec 3548 8 448
+ 3545 18
= 3554 540
+ 3223 1
= 3554 3556
= 3554 1
+ 103 334
+ 5 3559
+ 1 3560
+ 3222 104
+ 3223 2794
= 1 3563
= 3563 1
+ 3248 540
+ 3250 3251
= 3567 1
+ 1 3559
+ 5 3569
spec 3090 1 3091
spec 32 3559 3571
+ 334 540
+ 5 3573
+ 790 3251
+ 17 3575
= 3576 25
= 3575 1
+ 1 3539
+ 5 3545
= 3580 8
spec 3390 103 3391
refl 3579
law 3583
subst 3581 3539 3559 3582 3584
+ 790 8
+ 5 1271
= 3586 3587
+ 826 8
+ 826 1
+ 5 3590
= 3589 3591
all 3592
spec 34 334 448
spec 3593 1 3594
spec 3588 103 3595
subst 3578 3579 3569 3585 3596
refl 3574
law 3598
subst 3577 3573 3569 3597 3599
+ 3250 1
+ 17 1271
= 3601 3602
+ 126 1
= 3604 3087
all 3605
spec 23 5 448
spec 3606 334 3607
spec 3603 540 3608
subst 3568 3574 3570 3600 3609
subst 3568 3570 3561 3572 3610
+ 3248 104
+ 3250 2794
= 3613 3601
refl 3612
law 3615
subst 3614 104 540 2797 3616
+ 1 2794
= 3563 3618
refl 3562
law 3620
subst 3619 3222 3248 3392 3621
subst 3565 3612 3566 3617 3622
subst 3565 3566 3561 3611 3623
subst 3564 3562 3561 3624 3621
+ 3559 13
+ 118 790
+ 5 17
+ 3627 3628
= 3629 1
+ 1 3248
+ 103 3631
+ 5 3250
+ 118 3633
= 3634 1
+ 103 3248
+ 1 3636
+ 118 3250
+ 5 3638
= 3639 8
+ 118 25
+ 17 119
= 3641 3642
spec 2807 5 2808
spec 3643 334 3644
refl 3637
law 3646
subst 3640 3636 3560 3645 3647
+ 118 8
+ 5 119
= 3649 3650
spec 2807 1 2808
spec 3651 3248 3652
subst 3635 3637 3561 3648 3653
+ 334 13
+ 103 3655
+ 790 3628
+ 118 3657
= 3658 119
= 3657 1
+ 1 3222
+ 5 3223
= 3662 8
refl 3661
law 3664
subst 3663 3222 3248 3392 3665
spec 3588 5 3595
subst 3660 3661 3631 3666 3667
refl 3656
law 3669
subst 3659 3655 3631 3668 3670
+ 3627 1
+ 118 1271
= 3672 3673
+ 3222 1
= 3675 2804
all 3676
spec 23 103 448
spec 3677 334 3678
spec 3674 13 3679
subst 3630 3656 3632 3671 3680
subst 3630 3632 3561 3654 3681
+ 3559 8
+ 3627 18
= 3684 3672
refl 3683
law 3686
subst 3685 8 13 3052 3687
+ 1 18
= 3554 3689
refl 3551
law 3691
subst 3690 3539 3559 3582 3692
subst 3558 3683 3626 3688 3693
subst 3558 3626 3561 3682 3694
subst 3558 3561 3562 3625 3695
subst 3557 104 17 3238 3696
subst 3555 3222 118 3228 3697
mp 3552 3553 3698
intro 3699
mp 3550 448 3700
intro 3701
gen 3702
mp 107 448 3703
intro 3704
dne 3705
mp 3544 448 3706
intro 3707
gen 3708
mp 122 448 3709
intro 3710
dne 3711
intro 3712
intro 3713
gen 3714
gen 3715
gen 3716
gen 3717
mp 136 3538 3718
intro 3719
= 119 17
imp 3721 80
all 3722
imp 3723 80
= 3649 17
spec 1268 8 448
+ 334 18
= 3727 1
= 3727 13
+ 334 17
= 1 3730
refl 2794
law 3732
subst 3731 2794 103 448 3733
refl 103
law 3735
subst 733 103 2794 3734 3736
+ 1 3251
+ 2794 1
+ 3730 5
= 1 3740
= 3740 1
+ 3251 1
+ 17 334
+ 3744 5
= 3745 1
+ 5 1406
spec 32 118 3571
+ 17 3222
= 3749 25
= 1266 1409
spec 15 118 448
spec 3751 1 3752
refl 3650
law 3754
subst 3750 119 1406 3753 3755
+ 3744 1
+ 17 1266
= 3757 3758
spec 3606 118 3607
spec 3759 1 3760
subst 3746 3650 3747 3756 3761
subst 3746 3747 3738 3748 3762
= 3740 13
spec 3751 5 3752
refl 3739
law 3766
subst 3764 2794 3251 3765 3767
subst 3742 3743 3738 3763 3768
subst 3741 3739 3738 3769 3767
+ 118 13
+ 334 3628
= 3772 1
+ 5 3730
= 3774 8
refl 3618
law 3776
subst 3775 2794 3251 3765 3777
all 3588
spec 34 118 448
spec 3779 1 3780
spec 2806 5 3781
subst 3773 3618 3738 3778 3782
= 3727 1266
refl 3649
law 3785
subst 3784 8 13 3052 3786
subst 3728 3771 3738 3783 3787
subst 3728 3738 3739 3770 3788
subst 3729 2794 103 3737 3789
subst 3728 104 17 3238 3790
mp 3725 3726 3791
intro 3792
mp 1270 448 3793
intro 3794
gen 3795
mp 107 448 3796
intro 3797
dne 3798
mp 3724 448 3799
intro 3800
gen 3801
mp 107 448 3802
intro 3803
dne 3804
intro 3805
intro 3806
gen 3807
gen 3808
gen 3809
mp 117 3720 3810
intro 3811
= 2821 1
spec 97 0 448
= 547 1
subst 3815 5 1 448 3039
mp 3813 3814 3816
intro 3817
intro 3818
gen 3819
gen 3820
mp 102 3812 3821
intro 3822
= 2423 175
spec 91 51 448
= 1 6
subst 3826 175 223 2835 2995
subst 2818 223 175 3827 2815
mp 3824 3825 3828
intro 3829
gen 3830
mp 94 3823 3831
intro 3832
spec 86 1 448
mp 3 3834 936
intro 3835
gen 3836
mp 89 3833 3837
intro 3838
= 2819 1
spec 81 0 448
mp 3840 3841 2825
intro 3842
gen 3843
mp 84 3839 3844
intro 3845
+ 103 17
* 3847 5
= 3848 1
* 1 18
* 5 3847
= 3851 1
+ 941 61
+ 2412 3257
= 3854 1
+ 67 61
+ 139 3257
= 3857 685
spec 63 1 448
spec 62 5 3859
refl 3856
law 3861
subst 3858 61 56 3860 3862
+ 1 3257
= 3854 3864
spec 62 17 3859
refl 3853
law 3867
subst 3865 941 67 3866 3868
subst 3855 3856 74 3863 3869
* 5 104
+ 2412 56
= 3871 3872
spec 71 1 448
spec 70 17 3874
spec 3873 5 3875
subst 3852 3853 74 3870 3876
* 3847 1
* 1 3847
= 3878 3879
spec 63 18 448
spec 3880 1 3881
subst 3849 3850 74 3877 3882
gen 3883
gen 3884
gen 3885
mp 78 3846 3886
intro 3887
* 17 3019
* 17 175
+ 66 3890
= 3889 3891
imp 69 3892
all 3893
* 5 2819
* 5 0
+ 56 3896
= 3895 3897
ind 69
* 17 2821
= 3900 1
+ 56 0
+ 66 0
= 3903 275
* 17 0
= 1 3905
mul0 5
law 3907
refl 3896
law 3909
subst 3906 3896 0 3908 3910
refl 3902
law 3912
subst 3904 0 3896 3911 3913
= 1 3903
add0 56
law 3916
subst 3915 3902 56 3917 3913
subst 674 3902 3897 3914 3918
= 3900 67
refl 3895
law 3921
subst 3920 2819 1 2825 3922
subst 3901 56 3897 3919 3923
mp 3898 3899 3924
* 103 3033
= 3926 1
* 17 9
s 18
* 103 3929
= 3930 1
+ 65 17
* 103 18
+ 3933 103
= 3934 1
+ 68 17
+ 394 139
+ 3937 103
= 3938 1
+ 67 17
+ 66 3940
+ 139 103
+ 394 3942
= 3943 395
* 103 6
= 1 3945
mulS 17 1
law 3947
refl 3890
law 3949
subst 3946 3890 3940 3948 3950
refl 3941
law 3952
subst 3944 3940 3890 3951 3953
+ 3937 1
+ 394 685
= 3955 3956
+ 1004 1
+ 360 8
= 3958 3959
all 3960
spec 23 66 448
spec 3961 67 3962
spec 3957 17 3963
subst 3939 3941 3891 3954 3964
= 3934 540
refl 3932
law 3967
subst 3966 65 68 448 3968
subst 3935 3936 3891 3965 3969
mulS 17 8
law 3971
subst 3931 3932 3891 3970 3972
= 3926 296
addS 5 1
law 3975
refl 3889
law 3977
subst 3974 3019 9 3976 3978
subst 3927 3928 3891 3973 3979
intro 3980
gen 3981
mp 3894 3925 3982
gen 3983
gen 3984
mp 72 3888 3985
intro 3986
* 5 175
* 175 5
= 3988 3989
imp 62 3990
all 3991
* 1 0
= 3993 48
ind 62
= 3896 1
= 1 939
spec 49 1 448
refl 48
law 3999
subst 3997 48 0 3998 4000
mul0 1
law 4002
subst 3996 0 48 4001 4003
mp 3994 3995 4004
* 17 6
= 4006 1
+ 56 5
+ 66 17
= 4009 1
+ 61 5
* 6 17
= 1 4012
spec 59 1 448
spec 58 5 4014
refl 3989
law 4016
subst 4013 3989 4011 4015 4017
= 4009 42
refl 4008
law 4020
subst 4019 56 61 448 4021
subst 4010 4011 3989 4018 4022
mulS 5 1
law 4024
subst 4007 4008 3989 4023 4025
intro 4026
gen 4027
mp 3992 4005 4028
gen 4029
mp 64 3987 4030
intro 4031
* 6 175
+ 3988 175
= 4033 4034
imp 58 4035
all 4036
+ 3993 0
= 2141 4038
ind 58
= 2145 1
+ 3896 0
= 1 4042
add0 3993
law 4044
refl 4038
law 4046
subst 4043 4038 3993 4045 4047
= 1 3896
refl 3993
law 4050
subst 4049 3993 0 4003 4051
subst 902 3993 4038 4048 4052
subst 4041 0 4038 4053 2149
mp 4039 4040 4054
* 150 6
= 4056 1
+ 1305 150
= 4058 1
+ 57 6
+ 66 5
+ 4061 150
= 4062 1
+ 57 5
s 4064
+ 4061 17
s 4066
= 4067 1
+ 4008 1
s 4069
+ 4009 5
s 4071
= 4072 1
+ 4008 175
+ 4009 6
= 4075 3021
= 1 4006
refl 3988
law 4078
subst 4077 3988 4008 4025 4079
refl 4074
law 4081
subst 4076 4008 3988 4080 4082
= 1 4075
addS 4008 1
law 4085
subst 4084 4074 4070 4086 4082
subst 4073 4074 4034 4083 4087
= 4067 175
+ 4061 1
+ 275 5
= 4090 4091
+ 927 1
+ 395 5
= 4093 4094
all 4095
spec 29 56 448
spec 4096 1 4097
spec 4092 5 4098
refl 4065
law 4100
subst 4089 4064 4069 4099 4101
subst 4068 4070 4034 4088 4102
addS 57 5
law 4104
subst 4063 4065 4034 4103 4105
= 4058 3025
subst 4107 55 57 448 2280
subst 4059 4060 4034 4106 4108
mulS 6 1
law 4110
subst 4057 2278 4034 4109 4111
intro 4112
gen 4113
mp 4037 4055 4114
gen 4115
mp 60 4032 4116
intro 4117
* 51 175
= 4119 175
imp 53 4120
all 4121
* 51 0
= 4123 0
ind 53
mul0 51
law 4126
mp 4124 4125 4127
* 51 6
= 4129 1
+ 52 51
+ 2570 51
= 4132 1
+ 52 0
s 4134
+ 2570 0
s 4136
= 4137 1
s 52
s 2570
= 4140 175
refl 4139
law 4142
subst 4141 52 1 448 4143
= 4137 175
add0 52
law 4146
refl 4135
law 4148
subst 4145 4134 52 4147 4149
subst 4138 4139 175 4144 4150
addS 52 0
law 4152
subst 4133 4135 175 4151 4153
mulS 51 1
law 4155
subst 4130 4131 175 4154 4156
intro 4157
gen 4158
mp 4122 4128 4159
mp 54 4118 4160
intro 4161
* 0 175
= 4163 0
imp 49 4164
all 4165
* 0 0
= 4167 0
ind 49
mul0 0
law 4170
mp 4168 4169 4171
* 0 6
= 4173 1
+ 48 0
+ 939 0
= 4176 1
add0 48
law 4178
subst 4177 48 0 448 4179
mulS 0 1
law 4181
subst 4174 4175 0 4180 4182
intro 4183
gen 4184
mp 4166 4172 4185
mp 50 4162 4186
intro 4187
= 104 25
= 103 17
imp 4189 4190
= 119 8
imp 4192 1024
all 4193
spec 40 17 448
spec 4194 5 4195
spec 4191 1 4196
= 126 1
= 3129 1
spec 14 5 2814
subst 4199 13 8 4200 448
subst 4198 42 8 4201 3169
mp 36 4197 4202
intro 4203
gen 4204
gen 4205
gen 4206
mp 47 4188 4207
intro 4208
+ 17 175
= 4210 3019
imp 4211 37
imp 38 4212
all 4213
= 2821 2819
imp 4215 95
ind 38
subst 3815 2819 1 2825 448
subst 377 2821 1 4218 3042
intro 4219
mp 4216 4217 4220
= 3124 9
inj 25 8
law 4223
+ 103 6
= 4225 1
subst 4226 3019 9 3976 448
= 1 4225
addS 17 1
law 4229
refl 4210
law 4231
subst 4228 4210 3124 4230 4232
subst 3127 4210 9 4227 4233
mp 4222 4224 4234
mp 36 448 4235
intro 4236
intro 4237
gen 4238
mp 4214 4221 4239
gen 4240
gen 4241
mp 41 4209 4242
intro 4243
+ 103 18
= 4245 1
+ 3847 5
= 4247 1
+ 3628 1
+ 17 103
+ 4250 1
+ 17 104
= 4251 4252
spec 3606 17 3607
spec 4253 1 4254
= 4247 13
spec 541 5 542
refl 19
law 4258
subst 4256 18 3628 4257 4259
subst 4248 4249 31 4255 4260
= 1 4247
+ 3847 1
+ 103 25
= 4263 4264
= 3739 3649
all 4266
spec 23 17 448
spec 4267 5 4268
spec 4265 1 4269
subst 4262 19 20 4270 4259
subst 4246 19 31 4261 4271
gen 4272
gen 4273
gen 4274
mp 35 4244 4275
intro 4276
+ 17 13
+ 126 17
= 1 4279
spec 4267 1 4268
spec 3605 5 4281
refl 26
law 4283
subst 4280 26 4278 4282 4284
= 4245 104
refl 20
law 4287
subst 4286 8 13 3052 4288
subst 4246 4278 26 4285 4289
subst 4248 20 26 4290 4270
gen 4291
gen 4292
gen 4293
mp 30 4277 4294
intro 4295
+ 18 175
+ 17 3019
= 4297 4298
imp 21 4299
all 4300
+ 8 0
+ 5 2819
= 4302 4303
ind 21
+ 18 0
= 4306 1
= 18 25
= 1 2821
refl 2819
law 4310
subst 4309 2819 1 2825 4311
refl 8
law 4313
subst 4308 1 2819 4312 4314
add0 8
law 4316
subst 4307 8 4303 4315 4317
mp 4304 4305 4318
+ 3847 6
= 4320 1
s 19
s 4247
= 4323 1
s 20
s 4245
= 4326 1
+ 17 9
+ 103 3929
= 4329 104
= 1 3033
subst 4331 3019 9 3976 3097
refl 4328
law 4333
subst 4330 9 3019 4332 4334
= 1 4329
addS 17 8
law 4337
subst 4336 4328 4325 4338 4334
subst 4327 4328 4298 4335 4339
= 4323 175
refl 4322
law 4342
subst 4341 19 20 448 4343
subst 4324 4325 4298 4340 4344
addS 18 1
law 4346
subst 4321 4322 4298 4345 4347
intro 4348
gen 4349
mp 4301 4319 4350
gen 4351
gen 4352
mp 24 4296 4353
intro 4354
+ 175 5
= 3019 4356
imp 14 4357
all 4358
= 2819 2
ind 14
+ 0 5
= 1 4362
refl 2
law 4364
subst 4363 2 1 936 4365
subst 3813 1 2 4366 2825
mp 4360 4361 4367
= 3929 1
s 13
+ 6 17
= 1 4371
spec 11 1 448
spec 10 5 4373
refl 4356
law 4375
subst 4372 4356 4370 4374 4376
= 3929 175
refl 9
law 4379
subst 4378 8 13 448 4380
subst 4369 4370 4356 4377 4381
subst 3034 9 4356 4382 3976
intro 4383
gen 4384
mp 4359 4368 4385
gen 4386
mp 16 4355 4387
intro 4388
+ 6 175
s 3019
= 4390 4391
imp 10 4392
all 4393
+ 175 0
= 4395 2820
ind 10
+ 6 0
= 4398 1
subst 2972 1 2819 4312 2995
add0 175
law 4401
subst 4399 175 2820 4400 4402
mp 4396 4397 4403
+ 150 6
= 4405 1
s 7
s 3035
= 4408 1
s 9
s 3929
= 4411 175
refl 4410
law 4413
subst 4412 9 3019 4332 4414
= 4408 175
refl 4407
law 4417
subst 4416 7 9 448 4418
subst 4409 4410 4391 4415 4419
addS 6 1
law 4421
subst 4406 4407 4391 4420 4422
intro 4423
gen 4424
mp 4394 4404 4425
gen 4426
mp 12 4389 4427
intro 4428
+ 0 175
= 4430 175
imp 3 4431
all 4432
+ 0 0
= 4434 0
ind 3
add0 0
law 4437
mp 4435 4436 4438
+ 0 6
= 4440 1
s 2
s 4362
= 4443 175
refl 4442
law 4445
subst 4444 2 1 448 4446
addS 0 1
law 4448
subst 4441 4442 175 4447 4449
intro 4450
gen 4451
mp 4433 4439 4452
mp 4 4429 4453"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) → False) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))))) :=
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
