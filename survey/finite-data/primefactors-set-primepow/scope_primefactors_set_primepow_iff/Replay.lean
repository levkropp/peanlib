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
= 85 82
imp 626 10
all 627
imp 628 10
imp 629 10
= 85 83
imp 631 10
all 632
imp 633 10
imp 634 10
= 85 0
imp 636 10
all 637
imp 638 10
= 2 82
imp 183 640
+ 619 2
= 642 0
imp 643 10
imp 194 644
imp 645 10
imp 646 10
all 647
imp 648 10
imp 190 649
imp 650 10
imp 641 651
imp 652 10
imp 653 194
imp 476 654
imp 639 655
all 656
all 657
all 658
= 2 2
all 660
= 208 4
imp 662 10
all 663
imp 664 10
= 374 107
imp 666 10
all 667
imp 668 10
imp 669 10
imp 194 670
imp 401 671
all 672
imp 673 10
imp 665 674
imp 675 10
imp 676 10
imp 476 677
imp 678 10
= 374 4
imp 680 10
all 681
imp 682 10
imp 683 10
imp 485 684
imp 401 685
all 686
imp 687 10
imp 378 688
imp 689 10
imp 690 10
imp 401 691
imp 692 10
= 196 4
imp 694 10
imp 194 695
imp 696 10
imp 697 10
all 698
imp 699 10
imp 190 700
imp 701 10
imp 185 702
imp 703 10
+ 14 2
= 705 6
imp 706 10
all 707
imp 708 10
imp 704 709
imp 693 710
imp 679 711
all 712
all 713
all 714
all 715
+ 5 2
= 717 0
imp 718 10
all 719
imp 720 10
* 5 26
s 722
= 25 723
imp 724 10
all 725
imp 726 10
* 2 723
+ 728 14
= 33 729
imp 730 10
all 731
imp 732 10
imp 733 10
imp 727 734
imp 735 10
+ 348 2
= 737 40
imp 738 10
all 739
imp 740 10
= 32 534
imp 742 10
all 743
imp 744 10
+ 539 6
= 158 746
imp 747 10
all 748
imp 749 10
imp 750 10
imp 745 751
imp 752 10
imp 753 709
imp 167 754
imp 741 755
all 756
all 757
all 758
imp 759 709
imp 344 760
imp 736 761
imp 317 762
imp 721 763
all 764
all 765
all 766
all 767
all 768
all 769
all 770
imp 378 514
imp 683 772
all 773
imp 410 514
imp 378 775
imp 774 776
all 777
all 778
all 779
= 2 0
imp 515 781
imp 683 782
all 783
imp 784 10
imp 639 785
imp 786 10
* 0 2
= 788 619
imp 789 10
all 790
imp 791 10
= 788 14
imp 793 10
all 794
imp 795 10
imp 796 10
= 788 6
imp 798 10
all 799
imp 800 10
imp 797 801
imp 792 802
imp 802 792
imp 804 10
imp 803 805
imp 806 10
imp 787 807
all 808
all 809
all 810
imp 811 10
imp 780 812
imp 813 10
imp 814 10
imp 771 815
imp 816 10
imp 817 10
imp 716 818
imp 819 10
imp 820 10
imp 661 821
imp 822 10
imp 823 10
imp 659 824
imp 825 10
imp 826 10
imp 635 827
imp 828 10
imp 829 10
imp 630 830
imp 831 10
imp 832 10
imp 625 833
imp 834 10
imp 835 10
imp 614 836
imp 837 10
imp 838 10
imp 525 839
imp 840 10
imp 841 10
imp 507 842
imp 843 10
imp 844 10
imp 472 845
imp 846 10
imp 847 10
imp 435 848
imp 849 10
imp 850 10
imp 416 851
imp 852 10
imp 853 10
imp 391 854
imp 855 10
imp 856 10
imp 283 857
imp 858 10
imp 859 10
imp 81 860
imp 861 10"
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
= 846 0
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
= 846 51
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 820
imp 1962 89
imp 1682 1963
all 1964
all 1965
all 1966
imp 1682 453
imp 1221 1968
imp 1861 1969
all 1970
all 1971
all 1972
= 1 1
all 1974
= 70 127
imp 1976 89
all 1977
imp 1978 89
imp 527 89
imp 453 1980
imp 1120 1981
all 1982
imp 1983 89
imp 1979 1984
imp 1985 89
imp 1986 89
imp 1221 1987
imp 1988 89
imp 446 123
imp 1120 1990
imp 1989 1991
all 1992
all 1993
all 1994
= 70 142
imp 1996 89
all 1997
imp 1998 89
imp 398 89
imp 453 2000
imp 1120 2001
all 2002
imp 2003 89
imp 1999 2004
imp 2005 89
imp 2006 89
imp 1221 2007
imp 2008 89
imp 409 1980
imp 1120 2010
all 2011
imp 2012 89
imp 446 2013
imp 2014 89
imp 2015 89
imp 1120 2016
imp 2017 89
= 930 142
imp 2019 89
imp 453 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 255 2025
imp 2026 89
imp 928 2027
imp 2028 89
imp 2029 123
imp 2018 2030
imp 2009 2031
all 2032
all 2033
all 2034
all 2035
* 591 542
s 2037
= 184 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 17
= 549 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
= 1273 720
imp 2052 89
all 2053
imp 2054 89
= 7 1888
imp 2056 89
all 2057
imp 2058 89
+ 1893 5
= 903 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 2067 123
imp 912 2068
imp 2055 2069
all 2070
all 2071
all 2072
imp 2073 123
imp 1068 2074
imp 2051 2075
imp 750 2076
imp 1294 2077
all 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
imp 527 1830
all 2086
imp 2087 1812
all 2088
all 2089
all 2090
imp 1878 89
imp 2091 2092
imp 2093 89
imp 2094 89
imp 2085 2095
imp 2096 89
imp 2097 89
imp 2036 2098
imp 2099 89
imp 2100 89
imp 1975 2101
imp 2102 89
imp 2103 89
imp 1973 2104
imp 2105 89
imp 2106 89
imp 1961 2107
imp 2108 89
imp 2109 89
imp 1956 2110
imp 2111 89
imp 2112 89
imp 1951 2113
imp 2114 89
imp 2115 89
imp 1945 2116
imp 2117 89
imp 2118 89
imp 1463 2119
imp 2120 89
imp 2121 89
imp 1442 2122
imp 2123 89
imp 2124 89
imp 1200 2125
imp 2126 89
imp 2127 89
imp 1150 2128
imp 2129 89
imp 2130 89
imp 1131 2131
imp 2132 89
imp 2133 89
imp 1110 2134
imp 2135 89
imp 2136 89
imp 1013 2137
imp 2138 89
hyp
mp 746 2140 2140
mp 1013 2140 2140
mp 1110 2140 2140
mp 1131 2140 2140
mp 1150 2140 2140
mp 1200 2140 2140
mp 1442 2140 2140
mp 1463 2140 2140
mp 1945 2140 2140
mp 1951 2140 2140
mp 1956 2140 2140
mp 1961 2140 2140
mp 1973 2140 2140
mp 1975 2140 2140
mp 2036 2140 2140
mp 2085 2140 2140
mp 2091 2140 2140
mp 1878 2157 2140
intro 2158
mp 2094 2156 2159
intro 2160
mp 2097 2155 2161
intro 2162
mp 2100 2154 2163
intro 2164
mp 2103 2153 2165
intro 2166
mp 2106 2152 2167
intro 2168
mp 2109 2151 2169
intro 2170
mp 2112 2150 2171
intro 2172
mp 2115 2149 2173
intro 2174
mp 2118 2148 2175
intro 2176
mp 2121 2147 2177
intro 2178
mp 2124 2146 2179
intro 2180
mp 2127 2145 2181
intro 2182
mp 2130 2144 2183
intro 2184
mp 2133 2143 2185
intro 2186
mp 2136 2142 2187
intro 2188
mp 2139 2141 2189
intro 2190
intro 2191
spec 2086 1 2140
mp 446 2193 2140
mp 298 2194 2140
intro 2195
intro 2196
intro 2197
gen 2198
gen 2199
gen 2200
mp 2091 2192 2201
intro 2202
= 7 542
imp 2204 89
all 2205
imp 2206 89
= 695 142
imp 2208 89
all 2209
imp 2210 89
* 313 903
s 2212
= 184 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 17
= 949 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
* 591 903
s 2227
= 7 2228
imp 2229 89
all 2230
imp 2231 89
* 1 2228
+ 2233 5
= 949 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2232 2239
imp 2240 89
imp 2241 123
imp 2226 2242
imp 2211 2243
all 2244
all 2245
all 2246
imp 2207 2247
all 2248
+ 593 1
= 2250 142
imp 2251 89
all 2252
imp 2253 89
* 593 549
s 2255
= 695 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 127
= 720 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
* 591 549
s 2270
= 7 2271
imp 2272 89
all 2273
imp 2274 89
* 1 2271
+ 2276 5
= 720 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2275 2282
imp 2283 89
imp 2284 136
imp 2269 2285
imp 2254 2286
s 542
+ 2288 1
= 2289 394
imp 2290 89
all 2291
imp 2292 89
* 2288 720
s 2294
= 184 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 17
= 896 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
* 593 720
s 2309
= 7 2310
imp 2311 89
all 2312
imp 2313 89
* 1 2310
+ 2315 5
= 896 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
imp 2323 123
imp 2308 2324
imp 2293 2325
all 2326
* 2288 896
s 2328
= 7 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 5
= 903 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 123
imp 912 2343
imp 895 2344
all 2345
all 2346
spec 2248 17 2140
mp 750 2348 2140
spec 2347 127 2349
spec 2327 5 2350
spec 2287 1 2351
mp 1294 2352 2140
mp 2051 2353 2140
mp 1068 2354 2140
intro 2355
s 6
+ 2357 1
= 2358 542
imp 2359 89
all 2360
imp 2361 89
= 695 591
imp 2363 89
all 2364
imp 2365 89
s 591
* 2367 903
s 2368
= 7 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 5
= 949 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2382 123
imp 2226 2383
imp 2366 2384
all 2385
all 2386
all 2387
imp 2362 2388
imp 2248 2389
all 2390
= 246 394
imp 2392 89
all 2393
imp 2394 89
= 695 0
imp 2396 89
all 2397
imp 2398 89
* 51 896
s 2400
= 7 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 5
= 903 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 123
imp 912 2415
imp 2399 2416
all 2417
all 2418
all 2419
imp 2395 2420
ind 2248
= 695 127
imp 2423 89
all 2424
imp 2425 89
spec 196 17 2140
= 2 127
imp 2428 89
all 2429
imp 2430 89
= 592 0
imp 2432 89
all 2433
imp 2434 89
= 592 5
imp 2436 89
all 2437
imp 2438 89
imp 112 2439
imp 2435 2440
= 2250 17
imp 2442 89
all 2443
imp 2444 89
= 2250 5
imp 2446 89
all 2447
imp 2448 89
imp 123 2449
imp 2445 2450
all 2451
spec 140 183 2140
spec 2452 0 2453
spec 2441 17 2454
mp 2399 2455 2140
spec 112 17 2140
mp 2431 2456 2457
mp 2426 2427 2458
intro 2459
dne 2460
intro 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
intro 2467
mp 2421 2422 2468
* 593 949
s 2470
= 7 2471
imp 2472 89
all 2473
imp 2474 89
* 1 2471
+ 2476 5
= 956 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2475 2482
imp 2483 89
imp 2484 89
all 2485
* 183 956
s 2487
= 7 2488
imp 2489 89
all 2490
imp 2491 89
v n13
* 1 2488
+ 2494 5
= 2493 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2492 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
v n14
= 2506 348
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 337 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
all 2516
spec 365 903 2140
spec 2517 896 2518
spec 2505 127 2519
= 127 142
imp 2521 89
= 143 17
imp 2523 89
all 2524
imp 2525 89
imp 123 665
imp 2526 2527
+ 394 1
= 2529 17
imp 2530 89
all 2531
imp 2532 89
= 2529 5
imp 2534 89
all 2535
imp 2536 89
imp 123 2537
imp 2533 2538
all 2539
spec 140 17 2140
spec 2540 1 2541
spec 2528 5 2542
* 591 949
s 2544
= 695 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 127
= 956 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
= 592 394
imp 2559 89
all 2560
imp 2561 89
= 2250 542
imp 2563 89
all 2564
imp 2565 89
* 593 956
s 2567
= 592 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 142
= 2493 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
* 2288 956
s 2582
= 7 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 5
= 2493 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 665
imp 2581 2597
imp 2566 2598
= 2289 549
imp 2600 89
all 2601
imp 2602 89
* 2288 2493
s 2604
= 184 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 17
= 2506 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
s 549
* 2619 2493
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 2506 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 123
imp 2618 2635
imp 2603 2636
all 2637
= 695 720
imp 2639 89
all 2640
imp 2641 89
* 313 2506
s 2643
= 184 2644
imp 2645 89
all 2646
imp 2647 89
v n15
* 1 2644
+ 2650 17
= 2649 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2648 2656
imp 2657 89
s 720
* 2659 2506
s 2660
= 7 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 5
= 2649 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 123
imp 2658 2675
imp 2642 2676
all 2677
all 2678
= 2250 903
imp 2680 89
all 2681
imp 2682 89
= 2250 593
imp 2684 89
all 2685
imp 2686 89
= 2289 2288
imp 2688 89
all 2689
imp 2690 89
= 2289 5
imp 2692 89
all 2693
imp 2694 89
imp 2695 2695
imp 2691 2696
+ 2619 1
= 2698 17
imp 2699 89
all 2700
imp 2701 89
= 2698 5
imp 2703 89
all 2704
imp 2705 89
imp 123 2706
imp 2702 2707
all 2708
spec 140 591 2140
spec 2709 591 2710
spec 2697 896 2711
spec 107 591 2140
mp 2687 2712 2713
+ 948 1
= 2715 903
imp 2716 89
all 2717
imp 2718 89
= 2250 948
imp 2720 89
all 2721
imp 2722 89
s 2288
= 2289 2724
imp 2725 89
all 2726
imp 2727 89
+ 2724 1
= 2729 5
imp 2730 89
all 2731
imp 2732 89
imp 2733 2695
imp 2728 2734
spec 2709 2367 2710
spec 2735 896 2736
spec 117 591 2140
mp 2723 2737 2738
mp 2719 2739 2140
mp 2683 2714 2740
mp 2683 2140 2741
spec 2679 127 2742
spec 2638 17 2743
spec 2599 1 2744
= 143 394
imp 2746 89
all 2747
imp 2748 89
= 142 1
imp 2750 89
imp 2751 2449
imp 2537 2752
spec 225 127 2140
spec 2753 142 2754
= 2250 6
imp 2756 89
all 2757
imp 2758 89
imp 2759 2537
spec 282 127 2140
spec 2760 142 2761
mp 597 2762 2140
mp 2749 2755 2763
mp 2522 2764 2140
mp 2562 2745 2765
mp 2558 2766 2140
mp 2484 2767 2140
mp 136 2543 2768
= 184 951
imp 2770 89
all 2771
imp 2772 89
+ 957 17
= 956 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2773 2779
imp 2780 89
= 2729 949
imp 2782 89
all 2783
imp 2784 89
= 184 2583
imp 2786 89
all 2787
imp 2788 89
+ 2588 17
= 2493 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
* 2724 956
s 2798
= 7 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 5
= 2493 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 123
imp 2797 2813
imp 2785 2814
s 2619
+ 2816 1
= 2817 956
imp 2818 89
all 2819
imp 2820 89
= 184 2621
imp 2822 89
all 2823
imp 2824 89
+ 2626 17
= 2506 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
* 2816 2493
s 2834
= 7 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 5
= 2506 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2848 123
imp 2833 2849
imp 2821 2850
all 2851
= 1273 2493
imp 2853 89
all 2854
imp 2855 89
* 1072 2506
s 2857
= 7 2858
imp 2859 89
all 2860
imp 2861 89
* 1 2858
+ 2863 5
= 2649 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2862 2869
imp 2870 89
imp 2871 123
imp 2658 2872
imp 2856 2873
all 2874
all 2875
spec 2876 142 2140
spec 2852 1 2877
spec 2815 5 2878
mp 2719 2879 2140
mp 2484 2880 2140
mp 2781 2881 2140
mp 219 2769 2882
mp 132 2140 2883
intro 2884
= 695 2471
imp 2886 89
all 2887
imp 2888 89
+ 2476 127
= 956 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2889 2895
imp 2896 89
= 592 2583
imp 2898 89
all 2899
imp 2900 89
+ 2588 142
= 2493 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
= 127 1
imp 2596 2910
imp 2909 2911
imp 2634 119
imp 2833 2913
all 2914
= 7 2644
imp 2916 89
all 2917
imp 2918 89
+ 2650 5
= 2649 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2919 2925
imp 2926 89
imp 2927 119
imp 2658 2928
all 2929
all 2930
v n16
= 2932 492
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 490 2937
imp 2938 89
= 2932 647
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
imp 646 2944
imp 2945 89
imp 2946 119
imp 2939 2947
all 2948
all 2949
all 2950
spec 660 949 2140
spec 2951 903 2952
spec 2931 142 2953
spec 2915 17 2954
spec 2912 1 2955
* 6 956
s 2957
= 592 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 142
= 2493 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
subst 2971 127 142 2140 2140
mp 2897 2956 2972
mp 2484 2973 2140
refl 17
law 2975
subst 1501 17 1 2974 2976
subst 294 1 17 2977 2882
mp 132 2140 2978
intro 2979
mp 2522 2885 2980
intro 2981
dne 2982
mp 132 2140 2983
intro 2984
gen 2985
mp 2486 2520 2986
intro 2987
dne 2988
intro 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
intro 2995
intro 2996
gen 2997
mp 2391 2469 2998
mp 2249 2356 2999
intro 3000
intro 3001
intro 3002
intro 3003
intro 3004
gen 3005
gen 3006
gen 3007
gen 3008
gen 3009
gen 3010
gen 3011
mp 2085 2203 3012
intro 3013
imp 1777 89
imp 786 3015
imp 1120 3016
all 3017
imp 3018 89
imp 1769 3019
imp 3020 89
imp 3021 89
imp 1861 3022
imp 3023 89
imp 398 136
imp 1120 3025
imp 3024 3026
= 70 542
imp 3028 89
all 3029
imp 3030 89
= 59 549
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 453 3036
imp 1120 3037
all 3038
imp 3039 89
imp 3031 3040
imp 3041 89
imp 3042 89
imp 1221 3043
imp 3044 89
imp 1777 123
imp 1120 3046
imp 3045 3047
all 3048
spec 1994 127 2140
spec 3049 5 3050
spec 3027 1 3051
mp 2009 3052 2140
mp 1120 3053 2140
= 1620 5
imp 3055 89
all 3056
imp 3057 89
imp 3058 944
imp 1999 3059
spec 1158 1 2140
spec 1157 17 3061
spec 3060 127 3062
mp 446 3063 2140
= 69 127
spec 1771 5 2140
= 378 1
= 800 394
imp 3068 89
imp 786 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 523 3074
imp 3075 89
imp 799 3076
imp 3077 89
imp 3078 1996
imp 1769 3079
= 1620 17
imp 3081 89
all 3082
imp 3083 89
imp 1713 206
= 762 17
imp 3086 89
imp 760 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 389 3092
imp 3093 89
imp 3085 3094
imp 3095 89
imp 3096 1151
imp 3084 3097
all 3098
spec 843 5 2140
spec 3099 127 3100
spec 3080 17 3101
mp 1999 3102 2140
mp 2029 3103 2140
* 1 127
= 268 3105
spec 66 17 2140
spec 3106 5 3107
subst 3067 1069 127 3104 3108
mp 3065 3066 3109
intro 3110
mp 1773 3064 3111
mp 527 3054 3112
intro 3113
mp 2012 2140 2140
intro 3115
intro 3116
mp 2014 2140 3117
intro 3118
dne 3119
mp 2012 3114 3120
intro 3121
mp 446 2140 2140
intro 3123
intro 3124
mp 2014 2140 3125
intro 3126
dne 3127
mp 446 3122 3128
intro 3129
mp 2015 2140 2140
intro 3131
intro 3132
mp 2017 2140 3133
intro 3134
dne 3135
mp 2015 3130 3136
intro 3137
mp 1120 2140 2140
intro 3139
intro 3140
mp 2017 2140 3141
intro 3142
dne 3143
mp 1120 3138 3144
intro 3145
mp 2018 3146 2140
intro 3147
mp 2003 2140 2140
intro 3149
intro 3150
mp 2005 2140 3151
intro 3152
dne 3153
mp 2003 3148 3154
intro 3155
mp 1999 2140 2140
intro 3157
intro 3158
mp 2005 2140 3159
intro 3160
dne 3161
mp 1999 3156 3162
intro 3163
mp 2006 2140 2140
intro 3165
intro 3166
mp 2008 2140 3167
intro 3168
dne 3169
mp 2006 3164 3170
intro 3171
mp 1221 2140 2140
intro 3173
intro 3174
mp 2008 2140 3175
intro 3176
dne 3177
mp 1221 3172 3178
intro 3179
mp 2009 3180 2140
intro 3181
intro 3182
intro 3183
gen 3184
gen 3185
gen 3186
gen 3187
mp 2036 3014 3188
intro 3189
spec 1162 1 2140
spec 1161 5 3191
spec 1982 1 2140
mp 1120 3193 2140
mp 409 3194 2140
mp 446 3195 2140
intro 3196
mp 1349 3192 3197
intro 3198
mp 1983 2140 2140
intro 3200
intro 3201
mp 1985 2140 3202
intro 3203
dne 3204
mp 1983 3199 3205
intro 3206
mp 1979 2140 2140
intro 3208
intro 3209
mp 1985 2140 3210
intro 3211
dne 3212
mp 1979 3207 3213
intro 3214
mp 1986 2140 2140
intro 3216
intro 3217
mp 1988 2140 3218
intro 3219
dne 3220
mp 1986 3215 3221
intro 3222
mp 1988 2140 3175
intro 3224
dne 3225
mp 1221 3223 3226
intro 3227
mp 1989 3228 2140
intro 3229
intro 3230
intro 3231
gen 3232
gen 3233
gen 3234
mp 1995 3190 3235
intro 3236
refl 1
law 3238
gen 3239
mp 1975 3237 3240
intro 3241
imp 665 89
imp 3243 786
spec 589 17 2140
spec 3244 1 3245
= 695 69
imp 3247 89
all 3248
imp 3249 89
= 592 378
imp 3251 89
all 3252
imp 3253 89
= 787 5
imp 3255 89
all 3256
imp 3257 89
imp 3258 2439
imp 3254 3259
spec 2452 59 2453
spec 3260 17 3261
* 51 127
s 3263
+ 3264 1
= 3265 69
imp 3266 89
all 3267
imp 3268 89
= 695 3264
imp 3270 89
all 3271
imp 3272 89
= 592 863
imp 3274 89
all 3275
imp 3276 89
+ 863 1
= 3278 5
imp 3279 89
all 3280
imp 3281 89
imp 3282 2439
imp 3277 3283
* 51 17
s 3285
spec 2452 3286 2453
spec 3284 59 3287
= 183 3286
= 313 1
imp 3290 2439
spec 125 183 2140
spec 3291 3286 3292
+ 51 17
= 1 3264
= 3264 1
+ 17 51
+ 1 127
= 128 3298
spec 15 17 2140
spec 3299 51 3300
+ 127 51
= 1 3302
= 3302 1
+ 17 0
s 3305
+ 127 0
s 3307
= 3308 208
add0 17
law 3310
refl 3306
law 3312
subst 3309 3305 17 3311 3313
addS 17 0
law 3315
subst 3304 3306 183 3314 3316
refl 3297
law 3318
subst 3303 3297 183 3317 3319
= 3264 208
spec 56 17 2140
refl 3286
law 3323
subst 3321 3285 17 3322 3324
subst 3296 183 3297 3320 3325
subst 3296 3297 3294 3301 3326
subst 3295 3286 3294 3327 3324
subst 3290 3297 3294 3301 3320
subst 3290 3294 3286 3328 3329
mp 3289 3293 3330
mp 3273 3288 3331
= 818 69
imp 3333 89
all 3334
imp 3335 89
= 3278 378
imp 3337 89
all 3338
imp 3339 89
imp 3258 3282
imp 3340 3341
+ 1015 1
= 3343 17
imp 3344 89
all 3345
imp 3346 89
= 3343 5
imp 3348 89
all 3349
imp 3350 89
imp 123 3351
imp 3347 3352
all 3353
spec 140 3286 2140
spec 3354 59 3355
spec 3342 59 3356
= 3278 163
imp 3358 89
all 3359
imp 3360 89
imp 665 3361
imp 389 3362
imp 1861 3363
= 846 142
imp 3365 89
all 3366
imp 3367 89
+ 3286 1
= 3369 761
imp 3370 89
all 3371
imp 3372 89
imp 123 3373
imp 255 3374
imp 3368 3375
all 3376
= 3369 163
imp 3378 89
all 3379
imp 3380 89
imp 123 3381
imp 255 3382
imp 1861 3383
all 3384
all 3385
spec 1306 51 2140
spec 3386 5 3387
spec 3377 17 3388
spec 3364 1 3389
mp 1221 3390 2140
= 246 51
imp 3392 89
all 3393
imp 3394 89
imp 259 259
imp 3395 3396
imp 123 259
imp 255 3398
all 3399
spec 140 51 2140
spec 3400 51 3401
spec 3397 17 3402
spec 107 51 2140
mp 3395 3403 3404
= 246 845
imp 3406 89
all 3407
imp 3408 89
imp 1120 259
imp 3409 3410
spec 3400 845 3401
spec 3411 17 3412
spec 117 51 2140
mp 3409 3413 3414
mp 1861 3415 2140
mp 523 3405 3416
mp 523 3391 3417
mp 136 3418 2140
mp 3269 3357 3419
= 59 59
= 69 1
imp 3422 3258
spec 125 59 2140
spec 3423 59 3424
refl 59
law 3426
mp 3421 3425 3427
mp 3336 3420 3428
mp 3269 3332 3429
mp 3250 3262 3430
all 802
imp 3432 89
imp 811 3433
= 818 394
imp 3435 89
imp 453 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 255 3441
imp 3442 89
imp 1678 3443
imp 3444 89
all 3436
imp 3446 89
imp 3445 3447
all 3448
spec 1966 17 2140
spec 3449 5 3450
spec 3434 1 3451
mp 1682 3452 2140
mp 1963 3431 3453
mp 2426 2427 3454
intro 3455
mp 302 3246 3456
intro 3457
intro 3458
intro 3459
gen 3460
gen 3461
gen 3462
mp 1973 3242 3463
intro 3464
imp 1514 89
all 3466
= 1 142
imp 781 3468
= 1521 394
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 409 3474
imp 3475 89
imp 255 3476
imp 3477 89
imp 3469 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
spec 1536 17 2140
spec 3483 5 3484
all 789
imp 3486 89
spec 789 1 2140
imp 1713 780
+ 751 1
= 3490 394
imp 3491 89
imp 760 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 389 3497
imp 3498 89
imp 3489 3499
imp 3500 89
imp 1713 3468
+ 1620 5
= 3503 394
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 786 3508
imp 3509 89
imp 389 3510
imp 3511 89
imp 3502 3512
imp 3513 89
imp 3514 788
imp 3501 3515
= 142 0
imp 3517 781
* 394 17
+ 3519 1
= 3520 542
imp 3521 89
imp 2207 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 2395 3527
imp 3528 89
imp 3518 3529
imp 3530 89
= 1 394
imp 3517 3532
+ 1588 5
= 3534 542
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 760 3539
imp 3540 89
imp 2395 3541
imp 3542 89
imp 3533 3543
imp 3544 89
imp 3545 763
imp 3531 3546
all 3547
= 787 549
imp 3549 89
imp 786 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 523 3555
imp 3556 89
imp 782 3557
imp 3558 89
= 1 542
imp 780 3560
= 1503 549
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 453 3566
imp 3567 89
imp 523 3568
imp 3569 89
imp 3561 3570
imp 3571 89
= 818 542
imp 3572 3573
imp 3559 3574
all 3575
all 3576
spec 1699 127 2140
spec 3577 17 3578
spec 3548 5 3579
spec 3516 1 3580
mp 798 3581 2140
mp 1514 3582 2140
mp 819 3488 3583
intro 3584
mp 3487 2140 3585
intro 3586
gen 3587
mp 3467 3485 3588
intro 3589
dne 3590
intro 3591
gen 3592
gen 3593
gen 3594
mp 1967 3465 3595
intro 3596
spec 196 51 2140
mp 1960 3598 2140
intro 3599
mp 1961 3597 3600
intro 3601
= 2 51
imp 3603 89
all 3604
imp 3605 89
imp 112 1120
imp 1955 3607
imp 123 1120
imp 1221 3609
all 3610
spec 140 845 2140
spec 3611 0 3612
spec 3608 51 3613
mp 1955 3614 2140
spec 112 51 2140
mp 3606 3615 3616
mp 1960 3598 3617
intro 3618
mp 1956 3602 3619
intro 3620
= 127 208
imp 3622 89
all 3623
spec 213 17 2140
= 0 17
= 0 1
imp 3627 89
imp 259 3628
spec 204 0 2140
spec 3629 17 3630
mp 523 3631 2140
subst 1501 17 0 2140 2976
mp 3626 3632 3633
intro 3634
mp 1760 3625 3635
* 127 208
= 3637 235
= 127 17
imp 3638 3639
* 142 208
= 3641 236
= 142 5
imp 3642 3643
all 3644
spec 244 17 2140
spec 3645 5 3646
spec 3640 1 3647
= 268 70
* 127 142
= 3650 1
* 5 127
= 751 1
* 1 142
= 1620 3654
spec 66 127 2140
spec 3655 5 3656
subst 3653 163 3652 3657 2140
= 1 751
spec 3655 17 3656
refl 378
law 3661
subst 3659 378 929 3660 3662
subst 3651 378 3652 3658 3663
subst 3649 127 208 2140 3664
mp 237 3648 3665
mp 37 2140 3666
intro 3667
gen 3668
mp 3624 3636 3669
intro 3670
dne 3671
intro 3672
intro 3673
gen 3674
gen 3675
gen 3676
mp 1951 3621 3677
intro 3678
* 183 720
s 3680
= 7 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 5
= 896 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
* 6 549
s 3695
= 2250 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 394
= 720 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
imp 3709 89
imp 453 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3058 3715
imp 3694 3716
all 3717
imp 393 3718
all 3719
* 6 542
s 3721
= 592 3722
imp 3723 89
all 3724
imp 3725 89
* 1 3722
+ 3727 142
= 549 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3726 3733
imp 3734 89
imp 3735 89
imp 760 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 1154 3741
imp 2284 3742
= 128 127
imp 3744 89
all 3745
imp 3746 89
spec 3719 17 2140
spec 107 17 2140
mp 3747 3748 3749
spec 3743 1 3750
mp 1068 3751 2140
mp 944 3752 2140
intro 3753
s 183
* 3755 720
s 3756
= 7 3757
imp 3758 89
all 3759
imp 3760 89
* 1 3757
+ 3762 5
= 896 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3761 3768
imp 3769 89
imp 317 3710
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3058 3775
imp 3770 3776
all 3777
imp 786 3778
imp 3719 3779
all 3780
* 51 549
s 3782
= 7 3783
imp 3784 89
all 3785
imp 3786 89
* 1 3783
+ 3788 5
= 720 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3787 3794
imp 3795 89
= 7 0
imp 3797 89
all 3798
imp 3799 89
imp 3800 3736
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 1154 3805
imp 3796 3806
all 3807
imp 2431 3808
ind 3719
= 268 51
imp 3811 89
all 3812
imp 3813 89
spec 1475 17 2140
mp 1867 3815 2140
= 846 3783
imp 3817 89
all 3818
imp 3819 89
+ 3788 51
= 720 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 3820 3826
imp 3827 89
* 51 720
s 3829
= 184 3830
imp 3831 89
all 3832
imp 3833 89
* 1 3830
+ 3835 17
= 896 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3834 3841
imp 3842 89
= 7 3830
imp 3844 89
all 3845
imp 3846 89
+ 3835 5
= 896 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3847 3853
imp 3854 89
imp 3855 119
imp 3843 3856
= 184 2401
imp 3858 89
all 3859
imp 3860 89
+ 2406 17
= 903 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 2414 119
imp 3869 3870
all 3871
= 7 2213
imp 3873 89
all 3874
imp 3875 89
+ 2218 5
= 949 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 119
imp 2226 3885
all 3886
all 3887
= 956 492
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 490 3893
imp 3894 89
= 956 647
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 646 3900
imp 3901 89
imp 3902 119
imp 3895 3903
all 3904
all 3905
all 3906
spec 660 549 2140
spec 3907 542 3908
spec 3888 0 3909
spec 3872 1 3910
spec 3857 51 3911
mp 3796 3912 2140
mp 3828 3913 2140
subst 3058 1 51 3914 2140
mp 3814 3816 3915
intro 3916
dne 3917
intro 3918
intro 3919
gen 3920
intro 3921
mp 3809 3810 3922
= 7 898
imp 3924 89
all 3925
imp 3926 89
+ 904 5
= 903 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3927 3933
imp 3934 89
imp 3935 89
all 3936
* 183 903
s 3938
= 7 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 5
= 949 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
= 956 348
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 337 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
all 3965
spec 365 720 2140
spec 3966 549 3967
spec 3955 5 3968
= 7 591
imp 3970 89
all 3971
imp 3972 89
* 6 720
s 3974
= 2289 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 542
= 896 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
imp 3988 89
imp 3973 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
* 591 720
s 3995
= 7 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 5
= 896 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 4009 89
all 4010
* 183 896
s 4012
= 7 4013
imp 4014 89
all 4015
imp 4016 89
* 1 4013
+ 4018 5
= 903 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4017 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
= 949 348
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 337 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
all 4039
spec 365 549 2140
spec 4040 542 4041
spec 4029 17 4042
= 7 593
imp 4044 89
all 4045
imp 4046 89
* 6 896
s 4048
= 2698 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 549
= 903 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 4047 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
* 542 1
= 4069 5
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 760 4063
imp 4075 89
imp 4076 89
all 4077
= 4069 17
imp 4079 89
all 4080
imp 4081 89
= 184 2228
imp 4083 89
all 4084
imp 4085 89
+ 2233 17
= 949 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4086 4092
imp 4093 89
* 549 1
= 4095 5
imp 4096 89
all 4097
imp 4098 89
+ 2659 1
* 6 903
s 4101
= 4100 4102
imp 4103 89
all 4104
imp 4105 89
* 1 4102
+ 4107 720
= 949 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4106 4113
imp 4114 89
imp 4115 89
imp 2207 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4099 4121
imp 2484 4122
= 143 549
imp 4124 89
all 4125
imp 4126 89
= 592 549
imp 4128 89
all 4129
imp 4130 89
= 143 591
imp 4132 89
all 4133
imp 4134 89
= 2529 593
imp 4136 89
all 4137
imp 4138 89
imp 2449 2537
imp 4139 4140
+ 542 1
= 4142 17
imp 4143 89
all 4144
imp 4145 89
= 4142 5
imp 4147 89
all 4148
imp 4149 89
imp 123 4150
imp 4146 4151
all 4152
spec 140 127 2140
spec 4153 313 4154
spec 4141 542 4155
spec 117 127 2140
mp 4135 4156 4157
mp 4131 4158 2140
mp 4127 2140 4159
spec 4123 5 4160
mp 4094 4161 2140
= 4069 1069
imp 4163 89
all 4164
imp 4165 89
imp 4074 4082
imp 4166 4167
imp 4167 4166
imp 4169 89
imp 4168 4170
= 846 542
imp 4172 89
all 4173
imp 4174 89
imp 1204 3560
imp 3035 4176
all 4177
imp 4178 89
imp 4175 4179
imp 4180 89
= 846 549
imp 4182 89
all 4183
imp 4184 89
= 59 720
imp 4186 89
all 4187
imp 4188 89
= 1 549
imp 1204 4190
imp 4189 4191
all 4192
imp 4193 89
imp 4185 4194
imp 4195 89
= 4095 69
imp 4197 89
all 4198
imp 4199 89
= 4095 17
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4205 4099
imp 4200 4206
imp 4206 4200
imp 4208 89
imp 4207 4209
imp 4210 89
imp 4196 4211
= 846 720
imp 4213 89
all 4214
imp 4215 89
= 59 896
imp 4217 89
all 4218
imp 4219 89
= 1 720
imp 1204 4221
imp 4220 4222
all 4223
imp 4224 89
imp 4216 4225
imp 4226 89
* 720 1
= 4228 69
imp 4229 89
all 4230
imp 4231 89
= 4228 17
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
= 4228 5
imp 4238 89
all 4239
imp 4240 89
imp 4237 4241
imp 4232 4242
imp 4242 4232
imp 4244 89
imp 4243 4245
imp 4246 89
imp 4227 4247
all 4248
spec 1877 394 2140
spec 4249 1 4250
spec 4212 5 4251
mp 4181 4252 2140
mp 4168 2140 2140
intro 4254
intro 4255
mp 4171 4253 4256
intro 4257
dne 4258
= 1 1069
= 695 2369
imp 4261 89
all 4262
imp 4263 89
+ 2374 127
= 949 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
= 1071 2369
imp 4273 89
all 4274
imp 4275 89
+ 2374 1069
= 949 4277
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 4276 4282
imp 4283 89
s 929
+ 4285 1
= 4286 951
imp 4287 89
all 4288
imp 4289 89
+ 957 929
= 956 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
= 7 951
imp 4299 89
all 4300
imp 4301 89
+ 957 5
= 956 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4302 4308
imp 4309 89
= 1069 1
imp 4310 4311
imp 4298 4312
= 184 2799
imp 4314 89
all 4315
imp 4316 89
+ 2804 17
= 2493 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4317 4323
imp 4324 89
imp 2812 119
imp 4325 4326
all 4327
* 313 2493
s 4329
= 184 4330
imp 4331 89
all 4332
imp 4333 89
* 1 4330
+ 4335 17
= 2506 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4334 4341
imp 4342 89
= 7 4330
imp 4344 89
all 4345
imp 4346 89
+ 4335 5
= 2506 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4347 4353
imp 4354 89
imp 4355 119
imp 4343 4356
all 4357
all 4358
= 2649 492
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 490 4364
imp 4365 89
= 2649 647
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 646 4371
imp 4372 89
imp 4373 119
imp 4366 4374
all 4375
all 4376
all 4377
spec 660 903 2140
spec 4378 896 4379
spec 4359 313 4380
spec 4328 64 4381
spec 4313 17 4382
= 2250 720
imp 4384 89
all 4385
imp 4386 89
* 593 896
s 4388
= 7 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 5
= 903 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
s 3652
+ 4403 1
= 4404 951
imp 4405 89
all 4406
imp 4407 89
+ 957 3652
= 956 4409
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 4408 4414
imp 4415 89
imp 4402 4416
imp 2897 4417
imp 4387 4418
= 2289 896
imp 4420 89
all 4421
imp 4422 89
* 2288 903
s 4424
= 7 4425
imp 4426 89
all 4427
imp 4428 89
* 1 4425
+ 4430 5
= 949 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4429 4436
imp 4437 89
= 1071 2799
imp 4439 89
all 4440
imp 4441 89
+ 2804 1069
= 2493 4443
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
imp 4442 4448
imp 4449 89
imp 4438 4450
imp 2797 4451
imp 4423 4452
all 4453
= 695 903
imp 4455 89
all 4456
imp 4457 89
* 313 949
s 4459
= 7 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 5
= 956 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
* 1072 2493
s 4474
= 1071 4475
imp 4476 89
all 4477
imp 4478 89
* 1 4475
+ 4480 1069
= 2506 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4479 4486
imp 4487 89
imp 4473 4488
imp 4343 4489
imp 4458 4490
all 4491
all 4492
spec 4493 127 2140
spec 4454 5 4494
spec 4419 1 4495
mp 4131 4496 2140
mp 4094 4497 2140
mp 4009 4498 2140
mp 4284 4383 4499
mp 4272 4500 2140
refl 64
law 4502
subst 4260 64 17 4501 4503
subst 4099 17 64 4504 2140
mp 4166 4259 4505
mp 4074 4506 2140
mp 4082 4162 4507
= 7 2288
imp 4509 89
all 4510
imp 4511 89
imp 4512 4116
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
spec 4515 1 2140
imp 4150 201
imp 713 4519
= 695 17
imp 4521 89
all 4522
imp 4523 89
= 695 5
imp 4525 89
all 4526
imp 4527 89
imp 123 4528
imp 4524 4529
all 4530
spec 140 208 2140
spec 4531 142 4532
spec 4520 591 4533
mp 760 4534 2140
spec 117 142 2140
mp 4139 4535 4536
mp 4047 2140 4537
mp 4062 4538 2140
intro 4539
mp 4065 4518 4540
intro 4541
intro 4542
mp 4062 2140 2140
intro 4544
intro 4545
mp 4075 2140 4546
intro 4547
dne 4548
mp 4062 4543 4549
intro 4550
mp 760 2140 2140
intro 4552
intro 4553
mp 4075 2140 4554
intro 4555
dne 4556
mp 760 4551 4557
intro 4558
mp 4076 4559 2140
mp 4517 2140 4560
intro 4561
gen 4562
mp 4078 4508 4563
intro 4564
dne 4565
mp 4068 2140 4566
intro 4567
= 592 591
imp 4569 89
all 4570
imp 4571 89
= 2289 3996
imp 4573 89
all 4574
imp 4575 89
+ 4001 542
= 896 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 4572 4585
imp 4586 89
spec 4066 127 2140
spec 107 313 2140
mp 4572 2140 4589
= 394 1
imp 4073 4591
imp 4591 4073
imp 4593 89
imp 4592 4594
= 542 1
imp 4099 4596
imp 4596 4099
imp 4598 89
imp 4597 4599
imp 4600 89
imp 1211 4601
imp 4196 4602
spec 1885 394 2140
spec 4603 1 4604
mp 4181 4605 2140
imp 4402 1211
imp 4387 4607
= 184 896
imp 4609 89
all 4610
imp 4611 89
imp 3952 1211
imp 4612 4613
all 4614
spec 4615 127 2140
spec 4608 1 4616
mp 4131 4617 2140
mp 4009 4618 2140
mp 1211 4606 4619
mp 4592 2140 2140
intro 4621
intro 4622
mp 4595 4620 4623
intro 4624
dne 4625
mp 4073 4626 2140
refl 394
law 4628
subst 3560 394 1 4627 4629
subst 4402 1 394 4630 2140
mp 4584 4590 4631
intro 4632
mp 4587 4588 4633
intro 4634
mp 4068 2140 4635
intro 4636
mp 4074 4568 4637
intro 4638
dne 4639
mp 4068 2140 4640
intro 4641
gen 4642
mp 4011 4043 4643
intro 4644
dne 4645
mp 3994 2140 4646
intro 4647
gen 4648
mp 3937 3969 4649
intro 4650
dne 4651
intro 4652
intro 4653
gen 4654
intro 4655
intro 4656
gen 4657
mp 3781 3923 4658
mp 3720 3754 4659
intro 4660
intro 4661
intro 4662
intro 4663
intro 4664
intro 4665
gen 4666
gen 4667
gen 4668
gen 4669
gen 4670
gen 4671
gen 4672
mp 1945 3679 4673
intro 4674
mp 1208 2140 2140
intro 4676
intro 4677
mp 1210 2140 4678
intro 4679
dne 4680
spec 1207 5 4681
mp 944 4682 2140
= 51 5
= 51 1
imp 4685 89
imp 1120 4686
spec 204 51 2140
spec 4687 5 4688
mp 1404 2140 3175
intro 4690
dne 4691
mp 1221 4689 4692
refl 5
law 4694
subst 1399 5 51 2140 4695
mp 4684 4693 4696
intro 4697
mp 1202 4683 4698
intro 4699
mp 1879 2140 4700
spec 92 5 2140
subst 1154 5 1 2140 4702
intro 4703
mp 1808 4701 4704
intro 4705
intro 4706
intro 4707
gen 4708
gen 4709
mp 1886 4675 4710
intro 4711
imp 276 1154
imp 1154 276
imp 4714 89
imp 4713 4715
imp 398 1203
imp 298 4717
all 4718
= 59 161
imp 4720 89
all 4721
imp 4722 89
imp 4723 298
imp 298 4723
imp 4725 89
imp 4724 4726
imp 4727 89
imp 4719 4728
all 4729
spec 1856 5 2140
spec 4730 1 4731
spec 1854 17 4732
imp 1204 3468
imp 398 4734
all 4735
imp 4736 89
imp 3368 4737
mp 4736 2140 2140
intro 4739
intro 4740
mp 4738 2140 4741
intro 4742
dne 4743
spec 4735 1 4744
mp 527 4745 2140
mp 1204 4746 2140
subst 527 1 127 4747 2140
mp 1645 2140 4748
intro 4749
dne 4750
intro 4751
intro 4752
gen 4753
mp 2087 4733 4754
mp 4713 2140 2140
intro 4756
intro 4757
mp 4716 4755 4758
intro 4759
dne 4760
mp 276 4761 2140
intro 4762
intro 4763
mp 1870 2140 4764
= 1 69
* 1 17
= 70 4767
spec 66 5 2140
spec 4768 1 4769
subst 4766 59 64 4770 3427
= 1620 69
imp 4772 89
all 4773
imp 4774 89
imp 3084 4775
= 1588 17
imp 4777 89
all 4778
imp 4779 89
= 1588 69
imp 4781 89
all 4782
imp 4783 89
imp 4780 4784
all 4785
spec 279 17 2140
spec 4786 1 4787
spec 4776 5 4788
mp 1868 2140 2140
mp 1154 4789 4790
subst 3058 64 59 4771 4791
mp 276 2140 4792
intro 4793
= 1620 163
imp 4795 89
all 4796
imp 4797 89
imp 1645 4798
spec 4786 5 4787
spec 4799 1 4800
mp 272 4801 2140
mp 276 2140 4802
intro 4803
mp 1868 4794 4804
intro 4805
dne 4806
intro 4807
mp 1871 4765 4808
intro 4809
intro 4810
gen 4811
gen 4812
gen 4813
mp 1878 4712 4814
intro 4815
imp 1799 298
imp 298 1799
imp 4818 89
imp 4817 4819
= 59 3650
imp 4821 89
all 4822
imp 4823 89
imp 4824 446
imp 446 4824
imp 4826 89
imp 4825 4827
imp 4828 89
imp 4719 4829
imp 4723 527
imp 527 4723
imp 4832 89
imp 4831 4833
imp 4834 89
imp 1832 4835
all 4836
spec 1844 5 2140
spec 4837 17 4838
spec 4830 1 4839
mp 1848 4840 2140
mp 4817 2140 2140
intro 4842
intro 4843
mp 4820 4841 4844
intro 4845
dne 4846
subst 944 69 1069 3108 2140
mp 1799 4847 4848
intro 4849
mp 1849 2140 4850
= 1 378
refl 69
law 4853
subst 4852 69 1069 3108 4854
= 70 163
imp 4856 89
all 4857
imp 4858 89
imp 1979 4859
spec 279 1 2140
spec 278 5 4861
spec 4860 17 4862
mp 298 4863 2140
subst 944 1069 69 4855 4864
intro 4865
mp 1850 4851 4866
intro 4867
intro 4868
gen 4869
gen 4870
gen 4871
mp 1857 4816 4872
intro 4873
* 17 51
spec 53 17 2140
= 59 163
imp 4877 89
all 4878
imp 4879 89
imp 446 1471
imp 298 4881
all 4882
imp 4883 89
imp 1817 4884
imp 4885 89
imp 4886 89
imp 97 4887
imp 4888 89
= 55 127
imp 4890 89
all 4891
imp 4892 89
imp 527 1471
imp 446 4894
all 4895
imp 4896 89
imp 4893 4897
imp 4898 89
imp 4899 89
imp 1817 4900
imp 4901 89
= 59 751
imp 4903 89
all 4904
imp 4905 89
* 142 51
= 59 4907
imp 4908 89
all 4909
imp 4910 89
imp 4906 4911
imp 4723 4912
imp 4902 4913
= 55 142
imp 4915 89
all 4916
imp 4917 89
imp 398 1471
imp 527 4919
all 4920
imp 4921 89
imp 4918 4922
imp 4923 89
imp 4924 89
imp 4893 4925
imp 4926 89
= 59 4875
imp 4928 89
all 4929
imp 4930 89
imp 1795 4931
imp 1799 4932
imp 4927 4933
all 4934
imp 1777 527
imp 398 4936
all 4937
imp 4938 89
imp 1769 4939
imp 4940 89
imp 4941 89
imp 1773 4942
imp 4943 89
imp 1791 1799
imp 1795 4945
imp 4944 4946
all 4947
all 4948
spec 1806 1 2140
spec 1805 5 4950
spec 4949 51 4951
spec 4935 17 4952
spec 4914 1 4953
spec 1828 1 2140
spec 1827 5 4955
mp 1832 4956 2140
mp 4889 4954 4957
= 4767 70
spec 4878 17 2140
= 1 163
spec 3106 1 3107
refl 70
law 4963
subst 4961 70 4767 4962 4964
mp 4959 4960 4965
intro 4966
mp 4880 4958 4967
mp 1836 4968 2140
subst 944 4875 17 4876 4969
intro 4970
mp 1837 2140 4971
= 70 761
imp 4973 89
all 4974
imp 4975 89
imp 1999 4976
spec 278 17 4861
spec 4977 5 4978
mp 446 4979 2140
intro 4980
mp 1838 4972 4981
intro 4982
intro 4983
gen 4984
gen 4985
gen 4986
mp 1845 4874 4987
intro 4988
spec 97 5 2140
mp 1817 2140 4990
spec 97 1 2140
mp 97 2140 4992
spec 1809 1 2140
spec 1808 51 4994
mp 1203 4995 2195
intro 4996
intro 4997
gen 4998
mp 1820 4993 4999
intro 5000
mp 1823 4991 5001
intro 5002
intro 5003
gen 5004
gen 5005
mp 1829 4989 5006
intro 5007
gen 4704
gen 5009
mp 1810 5008 5010
intro 5011
* 127 542
= 59 5013
imp 5014 89
all 5015
imp 5016 89
* 127 394
= 59 5018
imp 5019 89
all 5020
imp 5021 89
* 142 549
= 59 5023
imp 5024 89
all 5025
imp 5026 89
* 142 542
= 59 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 298
imp 5027 5033
all 5034
imp 5035 89
imp 5022 5036
imp 5037 89
imp 5038 89
imp 5017 5039
imp 5040 89
imp 5041 89
all 5042
* 394 720
= 59 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 1538
all 5049
imp 5050 89
imp 298 5051
imp 5052 89
imp 5053 89
imp 5027 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
* 5 142
spec 1749 5060 2140
spec 5059 3652 5061
= 70 3650
imp 5063 89
all 5064
imp 5065 89
= 268 5018
imp 5067 89
all 5068
imp 5069 89
= 268 5013
imp 5071 89
all 5072
imp 5073 89
mp 5038 2140 2140
intro 5075
intro 5076
mp 5040 2140 5077
intro 5078
dne 5079
mp 5035 2140 2140
intro 5081
intro 5082
mp 5037 5080 5083
intro 5084
dne 5085
spec 5034 17 5086
= 1787 1787
spec 5072 394 2140
refl 1787
law 5090
mp 5088 5089 5091
intro 5092
mp 5074 5087 5093
= 945 945
spec 5068 142 2140
refl 945
law 5097
mp 5095 5096 5098
intro 5099
mp 5070 5094 5100
* 142 394
= 268 5102
imp 5103 89
all 5104
imp 5105 89
= 70 5102
imp 5107 89
all 5108
imp 5109 89
imp 1154 3058
imp 1645 5111
= 1588 5
imp 5113 89
all 5114
imp 5115 89
imp 944 5116
imp 4780 5117
all 5118
spec 1158 17 2140
spec 5119 5 5120
spec 5112 3650 5121
= 268 5028
imp 5123 89
all 5124
imp 5125 89
= 268 5023
imp 5127 89
all 5128
imp 5129 89
* 394 549
= 59 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 446
imp 5048 5136
= 70 5028
imp 5138 89
all 5139
imp 5140 89
all 5137
imp 5142 89
imp 5141 5143
= 70 5023
imp 5145 89
all 5146
imp 5147 89
imp 5144 89
imp 5149 89
imp 5148 5150
mp 5149 2140 2140
intro 5152
intro 5153
mp 5151 2140 5154
intro 5155
dne 5156
mp 5142 2140 2140
intro 5158
intro 5159
mp 5144 5157 5160
intro 5161
dne 5162
spec 5137 17 5163
mp 5130 5164 2140
mp 5126 5165 2140
mp 272 5122 5166
* 394 542
= 59 5168
imp 5169 89
all 5170
imp 5171 89
* 3519 1
= 5173 1586
imp 5174 89
all 5175
imp 5176 89
imp 944 5177
* 542 17
* 5179 1
* 542 5
= 5180 5181
imp 5182 89
all 5183
imp 5184 89
imp 944 5185
all 5186
spec 1758 127 2140
spec 5187 1 5188
spec 5178 142 5189
imp 3035 1777
imp 4189 5191
= 1588 542
imp 5193 89
all 5194
imp 5195 89
all 5192
imp 5197 89
imp 5196 5198
= 1588 549
imp 5200 89
all 5201
imp 5202 89
imp 5199 89
imp 5204 89
imp 5203 5205
mp 5204 2140 2140
intro 5207
intro 5208
mp 5206 2140 5209
intro 5210
dne 5211
mp 5197 2140 2140
intro 5213
intro 5214
mp 5199 5212 5215
intro 5216
dne 5217
spec 5192 1 5218
* 761 1
= 5220 5023
imp 5221 89
all 5222
imp 5223 89
imp 1713 89
imp 3517 89
imp 5177 944
imp 5226 5227
= 394 0
imp 5229 89
imp 5185 944
imp 5230 5231
all 5232
spec 1764 127 2140
spec 5233 1 5234
spec 5228 542 5235
mp 5225 5236 2140
= 1 761
refl 268
law 5239
subst 5238 268 5 2140 5240
mp 5148 2140 2140
intro 5242
intro 5243
mp 5151 2140 5244
intro 5245
dne 5246
subst 5048 5 268 5241 5247
mp 5224 5237 5248
mp 3035 5219 5249
= 5220 5028
imp 5251 89
all 5252
imp 5253 89
spec 5228 394 5235
mp 5225 5255 2140
mp 5141 2140 2140
intro 5257
intro 5258
mp 5144 5157 5259
intro 5260
dne 5261
subst 5135 5 268 5241 5262
mp 5254 5256 5263
mp 1777 5250 5264
mp 398 5190 5265
subst 5172 268 5 2140 5266
mp 5110 5167 5267
mp 5106 2140 5268
intro 5269
gen 5270
mp 1153 5101 5271
intro 5272
dne 5273
mp 5066 2140 5274
intro 5275
gen 5276
mp 5043 5062 5277
intro 5278
dne 5279
mp 1799 2140 5280
intro 5281
= 1 929
= 3105 0
subst 1399 5 0 2140 4695
spec 49 17 2140
subst 5284 0 5 5285 5286
refl 1069
law 5288
subst 5283 1069 0 5287 5289
spec 102 1 2140
subst 944 0 1069 5290 5291
mp 1799 2140 5292
intro 5293
mp 1340 5282 5294
intro 5295
dne 5296
intro 5297
intro 5298
intro 5299
gen 5300
gen 5301
gen 5302
gen 5303
gen 5304
mp 1807 5012 5305
intro 5306
spec 270 1 2140
= 142 208
imp 5309 89
all 5310
spec 213 127 2140
mp 5225 5312 2140
= 163 17
* 163 208
= 5315 235
* 161 208
= 5317 3637
= 161 127
imp 5318 5319
* 394 127
* 5321 208
= 5322 236
= 5321 5
imp 5323 5324
all 5325
spec 244 163 2140
spec 5326 17 5327
spec 5320 1 5328
* 161 1
= 5330 268
* 161 394
= 5332 1
* 751 5
* 394 142
* 5335 17
= 5336 1
* 1 394
= 1588 5338
spec 66 142 2140
spec 5339 17 5340
subst 5337 161 945 5341 2140
* 5 3650
= 1 5336
* 3650 5
* 5102 17
= 5346 1
* 127 5060
* 142 1787
= 5349 1
* 3652 142
* 945 1
* 17 1620
= 5352 5353
* 163 1
* 127 59
= 5355 5356
all 5357
spec 86 5 2140
spec 5358 127 5359
spec 5354 142 5360
* 163 142
= 5332 5338
refl 5362
law 5364
subst 5363 163 3652 3657 5365
= 1 5332
* 142 70
= 5330 5368
* 1586 1
* 394 59
= 5370 5371
all 5372
spec 86 127 2140
spec 5373 5 5374
spec 5369 142 5375
subst 5367 5362 5348 5376 5365
subst 5350 5362 5351 5366 5377
subst 5350 5351 5343 5361 5378
* 127 761
* 142 3519
= 5381 1620
spec 5339 5 5340
refl 5380
law 5384
subst 5382 761 5060 5383 5385
* 5102 1
* 142 1588
= 5387 5388
spec 5373 142 5374
spec 5389 5 5390
subst 5347 5380 5348 5386 5391
subst 5347 5348 5343 5379 5392
= 5336 4767
spec 5339 127 5340
refl 5334
law 5396
subst 5394 751 3650 5395 5397
subst 5337 5345 5343 5393 5398
subst 5344 5334 5343 5399 5397
subst 5333 5351 5343 5361 5366
subst 5333 5343 5334 5400 5401
subst 5333 5334 945 5342 5402
subst 5331 142 208 2140 5403
mp 5316 5329 5404
mp 5314 2140 5405
intro 5406
gen 5407
mp 5311 5313 5408
intro 5409
dne 5410
mp 839 5308 5411
intro 5412
mp 272 2140 5413
intro 5414
gen 5415
mp 1754 2140 5416
intro 5417
dne 5418
intro 5419
intro 5420
gen 5421
gen 5422
gen 5423
mp 1765 5307 5424
intro 5425
* 751 1
= 5427 161
imp 5428 89
all 5429
imp 5430 89
spec 5429 1 2140
= 5334 1
* 127 70
* 142 163
= 5435 1620
refl 5434
law 5437
subst 5436 70 5 2140 5438
* 1 929
= 1 5435
= 5435 1
* 127 4767
* 142 3652
= 5444 1
* 1 378
* 5 751
= 5447 59
refl 5446
law 5449
subst 5448 378 929 3660 5450
* 3105 17
* 5060 1
* 5 1620
= 5453 5454
spec 86 1 2140
spec 85 127 5456
spec 5455 17 5457
* 268 17
* 761 127
= 5460 3105
spec 3655 1 3656
refl 5459
law 5463
subst 5461 268 3105 5462 5464
= 1 5460
* 142 59
= 5220 5467
spec 5373 1 5374
spec 5468 17 5469
subst 5466 5459 5443 5470 5464
subst 5445 5459 5452 5465 5471
subst 5445 5452 5446 5458 5472
subst 5445 5446 5440 5451 5473
subst 5436 70 4767 4962 5438
subst 5442 5443 5440 5474 5475
subst 5441 5434 5440 5476 5438
* 929 1
= 5345 1
* 17 3105
= 5348 1
* 4767 127
* 3652 1
* 5 268
= 5483 5484
spec 85 17 5456
spec 5485 127 5486
* 70 127
= 5362 3654
refl 5488
law 5490
subst 5489 70 4767 4962 5491
= 1 5362
all 5468
spec 86 17 2140
spec 5494 1 5495
spec 5357 127 5496
subst 5493 5488 5480 5497 5491
subst 5481 5488 5482 5492 5498
subst 5481 5482 5440 5487 5499
* 17 268
= 5380 268
refl 5501
law 5503
subst 5502 268 3105 5462 5504
* 3650 1
* 127 1620
= 5506 5507
spec 5494 127 5495
spec 5508 1 5509
subst 5479 5501 5480 5505 5510
subst 5479 5480 5440 5500 5511
= 5334 64
refl 1751
law 5514
subst 5513 378 929 3660 5515
subst 5433 5478 5440 5512 5516
subst 5433 5440 5434 5477 5517
subst 5433 5434 163 5439 5518
mp 1752 5432 5519
intro 5520
mp 5431 2140 5521
intro 5522
gen 5523
mp 943 2140 5524
intro 5525
dne 5526
intro 5527
gen 5528
gen 5529
gen 5530
mp 1759 5426 5531
intro 5532
= 25 17
imp 5534 89
all 5535
imp 5536 89
imp 398 1538
all 5538
imp 5539 89
imp 298 5540
imp 5541 89
imp 5542 89
imp 527 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 3747 5548
= 25 142
imp 5550 89
all 5551
imp 5552 89
imp 5553 1744
all 5554
spec 1747 5 2140
spec 5555 5 5556
spec 5549 1 5557
spec 107 5 2140
mp 5537 5558 5559
gen 5560
gen 5561
mp 1750 5533 5562
intro 5563
= 25 313
imp 5565 89
all 5566
imp 5567 89
imp 5568 1744
all 5569
all 5570
imp 1747 5571
all 5572
= 25 0
imp 5574 89
all 5575
imp 5576 89
imp 5577 1744
all 5578
all 5579
ind 1747
imp 446 1482
all 5582
imp 5583 89
imp 92 5584
imp 5585 89
imp 5586 89
imp 298 5587
imp 5588 89
spec 1742 1 2140
imp 446 446
imp 298 5591
all 5592
imp 5593 89
imp 1427 5594
imp 5595 89
imp 5596 89
imp 944 5597
imp 5598 89
spec 1480 5 2140
mp 5577 5600 2140
subst 1399 5 0 5601 4695
spec 1490 1 2140
subst 5599 0 5 5602 5603
mp 5589 5590 5604
intro 5605
intro 5606
gen 5607
gen 5608
mp 5580 5581 5609
imp 780 1205
= 1503 17
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
imp 453 5616
imp 5617 89
imp 523 5618
imp 5619 89
imp 5611 5620
imp 5621 89
imp 5622 89
all 5623
spec 1536 1 2140
spec 1535 5 5625
imp 1735 89
all 5627
imp 5628 89
imp 1671 89
all 5630
= 25 394
imp 5632 89
all 5633
imp 5634 89
imp 5635 1744
= 25 542
imp 5637 89
all 5638
imp 5639 89
imp 5640 1744
all 5641
spec 5642 1 2140
spec 5636 17 5643
spec 282 1 2140
spec 281 127 5645
= 128 591
imp 5647 89
all 5648
imp 5649 89
imp 665 201
imp 1097 5651
spec 4531 17 4532
spec 5652 313 5653
mp 5619 2140 2140
intro 5655
intro 5656
mp 5621 2140 5657
intro 5658
dne 5659
imp 3626 89
imp 3628 259
imp 112 5662
spec 225 0 2140
spec 5663 17 5664
mp 2431 5665 2457
refl 0
law 5667
subst 206 0 17 2140 5668
mp 780 2140 5669
intro 5670
mp 5661 5666 5671
mp 523 5660 5672
mp 453 2140 2140
intro 5674
intro 5675
mp 5617 5673 5676
intro 5677
dne 5678
mp 453 5654 5679
mp 5650 5680 2140
mp 3973 5646 5681
mp 393 5644 5682
imp 1777 1655
all 5684
imp 5685 89
imp 527 5686
imp 5687 89
imp 5688 89
imp 398 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
spec 5692 1 2140
= 17 127
imp 3517 5696
+ 1588 127
= 5698 142
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 750 5703
imp 5704 89
imp 2395 5705
imp 5706 89
imp 5697 5707
imp 5708 89
imp 1777 298
imp 527 5710
all 5711
imp 5712 89
imp 398 5713
imp 5714 89
imp 5715 89
imp 446 5716
imp 5717 89
imp 5718 5691
imp 5709 5719
= 5 142
imp 5229 5721
= 246 542
imp 5723 89
all 5724
imp 5725 89
+ 4069 17
= 5727 394
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 713 5732
imp 5733 89
imp 5726 5734
imp 5735 89
imp 5722 5736
imp 5737 89
imp 3035 298
imp 446 5739
all 5740
imp 5741 89
imp 1777 5742
imp 5743 89
imp 5744 89
imp 298 5745
imp 5746 89
imp 3035 5710
all 5748
imp 5749 89
imp 398 5750
imp 5751 89
imp 5752 89
imp 1777 5753
imp 5754 89
imp 5747 5755
imp 5738 5756
all 5757
= 542 0
imp 5759 1714
= 246 549
imp 5761 89
all 5762
imp 5763 89
= 184 549
imp 5765 89
all 5766
imp 5767 89
+ 4095 17
= 5769 127
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5768 5774
imp 5775 89
imp 5764 5776
imp 5777 89
imp 5760 5778
imp 5779 89
imp 4189 298
imp 446 5781
all 5782
imp 5783 89
imp 3035 5784
imp 5785 89
imp 5786 89
imp 298 5787
imp 5788 89
imp 4189 1547
all 5790
imp 5791 89
imp 446 5792
imp 5793 89
imp 5794 89
imp 3035 5795
imp 5796 89
imp 5789 5797
imp 5780 5798
all 5799
all 5800
spec 1740 127 2140
spec 5801 17 5802
spec 5758 5 5803
spec 5720 1 5804
mp 1727 5805 2140
mp 1671 5806 2140
mp 1735 5695 5807
intro 5808
mp 5694 2140 5809
intro 5810
gen 5811
mp 5631 5683 5812
intro 5813
dne 5814
mp 5629 2140 5815
intro 5816
gen 5817
mp 5624 5626 5818
intro 5819
dne 5820
mp 1744 2140 5821
intro 5822
subst 5599 0 5 5285 5603
mp 5589 5590 5824
intro 5825
mp 1744 2140 5826
intro 5827
mp 1340 5823 5828
intro 5829
dne 5830
intro 5831
gen 5832
gen 5833
intro 5834
gen 5835
mp 5573 5610 5836
mp 1748 5564 5837
intro 5838
imp 398 5710
all 5840
imp 5841 89
imp 398 5842
imp 5843 89
imp 5844 89
imp 527 5845
imp 5846 89
imp 5847 5691
imp 1777 1538
all 5849
imp 5850 89
imp 298 5851
imp 5852 89
imp 5853 89
imp 398 5854
imp 5855 89
imp 446 5710
all 5857
imp 5858 89
imp 398 5859
imp 5860 89
imp 5861 89
imp 298 5862
imp 5863 89
imp 5856 5864
all 5865
spec 1558 17 2140
spec 5866 127 5867
spec 5848 1 5868
+ 142 1588
= 1597 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
+ 142 5181
+ 394 4069
= 5878 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5718 5847
imp 5886 5887
* 549 5
+ 394 5889
+ 127 4095
= 5890 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 398 5739
all 5899
imp 5900 89
imp 1777 5901
imp 5902 89
imp 5903 89
imp 527 5904
imp 5905 89
imp 5906 5747
imp 5898 5907
all 5908
* 720 5
+ 142 5910
+ 127 4228
= 5911 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 527 5781
all 5920
imp 5921 89
imp 3035 5922
imp 5923 89
imp 5924 89
imp 446 5925
imp 5926 89
imp 5927 5789
imp 5919 5928
all 5929
all 5930
spec 1676 127 2140
spec 5931 5 5932
spec 5909 17 5933
spec 5888 1 5934
imp 3517 1501
= 3534 142
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 760 5941
imp 5942 89
imp 2395 5943
imp 5944 89
imp 5936 5945
imp 5946 89
+ 17 5181
= 5948 5879
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5947 5955
+ 542 268
= 1574 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 3480 5964
all 5965
spec 1711 17 2140
spec 5966 127 5967
spec 5956 5 5968
mp 1727 5969 2140
mp 5877 5935 5970
mp 1671 5971 2140
mp 1663 5869 5972
intro 5973
intro 5974
gen 5975
gen 5976
gen 5977
gen 5978
mp 1741 5839 5979
intro 5980
imp 811 89
all 5982
imp 3445 89
all 5984
imp 5985 89
spec 1686 17 2140
spec 5986 5 5987
+ 394 1620
= 1619 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
spec 5994 1 2140
+ 5 70
* 17 0
+ 127 5999
= 5998 6000
spec 1703 0 2140
= 1574 1
+ 163 17
= 6004 1
* 127 0
+ 142 6006
= 1 6007
= 6007 1
add0 127
law 6010
= 6007 143
mul0 17
law 6013
refl 6000
law 6015
subst 6012 5999 0 6014 6016
subst 6009 3307 127 6011 6017
subst 6008 6000 127 6018 6016
= 5 127
imp 780 6020
= 184 127
imp 6022 89
all 6023
imp 6024 89
+ 268 17
= 6026 142
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 523 6033
imp 6034 89
imp 6021 6035
imp 6036 89
imp 1713 781
= 162 394
imp 6039 89
imp 760 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 389 6045
imp 6046 89
imp 6038 6047
imp 6048 89
imp 3514 801
imp 6049 6050
spec 3548 1 3579
spec 6051 5 6052
mp 811 6053 2140
mp 6037 6054 2140
subst 6005 127 6000 6019 6055
+ 4767 5
= 1 6004
= 6004 42
refl 1521
law 6060
subst 6059 70 4767 4962 6061
subst 6058 1521 6057 6062 6061
+ 5 4767
= 25 42
spec 15 5 2140
spec 6065 4767 6066
= 1574 25
refl 5998
law 6069
subst 6068 70 4767 4962 6070
subst 6003 6064 6057 6067 6071
subst 6003 6057 1521 6063 6072
subst 6003 1521 6000 6056 6073
mp 6001 6002 6074
intro 6075
mp 1705 5997 6076
intro 6077
mp 5996 2140 6078
intro 6079
gen 6080
mp 5983 5988 6081
intro 6082
dne 6083
intro 6084
gen 6085
gen 6086
gen 6087
mp 1712 5981 6088
intro 6089
imp 3514 791
imp 3501 6091
imp 389 6092
imp 3545 766
imp 3531 6094
imp 2395 6095
all 6096
imp 3573 89
imp 453 6098
imp 6099 89
imp 3572 6100
imp 3559 6101
imp 523 6102
all 6103
all 6104
spec 1693 127 2140
spec 6105 17 6106
spec 6097 5 6107
spec 6093 1 6108
mp 523 6109 5672
mp 798 6110 2140
mp 1514 6111 2140
mp 819 2140 2140
intro 6113
intro 6114
mp 821 6112 6115
intro 6116
dne 6117
mp 819 2140 6118
intro 6119
= 475 1
mp 1502 2140 2140
intro 6122
intro 6123
mp 1513 2140 6124
intro 6125
dne 6126
mp 780 6127 2140
spec 3 1 2140
= 475 13
* 0 5
spec 49 5 2140
= 378 4767
subst 6133 17 0 2140 4854
subst 3067 6131 0 6132 6134
refl 818
law 6136
subst 6130 69 0 6135 6137
subst 6121 2 1 6129 6138
subst 6121 1 127 6128 6139
mp 819 2140 6140
intro 6141
mp 1760 6120 6142
intro 6143
dne 6144
intro 6145
intro 6146
gen 6147
gen 6148
gen 6149
gen 6150
mp 1700 6090 6151
intro 6152
mp 795 2140 2140
intro 6154
intro 6155
mp 797 2140 6156
intro 6157
dne 6158
mp 523 6159 2140
= 475 142
imp 6161 89
imp 1097 6162
imp 6163 89
= 1716 394
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 1097 6169
imp 6170 89
imp 750 6166
imp 6172 89
+ 5335 1
= 6174 542
imp 6175 89
imp 2207 6176
imp 6177 89
imp 1714 89
imp 2910 6179
+ 751 5
= 6181 394
imp 6182 89
imp 541 6183
imp 6184 89
+ 5335 17
= 6186 542
imp 6187 89
imp 895 6188
imp 6189 89
+ 1586 1
= 6191 542
imp 6192 89
imp 2207 6193
imp 6194 89
imp 3643 769
imp 6196 89
imp 6195 6197
imp 6190 6198
* 542 394
+ 6200 127
= 6201 549
imp 6202 89
imp 4131 6203
imp 6204 89
= 7 549
imp 6206 89
all 6207
imp 6208 89
+ 5181 1
= 6210 549
imp 6211 89
imp 6209 6212
imp 6213 89
= 394 5
imp 2910 89
imp 6215 6216
imp 6217 89
imp 6214 6218
imp 6205 6219
all 6220
* 549 542
+ 6222 17
= 6223 720
imp 6224 89
imp 2642 6225
imp 6226 89
= 7 720
imp 6228 89
all 6229
imp 6230 89
+ 5889 1
= 6232 720
imp 6233 89
imp 6231 6234
imp 6235 89
= 542 5
imp 6237 769
imp 6238 89
imp 6236 6239
imp 6227 6240
all 6241
all 6242
= 695 896
imp 6244 89
all 6245
imp 6246 89
* 720 127
+ 6248 17
= 6249 896
imp 6250 89
imp 6247 6251
imp 6252 89
= 7 896
imp 6254 89
all 6255
imp 6256 89
+ 5910 1
= 6258 896
imp 6259 89
imp 6257 6260
imp 6261 89
imp 6262 771
imp 6253 6263
all 6264
all 6265
all 6266
= 752 903
imp 6268 89
imp 750 6269
imp 6270 89
= 762 903
imp 6272 89
imp 760 6273
imp 6274 89
imp 6275 771
imp 6271 6276
all 6277
all 6278
all 6279
all 6280
spec 778 394 2140
spec 6281 142 6282
spec 6267 127 6283
spec 6243 5 6284
spec 6221 1 6285
spec 6199 17 6286
mp 6185 6287 2140
mp 6173 6288 2140
mp 1714 2140 2140
intro 6290
intro 6291
mp 6180 6289 6292
intro 6293
dne 6294
subst 6178 5 17 6295 2140
intro 6296
mp 750 2140 2140
mp 6165 6298 2140
intro 6299
mp 6173 6297 6300
mp 756 2140 6301
intro 6302
gen 6303
mp 6167 2140 6304
intro 6305
dne 6306
intro 6307
mp 6168 2140 2140
intro 6309
intro 6310
mp 6170 2140 6311
intro 6312
dne 6313
mp 6168 6308 6314
intro 6315
mp 1097 2140 2140
intro 6317
intro 6318
mp 6170 2140 6319
intro 6320
dne 6321
mp 1097 6316 6322
intro 6323
imp 1713 5721
imp 389 6171
imp 6326 89
imp 6325 6327
mp 6326 2140 2140
intro 6329
intro 6330
mp 6328 2140 6331
intro 6332
dne 6333
mp 389 6334 2140
mp 6171 6324 6335
intro 6336
mp 788 2140 2140
intro 6338
intro 6339
mp 790 2140 6340
intro 6341
dne 6342
mp 788 6337 6343
intro 6344
mp 786 2140 2140
intro 6346
intro 6347
mp 790 2140 6348
intro 6349
dne 6350
mp 786 6345 6351
intro 6352
mp 791 6353 2140
mp 6164 2140 6354
intro 6355
gen 6356
mp 793 6160 6357
intro 6358
dne 6359
intro 6360
intro 6361
intro 6362
gen 6363
gen 6364
gen 6365
gen 6366
mp 1694 6153 6367
intro 6368
= 818 142
imp 6370 89
imp 453 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 259 6379
spec 1499 5 2140
spec 6380 1 6381
spec 5663 1 5664
spec 112 1 2140
mp 112 6383 6384
subst 206 0 1 2140 5668
mp 206 2140 6386
intro 6387
mp 3628 6385 6388
mp 259 6382 6389
imp 5983 89
imp 766 89
all 6392
imp 6393 89
imp 389 6394
imp 6395 89
imp 3085 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
spec 6399 5 2140
imp 791 3501
imp 766 3531
all 6404
imp 6100 3559
all 6406
all 6407
spec 826 127 2140
spec 6408 17 6409
spec 6405 5 6410
spec 6403 1 6411
mp 822 6412 2140
mp 798 6402 6413
intro 6414
mp 6401 2140 6415
intro 6416
gen 6417
mp 1493 2140 6418
intro 6419
dne 6420
mp 6391 2140 6421
intro 6422
gen 6423
mp 1496 6390 6424
intro 6425
dne 6426
mp 1685 2140 6427
intro 6428
= 0 0
imp 206 6430
* 5 0
+ 6432 1
= 6433 17
imp 6434 89
imp 409 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 259 6440
imp 6441 89
imp 6431 6442
imp 6443 89
spec 1683 0 2140
intro 5668
mp 6431 2140 6446
spec 3629 1 3630
mp 259 6448 2140
subst 1205 1 0 2140 3239
mp 3627 6449 6450
intro 6451
dne 6452
intro 6453
mp 6441 6447 6454
intro 6455
mp 6444 6445 6456
intro 6457
mp 1685 2140 6458
intro 6459
mp 207 6429 6460
intro 6461
dne 6462
gen 6463
gen 6464
mp 1687 6369 6465
intro 6466
+ 127 69
+ 0 70
= 6468 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
spec 1584 1 2140
spec 1583 5 6477
+ 142 69
= 6479 6469
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
+ 142 70
= 6468 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
+ 142 163
+ 394 268
= 6495 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
+ 394 163
+ 17 268
= 6504 6505
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 6495 6505
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6512 6519
imp 6503 6520
+ 394 761
= 6522 1630
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
= 6522 1621
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 1628 6536
imp 6529 6537
all 6538
spec 1617 1 2140
spec 1616 5 6540
spec 6539 17 6541
spec 6521 0 6542
+ 127 70
= 6479 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 1574 6496
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6512 6558
spec 1640 1 2140
spec 1639 17 6560
spec 6559 5 6561
= 70 394
imp 6563 89
all 6564
imp 6565 89
+ 394 5181
+ 17 4069
= 6567 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 6512
imp 6566 6576
= 268 542
imp 6578 89
all 6579
imp 6580 89
+ 127 5889
+ 17 4095
= 6582 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 1628
imp 6581 6591
all 6592
spec 1650 1 2140
spec 1649 127 6594
spec 6593 17 6595
spec 6577 5 6596
mp 1660 2140 2140
intro 6598
intro 6599
mp 1662 2140 6600
intro 6601
dne 6602
mp 527 2140 2140
intro 6604
intro 6605
mp 1659 6603 6606
intro 6607
dne 6608
mp 527 6597 6609
mp 1596 6610 2140
mp 6551 6562 6611
mp 6494 6543 6612
spec 1653 1 2140
spec 1652 17 6614
mp 1662 2140 3125
intro 6616
dne 6617
mp 446 6615 6618
mp 6486 6613 6619
mp 6476 6478 6620
mp 298 2140 6621
mp 527 2140 6609
imp 1777 446
imp 398 6624
all 6625
imp 6626 89
imp 6566 6627
imp 6628 89
imp 6629 89
imp 1999 6630
mp 6629 2140 2140
intro 6632
intro 6633
mp 6631 2140 6634
intro 6635
dne 6636
mp 6626 2140 2140
intro 6638
intro 6639
mp 6628 6637 6640
intro 6641
dne 6642
spec 6625 1 6643
+ 394 69
= 6645 6469
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
spec 1583 127 6477
= 6645 6487
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
+ 542 163
= 6661 6496
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
= 6661 6505
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6512 6675
imp 6668 6676
+ 549 761
= 6678 1630
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
= 6678 1621
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 1628 6692
imp 6685 6693
all 6694
spec 1616 127 6540
spec 6695 17 6696
spec 6677 0 6697
+ 394 70
= 6479 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
spec 6559 127 6561
= 5890 6583
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 6512
imp 3031 6715
= 268 549
imp 6717 89
all 6718
imp 6719 89
+ 127 5910
+ 17 4228
= 6721 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 6729 1628
imp 6720 6730
all 6731
spec 1649 142 6594
spec 6732 17 6733
spec 6716 127 6734
mp 398 6735 2140
+ 142 4069
= 6567 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
+ 542 5889
= 6745 6583
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
+ 17 5889
+ 542 4095
= 6753 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6752 6761
+ 17 5910
= 6763 5912
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6729 6770
all 6771
spec 1640 142 2140
spec 6772 127 6773
spec 6762 17 6774
mp 6744 6775 2140
mp 5886 6736 6776
mp 6706 6707 6777
mp 6660 6698 6778
mp 446 6615 2140
mp 6486 6779 6780
mp 6652 6653 6781
mp 527 6644 6782
mp 398 6783 2140
intro 6784
intro 6785
gen 6786
mp 1665 6623 6787
intro 6788
mp 1668 6622 6789
intro 6790
intro 6791
intro 6792
gen 6793
gen 6794
gen 6795
gen 6796
mp 1677 6467 6797
intro 6798
+ 0 1620
= 1619 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
+ 17 6006
= 6808 1575
imp 6809 89
all 6810
imp 6811 89
spec 6805 0 2140
+ 5 5999
= 6814 6469
spec 6810 1 2140
= 6808 1
= 163 1
+ 0 163
= 1 6819
= 6819 1
+ 0 4767
spec 3 4767 2140
= 6819 2
refl 6469
law 6825
subst 6824 70 4767 4962 6826
subst 6821 6822 4767 6823 6827
subst 6820 6469 4767 6828 6826
subst 6818 4767 6469 6829 4962
subst 4961 70 5 2140 4964
subst 768 70 6469 6830 6831
+ 5 0
add0 5
law 6834
= 6808 25
refl 6814
law 6837
subst 6836 5999 0 6014 6838
subst 6817 6833 5 6835 6839
subst 6817 5 6469 6832 6840
mp 6815 6816 6841
intro 6842
mp 6812 6813 6843
intro 6844
mp 6807 2140 6845
intro 6846
gen 6847
mp 943 2140 6848
intro 6849
dne 6850
intro 6851
gen 6852
gen 6853
mp 1654 6799 6854
intro 6855
+ 127 4069
= 5878 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
+ 142 4095
= 5890 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
+ 542 5910
+ 394 4228
= 6873 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
* 549 378
+ 394 6882
= 6883 6865
imp 6884 89
all 6885
imp 6886 89
spec 6879 69 2140
* 542 69
+ 142 6889
* 542 70
+ 127 6891
= 6890 6892
spec 6885 70 2140
= 6883 1
* 5179 5
+ 142 6896
* 549 127
* 6898 17
+ 394 6899
= 6900 1
+ 394 5179
= 6902 1
= 5878 1
+ 127 5180
* 6898 5
+ 142 6906
= 6907 1
* 17 542
* 1 6909
+ 6910 127
* 549 163
+ 142 6912
= 1 6913
= 6913 1
+ 127 6910
+ 1 142
= 143 6917
spec 15 127 2140
spec 6918 6910 6919
= 6913 143
= 6912 1
* 542 4767
* 549 3652
= 6924 1
* 1 5179
* 5 6898
= 6927 59
* 1 549
= 4095 6929
spec 66 542 2140
spec 6930 17 6931
refl 6926
law 6933
subst 6928 5179 6909 6932 6934
* 1 542
* 6936 17
* 5 549
* 6938 1
* 5 4095
= 6939 6940
spec 85 542 5456
spec 6941 17 6942
* 4069 17
* 5889 127
= 6945 3105
spec 6930 1 6931
refl 6944
law 6948
subst 6946 4069 6936 6947 6949
= 1 6945
* 5889 1
* 549 59
= 6952 6953
* 5910 1
* 720 59
= 6955 6956
all 6957
spec 86 542 2140
spec 6958 1 6959
spec 6954 17 6960
subst 6951 6944 6923 6961 6949
subst 6925 6944 6937 6950 6962
subst 6925 6937 6926 6943 6963
subst 6925 6926 6910 6935 6964
= 6912 4095
refl 6891
law 6967
subst 6966 70 4767 4962 6968
subst 6922 6923 6910 6965 6969
refl 6892
law 6971
subst 6921 6891 6910 6970 6972
subst 6915 6916 6911 6920 6973
subst 6914 6892 6911 6974 6972
= 6907 143
= 6906 1
* 6909 1
* 127 549
* 6979 5
= 6980 1
* 17 6936
* 127 6938
= 6983 1
* 4767 542
spec 5485 542 5486
* 70 542
* 163 549
= 6988 6929
refl 6987
law 6990
subst 6989 70 4767 4962 6991
= 1 6988
spec 5357 542 5496
subst 6993 6987 6982 6994 6991
subst 6984 6987 6985 6992 6995
subst 6984 6985 6910 6986 6996
* 17 4069
* 127 5889
= 6999 268
refl 6998
law 7001
subst 7000 4069 6936 6947 7002
* 6979 1
* 127 4095
= 7004 7005
spec 5494 542 5495
spec 7006 1 7007
subst 6981 6998 6982 7003 7008
subst 6981 6982 6910 6997 7009
= 6906 64
refl 5180
law 7012
subst 7011 5179 6909 6932 7013
subst 6977 6978 6910 7010 7014
refl 6905
law 7016
subst 6976 5180 6910 7015 7017
subst 6908 6916 6911 6920 7018
subst 6908 6911 6892 6975 7019
+ 142 64
= 5878 7021
= 1 6898
refl 5179
law 7024
subst 7023 5179 394 2140 7025
refl 1589
law 7027
subst 7022 394 5179 7026 7028
subst 6904 6905 6892 7020 7029
subst 6903 1589 6892 7030 2140
+ 394 4767
= 6900 7032
refl 6897
law 7034
subst 7033 5179 394 2140 7035
subst 6901 1587 6892 7031 7036
* 5 6909
+ 7038 142
= 1 6900
+ 142 7038
+ 1 394
= 2529 7042
spec 15 142 2140
spec 7043 7038 7044
= 6900 2529
= 6899 1
* 6909 5
* 6979 17
= 7049 1
* 5 542
* 17 7051
* 17 549
* 127 7053
= 7054 1
* 1069 542
= 5478 5501
spec 5358 17 5359
spec 7057 542 7058
* 69 542
* 378 549
= 7061 6929
refl 7060
law 7063
subst 7062 69 1069 3108 7064
= 1 7061
= 1751 5434
spec 5494 5 5495
spec 7067 542 7068
subst 7066 7060 7052 7069 7064
subst 7055 7060 7056 7065 7070
subst 7055 7056 7038 7059 7071
* 17 5181
* 549 17
* 127 7074
= 7075 268
spec 6930 5 6931
refl 7073
law 7078
subst 7076 5181 7051 7077 7079
spec 7006 5 7007
subst 7050 7073 7052 7080 7081
subst 7050 7052 7038 7072 7082
= 6899 4767
refl 6896
law 7085
subst 7084 5179 6909 6932 7086
subst 7047 7048 7038 7083 7087
subst 7046 6896 7038 7088 7035
subst 6901 7041 7039 7045 7089
subst 7040 6897 7039 7090 7035
= 6883 2529
= 6882 1
* 542 1069
* 549 929
= 7095 1
* 5 5179
* 17 6898
= 7098 70
refl 7097
law 7100
subst 7099 5179 6909 6932 7101
* 7051 17
* 7053 1
* 17 4095
= 7104 7105
spec 5358 542 5359
spec 7106 17 7107
* 5181 17
* 7074 127
= 7110 3105
refl 7109
law 7112
subst 7111 5181 7051 7077 7113
= 1 7110
* 7074 1
* 549 70
= 7116 7117
spec 6958 5 6959
spec 7118 17 7119
subst 7115 7109 7094 7120 7113
subst 7096 7109 7103 7114 7121
subst 7096 7103 7097 7108 7122
subst 7096 7097 7038 7102 7123
= 6882 4095
refl 6889
law 7126
subst 7125 69 1069 3108 7127
subst 7093 7094 7038 7124 7128
refl 6890
law 7130
subst 7092 6889 7038 7129 7131
subst 6895 7041 7039 7045 7132
subst 6895 7039 6897 7091 7133
subst 6895 6897 6892 7037 7134
mp 6893 6894 7135
intro 7136
mp 6887 6888 7137
intro 7138
mp 6881 2140 7139
intro 7140
gen 7141
mp 1592 2140 7142
intro 7143
dne 7144
mp 6872 2140 7145
intro 7146
gen 7147
mp 1595 2140 7148
intro 7149
dne 7150
mp 6864 2140 7151
intro 7152
gen 7153
mp 1644 2140 7154
intro 7155
dne 7156
intro 7157
intro 7158
gen 7159
gen 7160
gen 7161
gen 7162
mp 1651 6856 7163
intro 7164
spec 5884 1 2140
= 1621 1619
spec 5872 5 2140
+ 142 3519
= 1 7169
refl 1619
law 7171
subst 7170 1619 1621 2140 7172
mp 7167 7168 7173
intro 7174
mp 5874 7166 7175
intro 7176
mp 5886 2140 7177
intro 7178
gen 7179
mp 1624 2140 7180
intro 7181
dne 7182
mp 5877 2140 7183
intro 7184
gen 7185
mp 1627 2140 7186
intro 7187
dne 7188
intro 7189
gen 7190
gen 7191
gen 7192
mp 1641 7165 7193
intro 7194
= 6567 6857
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
= 6745 6865
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
+ 549 5910
= 7210 6874
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
* 896 5
+ 720 7218
* 896 1
+ 542 7220
= 7219 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
* 720 148
+ 549 7229
= 7230 6874
imp 7231 89
all 7232
imp 7233 89
spec 7226 150 2140
* 549 150
+ 542 7236
* 549 25
+ 142 7238
= 7237 7239
spec 7232 25 2140
= 7230 1
+ 542 6898
+ 7243 5889
* 720 142
+ 549 7245
* 720 17
+ 7246 7247
= 7248 1
+ 394 7074
+ 7250 5889
+ 542 6248
+ 7252 7247
= 7253 1
+ 5890 7074
+ 542 7247
+ 7256 6248
= 7257 1
+ 6865 7074
+ 394 5910
+ 7260 6248
= 7261 1
+ 7053 142
+ 6929 7263
* 720 150
+ 394 7265
= 1 7266
= 7266 1
+ 6929 7053
+ 142 7269
* 5 720
* 127 720
+ 7271 7272
+ 394 7273
= 7274 1
+ 142 7053
+ 6929 7276
+ 394 7272
+ 7271 7278
+ 7271 1
= 7279 7280
spec 7043 7053 7044
refl 7277
law 7283
subst 7281 7276 7263 7282 7284
+ 394 7280
+ 7271 2529
= 7286 7287
+ 542 8
+ 5 4142
= 7289 7290
all 7291
spec 34 142 2140
spec 7292 6929 7293
spec 7288 7053 7294
subst 7275 7277 7264 7285 7295
= 7266 2529
= 7265 1
* 549 42
+ 5 127
* 720 7300
= 7301 1
+ 4095 7074
+ 5910 6248
= 7304 1
+ 6929 7074
+ 7271 6248
= 7307 7280
* 1 720
= 4228 7309
spec 66 549 2140
spec 7310 17 7311
refl 7306
law 7313
subst 7308 7074 7053 7312 7314
+ 1 6248
= 7304 7316
spec 7310 1 7311
refl 7303
law 7319
subst 7317 4095 6929 7318 7320
subst 7305 7306 7269 7315 7321
* 720 8
+ 5910 4228
= 7323 7324
* 896 8
+ 7218 7220
= 7326 7327
all 7328
spec 74 549 2140
spec 7329 1 7330
spec 7325 17 7331
subst 7302 7303 7269 7322 7332
= 7265 4228
spec 3299 1 3300
refl 7238
law 7336
subst 7334 25 42 7335 7337
subst 7298 7299 7269 7333 7338
refl 7239
law 7340
subst 7297 7238 7269 7339 7341
subst 7268 7270 7264 7296 7342
subst 7267 7239 7264 7343 7341
+ 6929 142
+ 7345 7053
+ 7271 394
+ 7347 7272
= 7348 1
+ 7347 1
= 7350 7287
* 17 896
+ 7352 5
+ 7353 1
+ 7352 8
= 7354 7355
all 7356
spec 23 6929 2140
spec 7357 142 7358
spec 7351 7053 7359
subst 7349 7277 7264 7285 7360
+ 7345 7074
+ 7347 6248
= 7363 7350
refl 7362
law 7365
subst 7364 7074 7053 7312 7366
= 7261 7316
= 7260 1
+ 142 6929
spec 7043 6929 7044
= 7260 2529
refl 6865
law 7373
subst 7372 4095 6929 7318 7374
subst 7369 7370 7345 7371 7375
refl 7259
law 7377
subst 7368 6865 7345 7376 7378
subst 7262 7362 7346 7367 7379
subst 7262 7346 7264 7361 7380
subst 7262 7264 7239 7344 7381
= 7257 7316
refl 7255
law 7384
subst 7383 5890 6865 2140 7385
subst 7258 7259 7239 7382 7386
+ 7053 394
+ 6938 7388
= 1 7257
+ 6938 394
+ 7391 7053
* 17 720
+ 7393 542
+ 7394 7272
= 7395 1
+ 394 7053
+ 6938 7397
+ 542 7272
+ 7393 7399
+ 7393 1
= 7400 7401
+ 1 542
= 4142 7403
spec 15 394 2140
spec 7404 7053 7405
refl 7398
law 7407
subst 7402 7397 7388 7406 7408
+ 7394 1
+ 7393 4142
= 7410 7411
* 127 896
+ 7413 5
+ 7414 1
+ 7413 8
= 7415 7416
all 7417
spec 23 6938 2140
spec 7418 394 7419
spec 7412 7053 7420
subst 7396 7398 7389 7409 7421
+ 7391 7074
+ 7394 6248
= 7424 7410
refl 7423
law 7426
subst 7425 7074 7053 7312 7427
= 7256 1
+ 394 6938
spec 7404 6938 7405
= 7256 4142
spec 7310 5 7311
refl 5890
law 7434
subst 7432 5889 6938 7433 7435
subst 7429 7430 7391 7431 7436
subst 7383 5890 7391 7437 7385
subst 7258 7423 7392 7428 7438
subst 7258 7392 7389 7422 7439
subst 7390 7255 7389 7440 7385
+ 7388 6938
+ 7272 542
+ 7443 7393
= 7444 1
+ 7053 7391
+ 7272 7401
+ 7272 1
+ 7393 7448
= 7447 7449
* 142 896
+ 7451 8
+ 7451 1
+ 5 7453
= 7452 7454
all 7455
spec 34 7053 2140
spec 7456 6938 7457
spec 7450 394 7458
+ 7053 7430
+ 542 7393
+ 7272 7461
= 7462 7448
refl 7460
law 7464
subst 7463 7430 7391 7431 7465
+ 7443 1
+ 7272 4142
= 7467 7468
+ 7451 5
+ 7470 1
= 7471 7452
all 7472
spec 23 7053 2140
spec 7473 394 7474
spec 7469 6938 7475
subst 7445 7460 7446 7466 7476
subst 7445 7446 7389 7459 7477
+ 7388 5889
+ 7443 7247
= 7480 7467
refl 7479
law 7482
subst 7481 5889 6938 7433 7483
+ 1 7247
= 7253 7485
= 7252 1
= 7252 4142
refl 7250
law 7489
subst 7488 7074 7053 7312 7490
subst 7487 7397 7388 7406 7491
refl 7251
law 7493
subst 7486 7250 7388 7492 7494
subst 7254 7479 7442 7484 7495
subst 7254 7442 7389 7478 7496
subst 7254 7389 7255 7441 7497
subst 7254 7255 7239 7387 7498
= 7248 7485
refl 7244
law 7501
subst 7500 7243 7250 2140 7502
subst 7249 7251 7239 7499 7503
+ 6979 542
+ 6938 7505
= 1 7248
+ 7505 6938
* 142 720
+ 7509 549
+ 7510 7393
= 7511 1
+ 6938 542
+ 6979 7513
+ 7509 7401
+ 7509 1
+ 7393 7516
= 7515 7517
* 394 896
+ 7519 8
+ 7519 1
+ 5 7521
= 7520 7522
all 7523
spec 34 6979 2140
spec 7524 6938 7525
spec 7518 542 7526
+ 542 6938
+ 6979 7528
+ 549 7393
+ 7509 7530
= 7531 7516
+ 549 1
+ 1 549
= 7533 7534
spec 15 542 2140
spec 7535 6938 7536
refl 7529
law 7538
subst 7532 7528 7513 7537 7539
+ 7510 1
+ 7509 7533
= 7541 7542
+ 7519 5
+ 7544 1
= 7545 7520
all 7546
spec 23 6979 2140
spec 7547 542 7548
spec 7543 6938 7549
subst 7512 7529 7514 7540 7550
subst 7512 7514 7506 7527 7551
+ 7505 5889
+ 7510 7247
= 7554 7541
refl 7553
law 7556
subst 7555 5889 6938 7433 7557
= 7246 1
+ 542 6979
spec 7535 6979 7536
= 7246 7533
spec 7310 127 7311
refl 7243
law 7564
subst 7562 6898 6979 7563 7565
subst 7559 7560 7505 7561 7566
subst 7500 7243 7505 7567 7502
subst 7249 7553 7508 7558 7568
subst 7249 7508 7506 7552 7569
subst 7507 7244 7506 7570 7502
+ 6938 6979
+ 542 7572
+ 7393 7509
+ 549 7574
= 7575 1
+ 6938 7560
+ 549 7509
+ 7393 7578
= 7579 7401
refl 7577
law 7581
subst 7580 7560 7505 7561 7582
+ 549 7401
+ 7393 7533
= 7584 7585
+ 720 8
+ 720 1
+ 5 7588
= 7587 7589
all 7590
spec 34 542 2140
spec 7591 6938 7592
spec 7586 6979 7593
subst 7576 7577 7506 7583 7594
= 7230 7533
= 7229 1
* 549 7300
+ 17 142
* 720 7599
= 7600 1
+ 5889 6898
+ 7247 7245
= 7603 1
+ 6938 6898
+ 7393 7245
= 7606 7401
refl 7605
law 7608
subst 7607 6898 6979 7563 7609
+ 1 7245
= 7603 7611
refl 7602
law 7613
subst 7612 5889 6938 7433 7614
subst 7604 7605 7572 7610 7615
* 720 25
+ 7247 4228
= 7617 7618
spec 7329 5 7330
spec 7619 127 7620
subst 7601 7602 7572 7616 7621
= 7229 4228
spec 6918 5 6919
refl 7236
law 7625
subst 7623 150 7300 7624 7626
subst 7597 7598 7572 7622 7627
refl 7237
law 7629
subst 7596 7236 7572 7628 7630
subst 7242 7573 7506 7595 7631
subst 7242 7506 7244 7571 7632
subst 7242 7244 7239 7504 7633
mp 7240 7241 7634
intro 7635
mp 7234 7235 7636
intro 7637
mp 7228 2140 7638
intro 7639
gen 7640
mp 6868 2140 7641
intro 7642
dne 7643
mp 7217 2140 7644
intro 7645
gen 7646
mp 6871 2140 7647
intro 7648
dne 7649
mp 7209 2140 7650
intro 7651
gen 7652
mp 1592 2140 7653
intro 7654
dne 7655
mp 7202 2140 7656
intro 7657
gen 7658
mp 1595 2140 7659
intro 7660
dne 7661
intro 7662
intro 7663
gen 7664
gen 7665
gen 7666
gen 7667
mp 1618 7195 7668
intro 7669
+ 127 161
= 1620 7671
imp 7672 89
all 7673
imp 7674 89
= 1620 161
imp 7676 89
all 7677
imp 7678 89
+ 142 5
= 1588 7680
imp 7681 89
all 7682
imp 7683 89
= 1588 142
imp 7685 89
all 7686
imp 7687 89
imp 7684 7688
imp 5116 7689
= 4069 18
imp 7691 89
all 7692
imp 7693 89
imp 7694 4082
imp 4073 7695
all 7696
spec 1572 127 2140
spec 7697 17 7698
spec 7690 163 7699
= 163 163
spec 7677 5 2140
refl 163
law 7703
mp 7701 7702 7704
intro 7705
mp 7679 7700 7706
= 268 1574
spec 7673 1 2140
= 761 1
= 1 7671
refl 1574
law 7712
subst 7711 1574 1575 2140 7713
+ 0 761
= 1 7715
= 7715 1
+ 0 3105
spec 3 3105 2140
= 7715 2
refl 1575
law 7721
subst 7720 268 3105 5462 7722
subst 7717 7718 3105 7719 7723
subst 7716 1575 3105 7724 7722
subst 7710 3105 1575 7725 5462
subst 7710 1575 1574 7714 7726
mp 7708 7709 7727
intro 7728
mp 7675 7707 7729
mp 1645 2140 7730
intro 7731
gen 7732
mp 1578 2140 7733
intro 7734
dne 7735
mp 272 2140 7736
intro 7737
gen 7738
mp 1581 2140 7739
intro 7740
dne 7741
intro 7742
gen 7743
gen 7744
mp 1585 7670 7745
intro 7746
+ 5 17
= 268 7748
imp 7749 89
all 7750
imp 7751 89
= 1620 18
imp 7753 89
all 7754
imp 7755 89
imp 7756 3058
imp 3084 7757
= 1588 18
imp 7759 89
all 7760
imp 7761 89
imp 7762 5116
imp 4780 7763
all 7764
spec 1567 17 2140
spec 7765 1 7766
spec 7758 5 7767
mp 1154 7768 2140
spec 6065 1 6066
subst 3058 8 13 7770 2140
mp 7752 7769 7771
intro 7772
intro 7773
gen 7774
gen 7775
gen 7776
mp 1573 7747 7777
intro 7778
+ 127 17
= 1620 7780
imp 7781 89
all 7782
= 1588 127
imp 7784 89
all 7785
imp 7786 89
+ 142 127
+ 7788 1
= 7789 142
imp 7790 89
all 7791
imp 7792 89
spec 102 142 2140
subst 4073 0 17 3633 7794
intro 7795
= 128 0
imp 7797 89
all 7798
imp 7799 89
spec 1480 17 2140
+ 127 142
+ 7802 1
+ 0 142
= 7803 7804
imp 7805 89
all 7806
imp 7807 89
+ 7680 1
+ 0 5
= 7809 7810
imp 7811 89
all 7812
imp 7813 89
= 143 0
imp 7815 89
all 7816
imp 7817 89
imp 7814 7818
+ 505 1
= 7820 18
imp 7821 89
all 7822
imp 7823 89
imp 7824 2533
all 7825
spec 181 17 2140
spec 7826 0 7827
spec 7819 127 7828
= 7789 7804
imp 7830 89
all 7831
imp 7832 89
= 7803 7788
imp 7834 89
all 7835
imp 7836 89
+ 142 394
+ 7838 1
+ 394 142
= 7839 7840
imp 7841 89
all 7842
imp 7843 89
+ 7840 1
= 7845 5
imp 7846 89
all 7847
imp 7848 89
= 7839 5
imp 7850 89
all 7851
imp 7852 89
imp 7849 7853
imp 7844 7854
+ 0 127
+ 394 542
+ 7857 1
= 7858 17
imp 7859 89
all 7860
imp 7861 89
= 7858 5
imp 7863 89
all 7864
imp 7865 89
imp 123 7866
imp 7862 7867
all 7868
+ 17 127
spec 140 7870 2140
spec 7869 7780 7871
spec 7855 7856 7872
= 7870 7780
= 7802 1
imp 7875 7853
spec 125 7870 2140
spec 7876 7780 7877
= 1 7788
spec 6918 17 6919
refl 7780
law 7881
subst 7879 7780 7870 7880 7882
mp 7874 7878 7883
mp 7837 7873 7884
= 143 7804
imp 7886 89
all 7887
imp 7888 89
= 7845 394
imp 7890 89
all 7891
imp 7892 89
imp 2537 7849
imp 7893 7894
+ 542 394
+ 7896 1
= 7897 17
imp 7898 89
all 7899
imp 7900 89
= 7897 5
imp 7902 89
all 7903
imp 7904 89
imp 123 7905
imp 7901 7906
all 7907
spec 140 7780 2140
spec 7908 127 7909
spec 7895 7856 7910
mp 7793 7911 2140
= 127 7856
imp 2750 2537
spec 125 127 2140
spec 7914 7856 7915
= 1 7804
spec 3 127 2140
refl 7856
law 7919
subst 7917 7856 127 7918 7920
mp 7913 7916 7921
mp 7889 7912 7922
mp 7833 7885 7923
mp 7808 7829 7924
mp 7800 7801 7925
mp 780 7796 7926
intro 7927
= 6191 142
imp 7929 89
all 7930
imp 7931 89
= 7789 1586
imp 7933 89
all 7934
imp 7935 89
= 7845 5179
imp 7937 89
all 7938
imp 7939 89
+ 5179 1
= 7941 5
imp 7942 89
all 7943
imp 7944 89
imp 7945 7849
imp 7940 7946
spec 7908 1620 7909
spec 7947 127 7948
= 7780 1620
= 7788 1
imp 7951 7849
spec 125 7780 2140
spec 7952 1620 7953
= 1 1586
refl 1620
law 7956
subst 7955 1620 7780 2140 7957
mp 7950 7954 7958
mp 7936 7949 7959
= 3520 142
imp 7961 89
all 7962
imp 7963 89
= 6191 3519
imp 7965 89
all 7966
imp 7967 89
* 542 127
= 7941 7969
imp 7970 89
all 7971
imp 7972 89
+ 7969 1
= 7974 5
imp 7975 89
all 7976
imp 7977 89
imp 7978 7945
imp 7973 7979
+ 6898 1
= 7981 17
imp 7982 89
all 7983
imp 7984 89
= 7981 5
imp 7986 89
all 7987
imp 7988 89
imp 123 7989
imp 7985 7990
all 7991
spec 140 1620 2140
spec 7992 761 7993
spec 7980 127 7994
= 2529 394
imp 7996 89
all 7997
imp 7998 89
= 4142 542
imp 8000 89
all 8001
imp 8002 89
= 7941 5181
imp 8004 89
all 8005
imp 8006 89
imp 123 8007
imp 8003 8008
= 7533 549
imp 8010 89
all 8011
imp 8012 89
+ 7074 1
= 8014 5889
imp 8015 89
all 8016
imp 8017 89
imp 123 8018
imp 8013 8019
all 8020
= 7588 127
imp 8022 89
all 8023
imp 8024 89
+ 7247 1
= 8026 163
imp 8027 89
all 8028
imp 8029 89
imp 123 8030
imp 8025 8031
all 8032
all 8033
spec 172 142 2140
spec 8034 142 8035
spec 8021 1 8036
spec 8009 5 8037
spec 107 142 2140
mp 7999 8038 8039
imp 302 294
spec 221 5 2140
spec 8041 1 8042
mp 215 8043 2140
mp 219 8040 8044
mp 7968 7995 8045
= 761 127
= 3519 1
imp 8048 7978
spec 125 761 2140
spec 8049 127 8050
mp 8047 8051 2140
mp 7964 8046 8052
mp 7932 7960 8053
mp 7793 7928 8054
mp 7787 2140 8055
intro 8056
= 4069 142
imp 8058 89
all 8059
imp 8060 89
spec 8059 1 2140
= 5870 7788
+ 1 5181
= 8064 6917
= 5181 142
imp 8065 8066
+ 1 7074
= 8068 13
= 7074 5
imp 8069 8070
all 8071
spec 46 1588 2140
spec 8072 127 8073
spec 8067 142 8074
= 6567 1
+ 3519 1588
+ 7969 5181
= 8078 1
* 394 25
* 542 150
= 8081 1
= 8081 4069
refl 8080
law 8084
subst 8083 25 5 2140 8085
subst 8082 1586 7788 2140 8086
= 1 8081
* 542 128
+ 7969 4069
= 8089 8090
* 549 8
+ 5889 4095
= 8092 8093
all 8094
spec 74 394 2140
spec 8095 17 8096
spec 8091 1 8097
subst 8088 8080 8077 8098 8085
subst 8079 8080 7788 8087 8099
= 6567 8064
= 1 7969
refl 3519
law 8103
subst 8102 3519 142 2140 8104
refl 5870
law 8106
subst 8101 142 3519 8105 8107
subst 8076 8077 7788 8100 8108
mp 8063 8075 8109
mp 7784 8062 8110
intro 8111
mp 8061 2140 8112
intro 8113
gen 8114
mp 122 2140 8115
intro 8116
dne 8117
mp 7787 2140 8118
intro 8119
mp 215 8057 8120
intro 8121
dne 8122
mp 7787 2140 8123
intro 8124
gen 8125
mp 7783 2140 8126
intro 8127
dne 8128
mp 3084 2140 8129
intro 8130
gen 8131
mp 271 2140 8132
intro 8133
dne 8134
intro 8135
intro 8136
gen 8137
gen 8138
gen 8139
mp 1568 7779 8140
intro 8141
mp 1543 2140 2140
intro 8143
intro 8144
mp 1545 2140 8145
intro 8146
dne 8147
mp 298 2140 2140
intro 8149
intro 8150
mp 1542 8148 8151
intro 8152
dne 8153
mp 298 2140 8154
mp 1545 2140 3125
intro 8156
dne 8157
mp 446 2140 8158
imp 527 446
imp 398 8160
all 8161
imp 8162 89
imp 1979 8163
imp 8164 89
imp 8165 89
imp 1999 8166
mp 8165 2140 2140
intro 8168
intro 8169
mp 8167 2140 8170
intro 8171
dne 8172
mp 8162 2140 2140
intro 8174
intro 8175
mp 8164 8173 8176
intro 8177
dne 8178
spec 8161 1 8179
mp 527 8180 2140
mp 446 8181 2140
intro 8182
intro 8183
gen 8184
mp 1549 8159 8185
intro 8186
mp 1552 8155 8187
intro 8188
intro 8189
gen 8190
gen 8191
gen 8192
mp 1559 8142 8193
intro 8194
imp 3467 89
imp 3514 89
all 8197
imp 8198 89
spec 8197 1 2140
imp 791 3514
imp 766 3545
all 8202
imp 6100 3572
all 8204
all 8205
spec 1518 127 2140
spec 8206 17 8207
spec 8203 5 8208
spec 8201 1 8209
mp 822 8210 2140
mp 1514 8200 8211
intro 8212
mp 8199 2140 8213
intro 8214
gen 8215
mp 1493 2140 8216
intro 8217
dne 8218
mp 8196 2140 8219
intro 8220
gen 8221
mp 1496 6390 8222
intro 8223
dne 8224
mp 1535 2140 8225
intro 8226
= 5 5
imp 206 8228
+ 59 17
= 8230 17
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 201 8235
imp 8236 89
imp 259 8237
imp 8238 89
imp 8229 8239
imp 8240 89
spec 1533 5 2140
intro 4695
mp 8229 2140 8243
mp 8238 8244 6454
intro 8245
mp 8241 8242 8246
intro 8247
mp 1535 2140 8248
intro 8249
mp 207 8227 8250
intro 8251
dne 8252
gen 8253
gen 8254
mp 1537 8195 8255
intro 8256
= 246 183
imp 8258 89
all 8259
imp 8260 89
imp 201 259
imp 8261 8262
spec 3400 208 3401
spec 8263 17 8264
imp 112 250
spec 190 0 2140
spec 8266 1 8267
mp 112 8268 6384
mp 250 8265 8269
mp 821 2140 5676
intro 8271
dne 8272
mp 453 8270 8273
mp 523 3631 8274
mp 3626 8275 3633
intro 8276
dne 8277
intro 8278
mp 1502 2140 8279
mp 453 2140 8273
spec 1505 5 2140
mp 821 2140 6115
intro 8283
dne 8284
mp 819 8282 8285
intro 8286
mp 1507 8281 8287
intro 8288
intro 8289
mp 1511 8280 8290
intro 8291
intro 8292
gen 8293
gen 8294
gen 8295
gen 8296
mp 1519 8257 8297
intro 8298
spec 367 1 2140
mp 259 8300 2140
imp 807 89
all 8302
imp 8303 89
imp 3441 89
all 8305
imp 8306 89
subst 1399 5 208 2140 4695
= 7 183
imp 8309 89
all 8310
imp 8311 89
* 183 1
+ 8313 5
= 8314 142
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
imp 8312 8319
imp 8320 89
imp 8321 89
all 8322
spec 330 1 2140
spec 329 17 8324
* 313 5
+ 8326 1
= 8327 394
imp 8328 89
imp 3973 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
+ 598 1
= 8338 542
imp 8339 89
imp 4047 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
spec 8346 1 2140
imp 616 8316
imp 8350 89
spec 8332 5 2140
mp 616 2140 2140
mp 8315 8353 2140
intro 8354
mp 8351 8352 8355
intro 8356
mp 8334 8349 8357
intro 8358
mp 8348 2140 8359
intro 8360
gen 8361
mp 8317 2140 8362
intro 8363
dne 8364
intro 8365
mp 8318 2140 2140
intro 8367
intro 8368
mp 8320 2140 8369
intro 8370
dne 8371
mp 8318 8366 8372
intro 8373
mp 8312 2140 2140
intro 8375
intro 8376
mp 8320 2140 8377
intro 8378
dne 8379
mp 8312 8374 8380
intro 8381
mp 8321 8382 2140
mp 8337 2140 8383
intro 8384
gen 8385
mp 8323 8325 8386
intro 8387
dne 8388
subst 8307 208 5 8308 8389
mp 8304 2140 8390
intro 8391
gen 8392
mp 211 8301 8393
intro 8394
dne 8395
intro 8396
gen 8397
gen 8398
mp 1500 8299 8399
intro 8400
mp 102 2140 5291
spec 92 1 2140
mp 92 2140 8403
intro 2140
intro 8405
gen 8406
mp 1484 8404 8407
intro 8408
mp 1487 8402 8409
intro 8410
gen 8411
mp 1491 8401 8412
intro 8413
spec 229 1 2140
spec 228 0 8415
mp 1479 8416 2140
mp 112 8417 6384
intro 8418
gen 8419
mp 1481 8414 8420
intro 8421
spec 4687 1 4688
mp 1210 2140 3141
intro 8424
dne 8425
mp 1120 8423 8426
subst 1205 1 51 2140 3239
mp 4685 8427 8428
intro 8429
spec 1472 1 2140
mp 1471 8431 2140
mp 1203 8430 8432
intro 8433
intro 8434
gen 8435
mp 1476 8422 8436
intro 8437
spec 1466 1 2140
spec 1465 51 8439
mp 1471 8440 2140
mp 97 8441 4992
intro 8442
gen 8443
mp 1473 8438 8444
intro 8445
imp 294 768
imp 136 8447
spec 229 5 2140
spec 8448 1 8449
imp 207 136
imp 1154 8451
spec 1347 5 2140
spec 8452 1 8453
mp 944 8454 2140
mp 207 8455 2140
mp 123 8450 8456
spec 1347 1 2140
spec 1346 5 8458
mp 298 8459 2140
mp 1340 8460 2140
mp 219 8457 8461
mp 119 2140 8462
intro 8463
subst 119 0 5 5285 2140
intro 8465
= 48 17
imp 8467 89
all 8468
imp 8469 89
spec 1338 5 2140
subst 446 1 0 2140 2140
mp 8470 8471 8472
mp 781 8466 8473
subst 1205 1 5 8474 3239
mp 119 2140 8475
intro 8476
mp 207 8464 8477
intro 8478
dne 8479
mp 119 2140 8480
intro 8481
subst 768 0 1 6450 2140
intro 8483
spec 1338 1 2140
subst 298 5 0 2140 2140
mp 1337 8485 8486
mp 206 8484 8487
mp 119 2140 8488
intro 8489
mp 1340 8482 8490
intro 8491
dne 8492
intro 8493
intro 8494
gen 8495
gen 8496
mp 1467 8446 8497
intro 8498
spec 1453 1 2140
mp 1450 2140 2140
intro 8501
intro 8502
mp 1452 8500 8503
intro 8504
dne 8505
imp 1154 944
imp 1979 8507
spec 1157 5 3061
spec 8508 17 8509
mp 298 8510 2140
mp 1979 8511 2140
mp 446 3195 8512
intro 8513
intro 8514
intro 8515
gen 8516
mp 1445 3139 8517
intro 8518
mp 1448 8506 8519
intro 8520
mp 1417 2140 2140
intro 8522
intro 8523
mp 1456 2140 8524
intro 8525
dne 8526
mp 1417 8521 8527
intro 8528
mp 1456 2140 8151
intro 8530
dne 8531
mp 298 8529 8532
intro 8533
mp 1457 2140 2140
intro 8535
intro 8536
mp 1459 2140 8537
intro 8538
dne 8539
mp 1457 8534 8540
intro 8541
mp 1459 2140 3141
intro 8543
dne 8544
mp 1120 8542 8545
intro 8546
mp 1460 8547 2140
intro 8548
gen 8549
gen 8550
mp 1463 8499 8551
intro 8552
mp 1120 2140 8426
spec 1225 1 2140
spec 1224 5 8555
mp 298 8556 2140
mp 1120 8557 2140
mp 409 8558 2140
mp 1405 8559 2140
intro 8560
intro 8561
intro 8562
gen 8563
mp 1445 8554 8564
intro 8565
intro 8566
mp 1449 2140 8567
spec 1359 1 2140
mp 1120 8569 2140
mp 1212 8570 2140
spec 1429 1 2140
mp 1120 8572 2140
mp 409 8573 2140
mp 298 8574 2140
intro 8575
mp 409 2140 2140
intro 8577
intro 8578
mp 1350 2140 8579
intro 8580
dne 8581
mp 409 8576 8582
intro 8583
mp 1350 2140 3141
intro 8585
dne 8586
mp 1120 8584 8587
intro 8588
mp 1351 2140 2140
intro 8590
intro 8591
mp 1353 2140 8592
intro 8593
dne 8594
mp 1351 8589 8595
intro 8596
mp 1353 2140 8151
intro 8598
dne 8599
mp 298 8597 8600
intro 8601
mp 1354 8602 2140
mp 89 2140 8603
intro 8604
gen 8605
mp 1356 8571 8606
intro 8607
dne 8608
intro 8609
dne 8610
intro 8611
mp 1445 2140 2140
intro 8613
intro 8614
mp 1447 2140 8615
intro 8616
dne 8617
mp 1445 8612 8618
intro 8619
mp 1447 2140 3141
intro 8621
dne 8622
mp 1120 8620 8623
intro 8624
mp 1448 8625 2140
intro 8626
mp 1450 8568 8627
intro 8628
gen 8629
mp 1454 8553 8630
intro 8631
mp 1427 2140 4702
spec 1224 17 8555
mp 446 8634 2140
mp 1120 8635 2140
mp 453 8636 2140
= 695 1361
imp 8638 89
all 8639
imp 8640 89
= 592 369
imp 8642 89
all 8643
imp 8644 89
imp 409 2000
imp 1120 8646
all 8647
imp 4738 89
imp 8648 8649
imp 8645 8650
imp 1120 8651
imp 3368 8652
spec 1422 17 2140
spec 8653 5 8654
mp 1861 8655 2140
mp 1221 8656 2140
mp 8641 8657 2140
mp 1983 8658 2140
mp 1867 8637 8659
intro 8660
intro 8661
intro 8662
gen 8663
mp 1430 8633 8664
intro 8665
mp 1433 3173 8666
intro 8667
intro 8668
intro 8669
intro 8670
intro 8671
gen 8672
gen 8673
mp 1442 8632 8674
intro 8675
spec 3411 1 3412
mp 3409 8677 3414
mp 1120 8678 2140
mp 259 8300 8679
imp 219 1980
imp 1120 8681
all 8682
= 592 1243
imp 8684 89
all 8685
imp 8686 89
imp 219 2000
imp 1120 8688
all 8689
imp 8690 8649
imp 8687 8691
imp 3368 8692
spec 1409 17 2140
spec 8693 1 8694
mp 1861 8695 2140
subst 8645 5 208 2140 2140
mp 1374 8696 8697
imp 786 2000
imp 1120 8699
spec 8700 1 2140
mp 1120 8701 2140
subst 1501 17 6 2140 2976
spec 190 1 2140
spec 189 5 8704
mp 219 8705 2140
subst 201 6 17 8703 8706
mp 453 8702 8707
intro 8708
intro 8709
gen 8710
mp 8683 8698 8711
mp 1867 2140 8712
intro 8713
gen 8714
mp 211 8680 8715
intro 8716
dne 8717
intro 8718
intro 8719
intro 8720
intro 8721
gen 8722
gen 8723
mp 1423 8676 8724
intro 8725
= 1249 142
imp 8727 89
all 8728
imp 8729 89
imp 8687 89
imp 8730 8731
imp 8732 89
imp 8733 123
all 8734
imp 8735 1170
imp 1120 8736
all 8737
imp 8738 89
imp 1221 8739
imp 8740 89
imp 1405 8741
imp 8741 1405
imp 8743 89
imp 8742 8744
spec 1394 5 2140
mp 8743 2140 2140
intro 8747
intro 8748
mp 8745 8746 8749
intro 8750
dne 8751
imp 294 1980
imp 1120 8753
spec 8754 1 2140
mp 1120 8755 2140
imp 4528 89
imp 8757 294
spec 1162 5 2140
spec 8758 1 8759
imp 8733 89
all 8761
spec 1289 17 2140
= 592 142
imp 8764 89
all 8765
imp 8766 89
spec 196 127 2140
* 313 313
+ 8769 1
= 8770 142
imp 8771 89
all 8772
imp 8773 89
= 592 8769
imp 8775 89
all 8776
imp 8777 89
* 591 591
= 2250 8779
imp 8780 89
all 8781
imp 8782 89
+ 8779 1
= 8784 5
imp 8785 89
all 8786
imp 8787 89
imp 8788 2449
imp 8783 8789
= 2289 17
imp 8791 89
all 8792
imp 8793 89
imp 123 2695
imp 8794 8795
all 8796
* 183 183
spec 140 313 2140
spec 8797 8798 8799
spec 8790 127 8800
mp 8778 8801 2140
= 8770 369
imp 8803 89
all 8804
imp 8805 89
= 8784 1361
imp 8807 89
all 8808
imp 8809 89
= 1362 5
imp 8811 89
all 8812
imp 8813 89
imp 8814 8788
imp 8810 8815
* 593 593
+ 8817 1
= 8818 17
imp 8819 89
all 8820
imp 8821 89
= 8818 5
imp 8823 89
all 8824
imp 8825 89
imp 123 8826
imp 8822 8827
all 8828
* 1 1
spec 140 8798 2140
spec 8829 8830 8831
spec 8816 127 8832
= 592 17
imp 8834 89
all 8835
imp 8836 89
= 8784 69
imp 8838 89
all 8839
imp 8840 89
imp 2439 8841
imp 8837 8842
= 2250 127
imp 8844 89
all 8845
imp 8846 89
* 593 17
+ 8848 1
= 8849 163
imp 8850 89
all 8851
imp 8852 89
imp 123 8853
imp 8847 8854
all 8855
= 2289 127
imp 8857 89
all 8858
imp 8859 89
* 2288 17
+ 8861 1
= 8862 163
imp 8863 89
all 8864
imp 8865 89
imp 123 8866
imp 8860 8867
all 8868
all 8869
spec 172 183 2140
spec 8870 1 8871
spec 8856 183 8872
spec 8843 1 8873
imp 136 2439
imp 1294 8875
spec 2452 5 2453
spec 8876 1 8877
mp 4524 8878 2140
= 1249 394
imp 8880 89
all 8881
imp 8882 89
= 2250 1243
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8883 8888
imp 8889 89
imp 8890 136
spec 8891 1 2140
mp 8733 8892 2140
mp 123 8879 8893
mp 4528 8874 8894
mp 4528 8895 8894
mp 8806 8833 8896
mp 8730 2140 2140
intro 8898
intro 8899
mp 8732 2140 8900
intro 8901
dne 8902
mp 8730 8897 8903
mp 8774 8802 8904
mp 8767 8768 8905
mp 89 2140 8906
intro 8907
gen 8908
mp 8762 8763 8909
intro 8910
dne 8911
intro 8912
mp 1160 8760 8913
mp 219 8756 8914
mp 446 8915 2140
intro 8916
intro 8917
intro 8918
gen 8919
mp 8738 3173 8920
intro 8921
mp 8741 8752 8922
intro 8923
intro 8924
intro 8925
gen 8926
gen 8927
mp 1410 8726 8928
intro 8929
imp 1377 89
all 8931
spec 1289 5 2140
imp 4528 1212
imp 1861 8934
imp 1154 8935
spec 1225 5 2140
spec 8936 17 8937
mp 1979 8938 2140
mp 1221 8939 2140
= 695 183
imp 8941 89
all 8942
imp 8943 89
imp 201 4528
imp 8944 8945
imp 123 2439
imp 8837 8947
all 8948
spec 140 6 2140
spec 8949 208 8950
spec 8946 17 8951
= 695 6
imp 8953 89
all 8954
imp 8955 89
imp 136 8956
spec 190 5 2140
spec 8957 1 8958
imp 8733 136
spec 8960 1 2140
mp 1377 8961 2140
mp 123 8959 8962
mp 188 8952 8963
imp 8733 786
spec 1319 17 2140
mp 1861 2140 2140
intro 8967
intro 8968
mp 1866 2140 8969
intro 8970
dne 8971
mp 1861 8966 8972
spec 8965 1 8973
mp 1377 8974 2140
mp 453 8964 8975
mp 6025 8940 8976
mp 1867 8977 2140
mp 89 2140 8978
intro 8979
gen 8980
mp 8932 8933 8981
intro 8982
dne 8983
intro 8984
intro 8985
intro 8986
gen 8987
mp 1386 8554 8988
intro 8989
intro 8990
mp 1390 2140 8991
imp 8890 123
all 8993
imp 8994 1980
imp 1120 8995
spec 8996 1 2140
imp 4686 1120
imp 259 8998
spec 225 51 2140
spec 8999 1 9000
spec 1343 1 2140
spec 1342 17 9002
= 64 17
spec 444 5 2140
subst 4311 59 17 2140 4771
mp 9004 9005 9006
intro 9007
mp 446 9003 9008
mp 523 3631 3416
mp 3626 9010 3633
intro 9011
mp 1760 9009 9012
mp 206 9013 6386
intro 9014
mp 3628 6385 9015
mp 259 9001 9016
imp 4528 769
spec 204 5 2140
spec 9018 17 9019
mp 6025 9020 2140
spec 53 5 2140
subst 1424 51 1 8428 9022
subst 4766 59 5 9023 3427
subst 768 59 17 2140 9024
mp 1714 9021 9025
intro 9026
refl 51
law 9028
subst 1203 51 1 2140 9029
mp 1203 9027 9030
intro 9031
mp 4686 9017 9032
mp 1120 8997 9033
= 1362 142
imp 9035 89
all 9036
imp 9037 89
* 127 127
+ 9039 1
= 9040 394
imp 9041 89
all 9042
imp 9043 89
imp 9044 8891
= 1362 542
imp 9046 89
all 9047
imp 9048 89
= 1249 542
imp 9050 89
all 9051
imp 9052 89
= 2289 1243
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9053 9058
imp 9059 89
imp 9060 123
imp 9049 9061
all 9062
spec 1381 127 2140
spec 9063 5 9064
spec 9045 1 9065
= 1362 378
imp 9067 89
all 9068
imp 9069 89
= 9040 751
imp 9071 89
all 9072
imp 9073 89
= 3490 5
imp 9075 89
all 9076
imp 9077 89
= 9040 5
imp 9079 89
all 9080
imp 9081 89
imp 9078 9082
imp 9074 9083
* 142 142
+ 9085 1
= 9086 17
imp 9087 89
all 9088
imp 9089 89
= 9086 5
imp 9091 89
all 9092
imp 9093 89
imp 123 9094
imp 9090 9095
all 9096
spec 140 369 2140
spec 9097 69 9098
spec 9084 127 9099
= 128 142
imp 9101 89
all 9102
imp 9103 89
= 9040 761
imp 9105 89
all 9106
imp 9107 89
imp 136 9108
imp 9104 9109
= 162 1586
imp 9111 89
all 9112
imp 9113 89
imp 123 9114
imp 2749 9115
all 9116
= 2529 127
imp 9118 89
all 9119
imp 9120 89
= 3520 163
imp 9122 89
all 9123
imp 9124 89
imp 123 9125
imp 9121 9126
all 9127
all 9128
spec 172 5 2140
spec 9129 17 9130
spec 9117 5 9131
spec 9110 5 9132
imp 132 89
imp 3243 393
spec 221 17 2140
spec 9135 5 9136
mp 9134 9137 2140
mp 405 9133 9138
mp 5537 9139 5559
mp 9070 9100 9140
imp 3067 9078
spec 125 69 2140
spec 9142 127 9143
mp 3065 9144 2140
mp 3487 9141 9145
mp 9038 9066 9146
mp 8733 9147 2140
intro 9148
gen 9149
mp 8735 9034 9150
mp 446 9151 9008
mp 89 2140 9152
intro 9153
all 8960
spec 8996 5 2140
mp 1221 9156 2140
= 9040 142
imp 9158 89
all 9159
imp 9160 89
= 9086 394
imp 9162 89
all 9163
imp 9164 89
imp 8890 665
imp 9165 9166
spec 9063 17 9064
spec 9167 1 9168
= 9040 378
imp 9170 89
all 9171
imp 9172 89
= 9086 751
imp 9174 89
all 9175
imp 9176 89
imp 9078 9094
imp 9177 9178
* 394 394
+ 9180 1
= 9181 17
imp 9182 89
all 9183
imp 9184 89
= 9181 5
imp 9186 89
all 9187
imp 9188 89
imp 123 9189
imp 9185 9190
all 9191
spec 140 1361 2140
spec 9192 69 9193
spec 9179 127 9194
= 143 142
imp 9196 89
all 9197
imp 9198 89
= 9086 761
imp 9200 89
all 9201
imp 9202 89
imp 665 9203
imp 9199 9204
= 3520 1586
imp 9206 89
all 9207
imp 9208 89
imp 123 9209
imp 7999 9210
all 9211
= 4142 127
imp 9213 89
all 9214
imp 9215 89
= 7941 163
imp 9217 89
all 9218
imp 9219 89
imp 123 9220
imp 9216 9221
all 9222
all 9223
spec 172 17 2140
spec 9224 17 9225
spec 9212 17 9226
spec 9205 5 9227
mp 3747 9228 3749
mp 132 9229 2140
mp 9173 9195 9230
mp 3487 9231 9145
mp 9161 9169 9232
mp 8733 9233 2140
intro 9234
gen 9235
mp 9155 9157 9236
mp 1979 9237 2140
mp 89 2140 9238
intro 9239
mp 215 9154 9240
intro 9241
dne 9242
mp 89 2140 9243
intro 9244
gen 9245
mp 297 2140 9246
intro 9247
dne 9248
intro 9249
mp 409 9250 8582
intro 9251
mp 1120 9252 8587
intro 9253
mp 1351 9254 8595
intro 9255
mp 298 9256 8600
intro 9257
mp 1354 9258 2140
mp 89 2140 9259
intro 9260
gen 9261
mp 1356 8571 9262
intro 9263
dne 9264
intro 9265
dne 9266
intro 9267
mp 1386 2140 2140
intro 9269
intro 9270
mp 1388 2140 9271
intro 9272
dne 9273
mp 1386 9268 9274
intro 9275
mp 1388 2140 3141
intro 9277
dne 9278
mp 1120 9276 9279
intro 9280
mp 1389 9281 2140
intro 9282
mp 1391 8992 9283
intro 9284
gen 9285
mp 1395 8930 9286
intro 9287
+ 1243 1
= 9289 127
imp 9290 89
all 9291
imp 9292 89
= 592 8798
imp 9294 89
all 9295
imp 9296 89
+ 8798 1
= 9298 5
imp 9299 89
all 9300
imp 9301 89
imp 9302 2439
imp 9297 9303
* 208 208
spec 2452 9305 2453
spec 9304 17 9306
mp 1374 2140 2140
intro 9308
intro 9309
mp 1376 2140 9310
intro 9311
dne 9312
mp 1374 9307 9313
= 9289 1361
imp 9315 89
all 9316
imp 9317 89
= 9298 9039
imp 9319 89
all 9320
imp 9321 89
imp 9082 9302
imp 9322 9323
= 8770 17
imp 9325 89
all 9326
imp 9327 89
= 8770 5
imp 9329 89
all 9330
imp 9331 89
imp 123 9332
imp 9328 9333
all 9334
spec 140 9305 2140
spec 9335 369 9336
spec 9324 17 9337
= 9298 163
imp 9339 89
all 9340
imp 9341 89
imp 201 9342
imp 6025 9343
* 313 17
+ 9345 1
= 9346 761
imp 9347 89
all 9348
imp 9349 89
imp 123 9350
imp 2211 9351
all 9352
* 591 17
+ 9354 1
= 9355 163
imp 9356 89
all 9357
imp 9358 89
imp 123 9359
imp 1294 9360
all 9361
all 9362
spec 172 208 2140
spec 9363 5 9364
spec 9353 208 9365
spec 9344 5 9366
mp 409 9367 2140
mp 409 9368 2140
mp 9318 9338 9369
mp 1366 9370 2140
mp 9293 9314 9371
mp 2426 2427 9372
intro 9373
mp 1349 3192 9374
intro 9375
intro 9376
gen 9377
gen 9378
gen 9379
mp 1382 9288 9380
intro 9381
spec 1332 1 2140
mp 1120 9383 2140
mp 1212 9384 2140
imp 453 89
imp 1120 9386
imp 9387 89
imp 9388 89
imp 446 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
spec 9392 1 2140
spec 1342 5 9002
mp 298 9396 2140
= 0 5
spec 3629 5 3630
spec 3411 5 3412
mp 3409 9400 3414
mp 1221 9401 2140
mp 255 9399 9402
mp 9398 9403 5285
intro 9404
mp 1340 9397 9405
mp 206 9406 6386
intro 9407
mp 3628 6385 9408
mp 259 9001 9409
mp 1203 2140 9030
intro 9411
mp 4686 9410 9412
mp 1120 2140 9413
spec 225 1 2140
spec 224 5 9415
mp 1340 8460 9405
mp 219 9416 9417
mp 1321 9418 2140
mp 409 9414 9419
intro 9420
mp 1351 8149 9421
intro 9422
mp 1354 9395 9423
intro 9424
intro 9425
mp 1321 2140 2140
intro 9427
intro 9428
mp 1323 2140 9429
intro 9430
dne 9431
mp 1321 9426 9432
intro 9433
mp 1204 2140 2140
intro 9435
intro 9436
mp 1323 2140 9437
intro 9438
dne 9439
mp 1204 9434 9440
intro 9441
mp 1324 2140 2140
intro 9443
intro 9444
mp 1326 2140 9445
intro 9446
dne 9447
mp 1324 9442 9448
intro 9449
mp 1326 2140 8151
intro 9451
dne 9452
mp 298 9450 9453
intro 9454
mp 1327 9455 2140
mp 9394 2140 9456
intro 9457
gen 9458
mp 1329 9385 9459
intro 9460
dne 9461
intro 9462
intro 9463
gen 9464
mp 1360 9382 9465
intro 9466
all 829
imp 9468 89
= 128 163
imp 9470 89
all 9471
imp 9472 89
= 143 161
imp 9474 89
all 9475
imp 9476 89
= 162 5
imp 9478 89
all 9479
imp 9480 89
imp 9481 665
imp 9477 9482
spec 2540 70 2541
spec 9483 5 9484
= 143 761
imp 9486 89
all 9487
imp 9488 89
imp 259 9489
spec 289 17 2140
spec 9490 1 9491
mp 259 9492 6389
mp 9473 9485 9493
imp 6818 9481
spec 125 70 2140
spec 9495 5 9496
mp 839 9497 2140
mp 9469 9494 9498
intro 9499
= 163 268
subst 9501 1 0 2140 4964
subst 6818 5999 0 6014 9502
subst 768 70 0 9503 6831
mp 781 2140 9504
intro 9505
mp 207 9500 9506
mp 132 2140 9507
intro 9508
gen 9509
mp 943 2140 9510
intro 9511
dne 9512
intro 9513
intro 9514
gen 9515
gen 9516
mp 1348 9467 9517
intro 9518
mp 206 2140 8487
intro 9520
intro 9521
intro 9522
gen 9523
gen 9524
mp 1344 9519 9525
intro 9526
spec 49 1 2140
= 1 6131
refl 48
law 9530
subst 9529 48 5 2140 9531
subst 768 48 0 9528 9532
mp 781 2140 9533
intro 9534
gen 9535
mp 1336 2140 9536
intro 9537
dne 9538
intro 9539
gen 9540
mp 1339 9527 9541
intro 9542
imp 1399 89
imp 9544 89
imp 1204 9545
imp 9546 89
imp 9547 89
imp 446 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
spec 9551 1 2140
mp 1321 9435 2140
intro 9555
mp 1324 8149 9556
intro 9557
mp 1327 9554 9558
intro 9559
mp 9553 2140 9560
intro 9561
dne 9562
intro 9563
intro 9564
gen 9565
mp 1208 3139 9566
intro 9567
mp 1211 2140 9568
intro 9569
dne 9570
intro 9571
intro 9572
gen 9573
mp 1333 9543 9574
intro 9575
imp 1377 453
imp 1861 9577
spec 1316 5 2140
spec 9578 1 9579
mp 1221 9580 2140
mp 1268 9581 2140
intro 9582
gen 9583
intro 9584
gen 9585
mp 1320 9576 9586
intro 9587
imp 302 453
spec 589 5 2140
spec 9589 1 9590
= 184 17
imp 9592 89
all 9593
imp 9594 89
spec 196 5 2140
= 1362 17
imp 9597 89
all 9598
imp 9599 89
= 184 1361
imp 9601 89
all 9602
imp 9603 89
= 695 9039
imp 9605 89
all 9606
imp 9607 89
imp 9082 4528
imp 9608 9609
spec 8949 369 8950
spec 9610 5 9611
spec 1312 5 2140
mp 1221 9613 2140
mp 9604 9612 9614
= 1362 369
imp 9616 89
all 9617
imp 9618 89
= 9040 1361
imp 9620 89
all 9621
imp 9622 89
imp 8814 9082
imp 9623 9624
spec 9097 8830 9098
spec 9625 5 9626
= 9040 69
imp 9628 89
all 9629
imp 9630 89
imp 136 9631
imp 132 9632
spec 9129 1 9130
spec 170 5 9634
spec 9633 1 9635
mp 123 9636 2140
mp 123 9637 2140
mp 9619 9627 9638
mp 1261 2140 2140
intro 9640
intro 9641
mp 1267 2140 9642
intro 9643
dne 9644
mp 1261 9639 9645
mp 9600 9615 9646
mp 9595 9596 9647
intro 9648
mp 215 9591 9649
intro 9650
intro 9651
gen 9652
gen 9653
mp 1317 9588 9654
intro 9655
* 51 5
s 9657
+ 9658 1
= 9659 369
imp 9660 89
all 9661
imp 9662 89
= 7 9658
imp 9664 89
all 9665
imp 9666 89
= 184 3286
imp 9668 89
all 9669
imp 9670 89
= 3369 5
imp 9672 89
all 9673
imp 9674 89
imp 9675 201
imp 9671 9676
s 55
spec 4531 9678 4532
spec 9677 8830 9679
= 208 9678
= 6 1
imp 9682 201
spec 125 208 2140
spec 9683 9678 9684
= 1 9658
= 9658 1
+ 1 51
spec 15 1 2140
spec 14 51 9689
+ 5 51
= 1 9691
= 9691 1
+ 1 0
s 9694
s 6833
= 9696 208
add0 1
law 9698
refl 9695
law 9700
subst 9697 9694 1 9699 9701
addS 1 0
law 9703
subst 9693 9695 208 9702 9704
refl 9688
law 9706
subst 9692 9688 208 9705 9707
= 9658 208
spec 56 1 2140
refl 9678
law 9711
subst 9709 55 1 9710 9712
subst 9687 208 9688 9708 9713
subst 9687 9688 246 9690 9714
subst 9686 9678 246 9715 9712
subst 9682 9688 246 9690 9708
subst 9682 246 9678 9716 9717
mp 9681 9685 9718
mp 9667 9680 9719
= 3369 1361
imp 9721 89
all 9722
imp 9723 89
imp 8814 9675
imp 9724 9725
= 3265 17
imp 9727 89
all 9728
imp 9729 89
= 3265 5
imp 9731 89
all 9732
imp 9733 89
imp 123 9734
imp 9730 9735
all 9736
spec 140 9678 2140
spec 9737 8830 9738
spec 9726 8830 9739
= 3369 69
imp 9741 89
all 9742
imp 9743 89
imp 123 9744
imp 255 9745
imp 1221 9746
spec 3386 1 3387
spec 3385 1 9748
spec 9747 1 9749
mp 1120 9750 2140
mp 259 9751 8679
spec 107 1 2140
mp 107 9752 9753
mp 9663 9740 9754
= 8830 8830
= 369 1
imp 9757 8814
spec 125 8830 2140
spec 9758 8830 9759
refl 8830
law 9761
mp 9756 9760 9762
mp 1253 9755 9763
mp 9663 9720 9764
intro 9765
gen 9766
mp 1313 9656 9767
intro 9768
= 1296 9354
imp 9770 89
all 9771
imp 9772 89
s 5321
+ 9774 1
* 593 127
= 9775 9776
imp 9777 89
all 9778
imp 9779 89
+ 9776 1
= 9781 5
imp 9782 89
all 9783
imp 9784 89
= 9775 5
imp 9786 89
all 9787
imp 9788 89
imp 9785 9789
imp 9780 9790
* 542 142
s 9792
+ 9793 1
= 9794 17
imp 9795 89
all 9796
imp 9797 89
= 9794 5
imp 9799 89
all 9800
imp 9801 89
imp 123 9802
imp 9798 9803
all 9804
s 163
spec 140 9806 2140
spec 9805 8326 9807
spec 9791 70 9808
+ 161 51
+ 9810 1
= 9811 9354
imp 9812 89
all 9813
imp 9814 89
= 1296 9810
imp 9816 89
all 9817
imp 9818 89
+ 5321 51
= 9775 9820
imp 9821 89
all 9822
imp 9823 89
+ 9820 1
= 9825 5
imp 9826 89
all 9827
imp 9828 89
imp 9829 9789
imp 9824 9830
+ 163 51
spec 9805 9832 9807
spec 9831 8326 9833
= 9806 9832
= 1295 1
imp 9836 9789
spec 125 9806 2140
spec 9837 9832 9838
+ 51 3652
= 1 9810
= 9810 1
+ 3652 51
+ 945 1
+ 1 945
= 9844 9845
spec 15 3652 2140
spec 9846 51 9847
= 9810 9688
refl 9832
law 9850
subst 9849 163 3652 3657 9851
subst 9842 9843 9840 9848 9852
subst 9841 9832 9840 9853 9851
+ 945 51
= 1 9855
= 9855 1
+ 3652 0
s 9858
+ 945 0
s 9860
= 9861 208
add0 3652
law 9863
refl 9859
law 9865
subst 9862 9858 3652 9864 9866
addS 3652 0
law 9868
subst 9857 9859 4403 9867 9869
refl 9843
law 9871
subst 9856 9843 4403 9870 9872
= 1295 208
refl 9806
law 9875
subst 9874 163 3652 3657 9876
subst 9836 4403 9843 9873 9877
subst 9836 9843 9840 9848 9878
subst 9836 9840 9832 9854 9879
mp 9835 9839 9880
mp 9819 9834 9881
+ 161 17
+ 9883 1
= 9884 9354
imp 9885 89
all 9886
imp 9887 89
= 9811 9883
imp 9889 89
all 9890
imp 9891 89
+ 5321 127
= 9825 9893
imp 9894 89
all 9895
imp 9896 89
+ 9893 1
= 9898 5
imp 9899 89
all 9900
imp 9901 89
imp 9902 9829
imp 9897 9903
+ 9792 51
+ 9905 1
= 9906 17
imp 9907 89
all 9908
imp 9909 89
= 9906 5
imp 9911 89
all 9912
imp 9913 89
imp 123 9914
imp 9910 9915
all 9916
+ 163 5
spec 140 9832 2140
spec 9917 9918 9919
spec 9904 8326 9920
= 162 161
imp 9922 89
all 9923
imp 9924 89
+ 5321 1
= 9926 5321
imp 9927 89
all 9928
imp 9929 89
+ 5321 5
= 9825 9931
imp 9932 89
all 9933
imp 9934 89
imp 259 9935
imp 9930 9936
+ 9792 1
= 9938 9792
imp 9939 89
all 9940
imp 9941 89
+ 9792 17
+ 9943 1
+ 9792 5
= 9944 9945
imp 9946 89
all 9947
imp 9948 89
imp 123 9949
imp 9942 9950
all 9951
* 549 394
+ 9953 1
= 9954 127
imp 9955 89
all 9956
imp 9957 89
+ 9953 17
+ 9959 1
= 9960 150
imp 9961 89
all 9962
imp 9963 89
imp 123 9964
imp 9958 9965
all 9966
all 9967
spec 159 163 2140
spec 9968 163 9969
spec 9952 51 9970
spec 9937 5 9971
spec 107 163 2140
mp 9925 9972 9973
mp 255 9974 2140
mp 9892 9921 9975
= 9918 8326
= 9883 1
imp 9978 9902
spec 125 9918 2140
spec 9979 8326 9980
+ 5 3652
= 1 9354
= 9354 1
+ 51 127
* 9985 5
+ 51 142
* 9987 17
= 9988 1
+ 9657 163
+ 3285 161
= 9991 1
+ 5 163
+ 17 161
= 9994 25
refl 9993
law 9996
subst 9995 163 3652 3657 9997
+ 1 161
= 9991 9999
spec 56 5 2140
refl 9990
law 10002
subst 10000 9657 5 10001 10003
subst 9992 9993 9982 9998 10004
* 9987 1
+ 55 1620
= 10006 10007
+ 51 5
* 10009 1
+ 55 59
= 10010 10011
all 10012
spec 80 51 2140
spec 10013 127 10014
spec 10008 5 10015
subst 9989 9990 9982 10005 10016
= 9354 4767
= 591 1
spec 6918 51 6919
+ 142 51
= 1 10021
= 10021 1
+ 142 0
s 10024
= 10025 208
refl 3308
law 10027
subst 10026 3307 127 6011 10028
addS 127 0
law 10030
subst 10023 3308 313 10029 10031
refl 3302
law 10033
subst 10022 3302 313 10032 10034
subst 10019 3302 9985 10020 10035
refl 8326
law 10037
subst 10018 313 9985 10036 10038
subst 9984 9986 9982 10017 10039
subst 9983 8326 9982 10040 10038
+ 3652 5
spec 9846 5 9847
= 9883 42
refl 9918
law 10045
subst 10044 163 3652 3657 10046
subst 9978 10042 9982 10043 10047
subst 9978 9982 8326 10041 10048
mp 9977 9981 10049
mp 9888 9976 10050
mp 9815 9882 10051
mp 9773 9809 10052
= 9781 761
imp 10054 89
all 10055
imp 10056 89
imp 136 10057
imp 2254 10058
= 8862 1586
imp 10060 89
all 10061
imp 10062 89
imp 123 10063
imp 2293 10064
all 10065
= 2698 127
imp 10067 89
all 10068
imp 10069 89
* 2619 17
+ 10071 1
= 10072 163
imp 10073 89
all 10074
imp 10075 89
imp 123 10076
imp 10070 10077
all 10078
all 10079
spec 172 313 2140
spec 10080 17 10081
spec 10066 5 10082
spec 10059 1 10083
mp 1294 10084 2140
mp 123 10085 2140
mp 9359 10053 10086
intro 10087
intro 10088
intro 10089
gen 10090
gen 10091
gen 10092
gen 10093
mp 1307 9769 10094
intro 10095
= 1249 183
imp 10097 89
all 10098
imp 10099 89
+ 3755 1
= 10101 1243
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10100 10106
imp 10107 89
imp 10108 89
all 10109
imp 10110 89
imp 1289 10111
all 10112
= 1249 0
imp 10114 89
all 10115
imp 10116 89
= 246 1243
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10117 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
ind 1289
spec 10125 0 2140
mp 1240 10129 2140
intro 10130
mp 10127 10128 10131
= 1249 591
imp 10133 89
all 10134
imp 10135 89
+ 2367 1
= 10137 1243
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10136 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 1377 10147
spec 1285 5 2140
spec 10148 1 10149
mp 1268 10150 2140
mp 1283 2140 10151
intro 10152
gen 10153
mp 1288 2140 10154
intro 10155
dne 10156
intro 10157
gen 10158
mp 10113 10132 10159
mp 1290 10096 10160
intro 10161
= 9289 183
imp 10163 89
all 10164
imp 10165 89
* 2357 2357
= 10101 10167
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 10166 10172
imp 10173 89
spec 1281 208 2140
* 3755 3755
= 7 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 9302 10181
imp 10182 89
= 8 8798
imp 10184 89
all 10185
imp 10186 89
= 1243 1
imp 10187 10188
imp 9302 10189
spec 229 9305 2140
spec 10190 6 10191
= 1273 5
imp 10193 89
all 10194
imp 10195 89
imp 10196 89
= 8 313
imp 10198 89
all 10199
imp 10200 89
imp 10197 10201
spec 1162 6 2140
spec 10202 9305 10203
mp 10106 10204 2140
mp 10166 10192 10205
mp 1265 2140 2140
intro 10207
intro 10208
mp 1267 2140 10209
intro 10210
dne 10211
mp 1265 10206 10212
spec 1256 208 2140
subst 10183 9305 6 10213 10214
mp 10174 10175 10215
intro 10216
mp 1283 2140 10217
intro 10218
spec 1281 1 2140
= 25 183
imp 10221 89
all 10222
imp 10223 89
imp 136 8814
imp 1366 10225
= 9040 17
imp 10227 89
all 10228
imp 10229 89
imp 123 9082
imp 10230 10231
all 10232
spec 140 8830 2140
spec 10233 5 10234
spec 10226 6 10235
mp 1261 10236 9645
spec 117 5 2140
mp 10224 10237 10238
mp 10100 2140 10239
mp 10105 10240 2140
intro 10241
mp 10108 10220 10242
intro 10243
mp 1283 2140 10244
intro 10245
mp 10106 10219 10246
intro 10247
dne 10248
intro 10249
gen 10250
gen 10251
mp 1286 10162 10252
intro 10253
spec 107 8830 2140
mp 1253 2140 10255
spec 1247 1 2140
mp 1247 10256 10257
intro 10258
gen 10259
mp 1257 10254 10260
intro 10261
s 8830
+ 1 1
+ 10263 10264
= 10265 9305
spec 1245 10264 2140
+ 5 5
+ 1241 10268
= 10269 1
+ 1 8830
+ 1 10271
+ 51 10272
= 1 1243
* 246 246
* 10009 10009
= 10276 1
+ 246 10271
+ 10009 1
+ 51 8
= 10279 10280
all 10281
spec 23 51 2140
spec 10282 1 10283
spec 10281 10271 10284
* 51 246
* 1 246
+ 10286 10287
* 51 10009
* 5 10009
+ 10289 10290
= 10291 1
+ 246 10287
+ 10009 10290
= 10294 10279
= 10290 1
+ 52 8830
* 5 51
+ 10298 369
+ 1 369
= 10299 10300
spec 53 1 2140
refl 10297
law 10303
subst 10301 52 1 10302 10304
* 5 246
+ 10298 59
= 10306 10307
spec 74 1 2140
spec 73 51 10309
spec 10308 1 10310
subst 10296 10297 10271 10305 10311
refl 10293
law 10313
subst 10295 10287 10271 10312 10314
+ 1 10290
= 10291 10316
= 10289 1
+ 1233 55
+ 1233 9657
= 10320 1
+ 51 55
+ 51 9657
= 10323 246
refl 10322
law 10325
subst 10324 55 1 9710 10326
+ 1 9657
= 10320 10328
spec 56 51 2140
refl 10319
law 10331
subst 10329 1233 51 10330 10332
subst 10321 10322 246 10327 10333
= 10286 10319
* 51 8
+ 9657 55
= 10336 10337
all 10338
spec 74 51 2140
spec 10339 51 10340
spec 10335 1 10341
subst 10318 10319 246 10334 10342
refl 10288
law 10344
subst 10317 10286 246 10343 10345
subst 10292 10293 10278 10315 10346
spec 10013 1 10014
spec 10012 246 10348
subst 10277 10288 10278 10347 10349
subst 10277 10278 10273 10285 10350
* 246 208
* 10009 6
= 10353 10010
refl 10352
law 10355
subst 10354 208 246 9717 10356
* 1 6
= 1243 10358
refl 9305
law 10360
subst 10359 208 246 9717 10361
subst 10188 10352 10275 10357 10362
subst 10188 10275 10273 10351 10363
subst 10274 9305 10273 10364 10361
+ 51 8830
+ 10366 10264
+ 51 369
+ 10368 10268
= 10369 1
+ 8830 10264
+ 51 10371
+ 369 10268
+ 51 10373
= 10374 246
= 10373 1
+ 8830 1
+ 1 10377
+ 369 5
+ 5 10379
= 10380 8
= 1249 10300
spec 15 8830 2140
spec 10382 1 10383
refl 10378
law 10385
subst 10381 10377 10271 10384 10386
+ 369 8
+ 5 1249
= 10388 10389
+ 1361 8
+ 5 1362
= 10391 10392
all 10393
spec 34 8830 2140
spec 10394 1 10395
spec 10390 1 10396
subst 10376 10378 10272 10387 10397
refl 10372
law 10399
subst 10375 10371 10272 10398 10400
+ 10368 1
+ 51 1249
= 10402 10403
spec 10282 8830 10283
spec 10404 10264 10405
subst 10370 10372 10273 10401 10406
+ 1 10268
= 10269 10408
= 1241 1
+ 8830 51
spec 10382 51 10383
+ 369 51
= 1 10413
= 10413 1
+ 8830 0
s 10416
+ 369 0
s 10418
= 10419 208
add0 8830
law 10421
refl 10417
law 10423
subst 10420 10416 8830 10422 10424
addS 8830 0
law 10426
subst 10415 10417 10263 10425 10427
refl 10411
law 10429
subst 10414 10411 10263 10428 10430
subst 10410 10411 10366 10412 10431
refl 10265
law 10433
subst 10409 10263 10366 10432 10434
subst 10270 10367 10273 10407 10435
subst 10270 10273 9305 10365 10436
mp 10266 10267 10437
intro 10438
gen 10439
mp 1248 10262 10440
intro 10441
+ 1227 0
= 10443 0
spec 1230 0 2140
= 10443 1
+ 0 0
add0 0
law 10448
= 10443 9694
mul0 0
law 10451
refl 10443
law 10453
subst 10450 1227 0 10452 10454
subst 10446 10447 0 10449 10455
mp 10444 10445 10456
intro 10457
mp 1232 2140 10458
+ 51 0
= 10460 1233
spec 1235 0 2140
= 10460 1
= 1 1233
refl 1233
law 10465
subst 10464 1233 51 10330 10466
add0 51
law 10468
subst 10463 51 1233 10467 10469
mp 10461 10462 10470
intro 10471
mp 1237 10459 10472
intro 10473
mp 1240 10442 10474
intro 10475
= 17 51
imp 10477 89
imp 769 1212
imp 10478 10479
imp 1154 10480
spec 1216 5 2140
spec 10481 1 10482
mp 944 10483 2140
mp 1221 4689 2140
mp 4684 10485 4696
intro 10486
mp 1202 10484 10487
spec 9018 1 9019
mp 201 10489 2140
mp 202 10488 10490
intro 10491
intro 10492
intro 10493
gen 10494
gen 10495
mp 1226 10476 10496
intro 10497
mp 1202 4683 2140
mp 119 2140 10499
intro 10500
intro 10501
intro 10502
intro 10503
gen 10504
gen 10505
mp 1217 10498 10506
intro 10507
imp 1169 89
= 1 1175
imp 10510 89
= 1111 127
imp 10512 89
all 10513
imp 10514 89
imp 944 1115
imp 1185 10516
all 10517
spec 1158 845 2140
spec 10518 1 10519
spec 10517 17 10520
* 845 6
= 10522 1
spec 1113 6 2140
* 845 183
= 10525 1
s 1175
+ 1187 1
= 10528 5
imp 10529 89
all 10530
imp 10531 89
= 8 1187
imp 10533 89
all 10534
imp 10535 89
spec 228 10527 8415
spec 281 10527 5645
mp 1192 10538 2140
mp 10536 10537 10539
= 1175 1
imp 10541 89
+ 1165 1
= 10543 5
imp 10544 89
all 10545
imp 10546 89
* 845 127
+ 10548 51
+ 10549 1
= 10550 5
imp 10551 89
all 10552
imp 10553 89
= 1165 1
imp 10555 89
s 10549
+ 10557 1
= 10558 5
imp 10559 89
all 10560
imp 10561 89
imp 10556 10562
imp 10554 10563
spec 225 1175 2140
spec 10564 1 10565
spec 1161 1175 3191
mp 10509 10567 2140
mp 10547 10566 10568
= 1 1165
refl 1175
law 10571
subst 10570 1175 1 2140 10572
mp 10510 2140 10573
intro 10574
mp 10542 10569 10575
mp 10532 10540 10576
subst 1205 1 10527 10577 3239
+ 51 10268
+ 51 10579
= 1 1187
= 1187 1
+ 10579 51
+ 17 17
+ 51 10584
+ 10585 51
= 10586 1
+ 10268 51
+ 51 10588
+ 10584 51
+ 51 10590
= 10591 246
= 10590 1
+ 5 10009
+ 17 246
+ 51 25
= 10595 10596
+ 127 8
+ 5 128
= 10598 10599
all 10600
spec 34 5 2140
spec 10601 51 10602
spec 10597 5 10603
+ 5 9691
+ 17 3297
= 10606 25
spec 6065 51 6066
refl 10605
law 10609
subst 10607 9691 10009 10608 10610
+ 10584 1
+ 17 25
= 10612 10613
= 174 10598
all 10615
spec 23 5 2140
spec 10616 5 10617
spec 10614 51 10618
subst 10593 10605 10594 10611 10619
subst 10593 10594 10579 10604 10620
refl 10589
law 10622
subst 10592 10588 10579 10621 10623
+ 10585 1
+ 51 10612
= 10625 10626
spec 10282 10268 10283
spec 10627 51 10628
subst 10587 10589 10580 10624 10629
s 10579
= 1 10586
+ 10579 0
s 10633
+ 10585 0
s 10635
= 10636 208
add0 10579
law 10638
refl 10634
law 10640
subst 10637 10633 10579 10639 10641
addS 10579 0
law 10643
subst 10587 10634 10631 10642 10644
refl 10583
law 10646
subst 10632 10583 10631 10645 10647
= 1187 208
= 1165 9688
= 1164 1
+ 51 51
* 10652 5
* 10652 17
= 10654 1
+ 9657 9657
+ 3285 3285
= 10657 1
+ 5 9657
+ 17 3285
= 10660 25
refl 10659
law 10662
subst 10661 9657 5 10001 10663
+ 1 3285
= 10657 10665
refl 10656
law 10667
subst 10666 9657 5 10001 10668
subst 10658 10659 10268 10664 10669
* 10652 1
+ 55 55
= 10671 10672
spec 10013 51 10014
spec 10673 5 10674
subst 10655 10656 10268 10670 10675
= 1164 4767
= 1 10652
= 10652 1
s 10460
= 10680 208
refl 10680
law 10682
subst 10681 10460 51 10469 10683
addS 51 0
law 10685
subst 10679 10680 845 10684 10686
refl 10652
law 10688
subst 10678 10652 845 10687 10689
refl 1174
law 10691
subst 10677 845 10652 10690 10692
subst 10651 10653 10268 10676 10693
subst 10650 1174 10268 10694 10572
subst 10555 10588 10579 10621 10695
refl 10527
law 10697
subst 10649 1175 10579 10696 10698
subst 10582 10631 10583 10648 10699
subst 10582 10583 10580 10630 10700
subst 10581 10527 10580 10701 10698
* 10652 10009
* 10652 3294
= 10704 1
+ 10009 10009
+ 3294 3294
= 10707 1
+ 51 10594
+ 17 3294
+ 51 10710
= 10711 246
refl 10709
law 10713
subst 10712 10594 10579 10604 10714
+ 3294 1
= 10716 10596
spec 10282 5 10283
spec 10717 10009 10718
subst 10708 10709 10580 10715 10719
+ 10289 10289
* 51 3294
+ 10722 10722
= 10723 1
+ 10009 10289
+ 3294 10722
= 10726 10716
= 10722 1
+ 1233 3285
= 10729 1
+ 51 3285
= 10731 246
refl 10323
law 10733
subst 10732 9657 5 10001 10734
= 10729 10665
refl 10320
law 10737
subst 10736 1233 51 10330 10738
subst 10730 10323 10009 10735 10739
spec 10335 5 10341
subst 10728 10320 10009 10740 10741
refl 10725
law 10743
subst 10727 10289 10009 10742 10744
+ 1 10722
= 10723 10746
refl 10721
law 10748
subst 10747 10289 10009 10742 10749
subst 10724 10725 10706 10745 10750
spec 10673 10009 10674
subst 10705 10721 10706 10751 10752
subst 10705 10706 10580 10720 10753
* 10652 6
* 10652 183
= 10756 10671
= 183 1
= 1 3297
= 3297 1
= 3306 208
refl 9696
law 10762
subst 10761 6833 5 6835 10763
addS 5 0
law 10765
subst 10760 9696 6 10764 10766
refl 9691
law 10768
subst 10759 9691 6 10767 10769
subst 10758 9691 10009 10608 10770
refl 10755
law 10772
subst 10757 6 10009 10771 10773
* 1 183
= 10525 10775
refl 10522
law 10777
subst 10776 845 10652 10690 10778
subst 10526 10755 10703 10774 10779
subst 10526 10703 10580 10754 10780
subst 10526 10580 10527 10702 10781
subst 10526 10527 1 10578 10782
mp 10523 10524 10783
intro 10784
mp 1115 10521 10785
mp 446 10786 2140
mp 10515 2140 10787
intro 10788
mp 1170 2140 10789
intro 10790
subst 1205 1 1175 2140 3239
subst 1980 1175 1 10792 2140
mp 1170 2140 10793
intro 10794
mp 10511 10791 10795
intro 10796
dne 10797
mp 1170 2140 10798
intro 10799
= 7 10549
imp 10801 89
all 10802
imp 10803 89
imp 10804 1980
imp 1120 10805
spec 10806 1 2140
mp 1120 10807 2140
mp 1169 10808 2140
mp 1170 2140 10809
intro 10810
mp 10509 10800 10811
intro 10812
dne 10813
intro 10814
intro 10815
gen 10816
intro 10817
intro 10818
intro 10819
gen 10820
gen 10821
mp 1200 10508 10822
intro 10823
imp 219 89
spec 589 1 2140
spec 588 5 10826
mp 10825 10827 2140
mp 201 2140 10828
intro 10829
dne 10830
intro 10831
gen 10832
gen 10833
mp 1163 10824 10834
intro 10835
= 5467 17
spec 7785 59 2140
* 394 69
= 10839 1
* 3519 5
= 10841 1
= 10841 64
refl 5220
law 10844
subst 10843 761 127 2140 10845
subst 10842 268 17 2140 10846
= 1 10841
* 394 70
= 5173 10849
* 5181 1
* 542 59
= 10851 10852
all 10853
spec 86 142 2140
spec 10854 5 10855
spec 10850 1 10856
subst 10848 5220 5467 10857 10845
subst 10840 5220 17 10847 10858
mp 10837 10838 10859
intro 10860
mp 7787 2140 10861
intro 10862
gen 10863
mp 271 2140 10864
intro 10865
dne 10866
mp 3084 2140 10867
intro 10868
gen 10869
mp 271 2140 10870
intro 10871
dne 10872
intro 10873
intro 10874
gen 10875
gen 10876
gen 10877
mp 1159 10836 10878
intro 10879
spec 107 845 2140
mp 1135 2140 10881
mp 1115 2140 2140
spec 196 1 2140
= 184 845
imp 10885 89
all 10886
imp 10887 89
imp 1120 201
imp 10888 10889
spec 4531 845 4532
spec 10890 1 10891
mp 1139 10892 2140
mp 1120 10893 2140
mp 195 10884 10894
intro 10895
dne 10896
intro 10897
intro 10898
gen 10899
mp 1142 10883 10900
intro 10901
mp 1145 10882 10902
intro 10903
intro 10904
gen 10905
mp 1150 10880 10906
intro 10907
= 8 845
imp 10909 89
all 10910
imp 10911 89
spec 228 845 8415
spec 281 845 5645
mp 1125 10914 2140
mp 10912 10913 10915
mp 1120 10916 2140
subst 1205 1 845 10917 3239
subst 1170 845 1 10918 2140
intro 10919
intro 10920
gen 10921
intro 10922
gen 10923
mp 1131 10908 10924
intro 10925
imp 729 446
imp 1097 10927
all 10928
all 10929
imp 729 10930
all 10931
imp 294 10932
all 10933
imp 558 446
imp 541 10935
all 10936
all 10937
imp 1068 10938
spec 10933 5 2140
mp 5537 10940 5559
spec 10939 1 10941
mp 1041 10942 2140
intro 10943
* 3755 549
s 10945
= 7 10946
imp 10947 89
all 10948
imp 10949 89
* 1 10946
+ 10951 5
= 720 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10950 10957
imp 10958 89
= 184 591
imp 10960 89
all 10961
imp 10962 89
imp 10963 10927
all 10964
all 10965
imp 10959 10966
all 10967
imp 453 10968
imp 10933 10969
all 10970
= 2 17
imp 10972 89
all 10973
imp 10974 89
= 7 848
imp 10976 89
all 10977
imp 10978 89
+ 853 5
= 549 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10979 10985
imp 10986 89
= 184 0
imp 10988 89
all 10989
imp 10990 89
imp 10991 10935
all 10992
all 10993
imp 10987 10994
all 10995
imp 10975 10996
ind 10933
imp 112 4528
imp 2399 10999
spec 8949 0 8950
spec 11000 5 11001
mp 10991 11002 2140
spec 112 5 2140
mp 10975 11003 11004
mp 9595 9596 11005
intro 11006
dne 11007
intro 11008
intro 11009
gen 11010
gen 11011
intro 11012
gen 11013
intro 11014
mp 10997 10998 11015
* 593 903
s 11017
= 7 11018
imp 11019 89
all 11020
imp 11021 89
* 1 11018
+ 11023 5
= 949 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 11022 11029
imp 11030 89
imp 11031 89
all 11032
* 183 949
s 11034
= 7 11035
imp 11036 89
all 11037
imp 11038 89
* 1 11035
+ 11040 5
= 956 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11039 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
= 2493 348
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 337 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
all 11061
spec 365 896 2140
spec 11062 720 11063
spec 11051 127 11064
imp 2342 89
all 11066
spec 3955 142 3968
= 127 394
imp 11069 89
* 2724 949
s 11071
= 2250 11072
imp 11073 89
all 11074
imp 11075 89
* 1 11072
+ 11077 394
= 956 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11076 11083
imp 11084 89
= 1071 11072
imp 11086 89
all 11087
imp 11088 89
+ 11077 1069
= 956 11090
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
imp 11089 11095
imp 11096 89
* 2816 956
s 11098
= 4286 11099
imp 11100 89
all 11101
imp 11102 89
* 1 11099
+ 11104 929
= 2493 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 11103 11110
imp 11111 89
= 7 11099
imp 11113 89
all 11114
imp 11115 89
+ 11104 5
= 2493 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11116 11122
imp 11123 89
imp 11124 4311
imp 11112 11125
s 2659
* 11127 2493
s 11128
= 184 11129
imp 11130 89
all 11131
imp 11132 89
* 1 11129
+ 11134 17
= 2506 11135
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
imp 11133 11140
imp 11141 89
= 7 11129
imp 11143 89
all 11144
imp 11145 89
+ 11134 5
= 2506 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11146 11152
imp 11153 89
imp 11154 119
imp 11142 11155
all 11156
spec 2931 593 2953
spec 11157 64 11158
spec 11126 142 11159
* 2288 949
s 11161
= 184 11162
imp 11163 89
all 11164
imp 11165 89
* 1 11162
+ 11167 17
= 956 11168
imp 11169 89
all 11170
imp 11171 89
imp 11172 89
imp 11166 11173
imp 11174 89
= 2289 720
imp 11176 89
all 11177
imp 11178 89
= 2698 896
imp 11180 89
all 11181
imp 11182 89
* 2619 956
s 11184
= 695 11185
imp 11186 89
all 11187
imp 11188 89
* 1 11185
+ 11190 127
= 2493 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
* 2619 903
s 11199
= 7 11200
imp 11201 89
all 11202
imp 11203 89
* 1 11200
+ 11205 5
= 949 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11204 11211
imp 11212 89
= 4404 11099
imp 11214 89
all 11215
imp 11216 89
+ 11104 3652
= 2493 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11217 11223
imp 11224 89
imp 11213 11225
imp 11198 11226
imp 11183 11227
= 4100 903
imp 11229 89
all 11230
imp 11231 89
* 2659 2493
s 11233
= 184 11234
imp 11235 89
all 11236
imp 11237 89
* 1 11234
+ 11239 17
= 2506 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 11238 11245
imp 11246 89
* 2659 949
s 11248
= 7 11249
imp 11250 89
all 11251
imp 11252 89
* 1 11249
+ 11254 5
= 956 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11253 11260
imp 11261 89
= 1071 11129
imp 11263 89
all 11264
imp 11265 89
+ 11134 1069
= 2506 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11266 11272
imp 11273 89
imp 11262 11274
imp 11247 11275
imp 11232 11276
all 11277
= 695 949
imp 11279 89
all 11280
imp 11281 89
* 313 956
s 11283
= 7 11284
imp 11285 89
all 11286
imp 11287 89
* 1 11284
+ 11289 5
= 2493 11290
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 11288 11295
imp 11296 89
= 1071 2858
imp 11298 89
all 11299
imp 11300 89
+ 2863 1069
= 2649 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11301 11307
imp 11308 89
imp 11297 11309
imp 2658 11310
imp 11282 11311
all 11312
all 11313
spec 11314 394 2140
spec 11278 5 11315
spec 11228 1 11316
mp 11179 11317 2140
mp 11175 11318 2140
mp 2342 11319 2140
mp 11097 11160 11320
mp 11085 11321 2140
* 591 896
s 11323
= 695 11324
imp 11325 89
all 11326
imp 11327 89
* 1 11324
+ 11329 127
= 903 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11328 11335
imp 11336 89
= 592 542
imp 11338 89
all 11339
imp 11340 89
= 2250 549
imp 11342 89
all 11343
imp 11344 89
imp 11031 446
imp 11345 11346
= 184 720
imp 11348 89
all 11349
imp 11350 89
imp 11048 527
imp 11351 11352
all 11353
= 7 11185
imp 11355 89
all 11356
imp 11357 89
+ 11190 5
= 2493 11359
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 11358 11364
imp 11365 89
imp 2502 446
imp 4612 11367
all 11368
all 11369
imp 11366 11370
= 4142 720
imp 11372 89
all 11373
imp 11374 89
= 4142 2288
imp 11376 89
all 11377
imp 11378 89
= 7533 2619
imp 11380 89
all 11381
imp 11382 89
= 7533 5
imp 11384 89
all 11385
imp 11386 89
imp 2706 11387
imp 11383 11388
= 7588 17
imp 11390 89
all 11391
imp 11392 89
= 7588 5
imp 11394 89
all 11395
imp 11396 89
imp 123 11397
imp 11393 11398
all 11399
spec 140 394 2140
spec 11400 593 11401
spec 11389 549 11402
spec 117 394 2140
mp 11379 11403 11404
mp 11179 11405 2140
mp 11375 2140 11406
spec 11371 5 11407
mp 11175 11408 2140
spec 11354 127 11409
spec 11347 17 11410
= 143 542
imp 11412 89
all 11413
imp 11414 89
spec 2753 394 2754
= 592 2288
imp 11417 89
all 11418
imp 11419 89
spec 2760 394 2761
mp 11420 11421 2140
mp 11415 11416 11422
mp 11070 11423 2140
mp 11341 11411 11424
mp 11337 11425 2140
mp 272 4801 11426
subst 3058 59 64 4770 11427
subst 3058 64 142 11322 11428
mp 1769 2140 11429
intro 11430
= 695 2329
imp 11432 89
all 11433
imp 11434 89
+ 2334 127
= 903 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
= 592 11200
imp 11444 89
all 11445
imp 11446 89
+ 11205 142
= 949 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 11447 11453
imp 11454 89
imp 11213 2910
imp 11455 11456
= 184 11249
imp 11458 89
all 11459
imp 11460 89
+ 11254 17
= 956 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11461 11467
imp 11468 89
imp 11262 119
imp 11469 11470
all 11471
= 184 11284
imp 11473 89
all 11474
imp 11475 89
+ 11289 17
= 2493 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11476 11482
imp 11483 89
imp 11297 119
imp 11484 11485
all 11486
all 11487
= 2506 492
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 490 11493
imp 11494 89
= 2506 647
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 646 11500
imp 11501 89
imp 11502 119
imp 11495 11503
all 11504
all 11505
all 11506
spec 660 896 2140
spec 11507 720 11508
spec 11488 394 11509
spec 11472 17 11510
spec 11457 1 11511
= 592 4102
imp 11513 89
all 11514
imp 11515 89
+ 4107 142
= 949 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
subst 11524 127 394 2140 2140
mp 11443 11512 11525
mp 2342 11526 2140
subst 1501 17 1 11527 2976
= 64 64
= 59 1069
imp 11530 89
spec 11531 5 2140
mp 11529 11532 4503
intro 11533
subst 944 64 142 11322 11534
subst 1777 1 17 11528 11535
mp 1769 2140 11536
intro 11537
mp 11070 11431 11538
intro 11539
dne 11540
mp 1769 2140 11541
intro 11542
gen 11543
mp 11067 11068 11544
intro 11545
dne 11546
mp 1999 2140 11547
intro 11548
gen 11549
mp 11033 11065 11550
intro 11551
dne 11552
intro 11553
intro 11554
gen 11555
gen 11556
intro 11557
gen 11558
intro 11559
intro 11560
gen 11561
mp 10971 11016 11562
mp 10934 10944 11563
intro 11564
intro 11565
intro 11566
gen 11567
gen 11568
gen 11569
gen 11570
gen 11571
gen 11572
mp 1110 10926 11573
intro 11574
imp 927 119
imp 912 11576
all 11577
all 11578
imp 393 11579
all 11580
= 695 2271
imp 11582 89
all 11583
imp 11584 89
+ 2276 127
= 720 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
* 591 394
s 11594
= 7 11595
imp 11596 89
all 11597
imp 11598 89
* 1 11595
+ 11600 5
= 542 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11599 11606
imp 11607 89
imp 11608 768
imp 11593 11609
= 184 2310
imp 11611 89
all 11612
imp 11613 89
+ 2315 17
= 896 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11614 11620
imp 11621 89
* 593 542
s 11623
= 7 11624
imp 11625 89
all 11626
imp 11627 89
* 1 11624
+ 11629 5
= 549 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11628 11635
imp 11636 89
imp 11637 119
imp 11622 11638
all 11639
spec 11580 17 2140
mp 3747 11641 3749
spec 11640 5 11642
spec 11610 1 11643
mp 891 11644 2140
mp 654 11645 2140
intro 11646
= 184 1888
imp 11648 89
all 11649
imp 11650 89
+ 1893 17
= 903 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11651 11657
imp 11658 89
* 1072 549
s 11660
= 7 11661
imp 11662 89
all 11663
imp 11664 89
* 1 11661
+ 11666 5
= 720 11667
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
imp 11665 11672
imp 11673 89
imp 11674 119
imp 11659 11675
all 11676
all 11677
imp 786 11678
imp 11580 11679
all 11680
imp 10987 119
imp 3843 11682
all 11683
all 11684
imp 2431 11685
ind 11580
= 184 3783
imp 11688 89
all 11689
imp 11690 89
+ 3788 17
= 720 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11691 11697
imp 11698 89
imp 3796 119
imp 11699 11700
all 3857
imp 3935 119
imp 912 11703
all 11704
all 11705
= 949 492
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 490 11711
imp 11712 89
= 949 647
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 646 11718
imp 11719 89
imp 11720 119
imp 11713 11721
all 11722
all 11723
all 11724
spec 660 542 2140
spec 11725 394 11726
spec 11706 0 11727
spec 11702 1 11728
spec 11701 51 11729
mp 10987 11730 2140
mp 861 11731 2140
subst 1205 1 51 11732 3239
= 846 3830
imp 11734 89
all 11735
imp 11736 89
+ 3835 51
= 896 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11737 11743
imp 11744 89
= 695 2401
imp 11746 89
all 11747
imp 11748 89
+ 2406 127
= 903 11750
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 11749 11755
imp 11756 89
imp 2414 768
imp 11757 11758
* 51 903
s 11760
= 184 11761
imp 11762 89
all 11763
imp 11764 89
* 1 11761
+ 11766 17
= 949 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11765 11772
imp 11773 89
= 7 11761
imp 11775 89
all 11776
imp 11777 89
+ 11766 5
= 949 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 11778 11784
imp 11785 89
imp 11786 119
imp 11774 11787
all 11788
= 184 4460
imp 11790 89
all 11791
imp 11792 89
+ 4465 17
= 956 11794
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 11793 11799
imp 11800 89
imp 4473 119
imp 11801 11802
all 11803
all 11804
= 2493 492
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
imp 490 11810
imp 11811 89
= 2493 647
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 646 11817
imp 11818 89
imp 11819 119
imp 11812 11820
all 11821
all 11822
all 11823
spec 660 720 2140
spec 11824 549 11825
spec 11805 0 11826
spec 11789 5 11827
spec 11759 51 11828
mp 3843 11829 2140
mp 11745 11830 2140
subst 768 51 1 11733 11831
intro 11832
intro 11833
gen 11834
gen 11835
intro 11836
mp 11686 11687 11837
imp 2241 89
all 11839
spec 11051 17 11064
imp 4402 89
all 11842
spec 3955 127 3968
= 947 2835
imp 11845 89
all 11846
imp 11847 89
+ 2840 945
= 2506 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11848 11854
imp 11855 89
* 2816 949
s 11857
= 7 11858
imp 11859 89
all 11860
imp 11861 89
* 1 11858
+ 11863 5
= 956 11864
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11862 11869
imp 11870 89
imp 11871 89
imp 11856 11872
imp 11873 89
imp 11874 89
imp 944 11875
imp 11876 89
imp 11877 89
imp 941 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
imp 11883 89
all 11884
= 184 2471
imp 11886 89
all 11887
imp 11888 89
+ 2476 17
= 956 11890
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
imp 11889 11895
imp 11896 89
= 695 2583
imp 11898 89
all 11899
imp 11900 89
+ 2588 127
= 2493 11902
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
imp 11901 11907
imp 11908 89
s 1787
+ 11910 1
* 11127 2506
s 11912
= 11911 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 1787
= 2649 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
* 11127 956
s 11927
= 7 11928
imp 11929 89
all 11930
imp 11931 89
* 1 11928
+ 11933 5
= 2493 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11932 11939
imp 11940 89
imp 11941 89
imp 11926 11942
imp 11943 89
imp 11944 89
imp 944 11945
imp 11946 89
imp 11947 89
imp 941 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 4438 11956
imp 11909 11957
imp 4423 11958
= 2698 903
imp 11960 89
all 11961
imp 11962 89
* 2619 949
s 11964
= 7 11965
imp 11966 89
all 11967
imp 11968 89
* 1 11965
+ 11970 5
= 956 11971
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 11969 11976
imp 11977 89
s 896
s 11979
* 11980 2649
s 11981
= 947 11982
imp 11983 89
all 11984
imp 11985 89
* 1 11982
+ 11987 945
= 2932 11988
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
imp 11986 11993
imp 11994 89
* 11980 2493
s 11996
= 7 11997
imp 11998 89
all 11999
imp 12000 89
* 1 11997
+ 12002 5
= 2506 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
imp 12010 89
imp 11995 12011
imp 12012 89
imp 12013 89
imp 944 12014
imp 12015 89
imp 12016 89
imp 941 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 11978 12025
imp 2833 12026
imp 11963 12027
all 12028
* 948 2932
s 12030
= 947 12031
imp 12032 89
all 12033
imp 12034 89
v n17
* 1 12031
+ 12037 945
= 12036 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12035 12043
imp 12044 89
* 948 2506
s 12046
= 7 12047
imp 12048 89
all 12049
imp 12050 89
* 1 12047
+ 12052 5
= 2649 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12051 12058
imp 12059 89
imp 12060 89
imp 12045 12061
imp 12062 89
imp 12063 89
imp 944 12064
imp 12065 89
imp 12066 89
imp 941 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 11297 12075
imp 2658 12076
imp 11282 12077
all 12078
all 12079
spec 12080 142 2140
spec 12029 5 12081
spec 11959 1 12082
mp 4387 12083 2140
mp 11897 12084 2140
mp 4402 12085 2140
= 142 127
= 394 142
= 945 1
= 929 1
= 2250 11858
imp 12091 89
all 12092
imp 12093 89
+ 11863 394
= 956 12095
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 12094 12100
imp 12101 89
= 184 11928
imp 12103 89
all 12104
imp 12105 89
+ 11933 17
= 2493 12107
imp 12108 89
all 12109
imp 12110 89
imp 12111 89
imp 12106 12112
imp 12113 89
imp 11941 119
imp 12114 12115
= 184 11997
imp 12117 89
all 12118
imp 12119 89
+ 12002 17
= 2506 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12120 12126
imp 12127 89
imp 12010 119
imp 12128 12129
all 12130
spec 2931 2288 2953
spec 12131 1 12132
spec 12116 142 12133
mp 11871 12134 2140
mp 12102 12135 2140
spec 3099 1 3100
spec 841 17 12137
mp 944 12138 2140
mp 941 12139 2140
subst 12090 1 142 12136 12140
= 70 929
= 695 11965
imp 12143 89
all 12144
imp 12145 89
+ 11970 127
= 956 12147
imp 12148 89
all 12149
imp 12150 89
imp 12151 89
imp 12146 12152
imp 12153 89
= 592 2621
imp 12155 89
all 12156
imp 12157 89
+ 2626 142
= 2506 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12158 12164
imp 12165 89
= 2250 2661
imp 12167 89
all 12168
imp 12169 89
+ 2666 394
= 2649 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 12170 12176
imp 12177 89
* 2659 956
s 12179
= 7 12180
imp 12181 89
all 12182
imp 12183 89
* 1 12180
+ 12185 5
= 2493 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 12184 12191
imp 12192 89
imp 12193 2750
imp 12178 12194
* 11979 2649
s 12196
= 184 12197
imp 12198 89
all 12199
imp 12200 89
* 1 12197
+ 12202 17
= 2932 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12201 12208
imp 12209 89
* 11979 2493
s 12211
= 7 12212
imp 12213 89
all 12214
imp 12215 89
* 1 12212
+ 12217 5
= 2506 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12216 12223
imp 12224 89
imp 12225 119
imp 12210 12226
all 12227
= 7533 903
imp 12229 89
all 12230
imp 12231 89
= 7588 2659
imp 12233 89
all 12234
imp 12235 89
= 4100 5
imp 12237 89
all 12238
imp 12239 89
imp 12240 11397
imp 12236 12241
+ 896 1
= 12243 17
imp 12244 89
all 12245
imp 12246 89
= 12243 5
imp 12248 89
all 12249
imp 12250 89
imp 123 12251
imp 12247 12252
all 12253
spec 140 542 2140
spec 12254 2288 12255
spec 12242 896 12256
spec 117 542 2140
mp 11383 12257 12258
mp 11963 12259 2140
mp 12232 2140 12260
spec 12228 127 12261
spec 12195 17 12262
mp 12166 12263 2140
mp 12154 12264 2140
refl 127
law 12266
subst 3468 127 17 12265 12267
subst 12142 17 127 12268 5289
subst 12089 1069 142 12141 12269
= 2289 2835
imp 12271 89
all 12272
imp 12273 89
+ 2840 542
= 2506 12275
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 12274 12280
imp 12281 89
= 2698 11913
imp 12283 89
all 12284
imp 12285 89
+ 11918 549
= 2649 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12286 12292
imp 12293 89
= 7 11913
imp 12295 89
all 12296
imp 12297 89
+ 11918 5
= 2649 12299
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12298 12304
imp 12305 89
imp 12306 4596
imp 12294 12307
= 184 11982
imp 12309 89
all 12310
imp 12311 89
+ 11987 17
= 2932 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12312 12318
imp 12319 89
= 7 11982
imp 12321 89
all 12322
imp 12323 89
+ 11987 5
= 2932 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 119
imp 12320 12333
all 12334
* 313 2932
s 12336
= 184 12337
imp 12338 89
all 12339
imp 12340 89
* 1 12337
+ 12342 17
= 12036 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12341 12348
imp 12349 89
= 7 12337
imp 12351 89
all 12352
imp 12353 89
+ 12342 5
= 12036 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12354 12360
imp 12361 89
imp 12362 119
imp 12350 12363
all 12364
all 12365
v n18
= 12367 492
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 490 12372
imp 12373 89
= 12367 647
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 646 12379
imp 12380 89
imp 12381 119
imp 12374 12382
all 12383
all 12384
all 12385
spec 660 2493 2140
spec 12386 956 12387
spec 12366 2288 12388
spec 12335 394 12389
spec 12308 3652 12390
mp 12282 12391 2140
mp 11856 12392 2140
subst 4596 3652 142 12270 12393
intro 12394
mp 11871 2140 2140
intro 12396
intro 12397
mp 11873 2140 12398
intro 12399
dne 12400
mp 11871 12395 12401
intro 12402
mp 11856 2140 2140
intro 12404
intro 12405
mp 11873 2140 12406
intro 12407
dne 12408
mp 11856 12403 12409
intro 12410
mp 11874 2140 2140
intro 12412
intro 12413
mp 11876 2140 12414
intro 12415
dne 12416
mp 11874 12411 12417
intro 12418
mp 944 2140 2140
intro 12420
intro 12421
mp 11876 2140 12422
intro 12423
dne 12424
mp 944 12419 12425
intro 12426
mp 11877 2140 2140
intro 12428
intro 12429
mp 11879 2140 12430
intro 12431
dne 12432
mp 11877 12427 12433
intro 12434
mp 941 2140 2140
intro 12436
intro 12437
mp 11879 2140 12438
intro 12439
dne 12440
mp 941 12435 12441
intro 12442
mp 11880 12443 2140
mp 12088 2140 12444
intro 12445
gen 12446
mp 11882 2140 12447
intro 12448
dne 12449
mp 12087 2140 12450
intro 12451
gen 12452
mp 11885 12086 12453
intro 12454
dne 12455
mp 3639 2140 12456
intro 12457
gen 12458
mp 11843 11844 12459
intro 12460
dne 12461
mp 37 2140 12462
intro 12463
gen 12464
mp 11840 11841 12465
intro 12466
dne 12467
intro 12468
intro 12469
gen 12470
gen 12471
intro 12472
intro 12473
gen 12474
mp 11681 11838 12475
mp 11581 11647 12476
intro 12477
intro 12478
intro 12479
intro 12480
intro 12481
gen 12482
gen 12483
gen 12484
gen 12485
gen 12486
gen 12487
gen 12488
mp 1013 11575 12489
intro 12490
= 161 1
= 161 1620
= 762 127
imp 12494 89
imp 760 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 389 12500
imp 12501 89
imp 3085 12502
imp 12503 89
= 162 127
imp 12505 89
imp 760 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 389 12511
imp 12512 89
imp 6038 12513
imp 12514 89
imp 3517 780
= 9926 142
imp 12517 89
imp 2207 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 2395 12523
imp 12524 89
imp 12516 12525
imp 12526 89
imp 3517 206
imp 2207 7930
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 2395 12533
imp 12534 89
imp 12528 12535
imp 12536 89
imp 12537 768
imp 12527 12538
imp 5229 781
= 7941 394
imp 12541 89
imp 6209 12542
imp 12543 89
imp 12544 89
all 12545
imp 12546 89
imp 5726 12547
imp 12548 89
imp 12540 12549
imp 12550 89
imp 5229 206
= 6210 394
imp 12553 89
imp 6209 12554
imp 12555 89
imp 12556 89
all 12557
imp 12558 89
imp 5726 12559
imp 12560 89
imp 12552 12561
imp 12562 89
imp 12563 119
imp 12551 12564
all 12565
= 787 542
imp 12567 89
imp 786 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 523 12573
imp 12574 89
imp 782 12575
imp 12576 89
= 800 542
imp 12578 89
imp 786 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 523 12584
imp 12585 89
imp 799 12586
imp 12587 89
imp 12588 119
imp 12577 12589
all 12590
all 12591
spec 816 17 2140
spec 12592 127 12593
spec 12566 5 12594
spec 12539 1 12595
mp 12515 12596 2140
+ 268 0
= 12598 17
imp 12599 89
imp 389 12600
imp 12601 89
imp 2207 7962
imp 12603 89
imp 12604 89
all 12605
imp 12606 89
imp 2395 12607
imp 12608 89
imp 3518 12609
imp 12610 89
imp 12497 12611
imp 12530 12551
all 12613
imp 3438 12577
all 12615
all 12616
spec 826 17 2140
spec 12617 127 12618
spec 12614 1 12619
spec 12612 0 12620
= 0 127
imp 12622 89
= 2 142
imp 12624 89
all 12625
imp 12626 89
spec 5663 127 5664
spec 112 127 2140
mp 12627 12628 12629
subst 206 0 127 2140 5668
mp 1713 2140 12631
intro 12632
mp 12623 12630 12633
mp 389 2140 12634
+ 761 0
= 12636 1
subst 5238 268 3105 5462 5240
+ 3105 0
add0 3105
law 12640
= 12636 9694
refl 12598
law 12643
subst 12642 268 3105 5462 12644
subst 12637 12639 3105 12641 12645
subst 12637 3105 268 12638 12646
subst 12637 268 17 2140 12647
mp 12599 12635 12648
intro 12649
mp 12602 12621 12650
mp 12504 12597 12651
subst 12493 5 1 12652 7704
subst 12492 268 17 2140 12653
mp 5314 2140 12654
intro 12655
* 0 17
= 12657 1
= 6131 1
= 6131 64
subst 3468 127 0 2140 12267
subst 12660 0 127 12661 9531
subst 12659 268 17 2140 12662
subst 9529 48 0 9528 9531
subst 12658 0 48 12664 6132
subst 12658 48 17 12663 12665
= 161 4767
subst 12667 127 0 2140 7704
subst 12492 6131 17 12666 12668
mp 5314 2140 12669
intro 12670
mp 5225 12656 12671
intro 12672
dne 12673
mp 5314 2140 12674
intro 12675
gen 12676
mp 271 2140 12677
intro 12678
dne 12679
intro 12680
intro 12681
gen 12682
gen 12683
gen 12684
mp 844 12491 12685
intro 12686
mp 782 2140 8279
spec 792 1 2140
mp 822 12689 2140
intro 12690
intro 12691
mp 795 12688 12692
intro 12693
intro 12694
gen 12695
gen 12696
gen 12697
gen 12698
mp 827 12687 12699
intro 12700
mp 523 6159 5672
mp 6046 2140 2140
intro 12703
intro 12704
mp 6048 2140 12705
intro 12706
dne 12707
mp 389 12708 12634
imp 3639 202
= 9926 542
imp 12711 89
imp 2207 12712
imp 12713 89
imp 12087 769
imp 12715 89
imp 12714 12716
imp 6190 12717
spec 6221 17 6285
spec 12718 1 12719
mp 6185 12720 2140
mp 6042 12721 2140
mp 3639 2140 2140
intro 12723
intro 12724
mp 12710 12722 12725
intro 12726
dne 12727
intro 12728
mp 6039 2140 2140
intro 12730
intro 12731
mp 6041 2140 12732
intro 12733
dne 12734
mp 6039 12729 12735
intro 12736
mp 6041 2140 4554
intro 12738
dne 12739
mp 760 12737 12740
intro 12741
mp 6042 12742 2140
mp 3639 2140 12743
intro 12744
gen 12745
mp 6044 12709 12746
intro 12747
dne 12748
intro 12749
mp 788 12750 6343
intro 12751
mp 786 12752 6351
intro 12753
mp 791 12754 2140
mp 37 2140 12755
intro 12756
gen 12757
mp 793 12702 12758
intro 12759
dne 12760
mp 119 2140 12761
intro 12762
mp 799 2140 2140
intro 12764
intro 12765
mp 810 2140 12766
intro 12767
dne 12768
mp 780 12769 2140
subst 1205 1 0 12770 3239
mp 782 2140 2140
intro 12772
intro 12773
mp 797 2140 12774
intro 12775
dne 12776
mp 780 12777 2140
subst 768 0 1 12771 12778
mp 119 2140 12779
intro 12780
mp 1760 12763 12781
intro 12782
dne 12783
intro 12784
intro 12785
gen 12786
gen 12787
gen 12788
gen 12789
mp 817 12701 12790
intro 12791
= 394 208
imp 12793 89
all 12794
spec 367 142 2140
= 246 313
imp 12797 89
all 12798
imp 12799 89
= 246 591
imp 12801 89
all 12802
imp 12803 89
imp 2439 259
imp 12804 12805
spec 3400 183 3401
spec 12806 142 12807
spec 8266 17 8267
mp 2431 12809 2457
mp 12800 12808 12810
intro 6298
intro 12812
mp 755 2140 12813
intro 12814
dne 12815
mp 750 12811 12816
mp 2395 12796 12817
= 142 17
imp 767 89
imp 12819 12820
imp 12821 89
= 592 6
imp 12823 89
all 12824
imp 12825 89
* 208 142
+ 12827 127
= 12828 542
imp 12829 89
imp 12826 12830
imp 12831 89
* 208 17
+ 12833 5
= 12834 542
imp 12835 89
imp 188 12836
imp 12837 89
= 128 394
imp 12839 89
all 12840
imp 12841 89
= 8 542
imp 12843 89
all 12844
imp 12845 89
imp 12846 4591
imp 4150 12847
spec 229 142 2140
spec 12848 17 12849
* 6 127
+ 12851 17
= 12852 549
+ 58 142
= 12854 549
imp 12855 393
imp 12853 12856
imp 8944 12857
= 592 313
imp 12859 89
all 12860
imp 12861 89
* 183 5
+ 12863 127
= 12864 720
+ 8313 394
= 12866 720
imp 12867 219
imp 12865 12868
imp 12862 12869
all 12870
= 2250 591
imp 12872 89
all 12873
imp 12874 89
+ 8326 142
= 12876 896
= 617 896
imp 12878 219
imp 12877 12879
imp 12875 12880
all 12881
all 12882
= 599 903
= 602 903
imp 12885 219
imp 12884 12886
imp 597 12887
all 12888
all 12889
all 12890
= 599 949
= 602 949
imp 12893 219
imp 12892 12894
imp 597 12895
all 12896
all 12897
all 12898
all 12899
spec 611 542 2140
spec 12900 1 12901
spec 12891 5 12902
spec 12883 127 12903
spec 12871 17 12904
spec 12858 142 12905
mp 188 12906 2140
mp 12835 12907 2140
mp 12829 12908 2140
mp 9121 12850 12909
= 2250 183
imp 12911 89
all 12912
imp 12913 89
+ 1912 142
= 12915 549
+ 58 17
= 12917 549
imp 12918 12846
imp 12916 12919
imp 12914 12920
= 2289 313
imp 12922 89
all 12923
imp 12924 89
+ 12863 394
= 12926 720
+ 8313 127
= 12928 720
imp 12929 219
imp 12927 12930
imp 12925 12931
all 12932
= 2698 591
imp 12934 89
all 12935
imp 12936 89
+ 8326 542
= 12938 896
imp 12939 12879
imp 12937 12940
all 12941
all 12942
spec 12891 127 12902
spec 12943 5 12944
spec 12933 142 12945
spec 12921 17 12946
mp 12826 12947 2140
mp 12829 12948 2140
mp 12835 12949 2140
mp 12842 12910 12950
mp 12819 2140 12951
+ 12827 5
= 12828 12953
= 6917 42
imp 12955 12819
= 7042 13
imp 12957 6215
all 12958
spec 46 127 2140
spec 12959 5 12960
spec 12956 12827 12961
= 12915 1
= 549 1
= 12852 12917
refl 142
law 12966
subst 3532 142 17 12951 12967
refl 12834
law 12969
subst 12965 17 142 12968 12970
= 1 12852
subst 12972 12834 542 2140 12970
subst 12964 12834 12953 12971 12973
subst 12963 542 12953 12974 2140
mp 12954 12962 12975
mp 767 12952 12976
intro 12977
intro 12978
mp 12835 2140 2140
intro 12980
intro 12981
mp 12837 2140 12982
intro 12983
dne 12984
mp 12835 12979 12985
intro 12986
mp 188 2140 2140
intro 12988
intro 12989
mp 12837 2140 12990
intro 12991
dne 12992
mp 188 12987 12993
intro 12994
+ 3105 17
= 12996 549
imp 12997 89
imp 4528 12998
imp 12999 89
subst 13000 394 208 2140 2140
mp 12838 12995 13001
intro 13002
mp 12829 2140 2140
intro 13004
intro 13005
mp 12831 2140 13006
intro 13007
dne 13008
mp 12829 13003 13009
intro 13010
mp 12826 2140 2140
intro 13012
intro 13013
mp 12831 2140 13014
intro 13015
dne 13016
mp 12826 13011 13017
intro 13018
+ 5338 142
= 13020 549
imp 13021 89
imp 2449 13022
imp 13023 89
subst 13024 394 208 2140 2140
mp 12832 13019 13025
mp 12822 2140 13026
intro 13027
gen 13028
mp 12795 12818 13029
intro 13030
dne 13031
intro 13032
intro 13033
gen 13034
gen 13035
gen 13036
gen 13037
gen 13038
gen 13039
mp 779 12792 13040
intro 13041
imp 393 298
imp 259 13043
all 13044
+ 394 17
+ 13046 1
= 13047 5
imp 13048 89
all 13049
imp 13050 89
imp 13051 89
imp 13045 13052
imp 13053 89
imp 13054 89
imp 259 13055
imp 13056 89
imp 13057 89
all 13058
+ 542 127
+ 13060 1
= 13061 5
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 301 13066
imp 13067 89
imp 13068 89
imp 259 13069
imp 13070 89
imp 13071 89
all 13072
imp 13073 89
spec 311 128 2140
spec 13074 5 13075
* 593 5
s 13077
= 592 13078
imp 13079 89
all 13080
imp 13081 89
* 1 13078
+ 13083 142
= 17 13084
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13082 13089
imp 13090 89
imp 3694 355
imp 5768 13092
all 13093
all 13094
imp 13095 89
imp 13091 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
imp 729 680
imp 713 13105
all 13106
all 13107
imp 13108 89
all 13109
= 8 394
imp 13111 89
all 13112
imp 13113 89
imp 13114 298
imp 259 13115
all 13116
imp 3694 680
imp 5768 13118
all 13119
all 13120
imp 13121 89
all 13122
imp 13123 89
imp 4150 13124
imp 13117 13125
imp 259 13126
imp 4026 680
imp 541 13128
all 13129
all 13130
imp 13131 89
all 13132
imp 13133 89
imp 11387 13134
imp 301 13135
imp 259 13136
all 13137
= 949 551
imp 13139 89
all 13140
imp 13141 89
imp 13142 89
imp 548 13143
imp 13144 89
imp 13145 680
imp 541 13146
all 13147
all 13148
imp 13149 89
all 13150
imp 13151 89
imp 11397 13152
imp 301 13153
imp 259 13154
all 13155
all 13156
spec 693 142 2140
spec 13157 127 13158
spec 13138 17 13159
spec 13127 1 13160
mp 259 13161 2140
mp 13045 13162 2140
= 2529 13046
imp 13164 89
all 13165
imp 13166 89
= 4142 13060
imp 13168 89
all 13169
imp 13170 89
imp 13065 4150
imp 13171 13172
= 7533 17
imp 13174 89
all 13175
imp 13176 89
imp 123 11387
imp 13177 13178
all 13179
spec 140 142 2140
spec 13180 7680 13181
spec 13173 1 13182
= 7680 7680
spec 13165 5 2140
refl 7680
law 13186
mp 13184 13185 13187
intro 13188
mp 13167 13183 13189
mp 13051 13190 2140
mp 2537 13163 13191
* 2288 5
s 13193
= 2250 13194
imp 13195 89
all 13196
imp 13197 89
* 1 13194
+ 13199 394
= 17 13200
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 13198 13205
imp 13206 89
imp 4026 355
imp 11351 13208
all 13209
all 13210
imp 13211 89
imp 13207 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
s 9776
= 592 13221
imp 13222 89
all 13223
imp 13224 89
* 1 13221
+ 13226 142
= 5 13227
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 13225 13232
imp 13233 89
= 142 1034
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 1032 13239
imp 13240 89
= 127 1034
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 1032 13246
imp 13247 89
imp 13241 13248
imp 5768 13249
all 13250
all 13251
imp 13252 89
imp 13234 13253
imp 13254 89
imp 13255 89
all 13256
imp 13114 446
imp 259 13258
all 13259
imp 12846 527
imp 259 13261
all 13262
* 2288 142
s 13264
= 184 13265
imp 13266 89
all 13267
imp 13268 89
* 1 13265
+ 13270 17
= 5 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13269 13276
imp 13277 89
= 394 551
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 548 13283
imp 13284 89
imp 13285 565
imp 11351 13286
all 13287
all 13288
imp 13289 89
imp 13278 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 294 13295
imp 13263 13296
imp 523 13297
imp 294 398
imp 259 13299
all 13300
= 184 414
imp 13302 89
all 13303
imp 13304 89
* 1 414
+ 13306 17
= 5 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 13305 13312
imp 13313 89
= 542 722
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 719 13319
imp 13320 89
= 127 722
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 719 13326
imp 13327 89
imp 13321 13328
imp 541 13329
all 13330
all 13331
imp 13332 89
imp 13314 13333
imp 13334 89
imp 13335 89
all 13336
imp 13337 89
imp 393 13338
imp 13301 13339
imp 389 13340
all 13341
spec 581 1 2140
spec 580 5 13343
spec 13342 127 13344
spec 13298 17 13345
mp 255 13346 2140
mp 13260 13347 2140
= 13061 17
imp 13349 89
all 13350
imp 13351 89
= 128 13060
imp 13353 89
all 13354
imp 13355 89
+ 549 142
= 143 13357
imp 13358 89
all 13359
imp 13360 89
+ 13357 1
= 13362 5
imp 13363 89
all 13364
imp 13365 89
imp 13366 665
imp 13361 13367
spec 2540 13046 2541
spec 13368 5 13369
+ 17 394
= 13371 13046
spec 13354 394 2140
spec 3299 394 3300
mp 13372 13373 13374
intro 13375
mp 13356 13370 13376
mp 13352 13377 2140
mp 132 13348 13378
* 2619 5
s 13380
= 2289 13381
imp 13382 89
all 13383
imp 13384 89
* 1 13381
+ 13386 542
= 17 13387
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 13385 13392
imp 13393 89
imp 3952 355
imp 4612 13395
all 13396
all 13397
imp 13398 89
imp 13394 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
spec 13405 1 2140
imp 3694 13248
imp 5768 13409
all 13410
all 13411
imp 13412 89
imp 13234 13413
imp 13414 89
spec 13215 17 2140
mp 13234 2140 2140
= 394 1061
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 1060 13422
imp 13423 89
= 142 1061
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 1060 13429
imp 13430 89
imp 13424 13431
imp 2642 13432
= 394 722
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 719 13438
imp 13439 89
imp 13321 13440
imp 4612 13441
all 13442
spec 13443 5 2140
spec 13433 1 13444
mp 5768 13445 2140
imp 3935 13424
imp 2642 13447
imp 3952 13321
imp 4612 13449
all 13450
spec 13451 5 2140
spec 13448 1 13452
mp 5768 13453 2140
mp 3694 13454 2140
mp 13241 13446 13455
intro 13456
intro 13457
gen 13458
gen 13459
mp 13412 13417 13460
intro 13461
mp 13415 13416 13462
intro 13463
mp 13217 13408 13464
intro 13465
intro 13466
mp 13252 2140 2140
intro 13468
intro 13469
mp 13254 2140 13470
intro 13471
dne 13472
mp 13252 13467 13473
intro 13474
intro 13417
intro 13476
mp 13254 2140 13477
intro 13478
dne 13479
mp 13234 13475 13480
intro 13481
mp 13255 13482 2140
mp 13407 2140 13483
intro 13484
gen 13485
mp 13257 13379 13486
intro 13487
dne 13488
mp 13220 2140 13489
intro 13490
gen 13491
mp 13110 13192 13492
intro 13493
dne 13494
intro 13495
mp 13051 2140 2140
intro 13497
intro 13498
mp 13053 2140 13499
intro 13500
dne 13501
mp 13051 13496 13502
intro 13503
mp 13045 2140 2140
intro 13505
intro 13506
mp 13053 2140 13507
intro 13508
dne 13509
mp 13045 13504 13510
intro 13511
mp 13054 2140 2140
intro 13513
intro 13514
mp 13056 2140 13515
intro 13516
dne 13517
mp 13054 13512 13518
intro 13519
mp 259 2140 2140
intro 13521
intro 13522
mp 13056 2140 13523
intro 13524
dne 13525
mp 259 13520 13526
intro 13527
mp 13057 13528 2140
mp 13104 2140 13529
intro 13530
gen 13531
mp 13059 13076 13532
intro 13533
dne 13534
gen 13535
gen 13536
gen 13537
gen 13538
mp 746 13042 13539
intro 13540
imp 729 13248
imp 1097 13542
all 13543
all 13544
imp 13545 89
all 13546
imp 13547 89
imp 294 13548
all 13549
spec 13549 5 2140
mp 5537 13551 5559
intro 13552
imp 10963 13542
all 13554
all 13555
imp 13556 89
all 13557
imp 13558 89
imp 453 13559
imp 13549 13560
all 13561
imp 10991 681
all 13563
all 13564
imp 13565 89
all 13566
imp 13567 89
imp 10975 13568
ind 13549
= 0 348
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 337 13575
imp 13576 89
imp 1041 13577
imp 10991 13578
all 13579
all 13580
spec 13566 0 2140
mp 13581 13582 11012
intro 13583
intro 13584
mp 13569 13570 13585
mp 294 2140 2140
= 184 593
imp 13588 89
all 13589
imp 13590 89
imp 3694 565
imp 13591 13592
all 13593
all 13594
imp 13595 89
all 13596
imp 13597 89
imp 1068 89
all 13599
imp 729 89
all 13601
imp 13602 89
= 896 348
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 337 13608
imp 13609 89
imp 13610 89
all 13611
imp 13612 89
all 13613
spec 365 394 2140
spec 13614 142 13615
spec 13603 5 13616
= 184 2288
imp 13618 89
all 13619
imp 13620 89
imp 4026 13328
imp 13621 13622
all 13623
all 13624
imp 13625 89
all 13626
imp 13627 89
= 184 11595
imp 13629 89
all 13630
imp 13631 89
+ 11600 17
= 5 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13632 13638
imp 13639 89
imp 13440 13328
imp 713 13641
all 13642
all 13643
imp 13644 89
imp 13640 13645
imp 13646 89
imp 13647 89
all 13648
imp 13114 1777
imp 259 13650
all 13651
= 184 11624
imp 13653 89
all 13654
imp 13655 89
+ 11629 17
= 5 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13656 13662
imp 13663 89
= 542 3687
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 3685 13669
imp 13670 89
= 127 3687
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
imp 3685 13676
imp 13677 89
imp 13671 13678
imp 5768 13679
all 13680
all 13681
imp 13682 89
imp 13664 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13114 13688
imp 13652 13689
imp 2395 13690
imp 294 3035
imp 259 13692
all 13693
= 184 914
imp 13695 89
all 13696
imp 13697 89
+ 919 17
= 5 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
= 549 4019
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 4017 13711
imp 13712 89
= 127 4019
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 4017 13718
imp 13719 89
imp 13713 13720
imp 541 13721
all 13722
all 13723
imp 13724 89
imp 13706 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 12846 13730
imp 13694 13731
imp 5726 13732
all 13733
= 720 551
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 548 13739
imp 13740 89
imp 13741 565
imp 541 13742
all 13743
all 13744
imp 13745 89
imp 537 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 294 13751
imp 530 13752
imp 523 13753
all 13754
all 13755
spec 581 5 2140
spec 13756 127 13757
spec 13734 17 13758
spec 13691 1 13759
mp 389 13760 2140
= 8 549
imp 13762 89
all 13763
imp 13764 89
imp 13765 1777
imp 259 13766
spec 13767 1 2140
mp 259 13768 2140
imp 2537 123
imp 5635 13770
spec 140 1 2140
spec 139 127 13772
spec 13771 394 13773
mp 393 13774 2140
mp 11415 13775 2140
mp 12846 13769 13776
intro 13777
intro 13778
gen 13779
mp 401 13761 13780
= 7533 142
imp 13782 89
all 13783
imp 13784 89
= 25 720
imp 13786 89
all 13787
imp 13788 89
imp 11397 123
imp 13789 13790
spec 139 542 13772
spec 13791 127 13792
= 8 720
imp 13794 89
all 13795
imp 13796 89
imp 2284 13797
= 8 896
imp 13799 89
all 13800
imp 13801 89
imp 3694 13802
all 13803
= 903 348
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 337 13809
imp 13810 89
= 8 903
imp 13812 89
all 13813
imp 13814 89
imp 13811 13815
all 13816
all 13817
spec 586 542 2140
spec 13818 394 13819
spec 13804 17 13820
spec 13798 1 13821
mp 1068 13822 2140
mp 13765 13793 13823
mp 13785 13824 2140
mp 393 13781 13825
= 184 2619
imp 13827 89
all 13828
imp 13829 89
imp 3952 13678
imp 13830 13831
all 13832
all 13833
imp 13834 89
all 13835
imp 13836 89
spec 13835 1 2140
= 5 394
imp 13839 89
= 695 549
imp 13841 89
all 13842
imp 13843 89
= 7 1043
imp 13845 89
all 13846
imp 13847 89
+ 1048 5
= 542 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13848 13854
imp 13855 89
= 142 13849
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 13848 13861
imp 13862 89
imp 13856 13863
imp 13844 13864
= 394 4019
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 4017 13870
imp 13871 89
imp 13713 13872
imp 11351 13873
all 13874
spec 13875 5 2140
spec 13865 1 13876
mp 713 13877 2140
imp 3884 13856
imp 13844 13879
imp 11048 13713
imp 11351 13881
all 13882
spec 13883 5 2140
spec 13880 1 13884
mp 713 13885 2140
mp 4026 13886 2140
mp 13440 13878 13887
intro 13888
imp 769 4528
imp 136 13890
spec 225 5 2140
spec 13891 394 13892
imp 8956 136
spec 282 5 2140
spec 13894 394 13895
mp 13621 13896 2140
mp 5640 13893 13897
mp 13840 13898 2140
mp 713 13889 13899
mp 13328 2140 13900
intro 13901
= 184 3975
imp 13903 89
all 13904
imp 13905 89
+ 3980 17
= 142 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13906 13912
imp 13913 89
subst 1399 5 394 2140 4695
* 2619 720
s 13916
= 7 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 5
= 142 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
= 592 2329
imp 13931 89
all 13932
imp 13933 89
+ 2334 142
= 903 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13934 13940
imp 13941 89
= 2250 11200
imp 13943 89
all 13944
imp 13945 89
+ 11205 394
= 949 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13946 13952
imp 13953 89
imp 11213 2750
imp 13954 13955
spec 11472 127 11510
spec 13956 1 13957
mp 13942 13958 2140
mp 2342 13959 2140
subst 13930 127 1 13960 2140
intro 13961
= 184 4102
imp 13963 89
all 13964
imp 13965 89
+ 4107 17
= 949 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13966 13972
imp 13973 89
subst 3560 394 5 13915 4629
subst 13974 5 394 13975 2140
mp 2342 13962 13976
subst 13914 394 5 13915 13977
mp 13328 2140 13978
intro 13979
mp 13840 13902 13980
intro 13981
dne 13982
intro 13983
intro 13984
gen 13985
gen 13986
mp 13625 13838 13987
intro 13988
intro 13989
mp 13644 2140 2140
intro 13991
intro 13992
mp 13646 2140 13993
intro 13994
dne 13995
mp 13644 13990 13996
intro 13997
mp 13640 2140 2140
intro 13999
intro 14000
mp 13646 2140 14001
intro 14002
dne 14003
mp 13640 13998 14004
intro 14005
mp 13647 14006 2140
mp 13837 2140 14007
intro 14008
gen 14009
mp 13649 13826 14010
intro 14011
dne 14012
mp 13628 2140 14013
intro 14014
gen 14015
mp 13600 13617 14016
intro 14017
dne 14018
mp 13598 2140 14019
intro 14020
gen 14021
mp 13547 13587 14022
intro 14023
dne 14024
intro 14025
imp 201 123
imp 10224 14027
spec 139 208 13772
spec 14028 17 14029
spec 117 1 2140
mp 117 14030 14031
mp 453 14032 2140
mp 294 14026 14033
intro 14034
intro 14035
gen 14036
mp 13562 13586 14037
mp 13550 13553 14038
intro 14039
intro 14040
intro 14041
gen 14042
gen 14043
gen 14044
gen 14045
mp 694 13541 14046
intro 14047
+ 500 5
= 14049 394
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
imp 646 14054
imp 14055 89
+ 500 17
= 14057 394
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 490 14062
imp 14063 89
= 695 11595
imp 14065 89
all 14066
imp 14067 89
* 11595 1
+ 14069 127
= 14070 542
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
imp 14068 14075
imp 14076 89
+ 14069 5
= 14078 542
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
imp 11599 14083
imp 14084 89
imp 14085 768
imp 14077 14086
* 11624 1
+ 14088 17
= 14089 549
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 13656 14094
imp 14095 89
+ 14088 5
= 14097 549
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 11628 14102
imp 14103 89
imp 14104 119
imp 14096 14105
all 14106
= 617 720
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 616 14112
imp 14113 89
= 319 720
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 317 14119
imp 14120 89
imp 14121 119
imp 14114 14122
all 14123
all 14124
spec 636 142 2140
spec 14125 332 14126
spec 14107 5 14127
spec 14087 1 14128
imp 11608 14085
* 544 1
+ 14131 5
= 14132 549
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 548 14137
imp 14138 89
imp 558 14139
all 14140
= 720 348
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 337 14146
imp 14147 89
= 339 720
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 337 14153
imp 14154 89
imp 14148 14155
all 14156
all 14157
spec 641 142 2140
spec 14158 127 14159
spec 14141 17 14160
spec 14130 5 14161
mp 499 14162 2140
mp 14064 14129 14163
spec 14130 1 14161
mp 654 14165 2140
mp 14056 14164 14166
intro 14167
intro 14168
gen 14169
gen 14170
gen 14171
gen 14172
gen 14173
mp 661 14048 14174
intro 14175
mp 337 2140 2140
intro 14177
intro 14178
mp 354 2140 14179
intro 14180
dne 14181
mp 337 2140 14182
mp 352 2140 2140
intro 14184
intro 14185
mp 354 2140 14186
intro 14187
dne 14188
spec 14059 1 2140
* 458 5
+ 14191 17
= 14192 1
subst 3532 142 348 2140 12967
= 14192 42
= 500 491
spec 66 333 2140
spec 14196 1 14197
refl 339
law 14199
subst 14195 338 347 14198 14200
subst 14193 348 142 14194 14201
mp 340 14190 14202
intro 14203
mp 14061 2140 14204
intro 14205
gen 14206
mp 351 14189 14207
intro 14208
dne 14209
mp 343 14183 14210
intro 14211
intro 14212
gen 14213
gen 14214
gen 14215
gen 14216
mp 642 14176 14217
intro 14218
imp 603 89
all 14220
+ 598 17
= 599 14222
= 6917 3298
imp 14224 12087
spec 12959 17 12960
spec 14225 598 14226
+ 8848 142
= 14228 1
* 593 1
+ 14230 127
+ 8848 127
= 14231 14232
= 695 593
imp 14234 89
all 14235
imp 14236 89
+ 13077 127
= 14238 542
+ 14230 142
= 14240 542
imp 14241 219
imp 14239 14242
imp 11420 14243
= 2250 2619
imp 14245 89
all 14246
imp 14247 89
+ 13193 142
= 14249 549
* 2288 1
+ 14251 394
= 14252 549
imp 14253 219
imp 14250 14254
imp 14248 14255
all 14256
= 2289 2659
imp 14258 89
all 14259
imp 14260 89
+ 13380 394
= 14262 720
* 2619 1
+ 14264 17
= 14265 720
imp 14266 219
imp 14263 14267
imp 14261 14268
all 14269
all 14270
= 592 11979
imp 14272 89
all 14273
imp 14274 89
* 2659 5
+ 14276 127
= 14277 896
* 2659 1
+ 14279 17
= 14280 896
imp 14281 219
imp 14278 14282
imp 14275 14283
all 14284
all 14285
all 14286
all 12891
spec 611 394 2140
spec 14288 142 14289
spec 14287 17 14290
spec 14271 127 14291
spec 14257 1 14292
spec 14244 5 14293
mp 14237 14294 2140
mp 603 14295 2140
mp 600 14296 2140
mp 123 8450 14297
= 2250 2288
imp 14299 89
all 14300
imp 14301 89
= 14228 542
= 14231 542
imp 14304 294
imp 14303 14305
imp 14302 14306
= 2289 2619
imp 14308 89
all 14309
imp 14310 89
+ 13193 394
= 14312 549
+ 14251 142
= 14314 549
imp 14315 219
imp 14313 14316
imp 14311 14317
all 14318
= 2698 2659
imp 14320 89
all 14321
imp 14322 89
+ 13380 542
= 14324 720
imp 14325 14267
imp 14323 14326
all 14327
all 14328
spec 14287 127 14290
spec 14329 17 14330
spec 14319 5 14331
spec 14307 1 14332
mp 597 14333 2140
mp 600 14334 2140
mp 603 14335 2140
mp 219 14298 14336
subst 1399 5 1 14337 4695
subst 1205 1 5 14338 3239
refl 14222
law 14340
subst 14233 5 1 14339 14341
= 1 14238
refl 602
law 14344
subst 14343 602 394 2140 14345
subst 4596 602 14222 14342 14346
subst 14229 394 14222 14347 2140
mp 14223 14227 14348
mp 3639 2140 14349
intro 14350
gen 14351
mp 14221 2140 14352
intro 14353
dne 14354
mp 37 2140 14355
intro 14356
gen 14357
mp 620 2140 14358
intro 14359
dne 14360
intro 14361
mp 628 2140 2140
intro 14363
intro 14364
mp 630 2140 14365
intro 14366
dne 14367
mp 628 14362 14368
intro 14369
mp 317 2140 2140
intro 14371
intro 14372
mp 630 2140 14373
intro 14374
dne 14375
mp 317 14370 14376
intro 14377
mp 631 14378 2140
intro 14379
mp 621 2140 2140
intro 14381
intro 14382
mp 623 2140 14383
intro 14384
dne 14385
mp 621 14380 14386
intro 14387
intro 8353
intro 14389
mp 623 2140 14390
intro 14391
dne 14392
mp 616 14388 14393
intro 14394
mp 624 14395 2140
intro 14396
intro 14397
gen 14398
gen 14399
gen 14400
gen 14401
mp 637 14219 14402
intro 14403
s 14228
+ 14405 1
= 14406 14228
imp 14407 89
all 14408
imp 14409 89
spec 196 599 2140
+ 14238 1
= 14412 14228
imp 14413 89
all 14414
imp 14415 89
= 14406 14238
imp 14417 89
all 14418
imp 14419 89
* 2288 127
+ 14421 394
s 14422
+ 14423 1
+ 8861 142
= 14424 14425
imp 14426 89
all 14427
imp 14428 89
+ 14425 1
= 14430 5
imp 14431 89
all 14432
imp 14433 89
= 14424 5
imp 14435 89
all 14436
imp 14437 89
imp 14434 14438
imp 14429 14439
* 2619 142
+ 14441 542
s 14442
+ 14443 1
= 14444 17
imp 14445 89
all 14446
imp 14447 89
= 14444 5
imp 14449 89
all 14450
imp 14451 89
imp 123 14452
imp 14448 14453
all 14454
s 599
spec 140 14456 2140
spec 14455 602 14457
spec 14440 599 14458
+ 8848 593
+ 14460 1
= 14461 14238
imp 14462 89
all 14463
imp 14464 89
= 14406 14460
imp 14466 89
all 14467
imp 14468 89
+ 14421 2288
= 14424 14470
imp 14471 89
all 14472
imp 14473 89
+ 14470 1
= 14475 5
imp 14476 89
all 14477
imp 14478 89
imp 14479 14438
imp 14474 14480
+ 598 591
spec 14455 14482 14457
spec 14481 602 14483
+ 8848 591
+ 14485 1
= 14486 14460
imp 14487 89
all 14488
imp 14489 89
= 14406 14485
imp 14491 89
all 14492
imp 14493 89
+ 14421 593
= 14424 14495
imp 14496 89
all 14497
imp 14498 89
+ 14495 1
= 14500 5
imp 14501 89
all 14502
imp 14503 89
imp 14504 14438
imp 14499 14505
+ 598 313
spec 14455 14507 14457
spec 14506 14482 14508
= 14456 14507
= 14405 1
imp 14511 14438
spec 125 14456 2140
spec 14512 14507 14513
= 1 14485
addS 598 127
law 14516
refl 14507
law 14518
subst 14515 14507 14456 14517 14519
mp 14510 14514 14520
mp 14494 14509 14521
= 8849 8848
imp 14523 89
all 14524
imp 14525 89
+ 14421 1
= 14527 14421
imp 14528 89
all 14529
imp 14530 89
+ 14421 5
= 14500 14532
imp 14533 89
all 14534
imp 14535 89
imp 2449 14536
imp 14531 14537
+ 14441 1
= 14539 14441
imp 14540 89
all 14541
imp 14542 89
+ 14441 17
+ 14544 1
+ 14441 5
= 14545 14546
imp 14547 89
all 14548
imp 14549 89
imp 123 14550
imp 14543 14551
all 14552
* 2659 394
+ 14554 1
= 14555 127
imp 14556 89
all 14557
imp 14558 89
+ 14554 17
+ 14560 1
= 14561 150
imp 14562 89
all 14563
imp 14564 89
imp 123 14565
imp 14559 14566
all 14567
all 14568
spec 159 598 2140
spec 14569 598 14570
spec 14553 313 14571
spec 14538 591 14572
spec 107 598 2140
mp 14526 14573 14574
mp 597 14575 2140
mp 14490 14522 14576
mp 14469 14484 14577
+ 13077 1
= 14579 14238
imp 14580 89
all 14581
imp 14582 89
= 14461 13077
imp 14584 89
all 14585
imp 14586 89
= 14475 8861
imp 14588 89
all 14589
imp 14590 89
= 8862 5
imp 14592 89
all 14593
imp 14594 89
imp 14595 14479
imp 14591 14596
+ 14441 2619
+ 14598 1
= 14599 17
imp 14600 89
all 14601
imp 14602 89
= 14599 5
imp 14604 89
all 14605
imp 14606 89
imp 123 14607
imp 14603 14608
all 14609
spec 140 14482 2140
spec 14610 601 14611
spec 14597 602 14612
* 593 183
+ 14614 1
= 14615 13077
imp 14616 89
all 14617
imp 14618 89
= 14461 14614
imp 14620 89
all 14621
imp 14622 89
* 2288 313
= 14475 14624
imp 14625 89
all 14626
imp 14627 89
+ 14624 1
= 14629 5
imp 14630 89
all 14631
imp 14632 89
imp 14633 14479
imp 14628 14634
* 591 6
spec 14610 14636 14611
spec 14635 601 14637
= 14482 14636
= 14460 1
imp 14640 14479
spec 125 14482 2140
spec 14641 14636 14642
= 1 14614
mulS 591 5
law 14645
refl 14636
law 14647
subst 14644 14636 14482 14646 14648
mp 14639 14643 14649
mp 14623 14638 14650
= 14629 13193
imp 14652 89
all 14653
imp 14654 89
imp 4528 14655
imp 2691 14656
= 2698 2619
imp 14658 89
all 14659
imp 14660 89
= 10072 13380
imp 14662 89
all 14663
imp 14664 89
imp 123 14665
imp 14661 14666
all 14667
= 4100 127
imp 14669 89
all 14670
imp 14671 89
* 2659 17
+ 14673 1
= 14674 163
imp 14675 89
all 14676
imp 14677 89
imp 123 14678
imp 14672 14679
all 14680
all 14681
spec 172 591 2140
spec 14682 591 14683
spec 14668 6 14684
spec 14657 1 14685
mp 2687 14686 2713
mp 201 14687 2140
mp 14619 14651 14688
mp 14587 14613 14689
= 602 602
spec 14581 17 2140
mp 14691 14692 14345
intro 14693
mp 14583 14690 14694
mp 14465 14578 14695
mp 14420 14459 14696
= 602 599
= 14238 1
imp 14699 14434
spec 125 602 2140
spec 14700 599 14701
= 1 14228
refl 599
law 14704
subst 14703 599 394 2140 14705
subst 14699 394 599 14706 2140
mp 14698 14702 14707
mp 14416 14697 14708
mp 14410 14411 14709
intro 14710
mp 201 14711 10828
intro 14712
dne 14713
intro 14714
intro 14715
intro 14716
gen 14717
gen 14718
gen 14719
gen 14720
gen 14721
gen 14722
mp 612 14404 14723
intro 14724
mp 219 9416 8044
imp 768 136
spec 125 5 2140
spec 14727 1 14728
subst 1205 1 5 2140 3239
mp 119 14729 14730
mp 123 2140 14731
intro 14732
mp 1321 14726 14733
intro 14734
gen 14735
gen 14736
mp 590 14725 14737
intro 14738
+ 5 347
= 14740 142
spec 5633 347 2140
* 5 458
+ 17 14743
= 14744 1
spec 6065 347 6066
subst 14745 348 142 14194 14746
mp 14741 14742 14747
intro 14748
mp 5635 2140 14749
intro 14750
gen 14751
mp 351 14189 14752
intro 14753
dne 14754
intro 14755
gen 14756
gen 14757
gen 14758
gen 14759
mp 587 14739 14760
intro 14761
* 1913 1
* 11595 17
s 14764
= 14763 14765
imp 14766 89
all 14767
imp 14768 89
imp 786 14769
all 14770
imp 14771 89
all 14772
imp 219 398
imp 259 14774
all 14775
* 3722 1
* 878 17
s 14778
= 14777 14779
imp 14780 89
all 14781
imp 14782 89
imp 453 14783
all 14784
imp 14785 89
all 14786
imp 14787 89
imp 14776 14788
imp 389 14789
spec 472 17 2140
spec 14790 5 14791
mp 523 14792 2140
mp 530 14793 2140
+ 11600 127
= 5 14795
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 14068 14800
imp 14801 89
imp 729 13328
imp 713 14803
all 14804
all 14805
imp 14806 89
imp 14802 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
s 14191
* 457 394
+ 14814 17
* 14813 14815
+ 394 14816
= 14817 492
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
imp 490 14822
imp 14823 89
* 11624 127
s 14825
* 11623 549
+ 14827 142
* 14826 14828
+ 549 14829
= 14830 551
imp 14831 89
all 14832
imp 14833 89
imp 14834 89
imp 548 14835
imp 14836 89
imp 558 14837
imp 541 14838
all 14839
all 14840
imp 14841 89
imp 14824 14842
imp 14843 89
s 338
* 332 142
+ 14846 5
* 14845 14847
+ 142 14848
spec 14810 14849 2140
= 25 457
imp 14851 89
all 14852
imp 14853 89
spec 8957 332 8958
= 143 457
imp 14856 89
all 14857
imp 14858 89
imp 2537 136
imp 12842 14860
all 2528
spec 140 5 2140
spec 14862 127 14863
spec 14861 332 14864
mp 5553 14865 2140
+ 862 1
= 14867 457
imp 14868 89
all 14869
imp 14870 89
= 143 862
imp 14872 89
all 14873
imp 14874 89
= 2529 1014
imp 14876 89
all 14877
imp 14878 89
+ 1014 1
= 14880 5
imp 14881 89
all 14882
imp 14883 89
imp 14884 2537
imp 14879 14885
spec 4153 3263 4154
spec 14886 332 14887
= 127 3263
spec 7914 3263 7915
= 1 862
spec 56 127 2140
refl 3263
law 14893
subst 14891 3263 127 14892 14894
mp 14889 14890 14895
mp 14875 14888 14896
= 14880 598
imp 14898 89
all 14899
imp 14900 89
imp 2537 14901
imp 12804 14902
= 246 593
imp 14904 89
all 14905
imp 14906 89
+ 3285 1
= 14908 13077
imp 14909 89
all 14910
imp 14911 89
imp 123 14912
imp 14907 14913
all 14914
= 14908 163
imp 14916 89
all 14917
imp 14918 89
imp 123 14919
imp 523 14920
all 14921
all 14922
spec 172 51 2140
spec 14923 183 14924
spec 14915 127 14925
spec 14903 127 14926
spec 250 17 2140
mp 12800 14927 14928
spec 107 127 2140
mp 9199 14929 14930
mp 14871 14897 14931
mp 14859 14866 14932
mp 14854 14855 14933
mp 490 2140 14934
* 1 14847
+ 14936 142
* 14937 333
+ 14938 5
= 14849 14939
spec 14819 14937 2140
s 500
* 14942 14815
+ 394 14943
* 1 14815
+ 14945 394
* 14946 458
+ 14947 17
= 14944 14948
s 14069
* 11594 542
+ 14951 5
* 14950 14952
+ 542 14953
* 1 14952
+ 14955 542
* 14956 11595
+ 14957 5
= 14954 14958
all 14959
s 14088
* 11623 17
+ 14962 5
* 14961 14963
+ 17 14964
* 1 14963
+ 14966 17
* 14967 11624
+ 14968 5
= 14965 14969
all 14970
all 14971
spec 485 332 2140
spec 14972 142 14973
spec 14960 5 14974
spec 14949 1 14975
mp 14940 14941 14976
intro 14977
mp 14821 14935 14978
intro 14979
mp 14824 2140 14980
= 14131 14829
imp 14982 89
all 14983
imp 14984 89
= 720 13699
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 13698 14990
imp 14991 89
* 914 1
= 14993 5
imp 14994 89
all 14995
imp 14996 89
+ 720 5
= 14998 13699
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 13698 15003
imp 15004 89
imp 14997 15005
imp 14992 15006
+ 14951 127
* 14765 15008
= 184 3996
imp 15010 89
all 15011
imp 15012 89
+ 4001 17
= 896 15014
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 15013 15019
imp 15020 89
* 3996 1
= 15022 5
imp 15023 89
all 15024
imp 15025 89
+ 896 5
= 15027 15014
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15013 15032
imp 15033 89
imp 15026 15034
imp 15021 15035
all 15036
* 898 1
= 15038 5
imp 15039 89
all 15040
imp 15041 89
+ 903 5
= 15043 905
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 902 15048
imp 15049 89
imp 15042 15050
imp 912 15051
all 15052
all 15053
+ 949 5
= 15055 492
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 490 15060
imp 15061 89
imp 504 15062
imp 11713 15063
all 15064
all 15065
all 15066
spec 518 542 2140
spec 15067 394 15068
spec 15054 5 15069
spec 15037 1 15070
spec 15007 15009 15071
mp 558 15072 2140
= 14131 14826
imp 15074 89
all 15075
imp 15076 89
* 2288 549
s 15078
* 15079 142
s 15080
= 14993 15081
imp 15082 89
all 15083
imp 15084 89
* 15081 5
= 14993 15086
imp 15087 89
all 15088
imp 15089 89
imp 15085 15090
= 15022 17
imp 15092 89
all 15093
imp 15094 89
= 15022 69
imp 15096 89
all 15097
imp 15098 89
imp 15095 15099
all 15100
spec 279 1913 2140
spec 15101 14765 15102
spec 15091 15008 15103
* 3696 1
= 15105 15081
imp 15106 89
all 15107
imp 15108 89
imp 2207 15109
spec 15110 5 2140
mp 541 15111 2140
mp 15077 15104 15112
mp 14985 15073 15113
intro 15114
intro 15115
gen 15116
gen 15117
mp 14841 14981 15118
intro 15119
mp 14844 14850 15120
intro 15121
mp 14812 2140 15122
intro 15123
gen 15124
mp 14773 14794 15125
intro 15126
dne 15127
intro 15128
intro 15129
intro 15130
gen 15131
gen 15132
gen 15133
gen 15134
mp 582 14762 15135
intro 15136
mp 490 2140 2140
intro 15138
intro 15139
mp 498 2140 15140
intro 15141
dne 15142
mp 490 2140 15143
mp 496 2140 2140
intro 15145
intro 15146
mp 498 2140 15147
intro 15148
dne 15149
+ 542 17
= 15151 14795
imp 15152 89
all 15153
imp 15154 89
= 14069 17
imp 15156 89
all 15157
+ 549 127
+ 11629 142
= 15159 15160
imp 15161 89
all 15162
imp 15163 89
* 8 11595
+ 15165 127
= 15151 15166
spec 15162 8 2140
* 18 11624
+ 15169 142
= 3298 15170
* 5 11595
+ 15172 127
refl 542
law 15174
subst 4190 542 15173 2140 15175
* 17 11624
+ 15177 142
+ 15178 1
= 15179 15170
* 11624 5
= 1 15181
refl 14069
law 15183
subst 15182 14069 17 2140 15184
subst 1501 17 14069 15185 2976
+ 15178 15181
= 15187 1
* 1 5102
* 5 5102
* 5 394
+ 15191 127
+ 15190 15192
+ 5 15193
+ 5338 15194
+ 15189 15195
+ 1 15196
= 1 15170
= 15170 1
+ 15190 15191
+ 5 15200
+ 5338 15201
+ 15189 15202
+ 1 15203
+ 15204 127
* 5 5168
* 17 5168
+ 15207 6909
+ 17 15208
+ 7051 15209
+ 15206 15210
+ 5 15211
+ 15212 142
= 15213 1
+ 15203 127
+ 1 15215
+ 15211 142
+ 5 15217
= 15218 8
= 15217 1
+ 15202 127
+ 15189 15221
+ 15210 142
+ 15206 15223
+ 15206 1
= 15224 15225
= 15223 1
+ 15201 127
+ 5338 15228
+ 15209 142
+ 7051 15230
+ 7051 1
= 15231 15232
= 15230 1
+ 15200 127
+ 5 15235
+ 15208 142
+ 17 15237
= 15238 25
+ 15208 1
+ 6909 1
+ 15207 15241
= 15240 15242
* 542 549
* 127 15244
+ 15245 5
+ 15246 1
+ 15245 8
= 15247 15248
all 15249
spec 23 15190 2140
spec 15250 15191 15251
spec 15243 127 15252
refl 15236
law 15254
subst 15239 15235 15193 15253 15255
+ 15209 1
+ 17 15240
= 15257 15258
spec 10616 15200 10617
spec 15259 127 15260
subst 15234 15236 15194 15256 15261
refl 15229
law 15263
subst 15233 15228 15194 15262 15264
+ 15210 1
+ 7051 15257
= 15266 15267
+ 7053 5
+ 15269 1
+ 7053 8
= 15270 15271
all 15272
spec 23 5338 2140
spec 15273 15201 15274
spec 15268 127 15275
subst 15227 15229 15195 15265 15276
refl 15222
law 15278
subst 15226 15221 15195 15277 15279
+ 15211 1
+ 15206 15266
= 15281 15282
* 17 15244
+ 15284 5
+ 15285 1
+ 15284 8
= 15286 15287
all 15288
spec 23 15189 2140
spec 15289 15202 15290
spec 15283 127 15291
subst 15220 15222 15196 15280 15292
refl 15216
law 15294
subst 15219 15215 15196 15293 15295
+ 15212 1
+ 5 15281
= 15297 15298
spec 23 1 2140
spec 22 15203 15300
spec 15299 127 15301
subst 15214 15216 15197 15296 15302
= 15170 6917
= 15169 1
+ 5102 394
+ 51 15306
* 13 15307
+ 5168 542
+ 51 15309
* 7748 15310
= 15311 1
+ 15189 5338
+ 1 15313
+ 15314 15201
+ 15206 7051
+ 5 15316
+ 15317 15209
= 15318 1
+ 15313 15201
+ 1 15320
+ 15316 15209
+ 5 15322
= 15323 8
+ 15316 1
+ 15206 15232
= 15325 15326
spec 15289 5338 15290
spec 15327 15201 15328
refl 15321
law 15330
subst 15324 15320 15203 15329 15331
+ 15317 1
+ 5 15325
= 15333 15334
spec 22 15313 15300
spec 15335 15201 15336
subst 15319 15321 15204 15332 15337
* 1 15307
* 5 15307
+ 15339 15340
* 5 15310
* 17 15310
+ 15342 15343
= 15344 1
+ 15314 15340
+ 15317 15343
= 15347 15333
= 15343 1
* 5 15306
+ 10298 15350
* 17 15309
+ 4875 15352
= 15353 1
+ 5 15350
+ 17 15352
= 15356 25
+ 5168 1
* 17 15358
+ 15207 70
= 15359 15360
* 127 8
+ 163 268
= 15362 15363
all 15364
spec 74 5 2140
spec 15365 5102 15366
spec 15361 394 15367
refl 15355
law 15369
subst 15357 15350 15200 15368 15370
+ 1 15352
= 15353 15372
refl 15351
law 15374
subst 15373 10298 5 9022 15375
subst 15354 15355 15201 15371 15376
* 17 246
+ 4875 70
= 15378 15379
spec 15365 51 15366
spec 15380 15306 15381
subst 15349 15351 15201 15377 15382
refl 15346
law 15384
subst 15348 15340 15201 15383 15385
+ 1 15343
= 15344 15387
= 15342 1
* 1 15306
+ 52 15390
* 5 15309
+ 10298 15392
= 15393 1
+ 1 15390
+ 5 15392
= 15396 8
* 5 15358
+ 15206 59
= 15398 15399
spec 73 5102 10309
spec 15400 394 15401
refl 15395
law 15403
subst 15397 15390 15313 15402 15404
+ 1 15392
= 15393 15406
refl 15391
law 15408
subst 15407 52 1 10302 15409
subst 15394 15395 15314 15405 15410
spec 10308 15306 10310
subst 15389 15391 15314 15411 15412
refl 15341
law 15414
subst 15388 15339 15314 15413 15415
subst 15345 15346 15315 15386 15416
* 7748 1
+ 59 70
= 15418 15419
spec 80 1 2140
spec 79 5 15421
spec 15420 15307 15422
subst 15312 15341 15315 15417 15423
subst 15312 15315 15204 15338 15424
* 13 11595
* 7748 11624
= 15427 15418
= 11624 1
+ 15306 51
+ 15309 51
= 15431 1
+ 51 394
+ 5102 15433
+ 5168 246
+ 51 15358
= 15435 15436
+ 15244 8
+ 15244 1
+ 5 15439
= 15438 15440
all 15441
spec 34 5102 2140
spec 15442 51 15443
spec 15437 394 15444
+ 394 51
+ 5102 15446
+ 542 51
+ 5168 15448
= 15449 15358
spec 7404 51 7405
refl 15447
law 15452
subst 15450 15446 15433 15451 15453
+ 15309 1
+ 5168 4142
= 15455 15456
+ 15244 5
+ 15458 1
= 15459 15438
all 15460
spec 23 5102 2140
spec 15461 394 15462
spec 15457 51 15463
subst 15432 15447 15434 15454 15464
subst 15432 15434 15307 15445 15465
s 15306
= 1 15431
+ 15306 0
s 15469
+ 15309 0
s 15471
= 15472 208
add0 15306
law 15474
refl 15470
law 15476
subst 15473 15469 15306 15475 15477
addS 15306 0
law 15479
subst 15432 15470 15467 15478 15480
refl 15430
law 15482
subst 15468 15430 15467 15481 15483
= 11624 208
= 11623 1
* 9987 394
* 15433 542
= 15488 1
+ 394 5102
spec 7404 5102 7405
+ 1014 5102
+ 847 5168
+ 1 5168
= 15493 15494
spec 56 394 2140
refl 15492
law 15497
subst 15495 1014 394 15496 15498
* 15433 1
+ 55 1588
= 15500 15501
spec 10013 142 10014
spec 15502 394 15503
subst 15489 15492 15490 15499 15504
subst 15489 15490 15306 15491 15505
= 11623 6936
= 593 1
spec 7043 51 7044
= 1 15446
= 15446 1
+ 394 0
s 15512
= 15513 208
add0 142
law 15515
refl 10025
law 15517
subst 15514 10024 142 15516 15518
addS 142 0
law 15520
subst 15511 10025 591 15519 15521
refl 10021
law 15523
subst 15510 10021 591 15522 15524
subst 15508 10021 9987 15509 15525
refl 11594
law 15527
subst 15507 591 9987 15526 15528
subst 15486 15487 15306 15506 15529
refl 11595
law 15531
subst 15485 11594 15306 15530 15532
subst 15429 15467 15430 15484 15533
subst 15429 15430 15307 15466 15534
refl 15426
law 15536
subst 15428 11595 15307 15535 15537
= 15169 11629
refl 15165
law 15540
subst 15539 8 13 7770 15541
subst 15305 15426 15308 15538 15542
subst 15305 15308 15204 15425 15543
refl 15166
law 15545
subst 15304 15165 15204 15544 15546
subst 15199 15205 15197 15303 15547
subst 15198 15166 15197 15548 15546
+ 15194 15314
+ 6909 142
+ 15207 15551
+ 17 15552
+ 15553 15317
= 15554 1
+ 5338 15193
+ 15189 15556
+ 1 15557
+ 5 15558
+ 7051 15552
+ 15206 15560
+ 5 15561
+ 17 15562
= 15563 1
+ 5 15557
+ 1 15565
+ 17 15561
+ 5 15567
= 15568 8
= 15567 1
+ 5 15556
+ 15189 15571
+ 17 15560
+ 15206 15573
= 15574 15225
+ 17 15232
+ 7051 25
= 15576 15577
spec 10601 5338 10602
spec 15578 15193 15579
refl 15572
law 15581
subst 15575 15571 15195 15580 15582
+ 17 15225
+ 15206 25
= 15584 15585
spec 10601 15189 10602
spec 15586 15556 15587
subst 15570 15572 15196 15583 15588
refl 15566
law 15590
subst 15569 15565 15196 15589 15591
spec 10601 1 10602
spec 32 15557 15593
subst 15564 15566 15197 15592 15594
+ 15193 15314
+ 5 15596
+ 15552 15317
+ 17 15598
= 15599 25
= 15598 1
+ 5338 15192
+ 15189 15602
+ 1 15603
+ 15190 15604
+ 7051 15551
+ 15206 15606
+ 5 15607
+ 15207 15608
= 15609 1
+ 15190 15603
+ 1 15611
+ 15207 15607
+ 5 15613
= 15614 8
= 15613 1
+ 15190 15602
+ 15189 15617
+ 15207 15606
+ 15206 15619
= 15620 15225
+ 15207 15232
+ 15207 1
+ 7051 15623
= 15622 15624
+ 15245 1
+ 5 15626
= 15248 15627
all 15628
spec 34 15190 2140
spec 15629 5338 15630
spec 15625 15192 15631
refl 15618
law 15633
subst 15621 15617 15556 15632 15634
+ 15207 15225
+ 15206 15623
= 15636 15637
spec 15629 15189 15630
spec 15638 15602 15639
subst 15616 15618 15557 15635 15640
refl 15612
law 15642
subst 15615 15611 15557 15641 15643
+ 15207 8
+ 5 15623
= 15645 15646
spec 15629 1 15630
spec 15647 15603 15648
subst 15610 15612 15558 15644 15649
+ 15192 15314
+ 15190 15651
+ 15551 15317
+ 15207 15653
= 15654 15623
= 15653 1
+ 5338 127
+ 15189 15657
+ 1 15658
+ 15191 15659
+ 7051 142
+ 15206 15661
+ 5 15662
+ 6909 15663
= 15664 1
+ 15191 15658
+ 1 15666
+ 6909 15662
+ 5 15668
= 15669 8
= 15668 1
+ 15191 15657
+ 15189 15672
+ 6909 15661
+ 15206 15674
= 15675 15225
+ 6909 15232
+ 7051 15241
= 15677 15678
+ 6979 8
+ 6979 1
+ 5 15681
= 15680 15682
all 15683
spec 34 15191 2140
spec 15684 5338 15685
spec 15679 127 15686
refl 15673
law 15688
subst 15676 15672 15602 15687 15689
+ 6909 15225
+ 15206 15241
= 15691 15692
spec 15684 15189 15685
spec 15693 15657 15694
subst 15671 15673 15603 15690 15695
refl 15667
law 15697
subst 15670 15666 15603 15696 15698
+ 6909 8
+ 5 15241
= 15700 15701
spec 15684 1 15685
spec 15702 15658 15703
subst 15665 15667 15604 15699 15704
+ 127 15314
+ 15191 15706
+ 142 15317
+ 6909 15708
= 15709 15241
= 15708 1
+ 127 15313
+ 1 15712
+ 142 15316
+ 5 15714
= 15715 8
= 15714 1
+ 127 5338
+ 15189 15718
+ 142 7051
+ 15206 15720
= 15721 15225
spec 6918 5338 6919
refl 15719
law 15724
subst 15722 15718 15657 15723 15725
+ 142 15225
+ 15206 143
= 15727 15728
+ 394 8
+ 5 2529
= 15730 15731
all 15732
spec 34 127 2140
spec 15733 15189 15734
spec 15729 5338 15735
subst 15717 15719 15658 15726 15736
refl 15713
law 15738
subst 15716 15712 15658 15737 15739
+ 142 8
+ 5 143
= 15741 15742
spec 15733 1 15734
spec 15743 15313 15744
subst 15711 15713 15659 15740 15745
refl 15707
law 15747
subst 15710 15706 15659 15746 15748
+ 15551 1
+ 6909 143
= 15750 15751
+ 6979 5
+ 15753 1
= 15754 15680
all 15755
spec 23 15191 2140
spec 15756 127 15757
spec 15752 15314 15758
subst 15656 15707 15660 15749 15759
subst 15656 15660 15604 15705 15760
refl 15652
law 15762
subst 15655 15651 15604 15761 15763
+ 15552 1
+ 15207 15750
= 15765 15766
spec 15250 15192 15251
spec 15767 15314 15768
subst 15601 15652 15605 15764 15769
subst 15601 15605 15558 15650 15770
refl 15597
law 15772
subst 15600 15596 15558 15771 15773
+ 15553 1
+ 17 15765
= 15775 15776
spec 10616 15193 10617
spec 15777 15314 15778
subst 15555 15597 15559 15774 15779
subst 15555 15559 15197 15595 15780
+ 15194 14069
+ 15553 15181
= 15783 15775
= 15181 1
* 15307 1
* 15310 5
= 15787 1
* 15306 1
+ 55 15789
* 15309 5
+ 9657 15791
= 15792 1
+ 1 15789
+ 5 15791
= 15795 8
= 15791 1
+ 5387 1588
* 5168 5
+ 15799 5181
= 15800 1
+ 15189 1588
+ 15206 5181
= 15803 15225
= 4069 6936
spec 66 394 2140
spec 15805 1 15806
refl 15802
law 15808
subst 15804 1588 5338 15807 15809
= 15800 8064
= 15799 1
* 142 5338
* 394 7051
= 15814 1
* 3654 394
* 15191 1
* 5 1588
= 15817 15818
spec 85 142 5456
spec 15819 394 15820
* 1620 394
* 1586 542
= 15823 6936
spec 5339 1 5340
refl 15822
law 15826
subst 15824 1620 3654 15825 15827
= 1 15823
spec 10854 1 10855
spec 5372 394 15830
subst 15829 15822 15813 15831 15827
subst 15815 15822 15816 15828 15832
subst 15815 15816 15189 15821 15833
* 394 5181
= 15835 1588
refl 5388
law 15837
subst 15836 1588 5338 15807 15838
* 5168 1
* 394 4069
= 15840 15841
spec 10854 394 10855
spec 15842 1 15843
subst 15812 5388 15813 15839 15844
subst 15812 15813 15189 15834 15845
refl 15798
law 15847
subst 15811 5387 15189 15846 15848
subst 15801 15802 15313 15810 15849
* 15309 1
+ 15840 4069
= 15851 15852
* 15458 1
* 15244 1
+ 15855 59
= 15854 15856
all 15857
spec 80 5102 2140
spec 15858 394 15859
spec 15853 1 15860
subst 15797 15798 15313 15850 15861
refl 15794
law 15863
subst 15796 15789 15313 15862 15864
+ 1 15791
= 15792 15866
refl 15790
law 15868
subst 15867 55 1 9710 15869
subst 15793 15794 15314 15865 15870
* 15310 1
+ 55 15851
= 15872 15873
spec 10013 15306 10014
spec 15874 1 15875
subst 15788 15790 15314 15871 15876
= 15181 64
subst 15878 11595 15307 15535 15184
subst 15785 15786 15314 15877 15879
refl 15782
law 15881
subst 15784 14069 15314 15880 15882
+ 1 15181
= 15187 15884
= 15178 1
= 15178 6917
= 15177 1
= 15177 70
refl 15172
law 15890
subst 15889 11595 15307 15535 15891
subst 15888 15340 15201 15383 15892
refl 15173
law 15894
subst 15887 15172 15201 15893 15895
subst 15886 15228 15194 15262 15896
+ 15173 14069
refl 15898
law 15899
subst 15885 15173 15194 15897 15900
subst 15188 15782 15550 15883 15901
subst 15188 15550 15197 15781 15902
subst 15188 15197 15166 15549 15903
subst 15180 14069 17 15186 15904
subst 15171 15173 542 15176 15905
mp 15167 15168 15906
intro 15907
mp 15164 2140 15908
intro 15909
gen 15910
mp 15158 2140 15911
intro 15912
dne 15913
mp 15155 2140 15914
intro 15915
gen 15916
mp 495 15150 15917
intro 15918
dne 15919
mp 509 15144 15920
intro 15921
intro 15922
intro 15923
gen 15924
gen 15925
gen 15926
gen 15927
gen 15928
mp 519 15137 15929
intro 15930
* 696 752
+ 127 15932
= 15933 1
* 1 3652
* 17 9039
* 1 15936
+ 17 929
+ 5 15938
+ 15937 15939
+ 5440 15940
+ 15935 15941
+ 64 15942
* 5 752
+ 15944 127
* 15945 591
+ 15946 17
= 1 15947
= 15947 1
+ 15937 15938
+ 5440 15950
+ 15935 15951
+ 64 15952
+ 15953 5
* 5 945
* 127 9085
* 5 15956
+ 127 3650
+ 15957 15958
+ 5343 15959
+ 15955 15960
+ 1069 15961
+ 15962 17
= 15963 1
+ 15952 5
+ 64 15965
+ 15961 17
+ 1069 15967
+ 1069 1
= 15968 15969
= 15967 1
+ 15951 5
+ 15935 15972
+ 15960 17
+ 15955 15974
+ 15955 1
= 15975 15976
= 15974 1
+ 15950 5
+ 5440 15979
+ 15959 17
+ 5343 15981
+ 5343 1
= 15982 15983
= 15981 1
+ 15938 5
+ 15937 15986
+ 15958 17
+ 15957 15988
+ 15957 1
= 15989 15990
= 15988 1
+ 5 929
+ 17 15993
+ 127 25
+ 17 128
= 15995 15996
all 15743
spec 34 17 2140
spec 15998 5 15999
spec 15997 929 16000
+ 929 5
+ 17 16002
+ 3650 17
+ 127 16004
= 16005 128
+ 3650 1
+ 1 3650
= 16007 16008
spec 15 929 2140
spec 16009 5 16010
refl 16003
law 16012
subst 16006 16002 15993 16011 16013
+ 15958 1
+ 127 16007
= 16015 16016
= 7809 15741
all 16018
spec 23 17 2140
spec 16019 929 16020
spec 16017 5 16021
subst 15992 16003 15994 16014 16022
subst 15992 15994 15939 16001 16023
refl 15987
law 16025
subst 15991 15986 15939 16024 16026
+ 15959 1
+ 15957 16015
= 16028 16029
* 142 9180
* 17 16031
+ 16032 5
+ 16033 1
+ 16032 8
= 16034 16035
all 16036
spec 23 15937 2140
spec 16037 15938 16038
spec 16030 5 16039
subst 15985 15987 15940 16027 16040
refl 15980
law 16042
subst 15984 15979 15940 16041 16043
+ 15960 1
+ 5343 16028
= 16045 16046
* 17 5102
+ 16048 5
+ 16049 1
+ 16048 8
= 16050 16051
all 16052
spec 23 5440 2140
spec 16053 15950 16054
spec 16047 5 16055
subst 15978 15980 15941 16044 16056
refl 15973
law 16058
subst 15977 15972 15941 16057 16059
+ 15961 1
+ 15955 16045
= 16061 16062
* 17 5018
+ 16064 5
+ 16065 1
+ 16064 8
= 16066 16067
all 16068
spec 23 15935 2140
spec 16069 15951 16070
spec 16063 5 16071
subst 15971 15973 15942 16060 16072
refl 15966
law 16074
subst 15970 15965 15942 16073 16075
+ 15962 1
+ 1069 16061
= 16077 16078
+ 16002 1
+ 929 8
= 16080 16081
all 16082
spec 23 64 2140
spec 16083 15952 16084
spec 16079 5 16085
subst 15964 15966 15943 16076 16086
= 15947 42
= 15946 1
+ 5440 17
+ 64 16090
* 16091 9985
+ 5343 127
+ 1069 16093
* 16094 9987
= 16095 1
+ 64 15935
+ 16097 15951
+ 1069 15955
+ 16099 1
+ 1069 15976
= 16100 16101
spec 16083 15935 16084
spec 16102 15951 16103
* 64 9985
* 16090 9985
+ 16105 16106
* 1069 9987
* 16093 9987
+ 16108 16109
= 16110 1
+ 16097 16106
+ 16099 16109
= 16113 16100
= 16109 1
+ 5440 15937
+ 16116 15938
+ 5343 15957
+ 16118 1
+ 5343 15990
= 16119 16120
spec 16053 15937 16054
spec 16121 15938 16122
* 5440 9985
* 17 9985
+ 16124 16125
* 5343 9987
* 127 9987
+ 16127 16128
= 16129 1
+ 16116 16125
+ 16118 16128
= 16132 16119
= 16128 1
+ 4875 929
* 127 51
+ 16136 3650
= 16137 16008
refl 16135
law 16139
subst 16138 4875 17 4876 16140
* 127 246
+ 16136 268
= 16142 16143
* 142 8
+ 761 1620
= 16145 16146
all 16147
spec 74 17 2140
spec 16148 51 16149
spec 16144 127 16150
subst 16134 16135 15938 16141 16151
refl 16131
law 16153
subst 16133 16125 15938 16152 16154
+ 1 16128
= 16129 16156
= 16127 1
* 5440 51
* 5440 127
+ 16159 16160
* 5343 51
* 5343 142
+ 16162 16163
= 16164 1
+ 5440 16160
+ 5343 16163
= 16167 15983
= 16163 1
* 929 127
* 1 16170
* 3650 142
* 5 16172
= 16173 59
spec 5508 127 5509
refl 16171
law 16176
subst 16174 16170 15936 16175 16177
* 5343 1
* 5 5506
= 16179 16180
spec 85 929 5456
spec 16181 127 16182
subst 16169 16171 15937 16178 16183
refl 16166
law 16185
subst 16168 16160 15937 16184 16186
+ 1 16163
= 16164 16188
spec 53 5440 2140
refl 16161
law 16191
subst 16189 16159 5440 16190 16192
subst 16165 16166 16116 16187 16193
* 5343 246
+ 16162 16179
= 16195 16196
* 16048 8
* 16048 5
* 16048 1
+ 16199 16200
= 16198 16201
all 16202
spec 74 5440 2140
spec 16203 51 16204
spec 16197 127 16205
subst 16158 16161 16116 16194 16206
refl 16126
law 16208
subst 16157 16124 16116 16207 16209
subst 16130 16131 16117 16155 16210
* 16093 1
+ 16179 268
= 16212 16213
* 16049 1
+ 16200 59
= 16215 16216
all 16217
spec 80 5440 2140
spec 16218 17 16219
spec 16214 9985 16220
subst 16115 16126 16117 16211 16221
subst 16115 16117 15951 16123 16222
refl 16112
law 16224
subst 16114 16106 15951 16223 16225
+ 1 16109
= 16110 16227
= 16108 1
* 64 51
* 64 127
+ 16230 16231
* 1069 51
* 1069 142
+ 16233 16234
= 16235 1
+ 64 16231
+ 1069 16234
= 16238 15969
* 1069 1
* 5 70
= 16240 16241
spec 85 5 5456
spec 16242 127 16243
refl 16237
law 16245
subst 16239 16231 15935 16244 16246
+ 1 16234
= 16235 16248
spec 53 64 2140
refl 16232
law 16251
subst 16249 16230 64 16250 16252
subst 16236 16237 16097 16247 16253
* 1069 246
+ 16233 16240
= 16255 16256
* 929 8
* 929 5
+ 16259 5478
= 16258 16260
all 16261
spec 74 64 2140
spec 16262 51 16263
spec 16257 127 16264
subst 16229 16232 16097 16254 16265
refl 16107
law 16267
subst 16228 16105 16097 16266 16268
subst 16111 16112 16098 16226 16269
* 16094 1
+ 16240 16212
= 16271 16272
* 16002 1
+ 5478 59
= 16274 16275
all 16276
spec 80 64 2140
spec 16277 16090 16278
spec 16273 9985 16279
subst 16096 16107 16098 16270 16280
subst 16096 16098 15953 16104 16281
* 16091 313
* 16094 591
= 16284 16271
refl 16283
law 16286
subst 16285 313 9985 10036 16287
* 1 591
= 15946 16289
= 15945 1
+ 64 5440
+ 16292 17
+ 1069 5343
+ 16294 1
+ 1069 15983
= 16295 16296
spec 16083 5440 16084
spec 16297 17 16298
= 15945 3298
= 15944 1
* 1 15993
* 5 25
+ 1069 59
= 16303 16304
spec 73 5 10309
spec 16305 929 16306
= 15944 59
= 752 1
= 752 42
refl 475
law 16311
subst 16310 378 929 3660 16312
subst 16309 16002 15993 16011 16313
refl 478
law 16315
subst 16308 475 15993 16314 16316
subst 16301 16302 16292 16307 16317
refl 479
law 16319
subst 16300 478 16292 16318 16320
subst 16291 16293 16091 16299 16321
refl 480
law 16323
subst 16290 479 16091 16322 16324
subst 16089 16283 16092 16288 16325
subst 16089 16092 15953 16282 16326
refl 481
law 16328
subst 16088 480 15953 16327 16329
subst 15949 15954 15943 16087 16330
subst 15948 481 15943 16331 16329
+ 15937 15993
+ 5440 16333
+ 15935 16334
+ 64 16335
+ 17 16336
+ 17 3650
+ 15957 16338
+ 5343 16339
+ 15955 16340
+ 1069 16341
+ 127 16342
= 16343 1
+ 17 16335
+ 64 16345
+ 127 16341
+ 1069 16347
= 16348 15969
= 16347 1
+ 17 16334
+ 15935 16351
+ 127 16340
+ 15955 16353
= 16354 15976
= 16353 1
+ 17 16333
+ 5440 16357
+ 127 16339
+ 5343 16359
= 16360 15983
= 16359 1
+ 15937 15994
+ 127 16338
+ 15957 16364
= 16365 15990
refl 16363
law 16367
subst 16366 15994 15939 16001 16368
+ 127 15990
+ 15957 128
= 16370 16371
spec 15998 15937 15999
spec 16372 15993 16373
subst 16362 16363 15940 16369 16374
refl 16358
law 16376
subst 16361 16357 15940 16375 16377
+ 127 15983
+ 5343 128
= 16379 16380
spec 15998 5440 15999
spec 16381 16333 16382
subst 16356 16358 15941 16378 16383
refl 16352
law 16385
subst 16355 16351 15941 16384 16386
+ 127 15976
+ 15955 128
= 16388 16389
spec 15998 15935 15999
spec 16390 16334 16391
subst 16350 16352 15942 16387 16392
refl 16346
law 16394
subst 16349 16345 15942 16393 16395
+ 127 15969
+ 1069 128
= 16397 16398
spec 15998 64 15999
spec 16399 16335 16400
subst 16344 16346 15943 16396 16401
= 15933 128
= 15932 1
+ 1 3105
+ 51 16405
* 16406 15993
+ 5 5060
+ 51 16408
* 16409 16338
= 16410 1
+ 15935 16116
+ 64 16412
+ 15993 16413
+ 15955 16118
+ 1069 16415
+ 16338 16416
= 16417 1
+ 15937 929
+ 5440 16419
+ 15935 16420
+ 64 16421
+ 5 16422
+ 15957 3650
+ 5343 16424
+ 15955 16425
+ 1069 16426
+ 17 16427
= 16428 1
+ 5 16421
+ 64 16430
+ 17 16426
+ 1069 16432
= 16433 15969
= 16432 1
+ 5 16420
+ 15935 16436
+ 17 16425
+ 15955 16438
= 16439 15976
= 16438 1
+ 5 16419
+ 5440 16442
+ 17 16424
+ 5343 16444
= 16445 15983
+ 17 15990
+ 15957 25
= 16447 16448
spec 10601 15937 10602
spec 16449 929 16450
refl 16443
law 16452
subst 16446 16442 16333 16451 16453
+ 17 15983
+ 5343 25
= 16455 16456
spec 10601 5440 10602
spec 16457 16419 16458
subst 16441 16443 16334 16454 16459
refl 16437
law 16461
subst 16440 16436 16334 16460 16462
+ 17 15976
+ 15955 25
= 16464 16465
spec 10601 15935 10602
spec 16466 16420 16467
subst 16435 16437 16335 16463 16468
refl 16431
law 16470
subst 16434 16430 16335 16469 16471
+ 17 15969
+ 1069 25
= 16473 16474
spec 10601 64 10602
spec 16475 16421 16476
subst 16429 16431 16336 16472 16477
+ 929 16413
+ 5 16479
+ 3650 16416
+ 17 16481
= 16482 25
= 16481 1
+ 929 16412
+ 64 16485
+ 3650 16415
+ 1069 16487
= 16488 15969
= 16487 1
+ 929 16116
+ 15935 16491
+ 3650 16118
+ 15955 16493
= 16494 15976
= 16493 1
+ 929 15937
+ 5440 16497
+ 3650 15957
+ 5343 16499
= 16500 15983
spec 16009 15937 16010
refl 16498
law 16503
subst 16501 16497 16419 16502 16504
+ 3650 15983
+ 5343 16007
= 16506 16507
+ 5102 8
+ 5102 1
+ 5 16510
= 16509 16511
all 16512
spec 34 929 2140
spec 16513 5440 16514
spec 16508 15937 16515
subst 16496 16498 16420 16505 16516
refl 16492
law 16518
subst 16495 16491 16420 16517 16519
+ 3650 15976
+ 15955 16007
= 16521 16522
spec 16513 15935 16514
spec 16523 16116 16524
subst 16490 16492 16421 16520 16525
refl 16486
law 16527
subst 16489 16485 16421 16526 16528
+ 3650 15969
+ 1069 16007
= 16530 16531
spec 16513 64 16514
spec 16532 16412 16533
subst 16484 16486 16422 16529 16534
refl 16480
law 16536
subst 16483 16479 16422 16535 16537
+ 16338 1
+ 17 16007
= 16539 16540
spec 10616 929 10617
spec 16541 16413 16542
subst 16418 16480 16423 16538 16543
subst 16418 16423 16336 16478 16544
* 51 15993
* 16405 15993
+ 16546 16547
* 51 16338
* 16408 16338
+ 16549 16550
= 16551 1
+ 15993 16547
+ 16338 16550
= 16554 16539
= 16550 1
+ 15935 15937
+ 16292 16557
+ 15955 15957
+ 16294 16559
= 16560 1
+ 5440 16557
+ 64 16562
+ 5343 16559
+ 1069 16564
= 16565 15969
+ 5343 15976
+ 15955 15983
= 16567 16568
+ 16048 1
+ 5 16570
= 16051 16571
all 16572
spec 34 5440 2140
spec 16573 15935 16574
spec 16569 15937 16575
refl 16563
law 16577
subst 16566 16562 16412 16576 16578
spec 16297 16557 16298
subst 16561 16563 16413 16579 16580
* 3105 15993
+ 16302 16582
* 5 16338
* 5060 16338
+ 16584 16585
= 16586 1
+ 16292 16582
+ 16294 16585
= 16589 16295
= 16585 1
* 3105 5
* 3105 929
+ 16592 16593
* 5060 17
* 5060 3650
+ 16595 16596
= 16597 1
+ 15935 16593
+ 15955 16596
= 16600 15976
= 16596 1
* 127 929
* 1 16603
* 142 3650
* 5 16605
= 16606 59
= 16605 1
* 378 127
* 751 142
= 16610 3654
refl 16609
law 16612
subst 16611 378 929 3660 16613
= 1 16610
* 142 268
= 5427 16616
spec 5373 17 5374
spec 16617 127 16618
subst 16615 16609 16603 16619 16613
subst 16608 16609 16170 16614 16620
subst 16608 16170 15936 16175 16621
refl 16604
law 16623
subst 16607 16603 15936 16622 16624
spec 5455 929 5457
subst 16602 16604 15937 16625 16626
refl 16599
law 16628
subst 16601 16593 15937 16627 16629
+ 1 16596
= 16597 16631
= 16595 1
* 1 163
* 5 161
= 16635 59
refl 16634
law 16637
subst 16636 163 3652 3657 16638
spec 5455 5 5457
subst 16633 16634 15935 16639 16640
refl 16594
law 16642
subst 16632 16592 15935 16641 16643
subst 16598 16599 16557 16630 16644
* 5060 25
+ 16595 5453
= 16646 16647
* 1787 8
* 1787 5
* 1787 1
+ 16650 16651
= 16649 16652
all 16653
spec 74 3105 2140
spec 16654 5 16655
spec 16648 929 16656
subst 16591 16594 16557 16645 16657
refl 16588
law 16659
subst 16590 16582 16557 16658 16660
+ 1 16585
= 16586 16662
refl 16583
law 16664
subst 16663 16302 16292 16307 16665
subst 16587 16588 16558 16661 16666
* 16408 1
+ 59 5453
= 16668 16669
spec 79 3105 15421
spec 16670 15993 16671
subst 16556 16583 16558 16667 16672
subst 16556 16558 16413 16581 16673
refl 16553
law 16675
subst 16555 16547 16413 16674 16676
+ 1 16550
= 16551 16678
= 16549 1
* 51 929
+ 9657 16681
* 51 3650
+ 3285 16683
= 16684 1
+ 5 16681
+ 17 16683
= 16687 25
spec 56 929 2140
refl 16686
law 16690
subst 16688 16681 929 16689 16691
+ 1 16683
= 16684 16693
refl 16682
law 16695
subst 16694 9657 5 10001 16696
subst 16685 16686 15993 16692 16697
* 51 25
+ 3285 55
= 16699 16700
spec 10339 5 10340
spec 16701 929 16702
subst 16680 16682 15993 16698 16703
refl 16548
law 16705
subst 16679 16546 15993 16704 16706
subst 16552 16553 16414 16677 16707
* 16409 1
+ 55 16668
= 16709 16710
spec 10013 16405 10014
spec 16711 15993 16712
subst 16411 16548 16414 16708 16713
subst 16411 16414 16336 16545 16714
* 16406 475
* 16409 752
= 16717 16709
refl 16716
law 16719
subst 16718 475 15993 16314 16720
* 1 752
= 15932 16722
= 696 1
+ 16405 51
+ 16408 51
= 16726 1
+ 51 3105
+ 1 16728
+ 5 246
= 16730 10280
spec 34 1 2140
spec 33 51 16732
spec 16731 3105 16733
+ 3105 51
+ 1 16735
+ 5060 51
+ 5 16737
= 16738 8
+ 5060 1
+ 1 5060
= 16740 16741
spec 15 3105 2140
spec 16742 51 16743
refl 16736
law 16745
subst 16739 16735 16728 16744 16746
+ 16408 1
+ 5 16740
= 16748 16749
spec 22 3105 15300
spec 16750 51 16751
subst 16727 16736 16729 16747 16752
subst 16727 16729 16406 16734 16753
s 16405
= 1 16726
+ 16405 0
s 16757
+ 16408 0
s 16759
= 16760 208
add0 16405
law 16762
refl 16758
law 16764
subst 16761 16757 16405 16763 16765
addS 16405 0
law 16767
subst 16727 16758 16755 16766 16768
refl 16725
law 16770
subst 16756 16725 16755 16769 16771
= 696 208
= 598 1
* 9985 1
* 9987 5
= 16776 1
+ 55 268
+ 9657 761
= 16779 1
+ 1 268
+ 5 761
= 16782 8
refl 16781
law 16784
subst 16783 268 3105 5462 16785
+ 1 761
= 16779 16787
refl 16778
law 16789
subst 16788 55 1 9710 16790
subst 16780 16781 16405 16786 16791
spec 10008 1 10015
subst 16777 16778 16405 16792 16793
= 598 64
refl 318
law 16796
subst 16795 313 9985 10036 16797
subst 16774 16775 16405 16794 16798
refl 474
law 16800
subst 16773 318 16405 16799 16801
subst 16724 16755 16725 16772 16802
subst 16724 16725 16406 16754 16803
refl 476
law 16805
subst 16723 474 16406 16804 16806
subst 16404 16716 16407 16721 16807
subst 16404 16407 16336 16715 16808
refl 477
law 16810
subst 16403 476 16336 16809 16811
subst 15934 16337 15943 16402 16812
subst 15934 15943 481 16332 16813
gen 16814
gen 16815
gen 16816
gen 16817
mp 486 15931 16818
intro 16819
imp 453 14769
all 16821
imp 16822 89
all 16823
imp 16824 89
imp 219 16825
all 16826
spec 16826 1 2140
mp 107 16828 9753
intro 16829
imp 317 14769
all 16831
imp 16832 89
all 16833
imp 16834 89
imp 409 16835
imp 16826 16836
all 16837
imp 3800 464
all 16839
imp 16840 89
all 16841
imp 16842 89
imp 112 16843
ind 16826
s 12851
* 16846 1
* 333 0
s 16848
= 16847 16849
imp 16850 89
all 16851
imp 16852 89
imp 3800 16853
all 16854
spec 16841 0 2140
imp 112 201
imp 10991 16857
spec 4531 0 4532
spec 16858 1 16859
mp 3800 16860 2140
mp 112 16861 6384
mp 195 10884 16862
intro 16863
dne 16864
intro 16865
gen 16866
mp 16855 16856 16867
intro 16868
intro 16869
mp 16844 16845 16870
spec 14028 5 14029
mp 117 16872 14031
mp 409 16873 2140
mp 219 2140 16874
* 11624 17
s 16876
= 14777 16877
imp 16878 89
all 16879
imp 16880 89
imp 3973 16881
all 16882
imp 16883 89
all 16884
imp 16885 89
* 414 5
= 16887 14950
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
all 16892
* 544 5
= 16894 14961
imp 16895 89
all 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 786 16901
imp 9199 16902
imp 13652 16903
imp 2395 16904
imp 12846 3035
imp 259 16906
all 16907
* 715 5
s 14993
= 16909 16910
imp 16911 89
all 16912
imp 16913 89
imp 16914 89
all 16915
imp 16916 89
imp 409 16917
imp 5635 16918
imp 16908 16919
imp 5726 16920
all 16921
imp 393 4189
imp 259 16923
all 16924
* 3681 5
* 1043 1
s 16927
= 16926 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 409 16935
imp 405 16936
imp 16925 16937
imp 5764 16938
all 16939
all 16940
spec 430 127 2140
spec 16941 17 16942
spec 16922 17 16943
spec 16905 5 16944
mp 389 16945 2140
mp 401 16946 2140
mp 3747 16947 3749
mp 6025 16948 2140
* 15079 17
s 16950
= 15105 16951
imp 16952 89
all 16953
imp 16954 89
imp 4047 16955
all 16956
imp 16957 89
all 16958
imp 16959 89
* 3975 1
* 13917 17
s 16962
= 16961 16963
imp 16964 89
all 16965
imp 16966 89
imp 4512 16967
all 16968
imp 16969 89
all 16970
imp 16971 89
* 142 16951
+ 16973 17
* 15079 16974
s 16975
= 15105 16976
imp 16977 89
all 16978
imp 16979 89
imp 4047 16980
all 16981
* 17 14950
+ 16983 1
spec 16970 16984 2140
* 3681 1
= 16986 5
imp 16987 89
all 16988
imp 16989 89
s 15181
* 14826 16991
* 127 16991
+ 16993 5
* 11624 16994
s 16995
= 1 16976
* 15079 1
s 16998
* 142 16999
+ 17000 1
* 15079 17001
s 17002
* 15081 16999
= 17003 17004
* 13917 1
s 17006
* 5 17007
+ 17008 1
* 13917 17009
s 17010
* 13917 5
s 17012
* 17013 17007
= 17011 17014
all 17015
spec 441 11624 2140
spec 17016 127 17017
spec 17005 5 17018
refl 16996
law 17020
subst 16997 16996 16992 17019 17021
imp 3468 89
* 15081 16951
= 15105 17024
imp 17025 89
all 17026
imp 17027 89
* 13917 394
s 17029
= 16986 17030
imp 17031 89
all 17032
imp 17033 89
* 17030 5
= 16986 17035
imp 17036 89
all 17037
imp 17038 89
imp 17034 17039
= 15038 17
imp 17041 89
all 17042
imp 17043 89
= 15038 69
imp 17045 89
all 17046
imp 17047 89
imp 17044 17048
all 17049
* 208 542
s 17051
spec 279 17052 2140
spec 17050 14826 17053
spec 17040 16991 17054
= 16961 17030
imp 17056 89
all 17057
imp 17058 89
imp 2207 17059
spec 17060 1 2140
spec 224 142 9415
spec 281 142 5645
mp 4047 17063 2140
mp 13114 17062 17064
mp 17023 17065 2140
mp 760 17061 17066
mp 15109 17055 17067
mp 17028 2140 17068
intro 17069
* 13917 127
s 17071
* 17030 17072
= 16961 17073
imp 17074 89
all 17075
imp 17076 89
subst 1205 1 142 2140 3239
* 2295 1
= 17079 5
imp 17080 89
all 17081
imp 17082 89
* 16991 14826
= 1 17024
* 15081 1
* 1 15081
= 17086 17087
spec 66 14826 2140
spec 17088 16991 17089
refl 16992
law 17091
subst 17085 16992 17084 17090 17092
* 2256 1
= 17094 16951
imp 17095 89
all 17096
imp 17097 89
= 17079 17072
imp 17099 89
all 17100
imp 17101 89
* 17072 5
= 17079 17103
imp 17104 89
all 17105
imp 17106 89
imp 17102 17107
* 2619 896
s 17109
* 17110 1
= 17111 17
imp 17112 89
all 17113
imp 17114 89
= 17111 69
imp 17116 89
all 17117
imp 17118 89
imp 17115 17119
all 17120
spec 279 2038 2140
spec 17121 16991 17122
spec 17108 14826 17123
* 2038 17
= 17125 16991
spec 17096 17 2140
mp 17126 17127 2140
intro 17128
mp 17098 17124 17129
subst 17083 17084 16992 17093 17130
subst 17077 142 1 17078 17131
mp 17028 2140 17132
intro 17133
mp 17023 17070 17134
intro 17135
dne 17136
subst 16990 16992 16996 17022 17137
intro 17138
gen 17139
mp 16982 16985 17140
intro 17141
mp 16972 2140 17142
intro 17143
gen 17144
mp 16890 2140 17145
intro 17146
dne 17147
mp 16960 2140 17148
intro 17149
gen 17150
mp 16893 16949 17151
intro 17152
dne 17153
mp 16886 2140 17154
intro 17155
gen 17156
mp 16824 16875 17157
intro 17158
dne 17159
intro 17160
intro 17161
gen 17162
mp 16838 16871 17163
mp 16827 16830 17164
intro 17165
intro 17166
gen 17167
gen 17168
mp 473 16820 17169
intro 17170
* 17 9806
+ 17172 5
* 127 17173
s 17174
= 17175 1
* 5 1361
* 1 17177
+ 4767 1069
+ 17178 17179
+ 51 17180
s 378
* 17182 9806
= 1 17183
= 17183 1
+ 51 1069
+ 51 4767
* 17186 17187
+ 51 929
* 17189 9840
= 17190 1
+ 17178 1069
+ 17187 17192
* 5 15936
+ 17194 929
+ 9840 17195
= 17196 1
+ 4767 17192
+ 51 17198
+ 3652 17195
+ 51 17200
= 17201 246
+ 17194 1
+ 3652 17203
+ 3652 1
+ 17194 17205
= 17204 17206
+ 945 8
+ 5 9844
= 17208 17209
all 17210
spec 34 4767 2140
spec 17211 17178 17212
spec 17207 1069 17213
refl 17199
law 17215
subst 17202 17198 17180 17214 17216
+ 9840 1
+ 51 17205
= 17218 17219
spec 10282 4767 10283
spec 17220 17192 17221
subst 17197 17199 17181 17217 17222
* 51 17187
* 1069 17187
+ 17224 17225
* 51 9840
* 929 9840
+ 17227 17228
= 17229 1
+ 17187 17225
+ 9840 17228
= 17232 17218
= 17228 1
+ 1069 17178
+ 1 929
= 930 17236
spec 15 1069 2140
spec 17237 17178 17238
* 1069 4767
+ 16233 17240
* 929 51
* 929 3652
+ 17242 17243
= 17244 1
+ 1069 17240
+ 929 17243
= 17247 930
= 17243 1
* 1 1361
* 5 17250
* 5 9039
* 17 17252
= 17253 1
* 64 1361
spec 16242 1361 16243
* 59 1361
* 69 9039
* 1 9039
= 17258 17259
refl 17257
law 17261
subst 17260 59 64 4770 17262
= 1 17258
spec 5358 1 5359
spec 84 1361 17265
subst 17264 17257 17251 17266 17262
subst 17254 17257 17255 17263 17267
subst 17254 17255 17178 17256 17268
* 17 4767
* 5 17270
* 127 3652
* 17 17272
= 17273 70
= 17272 1
* 4767 17
spec 5485 17 5486
* 70 17
* 163 127
= 17279 3105
refl 17278
law 17281
subst 17280 70 4767 4962 17282
= 1 17279
spec 5357 17 5496
subst 17284 17278 17270 17285 17282
subst 17275 17278 17276 17283 17286
subst 17275 17276 17250 17277 17287
refl 17271
law 17289
subst 17274 17270 17250 17288 17290
spec 7057 4767 7058
subst 17249 17271 17251 17291 17292
subst 17249 17251 17178 17269 17293
refl 17246
law 17295
subst 17248 17240 17178 17294 17296
+ 1 17243
= 17244 17298
spec 53 1069 2140
refl 17241
law 17301
subst 17299 16233 1069 17300 17302
subst 17245 17246 17235 17297 17303
* 929 246
+ 17242 5478
= 17305 17306
* 3650 8
+ 5345 5506
= 17308 17309
all 17310
spec 74 1069 2140
spec 17311 51 17312
spec 17307 4767 17313
subst 17234 17241 17235 17304 17314
subst 17234 17235 17192 17239 17315
refl 17231
law 17317
subst 17233 17225 17192 17316 17318
+ 1 17228
= 17229 17320
= 17227 1
* 51 4767
+ 1233 17323
* 51 3652
+ 1233 17325
= 17326 1
+ 51 17323
+ 51 17325
= 17329 246
spec 56 4767 2140
refl 17328
law 17332
subst 17330 17323 4767 17331 17333
+ 1 17325
= 17326 17335
refl 17324
law 17337
subst 17336 1233 51 10330 17338
subst 17327 17328 17187 17334 17339
spec 10335 4767 10341
subst 17322 17324 17187 17340 17341
refl 17226
law 17343
subst 17321 17224 17187 17342 17344
subst 17230 17231 17193 17319 17345
* 17189 1
+ 55 5478
= 17347 17348
spec 10013 1069 10014
spec 17349 17187 17350
subst 17191 17226 17193 17346 17351
subst 17191 17193 17181 17223 17352
* 17186 432
* 17189 9806
= 17355 17347
= 9806 1
+ 4767 51
+ 1 3652
= 17205 17359
spec 15 4767 2140
spec 17360 51 17361
s 4767
= 1 9843
= 9843 1
+ 4767 0
s 17366
= 9859 208
add0 4767
law 17369
refl 17367
law 17371
subst 17368 17366 4767 17370 17372
addS 4767 0
law 17374
subst 17365 17367 17363 17373 17375
refl 17358
law 17377
subst 17364 17358 17363 17376 17378
= 9806 208
refl 432
law 17381
subst 17380 70 4767 4962 17382
subst 17357 17363 17358 17379 17383
subst 17357 17358 17187 17362 17384
refl 17354
law 17386
subst 17356 432 17187 17385 17387
* 1 9806
= 17183 17389
= 17182 1
+ 1069 51
spec 17237 51 17238
+ 929 51
= 1 17394
= 17394 1
+ 1069 0
s 17397
+ 929 0
s 17399
= 17400 208
add0 1069
law 17402
refl 17398
law 17404
subst 17401 17397 1069 17403 17405
addS 1069 0
law 17407
subst 17396 17398 1070 17406 17408
refl 17392
law 17410
subst 17395 17392 1070 17409 17411
= 17182 208
refl 437
law 17414
subst 17413 69 1069 3108 17415
subst 17391 1070 17392 17412 17416
subst 17391 17392 17186 17393 17417
refl 438
law 17419
subst 17390 437 17186 17418 17420
subst 17185 17354 17188 17388 17421
subst 17185 17188 17181 17353 17422
subst 17184 438 17181 17423 17420
+ 17180 51
+ 3652 929
+ 17194 17426
+ 17427 51
= 17428 1
+ 51 17179
+ 17178 17430
+ 17194 246
+ 51 17203
= 17432 17433
* 17 15956
+ 17435 8
+ 17435 1
+ 5 17437
= 17436 17438
all 17439
spec 34 17178 2140
spec 17440 51 17441
spec 17434 17179 17442
+ 17179 51
+ 17178 17444
+ 17426 51
+ 17194 17446
= 17447 17203
= 17446 1
+ 4767 17186
+ 3652 246
= 17451 17219
spec 17211 51 17212
spec 17452 1069 17453
+ 4767 17392
+ 3652 17394
= 17456 17205
refl 17455
law 17458
subst 17457 17392 17186 17393 17459
+ 17426 1
+ 3652 930
= 17461 17462
+ 945 5
+ 17464 1
= 17465 17208
all 17466
spec 23 4767 2140
spec 17467 1069 17468
spec 17463 51 17469
subst 17449 17455 17450 17460 17470
subst 17449 17450 17430 17454 17471
refl 17445
law 17473
subst 17448 17444 17430 17472 17474
+ 17427 1
+ 17194 17461
= 17476 17477
+ 17435 5
+ 17479 1
= 17480 17436
all 17481
spec 23 17178 2140
spec 17482 17179 17483
spec 17478 51 17484
subst 17429 17445 17431 17475 17485
subst 17429 17431 17181 17443 17486
s 17180
= 1 17428
+ 17180 0
s 17490
+ 17427 0
s 17492
= 17493 208
add0 17180
law 17495
refl 17491
law 17497
subst 17494 17490 17180 17496 17498
addS 17180 0
law 17500
subst 17429 17491 17488 17499 17501
refl 17425
law 17503
subst 17489 17425 17488 17502 17504
= 17175 208
= 17174 1
* 1 1069
+ 17508 5
+ 1 17509
* 17 17510
* 5 929
+ 17512 17
+ 5 17513
* 127 17514
= 17515 1
* 17 17509
+ 70 17517
* 127 17513
+ 163 17519
= 17520 1
+ 4767 17517
+ 3652 17519
= 17523 17205
= 17519 1
* 17 17508
+ 17526 69
* 127 17512
+ 17528 378
= 17529 1
+ 17178 69
+ 17194 378
= 17532 17203
refl 17531
law 17534
subst 17533 69 1069 3108 17535
+ 1 378
= 17529 17537
= 17528 1
* 17 1069
* 1 17540
* 5 16603
= 17542 59
= 16603 1
* 1069 17
spec 7057 17 7058
* 69 17
= 16609 3105
refl 17547
law 17549
subst 17548 69 1069 3108 17550
= 1 16609
spec 7067 17 7068
subst 17552 17547 17540 17553 17550
subst 17544 17547 17545 17551 17554
subst 17544 17545 17177 17546 17555
refl 17541
law 17557
subst 17543 17540 17177 17556 17558
* 4767 1069
spec 5485 1069 5486
* 70 1069
* 163 929
= 17563 5440
refl 17562
law 17565
subst 17564 70 4767 4962 17566
= 1 17563
spec 5357 1069 5496
subst 17568 17562 17526 17569 17566
subst 17539 17562 17560 17567 17570
subst 17539 17560 17541 17561 17571
subst 17539 17541 17178 17559 17572
refl 17527
law 17574
subst 17538 17526 17178 17573 17575
subst 17530 17531 17192 17536 17576
+ 17512 1
* 127 17578
+ 17528 268
= 17579 17580
spec 16148 17508 16149
spec 17581 5 17582
subst 17525 17527 17192 17577 17583
refl 17522
law 17585
subst 17524 17517 17192 17584 17586
+ 1 17519
= 17520 17588
refl 17518
law 17590
subst 17589 70 4767 4962 17591
subst 17521 17522 17198 17587 17592
spec 16148 1 16149
spec 15364 17509 17594
subst 17516 17518 17198 17593 17595
subst 17516 17198 17180 17214 17596
= 17174 268
= 17173 1
+ 17509 1
+ 17513 5
= 17601 1
+ 17508 13
+ 17512 8
+ 5 17578
= 17604 17605
* 17 3650
+ 17607 8
+ 17607 1
+ 5 17609
= 17608 17610
all 17611
spec 34 17508 2140
spec 17612 1 17613
spec 17606 5 17614
+ 17508 8
+ 17512 18
= 17617 17578
refl 17616
law 17619
subst 17618 8 13 7770 17620
+ 17513 1
+ 17512 25
= 17622 17623
+ 17607 5
+ 17625 1
= 17626 17608
all 17627
spec 23 17508 2140
spec 17628 5 17629
spec 17624 1 17630
subst 17602 17616 17603 17621 17631
subst 17602 17603 17510 17615 17632
= 17173 13
= 17172 1
* 5 17187
* 17 9840
= 17637 1
+ 5 17508
spec 6065 17508 6066
* 5 4767
+ 10298 17641
* 17 3652
+ 4875 17643
= 17644 1
+ 5 17641
+ 17 17643
= 17647 25
= 17643 1
* 64 17
spec 16242 17 16243
* 59 17
* 69 127
= 17653 3105
refl 17652
law 17655
subst 17654 59 64 4770 17656
= 1 17653
spec 84 17 17265
subst 17658 17652 17641 17659 17656
subst 17649 17652 17650 17657 17660
subst 17649 17650 17508 17651 17661
refl 17646
law 17663
subst 17648 17641 17508 17662 17664
+ 1 17643
= 17644 17666
refl 17642
law 17668
subst 17667 10298 5 9022 17669
subst 17645 17646 17639 17665 17670
spec 15380 4767 15381
subst 17638 17642 17639 17671 17672
subst 17638 17639 17509 17640 17673
= 17172 70
refl 433
law 17676
subst 17675 432 17187 17385 17677
subst 17635 17636 17509 17674 17678
refl 434
law 17680
subst 17634 433 17509 17679 17681
subst 17599 17600 17510 17633 17682
refl 435
law 17684
subst 17598 434 17510 17683 17685
subst 17507 17511 17180 17597 17686
refl 436
law 17688
subst 17506 435 17180 17687 17689
subst 17176 17488 17425 17505 17690
subst 17176 17425 17181 17487 17691
subst 17176 17181 438 17424 17692
gen 17693
gen 17694
gen 17695
mp 442 17171 17696
intro 17697
* 878 5
* 2038 1
s 17700
= 17699 17701
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
= 58 394
imp 17709 89
all 17710
spec 13651 208 2140
spec 250 1 2140
mp 250 17712 17713
spec 5652 127 5653
+ 208 5
= 17716 17
spec 451 5 2140
+ 6 17
= 17719 1
+ 51 13
+ 183 5
= 1 17722
= 17722 1
+ 3294 5
= 17725 1
+ 51 18
= 17727 246
refl 10280
law 17729
subst 17728 8 13 7770 17730
spec 10717 1 10718
subst 17726 10280 17721 17731 17732
= 17722 13
refl 7
law 17735
subst 17734 6 10009 10771 17736
subst 17724 10279 17721 17733 17737
subst 17723 7 17721 17738 17736
+ 246 5
spec 10281 5 10284
= 17719 42
refl 17716
law 17743
subst 17742 208 246 9717 17744
subst 17720 17740 17721 17741 17745
subst 17720 17721 7 17739 17746
subst 17720 7 17 2140 17747
mp 17717 17718 17748
intro 17749
mp 453 17715 17750
mp 9104 17751 2140
mp 786 17714 17752
* 2271 5
s 17094
= 17754 17755
imp 17756 89
all 17757
imp 17758 89
imp 17759 89
all 17760
imp 17761 89
* 878 1
* 877 877
* 877 17764
s 17765
= 17763 17766
imp 17767 89
all 17768
= 246 877
imp 17770 89
all 17771
imp 17772 89
spec 376 410 2140
= 246 598
imp 17775 89
all 17776
imp 17777 89
imp 259 17778
imp 12804 17779
spec 266 183 2140
spec 17780 394 17781
mp 12800 17782 14928
mp 5726 17783 2140
mp 17773 17774 17784
* 2310 5
s 17079
= 17786 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
all 17792
imp 17793 89
* 591 2270
* 9354 17795
+ 17796 5
* 2271 17797
= 17798 17755
imp 17799 89
all 17800
imp 17801 89
* 313 877
* 8326 17803
+ 17804 1
spec 17792 17805 2140
* 878 17805
* 2038 17804
s 17808
= 17807 17809
spec 17800 17804 2140
= 17798 1
* 878 17804
+ 17813 17763
* 2271 17796
+ 17815 17754
= 17816 1
+ 17813 17766
* 2270 2270
* 2270 17819
s 17820
+ 17815 17821
= 17822 1
* 543 17804
s 17824
+ 17813 17825
* 913 17796
s 17827
+ 17815 17828
= 17829 1
+ 878 543
* 17831 17804
s 17832
+ 2271 913
* 17834 17796
s 17835
* 1 17796
s 17837
= 17836 17838
= 1 2256
= 2256 1
+ 313 183
* 17842 542
s 17843
+ 591 313
* 17845 549
s 17846
= 17847 1
+ 877 543
s 17849
= 1 17834
+ 2271 1
+ 2270 1
s 17853
= 17852 17854
spec 11 877 2140
spec 17855 543 17856
refl 17831
law 17858
subst 17851 17831 17850 17857 17859
= 17847 208
* 17845 1
+ 601 318
= 17862 17863
+ 593 5
* 17865 1
+ 14230 59
= 17866 17867
all 17868
spec 80 313 2140
spec 17869 183 17870
spec 17864 542 17871
refl 17844
law 17873
subst 17861 17843 17849 17872 17874
subst 17848 17850 17831 17860 17875
s 6929
= 2256 17877
+ 313 17
s 17879
= 1 17845
addS 313 17
law 17882
refl 17842
law 17884
subst 17881 17842 17880 17883 17885
= 593 208
+ 591 127
= 1 17888
refl 17879
law 17890
subst 17889 17879 142 2140 17891
refl 591
law 17893
subst 17887 142 17879 17892 17894
subst 15508 17880 17842 17886 17895
refl 2038
law 17897
subst 17878 591 17842 17896 17898
subst 17841 17844 17831 17876 17899
subst 17840 2038 17831 17900 17898
refl 17833
law 17902
subst 17839 17831 2038 17901 17903
+ 17813 17824
s 17905
+ 17815 17827
s 17907
= 17908 208
= 1 17835
* 17834 1
* 2271 1
* 913 1
+ 17912 17913
= 17911 17914
+ 2310 5
* 17916 1
* 2310 1
+ 17918 59
= 17917 17919
all 17920
spec 80 878 2140
spec 17921 543 17922
spec 17915 17804 17923
refl 17832
law 17925
subst 17910 17832 17905 17924 17926
refl 17906
law 17928
subst 17909 17905 17832 17927 17929
addS 17813 17824
law 17931
subst 17830 17906 17833 17930 17932
subst 17830 17833 17809 17904 17933
+ 17815 208
= 17822 17935
= 1 17827
= 17827 1
* 183 8326
* 542 17803
* 17939 17940
* 549 17795
* 1 17942
= 17943 17820
* 313 9354
= 1 17945
= 17945 1
* 313 12863
* 591 9345
= 17949 601
refl 17948
law 17951
subst 17950 12863 542 2140 17952
+ 17512 3652
+ 1069 17954
+ 5 17955
= 1 17949
= 17949 1
+ 5 1069
* 9985 17959
* 9987 15938
= 17961 1
+ 17959 17954
+ 15938 1
+ 17 930
= 17964 17965
spec 10616 1069 10617
spec 17966 17954 17967
* 51 17959
* 127 17959
+ 17969 17970
* 51 15938
* 142 15938
+ 17972 17973
= 17974 1
+ 17959 17970
+ 15938 17973
= 17977 17964
= 17973 1
+ 3652 17512
spec 9846 17512 9847
* 127 1069
+ 163 17982
* 142 929
+ 161 17984
= 17985 1
+ 3652 17982
+ 945 17984
= 17988 9844
= 17984 1
* 5 378
* 17 751
= 17992 70
refl 17991
law 17994
subst 17993 378 929 3660 17995
* 3652 17
spec 5354 17 5360
* 163 17
* 161 127
= 18000 3105
refl 17999
law 18002
subst 18001 163 3652 3657 18003
= 1 18000
spec 5369 17 5375
subst 18005 17999 17982 18006 18003
subst 17990 17999 17997 18004 18007
subst 17990 17997 17991 17998 18008
subst 17990 17991 17512 17996 18009
refl 17987
law 18011
subst 17989 17982 17512 18010 18012
+ 1 17984
= 17985 18014
refl 17983
law 18016
subst 18015 163 3652 3657 18017
subst 17986 17987 17980 18013 18018
* 142 25
+ 161 1620
= 18020 18021
* 394 8
+ 1586 1588
= 18023 18024
all 18025
spec 74 127 2140
spec 18026 5 18027
spec 18022 1069 18028
subst 17979 17983 17980 18019 18029
subst 17979 17980 17954 17981 18030
refl 17976
law 18032
subst 17978 17970 17954 18031 18033
+ 1 17973
= 17974 18035
= 17972 1
* 51 1069
+ 9657 18038
+ 3285 16681
= 18040 1
+ 5 18038
+ 17 16681
= 18043 25
spec 56 1069 2140
refl 18042
law 18046
subst 18044 18038 1069 18045 18047
+ 1 16681
= 18040 18049
refl 18039
law 18051
subst 18050 9657 5 10001 18052
subst 18041 18042 17959 18048 18053
spec 16701 1069 16702
subst 18037 18039 17959 18054 18055
refl 17971
law 18057
subst 18036 17969 17959 18056 18058
subst 17975 17976 17963 18034 18059
spec 10008 17959 10015
subst 17962 17971 17963 18060 18061
subst 17962 17963 17956 17968 18062
* 9985 12863
* 9987 9345
= 18065 10006
= 9345 1
* 3294 5
* 9985 17
= 18069 1
+ 9657 69
+ 3285 378
= 18072 1
+ 5 69
+ 17 378
= 18075 25
refl 18074
law 18077
subst 18076 69 1069 3108 18078
= 18072 17537
refl 18071
law 18081
subst 18080 9657 5 10001 18082
subst 18073 18074 17959 18079 18083
= 16775 16778
spec 10013 17 10014
spec 18085 5 18086
subst 18070 18071 17959 18084 18087
= 9345 4767
refl 12863
law 18090
subst 18089 183 3294 3329 18091
subst 18067 18068 17959 18088 18092
refl 18064
law 18094
subst 18066 12863 17959 18093 18095
* 1 9345
= 17949 18097
subst 18098 313 9985 10036 17952
subst 17958 18064 17960 18096 18099
subst 17958 17960 17956 18063 18100
subst 17957 17948 17956 18101 17952
* 3294 9982
+ 17 945
* 9985 18104
= 18105 1
+ 1069 17512
+ 9982 18107
+ 929 17607
+ 18104 18109
= 18110 1
+ 3652 18107
+ 5 18112
+ 945 18109
+ 17 18114
= 18115 25
= 18114 1
+ 1069 17980
+ 945 17607
+ 929 18119
= 18120 930
refl 18118
law 18122
subst 18121 17980 17954 17981 18123
+ 945 930
+ 929 9844
= 18125 18126
+ 5018 8
+ 5018 1
+ 5 18129
= 18128 18130
all 18131
spec 34 3652 2140
spec 18132 1069 18133
spec 18127 17512 18134
subst 18117 18118 17955 18124 18135
refl 18113
law 18137
subst 18116 18112 17955 18136 18138
+ 18104 1
+ 17 9844
= 18140 18141
spec 10616 3652 10617
spec 18142 18107 18143
subst 18111 18113 17956 18139 18144
* 51 9982
* 17 9982
+ 18146 18147
* 51 18104
* 127 18104
+ 18149 18150
= 18151 1
+ 9982 18147
+ 18104 18150
= 18154 18140
= 18150 1
+ 69 17643
* 127 945
+ 378 18158
= 18159 1
+ 1069 17643
+ 929 18158
= 18162 930
= 18158 1
* 1069 127
spec 7057 127 7058
* 378 142
= 18167 3654
refl 17653
law 18169
subst 18168 69 1069 3108 18170
= 1 18167
spec 7067 127 7068
subst 18172 17653 17643 18173 18170
subst 18164 17653 18165 18171 18174
subst 18164 18165 17512 18166 18175
refl 18161
law 18177
subst 18163 17643 17512 18176 18178
+ 1 18158
= 18159 18180
refl 18157
law 18182
subst 18181 69 1069 3108 18183
subst 18160 18161 18107 18179 18184
* 127 25
+ 378 268
= 18186 18187
spec 16148 5 16149
spec 18188 3652 18189
subst 18156 18157 18107 18185 18190
refl 18153
law 18192
subst 18155 18147 18107 18191 18193
+ 1 18150
= 18151 18195
= 18149 1
+ 9657 17325
* 51 945
+ 3285 18199
= 18200 1
+ 5 17325
+ 17 18199
= 18203 25
spec 56 3652 2140
refl 18202
law 18206
subst 18204 17325 3652 18205 18207
+ 1 18199
= 18200 18209
refl 18198
law 18211
subst 18210 9657 5 10001 18212
subst 18201 18202 9982 18208 18213
spec 16701 3652 16702
subst 18197 18198 9982 18214 18215
refl 18148
law 18217
subst 18196 18146 9982 18216 18218
subst 18152 18153 18108 18194 18219
spec 18085 9982 18086
subst 18106 18148 18108 18220 18221
subst 18106 18108 17956 18145 18222
* 3294 8326
* 9985 9354
= 18225 16775
refl 18224
law 18227
subst 18226 8326 9982 10040 18228
* 1 9354
= 17945 18230
refl 17939
law 18232
subst 18231 183 3294 3329 18233
subst 17947 18224 18103 18229 18234
subst 17947 18103 17956 18223 18235
subst 17947 17956 17948 18102 18236
subst 17947 17948 877 17953 18237
subst 17946 17939 877 18238 18233
* 2270 1
= 18240 17820
= 1 17942
= 17942 1
* 542 313
* 18244 877
* 549 591
* 18246 2270
* 1 2270
= 18247 18248
spec 6930 313 6931
refl 18245
law 18251
subst 18249 18244 877 18250 18252
= 1 18247
* 18246 1
* 549 601
= 18255 18256
spec 6958 313 6959
spec 18257 877 18258
subst 18254 18245 17940 18259 18252
subst 18243 18245 17764 18253 18260
refl 17940
law 18262
subst 18242 17940 17764 18261 18263
refl 17765
law 18265
subst 18241 17764 17940 18264 18266
subst 17944 877 17939 18239 18267
* 9354 1
* 913 18269
* 17945 4095
= 18270 18271
* 3995 59
* 598 4228
= 18273 18274
all 18275
* 8848 59
* 13077 70
= 18277 18278
all 18279
all 18280
spec 384 183 2140
spec 18281 542 18282
spec 18276 8326 18283
spec 18272 17803 18284
subst 17938 17941 17765 18268 18285
refl 17824
law 18287
subst 17937 17824 17765 18286 18288
refl 17818
law 18290
subst 17936 17765 17824 18289 18291
subst 17823 17826 17809 17934 18292
+ 17815 1
= 17816 18294
refl 17814
law 18296
subst 18295 17763 17766 2140 18297
subst 17817 17818 17809 18293 18298
+ 17796 1
* 2271 18300
+ 17815 17912
= 18301 18302
* 2310 8
+ 17786 17918
= 18304 18305
all 18306
spec 74 878 2140
spec 18307 17804 18308
spec 18303 1 18309
subst 17812 17814 17809 18299 18310
mp 17810 17811 18311
intro 18312
mp 17802 17806 18313
intro 18314
mp 17794 2140 18315
intro 18316
gen 18317
mp 17769 17785 18318
intro 18319
dne 18320
mp 17762 2140 18321
intro 18322
gen 18323
mp 17711 17753 18324
intro 18325
dne 18326
mp 17708 2140 18327
intro 18328
gen 18329
mp 408 2140 18330
intro 18331
dne 18332
intro 18333
intro 18334
intro 18335
intro 18336
gen 18337
gen 18338
gen 18339
gen 18340
mp 431 17698 18341
intro 18342
* 751 69
= 18344 1
* 127 83
* 127 69
* 142 18347
= 18348 1
* 127 16241
* 161 163
= 1 18351
spec 5369 70 5375
refl 380
law 18354
subst 18352 380 18350 18353 18355
= 18348 1620
= 18347 1
* 17 163
= 1 18359
= 18359 1
= 18359 70
refl 16241
law 18363
subst 18362 70 4767 4962 18364
subst 18361 17641 17508 17662 18365
subst 18360 16241 17508 18366 18364
* 17 64
= 17982 1
* 1 69
= 17991 59
refl 18370
law 18372
subst 18371 69 1069 3108 18373
* 4767 5
spec 5485 5 5486
* 70 5
= 17999 4767
refl 18377
law 18379
subst 18378 70 4767 4962 18380
= 1 17999
spec 5357 5 5496
subst 18382 18377 18368 18383 18380
subst 18369 18377 18375 18381 18384
subst 18369 18375 18370 18376 18385
subst 18369 18370 17508 18374 18386
= 18347 268
refl 83
law 18389
subst 18388 59 64 4770 18390
subst 18358 18368 17508 18387 18391
subst 18358 17508 16241 18367 18392
refl 18346
law 18394
subst 18357 83 16241 18393 18395
subst 18349 18350 380 18356 18396
spec 16617 59 16618
subst 18345 18346 380 18397 18398
gen 18399
gen 18400
gen 18401
gen 18402
mp 385 18343 18403
intro 18404
* 17 1361
s 18406
= 8313 18407
imp 18408 89
all 18409
imp 18410 89
s 59
* 6 18412
= 18413 371
spec 18409 18412 2140
s 64
* 208 18416
* 1 8830
s 18418
= 18417 18419
* 6 5
s 18421
* 2357 18422
= 18423 1
+ 8830 18418
+ 8830 18425
+ 8830 18426
+ 1 18427
+ 1 18428
+ 1 18429
+ 51 18430
+ 51 18431
* 208 9305
s 18433
* 6 1243
s 18435
= 1 18436
= 18436 1
+ 18431 51
+ 369 370
+ 369 18440
+ 369 18441
+ 5 18442
+ 5 18443
+ 5 18444
+ 51 18445
+ 18446 51
= 18447 1
+ 18430 51
+ 51 18449
+ 18445 51
+ 51 18451
= 18452 246
= 18451 1
+ 51 18429
+ 1 18455
spec 16731 18429 16733
+ 18429 51
+ 1 18458
+ 18444 51
+ 5 18460
= 18461 8
= 18460 1
+ 51 18428
+ 1 18464
spec 16731 18428 16733
+ 18428 51
+ 1 18467
+ 18443 51
+ 5 18469
= 18470 8
= 18469 1
+ 51 18427
+ 1 18473
spec 16731 18427 16733
+ 18427 51
+ 1 18476
+ 18442 51
+ 5 18478
= 18479 8
= 18478 1
+ 51 18426
+ 8830 18482
+ 369 246
= 18484 10403
spec 10394 51 10395
spec 18485 18426 18486
+ 18426 51
+ 8830 18488
+ 18441 51
+ 369 18490
= 18491 1249
= 18490 1
+ 51 18425
+ 8830 18494
spec 18485 18425 18486
+ 18425 51
+ 8830 18497
+ 18440 51
+ 369 18499
= 18500 1249
= 18499 1
+ 51 18418
+ 8830 18503
spec 18485 18418 18486
+ 18418 51
+ 8830 18506
+ 370 51
+ 369 18508
= 18509 1249
+ 370 1
+ 1 370
= 18511 18512
spec 15 18418 2140
spec 18513 51 18514
refl 18507
law 18516
subst 18510 18506 18503 18515 18517
+ 18440 1
+ 369 18511
= 18519 18520
+ 1361 5
+ 18522 1
= 18523 10391
all 18524
spec 23 8830 2140
spec 18525 18418 18526
spec 18521 51 18527
subst 18502 18507 18504 18518 18528
subst 18502 18504 18494 18505 18529
refl 18498
law 18531
subst 18501 18497 18494 18530 18532
+ 18441 1
+ 369 18519
= 18534 18535
spec 18525 18425 18526
spec 18536 51 18537
subst 18493 18498 18495 18533 18538
subst 18493 18495 18482 18496 18539
refl 18489
law 18541
subst 18492 18488 18482 18540 18542
+ 18442 1
+ 369 18534
= 18544 18545
spec 18525 18426 18526
spec 18546 51 18547
subst 18481 18489 18483 18543 18548
subst 18481 18483 18473 18487 18549
refl 18477
law 18551
subst 18480 18476 18473 18550 18552
+ 18443 1
+ 5 18544
= 18554 18555
spec 22 18427 15300
spec 18556 51 18557
subst 18472 18477 18474 18553 18558
subst 18472 18474 18464 18475 18559
refl 18468
law 18561
subst 18471 18467 18464 18560 18562
+ 18444 1
+ 5 18554
= 18564 18565
spec 22 18428 15300
spec 18566 51 18567
subst 18463 18468 18465 18563 18568
subst 18463 18465 18455 18466 18569
refl 18459
law 18571
subst 18462 18458 18455 18570 18572
+ 18445 1
+ 5 18564
= 18574 18575
spec 22 18429 15300
spec 18576 51 18577
subst 18454 18459 18456 18573 18578
subst 18454 18456 18431 18457 18579
refl 18450
law 18581
subst 18453 18449 18431 18580 18582
+ 18446 1
+ 51 18574
= 18584 18585
spec 10282 18430 10283
spec 18586 51 18587
subst 18448 18450 18432 18583 18588
s 18431
= 1 18447
+ 18431 0
s 18592
+ 18446 0
s 18594
= 18595 208
add0 18431
law 18597
refl 18593
law 18599
subst 18596 18592 18431 18598 18600
addS 18431 0
law 18602
subst 18448 18593 18590 18601 18603
refl 18439
law 18605
subst 18591 18439 18590 18604 18606
= 18436 208
= 18435 1
* 246 10273
+ 5 369
+ 5 18611
+ 51 18612
* 10009 18613
= 18614 1
+ 1 18426
+ 10273 18616
+ 5 18441
+ 18613 18618
= 18619 1
+ 10272 18616
+ 51 18621
+ 18612 18618
+ 51 18623
= 18624 246
= 18623 1
+ 10271 18616
+ 1 18627
+ 18611 18618
+ 5 18629
= 18630 8
= 18629 1
+ 8830 18616
+ 1 18633
+ 369 18618
+ 5 18635
= 18636 8
spec 10390 18426 10396
refl 18634
law 18639
subst 18637 18633 18428 18638 18640
+ 18611 1
= 18642 10389
spec 22 8830 15300
spec 18643 18616 18644
subst 18632 18634 18429 18641 18645
refl 18628
law 18647
subst 18631 18627 18429 18646 18648
+ 18612 1
+ 5 18642
= 18650 18651
spec 22 10271 15300
spec 18652 18616 18653
subst 18626 18628 18430 18649 18654
refl 18622
law 18656
subst 18625 18621 18430 18655 18657
+ 18613 1
+ 51 18650
= 18659 18660
spec 10282 10272 10283
spec 18661 18616 18662
subst 18620 18622 18431 18658 18663
* 51 10273
* 1 10273
+ 18665 18666
* 51 18613
* 5 18613
+ 18668 18669
= 18670 1
+ 10273 18666
+ 18613 18669
= 18673 18659
= 18669 1
* 1 10272
+ 52 18676
* 5 18612
+ 10298 18678
= 18679 1
+ 1 18676
+ 5 18678
= 18682 8
= 18678 1
* 1 10271
+ 8830 18685
* 5 18611
+ 369 18687
= 18688 1249
* 5 8
+ 369 59
= 18690 18691
spec 73 1 10309
spec 18692 8830 18693
refl 18686
law 18695
subst 18689 18685 18425 18694 18696
spec 18692 10271 18693
subst 18684 18686 18426 18697 18698
refl 18681
law 18700
subst 18683 18676 18426 18699 18701
+ 1 18678
= 18679 18703
refl 18677
law 18705
subst 18704 52 1 10302 18706
subst 18680 18681 18616 18702 18707
spec 10308 10272 10310
subst 18675 18677 18616 18708 18709
refl 18672
law 18711
subst 18674 18666 18616 18710 18712
+ 1 18669
= 18670 18714
= 18668 1
* 51 10272
+ 1233 18717
* 51 18612
+ 1233 18719
= 18720 1
+ 51 18717
+ 51 18719
= 18723 246
= 18719 1
* 51 10271
+ 55 18726
* 51 18611
+ 9657 18728
= 18729 1
+ 1 18726
+ 5 18728
= 18732 8
= 18728 1
* 51 8830
+ 55 18735
* 51 369
+ 9657 18737
= 18738 1
+ 1 18735
+ 5 18737
= 18741 8
spec 56 8830 2140
refl 18740
law 18744
subst 18742 18735 8830 18743 18745
+ 1 18737
= 18738 18747
refl 18736
law 18749
subst 18748 55 1 9710 18750
subst 18739 18740 10271 18746 18751
spec 10339 1 10340
spec 10338 8830 18753
subst 18734 18736 10271 18752 18754
refl 18731
law 18756
subst 18733 18726 10271 18755 18757
+ 1 18728
= 18729 18759
refl 18727
law 18761
subst 18760 55 1 9710 18762
subst 18730 18731 10272 18758 18763
spec 10338 10271 18753
subst 18725 18727 10272 18764 18765
refl 18722
law 18767
subst 18724 18717 10272 18766 18768
+ 1 18719
= 18720 18770
refl 18718
law 18772
subst 18771 1233 51 10330 18773
subst 18721 18722 10273 18769 18774
spec 10335 10272 10341
subst 18716 18718 10273 18775 18776
refl 18667
law 18778
subst 18715 18665 10273 18777 18779
subst 18671 18672 18617 18713 18780
spec 10012 10273 10348
subst 18615 18667 18617 18781 18782
subst 18615 18617 18431 18664 18783
* 246 9305
* 10009 1243
= 18786 10010
refl 18785
law 18788
subst 18787 9305 10273 10364 18789
* 1 1243
= 18435 18791
refl 18433
law 18793
subst 18792 208 246 9717 18794
subst 18609 18785 18610 18790 18795
subst 18609 18610 18431 18784 18796
refl 18434
law 18798
subst 18608 18433 18431 18797 18799
subst 18438 18590 18439 18607 18800
subst 18438 18439 18432 18589 18801
subst 18437 18434 18432 18802 18799
+ 51 246
+ 51 10271
* 18804 18805
+ 51 10009
+ 51 18611
* 18807 18808
= 18809 1
+ 1 18616
+ 51 18811
+ 18805 18812
+ 5 18618
+ 51 18814
+ 18808 18815
= 18816 1
+ 10271 18812
+ 51 18818
+ 18611 18815
+ 51 18820
= 18821 246
= 18820 1
+ 8830 18812
+ 1 18824
+ 369 18815
+ 5 18826
= 18827 8
= 18826 1
+ 8830 18811
+ 51 18830
+ 369 18814
+ 51 18832
= 18833 246
= 18832 1
spec 10390 18616 10396
subst 18835 18634 18429 18641 18836
refl 18831
law 18838
subst 18834 18830 18429 18837 18839
spec 18485 18811 18486
subst 18829 18831 18455 18840 18841
refl 18825
law 18843
subst 18828 18824 18455 18842 18844
spec 18643 18812 18644
subst 18823 18825 18456 18845 18846
subst 18823 18456 18431 18457 18847
refl 18819
law 18849
subst 18822 18818 18431 18848 18850
+ 18808 1
+ 51 18642
= 18852 18853
spec 10282 10271 10283
spec 18854 18812 18855
subst 18817 18819 18432 18851 18856
* 51 18805
* 246 18805
+ 18858 18859
* 51 18808
* 10009 18808
+ 18861 18862
= 18863 1
+ 18805 18859
+ 18808 18862
= 18866 18852
= 18862 1
+ 1 18425
+ 18805 18869
+ 5 18440
+ 18808 18871
= 18872 1
+ 10271 18869
+ 51 18874
+ 18611 18871
+ 51 18876
= 18877 246
= 18876 1
+ 8830 18869
+ 1 18880
+ 369 18871
+ 5 18882
= 18883 8
spec 10390 18425 10396
refl 18881
law 18886
subst 18884 18880 18616 18885 18887
spec 18643 18869 18644
subst 18879 18881 18811 18888 18889
refl 18875
law 18891
subst 18878 18874 18811 18890 18892
spec 18854 18869 18855
subst 18873 18875 18812 18893 18894
* 1 18805
+ 18858 18896
* 5 18808
+ 18861 18898
= 18899 1
+ 18805 18896
+ 18808 18898
= 18902 18852
= 18898 1
+ 52 18685
+ 10298 18687
= 18906 1
+ 1 18685
+ 5 18687
= 18909 8
refl 18908
law 18911
subst 18910 18685 18425 18694 18912
+ 1 18687
= 18906 18914
refl 18905
law 18916
subst 18915 52 1 10302 18917
subst 18907 18908 18869 18913 18918
spec 10308 10271 10310
subst 18904 18905 18869 18919 18920
refl 18901
law 18922
subst 18903 18896 18869 18921 18923
+ 1 18898
= 18899 18925
= 18861 1
+ 1233 18726
+ 1233 18728
= 18929 1
+ 51 18726
+ 51 18728
= 18932 246
refl 18931
law 18934
subst 18933 18726 10271 18755 18935
= 18929 18759
refl 18928
law 18938
subst 18937 1233 51 10330 18939
subst 18930 18931 18805 18936 18940
spec 10335 10271 10341
subst 18927 18928 18805 18941 18942
refl 18897
law 18944
subst 18926 18858 18805 18943 18945
subst 18900 18901 18870 18924 18946
spec 10012 18805 10348
subst 18868 18897 18870 18947 18948
subst 18868 18870 18812 18895 18949
refl 18865
law 18951
subst 18867 18859 18812 18950 18952
+ 1 18862
= 18863 18954
refl 18860
law 18956
subst 18955 18858 18805 18943 18957
subst 18864 18865 18813 18953 18958
* 18807 1
+ 55 10010
= 18960 18961
spec 10013 246 10014
spec 18962 18805 18963
subst 18810 18860 18813 18959 18964
subst 18810 18813 18432 18857 18965
* 208 1
s 18967
* 18804 18968
* 18807 18422
= 18970 18960
= 18422 1
+ 10271 51
+ 18611 51
= 18974 1
+ 1 10366
spec 16731 8830 16733
+ 1 10411
+ 5 10413
= 18979 8
refl 18978
law 18981
subst 18980 10411 10366 10412 18982
spec 18643 51 18644
subst 18975 18978 18976 18983 18984
subst 18975 18976 18805 18977 18985
s 10271
= 1 18974
+ 10271 0
s 18989
+ 18611 0
s 18991
= 18992 208
add0 10271
law 18994
refl 18990
law 18996
subst 18993 18989 10271 18995 18997
addS 10271 0
law 18999
subst 18975 18990 18987 18998 19000
refl 18973
law 19002
subst 18988 18973 18987 19001 19003
= 18422 208
= 18421 1
* 246 1
* 10009 5
= 19008 1
+ 55 8830
+ 9657 369
= 19011 10300
refl 19010
law 19013
subst 19012 55 1 9710 19014
spec 10012 1 10348
subst 19009 19010 10271 19015 19016
= 18421 64
refl 18967
law 19019
subst 19018 208 246 9717 19020
subst 19006 19007 10271 19017 19021
refl 18968
law 19023
subst 19005 18967 10271 19022 19024
subst 18972 18987 18973 19004 19025
subst 18972 18973 18805 18986 19026
refl 18969
law 19028
subst 18971 18968 18805 19027 19029
* 1 18422
= 18423 19031
s 208
= 2357 1
+ 246 51
+ 10009 51
= 19036 1
+ 51 9688
+ 51 9691
= 19039 246
refl 19038
law 19041
subst 19040 9688 246 9690 19042
spec 10281 51 10284
subst 19037 19038 18804 19043 19044
s 246
= 1 19036
+ 246 0
s 19048
+ 10009 0
s 19050
= 19051 208
add0 246
law 19053
refl 19049
law 19055
subst 19052 19048 246 19054 19056
addS 246 0
law 19058
subst 19037 19049 19046 19057 19059
refl 19035
law 19061
subst 19047 19035 19046 19060 19062
= 2357 208
refl 19033
law 19065
subst 19064 208 246 9717 19066
subst 19034 19046 19035 19063 19067
subst 19034 19035 18804 19045 19068
* 19033 18968
refl 19070
law 19071
subst 19032 19033 18804 19069 19072
subst 18424 18969 18806 19030 19073
subst 18424 18806 18432 18966 19074
subst 18424 18432 18434 18803 19075
subst 18420 208 5 8308 19076
mp 18414 18415 19077
intro 19078
mp 18411 2140 19079
intro 19080
gen 19081
mp 211 8301 19082
intro 19083
dne 19084
intro 19085
gen 19086
mp 377 18405 19087
intro 19088
spec 213 1 2140
mp 207 19090 6452
intro 19091
gen 19092
mp 368 19089 19093
intro 19094
imp 346 89
all 19096
= 14049 17
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 646 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
* 208 5
spec 330 19108 2140
spec 19107 17 19109
imp 654 89
all 19111
imp 19112 89
spec 19111 1 2140
imp 14056 654
* 411 1
+ 19116 5
= 19117 542
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 1032 19122
imp 19123 89
imp 19124 1041
all 19125
= 339 549
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 337 19131
imp 19132 89
= 549 348
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
imp 337 19138
imp 19139 89
imp 19133 19140
all 19141
all 19142
spec 359 127 2140
spec 19143 17 19144
spec 19126 5 19145
spec 19115 1 19146
mp 346 19147 2140
mp 355 19114 19148
intro 19149
mp 19113 2140 19150
intro 19151
gen 19152
mp 19097 19110 19153
intro 19154
dne 19155
gen 19156
gen 19157
gen 19158
mp 366 19095 19159
intro 19160
mp 345 2140 14179
intro 19162
dne 19163
mp 337 2140 19164
mp 343 2140 2140
intro 19166
intro 19167
mp 345 2140 19168
intro 19169
dne 19170
spec 494 1 2140
= 1 14192
subst 19173 339 142 2140 14200
subst 4591 339 348 14201 19174
mp 349 19172 19175
intro 19176
mp 496 2140 19177
intro 19178
gen 19179
mp 342 19171 19180
intro 19181
dne 19182
mp 352 19165 19183
intro 19184
intro 19185
gen 19186
gen 19187
gen 19188
gen 19189
mp 360 19161 19190
intro 19191
= 319 183
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
imp 317 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 329 19202
all 19203
= 8314 0
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 8312 19209
imp 19210 89
imp 19211 89
all 19212
imp 19213 89
ind 329
+ 58 0
= 19216 0
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 250 19221
imp 19222 89
spec 19212 0 2140
mp 250 2140 17713
* 208 0
+ 19226 0
= 19227 0
spec 19218 0 2140
* 6 0
+ 19230 0
= 19231 1
mul0 208
law 19233
add0 19226
law 19235
subst 19232 19226 0 19234 19236
mp 19228 19229 19237
intro 19238
mp 19220 19225 19239
intro 19240
mp 19223 19224 19241
intro 19242
mp 19214 19215 19243
+ 601 5
= 19245 313
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
imp 3973 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
mp 323 2140 2140
intro 19256
intro 19257
mp 325 2140 19258
intro 19259
dne 19260
+ 14230 5
= 19262 591
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 4047 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
= 6 313
imp 19273 89
= 10101 591
imp 19275 89
all 19276
imp 19277 89
+ 601 183
= 19279 313
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 19278 19284
imp 19285 89
spec 19270 6 2140
imp 10758 89
imp 19288 10196
imp 4528 19289
spec 225 6 2140
spec 19290 313 19291
mp 10963 19292 2140
mp 19274 19293 2140
mp 19278 2140 19294
+ 318 6
= 19296 183
spec 19281 1 2140
+ 598 183
= 19299 1
s 319
s 14222
= 19302 208
refl 19301
law 19304
subst 19303 319 17 2140 19305
addS 318 5
law 19307
subst 19300 19301 183 19306 19308
mp 19297 19298 19309
intro 19310
mp 19283 19295 19311
intro 19312
mp 19286 19287 19313
intro 19314
mp 19272 2140 19315
intro 19316
+ 601 0
= 19318 313
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
imp 12804 19323
imp 19324 89
spec 19270 0 2140
spec 250 127 2140
mp 12804 2140 19327
* 313 208
+ 19329 0
= 19330 183
spec 19320 208 2140
+ 14636 0
= 19333 1
+ 318 313
= 14482 1
+ 64 1
+ 64 183
= 19337 19338
= 1 591
= 1 183
refl 6
law 19342
subst 19341 6 313 2140 19343
refl 313
law 19345
subst 19340 313 6 19344 19346
+ 58 6
refl 19348
law 19349
subst 19339 6 313 19347 19350
subst 19336 19296 183 19309 19351
mulS 313 1
law 19353
add0 19329
law 19355
subst 19334 19329 19335 19354 19356
subst 19334 19335 183 19352 19357
mp 19331 19332 19358
intro 19359
mp 19322 19328 19360
intro 19361
mp 19325 19326 19362
intro 19363
mp 19272 2140 19364
intro 19365
mp 19274 19317 19366
intro 19367
dne 19368
mp 19272 2140 19369
intro 19370
gen 19371
mp 322 19261 19372
intro 19373
dne 19374
intro 19375
mp 325 2140 14373
intro 19377
dne 19378
mp 317 19376 19379
mp 19255 2140 19380
intro 19381
gen 19382
mp 328 2140 19383
intro 19384
dne 19385
intro 19386
gen 19387
mp 19204 19244 19388
gen 19389
mp 331 19192 19390
intro 19391
imp 10201 298
imp 259 19393
all 19394
imp 19395 302
imp 19396 89
imp 19397 89
imp 259 19398
imp 19399 89
imp 19400 89
all 19401
imp 19402 89
imp 310 19403
all 19404
imp 1479 298
imp 259 19406
all 19407
imp 19408 215
imp 19409 89
imp 19410 89
imp 259 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
ind 310
= 59 183
imp 19418 89
all 19419
imp 19420 89
imp 1479 19421
imp 259 19422
all 19423
imp 117 89
imp 19424 19425
imp 19426 89
imp 19427 89
imp 250 19428
imp 19429 89
spec 19414 208 2140
= 246 0
imp 19432 89
all 19433
imp 19434 89
spec 196 0 2140
spec 3400 1 3401
spec 3399 0 19437
mp 259 19438 2140
mp 1479 19439 2140
mp 19435 19436 19440
intro 19441
dne 19442
intro 19443
intro 19444
gen 19445
mp 19424 2140 19446
mp 117 19447 14031
intro 19448
mp 19427 19225 19449
intro 19450
mp 19430 19431 19451
intro 19452
mp 19416 19417 19453
= 8 591
imp 19455 89
all 19456
imp 19457 89
imp 19458 298
imp 259 19459
all 19460
imp 19461 3243
imp 19462 89
imp 19463 89
imp 259 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
* 5 183
= 246 19470
imp 19471 89
all 19472
imp 19473 89
* 17 313
= 59 19475
imp 19476 89
all 19477
imp 19478 89
imp 10201 19479
imp 259 19480
all 19481
= 128 19470
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19482 19487
imp 19488 89
imp 19489 89
imp 19474 19490
imp 19491 89
spec 19467 10358 2140
spec 266 1 2140
spec 265 6 19494
mp 259 19495 2140
spec 250 5 2140
mp 8261 19496 19497
mp 19474 2140 19498
imp 19341 89
spec 4860 183 4862
imp 393 446
imp 259 19502
spec 19503 1 2140
mp 259 19504 2140
spec 281 17 5645
spec 224 183 9415
mp 10201 19507 2140
mp 19500 19508 2140
mp 317 19506 19509
mp 294 19505 19510
mp 298 19501 19511
mp 19479 2140 19512
intro 19513
= 64 19470
spec 19477 5 2140
= 4767 19475
subst 1205 1 183 2140 3239
* 1 313
= 318 19519
spec 66 183 2140
spec 19520 5 19521
subst 19517 183 1 19518 19522
mp 19515 19516 19523
intro 19524
mp 19479 2140 19525
intro 19526
mp 19500 19514 19527
intro 19528
dne 19529
intro 19530
intro 19531
gen 19532
mp 19482 2140 19533
= 8 19470
imp 19535 89
all 19536
imp 19537 89
spec 2528 10358 2542
mp 136 19539 2140
spec 289 1 2140
spec 288 6 19541
mp 8261 19542 19497
mp 19538 19540 19543
mp 19486 19534 19544
intro 19545
mp 19489 19499 19546
intro 19547
mp 19492 19493 19548
intro 19549
intro 19550
mp 136 2140 2140
intro 19552
intro 19553
mp 303 2140 19554
intro 19555
dne 19556
mp 136 19551 19557
intro 19558
mp 301 2140 2140
intro 19560
intro 19561
mp 303 2140 19562
intro 19563
dne 19564
mp 301 19559 19565
intro 19566
mp 304 2140 2140
intro 19568
intro 19569
mp 306 2140 19570
intro 19571
dne 19572
mp 304 19567 19573
intro 19574
mp 306 2140 13523
intro 19576
dne 19577
mp 259 19575 19578
intro 19579
mp 307 19580 2140
mp 19469 2140 19581
intro 19582
gen 19583
mp 309 2140 19584
intro 19585
dne 19586
intro 19587
gen 19588
mp 19405 19454 19589
gen 19590
mp 312 19392 19591
intro 19592
+ 4875 1
= 19594 69
imp 19595 89
all 19596
imp 19597 89
= 25 4875
imp 19599 89
all 19600
imp 19601 89
= 128 16136
imp 19603 89
all 19604
imp 19605 89
+ 16136 1
= 19607 5
imp 19608 89
all 19609
imp 19610 89
imp 19611 136
imp 19606 19612
spec 14862 10298 14863
spec 19613 59 19614
= 5 10298
spec 14727 10298 14728
= 1 4875
refl 10298
law 19619
subst 19618 10298 5 9022 19620
mp 19616 19617 19621
mp 19602 19615 19622
= 19607 163
imp 19624 89
all 19625
imp 19626 89
imp 259 19627
imp 3747 19628
= 162 761
imp 19630 89
all 19631
imp 19632 89
imp 123 19633
imp 9199 19634
all 19635
spec 9129 5 9130
spec 19636 51 19637
spec 19629 1 19638
mp 5537 19639 5559
mp 259 19640 2140
mp 19598 19623 19641
intro 19642
gen 19643
gen 19644
mp 290 19593 19645
intro 19646
+ 3297 1
= 19648 9691
imp 19649 89
all 19650
imp 19651 89
= 7809 18
imp 19653 89
all 19654
imp 19655 89
imp 19656 2526
all 19657
spec 181 5 2140
spec 19658 1 19659
spec 179 51 19660
= 184 9691
imp 19662 89
all 19663
imp 19664 89
= 19648 183
imp 19666 89
all 19667
imp 19668 89
+ 3302 1
= 19670 313
imp 19671 89
all 19672
imp 19673 89
= 19670 5
imp 19675 89
all 19676
imp 19677 89
imp 4528 19678
imp 19674 19679
+ 10021 1
= 19681 17
imp 19682 89
all 19683
imp 19684 89
= 19681 5
imp 19686 89
all 19687
imp 19688 89
imp 123 19689
imp 19685 19690
all 19691
spec 140 9691 2140
spec 19692 6 19693
spec 19680 9688 19694
= 9691 6
imp 10760 19678
spec 125 9691 2140
spec 19697 6 19698
subst 19341 6 10009 10771 19343
subst 10760 10009 6 19700 10608
mp 19696 19699 19701
mp 19669 19695 19702
= 7 9691
imp 19704 89
all 19705
imp 19706 89
spec 8946 9688 8951
mp 188 19708 2140
= 208 9688
spec 9683 9688 9684
subst 9692 9688 246 9690 9707
subst 9682 246 9688 19712 9717
mp 19710 19711 19713
mp 19707 19709 19714
mp 19665 19703 19715
mp 19652 19661 19716
intro 19717
gen 19718
gen 19719
mp 283 19647 19720
intro 19721
= 1620 378
imp 19723 89
all 19724
imp 19725 89
* 127 64
= 19727 69
spec 19724 64 2140
* 142 1069
= 19730 1
* 268 5
* 761 17
= 19733 4767
refl 19732
law 19735
subst 19734 268 17 2140 19736
= 1 19733
spec 5468 5 5469
subst 19738 19732 19727 19739 19736
subst 19731 19732 69 19737 19740
mp 19728 19729 19741
intro 19742
mp 19726 2140 19743
intro 19744
gen 19745
mp 271 2140 19746
intro 19747
dne 19748
intro 19749
gen 19750
gen 19751
gen 19752
mp 280 19722 19753
intro 19754
+ 1233 1
= 19756 69
imp 19757 89
all 19758
imp 19759 89
= 19756 5
imp 19761 89
all 19762
imp 19763 89
imp 19764 259
imp 1237 19765
spec 3400 1233 3401
spec 19766 59 19767
= 51 1233
imp 4685 259
spec 125 51 2140
spec 19770 1233 19771
mp 19769 19772 10467
mp 1237 19768 19773
= 19756 163
imp 19775 89
all 19776
imp 19777 89
imp 259 19778
imp 523 19779
= 14908 761
imp 19781 89
all 19782
imp 19783 89
imp 123 19784
imp 389 19785
all 19786
spec 14923 5 14924
spec 19787 51 19788
spec 19780 1 19789
mp 255 19790 2140
mp 259 19791 2140
mp 19760 19774 19792
intro 19793
intro 19794
gen 19795
gen 19796
mp 267 19755 19797
intro 19798
gen 8269
mp 251 19799 19800
intro 19801
= 236 235
= 235 3637
imp 19804 5696
imp 9104 19805
= 3637 236
imp 19807 767
imp 2526 19808
all 19809
spec 241 5 2140
spec 19810 17 19811
spec 19806 1 19812
mp 405 19813 9138
* 127 6
= 1 19815
refl 235
law 19817
subst 19816 235 236 2140 19818
mp 19803 19814 19819
subst 1399 5 17 19820 4695
mp 37 2140 19821
intro 19822
imp 147 3640
imp 2533 3644
all 19825
spec 241 17 2140
spec 19826 5 19827
spec 19824 1 19828
mp 132 19829 2140
mp 237 19830 2140
mp 37 2140 19831
intro 19832
mp 9134 19823 19833
intro 19834
dne 19835
intro 19836
gen 19837
gen 19838
gen 19839
mp 245 19802 19840
intro 19841
= 10358 0
= 142 143
= 1 10024
refl 3307
law 19846
subst 19845 3307 127 6011 19847
subst 19844 0 1 6450 19848
subst 2750 128 17 2140 19849
intro 19850
= 19337 0
= 15969 0
imp 19853 206
spec 233 64 2140
spec 19854 1 19855
+ 1069 5
= 19857 1
= 1 19470
mulS 1 5
law 19860
refl 10358
law 19862
subst 19859 10358 19337 19861 19863
subst 19858 10358 0 2140 19864
mp 19852 19856 19865
mp 206 19851 19866
intro 19867
+ 19815 10358
+ 19815 0
= 19869 19870
+ 1 19470
= 19872 9694
= 19470 0
imp 19873 19874
+ 1 19475
= 19876 13
= 19475 5
imp 19877 19878
all 19879
spec 46 10358 2140
spec 19880 0 19881
spec 19875 19815 19882
* 142 183
+ 19884 19470
= 19885 1
* 128 6
* 7680 183
= 19888 1
* 17 6
* 127 183
= 19891 1
+ 19884 0
= 1 19893
add0 19815
law 19895
refl 19870
law 19897
subst 19894 19870 19815 19896 19898
= 1 19884
refl 19815
law 19901
subst 19900 19815 19890 2140 19902
subst 19892 19815 19870 19899 19903
= 19888 10775
refl 19887
law 19906
subst 19905 128 17 2140 19907
subst 19889 19890 19870 19904 19908
+ 3652 127
+ 64 19910
+ 1 19911
= 1 19888
* 3298 10009
+ 5 142
* 19915 3294
= 19916 1
+ 1 64
+ 19918 19910
+ 17959 1
+ 5 15969
= 19920 19921
spec 22 64 15300
spec 19922 19910 19923
* 1 10009
* 127 10009
+ 19925 19926
* 5 3294
* 142 3294
+ 19928 19929
= 19930 1
+ 19918 19926
+ 17959 19929
= 19933 19920
= 19929 1
+ 127 3652
spec 6918 3652 6919
+ 16136 163
+ 4907 161
= 19939 1
+ 127 163
+ 142 161
= 19942 143
refl 19941
law 19944
subst 19943 163 3652 3657 19945
= 19939 9999
spec 53 127 2140
refl 19938
law 19949
subst 19947 16136 127 19948 19950
subst 19940 19941 19936 19946 19951
* 142 246
+ 4907 1620
= 19953 19954
spec 18026 51 18027
spec 19955 5 19956
subst 19935 19938 19936 19952 19957
subst 19935 19936 19910 19937 19958
refl 19932
law 19960
subst 19934 19926 19910 19959 19961
+ 1 19929
= 19930 19963
= 19928 1
+ 52 64
+ 10298 1069
+ 1 1069
= 19967 19968
refl 19966
law 19970
subst 19969 52 1 10302 19971
spec 10308 5 10310
subst 19965 19966 19918 19972 19973
refl 19927
law 19975
subst 19964 19925 19918 19974 19976
subst 19931 19932 19919 19962 19977
* 19915 1
+ 59 1620
= 19979 19980
spec 79 127 15421
spec 19981 10009 19982
subst 19917 19927 19919 19978 19983
subst 19917 19919 19912 19924 19984
* 3298 6
* 19915 183
= 19987 19979
refl 19986
law 19989
subst 19988 6 10009 10771 19990
spec 6918 1 6919
subst 19905 128 3298 19992 19907
subst 19889 19986 19914 19991 19993
subst 19889 19914 19912 19985 19994
subst 19913 19887 19912 19995 19907
+ 19910 19918
+ 945 142
+ 19998 17959
= 19999 1
+ 64 127
+ 1 20001
+ 3652 20002
+ 1069 142
+ 5 20004
+ 945 20005
= 20006 1
+ 3652 20001
+ 1 20008
+ 945 20004
+ 5 20010
= 20011 8
+ 945 15969
+ 1069 9844
= 20013 20014
spec 18132 64 18133
spec 20015 127 20016
refl 20009
law 20018
subst 20012 20008 19911 20017 20019
spec 18132 1 18133
spec 17210 20001 20021
subst 20007 20009 19912 20020 20022
+ 127 19918
+ 3652 20024
+ 142 17959
+ 945 20026
= 20027 9844
= 20026 1
+ 127 64
+ 1 20030
+ 142 1069
+ 5 20032
= 20033 8
spec 6918 64 6919
refl 20031
law 20036
subst 20034 20030 20001 20035 20037
spec 15743 64 15744
subst 20029 20031 20002 20038 20039
refl 20025
law 20041
subst 20028 20024 20002 20040 20042
+ 19998 1
+ 945 143
= 20044 20045
+ 5018 5
+ 20047 1
= 20048 18128
all 20049
spec 23 3652 2140
spec 20050 127 20051
spec 20046 19918 20052
subst 20000 20025 20003 20043 20053
subst 20000 20003 19912 20023 20054
+ 19910 10358
+ 19998 19470
= 20057 20044
= 19470 1
= 19470 59
subst 20060 6 10009 10771 19863
subst 20059 19925 19918 19974 20061
refl 20056
law 20063
subst 20058 10358 19918 20062 20064
= 19885 19872
= 19884 1
= 19884 1620
subst 20068 6 10009 10771 19902
subst 20067 19926 19910 19959 20069
refl 19869
law 20071
subst 20066 19815 19910 20070 20072
subst 19886 20056 19997 20065 20073
subst 19886 19997 19912 20055 20074
subst 19886 19912 19887 19996 20075
subst 19886 19887 19870 19909 20076
mp 19871 19883 20077
mp 19843 19868 20078
mp 3639 2140 20079
intro 20080
gen 20081
mp 131 2140 20082
intro 20083
dne 20084
intro 20085
intro 20086
gen 20087
gen 20088
gen 20089
mp 242 19842 20090
intro 20091
+ 5 208
= 20093 0
= 208 0
imp 20094 20095
imp 232 20096
all 20097
= 9694 0
imp 20099 6430
ind 232
mp 20100 20101 6446
= 9 0
nz 8
law 20104
s 18
= 20106 1
+ 17 6
= 1 20108
addS 5 1
law 20110
refl 20093
law 20112
subst 20109 20093 9 20111 20113
subst 20107 20093 0 2140 20114
mp 20103 20105 20115
intro 20116
dne 20117
intro 20118
intro 20119
gen 20120
mp 20098 20102 20121
gen 20122
mp 234 20092 20123
intro 20124
spec 8949 1 8950
spec 4530 5 20126
spec 13891 1 13892
mp 123 20128 2140
mp 202 20129 2140
mp 201 20127 20130
mp 219 20131 2140
mp 9595 9596 20132
intro 20133
dne 20134
intro 20135
intro 20136
gen 20137
gen 20138
mp 230 20125 20139
intro 20140
mp 207 19090 2140
spec 1292 1 2140
+ 591 5
= 20144 1
= 1 148
refl 150
law 20147
subst 20146 150 17 2140 20148
subst 1501 17 150 20149 2976
= 20144 143
+ 51 3298
+ 127 208
+ 142 6
= 1 20154
= 20154 1
+ 127 246
+ 142 10009
= 20158 1
+ 51 128
+ 51 7680
= 20161 246
refl 20160
law 20163
subst 20162 128 3298 19992 20164
+ 142 246
+ 51 143
= 20166 20167
spec 15733 51 15734
spec 20168 1 20169
subst 20159 20160 20152 20165 20170
= 20154 143
refl 20153
law 20173
subst 20172 208 246 9717 20174
subst 20156 20157 20152 20171 20175
subst 20155 20153 20152 20176 20174
+ 9985 1
+ 9987 5
= 20179 1
+ 9987 1
= 20181 20167
spec 10282 127 10283
spec 20182 1 20183
subst 20180 20160 20152 20165 20184
= 20144 13
refl 695
law 20187
subst 20186 313 9985 10036 20188
subst 20145 20178 20152 20185 20189
subst 20145 20152 20153 20177 20190
subst 20151 208 5 8308 20191
subst 20145 150 17 20150 20192
mp 4521 20143 20193
intro 20194
mp 1294 2140 20195
intro 20196
gen 20197
mp 211 20142 20198
intro 20199
dne 20200
mp 4524 2140 20201
intro 20202
= 127 128
= 1 3307
refl 3305
law 20206
subst 20205 3305 17 3311 20207
subst 20204 0 1 6450 20208
subst 2910 25 5 2140 20209
mp 37 2140 20210
intro 20211
dne 20212
mp 4524 2140 20213
intro 20214
mp 207 20203 20215
intro 20216
dne 20217
mp 4524 2140 20218
intro 20219
gen 20220
mp 122 2140 20221
intro 20222
dne 20223
intro 20224
intro 20225
gen 20226
gen 20227
mp 226 20141 20228
intro 20229
= 8 183
imp 20231 89
all 20232
imp 20233 89
imp 1160 20234
all 20235
imp 221 20236
all 20237
imp 112 89
imp 20239 1479
all 20240
ind 221
mp 112 2140 6384
intro 20243
dne 20244
intro 20245
gen 20246
mp 20241 20242 20247
spec 189 17 8704
spec 9135 1 2140
imp 665 12826
spec 190 17 2140
spec 20251 1 20252
mp 136 20253 2140
subst 2439 208 5 8308 20254
mp 4524 2140 20255
intro 20256
mp 302 20250 20257
mp 294 20249 20258
subst 19458 208 5 8308 20259
mp 5568 2140 20260
intro 20261
gen 20262
mp 211 20142 20263
intro 20264
dne 20265
mp 20234 2140 20266
intro 20267
spec 112 6 2140
subst 10201 0 1 6450 20269
mp 20234 2140 20270
intro 20271
mp 207 20268 20272
intro 20273
dne 20274
intro 20275
gen 20276
intro 20277
gen 20278
mp 20238 20248 20279
mp 222 20230 20280
intro 20281
imp 20095 89
= 6 208
imp 20284 89
all 20285
imp 20286 89
imp 20283 20287
imp 213 20288
all 20289
imp 6430 89
= 0 208
imp 20292 89
all 20293
imp 20294 89
imp 20291 20295
ind 213
mp 6430 2140 5668
intro 20298
dne 20299
intro 20300
mp 20296 20297 20301
= 208 208
spec 20285 1 2140
refl 208
law 20305
mp 20303 20304 20306
intro 20307
intro 20308
intro 20309
gen 20310
mp 20290 20302 20311
mp 214 20282 20312
intro 20313
mp 201 20127 2140
spec 125 1 2140
spec 124 5 20316
subst 1399 5 1 2140 4695
mp 1205 20317 20318
mp 219 20315 20319
mp 9595 9596 20320
intro 20321
intro 20322
gen 20323
gen 20324
mp 205 20314 20325
intro 20326
nz 1
law 20328
= 20093 6833
+ 1 6
= 20331 9694
= 6 0
imp 20332 20333
+ 1 183
= 20335 13
= 183 5
imp 20336 20337
all 20338
spec 46 208 2140
spec 20339 0 20340
spec 20334 5 20341
= 20108 1
= 1 3305
refl 6833
law 20345
subst 20344 6833 5 6835 20346
subst 17724 5 6833 20347 2140
+ 17 10009
= 20349 1
spec 10597 1 10603
subst 20350 10280 17721 17731 20351
= 20108 25
subst 20353 208 246 9717 20113
subst 20343 16730 17721 20352 20354
subst 20343 17721 7 17739 20355
subst 20343 7 6833 20348 20356
mp 20330 20342 20357
mp 20095 20329 20358
mp 89 2140 20359
intro 20360
gen 20361
mp 194 2140 20362
intro 20363
dne 20364
intro 20365
gen 20366
mp 197 20327 20367
intro 20368
spec 8942 1 2140
+ 313 5
= 20371 208
= 1 150
refl 25
law 20374
subst 20373 25 5 2140 20375
subst 1399 5 25 20376 4695
= 20371 1
+ 51 42
s 25
s 150
= 1 20381
= 20381 1
+ 42 51
+ 7300 51
= 20385 1
+ 1 3294
spec 16731 17 16733
+ 1 3297
+ 5 3302
= 20390 8
refl 20389
law 20392
subst 20391 3297 3294 3301 20393
+ 7300 1
= 20395 10599
spec 22 17 15300
spec 20396 51 20397
subst 20386 20389 20387 20394 20398
subst 20386 20387 20379 20388 20399
s 42
= 1 20385
+ 42 0
s 20403
+ 7300 0
s 20405
= 20406 208
add0 42
law 20408
refl 20404
law 20410
subst 20407 20403 42 20409 20411
addS 42 0
law 20413
subst 20386 20404 20401 20412 20414
refl 20384
law 20416
subst 20402 20384 20401 20415 20417
= 20381 208
refl 20380
law 20420
subst 20419 25 42 7335 20421
subst 20383 20401 20384 20418 20422
subst 20383 20384 20379 20400 20423
subst 20382 20380 20379 20424 20421
+ 9985 5
= 20426 1
+ 51 150
= 20428 246
refl 10596
law 20430
subst 20429 25 42 7335 20431
= 20178 20160
spec 10282 17 10283
spec 20433 1 20434
subst 20427 10596 20379 20432 20435
= 20371 13
refl 184
law 20438
subst 20437 183 3294 3329 20439
subst 20378 10716 20379 20436 20440
subst 20378 20379 20380 20425 20441
subst 20372 25 5 20377 20442
mp 185 20370 20443
intro 20444
mp 8944 2140 20445
intro 20446
gen 20447
mp 122 2140 20448
intro 20449
dne 20450
intro 20451
gen 20452
gen 20453
mp 191 20369 20454
intro 20455
spec 145 1 2140
+ 128 5
= 20458 18
= 7809 128
= 7680 127
imp 20460 20461
= 13047 8
= 13046 5
imp 20463 20464
all 20465
spec 40 128 2140
spec 20466 17 20467
spec 20462 5 20468
+ 7680 17
= 20470 1
+ 1 7300
+ 148 5
= 1 20473
= 20473 1
+ 7599 5
= 20476 1
+ 5 3298
spec 32 127 15593
+ 17 7680
= 20480 25
refl 10599
law 20482
subst 20481 128 3298 19992 20483
+ 7599 1
+ 17 143
= 20485 20486
spec 10616 127 10617
spec 20487 1 20488
subst 20477 10599 20478 20484 20489
subst 20477 20478 20472 20479 20490
= 20473 13
refl 174
law 20493
subst 20492 150 7300 7624 20494
subst 20475 20395 20472 20491 20495
subst 20474 174 20472 20496 20494
+ 3298 5
+ 19915 17
= 20499 1
+ 1 150
+ 5 148
= 20502 8
refl 20501
law 20504
subst 20503 150 7300 7624 20505
+ 19915 1
= 20507 15742
spec 22 127 15300
spec 20508 5 20509
subst 20500 20501 20472 20506 20510
= 20470 42
refl 20458
law 20513
subst 20512 128 3298 19992 20514
subst 20471 20498 20472 20511 20515
subst 20471 20472 174 20497 20516
subst 20471 174 18 2140 20517
mp 20459 20469 20518
mp 129 20457 20519
intro 20520
mp 147 2140 20521
intro 20522
gen 20523
mp 177 2140 20524
intro 20525
dne 20526
intro 20527
gen 20528
gen 20529
gen 20530
mp 182 20456 20531
intro 20532
= 9926 161
imp 20534 89
all 20535
imp 20536 89
= 9938 5321
imp 20538 89
all 20539
imp 20540 89
+ 3652 1620
+ 5321 20542
= 20543 161
spec 20539 20542 2140
+ 945 64
+ 9792 20546
= 20547 3105
= 1 15151
refl 505
law 20550
subst 20549 505 142 2140 20551
subst 3532 142 505 20552 12967
* 15151 5
+ 945 20554
+ 9792 20555
* 15151 1
= 20556 20557
= 1 7680
refl 128
law 20560
subst 20559 128 17 2140 20561
subst 1501 17 128 20562 2976
= 20556 1
+ 3652 5018
+ 5338 20565
+ 64 20566
* 505 128
* 15151 7680
= 1 20569
= 20569 1
+ 5 394
* 20572 3298
+ 17 542
* 20574 19915
= 20575 1
+ 64 3652
+ 5338 5018
+ 20577 20578
+ 1069 945
+ 7051 5028
+ 20580 20581
= 20582 1
+ 3652 20578
+ 64 20584
+ 945 20581
+ 1069 20586
= 20587 15969
+ 945 15232
+ 7051 9844
= 20589 20590
spec 18132 5338 18133
spec 20591 5018 20592
refl 20585
law 20594
subst 20588 20584 20566 20593 20595
+ 20580 1
= 20597 20014
spec 16083 3652 16084
spec 20598 20578 20599
subst 20583 20585 20567 20596 20600
* 5 3298
* 394 3298
+ 20602 20603
* 17 19915
* 542 19915
+ 20605 20606
= 20607 1
+ 20577 20603
+ 20580 20606
= 20610 20597
= 20606 1
+ 1588 5321
+ 5181 9792
= 20614 1
+ 5338 5321
+ 7051 9792
= 20617 15232
spec 15805 127 15806
refl 20616
law 20620
subst 20618 5321 5018 20619 20621
+ 1 9792
= 20614 20623
refl 20613
law 20625
subst 20624 1588 5338 15807 20626
subst 20615 20616 20578 20622 20627
* 542 8
+ 5181 4069
= 20629 20630
spec 8095 1 8096
spec 20631 127 20632
subst 20612 20613 20578 20628 20633
refl 20609
law 20635
subst 20611 20603 20578 20634 20636
+ 1 20606
= 20607 20638
= 20605 1
+ 59 3652
+ 69 945
= 20642 9845
refl 20641
law 20644
subst 20643 59 64 4770 20645
spec 15365 1 15366
spec 72 127 20647
subst 20640 20641 20577 20646 20648
refl 20604
law 20650
subst 20639 20602 20577 20649 20651
subst 20608 20609 20579 20637 20652
* 20574 1
+ 70 4069
= 20654 20655
* 150 1
+ 268 59
= 20657 20658
all 20659
spec 80 5 2140
spec 20660 394 20661
spec 20656 3298 20662
subst 20576 20604 20579 20653 20663
subst 20576 20579 20567 20601 20664
* 20572 128
* 20574 7680
= 20667 20654
refl 20666
law 20669
subst 20668 128 3298 19992 20670
* 1 7680
= 20569 20672
spec 7404 5 7405
refl 20568
law 20675
subst 20673 505 20572 20674 20676
subst 20571 20666 20573 20671 20677
subst 20571 20573 20567 20665 20678
subst 20570 20568 20567 20679 20676
+ 5338 3652
+ 64 20681
+ 5018 20682
+ 7051 945
+ 1069 20684
+ 5028 20685
= 20686 1
+ 5018 20681
+ 64 20688
+ 5028 20684
+ 1069 20690
= 20691 15969
= 20690 1
+ 5018 3652
+ 5338 20694
+ 5028 945
+ 7051 20696
= 20697 15232
+ 5028 1
+ 1 5028
= 20699 20700
spec 15 5018 2140
spec 20701 3652 20702
refl 20695
law 20704
subst 20698 20694 20565 20703 20705
+ 5028 15232
+ 7051 20699
= 20707 20708
+ 5131 8
+ 5131 1
+ 5 20711
= 20710 20712
all 20713
spec 34 5018 2140
spec 20714 5338 20715
spec 20709 3652 20716
subst 20693 20695 20566 20706 20717
refl 20689
law 20719
subst 20692 20688 20566 20718 20720
+ 5028 15969
+ 1069 20699
= 20722 20723
spec 20714 64 20715
spec 20724 20681 20725
subst 20687 20689 20567 20721 20726
* 505 1
+ 3652 20728
+ 5018 20729
+ 5028 20555
= 20731 20699
= 20555 1
+ 64 5338
+ 3652 20734
+ 1069 7051
+ 945 20736
= 20737 1
+ 3652 5338
+ 64 20739
+ 945 7051
+ 1069 20741
= 20742 15969
spec 9846 5338 9847
refl 20740
law 20745
subst 20743 20739 20681 20744 20746
spec 20015 5338 20016
subst 20738 20740 20682 20747 20748
= 20555 9844
= 20554 1
* 20572 1
* 20574 5
= 20753 1
+ 59 1588
+ 69 5181
= 20756 1
+ 64 1588
+ 1069 5181
= 20759 15969
refl 20758
law 20761
subst 20760 1588 5338 15807 20762
= 20756 8064
refl 20755
law 20765
subst 20764 59 64 4770 20766
subst 20757 20758 20734 20763 20767
spec 20656 1 20662
subst 20754 20755 20734 20768 20769
= 20554 64
refl 20728
law 20772
subst 20771 505 20572 20674 20773
subst 20751 20752 20734 20770 20774
refl 20729
law 20776
subst 20750 20728 20734 20775 20777
subst 20733 20735 20682 20749 20778
refl 20730
law 20780
subst 20732 20729 20682 20779 20781
+ 1 20555
= 20556 20783
+ 5321 20729
refl 20785
law 20786
subst 20784 5321 5018 20619 20787
subst 20564 20730 20683 20782 20788
subst 20564 20683 20567 20727 20789
subst 20564 20567 20568 20680 20790
subst 20558 128 17 20563 20791
subst 20548 505 142 20553 20792
mp 20544 20545 20793
intro 20794
mp 20541 2140 20795
intro 20796
gen 20797
mp 131 2140 20798
intro 20799
dne 20800
mp 20537 2140 20801
intro 20802
gen 20803
mp 146 2140 20804
intro 20805
dne 20806
intro 20807
intro 20808
gen 20809
gen 20810
gen 20811
gen 20812
mp 173 20533 20813
intro 20814
+ 394 127
+ 20816 1
= 20817 148
imp 20818 89
all 20819
imp 20820 89
+ 542 142
+ 20822 1
= 20823 20816
imp 20824 89
all 20825
imp 20826 89
+ 20816 8
= 20828 148
spec 20825 8 2140
+ 20822 18
= 20831 3298
+ 15151 1
= 20831 20833
= 20831 1
+ 127 394
+ 5 20836
+ 1 20837
+ 505 128
+ 15151 7680
= 1 20840
= 20840 1
+ 20572 3298
+ 20574 19915
= 20844 1
+ 1 20836
+ 5 20846
spec 32 20836 15593
+ 394 3298
+ 5 20849
+ 542 19915
+ 17 20851
= 20852 25
= 20851 1
+ 1 20816
+ 5 20822
= 20856 8
spec 7404 127 7405
refl 20855
law 20859
subst 20857 20816 20836 20858 20860
+ 549 8
+ 5 7533
= 20862 20863
all 20864
spec 34 394 2140
spec 20865 1 20866
spec 7291 127 20867
subst 20854 20855 20846 20861 20868
refl 20850
law 20870
subst 20853 20849 20846 20869 20871
+ 20574 1
+ 17 4142
= 20873 20874
spec 10616 394 10617
spec 20875 3298 20876
subst 20845 20850 20847 20872 20877
subst 20845 20847 20838 20848 20878
+ 20572 128
+ 20574 7680
= 20881 20873
refl 20880
law 20883
subst 20882 128 3298 19992 20884
+ 1 7680
= 20840 20886
refl 20839
law 20888
subst 20887 505 20572 20674 20889
subst 20842 20880 20843 20885 20890
subst 20842 20843 20838 20879 20891
subst 20841 20839 20838 20892 20889
+ 20836 13
+ 142 542
+ 20895 7748
= 20896 1
+ 1 20572
+ 127 20898
+ 5 20574
+ 142 20900
= 20901 1
+ 127 20572
+ 1 20903
+ 142 20574
+ 5 20905
= 20906 8
+ 142 25
= 20908 20486
spec 15733 5 15734
spec 20909 394 20910
refl 20904
law 20912
subst 20907 20903 20837 20911 20913
spec 15743 20572 15744
subst 20902 20904 20838 20914 20915
+ 394 13
+ 127 20917
+ 542 7748
+ 142 20919
= 20920 143
= 20919 1
+ 1 505
+ 5 15151
= 20924 8
refl 20923
law 20926
subst 20925 505 20572 20674 20927
spec 7291 5 20867
subst 20922 20923 20898 20928 20929
refl 20918
law 20931
subst 20921 20917 20898 20930 20932
+ 20895 1
+ 142 4142
= 20934 20935
= 7820 15730
all 20937
spec 23 127 2140
spec 20938 394 20939
spec 20936 13 20940
subst 20897 20918 20899 20933 20941
subst 20897 20899 20838 20916 20942
+ 20836 8
+ 20895 18
= 20945 20934
refl 20944
law 20947
subst 20946 8 13 7770 20948
+ 1 18
= 20831 20950
refl 20828
law 20952
subst 20951 20816 20836 20858 20953
subst 20835 20944 20894 20949 20954
subst 20835 20894 20838 20943 20955
subst 20835 20838 20839 20893 20956
subst 20834 128 17 20563 20957
subst 20832 505 142 20553 20958
mp 20829 20830 20959
intro 20960
mp 20827 2140 20961
intro 20962
gen 20963
mp 131 2140 20964
intro 20965
dne 20966
mp 20821 2140 20967
intro 20968
gen 20969
mp 146 2140 20970
intro 20971
dne 20972
intro 20973
intro 20974
gen 20975
gen 20976
gen 20977
gen 20978
mp 160 20815 20979
intro 20980
= 15741 17
spec 9119 8 2140
+ 394 18
= 20984 1
= 20984 13
= 1 13046
subst 20987 7680 127 2140 13187
subst 3468 127 7680 20988 12267
+ 1 19915
+ 13046 5
= 1 20991
= 20991 1
+ 13371 5
= 20994 1
+ 5 6917
spec 32 142 15593
+ 17 505
= 20998 25
spec 7043 1 7044
refl 15742
law 21001
subst 20999 143 6917 21000 21002
+ 13371 1
+ 17 2529
= 21004 21005
spec 10616 142 10617
spec 21006 1 21007
subst 20995 15742 20996 21003 21008
subst 20995 20996 20990 20997 21009
= 20991 13
spec 7043 5 7044
refl 7809
law 21013
subst 21011 7680 19915 21012 21014
subst 20993 20507 20990 21010 21015
subst 20992 7809 20990 21016 21014
+ 142 13
+ 394 7748
= 21019 1
+ 5 13046
= 21021 8
refl 20886
law 21023
subst 21022 7680 19915 21012 21024
spec 7292 1 7293
spec 15732 5 21026
subst 21020 20886 20990 21025 21027
= 20984 2529
refl 15741
law 21030
subst 21029 8 13 7770 21031
subst 20985 21018 20990 21028 21032
subst 20985 20990 7809 21017 21033
subst 20986 7680 127 20989 21034
subst 20985 128 17 20563 21035
mp 20982 20983 21036
intro 21037
mp 9121 2140 21038
intro 21039
gen 21040
mp 131 2140 21041
intro 21042
dne 21043
mp 2526 2140 21044
intro 21045
gen 21046
mp 131 2140 21047
intro 21048
dne 21049
intro 21050
intro 21051
gen 21052
gen 21053
gen 21054
mp 141 20981 21055
intro 21056
= 6833 1
spec 121 0 2140
= 3305 1
subst 21060 5 1 2140 6835
mp 21058 21059 21061
intro 21062
intro 21063
gen 21064
gen 21065
mp 126 21057 21066
intro 21067
= 9688 208
spec 115 51 2140
= 1 6
subst 21071 208 246 9717 20306
subst 9693 246 208 21072 9690
mp 21069 21070 21073
intro 21074
gen 21075
mp 118 21068 21076
intro 21077
spec 110 1 2140
mp 3 21079 6129
intro 21080
gen 21081
mp 113 21078 21082
intro 21083
= 9694 1
spec 105 0 2140
mp 21085 21086 9699
intro 21087
gen 21088
mp 108 21084 21089
intro 21090
* 1 0
= 21092 0
spec 100 0 2140
mul0 1
law 21095
mp 21093 21094 21096
intro 21097
gen 21098
mp 103 21091 21099
intro 21100
spec 95 1 2140
mp 56 21102 9710
intro 21103
gen 21104
mp 98 21101 21105
intro 21106
spec 90 51 2140
mp 53 21108 10302
intro 21109
gen 21110
mp 93 21107 21111
intro 21112
* 69 208
* 17 236
= 21114 21115
imp 84 21116
all 21117
* 59 0
* 5 21092
= 21119 21120
ind 84
* 69 0
= 21123 1
= 5999 70
= 1 6432
refl 21092
law 21127
subst 21126 21092 0 21096 21128
refl 6432
law 21130
subst 21125 0 21092 21129 21131
= 1 5999
mul0 5
law 21134
subst 21133 6432 0 21135 21131
subst 3627 6432 21120 21132 21136
mul0 59
law 21138
subst 21124 0 21120 21137 21139
mp 21121 21122 21140
* 378 6
= 21142 1
+ 82 69
* 378 5
+ 21145 378
= 21146 1
+ 83 69
+ 18347 378
= 21149 1
+ 59 5
* 17 21151
+ 69 17
* 127 21153
= 21154 268
= 1 19890
mulS 5 1
law 21157
refl 236
law 21159
subst 21156 236 21151 21158 21160
refl 21152
law 21162
subst 21155 21151 236 21161 21163
= 1 21154
* 127 818
+ 18347 268
= 21166 21167
spec 16148 59 16149
spec 21168 5 21169
subst 21165 21152 21148 21170 21163
subst 21150 21152 21115 21164 21171
= 21146 17537
refl 21144
law 21174
subst 21173 82 83 2140 21175
subst 21147 21148 21115 21172 21176
mulS 69 1
law 21178
subst 21143 21144 21115 21177 21179
intro 21180
gen 21181
mp 21118 21141 21182
gen 21183
gen 21184
mp 87 21113 21185
intro 21186
* 7780 5
= 21188 1
* 1 18
* 5 7780
= 21191 1
+ 4767 64
+ 3652 1069
= 21194 1
+ 70 64
+ 163 1069
= 21197 800
spec 66 1 2140
spec 65 5 21199
refl 21196
law 21201
subst 21198 64 59 21200 21202
= 21194 19968
spec 65 17 21199
refl 21193
law 21206
subst 21204 4767 70 21205 21207
subst 21195 21196 77 21203 21208
* 5 128
+ 3652 59
= 21210 21211
spec 73 17 10309
spec 21212 5 21213
subst 21192 21193 77 21209 21214
* 7780 1
* 1 7780
= 21216 21217
spec 66 18 2140
spec 21218 1 21219
subst 21189 21190 77 21215 21220
gen 21221
gen 21222
gen 21223
mp 81 21187 21224
intro 21225
* 17 20093
+ 69 235
= 21227 21228
imp 72 21229
all 21230
* 5 9694
+ 59 6432
= 21232 21233
ind 72
* 17 6833
= 21236 1
+ 59 0
+ 69 0
= 21239 818
refl 21238
law 21241
subst 21240 0 6432 21136 21242
= 1 21239
add0 59
law 21245
subst 21244 21238 59 21246 21242
subst 3422 21238 21233 21243 21247
= 21236 70
refl 21232
law 21250
subst 21249 9694 1 9699 21251
subst 21237 59 21233 21248 21252
mp 21234 21235 21253
* 127 20108
= 21255 1
* 17 9
* 127 20106
= 21258 1
+ 68 17
* 127 18
+ 21261 127
= 21262 1
+ 71 17
+ 378 163
+ 21265 127
= 21266 1
+ 70 17
+ 69 21268
+ 163 127
+ 378 21270
= 21271 787
mulS 17 1
law 21273
subst 19816 235 21268 21274 19818
refl 21269
law 21276
subst 21272 21268 235 21275 21277
+ 21265 1
+ 378 800
= 21279 21280
+ 6181 1
+ 751 8
= 21282 21283
all 21284
spec 23 69 2140
spec 21285 70 21286
spec 21281 17 21287
subst 21267 21269 21228 21278 21288
= 21262 3298
refl 21260
law 21291
subst 21290 68 71 2140 21292
subst 21263 21264 21228 21289 21293
mulS 17 8
law 21295
subst 21259 21260 21228 21294 21296
= 21255 268
refl 21227
law 21299
subst 21298 20093 9 20111 21300
subst 21256 21257 21228 21297 21301
intro 21302
gen 21303
mp 21231 21254 21304
gen 21305
gen 21306
mp 75 21226 21307
intro 21308
= 236 19108
imp 65 21310
all 21311
= 21092 48
ind 65
= 6432 1
subst 21315 0 48 12664 21096
mp 21313 21314 21316
= 19890 1
= 21153 1
+ 64 5
* 6 17
= 1 21321
spec 62 1 2140
spec 61 5 21323
refl 19108
law 21325
subst 21322 19108 21320 21324 21326
= 21153 42
refl 21151
law 21329
subst 21328 59 64 2140 21330
subst 21319 21320 19108 21327 21331
subst 21318 21151 19108 21332 21158
intro 21333
gen 21334
mp 21312 21317 21335
gen 21336
mp 67 21309 21337
intro 21338
* 6 208
+ 236 208
= 21340 21341
imp 61 21342
all 21343
+ 21092 0
= 19226 21345
ind 61
= 19230 1
+ 6432 0
= 1 21349
add0 21092
law 21351
refl 21345
law 21353
subst 21350 21345 21092 21352 21354
subst 3627 21092 21345 21355 21129
subst 21348 0 21345 21356 19234
mp 21346 21347 21357
* 183 6
= 21359 1
+ 12863 183
= 21361 1
+ 60 6
+ 69 5
+ 21364 183
= 21365 1
+ 60 5
s 21367
+ 21364 17
s 21369
= 21370 1
+ 21151 1
s 21372
+ 21153 5
s 21374
= 21375 1
+ 21151 208
+ 21153 6
= 21378 20331
refl 21377
law 21380
subst 21379 21151 236 21161 21381
= 1 21378
addS 21151 1
law 21384
subst 21383 21377 21373 21385 21381
subst 21376 21377 21341 21382 21386
= 21370 208
+ 21364 1
+ 818 5
= 21389 21390
+ 475 1
+ 787 5
= 21392 21393
all 21394
spec 29 59 2140
spec 21395 1 21396
spec 21391 5 21397
refl 21368
law 21399
subst 21388 21367 21372 21398 21400
subst 21371 21373 21341 21387 21401
addS 60 5
law 21403
subst 21366 21368 21341 21402 21404
= 21361 20335
subst 21406 58 60 2140 19350
subst 21362 21363 21341 21405 21407
mulS 6 1
law 21409
subst 21360 19348 21341 21408 21410
intro 21411
gen 21412
mp 21344 21358 21413
gen 21414
mp 63 21339 21415
intro 21416
* 51 208
= 21418 208
imp 56 21419
all 21420
* 51 0
= 21422 0
ind 56
mul0 51
law 21425
mp 21423 21424 21426
* 51 6
= 21428 1
+ 55 51
+ 9657 51
= 21431 1
+ 55 0
s 21433
+ 9657 0
s 21435
= 21436 1
subst 9709 55 1 2140 9712
= 21436 208
add0 55
law 21440
refl 21434
law 21442
subst 21439 21433 55 21441 21443
subst 21437 9678 208 21438 21444
addS 55 0
law 21446
subst 21432 21434 208 21445 21447
mulS 51 1
law 21449
subst 21429 21430 208 21448 21450
intro 21451
gen 21452
mp 21421 21427 21453
mp 57 21417 21454
intro 21455
= 10298 1
+ 21092 1
+ 6432 5
= 21459 1
= 21459 13
refl 21458
law 21462
subst 21461 21092 0 21096 21463
subst 21460 2 1 6129 21464
mulS 1 0
law 21466
subst 21457 21458 1 21465 21467
gen 21468
mp 54 21456 21469
intro 21470
* 0 208
= 21472 0
imp 49 21473
all 21474
= 1227 0
ind 49
mp 21476 21477 10452
* 0 6
= 21479 1
+ 48 0
+ 6131 0
= 21482 1
add0 48
law 21484
subst 21483 48 0 2140 21485
mulS 0 1
law 21487
subst 21480 21481 0 21486 21488
intro 21489
gen 21490
mp 21475 21478 21491
mp 50 21471 21492
intro 21493
= 128 25
imp 21495 3639
= 143 8
imp 21497 3643
all 21498
spec 40 17 2140
spec 21499 5 21500
spec 21496 1 21501
= 150 1
= 7300 1
spec 14 5 9689
subst 21504 13 8 21505 2140
subst 21503 42 8 21506 7335
mp 36 21502 21507
intro 21508
gen 21509
gen 21510
gen 21511
mp 47 21494 21512
intro 21513
+ 17 208
= 21515 20093
imp 21516 37
imp 38 21517
all 21518
= 6833 9694
imp 21520 119
ind 38
subst 21060 9694 1 9699 2140
subst 768 6833 1 21523 20347
intro 21524
mp 21521 21522 21525
= 20380 9
inj 25 8
law 21528
+ 127 6
= 21530 1
subst 21531 20093 9 20111 2140
= 1 21530
addS 17 1
law 21534
refl 21515
law 21536
subst 21533 21515 20380 21535 21537
subst 20383 21515 9 21532 21538
mp 21527 21529 21539
mp 36 2140 21540
intro 21541
intro 21542
gen 21543
mp 21519 21526 21544
gen 21545
gen 21546
mp 41 21514 21547
intro 21548
+ 127 18
= 21550 1
+ 7780 5
= 21552 1
+ 7748 1
+ 7870 1
= 21555 15996
spec 10616 17 10617
spec 21556 1 21557
= 21552 13
spec 3299 5 3300
refl 19
law 21561
subst 21559 18 7748 21560 21562
subst 21553 21554 31 21558 21563
= 1 21552
+ 7780 1
= 21566 15995
spec 16019 5 16020
spec 21567 1 21568
subst 21565 19 20 21569 21562
subst 21551 19 31 21564 21570
gen 21571
gen 21572
gen 21573
mp 35 21549 21574
intro 21575
+ 17 13
+ 150 17
= 1 21578
spec 16019 1 16020
spec 10615 5 21580
refl 26
law 21582
subst 21579 26 21577 21581 21583
= 21550 128
refl 20
law 21586
subst 21585 8 13 7770 21587
subst 21551 21577 26 21584 21588
subst 21553 20 26 21589 21569
gen 21590
gen 21591
gen 21592
mp 30 21576 21593
intro 21594
+ 18 208
+ 17 20093
= 21596 21597
imp 21 21598
all 21599
+ 8 0
+ 5 9694
= 21601 21602
ind 21
+ 18 0
= 21605 1
= 18 25
= 1 6833
refl 9694
law 21609
subst 21608 9694 1 9699 21610
refl 8
law 21612
subst 21607 1 9694 21611 21613
add0 8
law 21615
subst 21606 8 21602 21614 21616
mp 21603 21604 21617
+ 7780 6
= 21619 1
s 19
s 21552
= 21622 1
s 20
s 21550
= 21625 1
+ 17 9
+ 127 20106
= 21628 128
refl 21627
law 21630
subst 21629 9 20093 20114 21631
= 1 21628
addS 17 8
law 21634
subst 21633 21627 21624 21635 21631
subst 21626 21627 21597 21632 21636
= 21622 208
refl 21621
law 21639
subst 21638 19 20 2140 21640
subst 21623 21624 21597 21637 21641
addS 18 1
law 21643
subst 21620 21621 21597 21642 21644
intro 21645
gen 21646
mp 21600 21618 21647
gen 21648
gen 21649
mp 24 21595 21650
intro 21651
= 20093 17716
imp 14 21653
all 21654
= 9694 2
ind 14
= 1 7810
refl 2
law 21659
subst 21658 2 1 6129 21660
subst 21058 1 2 21661 9699
mp 21656 21657 21662
s 13
= 1 17719
spec 11 1 2140
spec 10 5 21666
subst 21665 17716 21664 21667 17744
= 20106 208
refl 9
law 21670
subst 21669 8 13 2140 21671
subst 20107 21664 17716 21668 21672
subst 20343 9 17716 21673 20111
intro 21674
gen 21675
mp 21655 21663 21676
gen 21677
mp 16 21652 21678
intro 21679
+ 6 208
s 20093
= 21681 21682
imp 10 21683
all 21684
+ 208 0
= 21686 9695
ind 10
+ 6 0
= 21689 1
subst 20284 1 9694 21611 20306
add0 208
law 21692
subst 21690 208 9695 21691 21693
mp 21687 21688 21694
+ 183 6
= 21696 1
s 7
s 17722
= 21699 1
s 9
s 20106
= 21702 208
refl 21701
law 21704
subst 21703 9 20093 20114 21705
= 21699 208
refl 21698
law 21708
subst 21707 7 9 2140 21709
subst 21700 21701 21682 21706 21710
addS 6 1
law 21712
subst 21697 21698 21682 21711 21713
intro 21714
gen 21715
mp 21685 21695 21716
gen 21717
mp 12 21680 21718
intro 21719
+ 0 208
= 21721 208
imp 3 21722
all 21723
= 10447 0
ind 3
mp 21725 21726 10449
+ 0 6
= 21728 1
s 2
s 7810
= 21731 208
refl 21730
law 21733
subst 21732 2 1 2140 21734
addS 0 1
law 21736
subst 21729 21730 208 21735 21737
intro 21738
gen 21739
mp 21724 21727 21740
mp 4 21720 21741"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 12
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part13.rest 12 result14
    (link Peanis.Theory.pa target part14.rest 6 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → False) → ((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0)) → False)) → False) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (n0 = n0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) → False) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ 0))) → False) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))))) ∧ ((∀ n0 : Nat, (n0 = n0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2)))))))))))))))))))))))))) :=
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
