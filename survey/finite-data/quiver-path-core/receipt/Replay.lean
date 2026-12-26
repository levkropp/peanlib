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
s 1
+ 0 2
+ 0 1
s 4
= 3 5
all 6
all 7
z
= 2 9
bot
imp 10 11
all 12
= 4 9
= 0 9
= 1 9
imp 16 11
imp 15 17
imp 18 11
imp 14 19
all 20
all 21
v n2
+ 23 0
+ 23 1
= 24 25
= 0 1
imp 26 27
all 28
all 29
all 30
imp 14 11
all 32
imp 33 11
imp 34 16
all 35
s 0
= 25 37
imp 38 11
all 39
imp 40 11
= 25 0
imp 42 11
all 43
imp 44 11
imp 45 11
= 0 2
imp 46 47
imp 41 48
all 49
all 50
imp 47 11
all 52
imp 53 11
imp 17 54
all 55
s 23
+ 57 1
s 24
= 58 59
imp 60 11
all 61
imp 62 11
all 63
all 64
= 58 37
imp 66 11
all 67
imp 68 11
imp 69 45
all 70
all 71
imp 72 11
imp 65 73
imp 74 11
imp 75 11
imp 56 76
imp 77 11
imp 78 11
imp 51 79
imp 80 11
imp 81 11
imp 36 82
imp 83 11
imp 84 11
imp 31 85
imp 86 11
imp 87 11
imp 22 88
imp 89 11
imp 90 11
imp 13 91
imp 92 11
imp 93 11
imp 8 94
imp 95 11"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 2 5
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
v n4
+ 77 1
= 78 62
imp 79 44
all 80
imp 81 44
+ 77 17
+ 83 1
+ 62 5
= 84 85
imp 86 44
all 87
imp 88 44
imp 58 89
imp 82 90
all 91
all 92
all 93
all 94
+ 85 1
= 96 18
imp 97 44
all 98
imp 99 44
imp 100 67
all 101
all 102
all 103
s 17
+ 105 1
= 106 6
imp 107 44
all 108
imp 109 44
imp 58 110
all 111
all 112
= 7 5
imp 114 44
all 115
imp 116 44
imp 117 44
all 118
= 106 5
imp 120 44
all 121
imp 122 44
imp 54 44
imp 123 124
all 125
all 126
= 1 0
imp 128 44
s 1
= 5 130
imp 131 44
all 132
imp 133 44
imp 129 134
all 135
imp 58 44
= 8 17
imp 138 44
all 139
imp 140 44
imp 137 141
all 142
all 143
imp 124 123
imp 58 145
all 146
all 147
imp 141 54
imp 58 149
all 150
all 151
+ 5 130
= 153 9
all 154
all 155
s 0
+ 157 1
= 158 6
imp 159 44
all 160
imp 161 44
all 162
= 130 0
imp 164 44
all 165
= 8 0
= 5 0
imp 168 129
imp 169 44
imp 167 170
all 171
all 172
= 18 25
imp 174 54
all 175
all 176
all 177
imp 167 44
all 179
imp 180 44
imp 181 128
all 182
= 7 17
imp 184 44
all 185
imp 186 44
imp 137 187
all 188
all 189
= 25 6
imp 191 44
all 192
imp 193 44
imp 137 131
imp 194 195
all 196
all 197
s 18
= 106 199
imp 200 44
all 201
imp 202 44
all 203
all 204
imp 110 58
all 206
all 207
imp 208 44
imp 205 209
imp 210 44
imp 211 44
imp 136 212
imp 213 44
imp 214 44
imp 198 215
imp 216 44
imp 217 44
imp 183 218
imp 219 44
imp 220 44
imp 178 221
imp 222 44
imp 223 44
imp 173 224
imp 225 44
imp 226 44
imp 166 227
imp 228 44
hyp
mp 156 230 230
mp 166 230 230
mp 173 230 230
mp 178 230 230
mp 183 230 230
mp 198 230 230
mp 136 230 230
mp 205 230 230
mp 208 238 230
intro 239
mp 211 237 240
intro 241
mp 214 236 242
intro 243
mp 217 235 244
intro 245
mp 220 234 246
intro 247
mp 223 233 248
intro 249
mp 226 232 250
intro 251
mp 229 231 252
intro 253
intro 254
s 62
+ 256 1
= 257 6
imp 258 44
all 259
imp 260 44
imp 261 71
spec 207 5 230
spec 262 1 263
mp 110 264 230
intro 265
gen 266
gen 267
mp 208 255 268
intro 269
+ 17 157
+ 271 1
+ 5 157
= 272 273
imp 274 44
all 275
imp 276 44
+ 77 5
+ 278 1
= 279 18
imp 280 44
all 281
imp 282 44
= 78 17
imp 284 44
all 285
imp 286 44
imp 283 287
all 288
spec 103 5 230
spec 289 1 290
spec 101 157 291
= 106 273
imp 293 44
all 294
imp 295 44
= 272 105
imp 297 44
all 298
imp 299 44
+ 62 157
+ 301 1
= 302 256
imp 303 44
all 304
imp 305 44
= 257 5
imp 307 44
all 308
imp 309 44
= 302 5
imp 311 44
all 312
imp 313 44
imp 310 314
imp 306 315
+ 1 157
+ 77 157
+ 318 1
= 319 17
imp 320 44
all 321
imp 322 44
= 319 5
imp 324 44
all 325
imp 326 44
imp 58 327
imp 323 328
all 329
spec 75 273 230
spec 330 6 331
spec 316 317 332
= 273 6
= 271 1
imp 335 314
spec 60 273 230
spec 336 6 337
+ 157 5
= 1 105
= 105 1
= 25 37
spec 15 5 230
spec 342 157 343
= 1 271
+ 5 0
s 346
+ 17 0
s 348
= 349 130
add0 5
law 351
refl 347
law 353
subst 350 346 5 352 354
addS 5 0
law 356
subst 335 347 6 355 357
refl 273
law 359
subst 345 273 6 358 360
subst 341 273 339 344 361
refl 6
law 363
subst 340 6 339 362 364
subst 335 339 6 365 344
mp 334 338 366
mp 300 333 367
= 7 273
imp 369 44
all 370
imp 371 44
= 257 105
imp 373 44
all 374
imp 375 44
imp 123 310
imp 376 377
s 77
+ 379 1
= 380 17
imp 381 44
all 382
imp 383 44
= 380 5
imp 385 44
all 386
imp 387 44
imp 58 388
imp 384 389
all 390
spec 75 6 230
spec 391 130 392
spec 378 317 393
mp 110 394 230
= 130 317
= 6 1
imp 397 123
spec 60 130 230
spec 398 317 399
= 1 273
spec 15 1 230
spec 14 157 402
refl 317
law 404
subst 401 317 158 403 405
= 273 1
+ 1 0
s 408
= 347 130
add0 1
law 411
refl 409
law 413
subst 410 408 1 412 414
addS 1 0
law 416
subst 407 409 130 415 417
subst 401 317 130 418 405
subst 397 317 158 403 419
subst 397 158 317 406 420
mp 396 400 421
mp 372 395 422
mp 296 368 423
mp 277 292 424
intro 425
gen 426
gen 427
mp 208 270 428
intro 429
= 25 18
imp 431 44
all 432
imp 433 44
imp 71 261
spec 112 5 230
spec 435 8 436
+ 348 1
= 438 18
imp 439 44
all 440
imp 441 44
= 25 348
imp 443 44
all 444
imp 445 44
+ 62 0
= 63 447
imp 448 44
all 449
imp 450 44
+ 447 1
= 452 5
imp 453 44
all 454
imp 455 44
imp 456 71
imp 451 457
= 78 5
imp 459 44
all 460
imp 461 44
imp 58 462
imp 287 463
all 464
spec 75 5 230
spec 465 346 466
spec 458 8 467
= 5 346
= 17 1
imp 470 71
spec 60 5 230
spec 471 346 472
= 1 348
refl 346
law 475
subst 474 346 5 352 476
mp 469 473 477
mp 446 468 478
= 19 18
imp 480 44
all 481
imp 482 44
+ 62 17
= 452 484
imp 485 44
all 486
imp 487 44
+ 484 1
= 489 5
imp 490 44
all 491
imp 492 44
imp 493 456
imp 488 494
+ 77 0
+ 496 1
= 497 17
imp 498 44
all 499
imp 500 44
= 497 5
imp 502 44
all 503
imp 504 44
imp 58 505
imp 501 506
all 507
spec 75 346 230
spec 508 8 509
spec 495 8 510
= 25 17
imp 512 44
all 513
imp 514 44
= 63 62
imp 516 44
all 517
imp 518 44
= 452 85
imp 520 44
all 521
imp 522 44
imp 52 523
imp 519 524
= 78 77
imp 526 44
all 527
imp 528 44
= 84 278
imp 530 44
all 531
imp 532 44
imp 58 533
imp 529 534
all 535
v n5
+ 537 1
= 538 62
imp 539 44
all 540
imp 541 44
+ 537 17
+ 543 1
= 544 85
imp 545 44
all 546
imp 547 44
imp 58 548
imp 542 549
all 550
all 551
spec 94 5 230
spec 552 5 553
spec 536 0 554
spec 525 1 555
spec 47 5 230
mp 515 556 557
spec 52 1 230
mp 52 558 559
mp 442 511 560
= 8 8
= 18 1
imp 563 493
spec 60 8 230
spec 564 8 565
refl 8
law 567
mp 562 566 568
mp 483 561 569
mp 442 479 570
mp 434 437 571
gen 572
gen 573
mp 205 430 574
intro 575
spec 135 1 230
mp 129 577 230
intro 578
gen 579
mp 136 576 580
intro 581
= 8 62
imp 583 44
all 584
imp 585 44
imp 586 470
imp 71 587
spec 151 5 230
spec 588 130 589
mp 194 590 230
imp 71 44
= 7 62
imp 593 44
all 594
imp 595 44
imp 592 596
spec 189 5 230
spec 597 1 598
mp 137 599 230
mp 187 591 600
intro 601
intro 602
gen 603
gen 604
mp 198 582 605
intro 606
= 1 5
imp 608 44
spec 147 1 230
spec 146 5 610
imp 592 586
spec 143 5 230
spec 612 1 613
mp 137 614 230
mp 141 611 615
spec 471 1 472
refl 1
law 618
subst 608 1 5 230 619
mp 54 617 620
mp 58 230 621
intro 622
mp 609 616 623
intro 624
gen 625
gen 626
mp 190 607 627
intro 628
spec 151 1 230
spec 150 0 630
mp 181 631 230
mp 52 632 559
intro 633
gen 634
mp 183 629 635
intro 636
spec 588 1 589
+ 17 62
+ 639 1
+ 5 62
= 640 641
imp 642 44
all 643
imp 644 44
spec 101 17 291
+ 5 17
= 647 37
= 639 1
+ 62 77
+ 650 1
= 651 5
imp 652 44
all 653
imp 654 44
imp 649 655
spec 60 647 230
spec 656 37 657
+ 1 62
= 63 659
spec 15 17 230
spec 660 1 661
= 1 85
spec 660 5 661
subst 663 18 647 664 230
subst 649 25 37 662 665
mp 648 658 666
mp 645 646 667
mp 58 638 668
+ 641 1
= 670 639
imp 671 44
all 672
imp 673 44
= 19 85
imp 675 44
all 676
imp 677 44
= 25 62
imp 679 44
all 680
imp 681 44
imp 678 682
spec 103 1 230
spec 102 5 684
spec 683 17 685
= 37 647
= 641 1
+ 17 77
+ 689 1
= 690 5
imp 691 44
all 692
imp 693 44
imp 688 694
spec 60 37 230
spec 695 647 696
= 1 639
refl 647
law 699
subst 698 647 37 666 700
mp 687 697 701
mp 674 686 702
mp 141 669 703
intro 704
gen 705
gen 706
gen 707
mp 178 637 708
intro 709
= 2 17
imp 711 44
all 712
imp 713 44
= 25 0
imp 715 44
all 716
imp 717 44
spec 588 0 589
subst 71 8 0 230 571
mp 718 719 720
spec 52 5 230
mp 714 721 722
mp 168 230 723
+ 0 5
+ 725 1
= 726 18
imp 727 44
all 728
imp 729 44
= 8 725
imp 731 44
all 732
imp 733 44
+ 0 17
= 25 735
imp 736 44
all 737
imp 738 44
+ 735 1
= 740 5
imp 741 44
all 742
imp 743 44
imp 744 58
imp 739 745
spec 75 1 230
spec 74 2 747
spec 746 8 748
= 1 2
spec 60 1 230
spec 59 2 751
= 1 725
spec 3 1 230
refl 2
law 755
subst 753 2 1 754 756
mp 750 752 757
mp 734 749 758
= 740 484
imp 760 44
all 761
imp 762 44
imp 493 744
imp 763 764
+ 0 62
+ 766 1
= 767 17
imp 768 44
all 769
imp 770 44
= 767 5
imp 772 44
all 773
imp 774 44
imp 58 775
imp 771 776
all 777
spec 75 2 230
spec 778 8 779
spec 765 8 780
= 2 62
imp 782 44
all 783
imp 784 44
= 740 85
imp 786 44
all 787
imp 788 44
imp 58 789
imp 785 790
= 2 77
imp 792 44
all 793
imp 794 44
= 740 278
imp 796 44
all 797
imp 798 44
imp 58 799
imp 795 800
all 801
all 791
all 803
spec 94 0 230
spec 804 5 805
spec 802 1 806
spec 791 1 807
mp 714 808 722
spec 47 1 230
mp 47 809 810
mp 730 781 811
mp 483 812 569
mp 730 759 813
subst 58 8 0 230 814
mp 181 631 815
mp 52 816 559
mp 128 724 817
intro 818
intro 819
gen 820
gen 821
mp 173 710 822
intro 823
= 0 130
= 158 5
imp 826 44
all 827
imp 828 44
= 0 1
imp 830 44
imp 829 831
spec 126 0 230
spec 832 130 833
spec 162 1 230
mp 162 834 835
= 1 6
refl 130
law 838
subst 837 130 0 230 839
mp 825 836 840
intro 841
gen 842
mp 166 824 843
intro 844
imp 52 162
spec 112 0 230
spec 846 1 847
mp 52 848 559
gen 849
mp 163 845 850
intro 851
+ 17 6
= 853 1
+ 157 13
= 1 199
= 199 1
+ 13 157
+ 647 157
= 859 1
+ 1 339
+ 5 158
+ 157 8
= 862 863
spec 29 1 230
spec 28 157 865
spec 864 5 866
+ 1 273
+ 5 271
= 869 8
refl 868
law 871
subst 870 273 339 344 872
+ 647 1
= 874 26
spec 23 1 230
spec 22 5 876
spec 875 157 877
subst 860 868 861 873 878
subst 860 861 855 867 879
s 13
= 1 859
+ 13 0
s 883
+ 647 0
s 885
= 886 130
add0 13
law 888
refl 884
law 890
subst 887 883 13 889 891
addS 13 0
law 893
subst 860 884 881 892 894
refl 858
law 896
subst 882 858 881 895 897
= 199 130
spec 342 1 343
refl 9
law 901
subst 899 8 13 900 902
subst 857 881 858 898 903
subst 857 858 855 880 904
subst 856 9 855 905 902
+ 17 339
= 907 1
+ 157 18
= 909 158
refl 863
law 911
subst 910 8 13 900 912
+ 17 158
+ 157 25
= 914 915
+ 62 8
+ 5 63
= 917 918
all 919
spec 29 5 230
spec 920 157 921
spec 916 1 922
subst 908 863 855 913 923
= 853 25
refl 153
law 926
subst 925 130 158 420 927
subst 854 862 855 924 928
subst 854 855 9 906 929
gen 930
gen 931
mp 156 852 932
intro 933
= 106 17
imp 935 44
all 936
imp 937 44
spec 118 5 230
= 257 17
imp 940 44
all 941
imp 942 44
imp 58 310
imp 943 944
spec 391 1 392
spec 945 5 946
imp 470 44
imp 948 310
imp 71 949
spec 147 5 230
spec 950 1 951
mp 58 952 230
mp 124 953 230
mp 123 947 954
mp 141 955 230
mp 938 939 956
intro 957
dne 958
intro 959
intro 960
gen 961
gen 962
mp 152 934 963
intro 964
= 380 62
imp 966 44
all 967
imp 968 44
spec 967 1 230
+ 379 5
= 971 1
= 1 62
= 1 83
refl 85
law 975
subst 974 85 17 230 976
refl 17
law 978
subst 973 17 85 977 979
= 971 78
= 1 17
refl 5
law 983
subst 982 5 130 230 984
+ 157 659
+ 62 130
+ 77 6
= 1 988
= 988 1
+ 62 158
+ 77 339
= 992 1
+ 157 63
+ 157 278
= 995 158
+ 1 77
= 78 997
spec 15 62 230
spec 998 1 999
refl 994
law 1001
subst 996 63 659 1000 1002
+ 77 158
+ 157 78
= 1004 1005
+ 537 8
+ 5 538
= 1007 1008
all 1009
spec 29 62 230
spec 1010 157 1011
spec 1006 1 1012
subst 993 994 986 1003 1013
= 988 78
refl 987
law 1016
subst 1015 130 158 420 1017
subst 990 991 986 1014 1018
subst 989 987 986 1019 1017
+ 157 62
+ 1021 1
+ 157 77
+ 1023 5
= 1024 1
+ 1023 1
= 1026 1005
+ 339 1
= 1028 863
all 1029
spec 23 157 230
spec 1030 62 1031
spec 1027 1 1032
subst 1025 994 986 1003 1033
= 971 13
= 379 1
spec 998 157 999
= 1 318
= 318 1
s 447
s 496
= 1041 130
add0 62
law 1043
refl 1040
law 1045
subst 1042 447 62 1044 1046
addS 62 0
law 1048
subst 1039 1040 256 1047 1049
refl 301
law 1051
subst 1038 301 256 1050 1052
subst 1036 301 1021 1037 1053
refl 257
law 1055
subst 1035 256 1021 1054 1056
subst 972 1022 986 1034 1057
subst 972 986 987 1020 1058
subst 981 130 5 985 1059
subst 972 85 17 980 1060
mp 940 970 1061
intro 1062
mp 969 230 1063
intro 1064
gen 1065
mp 133 578 1066
intro 1067
dne 1068
mp 943 230 1069
intro 1070
= 62 1
= 62 63
subst 608 1 0 230 619
= 1 447
add0 17
law 1076
refl 348
law 1078
subst 1075 348 17 1077 1079
subst 1073 0 1 1074 1080
subst 1072 25 5 230 1081
mp 32 230 1082
intro 1083
dne 1084
mp 943 230 1085
intro 1086
mp 129 1071 1087
intro 1088
dne 1089
mp 943 230 1090
intro 1091
gen 1092
mp 57 230 1093
intro 1094
dne 1095
intro 1096
intro 1097
gen 1098
gen 1099
mp 148 965 1100
intro 1101
imp 123 44
= 8 105
imp 1104 44
all 1105
imp 1106 44
imp 1103 1107
all 1108
imp 143 1109
all 1110
imp 52 44
imp 1112 181
all 1113
ind 143
mp 52 230 559
intro 1116
dne 1117
intro 1118
gen 1119
mp 1114 1115 1120
= 25 256
imp 1122 44
all 1123
imp 1124 44
= 8 379
imp 1126 44
all 1127
imp 1128 44
spec 112 1 230
spec 111 17 1130
imp 462 44
= 8 77
imp 1133 44
all 1134
imp 1135 44
imp 1132 1136
spec 1137 1 230
= 380 6
imp 1139 44
all 1140
imp 1141 44
imp 462 1142
spec 112 17 230
spec 1143 1 1144
mp 71 1145 230
subst 388 130 5 985 1146
mp 943 230 1147
intro 1148
mp 592 1138 1149
mp 586 1131 1150
subst 1129 130 5 985 1151
mp 1125 230 1152
intro 1153
gen 1154
mp 133 578 1155
intro 1156
dne 1157
mp 1107 230 1158
intro 1159
= 8 256
imp 1161 44
all 1162
imp 1163 44
spec 52 6 230
subst 1164 0 1 1074 1165
mp 1107 230 1166
intro 1167
mp 129 1160 1168
intro 1169
dne 1170
intro 1171
gen 1172
intro 1173
gen 1174
mp 1111 1121 1175
mp 144 1102 1176
intro 1177
= 6 130
imp 1179 44
all 1180
imp 1181 44
imp 165 1182
imp 135 1183
all 1184
= 0 0
imp 1186 44
imp 825 44
all 1188
imp 1189 44
imp 1187 1190
ind 135
refl 0
law 1193
mp 1186 230 1194
intro 1195
dne 1196
intro 1197
mp 1191 1192 1198
= 130 130
spec 1180 1 230
mp 1200 1201 839
intro 1202
intro 1203
intro 1204
gen 1205
mp 1185 1199 1206
mp 136 1178 1207
intro 1208
mp 123 947 230
spec 59 5 751
subst 982 5 1 230 984
mp 608 1211 1212
mp 141 1210 1213
mp 938 939 1214
intro 1215
intro 1216
gen 1217
gen 1218
mp 127 1209 1219
intro 1220
nz 1
law 1222
= 153 346
+ 1 6
= 1225 408
= 6 0
imp 1226 1227
+ 1 105
= 1229 13
= 105 5
imp 1230 1231
all 1232
spec 41 130 230
spec 1233 0 1234
spec 1228 5 1235
+ 105 5
= 1237 1
subst 1238 5 346 477 230
= 1 1237
+ 157 17
+ 1241 5
= 1242 1
+ 1241 1
= 1244 915
spec 1030 5 1031
spec 1245 1 1246
subst 1243 863 855 913 1247
= 1237 13
refl 7
law 1250
subst 1249 6 339 362 1251
subst 1238 1028 855 1248 1252
subst 1240 7 855 1253 1251
subst 854 855 7 1254 929
subst 854 7 346 1239 1255
mp 1224 1236 1256
mp 164 1223 1257
mp 44 230 1258
intro 1259
gen 1260
mp 116 230 1261
intro 1262
dne 1263
intro 1264
gen 1265
mp 119 1221 1266
intro 1267
spec 374 1 230
+ 256 5
= 1270 130
refl 25
law 1272
subst 663 25 5 230 1273
subst 982 5 25 1274 984
= 1270 1
+ 157 37
s 25
s 85
= 1 1279
= 1279 1
+ 37 157
+ 641 157
= 1283 1
+ 1 1241
spec 864 17 866
+ 1 271
+ 5 301
= 1288 8
spec 660 157 661
refl 1287
law 1291
subst 1289 271 1241 1290 1292
= 670 918
spec 22 17 876
spec 1294 157 1295
subst 1284 1287 1285 1293 1296
subst 1284 1285 1277 1286 1297
s 37
= 1 1283
+ 37 0
s 1301
+ 641 0
s 1303
= 1304 130
add0 37
law 1306
refl 1302
law 1308
subst 1305 1301 37 1307 1309
addS 37 0
law 1311
subst 1284 1302 1299 1310 1312
refl 1282
law 1314
subst 1300 1282 1299 1313 1315
= 1279 130
refl 1278
law 1318
subst 1317 25 37 662 1319
subst 1281 1299 1282 1316 1320
subst 1281 1282 1277 1298 1321
subst 1280 1278 1277 1322 1319
+ 1021 5
= 1324 1
+ 157 85
= 1326 158
refl 915
law 1328
subst 1327 25 37 662 1329
= 1022 994
spec 1030 17 1031
spec 1331 1 1332
subst 1325 915 1277 1330 1333
= 1270 13
= 256 1
= 1 301
= 301 1
= 1040 130
refl 349
law 1340
subst 1339 348 17 1077 1341
addS 17 0
law 1343
subst 1338 349 105 1342 1344
refl 271
law 1346
subst 1337 271 105 1345 1347
subst 1336 271 1241 1290 1348
refl 106
law 1350
subst 1335 105 1241 1349 1351
subst 1276 1244 1277 1334 1352
subst 1276 1277 1278 1323 1353
subst 1271 25 5 1275 1354
mp 107 1269 1355
intro 1356
mp 376 230 1357
intro 1358
gen 1359
mp 57 230 1360
intro 1361
dne 1362
intro 1363
gen 1364
gen 1365
mp 113 1268 1366
intro 1367
spec 80 1 230
+ 63 5
= 1370 18
= 279 63
= 278 62
imp 1372 1373
= 544 8
= 543 5
imp 1375 1376
all 1377
spec 35 63 230
spec 1378 17 1379
spec 1374 5 1380
+ 278 17
= 1382 1
+ 1 641
+ 83 5
= 1 1385
= 1385 1
+ 689 5
= 1388 1
+ 5 659
spec 920 1 921
spec 27 62 1391
+ 17 278
= 1393 25
refl 918
law 1395
subst 1394 63 659 1000 1396
+ 17 78
= 690 1398
= 96 917
all 1400
spec 23 5 230
spec 1401 62 1402
spec 1399 1 1403
subst 1389 918 1390 1397 1404
subst 1389 1390 1384 1392 1405
= 1385 13
spec 998 5 999
refl 96
law 1409
subst 1407 85 641 1408 1410
subst 1387 670 1384 1406 1411
subst 1386 96 1384 1412 1410
+ 659 5
+ 5 77
+ 1415 17
= 1416 1
+ 1 85
+ 5 83
= 1419 8
refl 1418
law 1421
subst 1420 85 641 1408 1422
+ 1415 1
+ 5 78
= 1424 1425
spec 22 62 876
spec 1426 5 1427
subst 1417 1418 1384 1423 1428
= 1382 37
refl 1370
law 1431
subst 1430 63 659 1000 1432
subst 1383 1414 1384 1429 1433
subst 1383 1384 96 1413 1434
subst 1383 96 18 230 1435
mp 1371 1381 1436
mp 64 1369 1437
intro 1438
mp 82 230 1439
intro 1440
gen 1441
mp 99 230 1442
intro 1443
dne 1444
intro 1445
gen 1446
gen 1447
gen 1448
mp 104 1368 1449
intro 1450
+ 537 62
+ 1452 1
= 1453 83
imp 1454 44
all 1455
imp 1456 44
v n6
+ 1458 77
+ 1459 1
= 1460 1452
imp 1461 44
all 1462
imp 1463 44
+ 1452 8
= 1465 83
spec 1462 8 230
+ 1459 18
= 1468 659
+ 537 5
= 1 537
+ 1458 17
= 1 1472
refl 1470
law 1474
subst 1473 1470 77 230 1475
refl 77
law 1477
subst 1471 77 1470 1476 1478
+ 1472 1
= 1468 1480
= 1 278
refl 63
law 1483
subst 1482 63 17 230 1484
subst 973 17 63 1485 979
= 1468 1
+ 62 537
+ 5 1488
+ 1 1489
+ 1470 63
+ 1472 278
= 1 1492
= 1492 1
+ 5 537
+ 1495 659
+ 17 1458
+ 1497 1415
= 1498 1
+ 1 1488
+ 5 1500
spec 27 1488 1391
+ 537 659
+ 5 1503
+ 1458 1415
+ 17 1505
= 1506 25
= 1505 1
+ 1 1452
+ 5 1459
= 1510 8
+ 1458 1
+ 1 1458
= 1512 1513
spec 15 537 230
spec 1514 62 1515
refl 1509
law 1517
subst 1511 1452 1488 1516 1518
+ 1458 8
+ 5 1512
= 1520 1521
v n7
+ 1523 8
+ 1523 1
+ 5 1525
= 1524 1526
all 1527
spec 29 537 230
spec 1528 1 1529
spec 1522 62 1530
subst 1508 1509 1500 1519 1531
refl 1504
law 1533
subst 1507 1503 1500 1532 1534
+ 1497 1
+ 17 1512
= 1536 1537
spec 1401 537 1402
spec 1538 659 1539
subst 1499 1504 1501 1535 1540
subst 1499 1501 1490 1502 1541
+ 1495 63
+ 1497 278
= 1544 1536
refl 1543
law 1546
subst 1545 63 659 1000 1547
+ 1 278
= 1492 1549
spec 1514 5 1515
refl 1491
law 1552
subst 1550 1470 1495 1551 1553
subst 1494 1543 1496 1548 1554
subst 1494 1496 1490 1542 1555
subst 1493 1491 1490 1556 1553
+ 1488 13
+ 77 1458
+ 1559 647
= 1560 1
+ 1 1495
+ 62 1562
+ 5 1497
+ 77 1564
= 1565 1
+ 62 1495
+ 1 1567
+ 77 1497
+ 5 1569
= 1570 8
+ 77 25
= 1572 1398
spec 1010 5 1011
spec 1573 537 1574
refl 1568
law 1576
subst 1571 1567 1489 1575 1577
+ 77 8
= 1579 1425
spec 1010 1 1011
spec 1580 1495 1581
subst 1566 1568 1490 1578 1582
+ 537 13
+ 62 1584
+ 1458 647
+ 77 1586
= 1587 78
= 1586 1
+ 1 1470
+ 5 1472
= 1591 8
refl 1590
law 1593
subst 1592 1470 1495 1551 1594
spec 1522 5 1530
subst 1589 1590 1562 1595 1596
refl 1585
law 1598
subst 1588 1584 1562 1597 1599
+ 1559 1
+ 77 1512
= 1601 1602
+ 1470 1
= 1604 1007
all 1605
spec 23 62 230
spec 1606 537 1607
spec 1603 13 1608
subst 1561 1585 1563 1600 1609
subst 1561 1563 1490 1583 1610
+ 1488 8
+ 1559 18
= 1613 1601
refl 1612
law 1615
subst 1614 8 13 900 1616
+ 1 18
= 1468 1618
refl 1465
law 1620
subst 1619 1452 1488 1516 1621
subst 1487 1612 1558 1617 1622
subst 1487 1558 1490 1611 1623
subst 1487 1490 1491 1557 1624
subst 1481 63 17 1486 1625
subst 1469 1470 77 1479 1626
mp 1466 1467 1627
intro 1628
mp 1464 230 1629
intro 1630
gen 1631
mp 66 230 1632
intro 1633
dne 1634
mp 1457 230 1635
intro 1636
gen 1637
mp 81 230 1638
intro 1639
dne 1640
intro 1641
intro 1642
gen 1643
gen 1644
gen 1645
gen 1646
mp 95 1451 1647
intro 1648
= 1579 17
spec 540 8 230
+ 537 18
= 1652 1
= 1652 13
= 1 77
= 1 543
refl 278
law 1657
subst 1656 278 62 230 1658
refl 62
law 1660
subst 1655 62 278 1659 1661
+ 1 1415
+ 543 5
= 1 1664
= 1664 1
+ 17 537
+ 1667 5
= 1668 1
+ 5 997
spec 27 77 1391
+ 17 1470
= 1672 25
+ 1 537
= 538 1674
spec 15 77 230
spec 1675 1 1676
refl 1425
law 1678
subst 1673 78 997 1677 1679
+ 1667 1
+ 17 538
= 1681 1682
spec 1401 77 1402
spec 1683 1 1684
subst 1669 1425 1670 1680 1685
subst 1669 1670 1663 1671 1686
= 1664 13
spec 1675 5 1676
refl 279
law 1690
subst 1688 278 1415 1689 1691
subst 1666 1424 1663 1687 1692
subst 1665 279 1663 1693 1691
+ 77 13
+ 537 647
= 1696 1
+ 5 543
= 1698 8
refl 1549
law 1700
subst 1699 278 1415 1689 1701
all 1522
spec 29 77 230
spec 1703 1 1704
spec 1009 5 1705
subst 1697 1549 1663 1702 1706
= 1652 538
refl 1579
law 1709
subst 1708 8 13 900 1710
subst 1653 1695 1663 1707 1711
subst 1653 1663 279 1694 1712
subst 1654 278 62 1662 1713
subst 1653 63 17 1486 1714
mp 1650 1651 1715
intro 1716
mp 542 230 1717
intro 1718
gen 1719
mp 66 230 1720
intro 1721
dne 1722
mp 287 230 1723
intro 1724
gen 1725
mp 66 230 1726
intro 1727
dne 1728
intro 1729
intro 1730
gen 1731
gen 1732
gen 1733
mp 76 1649 1734
intro 1735
= 346 1
spec 56 0 230
= 348 1
subst 1739 5 1 230 352
mp 1737 1738 1740
intro 1741
intro 1742
gen 1743
gen 1744
mp 61 1736 1745
intro 1746
spec 50 1 230
mp 3 1748 754
intro 1749
gen 1750
mp 53 1747 1751
intro 1752
= 408 1
spec 45 0 230
mp 1754 1755 412
intro 1756
gen 1757
mp 48 1753 1758
intro 1759
= 63 25
= 62 17
imp 1761 1762
= 78 8
= 77 5
imp 1764 1765
all 1766
spec 35 17 230
spec 1767 5 1768
spec 1763 1 1769
= 85 1
spec 14 5 402
subst 688 13 8 1772 230
subst 1771 37 8 1773 662
mp 31 1770 1774
intro 1775
gen 1776
gen 1777
gen 1778
mp 42 1760 1779
intro 1780
+ 17 130
= 1782 153
imp 1783 32
imp 33 1784
all 1785
= 346 408
imp 1787 54
ind 33
subst 1739 408 1 412 230
subst 470 346 1 1790 477
intro 1791
mp 1788 1789 1792
= 1278 9
inj 25 8
law 1795
+ 62 6
= 1797 1
addS 5 1
law 1799
subst 1798 153 9 1800 230
= 1 1797
addS 17 1
law 1803
refl 1782
law 1805
subst 1802 1782 1278 1804 1806
subst 1281 1782 9 1801 1807
mp 1794 1796 1808
mp 31 230 1809
intro 1810
intro 1811
gen 1812
mp 1786 1793 1813
gen 1814
gen 1815
mp 36 1781 1816
intro 1817
+ 62 18
= 1819 1
+ 484 5
= 1821 1
+ 17 63
= 640 1823
spec 1401 17 1402
spec 1824 1 1825
= 1821 13
refl 19
law 1828
subst 1827 18 647 664 1829
subst 1822 874 26 1826 1830
= 1 1821
+ 62 25
= 489 1833
= 279 1579
all 1835
spec 23 17 230
spec 1836 5 1837
spec 1834 1 1838
subst 1832 19 20 1839 1829
subst 1820 19 26 1831 1840
gen 1841
gen 1842
gen 1843
mp 30 1818 1844
intro 1845
+ 18 130
+ 17 153
= 1847 1848
imp 21 1849
all 1850
+ 8 0
+ 5 408
= 1852 1853
ind 21
+ 18 0
= 1856 1
= 1 346
refl 408
law 1859
subst 1858 408 1 412 1860
subst 174 1 408 1861 568
add0 8
law 1863
subst 1857 8 1853 1862 1864
mp 1854 1855 1865
+ 484 6
= 1867 1
s 19
s 1821
= 1870 1
s 20
s 1819
= 1873 1
+ 17 9
+ 62 199
= 1876 63
= 1 853
subst 1878 153 9 1800 927
refl 1875
law 1880
subst 1877 9 153 1879 1881
= 1 1876
addS 17 8
law 1884
subst 1883 1875 1872 1885 1881
subst 1874 1875 1848 1882 1886
= 1870 130
refl 1869
law 1889
subst 1888 19 20 230 1890
subst 1871 1872 1848 1887 1891
addS 18 1
law 1893
subst 1868 1869 1848 1892 1894
intro 1895
gen 1896
mp 1851 1866 1897
gen 1898
gen 1899
mp 24 1846 1900
intro 1901
+ 130 5
= 153 1903
imp 14 1904
all 1905
= 408 2
ind 14
subst 1737 1 2 757 412
mp 1907 1908 1909
+ 6 17
= 1 1911
spec 11 1 230
spec 10 5 1913
refl 1903
law 1915
subst 1912 1903 881 1914 1916
subst 899 8 13 230 902
subst 857 881 1903 1917 1918
subst 854 9 1903 1919 1800
intro 1920
gen 1921
mp 1906 1910 1922
gen 1923
mp 16 1902 1924
intro 1925
+ 6 130
s 153
= 1927 1928
imp 10 1929
all 1930
+ 130 0
= 1932 409
ind 10
+ 6 0
= 1935 1
subst 1179 1 408 1861 839
add0 130
law 1938
subst 1936 130 409 1937 1939
mp 1933 1934 1940
+ 105 6
= 1942 1
s 7
s 1237
= 1945 1
s 9
s 199
= 1948 130
refl 1947
law 1950
subst 1949 9 153 1879 1951
= 1945 130
refl 1944
law 1954
subst 1953 7 9 230 1955
subst 1946 1947 1928 1952 1956
addS 6 1
law 1958
subst 1943 1944 1928 1957 1959
intro 1960
gen 1961
mp 1931 1941 1962
gen 1963
mp 12 1926 1964
intro 1965
+ 0 130
= 1967 130
imp 3 1968
all 1969
+ 0 0
= 1971 0
ind 3
add0 0
law 1974
mp 1972 1973 1975
+ 0 6
= 1977 1
s 2
s 725
= 1980 130
refl 1979
law 1982
subst 1981 2 1 230 1983
addS 0 1
law 1985
subst 1978 1979 130 1984 1986
intro 1987
gen 1988
mp 1970 1976 1989
mp 4 1966 1990"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 19
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 19 result0
    (link Peanis.Theory.pa target part0.rest 13 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) = 0) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ n1)) → False)) → False) → ((((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → False) → (n0 = (Nat.succ n1)))))) → ((((∀ n0 : Nat, (((n0 = 0) → False) → ((∀ n1 : Nat, ((n0 = (Nat.succ n1)) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (n0 + n1))) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (((Nat.succ n0) = 0) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n1) = 0) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) = (n0 + n2)) → (n1 = n2))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ n1))) → (((∃ n2 : Nat, ((n0 + n2) = n1)) → False) → (n0 = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (((n0 = 0) → False) → (∃ n1 : Nat, (n0 = (Nat.succ n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (n0 + n1)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))))))))) :=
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
