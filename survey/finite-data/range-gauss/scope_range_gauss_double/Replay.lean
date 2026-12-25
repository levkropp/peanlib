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
+ 83 2
* 83 4
s 85
= 84 86
imp 87 10
all 88
imp 89 10
v n5
* 2 86
+ 92 82
= 91 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 90 98
imp 99 10
s 24
* 101 4
s 102
= 32 103
imp 104 10
all 105
imp 106 10
* 2 103
+ 108 6
= 91 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 107 114
imp 115 10
= 25 0
imp 117 10
all 118
imp 119 10
= 25 91
imp 121 10
all 122
imp 123 10
* 24 26
s 125
= 32 126
imp 127 10
all 128
imp 129 10
* 2 126
+ 131 6
= 33 132
imp 133 10
all 134
imp 135 10
imp 136 10
imp 130 137
imp 138 10
+ 6 14
s 140
+ 141 2
* 101 26
s 143
= 142 144
imp 145 10
all 146
imp 147 10
* 2 144
+ 149 140
= 33 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 148 155
imp 156 10
imp 139 157
imp 124 158
all 159
all 160
s 83
* 2 162
* 31 6
= 163 164
imp 161 165
imp 120 166
imp 116 167
imp 100 168
all 169
all 170
all 171
all 172
all 173
= 162 82
= 2 82
imp 175 176
= 84 162
imp 178 10
all 179
imp 180 10
= 32 162
imp 182 10
all 183
imp 184 10
* 162 6
+ 186 2
* 24 14
= 187 188
imp 189 10
imp 185 190
imp 191 10
imp 192 10
all 193
imp 194 10
imp 181 195
imp 196 10
imp 177 197
imp 198 10
imp 165 199
all 200
all 201
imp 202 10
imp 174 203
imp 204 10
imp 205 10
imp 81 206
imp 207 10"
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
* 51 127
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 364 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
s 168
* 732 127
s 733
= 7 734
imp 735 89
all 736
imp 737 89
* 1 734
+ 739 5
= 364 740
imp 741 89
all 742
imp 743 89
imp 744 89
imp 738 745
imp 746 89
= 169 112
imp 748 89
all 749
imp 750 89
+ 5 17
s 752
+ 753 1
* 732 512
s 755
= 754 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 752
= 519 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 528 769
imp 511 770
all 771
all 772
s 51
* 1 774
* 6 5
= 775 776
imp 773 777
imp 751 778
imp 747 779
imp 731 780
all 781
all 782
all 783
all 784
all 785
+ 69 1
= 787 112
imp 788 89
imp 423 789
imp 790 89
= 17 0
= 5 0
imp 792 793
= 7 127
imp 795 89
all 796
imp 797 89
+ 348 1
= 799 127
imp 800 89
imp 798 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 493 806
imp 807 89
imp 794 808
imp 809 89
imp 791 810
all 811
all 812
all 813
all 814
= 774 0
imp 816 191
= 216 774
imp 818 89
all 819
imp 820 89
= 7 774
imp 822 89
all 823
imp 824 89
* 774 5
+ 826 1
* 168 17
= 827 828
imp 829 89
imp 825 830
imp 831 89
imp 832 89
all 833
imp 834 89
imp 821 835
imp 836 89
imp 817 837
imp 838 89
imp 777 839
all 840
all 841
imp 842 89
imp 786 843
imp 844 89
hyp
mp 716 846 846
mp 786 846 846
mp 842 848 846
intro 849
mp 845 847 850
intro 851
intro 852
* 774 1
+ 854 0
= 855 776
imp 856 89
imp 821 857
imp 858 89
imp 816 793
* 774 17
+ 861 1
* 283 112
= 862 863
imp 864 89
imp 825 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 821 870
imp 871 89
imp 860 872
imp 873 89
imp 832 874
= 827 863
imp 876 89
imp 825 877
imp 878 89
* 561 127
= 862 880
imp 881 89
imp 825 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 821 887
imp 888 89
imp 860 889
imp 890 89
imp 879 891
all 892
= 787 880
imp 894 89
imp 423 895
imp 896 89
* 563 364
= 799 898
imp 899 89
imp 798 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 493 905
imp 906 89
imp 794 907
imp 908 89
imp 897 909
all 910
all 911
spec 814 776 846
spec 912 774 913
spec 893 1 914
spec 875 0 915
+ 51 51
= 917 774
spec 819 51 846
= 1 774
= 1 917
= 917 1
+ 51 0
s 923
= 924 193
add0 51
law 926
refl 924
law 928
subst 925 923 51 927 929
addS 51 0
law 931
subst 922 924 774 930 932
refl 917
law 934
subst 921 917 774 933 935
refl 774
law 937
subst 920 774 917 936 938
mp 918 919 939
intro 940
mp 821 846 941
+ 826 0
= 943 1
+ 1 1
* 5 774
= 1 946
= 946 1
* 1 917
* 5 917
= 950 1
+ 52 52
* 5 51
+ 953 953
= 954 1
+ 1 52
+ 5 953
= 957 8
spec 53 1 846
refl 956
law 960
subst 958 52 1 959 961
+ 1 953
= 954 963
refl 952
law 965
subst 964 52 1 959 966
subst 955 956 945 962 967
* 5 216
+ 953 59
= 969 970
spec 74 1 846
spec 73 51 972
spec 971 51 973
subst 951 952 945 968 974
= 946 59
refl 775
law 977
subst 976 774 917 936 978
subst 948 949 945 975 979
subst 947 775 945 980 978
+ 945 0
add0 945
law 983
+ 1 0
= 943 985
= 826 1
* 917 1
* 917 5
= 989 1
+ 55 55
* 51 5
+ 992 992
= 993 1
+ 1 55
+ 5 992
= 996 8
spec 56 1 846
refl 995
law 999
subst 997 55 1 998 1000
+ 1 992
= 993 1002
refl 991
law 1004
subst 1003 55 1 998 1005
subst 994 995 945 1001 1006
= 988 991
+ 51 5
* 1009 1
+ 55 59
= 1010 1011
all 1012
spec 80 51 846
spec 1013 51 1014
spec 1008 1 1015
subst 990 991 945 1007 1016
= 826 64
refl 854
law 1019
subst 1018 774 917 936 1020
subst 987 988 945 1017 1021
refl 855
law 1023
subst 986 854 945 1022 1024
subst 944 982 945 984 1025
subst 944 945 775 981 1026
subst 944 775 776 846 1027
mp 856 942 1028
intro 1029
mp 859 916 1030
intro 1031
gen 1032
gen 1033
mp 842 853 1034
intro 1035
= 0 17
= 0 1
imp 1038 89
imp 229 1039
spec 189 0 846
spec 1040 17 1041
= 216 168
imp 1043 89
all 1044
imp 1045 89
imp 186 229
imp 1046 1047
imp 108 229
imp 225 1049
all 1050
spec 125 51 846
spec 1051 193 1052
spec 1048 17 1053
imp 97 220
spec 175 0 846
spec 1055 1 1056
spec 97 1 846
mp 97 1057 1058
mp 220 1054 1059
mp 423 846 846
intro 1061
intro 1062
mp 790 846 1063
intro 1064
dne 1065
mp 423 1060 1066
mp 493 1042 1067
= 1 112
refl 17
law 1070
subst 1069 17 0 846 1071
mp 1037 1068 1072
intro 1073
dne 1074
intro 1075
mp 794 846 1076
spec 804 1 846
mp 791 1078 846
intro 1079
intro 1080
mp 807 1077 1081
intro 1082
intro 1083
gen 1084
gen 1085
gen 1086
gen 1087
mp 815 1036 1088
intro 1089
= 7 756
imp 1091 89
all 1092
imp 1093 89
+ 761 5
= 519 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1102 777
all 1103
imp 798 1104
all 1105
s 283
* 1107 364
s 1108
= 7 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 5
= 512 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
= 775 828
imp 1122 1123
spec 1105 5 846
mp 751 1125 846
spec 1124 1 1126
mp 747 1127 846
intro 1128
s 6
+ 1130 1
= 1131 127
imp 1132 89
all 1133
imp 1134 89
s 732
* 1136 512
s 1137
= 7 1138
imp 1139 89
all 1140
imp 1141 89
* 1 1138
+ 1143 5
= 519 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
imp 1142 1149
imp 1150 89
* 1130 6
= 775 1152
imp 1151 1153
all 1154
imp 1135 1155
imp 1105 1156
all 1157
* 774 364
s 1159
= 7 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 5
= 512 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
* 51 0
= 775 1174
imp 1173 1175
all 1176
imp 493 1177
ind 1105
= 1 5
= 216 1160
imp 1181 89
all 1182
imp 1183 89
+ 1165 0
= 512 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
* 774 512
s 1193
= 169 1194
imp 1195 89
all 1196
imp 1197 89
* 1 1194
+ 1199 17
= 519 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 1198 1205
imp 1206 89
= 7 1194
imp 1208 89
all 1209
imp 1210 89
+ 1199 5
= 519 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
imp 1219 104
imp 1207 1220
* 774 519
s 1222
= 169 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 17
= 690 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
= 7 1223
imp 1237 89
all 1238
imp 1239 89
+ 1228 5
= 690 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
imp 1248 104
imp 1236 1249
all 1250
* 283 690
s 1252
= 169 1253
imp 1254 89
all 1255
imp 1256 89
v n9
* 1 1253
+ 1259 17
= 1258 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1257 1265
imp 1266 89
= 7 1253
imp 1268 89
all 1269
imp 1270 89
+ 1259 5
= 1258 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 1279 104
imp 1267 1280
all 1281
all 1282
v n10
= 1284 462
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 460 1289
imp 1290 89
= 1284 617
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 616 1296
imp 1297 89
imp 1298 104
imp 1291 1299
all 1300
all 1301
all 1302
spec 630 364 846
spec 1303 127 1304
spec 1283 51 1305
spec 1251 1 1306
spec 1221 0 1307
mp 1173 1308 846
+ 0 0
add0 0
law 1311
* 51 364
s 1313
= 216 1314
imp 1315 89
all 1316
imp 1317 89
* 1 1314
+ 1319 0
= 512 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1318 1325
imp 1326 89
= 216 364
imp 1328 89
all 1329
imp 1330 89
* 51 512
s 1332
= 7 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 5
= 519 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
+ 5 0
s 1347
+ 1348 1
= 1349 1194
imp 1350 89
all 1351
imp 1352 89
+ 1199 1347
= 519 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1346 1361
imp 1331 1362
* 732 519
s 1364
= 754 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 752
= 690 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 699 1378
imp 683 1379
all 1380
spec 1381 0 846
spec 1363 0 1382
mp 359 1383 846
mp 1327 1384 846
subst 1219 1310 0 1312 1385
mp 1192 1309 1386
refl 1
law 1388
subst 1180 1 0 1387 1389
* 0 774
= 1391 1
= 1 1174
mul0 51
law 1394
refl 1174
law 1396
subst 1393 1174 0 1395 1397
* 0 917
spec 49 917 846
= 1391 48
refl 1391
law 1402
subst 1401 774 917 936 1403
subst 1392 1399 0 1400 1404
subst 1392 0 1174 1398 1405
subst 1175 0 1 1390 1406
intro 1407
gen 1408
intro 1409
mp 1178 1179 1410
* 1107 519
s 1412
= 7 1413
imp 1414 89
all 1415
imp 1416 89
* 1 1413
+ 1418 5
= 690 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1417 1424
imp 1425 89
imp 1426 89
all 1427
* 168 690
s 1429
= 7 1430
imp 1431 89
all 1432
imp 1433 89
* 1 1430
+ 1435 5
= 1258 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1434 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
= 1284 318
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 307 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
all 1456
spec 335 512 846
spec 1457 364 1458
spec 1446 6 1459
* 732 168
= 946 1461
* 1107 283
= 775 1463
+ 1 168
= 1 17
+ 5 283
s 1467
+ 1468 1
s 1107
* 1470 519
s 1471
= 1469 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 1467
= 690 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
= 169 1472
imp 1486 89
all 1487
imp 1488 89
+ 1477 17
= 690 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1489 1495
imp 1496 89
s 561
s 1498
* 1499 690
s 1500
= 665 1501
imp 1502 89
all 1503
imp 1504 89
* 1 1501
+ 1506 112
= 1258 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1505 1512
imp 1513 89
= 7 1501
imp 1515 89
all 1516
imp 1517 89
+ 1506 5
= 1258 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
= 17 1
imp 1526 1527
imp 1514 1528
s 563
s 1530
* 1531 1258
s 1532
= 169 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 17
= 1284 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
= 7 1533
imp 1547 89
all 1548
imp 1549 89
+ 1538 5
= 1284 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 104
imp 1546 1559
all 1560
* 283 1284
s 1562
= 169 1563
imp 1564 89
all 1565
imp 1566 89
v n11
* 1 1563
+ 1569 17
= 1568 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1567 1575
imp 1576 89
= 7 1563
imp 1578 89
all 1579
imp 1580 89
+ 1569 5
= 1568 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 104
imp 1577 1590
all 1591
all 1592
v n12
= 1594 462
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 460 1599
imp 1600 89
= 1594 617
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 616 1606
imp 1607 89
imp 1608 104
imp 1601 1609
all 1610
all 1611
all 1612
spec 630 519 846
spec 1613 512 1614
spec 1593 732 1615
spec 1561 5 1616
spec 1529 1465 1617
mp 1497 1618 846
+ 1107 1
= 1620 512
imp 1621 89
all 1622
imp 1623 89
+ 1498 1
= 1625 519
imp 1626 89
all 1627
imp 1628 89
* 1498 690
s 1630
= 7 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 5
= 1258 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
+ 5 561
s 1645
+ 1646 1
= 1647 1501
imp 1648 89
all 1649
imp 1650 89
+ 1506 1645
= 1258 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1651 1657
imp 1658 89
imp 1644 1659
imp 1629 1660
= 169 690
imp 1662 89
all 1663
imp 1664 89
* 168 1258
s 1666
= 7 1667
imp 1668 89
all 1669
imp 1670 89
* 1 1667
+ 1672 5
= 1284 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1671 1678
imp 1679 89
* 732 1258
s 1681
= 754 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 752
= 1284 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1680 1695
imp 1665 1696
all 1697
spec 1698 168 846
spec 1661 1 1699
mp 1624 1700 846
mp 1426 1701 846
mp 1485 1619 1702
refl 5
law 1704
subst 1466 5 1465 1703 1705
* 1467 774
= 1707 1
* 168 774
+ 775 1709
* 283 774
+ 1 1711
= 1712 1463
= 775 863
imp 1644 1714
= 665 512
imp 1716 89
all 1717
imp 1718 89
= 665 1107
imp 1720 89
all 1721
imp 1722 89
= 562 1498
imp 1724 89
all 1725
imp 1726 89
= 1625 5
imp 1728 89
all 1729
imp 1730 89
= 562 5
imp 1732 89
all 1733
imp 1734 89
imp 1731 1735
imp 1727 1736
+ 563 1
= 1738 17
imp 1739 89
all 1740
imp 1741 89
= 1738 5
imp 1743 89
all 1744
imp 1745 89
imp 108 1746
imp 1742 1747
all 1748
spec 125 168 846
spec 1749 732 1750
spec 1737 364 1751
spec 102 168 846
mp 1723 1752 1753
mp 1624 1754 846
mp 1719 846 1755
spec 1715 1 1756
mp 1426 1757 846
subst 947 775 828 1758 978
+ 863 1711
= 1760 1
* 17 17
+ 17 1762
+ 17 1763
+ 17 1764
+ 51 1765
+ 51 1766
= 1 1463
= 1463 1
+ 51 17
+ 51 1770
* 1771 1770
+ 51 112
+ 51 1773
* 1774 1773
= 1775 1
+ 51 1764
+ 1770 1777
* 112 112
+ 112 1779
+ 112 1780
+ 51 1781
+ 1773 1782
= 1783 1
+ 17 1777
+ 51 1785
+ 112 1782
+ 51 1787
= 1788 216
+ 112 216
+ 51 113
= 1790 1791
+ 127 8
+ 5 128
= 1793 1794
all 1795
spec 34 17 846
spec 1796 51 1797
spec 1792 1764 1798
refl 1786
law 1800
subst 1789 1785 1766 1799 1801
+ 1773 1
= 1803 1791
+ 1009 1
+ 51 8
= 1805 1806
all 1807
spec 23 51 846
spec 1808 17 1809
spec 1804 1777 1810
subst 1784 1786 1767 1802 1811
* 51 1770
* 1770 1770
+ 1813 1814
* 51 1773
* 1773 1773
+ 1816 1817
= 1818 1
+ 1770 1814
+ 1773 1817
= 1821 1803
= 1817 1
+ 1770 1763
spec 1804 1763 1810
* 17 1770
+ 1813 1826
* 112 1773
+ 1816 1828
= 1829 1
+ 1770 1826
+ 1773 1828
= 1832 1803
= 1828 1
* 17 51
+ 1835 1762
* 112 51
+ 1837 1779
+ 1 1779
= 1838 1839
spec 53 17 846
refl 1836
law 1842
subst 1840 1835 17 1841 1843
* 112 216
+ 1837 238
= 1845 1846
* 127 8
* 127 5
* 127 1
+ 1849 1850
= 1848 1851
all 1852
spec 74 17 846
spec 1853 51 1854
spec 1847 17 1855
subst 1834 1836 1763 1844 1856
refl 1831
law 1858
subst 1833 1826 1763 1857 1859
+ 1 1828
= 1829 1861
= 1816 1
* 51 51
* 51 17
+ 1864 1865
* 51 112
+ 1864 1867
= 1868 1
+ 51 1865
+ 51 1867
= 1871 216
spec 56 17 846
refl 1870
law 1874
subst 1872 1865 17 1873 1875
+ 1 1867
= 1868 1877
spec 56 51 846
refl 1866
law 1880
subst 1878 1864 51 1879 1881
subst 1869 1870 1770 1876 1882
* 51 216
+ 1864 55
= 1884 1885
* 51 8
+ 992 55
= 1887 1888
all 1889
spec 74 51 846
spec 1890 51 1891
spec 1886 17 1892
subst 1863 1866 1770 1883 1893
refl 1827
law 1895
subst 1862 1813 1770 1894 1896
subst 1830 1831 1824 1860 1897
* 1773 1
+ 55 238
= 1899 1900
spec 1013 17 1014
spec 1901 1770 1902
subst 1823 1827 1824 1898 1903
subst 1823 1824 1777 1825 1904
refl 1820
law 1906
subst 1822 1814 1777 1905 1907
+ 1 1817
= 1818 1909
refl 1815
law 1911
subst 1910 1813 1770 1894 1912
subst 1819 1820 1778 1908 1913
* 1774 1
+ 55 1899
= 1915 1916
spec 1013 1770 1014
spec 1917 1770 1918
subst 1776 1815 1778 1914 1919
subst 1776 1778 1767 1812 1920
* 1771 168
* 1774 283
= 1923 1915
= 283 1
+ 17 51
+ 1 112
= 113 1927
spec 15 17 846
spec 1928 51 1929
+ 112 51
= 1 1931
= 1931 1
+ 17 0
s 1934
+ 112 0
s 1936
= 1937 193
add0 17
law 1939
refl 1935
law 1941
subst 1938 1934 17 1940 1942
addS 17 0
law 1944
subst 1933 1935 168 1943 1945
refl 1926
law 1947
subst 1932 1926 168 1946 1948
subst 1925 1926 1770 1930 1949
refl 1922
law 1951
subst 1924 168 1770 1950 1952
* 1 283
= 1463 1954
= 1107 1
+ 1770 51
+ 1773 51
= 1958 1
+ 51 1926
+ 51 1931
= 1961 216
refl 1960
law 1963
subst 1962 1926 1770 1930 1964
spec 1804 51 1810
subst 1959 1960 1771 1965 1966
s 1770
= 1 1958
+ 1770 0
s 1970
+ 1773 0
s 1972
= 1973 193
add0 1770
law 1975
refl 1971
law 1977
subst 1974 1970 1770 1976 1978
addS 1770 0
law 1980
subst 1959 1971 1968 1979 1981
refl 1957
law 1983
subst 1969 1957 1968 1982 1984
= 1107 193
refl 732
law 1987
subst 1986 168 1770 1950 1988
subst 1956 1968 1957 1985 1989
subst 1956 1957 1771 1967 1990
refl 1461
law 1992
subst 1955 732 1771 1991 1993
subst 1769 1922 1772 1953 1994
subst 1769 1772 1767 1921 1995
subst 1768 1461 1767 1996 1993
+ 17 17
+ 51 1998
+ 51 1999
+ 1763 2000
+ 112 112
+ 51 2002
+ 51 2003
+ 1780 2004
= 2005 1
+ 51 1777
+ 17 2007
+ 51 1782
+ 112 2009
= 2010 1
spec 1792 1777 1798
subst 2011 1786 1767 1802 2012
+ 1762 2000
+ 17 2014
+ 1779 2004
+ 112 2016
= 2017 113
= 2016 1
+ 1762 1999
+ 51 2020
+ 1779 2003
+ 51 2022
= 2023 216
= 2022 1
+ 1762 1998
+ 51 2026
+ 1779 2002
+ 51 2028
= 2029 216
= 2028 1
+ 1762 17
+ 17 2032
+ 1779 112
+ 112 2034
= 2035 113
+ 1779 1
= 2037 1839
spec 15 1762 846
spec 2038 17 2039
refl 2033
law 2041
subst 2036 2032 1763 2040 2042
+ 1779 113
+ 112 2037
= 2044 2045
* 127 127
+ 2047 8
+ 2047 1
+ 5 2049
= 2048 2050
all 2051
spec 34 1762 846
spec 2052 17 2053
spec 2046 17 2054
subst 2031 2033 1764 2043 2055
refl 2027
law 2057
subst 2030 2026 1764 2056 2058
+ 1779 216
+ 51 2037
= 2060 2061
spec 2052 51 2053
spec 2062 1998 2063
subst 2025 2027 1777 2059 2064
refl 2021
law 2066
subst 2024 2020 1777 2065 2067
spec 2062 1999 2063
subst 2019 2021 2007 2068 2069
refl 2015
law 2071
subst 2018 2014 2007 2070 2072
+ 1780 1
= 2074 2045
+ 127 5
+ 2076 1
= 2077 1793
all 2078
spec 23 17 846
spec 2079 1762 2080
spec 2075 2000 2081
subst 2006 2015 2008 2073 2082
subst 2006 2008 1767 2013 2083
+ 1763 1709
+ 1780 1711
= 2086 2074
= 1711 1
* 1770 917
* 1773 917
= 2090 1
+ 917 1998
+ 917 1
+ 51 216
= 2093 2094
spec 1808 51 1809
spec 2095 1998 2096
* 51 917
* 17 917
+ 2098 2099
* 112 917
+ 2098 2101
= 2102 1
+ 917 2099
+ 917 2101
= 2105 2093
= 2101 1
+ 1835 1835
+ 1837 1837
= 2109 1
+ 17 1835
+ 112 1837
= 2112 113
refl 2111
law 2114
subst 2113 1835 17 1841 2115
+ 1 1837
= 2109 2117
refl 2108
law 2119
subst 2118 1835 17 1841 2120
subst 2110 2111 1998 2116 2121
spec 1847 51 1855
subst 2107 2108 1998 2122 2123
refl 2104
law 2125
subst 2106 2099 1998 2124 2126
+ 1 2101
= 2102 2128
= 2098 1
+ 1864 1864
= 2131 1
+ 51 1864
= 2133 216
refl 2133
law 2135
subst 2134 1864 51 1879 2136
+ 1 1864
= 2131 2138
refl 2131
law 2140
subst 2139 1864 51 1879 2141
subst 2132 2133 917 2137 2142
spec 1886 51 1892
subst 2130 2131 917 2143 2144
refl 2100
law 2146
subst 2129 2098 917 2145 2147
subst 2103 2104 2092 2127 2148
spec 1901 917 1902
subst 2091 2100 2092 2149 2150
subst 2091 2092 2000 2097 2151
* 1770 774
* 1773 774
= 2154 1899
refl 2153
law 2156
subst 2155 774 917 936 2157
= 1711 775
refl 1709
law 2160
subst 2159 168 1770 1950 2161
subst 2088 2153 2089 2158 2162
subst 2088 2089 2000 2152 2163
refl 2085
law 2165
subst 2087 1709 2000 2164 2166
= 1760 1712
= 863 1
* 1770 17
* 1773 112
= 2171 1
+ 1865 1762
+ 1867 1779
= 2174 1839
refl 2173
law 2176
subst 2175 1865 17 1873 2177
spec 1901 17 1902
subst 2172 2173 1763 2178 2179
* 1 112
= 863 2181
refl 828
law 2183
subst 2182 168 1770 1950 2184
subst 2169 2170 1763 2180 2185
+ 828 1709
refl 2187
law 2188
subst 2168 828 1763 2186 2189
subst 1761 2085 2001 2167 2190
subst 1761 2001 1767 2084 2191
subst 1761 1767 1461 1997 2192
subst 1713 828 775 1759 2193
+ 1 1998
+ 1 2195
+ 51 2196
+ 51 2197
+ 946 1711
= 1 2199
= 2199 1
+ 945 2000
+ 5 5
+ 2203 2004
= 2204 1
+ 51 2195
+ 51 2206
+ 1 2207
+ 5 2002
+ 51 2209
+ 51 2210
+ 5 2211
= 2212 1
+ 1 2206
+ 51 2214
+ 5 2210
+ 51 2216
= 2217 216
+ 5 216
= 2219 1806
spec 34 1 846
spec 33 51 2221
spec 2220 2195 2222
refl 2215
law 2224
subst 2218 2214 2197 2223 2225
spec 2220 2206 2222
subst 2213 2215 2198 2226 2227
+ 1 2000
+ 1 2229
+ 5 2004
+ 5 2231
= 2232 8
= 2231 1
+ 1 1999
+ 51 2235
+ 5 2003
+ 51 2237
= 2238 216
spec 2220 1998 2222
refl 2236
law 2241
subst 2239 2235 2206 2240 2242
spec 2220 1999 2222
subst 2234 2236 2207 2243 2244
refl 2230
law 2246
subst 2233 2229 2207 2245 2247
+ 2203 1
+ 5 8
= 2249 2250
spec 23 1 846
spec 22 1 2252
spec 2251 2000 2253
subst 2205 2230 2208 2248 2254
subst 2205 2208 2198 2228 2255
+ 945 1709
+ 2203 1711
= 2258 2249
refl 2257
law 2260
subst 2259 1709 2000 2164 2261
= 2199 1712
refl 1710
law 2264
subst 2263 775 945 980 2265
subst 2201 2257 2202 2262 2266
subst 2201 2202 2198 2256 2267
subst 2200 1710 2198 2268 2265
+ 51 42
* 2270 917
+ 5 112
+ 51 2272
* 2273 917
= 2274 1
+ 917 2196
spec 2095 2196 2096
* 42 917
+ 2098 2278
* 2272 917
+ 2098 2280
= 2281 1
+ 917 2278
+ 917 2280
= 2284 2093
= 2280 1
+ 945 1998
spec 2251 1998 2253
+ 949 2099
+ 950 2101
= 2290 1
+ 945 2099
+ 2203 2101
= 2293 2249
refl 2292
law 2295
subst 2294 2099 1998 2124 2296
= 2290 2128
refl 2289
law 2299
subst 2298 949 945 975 2300
subst 2291 2292 2287 2297 2301
* 2272 1
+ 59 238
= 2303 2304
spec 80 1 846
spec 79 17 2306
spec 2305 917 2307
subst 2286 2289 2287 2302 2308
subst 2286 2287 2196 2288 2309
refl 2283
law 2311
subst 2285 2278 2196 2310 2312
+ 1 2280
= 2281 2314
refl 2279
law 2316
subst 2315 2098 917 2145 2317
subst 2282 2283 2276 2313 2318
* 2273 1
+ 55 2303
= 2320 2321
spec 1013 42 1014
spec 2322 917 2323
subst 2275 2279 2276 2319 2324
subst 2275 2276 2198 2277 2325
* 2270 774
* 2273 774
= 2328 2320
refl 2327
law 2330
subst 2329 774 917 936 2331
= 1707 775
= 1467 1
+ 1 1770
spec 2220 17 2222
= 1467 8
refl 1465
law 2338
subst 2337 168 1770 1950 2339
subst 2334 2335 2270 2336 2340
* 1465 774
refl 2342
law 2343
subst 2333 1465 2270 2341 2344
subst 1708 2327 2271 2332 2345
subst 1708 2271 2198 2326 2346
subst 1708 2198 1710 2269 2347
subst 1708 1710 1461 2194 2348
subst 1464 1465 5 1706 2349
mp 1462 846 2350
intro 2351
gen 2352
mp 1428 1460 2353
intro 2354
dne 2355
intro 2356
gen 2357
intro 2358
intro 2359
gen 2360
mp 1158 1411 2361
mp 1106 1129 2362
intro 2363
intro 2364
intro 2365
intro 2366
gen 2367
gen 2368
gen 2369
gen 2370
gen 2371
mp 786 1090 2372
intro 2373
imp 363 268
imp 229 2375
all 2376
+ 364 17
+ 2378 1
= 2379 5
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 229 2387
imp 2388 89
imp 2389 89
all 2390
+ 512 112
+ 2392 1
= 2393 5
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 271 2398
imp 2399 89
imp 2400 89
imp 229 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
spec 281 113 846
spec 2406 5 2407
* 563 5
s 2409
= 562 2410
imp 2411 89
all 2412
imp 2413 89
* 1 2410
+ 2415 127
= 17 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2414 2421
imp 2422 89
= 169 519
imp 2424 89
all 2425
imp 2426 89
imp 1443 325
imp 2427 2428
all 2429
all 2430
imp 2431 89
imp 2423 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 699 650
imp 683 2441
all 2442
all 2443
imp 2444 89
all 2445
+ 364 1
= 2447 5
imp 2448 89
all 2449
imp 2450 89
= 8 364
imp 2452 89
all 2453
imp 2454 89
imp 2455 268
imp 229 2456
all 2457
+ 512 1
= 2459 5
imp 2460 89
all 2461
imp 2462 89
imp 1443 650
imp 2427 2464
all 2465
all 2466
imp 2467 89
all 2468
imp 2469 89
imp 2463 2470
imp 2458 2471
imp 229 2472
+ 519 1
= 2474 5
imp 2475 89
all 2476
imp 2477 89
imp 1680 650
imp 511 2479
all 2480
all 2481
imp 2482 89
all 2483
imp 2484 89
imp 2478 2485
imp 271 2486
imp 229 2487
all 2488
+ 690 1
= 2490 5
imp 2491 89
all 2492
imp 2493 89
= 1568 521
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 518 2499
imp 2500 89
imp 2501 650
imp 511 2502
all 2503
all 2504
imp 2505 89
all 2506
imp 2507 89
imp 2494 2508
imp 271 2509
imp 229 2510
all 2511
all 2512
spec 663 127 846
spec 2513 112 2514
spec 2489 17 2515
spec 2473 1 2516
mp 229 2517 846
mp 2377 2518 846
= 2447 2378
imp 2520 89
all 2521
imp 2522 89
= 2459 2392
imp 2524 89
all 2525
imp 2526 89
imp 2397 2463
imp 2527 2528
= 2474 17
imp 2530 89
all 2531
imp 2532 89
imp 108 2478
imp 2533 2534
all 2535
spec 125 127 846
spec 2536 2076 2537
spec 2529 1 2538
= 2076 2076
spec 2521 5 846
refl 2076
law 2542
mp 2540 2541 2543
intro 2544
mp 2523 2539 2545
mp 2383 2546 846
mp 2451 2519 2547
s 512
* 2549 5
s 2550
= 1738 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 364
= 17 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
imp 1680 325
imp 1665 2565
all 2566
all 2567
imp 2568 89
imp 2564 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
* 563 112
s 2578
= 562 2579
imp 2580 89
all 2581
imp 2582 89
* 1 2579
+ 2584 127
= 5 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 381
imp 2593 89
all 2594
imp 2595 89
* 1 381
+ 2597 5
= 127 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
= 112 2598
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2596 2610
imp 2611 89
imp 2605 2612
imp 2427 2613
all 2614
all 2615
imp 2616 89
imp 2592 2617
imp 2618 89
imp 2619 89
all 2620
imp 2455 416
imp 229 2622
all 2623
= 8 512
imp 2625 89
all 2626
imp 2627 89
imp 2628 497
imp 229 2629
all 2630
* 2549 127
s 2632
= 169 2633
imp 2634 89
all 2635
imp 2636 89
* 1 2633
+ 2638 17
= 5 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
= 364 521
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 518 2651
imp 2652 89
imp 2653 535
imp 1665 2654
all 2655
all 2656
imp 2657 89
imp 2646 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 264 2663
imp 2631 2664
imp 493 2665
imp 264 368
imp 229 2667
all 2668
= 169 384
imp 2670 89
all 2671
imp 2672 89
* 1 384
+ 2674 17
= 5 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
= 512 692
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 689 2687
imp 2688 89
= 112 692
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 689 2694
imp 2695 89
imp 2689 2696
imp 511 2697
all 2698
all 2699
imp 2700 89
imp 2682 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 363 2706
imp 2669 2707
imp 359 2708
all 2709
spec 551 1 846
spec 550 5 2711
spec 2710 112 2712
spec 2666 17 2713
mp 225 2714 846
mp 2624 2715 846
= 2393 17
imp 2717 89
all 2718
imp 2719 89
= 113 2392
imp 2721 89
all 2722
imp 2723 89
+ 519 127
= 128 2725
imp 2726 89
all 2727
imp 2728 89
+ 2725 1
= 2730 5
imp 2731 89
all 2732
imp 2733 89
imp 2734 635
imp 2729 2735
= 2447 17
imp 2737 89
all 2738
imp 2739 89
imp 108 2451
imp 2740 2741
all 2742
spec 125 17 846
spec 2743 2378 2744
spec 2736 5 2745
+ 17 364
= 2747 2378
spec 2722 364 846
spec 1928 364 1929
mp 2748 2749 2750
intro 2751
mp 2724 2746 2752
mp 2720 2753 846
mp 117 2716 2754
+ 2549 1
s 519
* 2757 5
s 2758
= 2756 2759
imp 2760 89
all 2761
imp 2762 89
* 1 2759
+ 2764 512
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2763 2770
imp 2771 89
= 169 1258
imp 2773 89
all 2774
imp 2775 89
* 168 1284
s 2777
= 7 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 5
= 1568 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 325
imp 2776 2792
all 2793
all 2794
imp 2795 89
imp 2772 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
spec 2802 1 846
imp 1443 2612
imp 2427 2806
all 2807
all 2808
imp 2809 89
imp 2592 2810
imp 2811 89
spec 2572 17 846
mp 2592 846 846
= 665 690
imp 2815 89
all 2816
imp 2817 89
* 283 512
s 2819
= 7 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 5
= 364 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
= 127 2826
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2824 2838
imp 2839 89
imp 2833 2840
imp 2818 2841
= 364 692
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 689 2847
imp 2848 89
imp 2689 2849
imp 2776 2850
all 2851
spec 2852 5 846
spec 2842 1 2853
mp 2427 2854 846
* 283 1258
s 2856
= 7 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 5
= 1284 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
imp 2870 2833
imp 2818 2871
imp 2791 2689
imp 2776 2873
all 2874
spec 2875 5 846
spec 2872 1 2876
mp 2427 2877 846
mp 1443 2878 846
mp 2605 2855 2879
intro 2880
intro 2881
gen 2882
gen 2883
mp 2809 2814 2884
intro 2885
mp 2812 2813 2886
intro 2887
mp 2574 2805 2888
intro 2889
intro 2890
mp 2616 846 846
intro 2892
intro 2893
mp 2618 846 2894
intro 2895
dne 2896
mp 2616 2891 2897
intro 2898
intro 2814
intro 2900
mp 2618 846 2901
intro 2902
dne 2903
mp 2592 2899 2904
intro 2905
mp 2619 2906 846
mp 2804 846 2907
intro 2908
gen 2909
mp 2621 2755 2910
intro 2911
dne 2912
mp 2577 846 2913
intro 2914
gen 2915
mp 2446 2548 2916
intro 2917
dne 2918
intro 2919
mp 2383 846 846
intro 2921
intro 2922
mp 2385 846 2923
intro 2924
dne 2925
mp 2383 2920 2926
intro 2927
mp 2377 846 846
intro 2929
intro 2930
mp 2385 846 2931
intro 2932
dne 2933
mp 2377 2928 2934
intro 2935
mp 2386 846 846
intro 2937
intro 2938
mp 2388 846 2939
intro 2940
dne 2941
mp 2386 2936 2942
intro 2943
mp 229 846 846
intro 2945
intro 2946
mp 2388 846 2947
intro 2948
dne 2949
mp 229 2944 2950
intro 2951
mp 2389 2952 846
mp 2440 846 2953
intro 2954
gen 2955
mp 2391 2408 2956
intro 2957
dne 2958
gen 2959
gen 2960
gen 2961
gen 2962
mp 716 2374 2963
intro 2964
= 169 127
imp 2966 89
all 2967
imp 2968 89
imp 699 2612
imp 2969 2970
all 2971
all 2972
imp 2973 89
all 2974
imp 2975 89
imp 264 2976
all 2977
= 25 17
imp 2979 89
all 2980
imp 2981 89
spec 2977 5 846
spec 92 5 846
mp 2982 2983 2984
intro 2985
= 169 561
imp 2987 89
all 2988
imp 2989 89
imp 2990 2970
all 2991
all 2992
imp 2993 89
all 2994
imp 2995 89
imp 423 2996
imp 2977 2997
all 2998
= 2 17
imp 3000 89
all 3001
imp 3002 89
= 169 0
imp 3004 89
all 3005
imp 3006 89
imp 3007 651
all 3008
all 3009
imp 3010 89
all 3011
imp 3012 89
imp 3003 3013
ind 2977
= 512 2598
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 2596 3020
imp 3021 89
= 0 318
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 307 3027
imp 3028 89
imp 3022 3029
imp 3007 3030
all 3031
all 3032
spec 3011 0 846
= 169 17
imp 3035 89
all 3036
imp 3037 89
spec 181 5 846
= 665 0
imp 3040 89
all 3041
imp 3042 89
= 665 5
imp 3044 89
all 3045
imp 3046 89
imp 97 3047
imp 3043 3048
= 562 17
imp 3050 89
all 3051
imp 3052 89
imp 108 1735
imp 3053 3054
all 3055
spec 125 6 846
spec 3056 0 3057
spec 3049 5 3058
mp 3007 3059 846
spec 97 5 846
mp 3003 3060 3061
mp 3038 3039 3062
intro 3063
dne 3064
intro 3065
intro 3066
gen 3067
gen 3068
mp 3033 3034 3069
intro 3070
intro 3071
mp 3014 3015 3072
mp 264 846 846
= 169 563
imp 3075 89
all 3076
imp 3077 89
imp 1443 535
imp 3078 3079
all 3080
all 3081
imp 3082 89
all 3083
imp 3084 89
= 519 2826
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 2824 3090
imp 3091 89
imp 3092 89
all 3093
imp 699 89
all 3095
imp 3096 89
= 1258 318
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 307 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
all 3107
spec 335 364 846
spec 3108 127 3109
spec 3097 5 3110
= 169 2549
imp 3112 89
all 3113
imp 3114 89
imp 1680 2696
imp 3115 3116
all 3117
all 3118
imp 3119 89
all 3120
imp 3121 89
* 561 364
s 3123
= 169 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 17
= 5 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
imp 2849 2696
imp 683 3138
all 3139
all 3140
imp 3141 89
imp 3137 3142
imp 3143 89
imp 3144 89
all 3145
= 59 512
imp 3147 89
all 3148
imp 3149 89
imp 2455 3150
imp 229 3151
all 3152
* 563 512
s 3154
= 169 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 17
= 5 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
= 512 1436
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 1434 3173
imp 3174 89
= 112 1436
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 1434 3180
imp 3181 89
imp 3175 3182
imp 2427 3183
all 3184
all 3185
imp 3186 89
imp 3168 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2455 3192
imp 3153 3193
imp 1331 3194
= 216 512
imp 3196 89
all 3197
imp 3198 89
= 59 519
imp 3200 89
all 3201
imp 3202 89
imp 264 3203
imp 229 3204
all 3205
* 283 519
s 3207
= 169 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 17
= 5 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
= 519 1673
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 1671 3226
imp 3227 89
= 112 1673
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 1671 3233
imp 3234 89
imp 3228 3235
imp 511 3236
all 3237
all 3238
imp 3239 89
imp 3221 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 2628 3245
imp 3206 3246
imp 3199 3247
all 3248
= 690 521
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 518 3254
imp 3255 89
imp 3256 535
imp 511 3257
all 3258
all 3259
imp 3260 89
imp 507 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 264 3266
imp 500 3267
imp 493 3268
all 3269
all 3270
spec 551 5 846
spec 3271 112 3272
spec 3249 17 3273
spec 3195 1 3274
mp 359 3275 846
= 8 519
imp 3277 89
all 3278
imp 3279 89
imp 3280 3150
imp 229 3281
spec 3282 1 846
mp 229 3283 846
= 128 512
imp 3285 89
all 3286
imp 3287 89
= 25 364
imp 3289 89
all 3290
imp 3291 89
imp 2451 108
imp 3292 3293
spec 125 1 846
spec 124 112 3295
spec 3294 364 3296
mp 363 3297 846
mp 3288 3298 846
mp 2628 3284 3299
intro 3300
intro 3301
gen 3302
mp 371 3276 3303
= 2474 127
imp 3305 89
all 3306
imp 3307 89
= 25 690
imp 3309 89
all 3310
imp 3311 89
imp 2494 108
imp 3312 3313
spec 124 512 3295
spec 3314 112 3315
* 561 519
s 3317
= 7 3318
imp 3319 89
all 3320
imp 3321 89
* 1 3318
+ 3323 5
= 690 3324
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
imp 3322 3329
imp 3330 89
= 8 690
imp 3332 89
all 3333
imp 3334 89
imp 3331 3335
= 8 1258
imp 3337 89
all 3338
imp 3339 89
imp 1443 3340
all 3341
= 8 1284
imp 3343 89
all 3344
imp 3345 89
imp 1453 3346
all 3347
all 3348
spec 556 512 846
spec 3349 364 3350
spec 3342 17 3351
spec 3336 1 3352
mp 3092 3353 846
mp 3280 3316 3354
mp 3308 3355 846
mp 363 3304 3356
= 169 2757
imp 3358 89
all 3359
imp 3360 89
imp 2791 3182
imp 3361 3362
all 3363
all 3364
imp 3365 89
all 3366
imp 3367 89
spec 3366 1 846
= 5 364
imp 3370 89
= 665 519
imp 3372 89
all 3373
imp 3374 89
= 512 1272
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 1271 3380
imp 3381 89
= 127 1272
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 1271 3387
imp 3388 89
imp 3382 3389
imp 3375 3390
= 364 1673
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 1671 3396
imp 3397 89
imp 3228 3398
imp 1665 3399
all 3400
spec 3401 5 846
spec 3391 1 3402
mp 683 3403 846
imp 1589 3382
imp 3375 3405
* 168 1568
s 3407
= 7 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 5
= 1594 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 3228
imp 1665 3422
all 3423
spec 3424 5 846
spec 3406 1 3425
mp 683 3426 846
mp 1680 3427 846
mp 2849 3404 3428
intro 3429
= 25 512
imp 3431 89
all 3432
imp 3433 89
imp 1527 89
imp 3435 3047
imp 121 3436
spec 210 5 846
spec 3437 364 3438
= 665 6
imp 3440 89
all 3441
imp 3442 89
imp 3443 121
spec 252 5 846
spec 3444 364 3445
mp 3115 3446 846
mp 3434 3439 3447
mp 3371 3448 846
mp 683 3430 3449
mp 2696 846 3450
intro 3451
* 6 690
s 3453
= 169 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 17
= 127 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
subst 1466 5 364 846 1705
* 2549 1258
s 3469
= 7 3470
imp 3471 89
all 3472
imp 3473 89
* 1 3470
+ 3475 5
= 1284 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 3474 3481
imp 3482 89
* 2757 690
s 3484
= 7 3485
imp 3486 89
all 3487
imp 3488 89
* 1 3485
+ 3490 5
= 127 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3489 3496
imp 3497 89
= 562 3470
imp 3499 89
all 3500
imp 3501 89
+ 3475 127
= 1284 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
* 2757 1284
s 3511
= 1738 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 364
= 1568 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
= 7 3512
imp 3526 89
all 3527
imp 3528 89
+ 3517 5
= 1568 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
= 127 1
imp 3537 3538
imp 3525 3539
s 690
* 3541 1568
s 3542
= 169 3543
imp 3544 89
all 3545
imp 3546 89
* 1 3543
+ 3548 17
= 1594 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
= 7 3543
imp 3557 89
all 3558
imp 3559 89
+ 3548 5
= 1594 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3568 104
imp 3556 3569
all 3570
* 283 1594
s 3572
= 169 3573
imp 3574 89
all 3575
imp 3576 89
v n13
* 1 3573
+ 3579 17
= 3578 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3577 3585
imp 3586 89
= 7 3573
imp 3588 89
all 3589
imp 3590 89
+ 3579 5
= 3578 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3599 104
imp 3587 3600
all 3601
all 3602
v n14
= 3604 462
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 460 3609
imp 3610 89
= 3604 617
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 616 3616
imp 3617 89
imp 3618 104
imp 3611 3619
all 3620
all 3621
all 3622
spec 630 1258 846
spec 3623 690 3624
spec 3603 364 3625
spec 3571 112 3626
spec 3540 1 3627
mp 3510 3628 846
mp 3483 3629 846
subst 3498 112 1 3630 846
intro 3631
* 6 1284
s 3633
= 169 3634
imp 3635 89
all 3636
imp 3637 89
* 1 3634
+ 3639 17
= 1568 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
imp 3638 3645
imp 3646 89
= 1 512
refl 364
law 3649
subst 3648 364 5 3468 3650
subst 3647 5 364 3651 846
mp 3483 3632 3652
subst 3467 364 5 3468 3653
mp 2696 846 3654
intro 3655
mp 3371 3452 3656
intro 3657
dne 3658
intro 3659
intro 3660
gen 3661
gen 3662
mp 3119 3369 3663
intro 3664
intro 3665
mp 3141 846 846
intro 3667
intro 3668
mp 3143 846 3669
intro 3670
dne 3671
mp 3141 3666 3672
intro 3673
mp 3137 846 846
intro 3675
intro 3676
mp 3143 846 3677
intro 3678
dne 3679
mp 3137 3674 3680
intro 3681
mp 3144 3682 846
mp 3368 846 3683
intro 3684
gen 3685
mp 3146 3357 3686
intro 3687
dne 3688
mp 3122 846 3689
intro 3690
gen 3691
mp 3094 3111 3692
intro 3693
dne 3694
mp 3085 846 3695
intro 3696
gen 3697
mp 2975 3074 3698
intro 3699
dne 3700
intro 3701
= 25 168
imp 3703 89
all 3704
imp 3705 89
imp 186 108
imp 3706 3707
spec 124 193 3295
spec 3708 17 3709
spec 102 1 846
mp 102 3710 3711
mp 423 3712 846
mp 264 3702 3713
intro 3714
intro 3715
gen 3716
mp 2999 3073 3717
mp 2978 2986 3718
intro 3719
intro 3720
intro 3721
gen 3722
gen 3723
gen 3724
gen 3725
mp 664 2965 3726
intro 3727
+ 470 5
= 3729 364
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 616 3734
imp 3735 89
+ 470 17
= 3737 364
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 460 3742
imp 3743 89
= 665 3124
imp 3745 89
all 3746
imp 3747 89
* 3124 1
+ 3749 112
= 3750 512
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
= 7 3124
imp 3758 89
all 3759
imp 3760 89
+ 3749 5
= 3762 512
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3761 3767
imp 3768 89
imp 3769 1527
imp 3757 3770
* 3155 1
+ 3772 17
= 3773 519
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3159 3778
imp 3779 89
= 7 3155
imp 3781 89
all 3782
imp 3783 89
+ 3772 5
= 3785 519
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3784 3790
imp 3791 89
imp 3792 104
imp 3780 3793
all 3794
= 587 690
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 586 3800
imp 3801 89
= 289 690
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 287 3807
imp 3808 89
imp 3809 104
imp 3802 3810
all 3811
all 3812
spec 606 127 846
spec 3813 302 3814
spec 3795 5 3815
spec 3771 1 3816
+ 3129 5
= 512 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3761 3823
imp 3824 89
imp 3825 3769
* 514 1
+ 3827 5
= 3828 519
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 518 3833
imp 3834 89
imp 528 3835
all 3836
= 690 318
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 307 3842
imp 3843 89
= 309 690
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
imp 307 3849
imp 3850 89
imp 3844 3851
all 3852
all 3853
spec 611 127 846
spec 3854 112 3855
spec 3837 17 3856
spec 3826 5 3857
mp 469 3858 846
mp 3744 3817 3859
spec 3826 1 3857
mp 624 3861 846
mp 3736 3860 3862
intro 3863
intro 3864
gen 3865
gen 3866
gen 3867
gen 3868
gen 3869
mp 631 3728 3870
intro 3871
mp 307 846 846
intro 3873
intro 3874
mp 324 846 3875
intro 3876
dne 3877
mp 307 846 3878
mp 322 846 846
intro 3880
intro 3881
mp 324 846 3882
intro 3883
dne 3884
spec 3739 1 846
* 428 5
+ 3887 17
= 3888 1
= 1 364
refl 127
law 3891
subst 3890 127 318 846 3892
= 3888 42
= 470 461
spec 66 303 846
spec 3895 1 3896
refl 309
law 3898
subst 3894 308 317 3897 3899
subst 3889 318 127 3893 3900
mp 310 3886 3901
intro 3902
mp 3741 846 3903
intro 3904
gen 3905
mp 321 3885 3906
intro 3907
dne 3908
mp 313 3879 3909
intro 3910
intro 3911
gen 3912
gen 3913
gen 3914
gen 3915
mp 612 3872 3916
intro 3917
imp 573 89
all 3919
= 112 17
+ 568 17
= 569 3922
+ 1 127
= 3924 1927
= 127 112
imp 3925 3926
+ 1 364
= 3928 13
= 364 5
imp 3929 3930
all 3931
spec 46 112 846
spec 3932 17 3933
spec 3927 568 3934
* 563 17
+ 3936 127
= 3937 1
= 512 1
* 563 1
+ 3940 112
+ 3936 112
= 3941 3942
imp 264 1527
imp 121 3944
spec 214 5 846
spec 3945 1 3946
= 665 563
imp 3948 89
all 3949
imp 3950 89
= 562 2549
imp 3952 89
all 3953
imp 3954 89
+ 2409 112
= 3956 512
+ 3940 127
= 3958 512
imp 3959 204
imp 3957 3960
imp 3955 3961
= 1738 2757
imp 3963 89
all 3964
imp 3965 89
+ 2550 127
= 3967 519
* 2549 1
+ 3969 364
= 3970 519
imp 3971 204
imp 3968 3972
imp 3966 3973
all 3974
= 2756 3541
imp 3976 89
all 3977
imp 3978 89
+ 2758 364
= 3980 690
* 2757 1
+ 3982 17
= 3983 690
imp 3984 204
imp 3981 3985
imp 3979 3986
all 3987
all 3988
s 1258
= 562 3990
imp 3991 89
all 3992
imp 3993 89
* 3541 5
+ 3995 112
= 3996 1258
* 3541 1
+ 3998 17
= 3999 1258
imp 4000 204
imp 3997 4001
imp 3994 4002
all 4003
all 4004
all 4005
= 569 1284
= 572 1284
imp 4008 204
imp 4007 4009
imp 567 4010
all 4011
all 4012
all 4013
all 4014
spec 581 364 846
spec 4015 127 4016
spec 4006 17 4017
spec 3989 112 4018
spec 3975 1 4019
spec 3962 5 4020
mp 3951 4021 846
mp 573 4022 846
mp 570 4023 846
mp 108 3947 4024
= 1738 2549
imp 4026 89
all 4027
imp 4028 89
= 3937 512
= 3941 512
imp 4031 264
imp 4030 4032
imp 4029 4033
= 2756 2757
imp 4035 89
all 4036
imp 4037 89
+ 2550 364
= 4039 519
+ 3969 127
= 4041 519
imp 4042 204
imp 4040 4043
imp 4038 4044
all 4045
+ 2757 1
= 4047 3541
imp 4048 89
all 4049
imp 4050 89
+ 2758 512
= 4052 690
imp 4053 3985
imp 4051 4054
all 4055
all 4056
spec 4006 112 4017
spec 4057 17 4058
spec 4046 5 4059
spec 4034 1 4060
mp 567 4061 846
mp 570 4062 846
mp 573 4063 846
mp 204 4025 4064
subst 1466 5 1 4065 1705
subst 1180 1 5 4066 1389
refl 3922
law 4068
subst 3943 5 1 4067 4069
= 1 3956
refl 572
law 4072
subst 4071 572 364 846 4073
subst 3939 572 3922 4070 4074
subst 3938 364 3922 4075 846
mp 3923 3935 4076
mp 3921 846 4077
intro 4078
gen 4079
mp 3920 846 4080
intro 4081
dne 4082
mp 37 846 4083
intro 4084
gen 4085
mp 590 846 4086
intro 4087
dne 4088
intro 4089
mp 598 846 846
intro 4091
intro 4092
mp 600 846 4093
intro 4094
dne 4095
mp 598 4090 4096
intro 4097
mp 287 846 846
intro 4099
intro 4100
mp 600 846 4101
intro 4102
dne 4103
mp 287 4098 4104
intro 4105
mp 601 4106 846
intro 4107
mp 591 846 846
intro 4109
intro 4110
mp 593 846 4111
intro 4112
dne 4113
mp 591 4108 4114
intro 4115
mp 586 846 846
intro 4117
intro 4118
mp 593 846 4119
intro 4120
dne 4121
mp 586 4116 4122
intro 4123
mp 594 4124 846
intro 4125
intro 4126
gen 4127
gen 4128
gen 4129
gen 4130
mp 607 3918 4131
intro 4132
s 3937
+ 4134 1
= 4135 3937
imp 4136 89
all 4137
imp 4138 89
spec 181 569 846
+ 3956 1
= 4141 3937
imp 4142 89
all 4143
imp 4144 89
= 4135 3956
imp 4146 89
all 4147
imp 4148 89
* 2549 112
+ 4150 364
s 4151
+ 4152 1
* 2549 17
+ 4154 127
= 4153 4155
imp 4156 89
all 4157
imp 4158 89
+ 4155 1
= 4160 5
imp 4161 89
all 4162
imp 4163 89
= 4153 5
imp 4165 89
all 4166
imp 4167 89
imp 4164 4168
imp 4159 4169
* 2757 127
+ 4171 512
s 4172
+ 4173 1
= 4174 17
imp 4175 89
all 4176
imp 4177 89
= 4174 5
imp 4179 89
all 4180
imp 4181 89
imp 108 4182
imp 4178 4183
all 4184
s 569
spec 125 4186 846
spec 4185 572 4187
spec 4170 569 4188
+ 3936 563
+ 4190 1
= 4191 3956
imp 4192 89
all 4193
imp 4194 89
= 4135 4190
imp 4196 89
all 4197
imp 4198 89
+ 4150 2549
= 4153 4200
imp 4201 89
all 4202
imp 4203 89
+ 4200 1
= 4205 5
imp 4206 89
all 4207
imp 4208 89
imp 4209 4168
imp 4204 4210
+ 568 561
spec 4185 4212 4187
spec 4211 572 4213
+ 3936 561
+ 4215 1
= 4216 4190
imp 4217 89
all 4218
imp 4219 89
= 4135 4215
imp 4221 89
all 4222
imp 4223 89
+ 4150 563
= 4153 4225
imp 4226 89
all 4227
imp 4228 89
+ 4225 1
= 4230 5
imp 4231 89
all 4232
imp 4233 89
imp 4234 4168
imp 4229 4235
+ 568 283
spec 4185 4237 4187
spec 4236 4212 4238
= 4186 4237
= 4134 1
imp 4241 4168
spec 110 4186 846
spec 4242 4237 4243
= 1 4215
addS 568 112
law 4246
refl 4237
law 4248
subst 4245 4237 4186 4247 4249
mp 4240 4244 4250
mp 4224 4239 4251
+ 3936 1
= 4253 3936
imp 4254 89
all 4255
imp 4256 89
+ 4150 1
= 4258 4150
imp 4259 89
all 4260
imp 4261 89
+ 4150 5
= 4230 4263
imp 4264 89
all 4265
imp 4266 89
imp 1746 4267
imp 4262 4268
+ 4171 1
= 4270 4171
imp 4271 89
all 4272
imp 4273 89
+ 4171 17
+ 4275 1
+ 4171 5
= 4276 4277
imp 4278 89
all 4279
imp 4280 89
imp 108 4281
imp 4274 4282
all 4283
* 3541 364
+ 4285 1
= 4286 112
imp 4287 89
all 4288
imp 4289 89
+ 4285 17
+ 4291 1
= 4292 135
imp 4293 89
all 4294
imp 4295 89
imp 108 4296
imp 4290 4297
all 4298
all 4299
spec 144 568 846
spec 4300 568 4301
spec 4284 283 4302
spec 4269 561 4303
spec 92 568 846
mp 4257 4304 4305
mp 567 4306 846
mp 4220 4252 4307
mp 4199 4214 4308
+ 2409 1
= 4310 3956
imp 4311 89
all 4312
imp 4313 89
= 4191 2409
imp 4315 89
all 4316
imp 4317 89
= 4205 4154
imp 4319 89
all 4320
imp 4321 89
+ 4154 1
= 4323 5
imp 4324 89
all 4325
imp 4326 89
imp 4327 4209
imp 4322 4328
+ 4171 2757
+ 4330 1
= 4331 17
imp 4332 89
all 4333
imp 4334 89
= 4331 5
imp 4336 89
all 4337
imp 4338 89
imp 108 4339
imp 4335 4340
all 4341
spec 125 4212 846
spec 4342 571 4343
spec 4329 572 4344
* 563 168
+ 4346 1
= 4347 2409
imp 4348 89
all 4349
imp 4350 89
= 4191 4346
imp 4352 89
all 4353
imp 4354 89
* 2549 283
= 4205 4356
imp 4357 89
all 4358
imp 4359 89
+ 4356 1
= 4361 5
imp 4362 89
all 4363
imp 4364 89
imp 4365 4209
imp 4360 4366
* 561 6
spec 4342 4368 4343
spec 4367 571 4369
= 4212 4368
= 4190 1
imp 4372 4209
spec 110 4212 846
spec 4373 4368 4374
= 1 4346
mulS 561 5
law 4377
refl 4368
law 4379
subst 4376 4368 4212 4378 4380
mp 4371 4375 4381
mp 4355 4370 4382
= 1738 563
imp 4384 89
all 4385
imp 4386 89
= 2756 2549
imp 4388 89
all 4389
imp 4390 89
= 4361 2550
imp 4392 89
all 4393
imp 4394 89
imp 3047 4395
imp 4391 4396
= 4047 2757
imp 4398 89
all 4399
imp 4400 89
* 2757 17
+ 4402 1
= 4403 2758
imp 4404 89
all 4405
imp 4406 89
imp 108 4407
imp 4401 4408
all 4409
+ 3541 1
= 4411 112
imp 4412 89
all 4413
imp 4414 89
* 3541 17
+ 4416 1
= 4417 148
imp 4418 89
all 4419
imp 4420 89
imp 108 4421
imp 4415 4422
all 4423
all 4424
spec 157 561 846
spec 4425 561 4426
spec 4410 6 4427
spec 4397 1 4428
spec 92 561 846
mp 4387 4429 4430
mp 186 4431 846
mp 4351 4383 4432
mp 4318 4345 4433
= 572 572
spec 4312 17 846
mp 4435 4436 4073
intro 4437
mp 4314 4434 4438
mp 4195 4309 4439
mp 4149 4189 4440
= 572 569
= 3956 1
imp 4443 4164
spec 110 572 846
spec 4444 569 4445
= 1 3937
refl 569
law 4448
subst 4447 569 364 846 4449
subst 4443 364 569 4450 846
mp 4442 4446 4451
mp 4145 4441 4452
mp 4139 4140 4453
intro 4454
imp 204 89
spec 559 1 846
spec 558 5 4457
mp 4456 4458 846
mp 186 4455 4459
intro 4460
dne 4461
intro 4462
intro 4463
intro 4464
gen 4465
gen 4466
gen 4467
gen 4468
gen 4469
gen 4470
mp 582 4133 4471
intro 4472
imp 1180 89
spec 210 1 846
spec 209 5 4475
imp 272 264
spec 206 5 846
spec 4477 1 4478
mp 200 4479 846
mp 204 4476 4480
imp 1527 121
spec 110 5 846
spec 4482 1 4483
subst 1180 1 5 846 1389
mp 104 4484 4485
mp 108 846 4486
intro 4487
mp 4474 4481 4488
intro 4489
gen 4490
gen 4491
mp 560 4473 4492
intro 4493
+ 5 317
= 4495 127
spec 3290 317 846
* 5 428
+ 17 4498
= 4499 1
= 25 42
spec 15 5 846
spec 4501 317 4502
subst 4500 318 127 3893 4503
mp 4496 4497 4504
intro 4505
mp 3292 846 4506
intro 4507
gen 4508
mp 321 3885 4509
intro 4510
dne 4511
intro 4512
gen 4513
gen 4514
gen 4515
gen 4516
mp 557 4494 4517
intro 4518
* 6 364
s 4520
* 4521 1
* 3124 17
s 4523
= 4522 4524
imp 4525 89
all 4526
imp 4527 89
imp 798 4528
all 4529
imp 4530 89
all 4531
imp 204 368
imp 229 4533
all 4534
* 6 512
s 4536
* 4537 1
* 2820 17
s 4539
= 4538 4540
imp 4541 89
all 4542
imp 4543 89
imp 423 4544
all 4545
imp 4546 89
all 4547
imp 4548 89
imp 4535 4549
imp 359 4550
spec 442 17 846
spec 4551 5 4552
mp 493 4553 846
mp 500 4554 846
+ 3129 112
= 5 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 3748 4561
imp 4562 89
imp 699 2696
imp 683 4564
all 4565
all 4566
imp 4567 89
imp 4563 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
s 3887
* 427 364
+ 4575 17
* 4574 4576
+ 364 4577
= 4578 462
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 460 4583
imp 4584 89
* 3155 112
s 4586
* 3154 519
+ 4588 127
* 4587 4589
+ 519 4590
= 4591 521
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 518 4596
imp 4597 89
imp 528 4598
imp 511 4599
all 4600
all 4601
imp 4602 89
imp 4585 4603
imp 4604 89
s 308
* 302 127
+ 4607 5
* 4606 4608
+ 127 4609
spec 4571 4610 846
= 25 427
imp 4612 89
all 4613
imp 4614 89
imp 121 3443
spec 175 5 846
spec 4616 302 4617
= 128 427
imp 4619 89
all 4620
imp 4621 89
= 25 127
imp 4623 89
all 4624
imp 4625 89
= 113 364
imp 4627 89
all 4628
imp 4629 89
imp 2451 121
imp 4630 4631
= 128 17
imp 4633 89
all 4634
imp 4635 89
imp 108 635
imp 4636 4637
all 4638
spec 125 5 846
spec 4639 112 4640
spec 4632 302 4641
mp 4626 4642 846
+ 717 1
= 4644 427
imp 4645 89
all 4646
imp 4647 89
= 128 717
imp 4649 89
all 4650
imp 4651 89
= 2447 1313
imp 4653 89
all 4654
imp 4655 89
+ 1313 1
= 4657 5
imp 4658 89
all 4659
imp 4660 89
imp 4661 2451
imp 4656 4662
= 2459 17
imp 4664 89
all 4665
imp 4666 89
imp 108 2463
imp 4667 4668
all 4669
spec 125 112 846
spec 4670 1867 4671
spec 4663 302 4672
= 112 1867
imp 3538 2451
spec 110 112 846
spec 4675 1867 4676
= 1 717
spec 56 112 846
refl 1867
law 4680
subst 4678 1867 112 4679 4681
mp 4674 4677 4682
mp 4652 4673 4683
= 128 127
imp 4685 89
all 4686
imp 4687 89
= 216 283
imp 4689 89
all 4690
imp 4691 89
= 216 561
imp 4693 89
all 4694
imp 4695 89
= 4657 568
imp 4697 89
all 4698
imp 4699 89
imp 2451 4700
imp 4696 4701
= 216 563
imp 4703 89
all 4704
imp 4705 89
+ 1865 1
= 4707 2409
imp 4708 89
all 4709
imp 4710 89
imp 108 4711
imp 4706 4712
all 4713
= 4707 148
imp 4715 89
all 4716
imp 4717 89
imp 108 4718
imp 493 4719
all 4720
all 4721
spec 157 51 846
spec 4722 168 4723
spec 4714 112 4724
spec 4702 112 4725
spec 220 17 846
mp 4692 4726 4727
spec 92 112 846
mp 4688 4728 4729
mp 4648 4684 4730
mp 4622 4643 4731
mp 4615 4618 4732
mp 460 846 4733
* 1 4608
+ 4735 127
* 4736 303
+ 4737 5
= 4610 4738
spec 4580 4736 846
s 470
* 4741 4576
+ 364 4742
* 1 4576
+ 4744 364
* 4745 428
+ 4746 17
= 4743 4747
s 3749
* 3123 512
+ 4750 5
* 4749 4751
+ 512 4752
* 1 4751
+ 4754 512
* 4755 3124
+ 4756 5
= 4753 4757
all 4758
s 3772
* 3154 17
+ 4761 5
* 4760 4762
+ 17 4763
* 1 4762
+ 4765 17
* 4766 3155
+ 4767 5
= 4764 4768
all 4769
all 4770
spec 455 302 846
spec 4771 127 4772
spec 4759 5 4773
spec 4748 1 4774
mp 4739 4740 4775
intro 4776
mp 4582 4734 4777
intro 4778
mp 4585 846 4779
= 3827 4590
imp 4781 89
all 4782
imp 4783 89
= 690 3214
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 3212 4789
imp 4790 89
* 3208 1
= 4792 5
imp 4793 89
all 4794
imp 4795 89
+ 690 5
= 4797 3214
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 3212 4802
imp 4803 89
imp 4796 4804
imp 4791 4805
+ 4750 112
* 4524 4807
* 561 690
s 4809
= 169 4810
imp 4811 89
all 4812
imp 4813 89
* 1 4810
+ 4815 17
= 1258 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4814 4821
imp 4822 89
* 4810 1
= 4824 5
imp 4825 89
all 4826
imp 4827 89
+ 1258 5
= 4829 4816
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 4814 4834
imp 4835 89
imp 4828 4836
imp 4823 4837
all 4838
= 169 2857
imp 4840 89
all 4841
imp 4842 89
+ 2862 17
= 1284 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4843 4849
imp 4850 89
* 2857 1
= 4852 5
imp 4853 89
all 4854
imp 4855 89
+ 1284 5
= 4857 4844
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4843 4862
imp 4863 89
imp 4856 4864
imp 4851 4865
all 4866
all 4867
= 1568 462
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 460 4873
imp 4874 89
+ 1568 5
= 4876 462
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 460 4881
imp 4882 89
imp 474 4883
imp 4875 4884
all 4885
all 4886
all 4887
spec 488 512 846
spec 4888 364 4889
spec 4868 5 4890
spec 4839 1 4891
spec 4806 4808 4892
mp 528 4893 846
= 3827 4587
imp 4895 89
all 4896
imp 4897 89
* 2549 519
s 4899
* 4900 127
s 4901
= 4792 4902
imp 4903 89
all 4904
imp 4905 89
* 4902 5
= 4792 4907
imp 4908 89
all 4909
imp 4910 89
imp 4906 4911
= 4824 17
imp 4913 89
all 4914
imp 4915 89
= 4824 69
imp 4917 89
all 4918
imp 4919 89
imp 4916 4920
all 4921
spec 249 4521 846
spec 4922 4524 4923
spec 4912 4807 4924
= 7 512
imp 4926 89
all 4927
imp 4928 89
* 6 519
s 4930
* 4931 1
= 4932 4902
imp 4933 89
all 4934
imp 4935 89
imp 4929 4936
spec 4937 5 846
mp 511 4938 846
mp 4898 4925 4939
mp 4784 4894 4940
intro 4941
intro 4942
gen 4943
gen 4944
mp 4602 4780 4945
intro 4946
mp 4605 4611 4947
intro 4948
mp 4573 846 4949
intro 4950
gen 4951
mp 4532 4555 4952
intro 4953
dne 4954
intro 4955
intro 4956
intro 4957
gen 4958
gen 4959
gen 4960
gen 4961
mp 552 4519 4962
intro 4963
mp 460 846 846
intro 4965
intro 4966
mp 468 846 4967
intro 4968
dne 4969
mp 460 846 4970
mp 466 846 846
intro 4972
intro 4973
mp 468 846 4974
intro 4975
dne 4976
+ 512 17
= 4978 4556
imp 4979 89
all 4980
imp 4981 89
= 3749 17
imp 4983 89
all 4984
+ 519 112
+ 3160 127
= 4986 4987
imp 4988 89
all 4989
imp 4990 89
* 8 3124
+ 4992 112
= 4978 4993
spec 4989 8 846
* 18 3155
+ 4996 127
= 1927 4997
* 5 3124
+ 4999 112
= 1 519
refl 512
law 5002
subst 5001 512 5000 846 5003
* 17 3155
+ 5005 127
+ 5006 1
= 5007 4997
* 3155 5
= 1 5009
refl 3749
law 5011
subst 5010 3749 17 846 5012
subst 1069 17 3749 5013 1071
+ 5006 5009
= 5015 1
* 127 364
* 1 5017
* 1 364
* 5 5017
* 5 364
+ 5021 112
+ 5020 5022
+ 5 5023
+ 5019 5024
+ 5018 5025
+ 1 5026
= 1 4997
= 4997 1
+ 5020 5021
+ 5 5030
+ 5019 5031
+ 5018 5032
+ 1 5033
+ 5034 112
* 364 512
* 5 5036
* 5 512
* 17 5036
* 17 512
+ 5039 5040
+ 17 5041
+ 5038 5042
+ 5037 5043
+ 5 5044
+ 5045 127
= 5046 1
+ 5033 112
+ 1 5048
+ 5044 127
+ 5 5050
= 5051 8
= 5050 1
+ 5032 112
+ 5018 5054
+ 5043 127
+ 5037 5056
+ 5037 1
= 5057 5058
= 5056 1
+ 5031 112
+ 5019 5061
+ 5042 127
+ 5038 5063
+ 5038 1
= 5064 5065
= 5063 1
+ 5030 112
+ 5 5068
+ 5041 127
+ 17 5070
= 5071 25
+ 5041 1
+ 5040 1
+ 5039 5074
= 5073 5075
* 512 519
* 112 5077
+ 5078 5
+ 5079 1
+ 5078 8
= 5080 5081
all 5082
spec 23 5020 846
spec 5083 5021 5084
spec 5076 112 5085
refl 5069
law 5087
subst 5072 5068 5023 5086 5088
+ 5042 1
+ 17 5073
= 5090 5091
+ 112 8
= 159 5093
all 5094
spec 23 5 846
spec 5095 5030 5096
spec 5092 112 5097
subst 5067 5069 5024 5089 5098
refl 5062
law 5100
subst 5066 5061 5024 5099 5101
+ 5043 1
+ 5038 5090
= 5103 5104
* 17 519
+ 5106 5
+ 5107 1
+ 5106 8
= 5108 5109
all 5110
spec 23 5019 846
spec 5111 5031 5112
spec 5105 112 5113
subst 5060 5062 5025 5102 5114
refl 5055
law 5116
subst 5059 5054 5025 5115 5117
+ 5044 1
+ 5037 5103
= 5119 5120
* 17 5077
+ 5122 5
+ 5123 1
+ 5122 8
= 5124 5125
all 5126
spec 23 5018 846
spec 5127 5032 5128
spec 5121 112 5129
subst 5053 5055 5026 5118 5130
refl 5049
law 5132
subst 5052 5048 5026 5131 5133
+ 5045 1
+ 5 5119
= 5135 5136
spec 22 5033 2252
spec 5137 112 5138
subst 5047 5049 5027 5134 5139
= 4997 3924
= 4996 1
+ 5017 364
+ 51 5143
* 13 5144
+ 5036 512
+ 51 5146
* 752 5147
= 5148 1
+ 5018 5019
+ 1 5150
+ 5151 5031
+ 5037 5038
+ 5 5153
+ 5154 5042
= 5155 1
+ 5150 5031
+ 1 5157
+ 5153 5042
+ 5 5159
= 5160 8
+ 5153 1
+ 5037 5065
= 5162 5163
spec 5127 5019 5128
spec 5164 5031 5165
refl 5158
law 5167
subst 5161 5157 5033 5166 5168
+ 5154 1
+ 5 5162
= 5170 5171
spec 22 5150 2252
spec 5172 5031 5173
subst 5156 5158 5034 5169 5174
* 1 5144
* 5 5144
+ 5176 5177
* 5 5147
* 17 5147
+ 5179 5180
= 5181 1
+ 5151 5177
+ 5154 5180
= 5184 5170
= 5180 1
* 5 5143
+ 953 5187
* 17 5146
+ 1835 5189
= 5190 1
+ 5 5187
+ 17 5189
= 5193 25
+ 5036 1
* 17 5195
+ 5039 70
= 5196 5197
* 112 8
+ 148 238
= 5199 5200
all 5201
spec 74 5 846
spec 5202 5017 5203
spec 5198 364 5204
refl 5192
law 5206
subst 5194 5187 5030 5205 5207
+ 1 5189
= 5190 5209
spec 53 5 846
refl 5188
law 5212
subst 5210 953 5 5211 5213
subst 5191 5192 5031 5208 5214
* 17 216
+ 1835 70
= 5216 5217
spec 5202 51 5203
spec 5218 5143 5219
subst 5186 5188 5031 5215 5220
refl 5183
law 5222
subst 5185 5177 5031 5221 5223
+ 1 5180
= 5181 5225
= 5179 1
* 1 5143
+ 52 5228
* 5 5146
+ 953 5230
= 5231 1
+ 1 5228
+ 5 5230
= 5234 8
* 5 5195
+ 5037 59
= 5236 5237
spec 73 5017 972
spec 5238 364 5239
refl 5233
law 5241
subst 5235 5228 5150 5240 5242
+ 1 5230
= 5231 5244
refl 5229
law 5246
subst 5245 52 1 959 5247
subst 5232 5233 5151 5243 5248
spec 971 5143 973
subst 5227 5229 5151 5249 5250
refl 5178
law 5252
subst 5226 5176 5151 5251 5253
subst 5182 5183 5152 5224 5254
* 752 1
+ 59 70
= 5256 5257
spec 79 5 2306
spec 5258 5144 5259
subst 5149 5178 5152 5255 5260
subst 5149 5152 5034 5175 5261
* 13 3124
* 752 3155
= 5264 5256
= 3155 1
+ 5143 51
+ 5146 51
= 5268 1
+ 51 364
+ 5017 5270
+ 5036 216
+ 51 5195
= 5272 5273
+ 5077 8
+ 5077 1
+ 5 5276
= 5275 5277
all 5278
spec 34 5017 846
spec 5279 51 5280
spec 5274 364 5281
+ 364 51
+ 5017 5283
+ 512 51
+ 5036 5285
= 5286 5195
+ 1 512
= 2459 5288
spec 15 364 846
spec 5289 51 5290
refl 5284
law 5292
subst 5287 5283 5270 5291 5293
+ 5146 1
+ 5036 2459
= 5295 5296
+ 5077 5
+ 5298 1
= 5299 5275
all 5300
spec 23 5017 846
spec 5301 364 5302
spec 5297 51 5303
subst 5269 5284 5271 5294 5304
subst 5269 5271 5144 5282 5305
s 5143
= 1 5268
+ 5143 0
s 5309
+ 5146 0
s 5311
= 5312 193
add0 5143
law 5314
refl 5310
law 5316
subst 5313 5309 5143 5315 5317
addS 5143 0
law 5319
subst 5269 5310 5307 5318 5320
refl 5267
law 5322
subst 5308 5267 5307 5321 5323
= 3155 193
= 3154 1
+ 51 127
* 5327 364
* 5270 512
= 5329 1
+ 364 5017
spec 5289 5017 5290
+ 1313 5017
+ 1332 5036
+ 1 5036
= 5334 5335
spec 56 364 846
refl 5333
law 5338
subst 5336 1313 364 5337 5339
* 5270 1
* 364 1
+ 55 5342
= 5341 5343
spec 1013 127 1014
spec 5344 364 5345
subst 5330 5333 5331 5340 5346
subst 5330 5331 5143 5332 5347
* 1 512
= 3154 5349
= 563 1
+ 127 51
= 2447 3928
spec 15 127 846
spec 5353 51 5354
= 1 5283
= 5283 1
+ 127 0
s 5358
+ 364 0
s 5360
= 5361 193
add0 127
law 5363
refl 5359
law 5365
subst 5362 5358 127 5364 5366
addS 127 0
law 5368
subst 5357 5359 561 5367 5369
refl 5352
law 5371
subst 5356 5352 561 5370 5372
subst 5351 5352 5327 5355 5373
refl 3123
law 5375
subst 5350 561 5327 5374 5376
subst 5326 5328 5143 5348 5377
refl 3124
law 5379
subst 5325 3123 5143 5378 5380
subst 5266 5307 5267 5324 5381
subst 5266 5267 5144 5306 5382
refl 5263
law 5384
subst 5265 3124 5144 5383 5385
= 4996 3160
spec 4501 1 4502
refl 4992
law 5389
subst 5387 8 13 5388 5390
subst 5142 5263 5145 5386 5391
subst 5142 5145 5034 5262 5392
refl 4993
law 5394
subst 5141 4992 5034 5393 5395
subst 5029 5035 5027 5140 5396
subst 5028 4993 5027 5397 5395
+ 5024 5151
+ 5040 127
+ 5039 5400
+ 17 5401
+ 5402 5154
= 5403 1
+ 5019 5023
+ 5018 5405
+ 1 5406
+ 5 5407
+ 5038 5401
+ 5037 5409
+ 5 5410
+ 17 5411
= 5412 1
+ 5 5406
+ 1 5414
+ 17 5410
+ 5 5416
= 5417 8
= 5416 1
+ 5 5405
+ 5018 5420
+ 17 5409
+ 5037 5422
= 5423 5058
+ 17 5065
+ 5038 25
= 5425 5426
+ 5 113
= 5093 5428
all 5429
spec 34 5 846
spec 5430 5019 5431
spec 5427 5023 5432
refl 5421
law 5434
subst 5424 5420 5025 5433 5435
+ 17 5058
+ 5037 25
= 5437 5438
spec 5430 5018 5431
spec 5439 5405 5440
subst 5419 5421 5026 5436 5441
refl 5415
law 5443
subst 5418 5414 5026 5442 5444
spec 5430 1 5431
spec 32 5406 5446
subst 5413 5415 5027 5445 5447
+ 5023 5151
+ 5 5449
+ 5401 5154
+ 17 5451
= 5452 25
= 5451 1
+ 5019 5022
+ 5018 5455
+ 1 5456
+ 5020 5457
+ 5038 5400
+ 5037 5459
+ 5 5460
+ 5039 5461
= 5462 1
+ 5020 5456
+ 1 5464
+ 5039 5460
+ 5 5466
= 5467 8
= 5466 1
+ 5020 5455
+ 5018 5470
+ 5039 5459
+ 5037 5472
= 5473 5058
+ 5039 5065
+ 5039 1
+ 5038 5476
= 5475 5477
+ 5078 1
+ 5 5479
= 5081 5480
all 5481
spec 34 5020 846
spec 5482 5019 5483
spec 5478 5022 5484
refl 5471
law 5486
subst 5474 5470 5405 5485 5487
+ 5039 5058
+ 5037 5476
= 5489 5490
spec 5482 5018 5483
spec 5491 5455 5492
subst 5469 5471 5406 5488 5493
refl 5465
law 5495
subst 5468 5464 5406 5494 5496
+ 5039 8
+ 5 5476
= 5498 5499
spec 5482 1 5483
spec 5500 5456 5501
subst 5463 5465 5407 5497 5502
+ 5022 5151
+ 5020 5504
+ 5400 5154
+ 5039 5506
= 5507 5476
= 5506 1
+ 5019 112
+ 5018 5510
+ 1 5511
+ 5021 5512
+ 5038 127
+ 5037 5514
+ 5 5515
+ 5040 5516
= 5517 1
+ 5021 5511
+ 1 5519
+ 5040 5515
+ 5 5521
= 5522 8
= 5521 1
+ 5021 5510
+ 5018 5525
+ 5040 5514
+ 5037 5527
= 5528 5058
+ 5040 5065
+ 5038 5074
= 5530 5531
* 112 519
+ 5533 8
+ 5533 1
+ 5 5535
= 5534 5536
all 5537
spec 34 5021 846
spec 5538 5019 5539
spec 5532 112 5540
refl 5526
law 5542
subst 5529 5525 5455 5541 5543
+ 5040 5058
+ 5037 5074
= 5545 5546
spec 5538 5018 5539
spec 5547 5510 5548
subst 5524 5526 5456 5544 5549
refl 5520
law 5551
subst 5523 5519 5456 5550 5552
+ 5040 8
+ 5 5074
= 5554 5555
spec 5538 1 5539
spec 5556 5511 5557
subst 5518 5520 5457 5553 5558
+ 112 5151
+ 5021 5560
+ 127 5154
+ 5040 5562
= 5563 5074
= 5562 1
+ 112 5150
+ 1 5566
+ 127 5153
+ 5 5568
= 5569 8
= 5568 1
+ 112 5019
+ 5018 5572
+ 127 5038
+ 5037 5574
= 5575 5058
= 128 3924
spec 15 112 846
spec 5577 5019 5578
refl 5573
law 5580
subst 5576 5572 5510 5579 5581
+ 127 5058
+ 5037 128
= 5583 5584
+ 364 8
+ 5 2447
= 5586 5587
all 5588
spec 34 112 846
spec 5589 5018 5590
spec 5585 5019 5591
subst 5571 5573 5511 5582 5592
refl 5567
law 5594
subst 5570 5566 5511 5593 5595
spec 5589 1 5590
spec 1795 5150 5597
subst 5565 5567 5512 5596 5598
refl 5561
law 5600
subst 5564 5560 5512 5599 5601
+ 5400 1
+ 5040 128
= 5603 5604
+ 5533 5
+ 5606 1
= 5607 5534
all 5608
spec 23 5021 846
spec 5609 112 5610
spec 5605 5151 5611
subst 5509 5561 5513 5602 5612
subst 5509 5513 5457 5559 5613
refl 5505
law 5615
subst 5508 5504 5457 5614 5616
+ 5401 1
+ 5039 5603
= 5618 5619
spec 5083 5022 5084
spec 5620 5151 5621
subst 5454 5505 5458 5617 5622
subst 5454 5458 5407 5503 5623
refl 5450
law 5625
subst 5453 5449 5407 5624 5626
+ 5402 1
+ 17 5618
= 5628 5629
spec 5095 5023 5096
spec 5630 5151 5631
subst 5404 5450 5408 5627 5632
subst 5404 5408 5027 5448 5633
+ 5024 3749
+ 5402 5009
= 5636 5628
= 5009 1
* 5144 1
* 5147 5
= 5640 1
* 5143 1
+ 55 5642
* 5146 5
+ 992 5644
= 5645 1
+ 1 5642
+ 5 5644
= 5648 8
= 5644 1
* 5017 1
+ 5651 5342
* 5036 5
* 512 5
+ 5653 5654
= 5655 1
+ 5018 5342
+ 5037 5654
= 5658 5058
* 512 1
= 5660 5349
spec 66 364 846
spec 5661 1 5662
refl 5657
law 5664
subst 5659 5342 5019 5663 5665
+ 1 5654
= 5655 5667
= 5653 1
* 127 5019
* 364 5038
= 5671 1
* 1 127
* 5673 364
* 5021 1
* 5 5342
= 5675 5676
spec 86 1 846
spec 85 127 5678
spec 5677 364 5679
* 1850 364
* 364 5
* 5682 512
= 5683 5349
= 5342 5019
spec 66 127 846
spec 5685 1 5686
refl 5681
law 5688
subst 5684 1850 5673 5687 5689
= 1 5683
* 5682 1
* 364 59
= 5692 5693
* 5654 1
* 512 59
= 5695 5696
all 5697
spec 86 127 846
spec 5698 1 5699
spec 5694 364 5700
subst 5691 5681 5670 5701 5689
subst 5672 5681 5674 5690 5702
subst 5672 5674 5018 5680 5703
* 127 5342
* 364 5654
= 5706 5342
refl 5705
law 5708
subst 5707 5342 5019 5663 5709
* 5036 1
* 364 5660
= 5711 5712
spec 5698 364 5699
spec 5713 1 5714
subst 5669 5705 5670 5710 5715
subst 5669 5670 5018 5704 5716
refl 5652
law 5718
subst 5668 5651 5018 5717 5719
subst 5656 5657 5150 5666 5720
* 5146 1
+ 5711 5660
= 5722 5723
* 5298 1
* 5077 1
+ 5726 59
= 5725 5727
all 5728
spec 80 5017 846
spec 5729 364 5730
spec 5724 1 5731
subst 5650 5652 5150 5721 5732
refl 5647
law 5734
subst 5649 5642 5150 5733 5735
+ 1 5644
= 5645 5737
refl 5643
law 5739
subst 5738 55 1 998 5740
subst 5646 5647 5151 5736 5741
* 5147 1
+ 55 5722
= 5743 5744
spec 1013 5143 1014
spec 5745 1 5746
subst 5641 5643 5151 5742 5747
= 5009 64
subst 5749 3124 5144 5383 5012
subst 5638 5639 5151 5748 5750
refl 5635
law 5752
subst 5637 3749 5151 5751 5753
+ 1 5009
= 5015 5755
= 5006 1
= 5006 3924
= 5005 1
= 5005 70
refl 4999
law 5761
subst 5760 3124 5144 5383 5762
subst 5759 5177 5031 5221 5763
refl 5000
law 5765
subst 5758 4999 5031 5764 5766
subst 5757 5061 5024 5099 5767
+ 5000 3749
refl 5769
law 5770
subst 5756 5000 5024 5768 5771
subst 5016 5635 5399 5754 5772
subst 5016 5399 5027 5634 5773
subst 5016 5027 4993 5398 5774
subst 5008 3749 17 5014 5775
subst 4998 5000 512 5004 5776
mp 4994 4995 5777
intro 5778
mp 4991 846 5779
intro 5780
gen 5781
mp 4985 846 5782
intro 5783
dne 5784
mp 4982 846 5785
intro 5786
gen 5787
mp 465 4977 5788
intro 5789
dne 5790
mp 479 4971 5791
intro 5792
intro 5793
intro 5794
gen 5795
gen 5796
gen 5797
gen 5798
gen 5799
mp 489 4964 5800
intro 5801
* 127 112
+ 5803 17
* 666 5804
+ 112 5805
= 5806 1
* 5 112
* 1 5808
* 17 112
* 1 5810
* 17 1779
* 1 5812
+ 17 5810
+ 5 5814
+ 5813 5815
+ 5811 5816
+ 5809 5817
+ 64 5818
* 5 5804
+ 5820 112
* 5821 561
+ 5822 17
= 1 5823
= 5823 1
+ 5813 5814
+ 5811 5826
+ 5809 5827
+ 64 5828
+ 5829 5
* 5 17
* 17 127
* 5 5832
* 112 127
* 5 5834
* 112 2047
* 5 5836
+ 112 5834
+ 5837 5838
+ 5835 5839
+ 5833 5840
+ 5831 5841
+ 5842 17
= 5843 1
+ 5828 5
+ 64 5845
+ 5841 17
+ 5831 5847
+ 5831 1
= 5848 5849
= 5847 1
+ 5827 5
+ 5809 5852
+ 5840 17
+ 5833 5854
+ 5833 1
= 5855 5856
= 5854 1
+ 5826 5
+ 5811 5859
+ 5839 17
+ 5835 5861
+ 5835 1
= 5862 5863
= 5861 1
+ 5814 5
+ 5813 5866
+ 5838 17
+ 5837 5868
+ 5837 1
= 5869 5870
= 5868 1
+ 5 5810
+ 17 5873
+ 112 25
+ 17 113
= 5875 5876
spec 1796 5 1797
spec 5877 5810 5878
+ 5810 5
+ 17 5880
+ 5834 17
+ 112 5882
= 5883 113
+ 5834 1
+ 1 5834
= 5885 5886
spec 15 5810 846
spec 5887 5 5888
refl 5881
law 5890
subst 5884 5880 5873 5889 5891
+ 5838 1
+ 112 5885
= 5893 5894
spec 2079 5810 2080
spec 5895 5 5896
subst 5872 5881 5874 5892 5897
subst 5872 5874 5815 5879 5898
refl 5867
law 5900
subst 5871 5866 5815 5899 5901
+ 5839 1
+ 5837 5893
= 5903 5904
* 364 364
* 127 5906
* 17 5907
+ 5908 5
+ 5909 1
+ 5908 8
= 5910 5911
all 5912
spec 23 5813 846
spec 5913 5814 5914
spec 5905 5 5915
subst 5865 5867 5816 5902 5916
refl 5860
law 5918
subst 5864 5859 5816 5917 5919
+ 5840 1
+ 5835 5903
= 5921 5922
* 17 5017
+ 5924 5
+ 5925 1
+ 5924 8
= 5926 5927
all 5928
spec 23 5811 846
spec 5929 5826 5930
spec 5923 5 5931
subst 5858 5860 5817 5920 5932
refl 5853
law 5934
subst 5857 5852 5817 5933 5935
+ 5841 1
+ 5833 5921
= 5937 5938
* 112 364
* 17 5940
+ 5941 5
+ 5942 1
+ 5941 8
= 5943 5944
all 5945
spec 23 5809 846
spec 5946 5827 5947
spec 5939 5 5948
subst 5851 5853 5818 5936 5949
refl 5846
law 5951
subst 5850 5845 5818 5950 5952
+ 5842 1
+ 5831 5937
= 5954 5955
+ 5880 1
+ 5810 8
= 5957 5958
all 5959
spec 23 64 846
spec 5960 5828 5961
spec 5956 5 5962
subst 5844 5846 5819 5953 5963
= 5823 42
= 5822 1
+ 5811 17
+ 64 5967
* 5968 1773
+ 5835 112
+ 5831 5970
* 5971 5327
= 5972 1
+ 64 5809
+ 5974 5827
+ 5831 5833
+ 5976 1
+ 5831 5856
= 5977 5978
spec 5960 5809 5961
spec 5979 5827 5980
* 64 1773
* 5967 1773
+ 5982 5983
* 5831 5327
* 5970 5327
+ 5985 5986
= 5987 1
+ 5974 5983
+ 5976 5986
= 5990 5977
= 5986 1
+ 5811 5813
+ 5993 5814
+ 5835 5837
+ 5995 1
+ 5835 5870
= 5996 5997
spec 5929 5813 5930
spec 5998 5814 5999
* 5811 1773
* 17 1773
+ 6001 6002
* 5835 5327
* 112 5327
+ 6004 6005
= 6006 1
+ 5993 6002
+ 5995 6005
= 6009 5996
= 6005 1
+ 1835 5810
+ 1837 5834
= 6013 5886
refl 6012
law 6015
subst 6014 1835 17 1841 6016
spec 1847 112 1855
subst 6011 6012 5814 6017 6018
refl 6008
law 6020
subst 6010 6002 5814 6019 6021
+ 1 6005
= 6006 6023
= 6004 1
* 5811 51
* 5811 112
+ 6026 6027
* 5835 51
* 5835 127
+ 6029 6030
= 6031 1
+ 5811 6027
+ 5835 6030
= 6034 5863
= 6030 1
* 5810 112
* 1 6037
* 5834 127
* 5 6039
= 6040 59
* 5834 1
* 112 1850
= 6042 6043
* 1849 1
* 127 59
= 6045 6046
all 6047
spec 86 17 846
spec 6048 112 6049
spec 6044 112 6050
refl 6038
law 6052
subst 6041 6037 5812 6051 6053
* 5835 1
* 5 6042
= 6055 6056
spec 85 5810 5678
spec 6057 112 6058
subst 6036 6038 5813 6054 6059
refl 6033
law 6061
subst 6035 6027 5813 6060 6062
+ 1 6030
= 6031 6064
spec 53 5811 846
refl 6028
law 6067
subst 6065 6026 5811 6066 6068
subst 6032 6033 5993 6063 6069
* 5835 216
+ 6029 6055
= 6071 6072
* 5924 8
* 5924 5
* 5924 1
+ 6075 6076
= 6074 6077
all 6078
spec 74 5811 846
spec 6079 51 6080
spec 6073 112 6081
subst 6025 6028 5993 6070 6082
refl 6003
law 6084
subst 6024 6001 5993 6083 6085
subst 6007 6008 5994 6022 6086
* 5970 1
+ 6055 238
= 6088 6089
* 5925 1
+ 6076 59
= 6091 6092
all 6093
spec 80 5811 846
spec 6094 17 6095
spec 6090 1773 6096
subst 5992 6003 5994 6087 6097
subst 5992 5994 5827 6000 6098
refl 5989
law 6100
subst 5991 5983 5827 6099 6101
+ 1 5986
= 5987 6103
= 5985 1
* 64 51
* 64 112
+ 6106 6107
* 5831 51
* 5831 127
+ 6109 6110
= 6111 1
+ 64 6107
+ 5831 6110
= 6114 5849
* 5831 1
* 5 70
= 6116 6117
spec 85 5 5678
spec 6118 112 6119
refl 6113
law 6121
subst 6115 6107 5809 6120 6122
+ 1 6110
= 6111 6124
spec 53 64 846
refl 6108
law 6127
subst 6125 6106 64 6126 6128
subst 6112 6113 5974 6123 6129
* 5831 216
+ 6109 6116
= 6131 6132
* 5810 8
* 5810 5
* 5810 1
+ 6135 6136
= 6134 6137
all 6138
spec 74 64 846
spec 6139 51 6140
spec 6133 112 6141
subst 6105 6108 5974 6130 6142
refl 5984
law 6144
subst 6104 5982 5974 6143 6145
subst 5988 5989 5975 6102 6146
* 5971 1
+ 6116 6088
= 6148 6149
* 5880 1
+ 6136 59
= 6151 6152
all 6153
spec 80 64 846
spec 6154 5967 6155
spec 6150 1773 6156
subst 5973 5984 5975 6147 6157
subst 5973 5975 5829 5981 6158
* 5968 283
* 5971 561
= 6161 6148
= 561 1
spec 5577 51 5578
= 1 5352
= 5352 1
= 5359 193
add0 112
law 6168
refl 1937
law 6170
subst 6167 1936 112 6169 6171
addS 112 0
law 6173
subst 6166 1937 283 6172 6174
refl 1931
law 6176
subst 6165 1931 283 6175 6177
subst 6163 1931 1773 6164 6178
refl 6160
law 6180
subst 6162 283 1773 6179 6181
* 1 561
= 5822 6183
= 5821 1
+ 64 5811
+ 6186 17
+ 5831 5835
+ 6188 1
+ 5831 5863
= 6189 6190
spec 5960 5811 5961
spec 6191 17 6192
= 5821 1927
= 5820 1
* 1 5873
* 5 25
+ 5831 59
= 6197 6198
spec 73 5 972
spec 6199 5810 6200
= 5820 59
= 5804 1
= 5804 42
= 1850 5673
spec 66 112 846
spec 6205 17 6206
refl 445
law 6208
subst 6204 348 5810 6207 6209
subst 6203 5880 5873 5889 6210
refl 448
law 6212
subst 6202 445 5873 6211 6213
subst 6195 6196 6186 6201 6214
refl 449
law 6216
subst 6194 448 6186 6215 6217
subst 6185 6187 5968 6193 6218
refl 450
law 6220
subst 6184 449 5968 6219 6221
subst 5966 6160 5969 6182 6222
subst 5966 5969 5829 6159 6223
refl 451
law 6225
subst 5965 450 5829 6224 6226
subst 5825 5830 5819 5964 6227
subst 5824 451 5819 6228 6226
+ 5813 5873
+ 5811 6230
+ 5809 6231
+ 64 6232
+ 17 6233
+ 17 5834
+ 5837 6235
+ 5835 6236
+ 5833 6237
+ 5831 6238
+ 112 6239
= 6240 1
+ 17 6232
+ 64 6242
+ 112 6238
+ 5831 6244
= 6245 5849
= 6244 1
+ 17 6231
+ 5809 6248
+ 112 6237
+ 5833 6250
= 6251 5856
= 6250 1
+ 17 6230
+ 5811 6254
+ 112 6236
+ 5835 6256
= 6257 5863
= 6256 1
+ 5813 5874
+ 112 6235
+ 5837 6261
= 6262 5870
refl 6260
law 6264
subst 6263 5874 5815 5879 6265
+ 112 5870
+ 5837 113
= 6267 6268
spec 1796 5813 1797
spec 6269 5873 6270
subst 6259 6260 5816 6266 6271
refl 6255
law 6273
subst 6258 6254 5816 6272 6274
+ 112 5863
+ 5835 113
= 6276 6277
spec 1796 5811 1797
spec 6278 6230 6279
subst 6253 6255 5817 6275 6280
refl 6249
law 6282
subst 6252 6248 5817 6281 6283
+ 112 5856
+ 5833 113
= 6285 6286
spec 1796 5809 1797
spec 6287 6231 6288
subst 6247 6249 5818 6284 6289
refl 6243
law 6291
subst 6246 6242 5818 6290 6292
+ 112 5849
+ 5831 113
= 6294 6295
spec 1796 64 1797
spec 6296 6232 6297
subst 6241 6243 5819 6293 6298
= 5806 113
= 5805 1
+ 1 2181
+ 51 6302
* 6303 5873
* 5 127
+ 5 6305
+ 51 6306
* 6307 6235
= 6308 1
+ 5809 5993
+ 64 6310
+ 5873 6311
+ 5833 5995
+ 5831 6313
+ 6235 6314
= 6315 1
+ 5813 5810
+ 5811 6317
+ 5809 6318
+ 64 6319
+ 5 6320
+ 5837 5834
+ 5835 6322
+ 5833 6323
+ 5831 6324
+ 17 6325
= 6326 1
+ 5 6319
+ 64 6328
+ 17 6324
+ 5831 6330
= 6331 5849
= 6330 1
+ 5 6318
+ 5809 6334
+ 17 6323
+ 5833 6336
= 6337 5856
= 6336 1
+ 5 6317
+ 5811 6340
+ 17 6322
+ 5835 6342
= 6343 5863
+ 17 5870
+ 5837 25
= 6345 6346
spec 5430 5813 5431
spec 6347 5810 6348
refl 6341
law 6350
subst 6344 6340 6230 6349 6351
+ 17 5863
+ 5835 25
= 6353 6354
spec 5430 5811 5431
spec 6355 6317 6356
subst 6339 6341 6231 6352 6357
refl 6335
law 6359
subst 6338 6334 6231 6358 6360
+ 17 5856
+ 5833 25
= 6362 6363
spec 5430 5809 5431
spec 6364 6318 6365
subst 6333 6335 6232 6361 6366
refl 6329
law 6368
subst 6332 6328 6232 6367 6369
+ 17 5849
+ 5831 25
= 6371 6372
spec 5430 64 5431
spec 6373 6319 6374
subst 6327 6329 6233 6370 6375
+ 5810 6311
+ 5 6377
+ 5834 6314
+ 17 6379
= 6380 25
= 6379 1
+ 5810 6310
+ 64 6383
+ 5834 6313
+ 5831 6385
= 6386 5849
= 6385 1
+ 5810 5993
+ 5809 6389
+ 5834 5995
+ 5833 6391
= 6392 5856
= 6391 1
+ 5810 5813
+ 5811 6395
+ 5834 5837
+ 5835 6397
= 6398 5863
spec 5887 5813 5888
refl 6396
law 6401
subst 6399 6395 6317 6400 6402
+ 5834 5863
+ 5835 5885
= 6404 6405
+ 5017 8
+ 5017 1
+ 5 6408
= 6407 6409
all 6410
spec 34 5810 846
spec 6411 5811 6412
spec 6406 5813 6413
subst 6394 6396 6318 6403 6414
refl 6390
law 6416
subst 6393 6389 6318 6415 6417
+ 5834 5856
+ 5833 5885
= 6419 6420
spec 6411 5809 6412
spec 6421 5993 6422
subst 6388 6390 6319 6418 6423
refl 6384
law 6425
subst 6387 6383 6319 6424 6426
+ 5834 5849
+ 5831 5885
= 6428 6429
spec 6411 64 6412
spec 6430 6310 6431
subst 6382 6384 6320 6427 6432
refl 6378
law 6434
subst 6381 6377 6320 6433 6435
+ 6235 1
+ 17 5885
= 6437 6438
spec 5095 5810 5096
spec 6439 6311 6440
subst 6316 6378 6321 6436 6441
subst 6316 6321 6233 6376 6442
* 51 5873
* 6302 5873
+ 6444 6445
* 51 6235
* 6306 6235
+ 6447 6448
= 6449 1
+ 5873 6445
+ 6235 6448
= 6452 6437
= 6448 1
+ 5809 5813
+ 6186 6455
+ 5833 5837
+ 6188 6457
= 6458 1
+ 5811 6455
+ 64 6460
+ 5835 6457
+ 5831 6462
= 6463 5849
+ 5835 5856
+ 5833 5863
= 6465 6466
+ 5924 1
+ 5 6468
= 5927 6469
all 6470
spec 34 5811 846
spec 6471 5809 6472
spec 6467 5813 6473
refl 6461
law 6475
subst 6464 6460 6310 6474 6476
spec 6191 6455 6192
subst 6459 6461 6311 6477 6478
* 2181 5873
+ 6196 6480
* 5 6235
* 6305 6235
+ 6482 6483
= 6484 1
+ 6186 6480
+ 6188 6483
= 6487 6189
= 6483 1
* 2181 5
* 2181 5810
+ 6490 6491
* 6305 17
* 6305 5834
+ 6493 6494
= 6495 1
+ 5809 6491
+ 5833 6494
= 6498 5856
= 6494 1
* 112 5810
* 1 6501
* 127 5834
* 5 6503
= 6504 59
= 6503 1
* 348 112
* 5803 127
= 6508 5673
refl 6507
law 6510
subst 6509 348 5810 6207 6511
= 1 6508
* 5803 1
* 127 238
= 6514 6515
all 5694
spec 86 112 846
spec 6517 17 6518
spec 6516 112 6519
subst 6513 6507 6501 6520 6511
subst 6506 6507 6037 6512 6521
subst 6506 6037 5812 6051 6522
refl 6502
law 6524
subst 6505 6501 5812 6523 6525
* 6305 1
* 5 1850
= 6527 6528
spec 85 112 5678
spec 6529 5810 6530
subst 6500 6502 5813 6526 6531
refl 6497
law 6533
subst 6499 6491 5813 6532 6534
+ 1 6494
= 6495 6536
= 6493 1
* 1 148
* 5 146
= 6540 59
spec 6205 5 6206
refl 6539
law 6543
subst 6541 148 5808 6542 6544
spec 6529 5 6530
subst 6538 6539 5809 6545 6546
refl 6492
law 6548
subst 6537 6490 5809 6547 6549
subst 6496 6497 6455 6535 6550
* 6305 25
+ 6493 6527
= 6552 6553
* 17 364
* 6555 8
* 6555 5
* 6555 1
+ 6557 6558
= 6556 6559
all 6560
spec 74 2181 846
spec 6561 5 6562
spec 6554 5810 6563
subst 6489 6492 6455 6551 6564
refl 6486
law 6566
subst 6488 6480 6455 6565 6567
+ 1 6483
= 6484 6569
refl 6481
law 6571
subst 6570 6196 6186 6201 6572
subst 6485 6486 6456 6568 6573
* 6306 1
+ 59 6527
= 6575 6576
spec 79 2181 2306
spec 6577 5873 6578
subst 6454 6481 6456 6574 6579
subst 6454 6456 6311 6479 6580
refl 6451
law 6582
subst 6453 6445 6311 6581 6583
+ 1 6448
= 6449 6585
= 6447 1
* 51 5810
+ 992 6588
* 51 5834
+ 1865 6590
= 6591 1
+ 5 6588
+ 17 6590
= 6594 25
spec 56 5810 846
refl 6593
law 6597
subst 6595 6588 5810 6596 6598
+ 1 6590
= 6591 6600
spec 56 5 846
refl 6589
law 6603
subst 6601 992 5 6602 6604
subst 6592 6593 5873 6599 6605
* 51 25
+ 1865 55
= 6607 6608
spec 1890 5 1891
spec 6609 5810 6610
subst 6587 6589 5873 6606 6611
refl 6446
law 6613
subst 6586 6444 5873 6612 6614
subst 6450 6451 6312 6584 6615
* 6307 1
+ 55 6575
= 6617 6618
spec 1013 6302 1014
spec 6619 5873 6620
subst 6309 6446 6312 6616 6621
subst 6309 6312 6233 6443 6622
* 6303 445
* 6307 5804
= 6625 6617
refl 6624
law 6627
subst 6626 445 5873 6211 6628
* 1 5804
= 5805 6630
= 666 1
+ 6302 51
+ 6306 51
= 6634 1
+ 51 2181
+ 1 6636
spec 2220 2181 2222
+ 2181 51
+ 1 6639
+ 6305 51
+ 5 6641
= 6642 8
+ 6305 1
+ 1 6305
= 6644 6645
spec 15 2181 846
spec 6646 51 6647
refl 6640
law 6649
subst 6643 6639 6636 6648 6650
+ 6306 1
+ 5 6644
= 6652 6653
spec 22 2181 2252
spec 6654 51 6655
subst 6635 6640 6637 6651 6656
subst 6635 6637 6303 6638 6657
s 6302
= 1 6634
+ 6302 0
s 6661
+ 6306 0
s 6663
= 6664 193
add0 6302
law 6666
refl 6662
law 6668
subst 6665 6661 6302 6667 6669
addS 6302 0
law 6671
subst 6635 6662 6659 6670 6672
refl 6633
law 6674
subst 6660 6633 6659 6673 6675
= 666 193
= 568 1
* 5327 5
= 6679 1
+ 992 1849
= 6681 1
+ 1 238
+ 5 1849
= 6684 8
spec 6205 1 6206
refl 6683
law 6687
subst 6685 238 2181 6686 6688
+ 1 1849
= 6681 6690
refl 1900
law 6692
subst 6691 55 1 998 6693
subst 6682 6683 6302 6689 6694
* 5327 1
+ 55 1850
= 6696 6697
spec 1013 112 1014
spec 6698 1 6699
subst 6680 1900 6302 6695 6700
= 568 64
refl 288
law 6703
subst 6702 283 1773 6179 6704
subst 6678 1899 6302 6701 6705
refl 444
law 6707
subst 6677 288 6302 6706 6708
subst 6632 6659 6633 6676 6709
subst 6632 6633 6303 6658 6710
refl 446
law 6712
subst 6631 444 6303 6711 6713
subst 6301 6624 6304 6629 6714
subst 6301 6304 6233 6623 6715
refl 447
law 6717
subst 6300 446 6233 6716 6718
subst 5807 6234 5819 6299 6719
subst 5807 5819 451 6229 6720
gen 6721
gen 6722
gen 6723
gen 6724
mp 456 5802 6725
intro 6726
imp 423 4528
all 6728
imp 6729 89
all 6730
imp 6731 89
imp 204 6732
all 6733
spec 6733 1 846
spec 92 1 846
mp 92 6735 6736
intro 6737
imp 287 4528
all 6739
imp 6740 89
all 6741
imp 6742 89
imp 379 6743
imp 6733 6744
all 6745
= 7 0
imp 6747 89
all 6748
imp 6749 89
imp 6750 434
all 6751
imp 6752 89
all 6753
imp 6754 89
imp 97 6755
ind 6733
* 6 112
s 6758
* 6759 1
* 303 0
s 6761
= 6760 6762
imp 6763 89
all 6764
imp 6765 89
imp 6750 6766
all 6767
spec 6753 0 846
spec 181 1 846
imp 97 186
imp 3007 6771
= 665 17
imp 6773 89
all 6774
imp 6775 89
imp 108 3047
imp 6776 6777
all 6778
spec 125 193 846
spec 6779 0 6780
spec 6772 1 6781
mp 6750 6782 846
mp 97 6783 1058
mp 180 6770 6784
intro 6785
dne 6786
intro 6787
gen 6788
mp 6768 6769 6789
intro 6790
intro 6791
mp 6756 6757 6792
spec 3708 5 3709
mp 102 6794 3711
mp 379 6795 846
mp 204 846 6796
= 7 561
imp 6798 89
all 6799
imp 6800 89
* 3155 17
s 6802
= 4538 6803
imp 6804 89
all 6805
imp 6806 89
imp 6801 6807
all 6808
imp 6809 89
all 6810
imp 6811 89
* 384 5
= 6813 4749
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
= 113 112
imp 6820 89
all 6821
imp 6822 89
* 514 5
= 6824 4760
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 798 6831
imp 4688 6832
imp 3153 6833
imp 1331 6834
imp 2628 3203
imp 229 6836
all 6837
* 685 5
s 4792
= 6839 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 379 6847
imp 3292 6848
imp 6838 6849
imp 3199 6850
all 6851
= 216 519
imp 6853 89
all 6854
imp 6855 89
= 59 690
imp 6857 89
all 6858
imp 6859 89
imp 363 6860
imp 229 6861
all 6862
* 1430 5
* 1253 1
s 6865
= 6864 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 379 6873
imp 375 6874
imp 6863 6875
imp 6856 6876
all 6877
all 6878
spec 400 112 846
spec 6879 17 6880
spec 6852 17 6881
spec 6835 5 6882
mp 359 6883 846
mp 371 6884 846
spec 92 17 846
mp 6823 6885 6886
mp 751 6887 846
= 7 563
imp 6889 89
all 6890
imp 6891 89
* 4900 17
s 6893
= 4932 6894
imp 6895 89
all 6896
imp 6897 89
imp 6892 6898
all 6899
imp 6900 89
all 6901
imp 6902 89
= 7 2549
imp 6904 89
all 6905
imp 6906 89
* 3454 1
* 3485 17
s 6909
= 6908 6910
imp 6911 89
all 6912
imp 6913 89
imp 6907 6914
all 6915
imp 6916 89
all 6917
imp 6918 89
* 127 6894
+ 6920 17
* 4900 6921
s 6922
= 4932 6923
imp 6924 89
all 6925
imp 6926 89
imp 6892 6927
all 6928
* 17 4749
+ 6930 1
spec 6917 6931 846
* 1430 1
= 6933 5
imp 6934 89
all 6935
imp 6936 89
s 5009
* 4587 6938
* 112 6938
+ 6940 5
* 3155 6941
s 6942
= 1 6923
* 4900 1
s 6945
* 127 6946
+ 6947 1
* 4900 6948
s 6949
* 4902 6946
= 6950 6951
* 3485 1
s 6953
* 5 6954
+ 6955 1
* 3485 6956
s 6957
* 3485 5
s 6959
* 6960 6954
= 6958 6961
all 6962
spec 411 3155 846
spec 6963 112 6964
spec 6952 5 6965
refl 6943
law 6967
subst 6944 6943 6939 6966 6968
= 1 127
imp 6970 89
* 4902 6894
= 4932 6972
imp 6973 89
all 6974
imp 6975 89
* 3485 364
s 6977
= 6933 6978
imp 6979 89
all 6980
imp 6981 89
* 6978 5
= 6933 6983
imp 6984 89
all 6985
imp 6986 89
imp 6982 6987
= 4852 17
imp 6989 89
all 6990
imp 6991 89
= 4852 69
imp 6993 89
all 6994
imp 6995 89
imp 6992 6996
all 6997
* 193 512
s 6999
spec 249 7000 846
spec 6998 4587 7001
spec 6988 6938 7002
= 7 364
imp 7004 89
all 7005
imp 7006 89
= 6908 6978
imp 7008 89
all 7009
imp 7010 89
imp 4929 7011
spec 7012 1 846
spec 209 127 4475
spec 252 1 846
spec 251 127 7015
mp 6892 7016 846
mp 2455 7014 7017
mp 6971 7018 846
mp 7007 7013 7019
mp 4936 7003 7020
mp 6976 846 7021
intro 7022
* 3485 112
s 7024
* 6978 7025
= 6908 7026
imp 7027 89
all 7028
imp 7029 89
subst 1180 1 127 846 1389
* 2549 690
s 7032
* 7033 1
= 7034 5
imp 7035 89
all 7036
imp 7037 89
* 6938 4587
= 1 6972
* 4902 1
* 1 4902
= 7041 7042
spec 66 4587 846
spec 7043 6938 7044
refl 6939
law 7046
subst 7040 6939 7039 7045 7047
* 563 519
s 7049
* 7050 1
= 7051 6894
imp 7052 89
all 7053
imp 7054 89
= 7034 7025
imp 7056 89
all 7057
imp 7058 89
* 7025 5
= 7034 7060
imp 7061 89
all 7062
imp 7063 89
imp 7059 7064
* 2757 1258
s 7066
* 7067 1
= 7068 17
imp 7069 89
all 7070
imp 7071 89
= 7068 69
imp 7073 89
all 7074
imp 7075 89
imp 7072 7076
all 7077
* 561 512
s 7079
spec 249 7080 846
spec 7078 6938 7081
spec 7065 4587 7082
* 7080 17
= 7084 6938
spec 7053 17 846
mp 7085 7086 846
intro 7087
mp 7055 7083 7088
subst 7038 7039 6939 7048 7089
subst 7030 127 1 7031 7090
mp 6976 846 7091
intro 7092
mp 6971 7023 7093
intro 7094
dne 7095
subst 6937 6939 6943 6969 7096
intro 7097
gen 7098
mp 6929 6932 7099
intro 7100
mp 6919 846 7101
intro 7102
gen 7103
mp 6816 846 7104
intro 7105
dne 7106
mp 6903 846 7107
intro 7108
gen 7109
mp 6819 6888 7110
intro 7111
dne 7112
mp 6812 846 7113
intro 7114
gen 7115
mp 6731 6797 7116
intro 7117
dne 7118
intro 7119
intro 7120
gen 7121
mp 6746 6793 7122
mp 6734 6738 7123
intro 7124
intro 7125
gen 7126
gen 7127
mp 443 6727 7128
intro 7129
s 148
* 17 7131
+ 7132 5
* 112 7133
s 7134
= 7135 1
* 5 1762
* 1 7137
* 1 17
+ 7139 5831
+ 7138 7140
+ 51 7141
s 348
* 7143 7131
= 1 7144
= 7144 1
+ 51 5831
+ 51 7139
* 7147 7148
+ 51 5810
+ 51 5808
* 7150 7151
= 7152 1
+ 7138 5831
+ 7148 7154
* 5 5812
+ 7156 5810
+ 7151 7157
= 7158 1
+ 7139 7154
+ 51 7160
+ 5808 7157
+ 51 7162
= 7163 216
+ 7156 1
+ 5808 7165
+ 5808 1
+ 7156 7167
= 7166 7168
+ 5832 8
+ 5832 1
+ 5 7171
= 7170 7172
all 7173
spec 34 7139 846
spec 7174 7138 7175
spec 7169 5831 7176
refl 7161
law 7178
subst 7164 7160 7141 7177 7179
+ 7151 1
+ 51 7167
= 7181 7182
spec 1808 7139 1809
spec 7183 7154 7184
subst 7159 7161 7142 7180 7185
* 51 7148
* 5831 7148
+ 7187 7188
* 51 7151
* 5810 7151
+ 7190 7191
= 7192 1
+ 7148 7188
+ 7151 7191
= 7195 7181
= 7191 1
+ 5831 7138
+ 5810 1
+ 1 5810
= 7199 7200
spec 15 5831 846
spec 7201 7138 7202
* 5831 7139
+ 6109 7204
* 5810 51
* 5810 5808
+ 7206 7207
= 7208 1
+ 5831 7204
+ 5810 7207
= 7211 7199
= 7207 1
* 1 1762
* 5 7214
* 5 1779
* 17 7216
= 7217 1
* 64 1762
spec 6118 1762 6119
* 59 1762
* 69 1779
* 1 1779
= 7222 7223
= 70 7139
spec 66 5 846
spec 7225 1 7226
refl 7221
law 7228
subst 7224 59 64 7227 7229
= 1 7222
* 148 1
* 112 59
= 7232 7233
all 7234
spec 86 5 846
spec 7235 1 7236
spec 84 1762 7237
subst 7231 7221 7215 7238 7229
subst 7218 7221 7219 7230 7239
subst 7218 7219 7138 7220 7240
* 17 7139
* 5 7242
* 112 5808
* 17 7244
= 7245 70
= 7244 1
* 7139 17
* 5808 1
* 5 238
= 7249 7250
spec 85 17 5678
spec 7251 17 7252
* 70 17
* 148 112
= 7255 2181
= 238 2181
spec 66 17 846
spec 7257 1 7258
refl 7254
law 7260
subst 7256 70 7139 7259 7261
= 1 7255
spec 6048 1 6049
spec 7234 17 7264
subst 7263 7254 7242 7265 7261
subst 7247 7254 7248 7262 7266
subst 7247 7248 7214 7253 7267
refl 7243
law 7269
subst 7246 7242 7214 7268 7270
* 17 238
= 6136 7272
spec 7235 17 7236
spec 7273 7139 7274
subst 7213 7243 7215 7271 7275
subst 7213 7215 7138 7241 7276
refl 7210
law 7278
subst 7212 7204 7138 7277 7279
+ 1 7207
= 7208 7281
spec 53 5831 846
refl 7205
law 7284
subst 7282 6109 5831 7283 7285
subst 7209 7210 7198 7280 7286
* 5810 216
+ 7206 6136
= 7288 7289
* 5834 8
* 5834 5
+ 7292 6042
= 7291 7293
all 7294
spec 74 5831 846
spec 7295 51 7296
spec 7290 7139 7297
subst 7197 7205 7198 7287 7298
subst 7197 7198 7154 7203 7299
refl 7194
law 7301
subst 7196 7188 7154 7300 7302
+ 1 7191
= 7192 7304
= 7190 1
* 51 7139
+ 1864 7307
* 51 5808
+ 1864 7309
= 7310 1
+ 51 7307
+ 51 7309
= 7313 216
spec 56 7139 846
refl 7312
law 7316
subst 7314 7307 7139 7315 7317
+ 1 7309
= 7310 7319
refl 7308
law 7321
subst 7320 1864 51 1879 7322
subst 7311 7312 7148 7318 7323
spec 1886 7139 1892
subst 7306 7308 7148 7324 7325
refl 7189
law 7327
subst 7305 7187 7148 7326 7328
subst 7193 7194 7155 7303 7329
* 7150 1
+ 55 6136
= 7331 7332
spec 1013 5831 1014
spec 7333 7148 7334
subst 7153 7189 7155 7330 7335
subst 7153 7155 7142 7186 7336
* 7147 402
* 7150 7131
= 7339 7331
= 7131 1
+ 7139 51
+ 1 5808
= 7167 7343
spec 15 7139 846
spec 7344 51 7345
s 7139
+ 5808 51
= 1 7348
= 7348 1
+ 7139 0
s 7351
+ 5808 0
s 7353
= 7354 193
add0 7139
law 7356
refl 7352
law 7358
subst 7355 7351 7139 7357 7359
addS 7139 0
law 7361
subst 7350 7352 7347 7360 7362
refl 7342
law 7364
subst 7349 7342 7347 7363 7365
= 7131 193
refl 402
law 7368
subst 7367 70 7139 7259 7369
subst 7341 7347 7342 7366 7370
subst 7341 7342 7148 7346 7371
refl 7338
law 7373
subst 7340 402 7148 7372 7374
* 1 7131
= 7144 7376
= 7143 1
+ 5831 51
spec 7201 51 7202
s 5831
+ 5810 51
= 1 7382
= 7382 1
+ 5831 0
s 7385
+ 5810 0
s 7387
= 7388 193
add0 5831
law 7390
refl 7386
law 7392
subst 7389 7385 5831 7391 7393
addS 5831 0
law 7395
subst 7384 7386 7381 7394 7396
refl 7379
law 7398
subst 7383 7379 7381 7397 7399
= 7143 193
spec 7257 5 7258
refl 407
law 7403
subst 7401 69 5831 7402 7404
subst 7378 7381 7379 7400 7405
subst 7378 7379 7147 7380 7406
refl 408
law 7408
subst 7377 407 7147 7407 7409
subst 7146 7338 7149 7375 7410
subst 7146 7149 7142 7337 7411
subst 7145 408 7142 7412 7409
+ 7141 51
+ 5808 5810
+ 7156 7415
+ 7416 51
= 7417 1
+ 51 7140
+ 7138 7419
+ 7156 216
+ 51 7165
= 7421 7422
* 17 5836
+ 7424 8
+ 7424 1
+ 5 7426
= 7425 7427
all 7428
spec 34 7138 846
spec 7429 51 7430
spec 7423 7140 7431
+ 7140 51
+ 7138 7433
+ 7415 51
+ 7156 7435
= 7436 7165
= 7435 1
+ 7139 7147
+ 5808 216
= 7440 7182
spec 7174 51 7175
spec 7441 5831 7442
+ 7139 7379
+ 5808 7382
= 7445 7167
refl 7444
law 7447
subst 7446 7379 7147 7380 7448
+ 7415 1
+ 5808 7199
= 7450 7451
+ 5832 5
+ 7453 1
= 7454 7170
all 7455
spec 23 7139 846
spec 7456 5831 7457
spec 7452 51 7458
subst 7438 7444 7439 7449 7459
subst 7438 7439 7419 7443 7460
refl 7434
law 7462
subst 7437 7433 7419 7461 7463
+ 7416 1
+ 7156 7450
= 7465 7466
+ 7424 5
+ 7468 1
= 7469 7425
all 7470
spec 23 7138 846
spec 7471 7140 7472
spec 7467 51 7473
subst 7418 7434 7420 7464 7474
subst 7418 7420 7142 7432 7475
s 7141
= 1 7417
+ 7141 0
s 7479
+ 7416 0
s 7481
= 7482 193
add0 7141
law 7484
refl 7480
law 7486
subst 7483 7479 7141 7485 7487
addS 7141 0
law 7489
subst 7418 7480 7477 7488 7490
refl 7414
law 7492
subst 7478 7414 7477 7491 7493
= 7135 193
= 7134 1
* 1 5831
+ 7497 5
+ 1 7498
* 17 7499
* 5 5810
+ 7501 17
+ 5 7502
* 112 7503
= 7504 1
* 17 7498
+ 70 7506
* 112 7502
+ 148 7508
= 7509 1
+ 7139 7506
+ 5808 7508
= 7512 7167
= 7508 1
* 17 7497
+ 7515 69
* 112 7501
+ 7517 348
= 7518 1
+ 7138 69
+ 7156 348
= 7521 7165
refl 7520
law 7523
subst 7522 69 5831 7402 7524
+ 1 348
= 7518 7526
= 7517 1
* 17 5831
* 1 7529
* 5 6501
= 7531 59
= 6501 1
* 5831 17
spec 7273 17 7274
* 69 17
= 6507 2181
refl 7536
law 7538
subst 7537 69 5831 7402 7539
= 1 6507
* 348 1
* 112 70
= 7542 7543
spec 6048 5 6049
spec 7544 17 7545
subst 7541 7536 7529 7546 7539
subst 7533 7536 7534 7540 7547
subst 7533 7534 7137 7535 7548
refl 7530
law 7550
subst 7532 7529 7137 7549 7551
* 7139 5831
spec 7251 5831 7252
* 70 5831
* 148 5810
= 7556 5811
refl 7555
law 7558
subst 7557 70 7139 7259 7559
= 1 7556
spec 7234 5831 7264
subst 7561 7555 7515 7562 7559
subst 7528 7555 7553 7560 7563
subst 7528 7553 7530 7554 7564
subst 7528 7530 7138 7552 7565
refl 7516
law 7567
subst 7527 7515 7138 7566 7568
subst 7519 7520 7154 7525 7569
+ 7501 1
* 112 7571
+ 7517 238
= 7572 7573
spec 1853 7497 1854
spec 7574 5 7575
subst 7514 7516 7154 7570 7576
refl 7511
law 7578
subst 7513 7506 7154 7577 7579
+ 1 7508
= 7509 7581
refl 7507
law 7583
subst 7582 70 7139 7259 7584
subst 7510 7511 7160 7580 7585
spec 1853 1 1854
spec 5201 7498 7587
subst 7505 7507 7160 7586 7588
subst 7505 7160 7141 7177 7589
= 7134 238
= 7133 1
+ 7498 1
+ 7502 5
= 7594 1
+ 7497 13
+ 7501 8
+ 5 7571
= 7597 7598
* 17 5834
+ 7600 8
+ 7600 1
+ 5 7602
= 7601 7603
all 7604
spec 34 7497 846
spec 7605 1 7606
spec 7599 5 7607
+ 7497 8
+ 7501 18
= 7610 7571
refl 7609
law 7612
subst 7611 8 13 5388 7613
+ 7502 1
+ 7501 25
= 7615 7616
+ 7600 5
+ 7618 1
= 7619 7601
all 7620
spec 23 7497 846
spec 7621 5 7622
spec 7617 1 7623
subst 7595 7609 7596 7614 7624
subst 7595 7596 7499 7608 7625
= 7133 13
= 7132 1
* 5 7148
* 17 7151
= 7630 1
+ 5 7497
spec 4501 7497 4502
* 5 7139
+ 953 7634
* 17 5808
+ 1835 7636
= 7637 1
+ 5 7634
+ 17 7636
= 7640 25
= 7636 1
* 64 17
spec 6118 17 6119
* 59 17
* 69 112
= 7646 2181
refl 7645
law 7648
subst 7647 59 64 7227 7649
= 1 7646
spec 84 17 7237
subst 7651 7645 7634 7652 7649
subst 7642 7645 7643 7650 7653
subst 7642 7643 7497 7644 7654
refl 7639
law 7656
subst 7641 7634 7497 7655 7657
+ 1 7636
= 7637 7659
refl 7635
law 7661
subst 7660 953 5 5211 7662
subst 7638 7639 7632 7658 7663
spec 5218 7139 5219
subst 7631 7635 7632 7664 7665
subst 7631 7632 7498 7633 7666
= 7132 70
refl 403
law 7669
subst 7668 402 7148 7372 7670
subst 7628 7629 7498 7667 7671
refl 404
law 7673
subst 7627 403 7498 7672 7674
subst 7592 7593 7499 7626 7675
refl 405
law 7677
subst 7591 404 7499 7676 7678
subst 7496 7500 7141 7590 7679
refl 406
law 7681
subst 7495 405 7141 7680 7682
subst 7136 7477 7414 7494 7683
subst 7136 7414 7142 7476 7684
subst 7136 7142 408 7413 7685
gen 7686
gen 7687
gen 7688
mp 412 7130 7689
intro 7690
* 2820 5
* 7080 1
s 7693
= 7692 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
= 58 364
imp 7702 89
all 7703
spec 3152 193 846
spec 220 1 846
mp 220 7705 7706
= 113 127
imp 7708 89
all 7709
imp 7710 89
imp 635 186
imp 2969 7712
spec 6779 17 6780
spec 7713 112 7714
+ 193 5
= 7716 17
spec 421 5 846
+ 6 17
= 7719 1
+ 51 13
+ 168 5
= 1 7722
= 7722 1
+ 1770 5
= 7725 1
+ 51 18
= 7727 216
refl 1806
law 7729
subst 7728 8 13 5388 7730
+ 1770 1
+ 51 25
= 7732 7733
spec 1808 5 1809
spec 7734 1 7735
subst 7726 1806 7721 7731 7736
= 7722 13
= 168 1
+ 5 51
spec 4501 51 4502
= 1 1926
= 1926 1
= 1935 193
add0 5
law 7745
refl 1348
law 7747
subst 7744 1347 5 7746 7748
addS 5 0
law 7750
subst 7743 1348 6 7749 7751
refl 7740
law 7753
subst 7742 7740 6 7752 7754
subst 7739 7740 1009 7741 7755
refl 7
law 7757
subst 7738 6 1009 7756 7758
subst 7724 1805 7721 7737 7759
subst 7723 7 7721 7760 7758
+ 216 5
spec 1808 1 1809
spec 1807 5 7763
= 7719 42
= 6 1
+ 1 51
spec 15 1 846
spec 14 51 7768
= 1 7740
= 7740 1
s 985
= 1348 193
add0 1
law 7774
refl 7772
law 7776
subst 7773 985 1 7775 7777
addS 1 0
law 7779
subst 7771 7772 193 7778 7780
refl 7767
law 7782
subst 7770 7767 193 7781 7783
subst 7766 7767 216 7769 7784
refl 7716
law 7786
subst 7765 193 216 7785 7787
subst 7720 7762 7721 7764 7788
subst 7720 7721 7 7761 7789
subst 7720 7 17 846 7790
mp 7717 7718 7791
intro 7792
mp 423 7715 7793
mp 7711 7794 846
mp 798 7707 7795
* 3318 5
s 7051
= 7797 7798
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
* 2820 1
* 2819 2819
* 2819 7807
s 7808
= 7806 7809
imp 7810 89
all 7811
= 216 2819
imp 7813 89
all 7814
imp 7815 89
spec 346 380 846
= 216 568
imp 7818 89
all 7819
imp 7820 89
imp 229 7821
imp 4696 7822
spec 236 168 846
spec 7823 364 7824
mp 4692 7825 4727
mp 3199 7826 846
mp 7816 7817 7827
* 563 690
s 7829
* 7830 5
s 7034
= 7831 7832
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
* 561 17
* 561 3317
* 7840 7841
+ 7842 5
* 3318 7843
= 7844 7798
imp 7845 89
all 7846
imp 7847 89
* 283 5
* 283 2819
* 7849 7850
+ 7851 1
spec 7837 7852 846
* 2820 7852
* 7080 7851
s 7855
= 7854 7856
spec 7846 7851 846
= 7844 1
* 2820 7851
+ 7860 7806
* 3318 7842
+ 7862 7797
= 7863 1
+ 7860 7809
* 3317 3317
* 3317 7866
s 7867
+ 7862 7868
= 7869 1
* 513 7851
s 7871
+ 7860 7872
* 3207 7842
s 7874
+ 7862 7875
= 7876 1
+ 2820 513
* 7878 7851
s 7879
+ 3318 3207
* 7881 7842
s 7882
* 1 7842
s 7884
= 7883 7885
= 1 7050
= 7050 1
+ 283 168
* 7889 512
s 7890
+ 561 283
* 7892 519
s 7893
= 7894 1
+ 2819 513
s 7896
= 1 7881
+ 3318 1
+ 3317 1
s 7900
= 7899 7901
spec 11 2819 846
spec 7902 513 7903
refl 7878
law 7905
subst 7898 7878 7897 7904 7906
= 7894 193
* 7892 1
+ 571 288
= 7909 7910
+ 563 5
* 7912 1
+ 3940 59
= 7913 7914
all 7915
spec 80 283 846
spec 7916 168 7917
spec 7911 512 7918
refl 7891
law 7920
subst 7908 7890 7896 7919 7921
subst 7895 7897 7878 7907 7922
* 1 519
s 7924
= 7050 7925
+ 283 17
s 7927
= 1 7892
addS 283 17
law 7930
refl 7889
law 7932
subst 7929 7889 7928 7931 7933
= 563 193
+ 561 112
= 1 7936
refl 7927
law 7938
subst 7937 7927 127 846 7939
refl 561
law 7941
subst 7935 127 7927 7940 7942
subst 5351 7928 7889 7934 7943
refl 7080
law 7945
subst 7926 561 7889 7944 7946
subst 7888 7891 7878 7923 7947
subst 7887 7080 7878 7948 7946
refl 7880
law 7950
subst 7886 7878 7080 7949 7951
+ 7860 7871
s 7953
+ 7862 7874
s 7955
= 7956 193
= 1 7882
* 7881 1
* 3318 1
* 3207 1
+ 7960 7961
= 7959 7962
+ 7830 5
* 7964 1
* 7830 1
+ 7966 59
= 7965 7967
all 7968
spec 80 2820 846
spec 7969 513 7970
spec 7963 7851 7971
refl 7879
law 7973
subst 7958 7879 7953 7972 7974
refl 7954
law 7976
subst 7957 7953 7879 7975 7977
addS 7860 7871
law 7979
subst 7877 7954 7880 7978 7980
subst 7877 7880 7856 7952 7981
+ 7862 193
= 7869 7983
= 1 7874
= 7874 1
* 168 7849
* 512 7850
* 7987 7988
* 519 7841
* 1 7990
= 7991 7867
* 283 7840
= 1 7993
= 7993 1
* 168 5
* 283 7996
* 283 17
* 561 7998
= 7999 571
refl 7997
law 8001
subst 8000 7996 512 846 8002
+ 7501 5808
+ 5831 8004
+ 5 8005
= 1 7999
= 7999 1
+ 5 5831
* 1773 8009
* 5327 5814
= 8011 1
+ 8009 8004
+ 5814 1
+ 17 7199
= 8014 8015
spec 5095 5831 5096
spec 8016 8004 8017
* 51 8009
* 112 8009
+ 8019 8020
* 51 5814
* 127 5814
+ 8022 8023
= 8024 1
+ 8009 8020
+ 5814 8023
= 8027 8014
= 8023 1
+ 5808 7501
+ 1 5832
= 7171 8031
spec 15 5808 846
spec 8032 7501 8033
* 112 5831
+ 148 8035
* 127 5810
+ 146 8037
= 8038 1
+ 5808 8035
+ 5832 8037
= 8041 7171
= 8037 1
* 5 348
* 17 5803
= 8045 70
refl 8044
law 8047
subst 8046 348 5810 6207 8048
* 5808 17
* 5832 1
* 17 1850
= 8051 8052
spec 7235 112 7236
spec 8053 17 8054
* 148 17
* 146 112
= 8057 2181
refl 8056
law 8059
subst 8058 148 5808 6542 8060
= 1 8057
* 146 1
* 127 70
= 8063 8064
spec 6517 5 6518
spec 8065 17 8066
subst 8062 8056 8035 8067 8060
subst 8043 8056 8050 8061 8068
subst 8043 8050 8044 8055 8069
subst 8043 8044 7501 8049 8070
refl 8040
law 8072
subst 8042 8035 7501 8071 8073
+ 1 8037
= 8038 8075
refl 8036
law 8077
subst 8076 148 5808 6542 8078
subst 8039 8040 8030 8074 8079
* 127 25
+ 146 1850
= 8081 8082
* 364 8
+ 5682 5342
= 8084 8085
all 8086
spec 74 112 846
spec 8087 5 8088
spec 8083 5831 8089
subst 8029 8036 8030 8080 8090
subst 8029 8030 8004 8034 8091
refl 8026
law 8093
subst 8028 8020 8004 8092 8094
+ 1 8023
= 8024 8096
= 8022 1
* 51 5831
+ 992 8099
+ 1865 6588
= 8101 1
+ 5 8099
+ 17 6588
= 8104 25
spec 56 5831 846
refl 8103
law 8107
subst 8105 8099 5831 8106 8108
+ 1 6588
= 8101 8110
refl 8100
law 8112
subst 8111 992 5 6602 8113
subst 8102 8103 8009 8109 8114
spec 6609 5831 6610
subst 8098 8100 8009 8115 8116
refl 8021
law 8118
subst 8097 8019 8009 8117 8119
subst 8025 8026 8013 8095 8120
spec 6698 8009 6699
subst 8012 8021 8013 8121 8122
subst 8012 8013 8006 8018 8123
* 1773 7996
* 5327 7998
= 8126 6696
= 7998 1
* 1770 5
* 1773 17
= 8130 1
+ 992 69
+ 1865 348
= 8133 1
+ 5 69
+ 17 348
= 8136 25
refl 8135
law 8138
subst 8137 69 5831 7402 8139
= 8133 7526
refl 8132
law 8142
subst 8141 992 5 6602 8143
subst 8134 8135 8009 8140 8144
spec 1901 5 1902
subst 8131 8132 8009 8145 8146
= 7998 7139
refl 7996
law 8149
subst 8148 168 1770 1950 8150
subst 8128 8129 8009 8147 8151
refl 8125
law 8153
subst 8127 7996 8009 8152 8154
* 1 7998
= 7999 8156
subst 8157 283 1773 6179 8002
subst 8008 8125 8010 8155 8158
subst 8008 8010 8006 8124 8159
subst 8007 7997 8006 8160 8002
+ 5 5808
* 1770 8162
+ 17 5832
* 1773 8164
= 8165 1
+ 5831 7501
+ 8162 8167
+ 5810 7600
+ 8164 8169
= 8170 1
+ 5808 8167
+ 5 8172
+ 5832 8169
+ 17 8174
= 8175 25
= 8174 1
+ 5831 8030
+ 5832 7600
+ 5810 8179
= 8180 7199
refl 8178
law 8182
subst 8181 8030 8004 8034 8183
+ 5832 7199
+ 5810 7171
= 8185 8186
+ 5940 8
+ 5940 1
+ 5 8189
= 8188 8190
all 8191
spec 34 5808 846
spec 8192 5831 8193
spec 8187 7501 8194
subst 8177 8178 8005 8184 8195
refl 8173
law 8197
subst 8176 8172 8005 8196 8198
+ 8164 1
+ 17 7171
= 8200 8201
spec 5095 5808 5096
spec 8202 8167 8203
subst 8171 8173 8006 8199 8204
* 51 8162
* 17 8162
+ 8206 8207
* 51 8164
* 112 8164
+ 8209 8210
= 8211 1
+ 8162 8207
+ 8164 8210
= 8214 8200
= 8210 1
+ 69 7636
* 112 5832
+ 348 8218
= 8219 1
+ 5831 7636
+ 5810 8218
= 8222 7199
= 8218 1
* 5831 112
spec 7273 112 7274
* 348 127
= 8227 5673
refl 7646
law 8229
subst 8228 69 5831 7402 8230
= 1 8227
spec 7544 112 7545
subst 8232 7646 7636 8233 8230
subst 8224 7646 8225 8231 8234
subst 8224 8225 7501 8226 8235
refl 8221
law 8237
subst 8223 7636 7501 8236 8238
+ 1 8218
= 8219 8240
refl 8217
law 8242
subst 8241 69 5831 7402 8243
subst 8220 8221 8167 8239 8244
* 112 25
+ 348 238
= 8246 8247
spec 1853 5 1854
spec 8248 5808 8249
subst 8216 8217 8167 8245 8250
refl 8213
law 8252
subst 8215 8207 8167 8251 8253
+ 1 8210
= 8211 8255
= 8209 1
+ 992 7309
* 51 5832
+ 1865 8259
= 8260 1
+ 5 7309
+ 17 8259
= 8263 25
spec 56 5808 846
refl 8262
law 8266
subst 8264 7309 5808 8265 8267
+ 1 8259
= 8260 8269
refl 8258
law 8271
subst 8270 992 5 6602 8272
subst 8261 8262 8162 8268 8273
spec 6609 5808 6610
subst 8257 8258 8162 8274 8275
refl 8208
law 8277
subst 8256 8206 8162 8276 8278
subst 8212 8213 8168 8254 8279
spec 1901 8162 1902
subst 8166 8208 8168 8280 8281
subst 8166 8168 8006 8205 8282
* 1770 7849
* 1773 7840
= 8285 1899
= 7840 1
* 1773 5
* 5327 17
= 8289 1
+ 992 148
+ 1865 146
= 8292 1
+ 5 148
+ 17 146
= 8295 25
refl 8294
law 8297
subst 8296 148 5808 6542 8298
+ 1 146
= 8292 8300
refl 8291
law 8302
subst 8301 992 5 6602 8303
subst 8293 8294 8162 8299 8304
spec 6698 5 6699
subst 8290 8291 8162 8305 8306
= 7840 7139
refl 7849
law 8309
subst 8308 283 1773 6179 8310
subst 8287 8288 8162 8307 8311
refl 8284
law 8313
subst 8286 7849 8162 8312 8314
* 1 7840
= 7993 8316
refl 7987
law 8318
subst 8317 168 1770 1950 8319
subst 7995 8284 8163 8315 8320
subst 7995 8163 8006 8283 8321
subst 7995 8006 7997 8161 8322
subst 7995 7997 2819 8003 8323
subst 7994 7987 2819 8324 8319
* 3317 1
= 8326 7867
= 1 7990
= 7990 1
* 512 283
* 8330 2819
* 519 561
* 8332 3317
* 1 3317
= 8333 8334
* 519 1
= 8336 7924
spec 66 512 846
spec 8337 283 8338
refl 8331
law 8340
subst 8335 8330 2819 8339 8341
= 1 8333
* 8332 1
* 519 571
= 8344 8345
* 690 5
* 8347 1
* 690 59
= 8348 8349
all 8350
spec 86 512 846
spec 8351 283 8352
spec 8346 2819 8353
subst 8343 8331 7988 8354 8341
subst 8329 8331 7807 8342 8355
refl 7988
law 8357
subst 8328 7988 7807 8356 8358
refl 7808
law 8360
subst 8327 7807 7988 8359 8361
subst 7992 2819 7987 8325 8362
* 7840 1
* 3207 8364
* 7993 8336
= 8365 8366
* 4809 59
* 690 1
* 568 8369
= 8368 8370
all 8371
* 3936 59
* 2409 70
= 8373 8374
all 8375
all 8376
spec 354 168 846
spec 8377 512 8378
spec 8372 7849 8379
spec 8367 7850 8380
subst 7986 7989 7808 8363 8381
refl 7871
law 8383
subst 7985 7871 7808 8382 8384
refl 7865
law 8386
subst 7984 7808 7871 8385 8387
subst 7870 7873 7856 7982 8388
+ 7862 1
= 7863 8390
refl 7861
law 8392
subst 8391 7806 7809 846 8393
subst 7864 7865 7856 8389 8394
+ 7842 1
* 3318 8396
+ 7862 7960
= 8397 8398
* 7830 8
+ 7831 7966
= 8400 8401
all 8402
spec 74 2820 846
spec 8403 7851 8404
spec 8399 1 8405
subst 7859 7861 7856 8395 8406
mp 7857 7858 8407
intro 8408
mp 7848 7853 8409
intro 8410
mp 7839 846 8411
intro 8412
gen 8413
mp 7812 7828 8414
intro 8415
dne 8416
mp 7805 846 8417
intro 8418
gen 8419
mp 7704 7796 8420
intro 8421
dne 8422
mp 7701 846 8423
intro 8424
gen 8425
mp 378 846 8426
intro 8427
dne 8428
intro 8429
intro 8430
intro 8431
intro 8432
gen 8433
gen 8434
gen 8435
gen 8436
mp 401 7691 8437
intro 8438
* 5803 69
= 8440 1
* 112 83
* 112 69
* 127 8443
= 8444 1
* 112 6117
* 146 148
= 1 8447
spec 8065 70 8066
refl 350
law 8450
subst 8448 350 8446 8449 8451
= 8444 1850
= 8443 1
* 17 148
= 1 8455
= 8455 1
= 8455 70
refl 6117
law 8459
subst 8458 70 7139 7259 8460
subst 8457 7634 7497 7655 8461
subst 8456 6117 7497 8462 8460
* 17 64
= 8035 1
* 1 69
= 8044 59
refl 8466
law 8468
subst 8467 69 5831 7402 8469
* 7139 5
spec 7251 5 7252
* 70 5
= 8056 7139
refl 8473
law 8475
subst 8474 70 7139 7259 8476
= 1 8056
spec 7234 5 7264
subst 8478 8473 8464 8479 8476
subst 8465 8473 8471 8477 8480
subst 8465 8471 8466 8472 8481
subst 8465 8466 7497 8470 8482
= 8443 238
refl 83
law 8485
subst 8484 59 64 7227 8486
subst 8454 8464 7497 8483 8487
subst 8454 7497 6117 8463 8488
refl 8442
law 8490
subst 8453 83 6117 8489 8491
subst 8445 8446 350 8452 8492
spec 6516 59 6519
subst 8441 8442 350 8493 8494
gen 8495
gen 8496
gen 8497
gen 8498
mp 355 8439 8499
intro 8500
spec 337 1 846
mp 229 8502 846
* 168 1
* 17 1762
s 8505
= 8504 8506
imp 8507 89
all 8508
imp 8509 89
s 59
* 6 8511
= 8512 341
spec 8508 8511 846
s 64
* 193 8515
* 1 1
* 1 8517
s 8518
= 8516 8519
subst 1466 5 193 846 1705
s 776
* 1130 8522
= 8523 1
+ 8517 8518
+ 8517 8525
+ 8517 8526
+ 1 8527
+ 1 8528
+ 1 8529
+ 51 8530
+ 51 8531
* 193 193
* 193 8533
s 8534
* 6 6
* 6 8536
s 8537
= 1 8538
= 8538 1
+ 8531 51
+ 339 340
+ 339 8542
+ 339 8543
+ 5 8544
+ 5 8545
+ 5 8546
+ 51 8547
+ 8548 51
= 8549 1
+ 8530 51
+ 51 8551
+ 8547 51
+ 51 8553
= 8554 216
= 8553 1
+ 51 8529
+ 1 8557
spec 2220 8529 2222
+ 8529 51
+ 1 8560
+ 8546 51
+ 5 8562
= 8563 8
= 8562 1
+ 51 8528
+ 1 8566
spec 2220 8528 2222
+ 8528 51
+ 1 8569
+ 8545 51
+ 5 8571
= 8572 8
= 8571 1
+ 51 8527
+ 1 8575
spec 2220 8527 2222
+ 8527 51
+ 1 8578
+ 8544 51
+ 5 8580
= 8581 8
= 8580 1
+ 51 8526
+ 8517 8584
+ 339 216
+ 339 1
+ 51 8587
= 8586 8588
+ 1762 8
+ 1762 1
+ 5 8591
= 8590 8592
all 8593
spec 34 8517 846
spec 8594 51 8595
spec 8589 8526 8596
+ 8526 51
+ 8517 8598
+ 8543 51
+ 339 8600
= 8601 8587
= 8600 1
+ 51 8525
+ 8517 8604
spec 8589 8525 8596
+ 8525 51
+ 8517 8607
+ 8542 51
+ 339 8609
= 8610 8587
= 8609 1
+ 51 8518
+ 8517 8613
spec 8589 8518 8596
+ 8518 51
+ 8517 8616
+ 340 51
+ 339 8618
= 8619 8587
+ 340 1
+ 1 340
= 8621 8622
spec 15 8518 846
spec 8623 51 8624
refl 8617
law 8626
subst 8620 8616 8613 8625 8627
+ 8542 1
+ 339 8621
= 8629 8630
+ 1762 5
+ 8632 1
= 8633 8590
all 8634
spec 23 8517 846
spec 8635 8518 8636
spec 8631 51 8637
subst 8612 8617 8614 8628 8638
subst 8612 8614 8604 8615 8639
refl 8608
law 8641
subst 8611 8607 8604 8640 8642
+ 8543 1
+ 339 8629
= 8644 8645
spec 8635 8525 8636
spec 8646 51 8647
subst 8603 8608 8605 8643 8648
subst 8603 8605 8584 8606 8649
refl 8599
law 8651
subst 8602 8598 8584 8650 8652
+ 8544 1
+ 339 8644
= 8654 8655
spec 8635 8526 8636
spec 8656 51 8657
subst 8583 8599 8585 8653 8658
subst 8583 8585 8575 8597 8659
refl 8579
law 8661
subst 8582 8578 8575 8660 8662
+ 8545 1
+ 5 8654
= 8664 8665
spec 22 8527 2252
spec 8666 51 8667
subst 8574 8579 8576 8663 8668
subst 8574 8576 8566 8577 8669
refl 8570
law 8671
subst 8573 8569 8566 8670 8672
+ 8546 1
+ 5 8664
= 8674 8675
spec 22 8528 2252
spec 8676 51 8677
subst 8565 8570 8567 8673 8678
subst 8565 8567 8557 8568 8679
refl 8561
law 8681
subst 8564 8560 8557 8680 8682
+ 8547 1
+ 5 8674
= 8684 8685
spec 22 8529 2252
spec 8686 51 8687
subst 8556 8561 8558 8683 8688
subst 8556 8558 8531 8559 8689
refl 8552
law 8691
subst 8555 8551 8531 8690 8692
+ 8548 1
+ 51 8684
= 8694 8695
spec 1808 8530 1809
spec 8696 51 8697
subst 8550 8552 8532 8693 8698
s 8531
= 1 8549
+ 8531 0
s 8702
+ 8548 0
s 8704
= 8705 193
add0 8531
law 8707
refl 8703
law 8709
subst 8706 8702 8531 8708 8710
addS 8531 0
law 8712
subst 8550 8703 8700 8711 8713
refl 8541
law 8715
subst 8701 8541 8700 8714 8716
= 8538 193
= 8537 1
+ 1 8517
+ 1 8720
+ 51 8721
* 216 8722
+ 5 339
+ 5 8724
+ 51 8725
* 1009 8726
= 8727 1
+ 1 8526
+ 8722 8729
+ 5 8543
+ 8726 8731
= 8732 1
+ 8721 8729
+ 51 8734
+ 8725 8731
+ 51 8736
= 8737 216
= 8736 1
+ 8720 8729
+ 1 8740
+ 8724 8731
+ 5 8742
= 8743 8
= 8742 1
+ 8517 8729
+ 1 8746
+ 339 8731
+ 5 8748
= 8749 8
+ 339 8
+ 5 8587
= 8751 8752
spec 8594 1 8595
spec 8753 8526 8754
refl 8747
law 8756
subst 8750 8746 8528 8755 8757
+ 8724 1
= 8759 8752
spec 22 8517 2252
spec 8760 8729 8761
subst 8745 8747 8529 8758 8762
refl 8741
law 8764
subst 8744 8740 8529 8763 8765
+ 8725 1
+ 5 8759
= 8767 8768
spec 22 8720 2252
spec 8769 8729 8770
subst 8739 8741 8530 8766 8771
refl 8735
law 8773
subst 8738 8734 8530 8772 8774
+ 8726 1
+ 51 8767
= 8776 8777
spec 1808 8721 1809
spec 8778 8729 8779
subst 8733 8735 8531 8775 8780
* 51 8722
* 1 8722
+ 8782 8783
* 51 8726
* 5 8726
+ 8785 8786
= 8787 1
+ 8722 8783
+ 8726 8786
= 8790 8776
= 8786 1
* 1 8721
+ 52 8793
* 5 8725
+ 953 8795
= 8796 1
+ 1 8793
+ 5 8795
= 8799 8
= 8795 1
* 1 8720
+ 8517 8802
* 5 8724
+ 339 8804
= 8805 8587
* 5 8
+ 339 59
= 8807 8808
spec 73 1 972
spec 8809 8517 8810
refl 8803
law 8812
subst 8806 8802 8525 8811 8813
spec 8809 8720 8810
subst 8801 8803 8526 8814 8815
refl 8798
law 8817
subst 8800 8793 8526 8816 8818
+ 1 8795
= 8796 8820
refl 8794
law 8822
subst 8821 52 1 959 8823
subst 8797 8798 8729 8819 8824
spec 971 8721 973
subst 8792 8794 8729 8825 8826
refl 8789
law 8828
subst 8791 8783 8729 8827 8829
+ 1 8786
= 8787 8831
= 8785 1
* 51 8721
+ 1864 8834
* 51 8725
+ 1864 8836
= 8837 1
+ 51 8834
+ 51 8836
= 8840 216
= 8836 1
* 51 8720
+ 55 8843
* 51 8724
+ 992 8845
= 8846 1
+ 1 8843
+ 5 8845
= 8849 8
= 8845 1
* 51 8517
+ 55 8852
* 51 339
+ 992 8854
= 8855 1
+ 1 8852
+ 5 8854
= 8858 8
spec 56 8517 846
refl 8857
law 8861
subst 8859 8852 8517 8860 8862
+ 1 8854
= 8855 8864
refl 8853
law 8866
subst 8865 55 1 998 8867
subst 8856 8857 8720 8863 8868
spec 1890 1 1891
spec 1889 8517 8870
subst 8851 8853 8720 8869 8871
refl 8848
law 8873
subst 8850 8843 8720 8872 8874
+ 1 8845
= 8846 8876
refl 8844
law 8878
subst 8877 55 1 998 8879
subst 8847 8848 8721 8875 8880
spec 1889 8720 8870
subst 8842 8844 8721 8881 8882
refl 8839
law 8884
subst 8841 8834 8721 8883 8885
+ 1 8836
= 8837 8887
refl 8835
law 8889
subst 8888 1864 51 1879 8890
subst 8838 8839 8722 8886 8891
spec 1886 8721 1892
subst 8833 8835 8722 8892 8893
refl 8784
law 8895
subst 8832 8782 8722 8894 8896
subst 8788 8789 8730 8830 8897
spec 1013 1 1014
spec 1012 8722 8899
subst 8728 8784 8730 8898 8900
subst 8728 8730 8531 8781 8901
* 216 8533
* 1009 8536
= 8904 1010
= 8536 1
* 216 216
* 1009 1009
= 8908 1
+ 216 8720
spec 1807 8720 7763
* 1 216
+ 1884 8912
* 51 1009
* 5 1009
+ 8914 8915
= 8916 1
+ 216 8912
+ 1009 8915
= 8919 1805
= 8915 1
+ 52 8517
+ 953 339
+ 1 339
= 8923 8924
refl 8922
law 8926
subst 8925 52 1 959 8927
spec 971 1 973
subst 8921 8922 8720 8928 8929
refl 8918
law 8931
subst 8920 8912 8720 8930 8932
+ 1 8915
= 8916 8934
= 8914 1
+ 1864 992
= 8937 1
+ 51 55
+ 51 992
= 8940 216
refl 8939
law 8942
subst 8941 55 1 998 8943
= 8937 1002
refl 1885
law 8946
subst 8945 1864 51 1879 8947
subst 8938 8939 216 8944 8948
spec 1886 1 1892
subst 8936 1885 216 8949 8950
refl 8913
law 8952
subst 8935 1884 216 8951 8953
subst 8917 8918 8910 8933 8954
spec 1012 216 8899
subst 8909 8913 8910 8955 8956
subst 8909 8910 8722 8911 8957
* 216 193
* 1009 6
= 8960 1010
refl 8959
law 8962
subst 8961 193 216 7785 8963
* 1 6
= 8536 8965
refl 8533
law 8967
subst 8966 193 216 7785 8968
subst 8906 8959 8907 8964 8969
subst 8906 8907 8722 8958 8970
refl 8903
law 8972
subst 8905 8533 8722 8971 8973
* 1 8536
= 8537 8975
refl 8534
law 8977
subst 8976 193 216 7785 8978
subst 8719 8903 8723 8974 8979
subst 8719 8723 8531 8902 8980
refl 8535
law 8982
subst 8718 8534 8531 8981 8983
subst 8540 8700 8541 8717 8984
subst 8540 8541 8532 8699 8985
subst 8539 8535 8532 8986 8983
+ 51 8720
* 2094 8988
+ 51 1009
+ 51 8724
* 8990 8991
= 8992 1
+ 1 8729
+ 51 8994
+ 8988 8995
+ 5 8731
+ 51 8997
+ 8991 8998
= 8999 1
+ 8720 8995
+ 51 9001
+ 8724 8998
+ 51 9003
= 9004 216
= 9003 1
+ 8517 8995
+ 1 9007
+ 339 8998
+ 5 9009
= 9010 8
= 9009 1
+ 8517 8994
+ 51 9013
+ 339 8997
+ 51 9015
= 9016 216
= 9015 1
spec 8753 8729 8754
subst 9018 8747 8529 8758 9019
refl 9014
law 9021
subst 9017 9013 8529 9020 9022
spec 8589 8994 8596
subst 9012 9014 8557 9023 9024
refl 9008
law 9026
subst 9011 9007 8557 9025 9027
spec 8760 8995 8761
subst 9006 9008 8558 9028 9029
subst 9006 8558 8531 8559 9030
refl 9002
law 9032
subst 9005 9001 8531 9031 9033
+ 8991 1
+ 51 8759
= 9035 9036
spec 1808 8720 1809
spec 9037 8995 9038
subst 9000 9002 8532 9034 9039
* 51 8988
* 216 8988
+ 9041 9042
* 51 8991
* 1009 8991
+ 9044 9045
= 9046 1
+ 8988 9042
+ 8991 9045
= 9049 9035
= 9045 1
+ 1 8525
+ 8988 9052
+ 5 8542
+ 8991 9054
= 9055 1
+ 8720 9052
+ 51 9057
+ 8724 9054
+ 51 9059
= 9060 216
= 9059 1
+ 8517 9052
+ 1 9063
+ 339 9054
+ 5 9065
= 9066 8
spec 8753 8525 8754
refl 9064
law 9069
subst 9067 9063 8729 9068 9070
spec 8760 9052 8761
subst 9062 9064 8994 9071 9072
refl 9058
law 9074
subst 9061 9057 8994 9073 9075
spec 9037 9052 9038
subst 9056 9058 8995 9076 9077
* 1 8988
+ 9041 9079
* 5 8991
+ 9044 9081
= 9082 1
+ 8988 9079
+ 8991 9081
= 9085 9035
= 9081 1
+ 52 8802
+ 953 8804
= 9089 1
+ 1 8802
+ 5 8804
= 9092 8
refl 9091
law 9094
subst 9093 8802 8525 8811 9095
+ 1 8804
= 9089 9097
refl 9088
law 9099
subst 9098 52 1 959 9100
subst 9090 9091 9052 9096 9101
spec 971 8720 973
subst 9087 9088 9052 9102 9103
refl 9084
law 9105
subst 9086 9079 9052 9104 9106
+ 1 9081
= 9082 9108
= 9044 1
+ 1864 8843
+ 1864 8845
= 9112 1
+ 51 8843
+ 51 8845
= 9115 216
refl 9114
law 9117
subst 9116 8843 8720 8872 9118
= 9112 8876
refl 9111
law 9121
subst 9120 1864 51 1879 9122
subst 9113 9114 8988 9119 9123
spec 1886 8720 1892
subst 9110 9111 8988 9124 9125
refl 9080
law 9127
subst 9109 9041 8988 9126 9128
subst 9083 9084 9053 9107 9129
spec 1012 8988 8899
subst 9051 9080 9053 9130 9131
subst 9051 9053 8995 9078 9132
refl 9048
law 9134
subst 9050 9042 8995 9133 9135
+ 1 9045
= 9046 9137
refl 9043
law 9139
subst 9138 9041 8988 9126 9140
subst 9047 9048 8996 9136 9141
* 8990 1
+ 55 1010
= 9143 9144
spec 1013 216 1014
spec 9145 8988 9146
subst 8993 9043 8996 9142 9147
subst 8993 8996 8532 9040 9148
* 193 1
s 9150
* 2094 9151
* 8990 8522
= 9153 9143
= 8522 1
+ 8720 51
+ 8724 51
= 9157 1
+ 51 8517
+ 1 9159
spec 2220 8517 2222
+ 8517 51
+ 1 9162
+ 339 51
+ 5 9164
= 9165 8
= 8587 8924
spec 15 8517 846
spec 9167 51 9168
refl 9163
law 9170
subst 9166 9162 9159 9169 9171
spec 8760 51 8761
subst 9158 9163 9160 9172 9173
subst 9158 9160 8988 9161 9174
s 8720
= 1 9157
+ 8720 0
s 9178
+ 8724 0
s 9180
= 9181 193
add0 8720
law 9183
refl 9179
law 9185
subst 9182 9178 8720 9184 9186
addS 8720 0
law 9188
subst 9158 9179 9176 9187 9189
refl 9156
law 9191
subst 9177 9156 9176 9190 9192
= 8522 193
= 776 1
* 216 1
* 1009 5
= 9197 1
+ 55 8517
+ 992 339
= 9200 8924
refl 9199
law 9202
subst 9201 55 1 998 9203
spec 1012 1 8899
subst 9198 9199 8720 9204 9205
= 776 64
refl 9150
law 9208
subst 9207 193 216 7785 9209
subst 9195 9196 8720 9206 9210
refl 9151
law 9212
subst 9194 9150 8720 9211 9213
subst 9155 9176 9156 9193 9214
subst 9155 9156 8988 9175 9215
refl 9152
law 9217
subst 9154 9151 8988 9216 9218
* 1 8522
= 8523 9220
s 193
= 1130 1
+ 216 51
+ 1009 51
= 9225 1
+ 51 7767
+ 51 7740
= 9228 216
refl 9227
law 9230
subst 9229 7767 216 7769 9231
spec 1807 51 7763
subst 9226 9227 2094 9232 9233
s 216
= 1 9225
+ 216 0
s 9237
+ 1009 0
s 9239
= 9240 193
add0 216
law 9242
refl 9238
law 9244
subst 9241 9237 216 9243 9245
addS 216 0
law 9247
subst 9226 9238 9235 9246 9248
refl 9224
law 9250
subst 9236 9224 9235 9249 9251
= 1130 193
refl 9222
law 9254
subst 9253 193 216 7785 9255
subst 9223 9235 9224 9252 9256
subst 9223 9224 2094 9234 9257
* 9222 9151
refl 9259
law 9260
subst 9221 9222 2094 9258 9261
subst 8524 9152 8989 9219 9262
subst 8524 8989 8532 9149 9263
subst 8524 8532 8535 8987 9264
subst 8520 193 5 8521 9265
mp 8513 8514 9266
intro 9267
mp 8510 846 9268
intro 9269
gen 9270
mp 196 8503 9271
intro 9272
dne 9273
intro 9274
gen 9275
mp 347 8501 9276
intro 9277
spec 198 1 846
spec 1040 1 1041
mp 229 9280 846
subst 1180 1 0 846 1389
mp 1038 9281 9282
intro 9283
mp 192 9279 9284
intro 9285
gen 9286
mp 338 9278 9287
intro 9288
imp 316 89
all 9290
= 3729 17
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 616 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
* 193 5
spec 300 9302 846
spec 9301 17 9303
imp 624 89
all 9305
imp 9306 89
spec 9305 1 846
imp 3736 624
* 381 1
+ 9310 5
= 9311 512
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 2596 9316
imp 9317 89
imp 9318 3022
all 9319
= 309 519
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 307 9325
imp 9326 89
= 519 318
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 307 9332
imp 9333 89
imp 9327 9334
all 9335
all 9336
spec 329 112 846
spec 9337 17 9338
spec 9320 5 9339
spec 9309 1 9340
mp 316 9341 846
mp 325 9308 9342
intro 9343
mp 9307 846 9344
intro 9345
gen 9346
mp 9291 9304 9347
intro 9348
dne 9349
gen 9350
gen 9351
gen 9352
mp 336 9289 9353
intro 9354
mp 315 846 3875
intro 9356
dne 9357
mp 307 846 9358
mp 313 846 846
intro 9360
intro 9361
mp 315 846 9362
intro 9363
dne 9364
spec 464 1 846
= 364 1
= 1 3888
subst 9368 309 127 846 3899
subst 9367 309 318 3900 9369
mp 319 9366 9370
intro 9371
mp 466 846 9372
intro 9373
gen 9374
mp 312 9365 9375
intro 9376
dne 9377
mp 322 9359 9378
intro 9379
intro 9380
gen 9381
gen 9382
gen 9383
gen 9384
mp 330 9355 9385
intro 9386
= 289 168
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 287 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 299 9397
all 9398
= 7 168
imp 9400 89
all 9401
imp 9402 89
+ 8504 5
= 9404 0
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9403 9409
imp 9410 89
imp 9411 89
all 9412
imp 9413 89
ind 299
+ 58 0
= 9416 0
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 220 9421
imp 9422 89
spec 9412 0 846
mp 220 846 7706
* 193 0
+ 9426 0
= 9427 0
spec 9418 0 846
* 6 0
+ 9430 0
= 9431 1
mul0 193
law 9433
add0 9426
law 9435
subst 9432 9426 0 9434 9436
mp 9428 9429 9437
intro 9438
mp 9420 9425 9439
intro 9440
mp 9423 9424 9441
intro 9442
mp 9414 9415 9443
+ 571 5
= 9445 283
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 6801 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
mp 293 846 846
intro 9456
intro 9457
mp 295 846 9458
intro 9459
dne 9460
+ 3940 5
= 9462 561
imp 9463 89
all 9464
imp 9465 89
imp 9466 89
imp 6892 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
= 6 283
imp 9473 89
+ 732 1
= 9475 561
imp 9476 89
all 9477
imp 9478 89
+ 571 168
= 9480 283
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
spec 9470 6 846
imp 7739 89
= 1620 5
imp 9490 89
all 9491
imp 9492 89
imp 9489 9493
imp 3047 9494
spec 210 6 846
spec 9495 283 9496
mp 2990 9497 846
mp 9474 9498 846
mp 9479 846 9499
+ 288 6
= 9501 168
spec 9482 1 846
+ 568 168
= 9504 1
s 289
s 3922
= 9507 193
refl 9506
law 9509
subst 9508 289 17 846 9510
addS 288 5
law 9512
subst 9505 9506 168 9511 9513
mp 9502 9503 9514
intro 9515
mp 9484 9500 9516
intro 9517
mp 9487 9488 9518
intro 9519
mp 9472 846 9520
intro 9521
+ 571 0
= 9523 283
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
imp 4696 9528
imp 9529 89
spec 9470 0 846
spec 220 112 846
mp 4696 846 9532
* 283 193
+ 9534 0
= 9535 168
spec 9525 193 846
+ 4368 0
= 9538 1
+ 288 283
= 4212 1
+ 64 1
+ 64 168
= 9542 9543
= 1 561
= 1 168
refl 6
law 9547
subst 9546 6 283 846 9548
refl 283
law 9550
subst 9545 283 6 9549 9551
+ 58 6
refl 9553
law 9554
subst 9544 6 283 9552 9555
subst 9541 9501 168 9514 9556
mulS 283 1
law 9558
add0 9534
law 9560
subst 9539 9534 9540 9559 9561
subst 9539 9540 168 9557 9562
mp 9536 9537 9563
intro 9564
mp 9527 9533 9565
intro 9566
mp 9530 9531 9567
intro 9568
mp 9472 846 9569
intro 9570
mp 9474 9522 9571
intro 9572
dne 9573
mp 9472 846 9574
intro 9575
gen 9576
mp 292 9461 9577
intro 9578
dne 9579
intro 9580
mp 295 846 4101
intro 9582
dne 9583
mp 287 9581 9584
mp 9455 846 9585
intro 9586
gen 9587
mp 298 846 9588
intro 9589
dne 9590
intro 9591
gen 9592
mp 9399 9444 9593
gen 9594
mp 301 9387 9595
intro 9596
= 8 283
imp 9598 89
all 9599
imp 9600 89
imp 9601 268
imp 229 9602
all 9603
imp 9604 272
imp 9605 89
imp 9606 89
imp 229 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 280 9612
all 9613
= 8 0
imp 9615 89
all 9616
imp 9617 89
imp 9618 268
imp 229 9619
all 9620
imp 9621 200
imp 9622 89
imp 9623 89
imp 229 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
ind 280
= 59 168
imp 9631 89
all 9632
imp 9633 89
imp 9618 9634
imp 229 9635
all 9636
imp 102 89
imp 9637 9638
imp 9639 89
imp 9640 89
imp 220 9641
imp 9642 89
spec 9627 193 846
= 216 0
imp 9645 89
all 9646
imp 9647 89
spec 181 0 846
spec 1051 1 1052
spec 1050 0 9650
mp 229 9651 846
mp 9618 9652 846
mp 9648 9649 9653
intro 9654
dne 9655
intro 9656
intro 9657
gen 9658
mp 9637 846 9659
mp 102 9660 3711
intro 9661
mp 9640 9425 9662
intro 9663
mp 9643 9644 9664
intro 9665
mp 9629 9630 9666
= 8 561
imp 9668 89
all 9669
imp 9670 89
imp 9671 268
imp 229 9672
all 9673
imp 635 89
imp 9674 9675
imp 9676 89
imp 9677 89
imp 229 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
* 5 168
= 216 9684
imp 9685 89
all 9686
imp 9687 89
* 17 283
= 59 9689
imp 9690 89
all 9691
imp 9692 89
imp 9601 9693
imp 229 9694
all 9695
= 113 9684
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9696 9701
imp 9702 89
imp 9703 89
imp 9688 9704
imp 9705 89
spec 9681 8965 846
spec 236 1 846
spec 235 6 9708
mp 229 9709 846
spec 220 5 846
mp 1046 9710 9711
mp 9688 846 9712
imp 9546 89
= 70 112
imp 9715 89
all 9716
imp 9717 89
= 70 148
imp 9719 89
all 9720
imp 9721 89
imp 9718 9722
spec 249 1 846
spec 248 5 9724
spec 9723 168 9725
imp 363 416
imp 229 9727
spec 9728 1 846
mp 229 9729 846
spec 251 17 7015
spec 209 168 4475
mp 9601 9732 846
mp 9714 9733 846
mp 287 9731 9734
mp 264 9730 9735
mp 268 9726 9736
mp 9693 846 9737
intro 9738
= 64 9684
spec 9691 5 846
= 7139 9689
subst 1180 1 168 846 1389
= 288 1954
spec 66 168 846
spec 9744 5 9745
subst 9742 168 1 9743 9746
mp 9740 9741 9747
intro 9748
mp 9693 846 9749
intro 9750
mp 9714 9739 9751
intro 9752
dne 9753
intro 9754
intro 9755
gen 9756
mp 9696 846 9757
= 8 9684
imp 9759 89
all 9760
imp 9761 89
spec 2743 1 2744
spec 4638 8965 9763
mp 121 9764 846
spec 259 1 846
spec 258 6 9766
mp 1046 9767 9711
mp 9762 9765 9768
mp 9700 9758 9769
intro 9770
mp 9703 9713 9771
intro 9772
mp 9706 9707 9773
intro 9774
intro 9775
mp 121 846 846
intro 9777
intro 9778
mp 273 846 9779
intro 9780
dne 9781
mp 121 9776 9782
intro 9783
mp 271 846 846
intro 9785
intro 9786
mp 273 846 9787
intro 9788
dne 9789
mp 271 9784 9790
intro 9791
mp 274 846 846
intro 9793
intro 9794
mp 276 846 9795
intro 9796
dne 9797
mp 274 9792 9798
intro 9799
mp 276 846 2947
intro 9801
dne 9802
mp 229 9800 9803
intro 9804
mp 277 9805 846
mp 9683 846 9806
intro 9807
gen 9808
mp 279 846 9809
intro 9810
dne 9811
intro 9812
gen 9813
mp 9614 9667 9814
gen 9815
mp 282 9597 9816
intro 9817
+ 1835 1
= 9819 69
imp 9820 89
all 9821
imp 9822 89
= 25 1835
imp 9824 89
all 9825
imp 9826 89
= 113 1837
imp 9828 89
all 9829
imp 9830 89
+ 1837 1
= 9832 5
imp 9833 89
all 9834
imp 9835 89
imp 9836 121
imp 9831 9837
spec 4639 953 4640
spec 9838 59 9839
= 5 953
spec 4482 953 4483
= 1 1835
refl 953
law 9844
subst 9843 953 5 5211 9845
mp 9841 9842 9846
mp 9827 9840 9847
= 9832 148
imp 9849 89
all 9850
imp 9851 89
imp 229 9852
imp 6823 9853
= 147 1849
imp 9855 89
all 9856
imp 9857 89
imp 108 9858
imp 4688 9859
all 9860
= 2447 112
imp 9862 89
all 9863
imp 9864 89
* 364 17
+ 9866 1
= 9867 148
imp 9868 89
all 9869
imp 9870 89
imp 108 9871
imp 9865 9872
all 9873
all 9874
spec 157 5 846
spec 9875 5 9876
spec 9861 51 9877
spec 9854 1 9878
mp 2982 9879 2984
mp 229 9880 846
mp 9823 9848 9881
intro 9882
gen 9883
gen 9884
mp 260 9818 9885
intro 9886
+ 1926 1
= 9888 7740
imp 9889 89
all 9890
imp 9891 89
= 2077 18
imp 9893 89
all 9894
imp 9895 89
imp 9896 4636
all 9897
spec 166 5 846
spec 9898 1 9899
spec 164 51 9900
= 169 7740
imp 9902 89
all 9903
imp 9904 89
= 9888 168
imp 9906 89
all 9907
imp 9908 89
+ 1931 1
= 9910 283
imp 9911 89
all 9912
imp 9913 89
= 9910 5
imp 9915 89
all 9916
imp 9917 89
imp 3047 9918
imp 9914 9919
+ 5352 1
= 9921 17
imp 9922 89
all 9923
imp 9924 89
= 9921 5
imp 9926 89
all 9927
imp 9928 89
imp 108 9929
imp 9925 9930
all 9931
spec 125 7740 846
spec 9932 6 9933
spec 9920 7767 9934
= 7740 6
imp 7743 9918
spec 110 7740 846
spec 9937 6 9938
subst 9546 6 1009 7756 9548
subst 7743 1009 6 9940 7741
mp 9936 9939 9941
mp 9909 9935 9942
= 7 7740
imp 9944 89
all 9945
imp 9946 89
= 665 168
imp 9948 89
all 9949
imp 9950 89
imp 186 3047
imp 9951 9952
spec 3056 193 3057
spec 9953 7767 9954
mp 173 9955 846
= 193 7767
imp 7766 186
spec 110 193 846
spec 9958 7767 9959
subst 7770 7767 216 7769 7783
subst 7766 216 7767 9961 7785
mp 9957 9960 9962
mp 9947 9956 9963
mp 9905 9943 9964
mp 9892 9901 9965
intro 9966
gen 9967
gen 9968
mp 253 9887 9969
intro 9970
= 1850 348
imp 9972 89
all 9973
imp 9974 89
* 112 64
= 9976 69
spec 9973 64 846
* 127 5831
= 9979 1
* 238 5
* 1849 17
= 9982 7139
refl 9981
law 9984
subst 9983 238 17 846 9985
= 1 9982
spec 6517 1 6518
spec 6047 5 9988
subst 9987 9981 9976 9989 9985
subst 9980 9981 69 9986 9990
mp 9977 9978 9991
intro 9992
mp 9975 846 9993
intro 9994
gen 9995
mp 241 846 9996
intro 9997
dne 9998
intro 9999
gen 10000
gen 10001
gen 10002
mp 250 9971 10003
intro 10004
+ 1864 1
= 10006 69
imp 10007 89
all 10008
imp 10009 89
= 216 1864
imp 10011 89
all 10012
imp 10013 89
= 10006 5
imp 10015 89
all 10016
imp 10017 89
imp 10018 229
imp 10014 10019
spec 1051 1864 1052
spec 10020 59 10021
= 51 1864
= 51 1
imp 10024 229
spec 110 51 846
spec 10025 1864 10026
= 1 1864
refl 1864
law 10029
subst 10028 1864 51 1879 10030
mp 10023 10027 10031
mp 10014 10022 10032
= 10006 148
imp 10034 89
all 10035
imp 10036 89
imp 229 10037
imp 493 10038
= 4707 1849
imp 10040 89
all 10041
imp 10042 89
imp 108 10043
imp 359 10044
all 10045
spec 4722 5 4723
spec 10046 51 10047
spec 10039 1 10048
mp 225 10049 846
mp 229 10050 846
mp 10010 10033 10051
intro 10052
intro 10053
gen 10054
gen 10055
mp 237 10005 10056
intro 10057
gen 1059
mp 221 10058 10059
intro 10060
spec 3056 1 3057
spec 6778 5 10062
spec 3437 1 3438
mp 108 10064 846
mp 187 10065 846
mp 186 10063 10066
mp 204 10067 846
mp 3038 3039 10068
intro 10069
dne 10070
intro 10071
intro 10072
gen 10073
gen 10074
mp 215 10061 10075
intro 10076
mp 192 9279 846
= 562 112
imp 10079 89
all 10080
imp 10081 89
spec 10080 1 846
+ 561 5
= 10084 1
= 1 133
refl 135
law 10087
subst 10086 135 17 846 10088
subst 1069 17 135 10089 1071
= 10084 128
+ 51 1927
+ 112 193
+ 127 6
= 1 10094
= 10094 1
+ 127 1009
= 10097 1
+ 51 2076
= 10099 216
spec 5577 1 5578
refl 1791
law 10102
subst 10100 113 1927 10101 10103
+ 127 216
+ 51 128
= 10105 10106
spec 5589 51 5590
spec 10107 1 10108
subst 10098 1791 10092 10104 10109
= 10094 128
refl 10093
law 10112
subst 10111 193 216 7785 10113
subst 10096 1790 10092 10110 10114
subst 10095 10093 10092 10115 10113
+ 5327 5
= 10117 1
+ 5327 1
= 10119 10106
spec 1808 112 1809
spec 10120 1 10121
subst 10118 1791 10092 10104 10122
= 10084 13
refl 665
law 10125
subst 10124 283 1773 6179 10126
subst 10085 1803 10092 10123 10127
subst 10085 10092 10093 10116 10128
subst 10091 193 5 8521 10129
subst 10085 135 17 10090 10130
mp 6773 10083 10131
intro 10132
mp 10082 846 10133
intro 10134
gen 10135
mp 196 10078 10136
intro 10137
dne 10138
mp 6776 846 10139
intro 10140
= 112 1
= 112 113
= 1 1936
refl 1934
law 10145
subst 10144 1934 17 1940 10146
subst 10143 0 1 9282 10147
subst 10142 25 5 846 10148
mp 37 846 10149
intro 10150
dne 10151
mp 6776 846 10152
intro 10153
mp 192 10141 10154
intro 10155
dne 10156
mp 6776 846 10157
intro 10158
gen 10159
mp 107 846 10160
intro 10161
dne 10162
intro 10163
intro 10164
gen 10165
gen 10166
mp 211 10077 10167
intro 10168
imp 186 89
= 8 168
imp 10171 89
all 10172
imp 10173 89
imp 10170 10174
all 10175
imp 206 10176
all 10177
imp 97 89
imp 10179 9618
all 10180
ind 206
mp 97 846 1058
intro 10183
dne 10184
intro 10185
gen 10186
mp 10181 10182 10187
= 25 283
imp 10189 89
all 10190
imp 10191 89
spec 175 1 846
spec 174 17 10193
imp 9675 363
spec 10195 1 846
= 562 6
imp 10197 89
all 10198
imp 10199 89
imp 635 10200
spec 175 17 846
spec 10201 1 10202
mp 121 10203 846
subst 1735 193 5 8521 10204
mp 6776 846 10205
intro 10206
mp 272 10196 10207
mp 264 10194 10208
subst 9671 193 5 8521 10209
mp 10192 846 10210
intro 10211
gen 10212
mp 196 10078 10213
intro 10214
dne 10215
mp 10174 846 10216
intro 10217
spec 97 6 846
subst 9601 0 1 9282 10219
mp 10174 846 10220
intro 10221
mp 192 10218 10222
intro 10223
dne 10224
intro 10225
gen 10226
intro 10227
gen 10228
mp 10178 10188 10229
mp 207 10169 10230
intro 10231
= 193 0
imp 10233 89
= 6 193
imp 10235 89
all 10236
imp 10237 89
imp 10234 10238
imp 198 10239
all 10240
= 0 0
imp 10242 89
= 0 193
imp 10244 89
all 10245
imp 10246 89
imp 10243 10247
ind 198
refl 0
law 10250
mp 10242 846 10251
intro 10252
dne 10253
intro 10254
mp 10248 10249 10255
= 193 193
spec 10236 1 846
refl 193
law 10259
mp 10257 10258 10260
intro 10261
intro 10262
intro 10263
gen 10264
mp 10241 10256 10265
mp 199 10232 10266
intro 10267
mp 186 10063 846
spec 110 1 846
spec 109 5 10270
subst 1466 5 1 846 1705
mp 1180 10271 10272
mp 204 10269 10273
mp 3038 3039 10274
intro 10275
intro 10276
gen 10277
gen 10278
mp 190 10268 10279
intro 10280
nz 1
law 10282
+ 5 193
= 10284 1347
+ 1 6
= 10286 985
= 6 0
imp 10287 10288
= 1465 13
= 168 5
imp 10290 10291
all 10292
spec 46 193 846
spec 10293 0 10294
spec 10289 5 10295
+ 17 6
= 10297 1
= 1 1934
refl 1347
law 10300
subst 10299 1347 5 7746 10301
subst 7724 5 1347 10302 846
+ 17 1009
= 10304 1
+ 17 216
= 10306 7733
spec 5430 51 5431
spec 10307 1 10308
subst 10305 1806 7721 7731 10309
= 10297 25
refl 10284
law 10312
subst 10311 193 216 7785 10313
subst 10298 2219 7721 10310 10314
subst 10298 7721 7 7761 10315
subst 10298 7 1347 10303 10316
mp 10285 10296 10317
mp 10233 10283 10318
mp 89 846 10319
intro 10320
gen 10321
mp 179 846 10322
intro 10323
dne 10324
intro 10325
gen 10326
mp 182 10281 10327
intro 10328
spec 9949 1 846
+ 283 5
= 10331 193
= 1 135
refl 25
law 10334
subst 10333 25 5 846 10335
subst 1466 5 25 10336 1705
= 10331 1
s 25
s 135
= 1 10340
= 10340 1
+ 42 51
+ 2272 51
= 10344 1
+ 1 1926
+ 5 1931
= 10347 8
refl 10346
law 10349
subst 10348 1926 1770 1930 10350
+ 2272 1
= 10352 5428
spec 22 17 2252
spec 10353 51 10354
subst 10345 10346 2335 10351 10355
subst 10345 2335 2270 2336 10356
s 42
= 1 10344
+ 42 0
s 10360
+ 2272 0
s 10362
= 10363 193
add0 42
law 10365
refl 10361
law 10367
subst 10364 10360 42 10366 10368
addS 42 0
law 10370
subst 10345 10361 10358 10369 10371
refl 10343
law 10373
subst 10359 10343 10358 10372 10374
= 10340 193
spec 1928 1 1929
refl 10339
law 10378
subst 10376 25 42 10377 10379
subst 10342 10358 10343 10375 10380
subst 10342 10343 2270 10357 10381
subst 10341 10339 2270 10382 10379
+ 1773 5
= 10384 1
+ 51 135
= 10386 216
refl 7733
law 10388
subst 10387 25 42 10377 10389
spec 1804 1 1810
subst 10385 7733 2270 10390 10391
= 10331 13
refl 169
law 10394
subst 10393 168 1770 1950 10395
subst 10338 7732 2270 10392 10396
subst 10338 2270 10339 10383 10397
subst 10332 25 5 10337 10398
mp 170 10330 10399
intro 10400
mp 9951 846 10401
intro 10402
gen 10403
mp 107 846 10404
intro 10405
dne 10406
intro 10407
gen 10408
gen 10409
mp 176 10329 10410
intro 10411
spec 130 1 846
+ 113 5
= 10414 18
= 2077 113
= 2076 112
imp 10416 10417
= 2379 8
= 2378 5
imp 10419 10420
all 10421
spec 40 113 846
spec 10422 17 10423
spec 10418 5 10424
+ 2076 17
= 10426 1
+ 1 2272
+ 133 5
= 1 10429
= 10429 1
+ 17 127
+ 10432 5
= 10433 1
+ 5 1927
spec 32 112 5446
+ 17 2076
= 10437 25
refl 5428
law 10439
subst 10438 113 1927 10101 10440
+ 10432 1
+ 17 128
= 10442 10443
spec 5095 112 5096
spec 10444 1 10445
subst 10434 5428 10435 10441 10446
subst 10434 10435 10428 10436 10447
= 10429 13
spec 5577 5 5578
refl 159
law 10451
subst 10449 135 2272 10450 10452
subst 10431 10352 10428 10448 10453
subst 10430 159 10428 10454 10452
+ 1927 5
+ 5 127
+ 10457 17
= 10458 1
+ 1 135
+ 5 133
= 10461 8
refl 10460
law 10463
subst 10462 135 2272 10450 10464
+ 10457 1
= 10466 1794
spec 22 112 2252
spec 10467 5 10468
subst 10459 10460 10428 10465 10469
= 10426 42
refl 10414
law 10472
subst 10471 113 1927 10101 10473
subst 10427 10456 10428 10470 10474
subst 10427 10428 159 10455 10475
subst 10427 159 18 846 10476
mp 10415 10425 10477
mp 114 10413 10478
intro 10479
mp 132 846 10480
intro 10481
gen 10482
mp 162 846 10483
intro 10484
dne 10485
intro 10486
gen 10487
gen 10488
gen 10489
mp 167 10412 10490
intro 10491
* 364 112
+ 10493 1
= 10494 146
imp 10495 89
all 10496
imp 10497 89
* 512 127
+ 10499 1
= 10500 10493
imp 10501 89
all 10502
imp 10503 89
+ 5808 1850
+ 10493 10505
= 10506 146
spec 10502 10505 846
+ 5832 64
+ 10499 10509
= 10510 2181
= 1 4978
refl 475
law 10513
subst 10512 475 127 846 10514
subst 3890 127 475 10515 3892
* 4978 5
+ 5832 10517
+ 10499 10518
* 4978 1
= 10519 10520
= 1 2076
refl 113
law 10523
subst 10522 113 17 846 10524
subst 1069 17 113 10525 1071
= 10519 1
+ 5808 5940
+ 5019 10528
+ 64 10529
* 475 113
* 4978 2076
= 1 10532
= 10532 1
+ 5 364
* 10535 1927
+ 17 512
* 10537 10457
= 10538 1
+ 64 5808
+ 5019 5940
+ 10540 10541
+ 5831 5832
* 127 512
+ 5038 10544
+ 10543 10545
= 10546 1
+ 5808 10541
+ 64 10548
+ 5832 10545
+ 5831 10550
= 10551 5849
+ 5832 5065
+ 5038 7171
= 10553 10554
spec 8192 5019 8193
spec 10555 5940 10556
refl 10549
law 10558
subst 10552 10548 10529 10557 10559
+ 10543 1
+ 5831 7171
= 10561 10562
spec 5960 5808 5961
spec 10563 10541 10564
subst 10547 10549 10530 10560 10565
* 5 1927
* 364 1927
+ 10567 10568
* 17 10457
* 512 10457
+ 10570 10571
= 10572 1
+ 10540 10568
+ 10543 10571
= 10575 10561
= 10571 1
+ 5342 10493
+ 5654 10499
= 10579 1
+ 5019 10493
+ 5038 10499
= 10582 5065
spec 5661 112 5662
refl 10581
law 10585
subst 10583 10493 5940 10584 10586
+ 1 10499
= 10579 10588
refl 10578
law 10590
subst 10589 5342 5019 5663 10591
subst 10580 10581 10541 10587 10592
* 512 8
+ 5654 5660
= 10594 10595
* 519 8
* 519 5
+ 10598 8336
= 10597 10599
all 10600
spec 74 364 846
spec 10601 1 10602
spec 10596 112 10603
subst 10577 10578 10541 10593 10604
refl 10574
law 10606
subst 10576 10568 10541 10605 10607
+ 1 10571
= 10572 10609
= 10570 1
+ 59 5808
+ 69 5832
= 10613 8031
refl 10612
law 10615
subst 10614 59 64 7227 10616
spec 5202 1 5203
spec 72 112 10618
subst 10611 10612 10540 10617 10619
refl 10569
law 10621
subst 10610 10567 10540 10620 10622
subst 10573 10574 10542 10608 10623
* 10537 1
+ 70 5660
= 10625 10626
* 135 1
+ 238 59
= 10628 10629
all 10630
spec 80 5 846
spec 10631 364 10632
spec 10627 1927 10633
subst 10539 10569 10542 10624 10634
subst 10539 10542 10530 10566 10635
* 10535 113
* 10537 2076
= 10638 10625
refl 10637
law 10640
subst 10639 113 1927 10101 10641
* 1 2076
= 10532 10643
spec 5289 5 5290
refl 10531
law 10646
subst 10644 475 10535 10645 10647
subst 10534 10637 10536 10642 10648
subst 10534 10536 10530 10636 10649
subst 10533 10531 10530 10650 10647
+ 5019 5808
+ 64 10652
+ 5940 10653
+ 5038 5832
+ 5831 10655
+ 10544 10656
= 10657 1
+ 5940 10652
+ 64 10659
+ 10544 10655
+ 5831 10661
= 10662 5849
= 10661 1
+ 5940 5808
+ 5019 10665
+ 10544 5832
+ 5038 10667
= 10668 5065
+ 10544 1
+ 1 10544
= 10670 10671
spec 15 5940 846
spec 10672 5808 10673
refl 10666
law 10675
subst 10669 10665 10528 10674 10676
+ 10544 5065
+ 5038 10670
= 10678 10679
* 364 519
+ 10681 8
+ 10681 1
+ 5 10683
= 10682 10684
all 10685
spec 34 5940 846
spec 10686 5019 10687
spec 10680 5808 10688
subst 10664 10666 10529 10677 10689
refl 10660
law 10691
subst 10663 10659 10529 10690 10692
+ 10544 5849
+ 5831 10670
= 10694 10695
spec 10686 64 10687
spec 10696 10652 10697
subst 10658 10660 10530 10693 10698
* 475 1
+ 5808 10700
+ 5940 10701
+ 10544 10518
= 10703 10670
= 10518 1
+ 64 5019
+ 5808 10706
+ 5831 5038
+ 5832 10708
= 10709 1
+ 5808 5019
+ 64 10711
+ 5832 5038
+ 5831 10713
= 10714 5849
spec 8032 5019 8033
refl 10712
law 10717
subst 10715 10711 10652 10716 10718
+ 5832 5849
= 10720 10562
spec 8192 64 8193
spec 10721 5019 10722
subst 10710 10712 10653 10719 10723
= 10518 7171
= 10517 1
* 10535 1
* 10537 5
= 10728 1
+ 59 5342
+ 69 5654
= 10731 1
+ 64 5342
+ 5831 5654
= 10734 5849
refl 10733
law 10736
subst 10735 5342 5019 5663 10737
= 10731 5667
refl 10730
law 10740
subst 10739 59 64 7227 10741
subst 10732 10733 10706 10738 10742
spec 10627 1 10633
subst 10729 10730 10706 10743 10744
= 10517 64
refl 10700
law 10747
subst 10746 475 10535 10645 10748
subst 10726 10727 10706 10745 10749
refl 10701
law 10751
subst 10725 10700 10706 10750 10752
subst 10705 10707 10653 10724 10753
refl 10702
law 10755
subst 10704 10701 10653 10754 10756
+ 1 10518
= 10519 10758
+ 10493 10701
refl 10760
law 10761
subst 10759 10493 5940 10584 10762
subst 10527 10702 10654 10757 10763
subst 10527 10654 10530 10699 10764
subst 10527 10530 10531 10651 10765
subst 10521 113 17 10526 10766
subst 10511 475 127 10516 10767
mp 10507 10508 10768
intro 10769
mp 10504 846 10770
intro 10771
gen 10772
mp 116 846 10773
intro 10774
dne 10775
mp 10498 846 10776
intro 10777
gen 10778
mp 131 846 10779
intro 10780
dne 10781
intro 10782
intro 10783
gen 10784
gen 10785
gen 10786
gen 10787
mp 158 10492 10788
intro 10789
+ 364 112
+ 10791 1
= 10792 133
imp 10793 89
all 10794
imp 10795 89
+ 512 127
+ 10797 1
= 10798 10791
imp 10799 89
all 10800
imp 10801 89
+ 10791 8
= 10803 133
spec 10800 8 846
+ 10797 18
= 10806 1927
+ 4978 1
= 10806 10808
= 10806 1
+ 112 364
+ 5 10811
+ 1 10812
+ 475 113
+ 4978 2076
= 1 10815
= 10815 1
+ 10535 1927
+ 10537 10457
= 10819 1
+ 1 10811
+ 5 10821
spec 32 10811 5446
+ 364 1927
+ 5 10824
+ 512 10457
+ 17 10826
= 10827 25
= 10826 1
+ 1 10791
+ 5 10797
= 10831 8
spec 5289 112 5290
refl 10830
law 10834
subst 10832 10791 10811 10833 10835
+ 512 8
+ 5 2459
= 10837 10838
+ 519 8
+ 5 2474
= 10840 10841
all 10842
spec 34 364 846
spec 10843 1 10844
spec 10839 112 10845
subst 10829 10830 10821 10836 10846
refl 10825
law 10848
subst 10828 10824 10821 10847 10849
+ 10537 1
+ 17 2459
= 10851 10852
spec 5095 364 5096
spec 10853 1927 10854
subst 10820 10825 10822 10850 10855
subst 10820 10822 10813 10823 10856
+ 10535 113
+ 10537 2076
= 10859 10851
refl 10858
law 10861
subst 10860 113 1927 10101 10862
+ 1 2076
= 10815 10864
refl 10814
law 10866
subst 10865 475 10535 10645 10867
subst 10817 10858 10818 10863 10868
subst 10817 10818 10813 10857 10869
subst 10816 10814 10813 10870 10867
+ 10811 13
+ 127 512
+ 10873 752
= 10874 1
+ 1 10535
+ 112 10876
+ 5 10537
+ 127 10878
= 10879 1
+ 112 10535
+ 1 10881
+ 127 10537
+ 5 10883
= 10884 8
+ 127 25
= 10886 10443
spec 5589 5 5590
spec 10887 364 10888
refl 10882
law 10890
subst 10885 10881 10812 10889 10891
spec 1795 10535 5597
subst 10880 10882 10813 10892 10893
+ 364 13
+ 112 10895
+ 512 752
+ 127 10897
= 10898 128
= 10897 1
+ 1 475
+ 5 4978
= 10902 8
refl 10901
law 10904
subst 10903 475 10535 10645 10905
spec 10839 5 10845
subst 10900 10901 10876 10906 10907
refl 10896
law 10909
subst 10899 10895 10876 10908 10910
+ 10873 1
+ 127 2459
= 10912 10913
+ 475 1
= 10915 5586
all 10916
spec 23 112 846
spec 10917 364 10918
spec 10914 13 10919
subst 10875 10896 10877 10911 10920
subst 10875 10877 10813 10894 10921
+ 10811 8
+ 10873 18
= 10924 10912
refl 10923
law 10926
subst 10925 8 13 5388 10927
+ 1 18
= 10806 10929
refl 10803
law 10931
subst 10930 10791 10811 10833 10932
subst 10810 10923 10872 10928 10933
subst 10810 10872 10813 10922 10934
subst 10810 10813 10814 10871 10935
subst 10809 113 17 10526 10936
subst 10807 475 127 10516 10937
mp 10804 10805 10938
intro 10939
mp 10802 846 10940
intro 10941
gen 10942
mp 116 846 10943
intro 10944
dne 10945
mp 10796 846 10946
intro 10947
gen 10948
mp 131 846 10949
intro 10950
dne 10951
intro 10952
intro 10953
gen 10954
gen 10955
gen 10956
gen 10957
mp 145 10790 10958
intro 10959
= 1793 17
spec 9863 8 846
+ 364 18
= 10963 1
= 10963 13
= 1 2378
subst 10966 2076 112 846 2543
refl 112
law 10968
subst 6970 112 2076 10967 10969
+ 1 10457
+ 2378 5
= 1 10972
= 10972 1
+ 2747 5
= 10975 1
+ 5 3924
spec 32 127 5446
+ 17 475
= 10979 25
spec 5353 1 5354
refl 1794
law 10982
subst 10980 128 3924 10981 10983
+ 2747 1
+ 17 2447
= 10985 10986
spec 5095 127 5096
spec 10987 1 10988
subst 10976 1794 10977 10984 10989
subst 10976 10977 10971 10978 10990
= 10972 13
spec 5353 5 5354
refl 2077
law 10994
subst 10992 2076 10457 10993 10995
subst 10974 10466 10971 10991 10996
subst 10973 2077 10971 10997 10995
+ 127 13
+ 364 752
= 11000 1
+ 5 2378
= 11002 8
refl 10864
law 11004
subst 11003 2076 10457 10993 11005
all 10839
spec 34 127 846
spec 11007 1 11008
spec 5588 5 11009
subst 11001 10864 10971 11006 11010
= 10963 2447
refl 1793
law 11013
subst 11012 8 13 5388 11014
subst 10964 10999 10971 11011 11015
subst 10964 10971 2077 10998 11016
subst 10965 2076 112 10970 11017
subst 10964 113 17 10526 11018
mp 10961 10962 11019
intro 11020
mp 9865 846 11021
intro 11022
gen 11023
mp 116 846 11024
intro 11025
dne 11026
mp 4636 846 11027
intro 11028
gen 11029
mp 116 846 11030
intro 11031
dne 11032
intro 11033
intro 11034
gen 11035
gen 11036
gen 11037
mp 126 10960 11038
intro 11039
= 1347 1
spec 106 0 846
= 1934 1
subst 11043 5 1 846 7746
mp 11041 11042 11044
intro 11045
intro 11046
gen 11047
gen 11048
mp 111 11040 11049
intro 11050
= 7767 193
spec 100 51 846
= 1 6
subst 11054 193 216 7785 10260
subst 7771 216 193 11055 7769
mp 11052 11053 11056
intro 11057
gen 11058
mp 103 11051 11059
intro 11060
spec 95 1 846
spec 3 1 846
mp 3 11062 11063
intro 11064
gen 11065
mp 98 11061 11066
intro 11067
= 985 1
spec 90 0 846
mp 11069 11070 7775
intro 11071
gen 11072
mp 93 11068 11073
intro 11074
* 69 193
* 5 193
* 17 11077
= 11076 11078
imp 84 11079
all 11080
* 59 0
* 1 0
* 5 11083
= 11082 11084
ind 84
* 69 0
= 11087 1
* 5 0
* 17 0
= 11090 70
= 1 11089
mul0 1
law 11093
refl 11083
law 11095
subst 11092 11083 0 11094 11096
refl 11089
law 11098
subst 11091 0 11083 11097 11099
= 1 11090
mul0 5
law 11102
subst 11101 11089 0 11103 11099
subst 1038 11089 11084 11100 11104
mul0 59
law 11106
subst 11088 0 11084 11105 11107
mp 11085 11086 11108
* 348 6
= 11110 1
+ 82 69
* 348 5
+ 11113 348
= 11114 1
+ 83 69
+ 8443 348
= 11117 1
+ 59 5
* 17 11119
+ 69 17
* 112 11121
= 11122 238
* 17 6
= 1 11124
mulS 5 1
law 11126
refl 11077
law 11128
subst 11125 11077 11119 11127 11129
refl 11120
law 11131
subst 11123 11119 11077 11130 11132
= 1 11122
* 112 787
+ 8443 238
= 11135 11136
spec 1853 59 1854
spec 11137 5 11138
subst 11134 11120 11116 11139 11132
subst 11118 11120 11078 11133 11140
= 11114 7526
refl 11112
law 11143
subst 11142 82 83 846 11144
subst 11115 11116 11078 11141 11145
mulS 69 1
law 11147
subst 11111 11112 11078 11146 11148
intro 11149
gen 11150
mp 11081 11109 11151
gen 11152
gen 11153
mp 87 11075 11154
intro 11155
+ 112 17
* 11157 5
= 11158 1
* 1 18
* 5 11157
= 11161 1
+ 7139 64
+ 5808 5831
= 11164 1
+ 70 64
+ 148 5831
+ 148 1
= 11167 11168
spec 66 1 846
spec 65 5 11170
refl 11166
law 11172
subst 11169 64 59 11171 11173
+ 1 5831
= 11164 11175
spec 65 17 11170
refl 11163
law 11178
subst 11176 7139 70 11177 11179
subst 11165 11166 77 11174 11180
* 5 113
+ 5808 59
= 11182 11183
spec 73 17 972
spec 11184 5 11185
subst 11162 11163 77 11181 11186
* 11157 1
* 1 11157
= 11188 11189
spec 66 18 846
spec 11190 1 11191
subst 11159 11160 77 11187 11192
gen 11193
gen 11194
gen 11195
mp 81 11156 11196
intro 11197
* 17 10284
* 17 193
+ 69 11200
= 11199 11201
imp 72 11202
all 11203
* 5 985
+ 59 11089
= 11205 11206
ind 72
* 17 1347
= 11209 1
= 69 1
+ 59 0
+ 69 0
= 11213 787
refl 11212
law 11215
subst 11214 0 11089 11104 11216
= 1 11213
add0 59
law 11219
subst 11218 11212 59 11220 11216
subst 11211 11212 11206 11217 11221
= 11209 70
refl 11205
law 11224
subst 11223 985 1 7775 11225
subst 11210 59 11206 11222 11226
mp 11207 11208 11227
* 112 10297
= 11229 1
* 17 9
s 18
* 112 11232
= 11233 1
+ 68 17
* 112 18
+ 11236 112
= 11237 1
+ 71 17
+ 348 148
+ 11240 112
= 11241 1
+ 70 17
+ 69 11243
+ 148 112
+ 348 11245
= 11246 799
* 112 6
= 1 11248
mulS 17 1
law 11250
refl 11200
law 11252
subst 11249 11200 11243 11251 11253
refl 11244
law 11255
subst 11247 11243 11200 11254 11256
+ 11240 1
+ 348 11168
= 11258 11259
+ 5803 5
+ 11261 1
+ 5803 8
= 11262 11263
all 11264
spec 23 69 846
spec 11265 70 11266
spec 11260 17 11267
subst 11242 11244 11201 11257 11268
= 11237 1927
refl 11235
law 11271
subst 11270 68 71 846 11272
subst 11238 11239 11201 11269 11273
mulS 17 8
law 11275
subst 11234 11235 11201 11274 11276
= 11229 238
addS 5 1
law 11279
refl 11199
law 11281
subst 11278 10284 9 11280 11282
subst 11230 11231 11201 11277 11283
intro 11284
gen 11285
mp 11204 11228 11286
gen 11287
gen 11288
mp 75 11198 11289
intro 11290
= 11077 9302
imp 65 11292
all 11293
= 11083 48
ind 65
= 11089 1
* 0 5
= 1 11298
spec 49 1 846
refl 48
law 11301
subst 11299 48 0 11300 11302
subst 11297 0 48 11303 11094
mp 11295 11296 11304
= 11124 1
= 11121 1
+ 64 5
* 6 17
= 1 11309
spec 62 1 846
spec 61 5 11311
refl 9302
law 11313
subst 11310 9302 11308 11312 11314
= 11121 42
refl 11119
law 11317
subst 11316 59 64 846 11318
subst 11307 11308 9302 11315 11319
subst 11306 11119 9302 11320 11127
intro 11321
gen 11322
mp 11294 11305 11323
gen 11324
mp 67 11291 11325
intro 11326
* 6 193
+ 11077 193
= 11328 11329
imp 61 11330
all 11331
+ 11083 0
= 9426 11333
ind 61
= 9430 1
+ 11089 0
= 1 11337
add0 11083
law 11339
refl 11333
law 11341
subst 11338 11333 11083 11340 11342
subst 1038 11083 11333 11343 11097
subst 11336 0 11333 11344 9434
mp 11334 11335 11345
* 168 6
= 11347 1
+ 7996 168
= 11349 1
+ 60 6
+ 69 5
+ 11352 168
= 11353 1
+ 60 5
s 11355
+ 11352 17
s 11357
= 11358 1
+ 11119 1
s 11360
+ 11121 5
s 11362
= 11363 1
+ 11119 193
+ 11121 6
= 11366 10286
refl 11365
law 11368
subst 11367 11119 11077 11130 11369
= 1 11366
addS 11119 1
law 11372
subst 11371 11365 11361 11373 11369
subst 11364 11365 11329 11370 11374
= 11358 193
+ 11352 1
+ 787 5
= 11377 11378
+ 445 1
+ 799 5
= 11380 11381
all 11382
spec 29 59 846
spec 11383 1 11384
spec 11379 5 11385
refl 11356
law 11387
subst 11376 11355 11360 11386 11388
subst 11359 11361 11329 11375 11389
addS 60 5
law 11391
subst 11354 11356 11329 11390 11392
= 11349 1465
subst 11394 58 60 846 9555
subst 11350 11351 11329 11393 11395
mulS 6 1
law 11397
subst 11348 9553 11329 11396 11398
intro 11399
gen 11400
mp 11332 11346 11401
gen 11402
mp 63 11327 11403
intro 11404
* 51 193
= 11406 193
imp 56 11407
all 11408
= 1174 0
ind 56
mp 11410 11411 1395
* 51 6
= 11413 1
+ 55 51
+ 992 51
= 11416 1
+ 55 0
s 11418
+ 992 0
s 11420
= 11421 1
s 55
s 992
= 11424 193
refl 11423
law 11426
subst 11425 55 1 846 11427
= 11421 193
add0 55
law 11430
refl 11419
law 11432
subst 11429 11418 55 11431 11433
subst 11422 11423 193 11428 11434
addS 55 0
law 11436
subst 11417 11419 193 11435 11437
mulS 51 1
law 11439
subst 11414 11415 193 11438 11440
intro 11441
gen 11442
mp 11409 11412 11443
mp 57 11405 11444
intro 11445
= 953 1
+ 11083 1
+ 11089 5
= 11449 1
= 11449 13
refl 11448
law 11452
subst 11451 11083 0 11094 11453
subst 11450 2 1 11063 11454
mulS 1 0
law 11456
subst 11447 11448 1 11455 11457
gen 11458
mp 54 11446 11459
intro 11460
* 0 193
= 11462 0
imp 49 11463
all 11464
* 0 0
= 11466 0
ind 49
mul0 0
law 11469
mp 11467 11468 11470
* 0 6
= 11472 1
+ 48 0
+ 11298 0
= 11475 1
add0 48
law 11477
subst 11476 48 0 846 11478
mulS 0 1
law 11480
subst 11473 11474 0 11479 11481
intro 11482
gen 11483
mp 11465 11471 11484
mp 50 11461 11485
intro 11486
= 113 25
imp 11488 3921
= 128 8
= 127 5
imp 11490 11491
all 11492
spec 40 17 846
spec 11493 5 11494
spec 11489 1 11495
= 135 1
= 2272 1
spec 14 5 7768
subst 11498 13 8 11499 846
subst 11497 42 8 11500 10377
mp 36 11496 11501
intro 11502
gen 11503
gen 11504
gen 11505
mp 47 11487 11506
intro 11507
+ 17 193
= 11509 10284
imp 11510 37
imp 38 11511
all 11512
= 1347 985
imp 11514 104
ind 38
subst 11043 985 1 7775 846
subst 1527 1347 1 11517 10302
intro 11518
mp 11515 11516 11519
= 10339 9
inj 25 8
law 11522
+ 112 6
= 11524 1
subst 11525 10284 9 11280 846
= 1 11524
addS 17 1
law 11528
refl 11509
law 11530
subst 11527 11509 10339 11529 11531
subst 10342 11509 9 11526 11532
mp 11521 11523 11533
mp 36 846 11534
intro 11535
intro 11536
gen 11537
mp 11513 11520 11538
gen 11539
gen 11540
mp 41 11508 11541
intro 11542
+ 112 18
= 11544 1
+ 11157 5
= 11546 1
+ 752 1
+ 17 112
+ 11549 1
= 11550 5876
spec 5095 17 5096
spec 11551 1 11552
= 11546 13
spec 1928 5 1929
refl 19
law 11556
subst 11554 18 752 11555 11557
subst 11547 11548 31 11553 11558
= 1 11546
+ 11157 1
= 11561 5875
spec 2079 5 2080
spec 11562 1 11563
subst 11560 19 20 11564 11557
subst 11545 19 31 11559 11565
gen 11566
gen 11567
gen 11568
mp 35 11543 11569
intro 11570
+ 17 13
+ 135 17
= 1 11573
spec 2079 1 2080
spec 5094 5 11575
refl 26
law 11577
subst 11574 26 11572 11576 11578
= 11544 113
refl 20
law 11581
subst 11580 8 13 5388 11582
subst 11545 11572 26 11579 11583
subst 11547 20 26 11584 11564
gen 11585
gen 11586
gen 11587
mp 30 11571 11588
intro 11589
+ 18 193
+ 17 10284
= 11591 11592
imp 21 11593
all 11594
+ 8 0
+ 5 985
= 11596 11597
ind 21
+ 18 0
= 11600 1
= 18 25
= 1 1347
refl 985
law 11604
subst 11603 985 1 7775 11605
refl 8
law 11607
subst 11602 1 985 11606 11608
add0 8
law 11610
subst 11601 8 11597 11609 11611
mp 11598 11599 11612
+ 11157 6
= 11614 1
s 19
s 11546
= 11617 1
s 20
s 11544
= 11620 1
+ 17 9
+ 112 11232
= 11623 113
= 1 10297
subst 11625 10284 9 11280 10313
refl 11622
law 11627
subst 11624 9 10284 11626 11628
= 1 11623
addS 17 8
law 11631
subst 11630 11622 11619 11632 11628
subst 11621 11622 11592 11629 11633
= 11617 193
refl 11616
law 11636
subst 11635 19 20 846 11637
subst 11618 11619 11592 11634 11638
addS 18 1
law 11640
subst 11615 11616 11592 11639 11641
intro 11642
gen 11643
mp 11595 11613 11644
gen 11645
gen 11646
mp 24 11590 11647
intro 11648
= 10284 7716
imp 14 11650
all 11651
= 985 2
ind 14
+ 0 5
= 1 11655
refl 2
law 11657
subst 11656 2 1 11063 11658
subst 11041 1 2 11659 7775
mp 11653 11654 11660
= 11232 1
s 13
= 1 7719
spec 11 1 846
spec 10 5 11665
subst 11664 7716 11663 11666 7787
= 11232 193
refl 9
law 11669
subst 11668 8 13 846 11670
subst 11662 11663 7716 11667 11671
subst 10298 9 7716 11672 11280
intro 11673
gen 11674
mp 11652 11661 11675
gen 11676
mp 16 11649 11677
intro 11678
+ 6 193
s 10284
= 11680 11681
imp 10 11682
all 11683
+ 193 0
= 11685 7772
ind 10
+ 6 0
= 11688 1
subst 10235 1 985 11606 10260
add0 193
law 11691
subst 11689 193 7772 11690 11692
mp 11686 11687 11693
+ 168 6
= 11695 1
s 7
s 7722
= 11698 1
s 9
s 11232
= 11701 193
refl 11700
law 11703
subst 11702 9 10284 11626 11704
= 11698 193
refl 11697
law 11707
subst 11706 7 9 846 11708
subst 11699 11700 11681 11705 11709
addS 6 1
law 11711
subst 11696 11697 11681 11710 11712
intro 11713
gen 11714
mp 11684 11694 11715
gen 11716
mp 12 11679 11717
intro 11718
+ 0 193
= 11720 193
imp 3 11721
all 11722
= 1310 0
ind 3
mp 11724 11725 1312
+ 0 6
= 11727 1
s 2
s 11655
= 11730 193
refl 11729
law 11732
subst 11731 2 1 846 11733
addS 0 1
law 11735
subst 11728 11729 193 11734 11736
intro 11737
gen 11738
mp 11723 11726 11739
mp 4 11719 11740"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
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
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n4)) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 + n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n5))) → False)) → False) → False)) → False))))) → ((n4 * (Nat.succ (Nat.succ 0))) = ((Nat.succ n3) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 * (Nat.succ (Nat.succ 0))) = ((Nat.succ n0) * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ n0) * n0)) → False)) → False) → False)) → False)) → False)) → False)))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 + n5)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n6 + n5))))))))) → ((n4 * (Nat.succ (Nat.succ 0))) = ((Nat.succ n3) * n3))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n1 * (Nat.succ (Nat.succ 0))) = ((Nat.succ n0) * n0)) → ((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = ((Nat.succ n0) * n0))))))))))) :=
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
