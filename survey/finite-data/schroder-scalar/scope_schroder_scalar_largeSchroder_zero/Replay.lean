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
* 83 14
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 0 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
= 32 87
imp 101 10
all 102
imp 103 10
+ 92 6
= 0 105
imp 106 10
all 107
imp 108 10
imp 109 10
imp 104 110
imp 111 10
= 2 83
imp 112 113
imp 100 114
all 115
all 116
all 117
v n5
s 119
+ 120 2
v n12
= 121 122
imp 123 10
all 124
imp 125 10
v n13
* 120 127
s 128
= 32 129
imp 130 10
all 131
imp 132 10
v n14
* 2 129
+ 135 6
= 134 136
imp 137 10
all 138
imp 139 10
imp 140 10
imp 133 141
imp 142 10
+ 83 2
* 83 0
s 145
= 144 146
imp 147 10
all 148
imp 149 10
* 2 146
+ 151 82
= 4 152
imp 153 10
all 154
imp 155 10
imp 156 10
imp 150 157
imp 158 10
+ 119 2
v n10
= 160 161
imp 162 10
all 163
imp 164 10
+ 4 0
v n9
= 166 167
v n18
* 120 169
s 170
= 3 171
imp 172 10
all 173
imp 174 10
v n19
* 2 171
+ 177 0
= 176 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 175 183
imp 184 10
* 5 169
s 186
= 25 187
imp 188 10
all 189
imp 190 10
* 2 187
+ 192 14
= 176 193
imp 194 10
all 195
imp 196 10
imp 197 10
imp 191 198
imp 199 10
* 120 40
s 201
= 32 202
imp 203 10
all 204
imp 205 10
* 2 202
+ 207 6
= 167 208
imp 209 10
all 210
imp 211 10
imp 212 10
imp 206 213
imp 214 10
* 0 14
+ 6 216
s 217
+ 218 2
s 120
* 220 40
s 221
= 219 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 217
= 167 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
imp 215 235
imp 200 236
imp 185 237
imp 168 238
imp 165 239
all 240
all 241
all 242
all 243
all 244
* 220 0
s 246
= 25 247
imp 248 10
all 249
imp 250 10
* 2 247
+ 252 14
= 4 253
imp 254 10
all 255
imp 256 10
imp 257 10
imp 251 258
imp 259 10
+ 6 14
s 261
+ 262 2
* 220 127
s 264
= 263 265
imp 266 10
all 267
imp 268 10
* 2 265
+ 270 261
= 134 271
imp 272 10
all 273
imp 274 10
imp 275 10
imp 269 276
imp 277 10
imp 260 278
imp 245 279
imp 159 280
imp 143 281
imp 126 282
all 283
all 284
all 285
all 286
all 287
s 26
+ 289 2
= 290 33
imp 291 10
all 292
imp 293 10
* 289 40
s 295
= 25 296
imp 297 10
all 298
imp 299 10
* 2 296
+ 301 14
= 167 302
imp 303 10
all 304
imp 305 10
imp 306 10
imp 300 307
imp 308 10
* 83 4
s 310
= 144 311
imp 312 10
all 313
imp 314 10
* 2 311
+ 316 82
= 119 317
imp 318 10
all 319
imp 320 10
imp 321 10
imp 315 322
imp 323 10
v n11
= 160 325
imp 326 10
all 327
imp 328 10
= 166 161
= 3 129
imp 331 10
all 332
imp 333 10
+ 135 0
= 134 335
imp 336 10
all 337
imp 338 10
imp 339 10
imp 334 340
imp 341 10
* 5 127
s 343
= 25 344
imp 345 10
all 346
imp 347 10
* 2 344
+ 349 14
= 134 350
imp 351 10
all 352
imp 353 10
imp 354 10
imp 348 355
imp 356 10
* 120 167
s 358
= 32 359
imp 360 10
all 361
imp 362 10
* 2 359
+ 364 6
= 161 365
imp 366 10
all 367
imp 368 10
imp 369 10
imp 363 370
imp 371 10
* 220 167
s 373
= 219 374
imp 375 10
all 376
imp 377 10
* 2 374
+ 379 217
= 161 380
imp 381 10
all 382
imp 383 10
imp 384 10
imp 378 385
imp 386 10
imp 372 387
imp 357 388
imp 342 389
imp 330 390
imp 329 391
all 392
all 393
all 394
all 395
all 396
s 289
* 398 4
s 399
= 3 400
imp 401 10
all 402
imp 403 10
* 2 400
+ 405 0
= 119 406
imp 407 10
all 408
imp 409 10
imp 410 10
imp 404 411
imp 412 10
* 398 40
s 414
= 32 415
imp 416 10
all 417
imp 418 10
* 2 415
+ 420 6
= 167 421
imp 422 10
all 423
imp 424 10
imp 425 10
imp 419 426
imp 427 10
= 2 261
imp 428 429
imp 413 430
imp 397 431
imp 324 432
imp 309 433
imp 294 434
imp 288 435
all 436
all 437
all 438
all 439
all 440
all 441
all 442
all 443
all 444
= 85 311
imp 446 10
all 447
imp 448 10
+ 316 83
= 119 450
imp 451 10
all 452
imp 453 10
imp 454 10
imp 449 455
imp 456 10
= 144 87
imp 458 10
all 459
imp 460 10
+ 92 82
= 0 462
imp 463 10
all 464
imp 465 10
imp 466 10
imp 461 467
imp 468 10
= 160 82
imp 470 10
all 471
imp 472 10
= 166 82
= 3 359
imp 475 10
all 476
imp 477 10
+ 364 0
= 161 479
imp 480 10
all 481
imp 482 10
imp 483 10
imp 478 484
imp 485 10
* 5 167
s 487
= 25 488
imp 489 10
all 490
imp 491 10
* 2 488
+ 493 14
= 161 494
imp 495 10
all 496
imp 497 10
imp 498 10
imp 492 499
imp 500 10
* 120 33
s 502
= 32 503
imp 504 10
all 505
imp 506 10
* 2 503
+ 508 6
= 40 509
imp 510 10
all 511
imp 512 10
imp 513 10
imp 507 514
imp 515 10
* 220 33
s 517
= 219 518
imp 519 10
all 520
imp 521 10
* 2 518
+ 523 217
= 40 524
imp 525 10
all 526
imp 527 10
imp 528 10
imp 522 529
imp 530 10
imp 516 531
imp 501 532
imp 486 533
imp 474 534
imp 473 535
all 536
all 537
all 538
all 539
all 540
* 84 14
s 542
= 32 543
imp 544 10
all 545
imp 546 10
* 2 543
+ 548 6
= 0 549
imp 550 10
all 551
imp 552 10
imp 553 10
imp 547 554
imp 555 10
imp 556 113
imp 541 557
imp 469 558
imp 457 559
all 560
all 561
all 562
all 563
all 564
s 84
+ 566 2
* 84 4
s 568
= 567 569
imp 570 10
all 571
imp 572 10
* 2 569
+ 574 84
= 119 575
imp 576 10
all 577
imp 578 10
imp 579 10
imp 573 580
imp 581 10
= 160 83
imp 583 10
all 584
imp 585 10
= 166 83
imp 587 534
imp 586 588
all 589
all 590
all 591
all 592
all 593
* 566 14
s 595
= 32 596
imp 597 10
all 598
imp 599 10
* 2 596
+ 601 6
= 0 602
imp 603 10
all 604
imp 605 10
imp 606 10
imp 600 607
imp 608 10
s 566
= 2 610
imp 609 611
imp 594 612
imp 469 613
imp 582 614
imp 457 615
all 616
all 617
all 618
all 619
all 620
= 121 26
imp 622 10
all 623
imp 624 10
* 120 122
s 626
= 3 627
imp 628 10
all 629
imp 630 10
* 2 627
+ 632 0
= 127 633
imp 634 10
all 635
imp 636 10
imp 637 10
imp 631 638
imp 639 10
* 5 122
s 641
= 25 642
imp 643 10
all 644
imp 645 10
* 2 642
+ 647 14
= 127 648
imp 649 10
all 650
imp 651 10
imp 652 10
imp 646 653
imp 654 10
imp 655 236
imp 640 656
imp 168 657
imp 165 658
all 659
all 660
all 661
all 662
all 663
= 263 518
imp 665 10
all 666
imp 667 10
+ 523 261
= 40 669
imp 670 10
all 671
imp 672 10
imp 673 10
imp 668 674
imp 675 10
imp 260 676
imp 664 677
imp 159 678
imp 516 679
imp 625 680
all 681
all 682
all 683
all 684
all 685
= 32 14
imp 687 10
all 688
imp 689 10
= 160 167
imp 691 10
all 692
imp 693 10
= 166 40
* 120 325
s 696
= 3 697
imp 698 10
all 699
imp 700 10
* 2 697
+ 702 0
= 122 703
imp 704 10
all 705
imp 706 10
imp 707 10
imp 701 708
imp 709 10
* 5 325
s 711
= 25 712
imp 713 10
all 714
imp 715 10
* 2 712
+ 717 14
= 122 718
imp 719 10
all 720
imp 721 10
imp 722 10
imp 716 723
imp 724 10
imp 725 532
imp 710 726
imp 695 727
imp 694 728
all 729
all 730
all 731
all 732
all 733
s 5
* 735 14
s 736
= 32 737
imp 738 10
all 739
imp 740 10
* 2 737
+ 742 6
= 0 743
imp 744 10
all 745
imp 746 10
imp 747 10
imp 741 748
imp 749 10
imp 750 10
imp 734 751
imp 752 10
imp 753 10
imp 469 754
imp 755 10
imp 756 10
all 757
imp 758 10
imp 759 10
all 760
imp 761 10
imp 762 10
all 763
imp 764 10
imp 690 765
all 766
+ 14 2
= 768 0
imp 769 10
all 770
imp 771 10
= 768 4
imp 773 10
all 774
imp 775 10
= 144 14
imp 777 10
all 778
imp 779 10
* 24 119
s 781
= 32 782
imp 783 10
all 784
imp 785 10
* 2 782
+ 787 6
= 26 788
imp 789 10
all 790
imp 791 10
imp 792 10
imp 786 793
imp 794 10
* 84 2
= 796 6
imp 797 10
all 798
imp 799 10
imp 795 800
imp 780 801
imp 776 802
imp 772 803
all 804
all 805
all 806
imp 767 807
imp 686 808
imp 100 809
all 810
all 811
all 812
= 83 83
= 14 82
= 6 82
imp 815 816
= 144 0
imp 818 10
all 819
imp 820 10
= 32 4
imp 822 10
all 823
imp 824 10
+ 216 2
= 826 4
imp 827 10
imp 825 828
imp 829 10
imp 830 10
all 831
imp 832 10
imp 821 833
imp 834 10
imp 817 835
imp 836 10
= 2 82
imp 815 838
* 0 6
+ 840 2
= 841 4
imp 842 10
imp 825 843
imp 844 10
imp 845 10
all 846
imp 847 10
imp 821 848
imp 849 10
imp 839 850
imp 851 10
= 6 2
imp 852 853
imp 837 854
all 855
all 856
all 857
all 858
* 0 2
= 860 14
imp 861 10
all 862
imp 863 10
= 841 14
imp 865 10
imp 825 866
imp 867 10
imp 868 10
all 869
imp 870 10
imp 821 871
imp 872 10
imp 839 873
imp 874 10
* 14 2
= 876 6
imp 875 877
imp 864 878
all 879
all 880
all 881
imp 882 10
imp 859 883
imp 884 10
imp 885 10
imp 814 886
imp 887 10
imp 888 10
imp 813 889
imp 890 10
imp 891 10
imp 621 892
imp 893 10
imp 894 10
imp 565 895
imp 896 10
imp 897 10
imp 445 898
imp 899 10
imp 900 10
imp 118 901
imp 902 10
imp 903 10
imp 81 904
imp 905 10"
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
s 51
+ 717 1
* 51 17
s 719
= 718 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 51
= 112 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
= 7 720
imp 734 89
all 735
imp 736 89
+ 725 5
= 112 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 737 743
imp 744 89
= 1 51
imp 745 746
imp 733 747
all 748
all 749
all 750
+ 563 1
v n12
= 752 753
imp 754 89
all 755
imp 756 89
v n13
* 563 758
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n14
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
* 51 112
s 775
= 216 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 0
= 127 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
+ 364 1
v n10
= 790 791
imp 792 89
all 793
imp 794 89
+ 127 112
v n9
= 796 797
v n18
* 563 799
s 800
= 665 801
imp 802 89
all 803
imp 804 89
v n19
* 1 801
+ 807 112
= 806 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 805 813
imp 814 89
* 561 799
s 816
= 169 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 17
= 806 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 563 690
s 831
= 7 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 5
= 797 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
+ 5 348
s 846
+ 847 1
s 563
* 849 690
s 850
= 848 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 846
= 797 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 845 864
imp 830 865
imp 815 866
imp 798 867
imp 795 868
all 869
all 870
all 871
all 872
all 873
* 849 112
s 875
= 169 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 17
= 127 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
+ 5 17
s 890
+ 891 1
* 849 758
s 893
= 892 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 890
= 765 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 889 907
imp 874 908
imp 789 909
imp 774 910
imp 757 911
all 912
all 913
all 914
all 915
all 916
s 512
+ 918 1
= 919 519
imp 920 89
all 921
imp 922 89
* 918 690
s 924
= 169 925
imp 926 89
all 927
imp 928 89
* 1 925
+ 930 17
= 797 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 929 936
imp 937 89
* 51 127
s 939
= 216 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 0
= 364 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
v n11
= 790 954
imp 955 89
all 956
imp 957 89
= 796 791
= 665 760
imp 960 89
all 961
imp 962 89
+ 766 112
= 765 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 963 969
imp 970 89
* 561 758
s 972
= 169 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 17
= 765 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
* 563 797
s 987
= 7 988
imp 989 89
all 990
imp 991 89
* 1 988
+ 993 5
= 791 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 992 999
imp 1000 89
* 849 797
s 1002
= 848 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 846
= 791 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1001 1016
imp 986 1017
imp 971 1018
imp 959 1019
imp 958 1020
all 1021
all 1022
all 1023
all 1024
all 1025
s 918
* 1027 127
s 1028
= 665 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 112
= 364 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
* 1027 690
s 1043
= 7 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 5
= 797 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
= 1 890
imp 1057 1058
imp 1042 1059
imp 1026 1060
imp 953 1061
imp 938 1062
imp 923 1063
imp 917 1064
all 1065
all 1066
all 1067
all 1068
all 1069
all 1070
all 1071
all 1072
all 1073
= 718 940
imp 1075 89
all 1076
imp 1077 89
+ 945 51
= 364 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
= 216 720
imp 1087 89
all 1088
imp 1089 89
+ 725 0
= 112 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
= 790 0
imp 1099 89
all 1100
imp 1101 89
= 796 0
= 665 988
imp 1104 89
all 1105
imp 1106 89
+ 993 112
= 791 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1107 1113
imp 1114 89
* 561 797
s 1116
= 169 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 17
= 791 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
* 563 519
s 1131
= 7 1132
imp 1133 89
all 1134
imp 1135 89
* 1 1132
+ 1137 5
= 690 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1136 1143
imp 1144 89
* 849 519
s 1146
= 848 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 846
= 690 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
imp 1145 1160
imp 1130 1161
imp 1115 1162
imp 1103 1163
imp 1102 1164
all 1165
all 1166
all 1167
all 1168
all 1169
* 717 17
s 1171
= 7 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 5
= 112 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 746
imp 1170 1186
imp 1098 1187
imp 1086 1188
all 1189
all 1190
all 1191
all 1192
all 1193
s 717
+ 1195 1
* 717 127
s 1197
= 1196 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 717
= 364 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
= 790 51
imp 1212 89
all 1213
imp 1214 89
= 796 51
imp 1216 1163
imp 1215 1217
all 1218
all 1219
all 1220
all 1221
all 1222
* 1195 17
s 1224
= 7 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 5
= 112 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
s 1195
= 1 1239
imp 1238 1240
imp 1223 1241
imp 1098 1242
imp 1211 1243
imp 1086 1244
all 1245
all 1246
all 1247
all 1248
all 1249
= 238 5
imp 1251 89
all 1252
imp 1253 89
= 238 18
imp 1255 89
all 1256
imp 1257 89
imp 1254 1258
imp 242 1259
all 1260
all 1261
all 1262
= 25 364
imp 1264 89
all 1265
imp 1266 89
* 717 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 528 1272
imp 225 1273
imp 1267 1274
all 1275
all 1276
* 51 5
s 1278
= 216 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 0
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
= 790 690
imp 1293 89
all 1294
imp 1295 89
= 796 519
* 563 512
s 1298
= 7 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 5
= 519 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
* 849 512
s 1313
= 848 1314
imp 1315 89
all 1316
imp 1317 89
* 1 1314
+ 1319 846
= 519 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1318 1325
imp 1326 89
imp 1312 1327
imp 1130 1328
imp 1115 1329
imp 1297 1330
imp 1296 1331
all 1332
all 1333
all 1334
all 1335
all 1336
= 8 561
imp 1338 89
all 1339
imp 1340 89
imp 325 1272
all 1342
imp 1341 1343
all 1344
imp 1337 1345
imp 1292 1346
imp 1277 1347
imp 493 1348
all 1349
all 1350
all 1351
all 1352
all 1353
= 752 512
imp 1355 89
all 1356
imp 1357 89
* 563 753
s 1359
= 665 1360
imp 1361 89
all 1362
imp 1363 89
* 1 1360
+ 1365 112
= 758 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
* 561 753
s 1374
= 169 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 17
= 758 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 865
imp 1373 1389
imp 798 1390
imp 795 1391
all 1392
all 1393
all 1394
all 1395
all 1396
= 892 1147
imp 1398 89
all 1399
imp 1400 89
+ 1152 890
= 690 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 889 1409
imp 1397 1410
imp 789 1411
imp 1145 1412
imp 1358 1413
all 1414
all 1415
all 1416
all 1417
all 1418
= 790 797
imp 1420 89
all 1421
imp 1422 89
= 796 690
* 563 954
s 1425
= 665 1426
imp 1427 89
all 1428
imp 1429 89
* 1 1426
+ 1431 112
= 753 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
* 561 954
s 1440
= 169 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 17
= 753 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 1161
imp 1439 1455
imp 1424 1456
imp 1423 1457
all 1458
all 1459
all 1460
all 1461
all 1462
s 561
* 1464 17
s 1465
= 7 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 5
= 112 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1479 89
imp 1463 1480
imp 1481 89
imp 1482 89
imp 1098 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 379 1494
all 1495
= 25 127
imp 1497 89
all 1498
imp 1499 89
= 7 381
imp 1501 89
all 1502
imp 1503 89
* 1 381
+ 1505 5
= 512 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 1272
imp 225 1514
imp 1500 1515
imp 375 1516
all 1517
all 1518
all 1519
imp 1496 1520
imp 1419 1521
imp 733 1522
all 1523
all 1524
all 1525
= 51 51
= 665 364
imp 1528 89
all 1529
imp 1530 89
* 127 112
+ 1532 17
= 1533 364
imp 1534 89
imp 1531 1535
imp 1536 89
= 7 364
imp 1538 89
all 1539
imp 1540 89
* 127 5
+ 1542 1
= 1543 364
imp 1544 89
imp 1541 1545
imp 1546 89
= 112 5
= 17 1
imp 1549 89
imp 1548 1550
imp 1551 89
imp 1547 1552
imp 1537 1553
all 1554
all 1555
all 1556
all 1557
all 1558
all 1559
= 17 0
= 5 0
imp 1561 1562
= 7 127
imp 1564 89
all 1565
imp 1566 89
+ 348 1
= 1568 127
imp 1569 89
imp 1567 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 493 1575
imp 1576 89
imp 1563 1577
imp 1578 89
imp 1561 191
+ 148 1
= 1581 127
imp 1582 89
imp 1567 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 493 1588
imp 1589 89
imp 1580 1590
imp 1591 89
imp 1592 104
imp 1579 1593
all 1594
all 1595
all 1596
all 1597
+ 69 1
= 1599 112
imp 1600 89
imp 423 1601
imp 1602 89
imp 1603 1579
all 1604
all 1605
all 1606
all 1607
= 1581 17
imp 1609 89
imp 1567 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 493 1615
imp 1616 89
imp 1580 1617
imp 1618 89
= 70 5
imp 1619 1620
imp 242 1621
all 1622
all 1623
all 1624
imp 1625 89
imp 1598 1626
imp 1627 89
imp 1628 89
imp 1527 1629
imp 1630 89
imp 1631 89
imp 1526 1632
imp 1633 89
imp 1634 89
imp 1250 1635
imp 1636 89
imp 1637 89
imp 1194 1638
imp 1639 89
imp 1640 89
imp 1074 1641
imp 1642 89
imp 1643 89
imp 751 1644
imp 1645 89
hyp
mp 716 1647 1647
mp 751 1647 1647
mp 1074 1647 1647
mp 1194 1647 1647
mp 1250 1647 1647
mp 1526 1647 1647
mp 1527 1647 1647
mp 1598 1647 1647
mp 1625 1655 1647
intro 1656
mp 1628 1654 1657
intro 1658
mp 1631 1653 1659
intro 1660
mp 1634 1652 1661
intro 1662
mp 1637 1651 1663
intro 1664
mp 1640 1650 1665
intro 1666
mp 1643 1649 1667
intro 1668
mp 1646 1648 1669
intro 1670
intro 1671
= 148 17
= 112 0
imp 1674 89
= 146 1
* 127 1
= 146 1677
imp 1674 191
= 1543 112
imp 1680 89
imp 1541 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 359 1686
imp 1687 89
imp 1679 1688
imp 1689 89
imp 1674 1562
= 147 112
imp 1692 89
imp 1541 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 359 1698
imp 1699 89
imp 1691 1700
imp 1701 89
= 127 0
imp 1703 1561
= 216 364
imp 1705 89
all 1706
imp 1707 89
= 7 512
imp 1709 89
all 1710
imp 1711 89
* 364 112
+ 1713 1
= 1714 127
imp 1715 89
imp 1712 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1708 1721
imp 1722 89
imp 1704 1723
imp 1724 89
imp 1703 191
* 364 5
+ 1727 1
= 1728 127
imp 1729 89
imp 1712 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1708 1735
imp 1736 89
imp 1726 1737
imp 1738 89
imp 1739 1549
imp 1725 1740
= 364 0
imp 1742 1562
= 216 512
imp 1744 89
all 1745
imp 1746 89
= 7 519
imp 1748 89
all 1749
imp 1750 89
* 512 17
+ 1752 1
= 1753 364
imp 1754 89
imp 1751 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1747 1760
imp 1761 89
imp 1743 1762
imp 1763 89
imp 1742 191
* 512 5
+ 1766 1
= 1767 364
imp 1768 89
imp 1751 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1747 1774
imp 1775 89
imp 1765 1776
imp 1777 89
imp 1778 104
imp 1764 1779
all 1780
= 1568 512
imp 1782 89
imp 1567 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 493 1788
imp 1789 89
imp 1563 1790
imp 1791 89
= 1581 512
imp 1793 89
imp 1567 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 493 1799
imp 1800 89
imp 1580 1801
imp 1802 89
imp 1803 104
imp 1792 1804
all 1805
all 1806
spec 1597 17 1647
spec 1807 112 1808
spec 1781 5 1809
spec 1741 1 1810
mp 1702 1811 1647
+ 238 0
= 1813 17
imp 1814 89
imp 359 1815
imp 1816 89
imp 1703 1562
* 364 17
+ 1819 1
= 1820 127
imp 1821 89
imp 1712 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1708 1827
imp 1828 89
imp 1818 1829
imp 1830 89
imp 1683 1831
imp 1732 1764
all 1833
= 1599 364
imp 1835 89
imp 423 1836
imp 1837 89
imp 1838 1792
all 1839
all 1840
spec 1607 17 1647
spec 1841 112 1842
spec 1834 1 1843
spec 1832 0 1844
= 0 112
imp 1846 89
= 2 127
imp 1848 89
all 1849
imp 1850 89
= 0 1
imp 1852 89
imp 1853 229
imp 97 1854
spec 210 0 1647
spec 1855 112 1856
spec 97 112 1647
mp 1851 1857 1858
refl 0
law 1860
subst 191 0 112 1647 1861
mp 1674 1647 1862
intro 1863
mp 1847 1859 1864
mp 359 1647 1865
+ 1542 0
= 1867 1
* 1 112
= 1 1542
* 1 127
= 1677 1871
spec 66 112 1647
spec 1872 1 1873
refl 238
law 1875
subst 1870 238 1869 1874 1876
+ 1869 0
add0 1869
law 1879
+ 1 0
= 1867 1881
refl 1813
law 1883
subst 1882 238 1869 1874 1884
subst 1868 1878 1869 1880 1885
subst 1868 1869 238 1877 1886
subst 1868 238 17 1647 1887
mp 1814 1866 1888
intro 1889
mp 1817 1845 1890
mp 1690 1812 1891
refl 148
law 1893
subst 1678 5 1 1892 1894
subst 1676 238 17 1647 1895
mp 1673 1647 1896
intro 1897
* 0 5
* 0 17
= 1900 1
= 1899 1
= 1899 64
= 1 127
refl 112
law 1905
subst 1904 112 0 1647 1906
refl 48
law 1908
subst 1903 0 112 1907 1909
subst 1902 238 17 1647 1910
= 1 1899
spec 49 1 1647
subst 1912 48 0 1913 1909
spec 49 5 1647
subst 1901 0 48 1914 1915
subst 1901 48 17 1911 1916
* 1 17
= 146 1918
subst 1919 112 0 1647 1894
subst 1676 1899 17 1917 1920
mp 1673 1647 1921
intro 1922
mp 1675 1898 1923
intro 1924
dne 1925
mp 1673 1647 1926
intro 1927
gen 1928
mp 241 1647 1929
intro 1930
dne 1931
intro 1932
intro 1933
gen 1934
gen 1935
gen 1936
mp 1625 1672 1937
intro 1938
= 0 17
imp 229 1853
spec 189 0 1647
spec 1941 17 1942
= 216 168
imp 1944 89
all 1945
imp 1946 89
imp 186 229
imp 1947 1948
imp 108 229
imp 225 1950
all 1951
spec 125 51 1647
spec 1952 193 1953
spec 1949 17 1954
imp 97 220
spec 175 0 1647
spec 1956 1 1957
spec 97 1 1647
mp 97 1958 1959
mp 220 1955 1960
mp 423 1647 1647
intro 1962
intro 1963
mp 1602 1647 1964
intro 1965
dne 1966
mp 423 1961 1967
mp 493 1943 1968
= 1 112
refl 17
law 1971
subst 1970 17 0 1647 1972
mp 1940 1969 1973
intro 1974
dne 1975
intro 1976
mp 1563 1647 1977
spec 1573 1 1647
mp 1603 1979 1647
intro 1980
intro 1981
mp 1576 1978 1982
intro 1983
intro 1984
gen 1985
gen 1986
gen 1987
gen 1988
mp 1608 1939 1989
intro 1990
imp 1561 89
mp 1576 1647 1647
intro 1993
intro 1994
mp 1578 1647 1995
intro 1996
dne 1997
imp 1940 89
= 2 112
imp 2000 89
all 2001
imp 2002 89
spec 1855 17 1856
spec 97 17 1647
mp 2003 2004 2005
subst 191 0 17 1647 1861
mp 1561 1647 2007
intro 2008
mp 1999 2006 2009
mp 493 1998 2010
= 147 364
imp 2012 89
imp 1541 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 359 2018
imp 2019 89
imp 1691 2020
mp 2019 1647 1647
intro 2022
intro 2023
mp 2021 1647 2024
intro 2025
dne 2026
mp 359 2027 1865
= 112 17
imp 2029 187
+ 1532 5
= 2031 364
imp 2032 89
imp 511 2033
imp 2034 89
= 665 512
imp 2036 89
all 2037
imp 2038 89
* 364 127
+ 2040 17
= 2041 512
imp 2042 89
imp 2039 2043
imp 2044 89
= 1714 512
imp 2046 89
imp 1712 2047
imp 2048 89
= 127 112
imp 2050 1550
imp 2051 89
imp 2049 2052
imp 2045 2053
= 562 519
imp 2055 89
all 2056
imp 2057 89
* 512 364
+ 2059 112
= 2060 519
imp 2061 89
imp 2058 2062
imp 2063 89
= 1767 519
imp 2065 89
imp 1751 2066
imp 2067 89
= 364 5
= 112 1
imp 2070 89
imp 2069 2071
imp 2072 89
imp 2068 2073
imp 2064 2074
all 2075
= 665 690
imp 2077 89
all 2078
imp 2079 89
* 519 512
+ 2081 17
= 2082 690
imp 2083 89
imp 2080 2084
imp 2085 89
= 7 690
imp 2087 89
all 2088
imp 2089 89
* 519 5
+ 2091 1
= 2092 690
imp 2093 89
imp 2090 2094
imp 2095 89
= 512 5
imp 2097 1550
imp 2098 89
imp 2096 2099
imp 2086 2100
all 2101
all 2102
= 665 797
imp 2104 89
all 2105
imp 2106 89
* 690 112
+ 2108 17
= 2109 797
imp 2110 89
imp 2107 2111
imp 2112 89
= 7 797
imp 2114 89
all 2115
imp 2116 89
* 690 5
+ 2118 1
= 2119 797
imp 2120 89
imp 2117 2121
imp 2122 89
imp 2123 1552
imp 2113 2124
all 2125
all 2126
all 2127
= 1533 791
imp 2129 89
imp 1531 2130
imp 2131 89
= 1543 791
imp 2133 89
imp 1541 2134
imp 2135 89
imp 2136 1552
imp 2132 2137
all 2138
all 2139
all 2140
all 2141
spec 1559 364 1647
spec 2142 127 2143
spec 2128 112 2144
spec 2103 5 2145
spec 2076 17 2146
spec 2054 1 2147
mp 2035 2148 1647
mp 2015 2149 1647
mp 2029 1647 1647
intro 2151
intro 2152
mp 2030 2150 2153
intro 2154
dne 2155
intro 2156
mp 2012 1647 1647
intro 2158
intro 2159
mp 2014 1647 2160
intro 2161
dne 2162
mp 2012 2157 2163
intro 2164
mp 1541 1647 1647
intro 2166
intro 2167
mp 2014 1647 2168
intro 2169
dne 2170
mp 1541 2165 2171
intro 2172
mp 2015 2173 1647
mp 2029 1647 2174
intro 2175
gen 2176
mp 2017 2028 2177
intro 2178
dne 2179
intro 2180
mp 1569 1647 1647
intro 2182
intro 2183
mp 1571 1647 2184
intro 2185
dne 2186
mp 1569 2181 2187
intro 2188
mp 1567 1647 1647
intro 2190
intro 2191
mp 1571 1647 2192
intro 2193
dne 2194
mp 1567 2189 2195
intro 2196
mp 1572 2197 1647
mp 37 1647 2198
intro 2199
gen 2200
mp 1574 2011 2201
intro 2202
dne 2203
mp 104 1647 2204
intro 2205
= 1 5
mp 1580 1647 1647
intro 2208
intro 2209
mp 1591 1647 2210
intro 2211
dne 2212
mp 1561 2213 1647
refl 1
law 2215
subst 2207 1 0 2214 2216
mp 1563 1647 1647
intro 2218
intro 2219
mp 1578 1647 2220
intro 2221
dne 2222
mp 1561 2223 1647
subst 1549 0 1 2217 2224
mp 104 1647 2225
intro 2226
mp 1992 2206 2227
intro 2228
dne 2229
intro 2230
intro 2231
gen 2232
gen 2233
gen 2234
gen 2235
mp 1598 1991 2236
intro 2237
= 364 193
imp 2239 89
all 2240
spec 337 127 1647
= 216 283
imp 2243 89
all 2244
imp 2245 89
= 216 561
imp 2247 89
all 2248
imp 2249 89
= 562 5
imp 2251 89
all 2252
imp 2253 89
imp 2254 229
imp 2250 2255
spec 1952 168 1953
spec 2256 127 2257
spec 1956 17 1957
mp 2003 2259 2005
mp 2246 2258 2260
mp 1531 1647 1647
intro 2262
intro 2263
mp 1536 1647 2264
intro 2265
dne 2266
mp 1531 2261 2267
mp 1708 2242 2268
= 127 17
imp 1548 89
imp 2270 2271
imp 2272 89
= 562 6
imp 2274 89
all 2275
imp 2276 89
* 193 127
+ 2278 112
= 2279 512
imp 2280 89
imp 2277 2281
imp 2282 89
* 193 17
+ 2284 5
= 2285 512
imp 2286 89
imp 173 2287
imp 2288 89
= 113 364
imp 2290 89
all 2291
imp 2292 89
= 790 112
imp 2294 89
all 2295
imp 2296 89
+ 512 1
= 2298 5
imp 2299 89
all 2300
imp 2301 89
= 8 512
imp 2303 89
all 2304
imp 2305 89
= 364 1
imp 2306 2307
imp 2302 2308
spec 214 127 1647
spec 2309 17 2310
= 665 168
imp 2312 89
all 2313
imp 2314 89
* 6 112
+ 2316 17
= 2317 519
+ 58 127
= 2319 519
imp 2320 363
imp 2318 2321
imp 2315 2322
= 562 283
imp 2324 89
all 2325
imp 2326 89
* 168 5
+ 2328 112
= 2329 690
* 168 1
+ 2331 364
= 2332 690
imp 2333 204
imp 2330 2334
imp 2327 2335
all 2336
= 752 561
imp 2338 89
all 2339
imp 2340 89
* 283 5
+ 2342 127
= 2343 797
= 587 797
imp 2345 204
imp 2344 2346
imp 2341 2347
all 2348
all 2349
= 569 791
= 572 791
imp 2352 204
imp 2351 2353
imp 567 2354
all 2355
all 2356
all 2357
= 569 954
= 572 954
imp 2360 204
imp 2359 2361
imp 567 2362
all 2363
all 2364
all 2365
all 2366
spec 581 512 1647
spec 2367 1 2368
spec 2358 5 2369
spec 2350 112 2370
spec 2337 17 2371
spec 2323 127 2372
mp 173 2373 1647
mp 2286 2374 1647
mp 2280 2375 1647
mp 2297 2311 2376
= 752 168
imp 2378 89
all 2379
imp 2380 89
* 6 364
+ 2382 127
= 2383 519
+ 58 17
= 2385 519
imp 2386 2306
imp 2384 2387
imp 2381 2388
= 919 283
imp 2390 89
all 2391
imp 2392 89
+ 2328 364
= 2394 690
+ 2331 112
= 2396 690
imp 2397 204
imp 2395 2398
imp 2393 2399
all 2400
s 519
+ 2402 1
= 2403 561
imp 2404 89
all 2405
imp 2406 89
+ 2342 512
= 2408 797
imp 2409 2346
imp 2407 2410
all 2411
all 2412
spec 2358 112 2369
spec 2413 5 2414
spec 2401 127 2415
spec 2389 17 2416
mp 2277 2417 1647
mp 2280 2418 1647
mp 2286 2419 1647
mp 2293 2377 2420
mp 2270 1647 2421
+ 2278 5
= 2279 2423
+ 1 127
= 2425 42
imp 2426 2270
+ 1 364
= 2428 13
imp 2429 2069
all 2430
spec 46 112 1647
spec 2431 5 2432
spec 2427 2278 2433
= 2383 1
= 519 1
= 2317 2385
= 1 364
refl 127
law 2439
subst 2438 127 17 2421 2440
refl 2285
law 2442
subst 2437 17 127 2441 2443
= 1 2317
subst 2445 2285 512 1647 2443
subst 2436 2285 2423 2444 2446
subst 2435 512 2423 2447 1647
mp 2424 2434 2448
mp 1548 2422 2449
intro 2450
intro 2451
mp 2286 1647 1647
intro 2453
intro 2454
mp 2288 1647 2455
intro 2456
dne 2457
mp 2286 2452 2458
intro 2459
mp 173 1647 1647
intro 2461
intro 2462
mp 2288 1647 2463
intro 2464
dne 2465
mp 173 2460 2466
intro 2467
= 665 5
imp 2469 89
all 2470
imp 2471 89
+ 1869 17
= 2473 519
imp 2474 89
imp 2472 2475
imp 2476 89
subst 2477 364 193 1647 1647
mp 2289 2468 2478
intro 2479
mp 2280 1647 1647
intro 2481
intro 2482
mp 2282 1647 2483
intro 2484
dne 2485
mp 2280 2480 2486
intro 2487
mp 2277 1647 1647
intro 2489
intro 2490
mp 2282 1647 2491
intro 2492
dne 2493
mp 2277 2488 2494
intro 2495
= 752 5
imp 2497 89
all 2498
imp 2499 89
* 1 364
+ 2501 127
= 2502 519
imp 2503 89
imp 2500 2504
imp 2505 89
subst 2506 364 193 1647 1647
mp 2283 2496 2507
mp 2273 1647 2508
intro 2509
gen 2510
mp 2241 2269 2511
intro 2512
dne 2513
intro 2514
intro 2515
gen 2516
gen 2517
gen 2518
gen 2519
gen 2520
gen 2521
mp 1560 2238 2522
intro 2523
refl 51
law 2525
mp 1527 2524 2526
intro 2527
= 25 283
imp 2529 89
all 2530
imp 2531 89
imp 2532 1516
all 2533
all 2534
imp 1519 2535
all 2536
= 25 0
imp 2538 89
all 2539
imp 2540 89
= 364 643
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 641 2546
imp 2547 89
imp 2548 1272
imp 225 2549
imp 375 2550
imp 2541 2551
all 2552
all 2553
ind 1519
= 216 0
imp 2556 89
all 2557
imp 2558 89
spec 181 0 1647
imp 121 229
imp 493 2561
spec 1952 5 1953
spec 2562 0 2563
mp 225 2564 1647
mp 2541 2565 1647
mp 2559 2560 2566
intro 2567
dne 2568
intro 2569
intro 2570
intro 2571
intro 2572
gen 2573
gen 2574
mp 2554 2555 2575
= 5 168
imp 2577 89
= 113 127
imp 2579 89
all 2580
imp 2581 89
* 283 512
s 2583
= 7 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 5
= 519 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
imp 2597 1272
imp 493 2598
imp 2293 2599
imp 2582 2600
= 25 512
imp 2602 89
all 2603
imp 2604 89
imp 699 1272
imp 225 2606
imp 2605 2607
imp 1267 2608
all 2609
spec 2610 5 1647
spec 2601 1 2611
= 665 6
imp 2613 89
all 2614
imp 2615 89
imp 2616 121
spec 252 5 1647
spec 2617 17 2618
imp 1550 2472
imp 121 2620
spec 210 5 1647
spec 2621 168 2622
mp 2532 2623 1647
mp 2578 2624 1647
mp 586 2619 2625
mp 375 2612 2626
mp 1500 2627 1647
mp 225 2628 1647
mp 1513 2629 1647
mp 1272 1647 2630
intro 2631
imp 986 1161
imp 971 2633
imp 959 2634
imp 958 2635
all 2636
all 2637
all 2638
all 2639
all 2640
* 1027 17
s 2642
= 7 2643
imp 2644 89
all 2645
imp 2646 89
* 1 2643
+ 2648 5
= 112 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2647 2654
imp 2655 89
imp 2656 89
imp 2641 2657
imp 2658 89
imp 2659 89
imp 1098 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
= 665 127
imp 2671 89
all 2672
imp 2673 89
* 563 765
s 2675
= 665 2676
imp 2677 89
all 2678
imp 2679 89
v n15
* 1 2676
+ 2682 112
= 2681 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2680 2688
imp 2689 89
* 561 765
s 2691
= 169 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 17
= 2681 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 1161
imp 2690 2706
imp 1424 2707
imp 1423 2708
all 2709
all 2710
all 2711
all 2712
all 2713
imp 2714 1480
imp 2715 89
imp 2716 89
imp 1098 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 1541 2728
spec 2729 17 1647
= 8 364
imp 2731 89
all 2732
imp 2733 89
subst 2734 5 168 1647 1647
mp 2674 2730 2735
= 1268 17
imp 2737 89
all 2738
imp 2739 89
= 1268 112
imp 2741 89
all 2742
imp 2743 89
= 1268 127
imp 2745 89
all 2746
imp 2747 89
* 2402 797
s 2749
= 7 2750
imp 2751 89
all 2752
imp 2753 89
* 1 2750
+ 2755 5
= 791 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2754 2761
imp 2762 89
imp 2763 89
all 2764
* 168 791
s 2766
= 7 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 5
= 954 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
= 753 318
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 307 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
all 2793
spec 335 690 1647
spec 2794 519 2795
spec 2783 364 2796
= 1268 364
imp 2798 89
all 2799
imp 2800 89
s 2402
* 2802 797
s 2803
= 892 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 890
= 791 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
= 752 2804
imp 2818 89
all 2819
imp 2820 89
+ 2809 364
= 791 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
s 690
s 2830
* 2831 791
s 2832
= 919 2833
imp 2834 89
all 2835
imp 2836 89
* 1 2833
+ 2838 512
= 954 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2837 2844
imp 2845 89
= 7 2833
imp 2847 89
all 2848
imp 2849 89
+ 2838 5
= 954 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2850 2856
imp 2857 89
imp 2858 2307
imp 2846 2859
s 797
s 2861
* 2862 954
s 2863
= 169 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 17
= 753 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
= 7 2864
imp 2878 89
all 2879
imp 2880 89
+ 2869 5
= 753 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2881 2887
imp 2888 89
imp 2889 104
imp 2877 2890
all 2891
* 283 753
s 2893
= 169 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 17
= 758 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
= 7 2894
imp 2908 89
all 2909
imp 2910 89
+ 2899 5
= 758 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 104
imp 2907 2920
all 2921
all 2922
= 765 462
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 460 2928
imp 2929 89
= 765 617
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 616 2935
imp 2936 89
imp 2937 104
imp 2930 2938
all 2939
all 2940
all 2941
spec 630 797 1647
spec 2942 690 2943
spec 2923 918 2944
spec 2892 127 2945
spec 2860 13 2946
* 6 791
s 2948
= 919 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 512
= 954 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
subst 2962 364 918 1647 1647
mp 2829 2947 2963
* 2802 112
s 2965
= 169 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 17
= 127 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
= 790 753
imp 2980 89
all 2981
imp 2982 89
= 796 954
imp 2705 865
imp 2690 2985
imp 2984 2986
imp 2983 2987
all 2988
all 2989
all 2990
all 2991
all 2992
= 2403 690
imp 2994 89
all 2995
imp 2996 89
+ 2830 1
= 2998 797
imp 2999 89
all 3000
imp 3001 89
* 2830 791
s 3003
= 7 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 5
= 954 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
= 790 758
imp 3018 89
all 3019
imp 3020 89
= 796 753
* 563 2681
s 3023
= 665 3024
imp 3025 89
all 3026
imp 3027 89
v n16
* 1 3024
+ 3030 112
= 3029 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3028 3036
imp 3037 89
* 561 2681
s 3039
= 169 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 17
= 3029 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
imp 3053 1017
imp 3038 3054
imp 3022 3055
imp 3021 3056
all 3057
all 3058
all 3059
all 3060
all 3061
* 2831 127
s 3063
= 665 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 112
= 364 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
+ 5 112
s 3078
+ 3079 1
= 3080 2833
imp 3081 89
all 3082
imp 3083 89
+ 2838 3078
= 954 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3077 3092
imp 3062 3093
imp 953 3094
imp 3017 3095
imp 3002 3096
+ 2861 1
= 3098 791
imp 3099 89
all 3100
imp 3101 89
* 2861 954
s 3103
= 7 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 5
= 753 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
* 51 364
s 3118
= 216 3119
imp 3120 89
all 3121
imp 3122 89
* 1 3119
+ 3124 0
= 512 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3123 3130
imp 3131 89
= 790 765
imp 3133 89
all 3134
imp 3135 89
= 796 758
* 563 3029
s 3138
= 665 3139
imp 3140 89
all 3141
imp 3142 89
v n17
* 1 3139
+ 3145 112
= 3144 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3143 3151
imp 3152 89
* 561 3029
s 3154
= 169 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 17
= 3144 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
* 563 791
s 3169
= 7 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 5
= 954 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
* 849 791
s 3184
= 848 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 846
= 954 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3183 3198
imp 3168 3199
imp 3153 3200
imp 3137 3201
imp 3136 3202
all 3203
all 3204
all 3205
all 3206
all 3207
* 2862 364
s 3209
= 169 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 17
= 512 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
= 892 2864
imp 3224 89
all 3225
imp 3226 89
+ 2869 890
= 753 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3223 3235
imp 3208 3236
imp 3132 3237
imp 3117 3238
imp 3102 3239
all 3240
s 791
+ 3242 1
= 3243 954
imp 3244 89
all 3245
imp 3246 89
* 3242 753
s 3248
= 7 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 5
= 758 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
= 519 782
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 780 3267
imp 3268 89
= 790 2681
imp 3270 89
all 3271
imp 3272 89
= 796 765
* 563 3144
s 3275
= 665 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 112
= 799 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
* 561 3144
s 3290
= 169 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 17
= 799 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 753 838
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 836 3309
imp 3310 89
= 753 857
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 855 3316
imp 3317 89
imp 3311 3318
imp 3304 3319
imp 3289 3320
imp 3274 3321
imp 3273 3322
all 3323
all 3324
all 3325
all 3326
all 3327
s 3242
* 3329 112
s 3330
= 169 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 17
= 519 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
* 3329 753
s 3345
= 892 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 890
= 758 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3344 3359
imp 3328 3360
imp 3269 3361
imp 3262 3362
imp 3247 3363
all 3364
all 3365
s 954
+ 3367 1
= 3368 753
imp 3369 89
all 3370
imp 3371 89
* 3367 758
s 3373
= 7 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 5
= 765 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
= 790 3029
imp 3388 89
all 3389
imp 3390 89
= 796 2681
imp 3392 867
imp 3391 3393
all 3394
all 3395
all 3396
all 3397
all 3398
s 3367
* 3400 112
s 3401
= 169 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 17
= 127 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
* 3400 758
s 3416
= 892 3417
imp 3418 89
all 3419
imp 3420 89
* 1 3417
+ 3422 890
= 765 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3421 3428
imp 3429 89
imp 3415 3430
imp 3399 3431
imp 789 3432
imp 3387 3433
imp 3372 3434
all 3435
all 3436
all 3437
= 752 758
imp 3439 89
all 3440
imp 3441 89
= 7 2676
imp 3443 89
all 3444
imp 3445 89
+ 2682 5
= 2681 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3446 3452
imp 3453 89
* 563 806
s 3455
= 665 3456
imp 3457 89
all 3458
imp 3459 89
v n20
* 1 3456
+ 3462 112
= 3461 3463
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
imp 3460 3468
imp 3469 89
* 561 806
s 3471
= 169 3472
imp 3473 89
all 3474
imp 3475 89
* 1 3472
+ 3477 17
= 3461 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3476 3483
imp 3484 89
imp 3485 865
imp 3470 3486
imp 798 3487
imp 795 3488
all 3489
all 3490
all 3491
all 3492
all 3493
* 849 765
s 3495
= 892 3496
imp 3497 89
all 3498
imp 3499 89
* 1 3496
+ 3501 890
= 2681 3502
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 3500 3507
imp 3508 89
imp 889 3509
imp 3494 3510
imp 789 3511
imp 3454 3512
imp 3442 3513
all 3514
all 3515
all 3516
all 3517
spec 3518 512 1647
spec 3438 112 3519
spec 3366 17 3520
spec 3241 5 3521
spec 3097 1 3522
= 8 797
imp 3524 89
all 3525
imp 3526 89
subst 3527 364 918 1647 1647
mp 2997 3523 3528
mp 2763 3529 1647
mp 789 3530 1647
mp 2993 3531 1647
mp 2979 3532 1647
mp 2817 2964 3533
subst 2438 127 13 3534 2440
= 512 0
imp 3536 89
= 1268 890
imp 3538 89
all 3539
imp 3540 89
= 1268 18
imp 3542 89
all 3543
imp 3544 89
imp 1272 3545
imp 2740 3546
all 3547
spec 1262 717 1647
spec 3548 1 3549
spec 3547 5 3550
= 216 519
imp 3552 89
all 3553
imp 3554 89
+ 519 1
= 3556 690
imp 3557 89
all 3558
imp 3559 89
= 3556 519
imp 3561 89
all 3562
imp 3563 89
+ 690 1
= 3565 690
imp 3566 89
all 3567
imp 3568 89
= 3565 797
imp 3570 89
all 3571
imp 3572 89
= 216 690
imp 3574 89
all 3575
imp 3576 89
imp 3017 1272
imp 3577 3578
imp 3573 3579
imp 3569 3580
= 25 797
imp 3582 89
all 3583
imp 3584 89
= 25 791
imp 3586 89
all 3587
imp 3588 89
* 168 954
s 3590
= 7 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 5
= 753 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 1272
imp 225 3605
imp 3589 3606
imp 3585 3607
all 3608
spec 3609 512 1647
spec 3581 1 3610
spec 92 512 1647
mp 3564 3611 3612
= 3556 2402
imp 3614 89
all 3615
imp 3616 89
= 3565 2830
imp 3618 89
all 3619
imp 3620 89
= 2998 5
imp 3622 89
all 3623
imp 3624 89
= 3565 5
imp 3626 89
all 3627
imp 3628 89
imp 3625 3629
imp 3621 3630
+ 797 1
= 3632 17
imp 3633 89
all 3634
imp 3635 89
= 3632 5
imp 3637 89
all 3638
imp 3639 89
imp 108 3640
imp 3636 3641
all 3642
spec 125 512 1647
spec 3643 918 3644
spec 3631 519 3645
spec 102 512 1647
mp 3617 3646 3647
mp 2997 3648 3528
mp 3560 3613 3649
= 0 512
imp 3651 89
= 2 519
imp 3653 89
all 3654
imp 3655 89
spec 1855 512 1856
spec 97 512 1647
mp 3656 3657 3658
subst 191 0 512 1647 1861
mp 3536 1647 3660
intro 3661
mp 3652 3659 3662
mp 3555 3650 3663
mp 2763 3664 1647
mp 1272 3551 3665
= 7 3064
imp 3667 89
all 3668
imp 3669 89
+ 3069 5
= 364 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3670 3676
imp 3677 89
imp 3678 1272
= 2403 2402
imp 3680 89
all 3681
imp 3682 89
= 8 2830
imp 3684 89
all 3685
imp 3686 89
all 1514
imp 3687 3688
imp 3585 3606
all 3690
all 3691
* 168 753
s 3693
= 7 3694
imp 3695 89
all 3696
imp 3697 89
* 1 3694
+ 3699 5
= 758 3700
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
imp 3698 3705
imp 3706 89
imp 3707 1272
imp 225 3708
imp 3589 3709
all 3710
all 3711
= 364 1285
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 1283 3717
imp 3718 89
= 791 1305
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 1303 3724
imp 3725 89
= 791 1320
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 1318 3731
imp 3732 89
imp 3726 3733
imp 3053 3734
imp 3038 3735
imp 3022 3736
imp 3021 3737
all 3738
all 3739
all 3740
all 3741
all 3742
= 8 2861
imp 3744 89
all 3745
imp 3746 89
= 519 318
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 307 3752
imp 3753 89
imp 3754 1272
all 3755
imp 3747 3756
all 3757
imp 3743 3758
imp 3719 3759
imp 3712 3760
imp 3577 3761
= 216 797
imp 3763 89
all 3764
imp 3765 89
= 25 954
imp 3767 89
all 3768
imp 3769 89
* 168 758
s 3771
= 7 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 5
= 765 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
imp 3785 1272
imp 225 3786
imp 3770 3787
all 3788
all 3789
imp 3168 1328
imp 3153 3791
imp 3137 3792
imp 3136 3793
all 3794
all 3795
all 3796
all 3797
all 3798
= 8 3242
imp 3800 89
all 3801
imp 3802 89
imp 3803 1343
all 3804
imp 3799 3805
imp 1292 3806
imp 3790 3807
imp 3766 3808
all 3809
* 168 765
s 3811
= 7 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 5
= 2681 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 1272
imp 225 3826
imp 1267 3827
all 3828
all 3829
imp 3304 1328
imp 3289 3831
imp 1297 3832
imp 1296 3833
all 3834
all 3835
all 3836
all 3837
all 3838
imp 3839 1345
imp 1292 3840
imp 3830 3841
imp 493 3842
all 3843
all 3844
= 3029 521
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
imp 518 3850
imp 3851 89
imp 3852 1272
imp 225 3853
imp 1267 3854
all 3855
all 3856
= 806 1108
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 1107 3862
imp 3863 89
= 806 1123
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 1121 3869
imp 3870 89
imp 3871 1328
imp 3864 3872
imp 1297 3873
imp 1296 3874
all 3875
all 3876
all 3877
all 3878
all 3879
imp 3880 1345
imp 1292 3881
imp 3857 3882
imp 493 3883
all 3884
all 3885
all 3886
spec 1353 797 1647
spec 3887 690 3888
spec 3845 512 3889
spec 3810 112 3890
spec 3762 17 3891
mp 3555 3892 3663
= 113 791
imp 3894 89
all 3895
imp 3896 89
= 113 954
imp 3898 89
all 3899
imp 3900 89
imp 2919 1272
imp 493 3902
imp 3901 3903
imp 3897 3904
= 25 753
imp 3906 89
all 3907
imp 3908 89
imp 3909 3787
imp 3770 3910
all 3911
spec 3912 5 1647
spec 3905 1 3913
mp 3585 3914 1647
= 3632 791
imp 3916 89
all 3917
imp 3918 89
+ 791 1
= 3920 5
imp 3921 89
all 3922
imp 3923 89
imp 3924 121
imp 3897 3925
= 128 17
imp 3927 89
all 3928
imp 3929 89
imp 108 635
imp 3930 3931
all 3932
spec 125 5 1647
spec 3933 690 3934
spec 3926 797 3935
mp 3585 3936 1647
= 3632 2861
imp 3938 89
all 3939
imp 3940 89
= 3920 3242
imp 3942 89
all 3943
imp 3944 89
= 3243 5
imp 3946 89
all 3947
imp 3948 89
imp 3949 3924
imp 3945 3950
+ 954 1
= 3952 17
imp 3953 89
all 3954
imp 3955 89
= 3952 5
imp 3957 89
all 3958
imp 3959 89
imp 108 3960
imp 3956 3961
all 3962
spec 125 690 1647
spec 3963 2830 3964
spec 3951 797 3965
spec 102 690 1647
mp 3941 3966 3967
= 8 954
imp 3969 89
all 3970
imp 3971 89
subst 3972 519 2830 1647 1647
mp 3102 3968 3973
mp 3919 3937 3974
mp 3589 3915 3975
mp 225 3976 1647
mp 3604 3977 1647
intro 3978
intro 3979
intro 3980
gen 3981
gen 3982
mp 3692 3893 3983
mp 789 3984 1647
mp 2993 3985 1647
spec 3689 918 3986
spec 92 918 1647
mp 3683 3987 3988
spec 3679 5 3989
mp 2979 3990 1647
mp 2740 3666 3991
mp 3541 1647 3992
intro 3993
* 717 51
= 3995 13
spec 3539 51 1647
= 3995 42
* 51 797
s 3999
= 718 4000
imp 4001 89
all 4002
imp 4003 89
* 1 4000
+ 4005 51
= 791 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4004 4011
imp 4012 89
= 7 4000
imp 4014 89
all 4015
imp 4016 89
+ 4005 5
= 791 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
imp 4017 4023
imp 4024 89
* 51 791
s 4026
= 169 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 17
= 954 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
= 7 4027
imp 4041 89
all 4042
imp 4043 89
+ 4032 5
= 954 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 104
imp 4040 4053
* 51 954
s 4055
= 169 4056
imp 4057 89
all 4058
imp 4059 89
* 1 4056
+ 4061 17
= 753 4062
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
imp 4060 4067
imp 4068 89
= 7 4056
imp 4070 89
all 4071
imp 4072 89
+ 4061 5
= 753 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
imp 4073 4079
imp 4080 89
imp 4081 104
imp 4069 4082
all 4083
spec 2923 0 2944
spec 4084 1 4085
spec 4054 51 4086
= 169 2949
imp 4088 89
all 4089
imp 4090 89
+ 2954 17
= 954 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
subst 4099 512 0 1647 1647
mp 4025 4087 4100
mp 4013 4101 1647
subst 2207 1 51 4102 2216
= 3995 216
= 1 17
* 717 112
s 4106
= 169 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 17
= 127 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 1103 2986
imp 1102 4121
all 4122
all 4123
all 4124
all 4125
all 4126
= 718 4027
imp 4128 89
all 4129
imp 4130 89
+ 4032 51
= 954 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4131 4137
imp 4138 89
imp 1103 3055
imp 1102 4140
all 4141
all 4142
all 4143
all 4144
all 4145
= 7 1198
imp 4147 89
all 4148
imp 4149 89
+ 1203 5
= 364 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4150 4156
imp 4157 89
imp 4158 746
imp 4146 4159
imp 953 4160
imp 4139 4161
= 718 4056
imp 4163 89
all 4164
imp 4165 89
+ 4061 51
= 753 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4166 4172
imp 4173 89
= 512 1091
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 1090 4179
imp 4180 89
= 954 1138
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 1136 4186
imp 4187 89
= 954 1153
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 1151 4193
imp 4194 89
imp 4188 4195
imp 3168 4196
imp 3153 4197
imp 1103 4198
imp 1102 4199
all 4200
all 4201
all 4202
all 4203
all 4204
= 512 1178
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 1176 4210
imp 4211 89
imp 4212 746
imp 4205 4213
imp 4181 4214
imp 4174 4215
all 4216
* 51 753
s 4218
= 718 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 51
= 758 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 3304 1161
imp 3289 4233
imp 1103 4234
imp 1102 4235
all 4236
all 4237
all 4238
all 4239
all 4240
imp 4241 1186
imp 1098 4242
imp 4232 4243
all 4244
all 4245
= 765 1079
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 1078 4251
imp 4252 89
imp 3871 1161
imp 3864 4254
imp 1103 4255
imp 1102 4256
all 4257
all 4258
all 4259
all 4260
all 4261
imp 4262 1186
imp 1098 4263
imp 4253 4264
all 4265
all 4266
all 4267
spec 1193 797 1647
spec 4268 690 4269
spec 4246 112 4270
spec 4217 17 4271
spec 4162 5 4272
mp 4013 4273 1647
mp 789 4274 1647
= 790 512
imp 4276 89
all 4277
imp 4278 89
= 796 364
imp 4280 3055
imp 4279 4281
all 4282
all 4283
all 4284
all 4285
all 4286
subst 4287 512 0 1647 1647
mp 4127 4275 4288
s 6
* 4290 127
s 4291
= 665 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 112
= 364 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
subst 4305 512 0 1647 1647
mp 4120 4289 4306
refl 5
law 4308
subst 4105 5 51 4307 4309
= 3995 1
+ 51 51
* 4312 51
= 4313 1
* 51 51
+ 4315 4315
= 4316 1
+ 51 4315
= 4318 216
spec 56 51 1647
refl 4318
law 4321
subst 4319 4315 51 4320 4322
+ 1 4315
= 4316 4324
refl 4316
law 4326
subst 4325 4315 51 4320 4327
subst 4317 4318 4312 4323 4328
* 4312 1
+ 55 55
= 4330 4331
+ 51 5
* 4333 1
+ 55 59
= 4334 4335
all 4336
spec 80 51 1647
spec 4337 51 4338
spec 4332 51 4339
subst 4314 4316 4312 4329 4340
= 3995 52
= 1 4312
= 4312 1
+ 51 0
s 4345
= 4346 193
add0 51
law 4348
refl 4346
law 4350
subst 4347 4345 51 4349 4351
addS 51 0
law 4353
subst 4344 4346 717 4352 4354
refl 4312
law 4356
subst 4343 4312 717 4355 4357
refl 3995
law 4359
subst 4342 717 4312 4358 4360
subst 4311 4313 4312 4341 4361
subst 4104 51 5 4310 4362
subst 3998 51 1 4103 4363
mp 3996 3997 4364
intro 4365
mp 3541 1647 4366
intro 4367
mp 3537 3994 4368
intro 4369
dne 4370
subst 1272 13 127 3535 4371
mp 2801 1647 4372
intro 4373
gen 4374
mp 2765 2797 4375
intro 4376
dne 4377
intro 4378
mp 2656 1647 1647
intro 4380
intro 4381
mp 2658 1647 4382
intro 4383
dne 4384
mp 2656 4379 4385
intro 4386
mp 2641 1647 1647
intro 4388
intro 4389
mp 2658 1647 4390
intro 4391
dne 4392
mp 2641 4387 4393
intro 4394
mp 2659 1647 1647
intro 4396
intro 4397
mp 2661 1647 4398
intro 4399
dne 4400
mp 2659 4395 4401
intro 4402
mp 1098 1647 1647
intro 4404
intro 4405
mp 2661 1647 4406
intro 4407
dne 4408
mp 1098 4403 4409
intro 4410
mp 2662 4411 1647
mp 2748 1647 4412
intro 4413
gen 4414
mp 2664 1647 4415
intro 4416
dne 4417
mp 2744 1647 4418
intro 4419
gen 4420
mp 2667 1647 4421
intro 4422
dne 4423
mp 2740 1647 4424
intro 4425
gen 4426
mp 2670 2736 4427
intro 4428
dne 4429
mp 1272 1647 4430
intro 4431
mp 2578 2632 4432
intro 4433
dne 4434
intro 4435
intro 4436
intro 4437
intro 4438
gen 4439
gen 4440
intro 4441
gen 4442
mp 2537 2576 4443
intro 4444
intro 4445
intro 4446
gen 4447
gen 4448
gen 4449
mp 1526 2528 4450
intro 4451
= 7 561
imp 4453 89
all 4454
imp 4455 89
s 168
* 4457 112
s 4458
= 7 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 5
= 127 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4472 1272
all 4473
imp 4456 4474
imp 1344 4475
all 4476
= 2 283
imp 4478 89
all 4479
imp 4480 89
imp 745 1272
all 4482
imp 4481 4483
ind 1344
= 169 776
imp 4486 89
all 4487
imp 4488 89
+ 781 17
= 127 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
= 7 776
imp 4498 89
all 4499
imp 4500 89
+ 781 5
= 127 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
imp 4509 104
imp 4497 4510
= 169 940
imp 4512 89
all 4513
imp 4514 89
+ 945 17
= 364 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
= 7 940
imp 4524 89
all 4525
imp 4526 89
+ 945 5
= 364 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4527 4533
imp 4534 89
imp 4535 104
imp 4523 4536
all 4537
= 169 384
imp 4539 89
all 4540
imp 4541 89
* 1 384
+ 4543 17
= 512 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
= 7 384
imp 4552 89
all 4553
imp 4554 89
+ 4543 5
= 512 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
imp 4563 104
imp 4551 4564
all 4565
all 4566
= 519 462
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 460 4572
imp 4573 89
= 519 617
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 616 4579
imp 4580 89
imp 4581 104
imp 4574 4582
all 4583
all 4584
all 4585
spec 630 17 1647
spec 4586 5 4587
spec 4567 0 4588
spec 4538 1 4589
spec 4511 0 4590
mp 745 4591 1647
mp 1098 4592 1647
subst 2207 1 0 4593 2216
* 717 0
= 4595 0
= 1268 0
imp 4597 89
spec 4598 0 1647
= 4595 1
* 4312 0
mul0 4312
law 4602
* 1 0
= 4595 4604
refl 4595
law 4606
subst 4605 717 4312 4358 4607
subst 4600 4601 0 4603 4608
mp 4596 4599 4609
intro 4610
subst 1272 0 1 4594 4611
intro 4612
gen 4613
intro 4614
mp 4484 4485 4615
= 169 563
imp 4617 89
all 4618
imp 4619 89
spec 2617 127 2618
mp 4620 4621 1647
* 561 690
s 4623
= 7 4624
imp 4625 89
all 4626
imp 4627 89
* 1 4624
+ 4629 5
= 797 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4628 4635
imp 4636 89
imp 4637 89
all 4638
* 168 797
s 4640
= 7 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 5
= 791 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
= 954 318
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 307 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
all 4667
spec 335 519 1647
spec 4668 512 4669
spec 4657 17 4670
* 283 797
s 4672
= 7 4673
imp 4674 89
all 4675
imp 4676 89
* 1 4673
+ 4678 5
= 791 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4677 4684
imp 4685 89
imp 4686 89
all 4687
spec 2783 5 2796
* 918 519
s 4690
= 7 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 5
= 690 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
imp 4704 89
all 4705
* 168 690
s 4707
= 7 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 5
= 797 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
= 791 318
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 307 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
all 4734
spec 335 512 1647
spec 4735 364 4736
spec 4724 127 4737
+ 1 69
* 1027 519
s 4740
= 848 4741
imp 4742 89
all 4743
imp 4744 89
* 1 4741
+ 4746 846
= 690 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4745 4752
imp 4753 89
= 752 4741
imp 4755 89
all 4756
imp 4757 89
+ 4746 364
= 690 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
* 2802 690
s 4767
= 919 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 512
= 797 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
= 7 4768
imp 4782 89
all 4783
imp 4784 89
+ 4773 5
= 797 4786
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 4785 4791
imp 4792 89
imp 4793 2307
imp 4781 4794
* 2831 797
s 4796
= 169 4797
imp 4798 89
all 4799
imp 4800 89
* 1 4797
+ 4802 17
= 791 4803
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
imp 4801 4808
imp 4809 89
= 7 4797
imp 4811 89
all 4812
imp 4813 89
+ 4802 5
= 791 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 104
imp 4810 4823
all 4824
* 283 791
s 4826
= 169 4827
imp 4828 89
all 4829
imp 4830 89
* 1 4827
+ 4832 17
= 954 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4831 4838
imp 4839 89
= 7 4827
imp 4841 89
all 4842
imp 4843 89
+ 4832 5
= 954 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4844 4850
imp 4851 89
imp 4852 104
imp 4840 4853
all 4854
all 4855
= 753 462
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 460 4861
imp 4862 89
= 753 617
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 616 4868
imp 4869 89
imp 4870 104
imp 4863 4871
all 4872
all 4873
all 4874
spec 630 519 1647
spec 4875 512 4876
spec 4856 563 4877
spec 4825 127 4878
spec 4795 4739 4879
mp 4766 4880 1647
* 561 791
s 4882
= 169 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 17
= 954 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
* 918 791
s 4897
= 665 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 112
= 954 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
+ 364 112
= 4912 690
= 2298 797
imp 4914 89
all 4915
imp 4916 89
= 3556 791
imp 4918 89
all 4919
imp 4920 89
+ 512 127
= 4922 797
* 2402 954
s 4924
= 562 4925
imp 4926 89
all 4927
imp 4928 89
* 1 4925
+ 4930 127
= 753 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4929 4936
imp 4937 89
* 2402 690
s 4939
= 7 4940
imp 4941 89
all 4942
imp 4943 89
* 1 4940
+ 4945 5
= 797 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 4944 4951
imp 4952 89
+ 5 1532
s 4954
+ 4955 1
= 4956 4768
imp 4957 89
all 4958
imp 4959 89
+ 4773 4954
= 797 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4960 4966
imp 4967 89
imp 4953 4968
imp 1439 4969
imp 4938 4970
imp 4923 4971
imp 4921 4972
= 3565 954
imp 4974 89
all 4975
imp 4976 89
+ 519 364
= 4978 791
* 2830 753
s 4980
= 752 4981
imp 4982 89
all 4983
imp 4984 89
* 1 4981
+ 4986 364
= 758 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4985 4992
imp 4993 89
* 918 753
s 4995
= 169 4996
imp 4997 89
all 4998
imp 4999 89
* 1 4996
+ 5001 17
= 758 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
* 2830 797
s 5010
= 7 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 5
= 791 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
+ 5 1819
s 5025
+ 5026 1
= 5027 4797
imp 5028 89
all 5029
imp 5030 89
+ 4802 5025
= 791 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5024 5039
imp 5009 5040
imp 4994 5041
imp 4979 5042
imp 4977 5043
all 5044
= 3632 753
imp 5046 89
all 5047
imp 5048 89
+ 690 512
= 5050 954
* 2861 758
s 5052
= 665 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 112
= 765 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
* 2402 758
s 5067
= 169 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 17
= 765 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
* 2861 791
s 5082
= 7 5083
imp 5084 89
all 5085
imp 5086 89
* 1 5083
+ 5088 5
= 954 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
* 2862 791
s 5097
= 848 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 846
= 954 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5096 5111
imp 5081 5112
imp 5066 5113
imp 5051 5114
imp 5049 5115
all 5116
all 5117
= 3920 758
imp 5119 89
all 5120
imp 5121 89
+ 797 112
= 5123 753
* 3242 765
s 5125
= 665 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 112
= 2681 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
* 3242 954
s 5140
= 7 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 5
= 753 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
* 3329 954
s 5155
= 848 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 846
= 753 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
imp 5154 5169
imp 2705 5170
imp 5139 5171
imp 5124 5172
imp 5122 5173
all 5174
all 5175
all 5176
= 7 1360
imp 5178 89
all 5179
imp 5180 89
+ 1365 5
= 758 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
* 849 753
s 5190
= 848 5191
imp 5192 89
all 5193
imp 5194 89
* 1 5191
+ 5196 846
= 758 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5195 5202
imp 5203 89
imp 5189 5204
imp 3053 5205
imp 3038 5206
imp 3137 5207
imp 3136 5208
all 5209
all 5210
all 5211
all 5212
spec 5213 364 1647
spec 5177 112 5214
spec 5118 17 5215
spec 5045 5 5216
spec 4973 1 5217
= 919 2861
imp 5219 89
all 5220
imp 5221 89
= 2403 6
imp 5223 89
all 5224
imp 5225 89
= 3556 5
imp 5227 89
all 5228
imp 5229 89
imp 5226 5230
spec 252 364 1647
spec 5231 690 5232
mp 5222 5233 1647
mp 4917 5218 5234
mp 4913 5235 1647
mp 4911 5236 1647
mp 4896 5237 1647
mp 4704 5238 1647
mp 4754 4881 5239
subst 2438 127 4739 5240 2440
= 1268 348
imp 5242 89
all 5243
imp 5244 89
spec 3547 69 3550
imp 4953 1272
= 2298 2861
imp 5248 89
all 5249
imp 5250 89
= 2298 918
imp 5252 89
all 5253
imp 5254 89
= 2403 5
imp 5256 89
all 5257
imp 5258 89
imp 5259 5230
imp 3617 5260
= 3565 17
imp 5262 89
all 5263
imp 5264 89
imp 108 3629
imp 5265 5266
all 5267
spec 125 364 1647
spec 5268 563 5269
spec 5261 2830 5270
spec 102 364 1647
mp 5255 5271 5272
mp 5222 5273 1647
mp 5251 1647 5274
spec 5247 1 5275
mp 4704 5276 1647
mp 1272 5246 5277
imp 1742 89
= 1268 1542
imp 5280 89
all 5281
imp 5282 89
imp 2748 5283
= 1268 69
imp 5285 89
all 5286
imp 5287 89
imp 2740 5288
all 5289
spec 249 717 1647
spec 5290 17 5291
spec 5284 5 5292
= 7 4925
imp 5294 89
all 5295
imp 5296 89
+ 4930 5
= 753 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 1272
imp 3555 5306
imp 4921 5307
imp 3770 3709
all 5309
spec 5310 364 1647
spec 5308 17 5311
mp 4917 5312 5234
= 0 364
imp 5314 89
= 2 512
imp 5316 89
all 5317
imp 5318 89
spec 1855 364 1856
spec 97 364 1647
mp 5319 5320 5321
subst 191 0 364 1647 1861
mp 1742 1647 5323
intro 5324
mp 5315 5322 5325
mp 1747 5313 5326
mp 4911 5327 1647
mp 2744 5293 5328
mp 5245 1647 5329
intro 5330
* 5 17
= 1 348
= 238 1869
spec 66 17 1647
spec 5334 5 5335
refl 69
law 5337
subst 5333 69 5332 5336 5338
= 1268 148
imp 5340 89
all 5341
imp 5342 89
imp 2744 5343
spec 5290 5 5291
spec 5344 17 5345
= 128 797
imp 5347 89
all 5348
imp 5349 89
= 7 1426
imp 5351 89
all 5352
imp 5353 89
+ 1431 5
= 753 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5354 5360
imp 5361 89
imp 5362 1272
imp 1708 5363
imp 795 5364
spec 5310 112 1647
spec 5365 5 5366
= 790 5
imp 5368 89
all 5369
imp 5370 89
+ 112 364
= 1 4922
+ 1 512
= 2298 5374
spec 15 364 1647
spec 5375 112 5376
refl 4912
law 5378
subst 5373 4912 5372 5377 5379
= 5372 5372
+ 127 512
= 128 5382
imp 5383 89
spec 5384 364 1647
refl 5372
law 5386
mp 5381 5385 5387
intro 5388
subst 5371 5372 4912 5380 5389
subst 5371 4912 690 1647 5390
mp 5350 5367 5391
= 797 1
= 2425 127
= 1 512
refl 364
law 5396
subst 5395 364 0 1647 5397
spec 3 112 1647
subst 5394 0 364 5398 5399
subst 5373 4912 690 1647 5379
subst 5393 4912 112 5400 5401
subst 229 690 112 5402 1647
mp 359 5392 5403
mp 4896 5404 1647
mp 2740 5346 5405
subst 1272 5332 69 5339 5406
mp 5245 1647 5407
intro 5408
mp 5279 5331 5409
intro 5410
dne 5411
mp 5245 5278 5412
subst 1272 4739 127 5241 5413
mp 2801 1647 5414
intro 5415
gen 5416
mp 4706 4738 5417
intro 5418
dne 5419
mp 2748 1647 5420
intro 5421
gen 5422
mp 4688 4689 5423
intro 5424
dne 5425
mp 2744 1647 5426
intro 5427
gen 5428
mp 4639 4671 5429
intro 5430
dne 5431
mp 2740 1647 5432
intro 5433
gen 5434
mp 1266 4622 5435
intro 5436
dne 5437
intro 5438
gen 5439
intro 5440
intro 5441
gen 5442
mp 4477 4616 5443
intro 5444
intro 5445
intro 5446
intro 5447
gen 5448
gen 5449
gen 5450
gen 5451
gen 5452
mp 1354 4452 5453
intro 5454
+ 112 17
= 1677 5456
imp 5457 89
all 5458
imp 5459 89
= 1677 17
imp 5461 89
all 5462
* 364 1
= 5464 796
imp 5465 89
all 5466
imp 5467 89
* 127 8
= 5469 5456
spec 5466 8 1647
* 364 18
= 5472 1
+ 1542 1677
+ 1819 1727
= 5475 1
+ 112 1677
+ 127 1727
= 5478 128
refl 5477
law 5480
subst 5479 1677 17 1647 5481
+ 1 1727
= 5475 5483
refl 5474
law 5485
subst 5484 1542 112 1647 5486
subst 5476 5477 5456 5482 5487
* 364 25
+ 1819 5464
= 5489 5490
* 512 8
* 512 1
+ 1766 5493
= 5492 5494
all 5495
spec 74 127 1647
spec 5496 5 5497
spec 5491 1 5498
subst 5473 5474 5456 5488 5499
mp 5470 5471 5500
intro 5501
mp 5468 1647 5502
intro 5503
gen 5504
mp 5463 1647 5505
intro 5506
dne 5507
mp 5460 1647 5508
intro 5509
gen 5510
mp 241 1647 5511
intro 5512
dne 5513
intro 5514
intro 5515
gen 5516
gen 5517
gen 5518
mp 1263 5455 5519
intro 5520
* 51 717
+ 0 5522
+ 5523 3995
= 5524 1
+ 51 4312
+ 51 5526
= 1239 1
+ 5526 51
= 5529 1
+ 4312 51
+ 51 5531
= 5532 216
+ 4312 1
+ 51 216
= 5534 5535
+ 4333 1
+ 51 8
= 5537 5538
all 5539
spec 23 51 1647
spec 5540 51 5541
spec 5536 51 5542
refl 5532
law 5544
subst 5533 5531 5526 5543 5545
+ 5526 1
+ 51 5534
= 5547 5548
spec 5540 4312 5541
spec 5549 51 5550
subst 5530 5532 5527 5546 5551
s 5526
= 1 5529
+ 5526 0
s 5555
= 5556 193
add0 5526
law 5558
refl 5556
law 5560
subst 5557 5555 5526 5559 5561
addS 5526 0
law 5563
subst 5530 5556 5553 5562 5564
refl 5529
law 5566
subst 5554 5529 5553 5565 5567
= 1239 193
= 1195 1
s 4312
= 1 5531
= 5531 1
+ 4312 0
s 5574
= 5575 193
add0 4312
law 5577
refl 5575
law 5579
subst 5576 5574 4312 5578 5580
addS 4312 0
law 5582
subst 5573 5575 5571 5581 5583
refl 5531
law 5585
subst 5572 5531 5571 5584 5586
= 1195 193
refl 1195
law 5589
subst 5588 717 4312 4358 5590
subst 5570 5571 5531 5587 5591
subst 5570 5531 5526 5543 5592
refl 1239
law 5594
subst 5569 1195 5526 5593 5595
subst 5528 5553 5529 5568 5596
subst 5528 5529 5527 5552 5597
subst 1240 1239 5527 5598 5595
+ 4312 4312
spec 5536 4312 5542
+ 4312 3995
= 5602 5534
refl 5602
law 5604
subst 5603 3995 4312 4362 5605
+ 1 3995
= 5524 5607
= 5523 1
+ 0 4312
spec 3 4312 1647
= 5523 2
= 5522 1
* 51 4312
= 5614 1
* 51 216
+ 4315 55
= 5616 5617
* 51 8
+ 1278 55
= 5619 5620
all 5621
spec 74 51 1647
spec 5622 51 5623
spec 5618 51 5624
subst 5615 4316 4312 4329 5625
= 5522 55
refl 5522
law 5628
subst 5627 717 4312 4358 5629
subst 5613 5614 4312 5626 5630
refl 5523
law 5632
subst 5612 5522 4312 5631 5633
subst 5609 5610 4312 5611 5634
refl 5524
law 5636
subst 5608 5523 4312 5635 5637
subst 5525 5602 5600 5606 5638
subst 5525 5600 5527 5601 5639
subst 5525 5527 1239 5599 5640
s 5524
+ 5642 1
= 5643 1225
imp 5644 89
all 5645
imp 5646 89
+ 1230 5524
= 112 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
* 1195 112
s 5656
= 169 5657
imp 5658 89
all 5659
imp 5660 89
* 1 5657
+ 5662 17
= 127 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
imp 5661 5668
imp 5669 89
= 7 5657
imp 5671 89
all 5672
imp 5673 89
+ 5662 5
= 127 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 5682 104
imp 5670 5683
* 1195 127
s 5685
= 169 5686
imp 5687 89
all 5688
imp 5689 89
* 1 5686
+ 5691 17
= 364 5692
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5690 5697
imp 5698 89
= 7 5686
imp 5700 89
all 5701
imp 5702 89
+ 5691 5
= 364 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5703 5709
imp 5710 89
imp 5711 104
imp 5699 5712
all 5713
spec 4567 717 4588
spec 5714 1 5715
spec 5684 5524 5716
mp 1238 5717 1647
s 5523
+ 5719 1
= 5720 1172
imp 5721 89
all 5722
imp 5723 89
+ 1177 5523
= 112 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5724 5730
imp 5731 89
= 4345 51
= 216 51
imp 5734 89
all 5735
imp 5736 89
* 717 364
s 5738
= 1196 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 717
= 512 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
= 718 3119
imp 5753 89
all 5754
imp 5755 89
+ 3124 51
= 512 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
= 7 4107
imp 5765 89
all 5766
imp 5767 89
+ 4112 5
= 127 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5768 5774
imp 5775 89
+ 5 3995
s 5777
+ 5778 1
= 5779 5657
imp 5780 89
all 5781
imp 5782 89
+ 5662 5777
= 127 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5776 5791
imp 5764 5792
imp 5752 5793
imp 5733 5794
imp 5737 5795
* 717 512
s 5797
= 1196 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 717
= 519 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
* 51 512
s 5812
= 169 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 17
= 519 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
+ 5 1171
s 5827
+ 5828 1
= 5829 5686
imp 5830 89
all 5831
imp 5832 89
+ 5691 5827
= 364 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 4158 5841
imp 5826 5842
imp 5811 5843
imp 5733 5844
imp 5737 5845
all 5846
* 717 519
s 5848
= 665 5849
imp 5850 89
all 5851
imp 5852 89
* 1 5849
+ 5854 112
= 690 5855
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
imp 5853 5860
imp 5861 89
* 51 519
s 5863
= 169 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 17
= 690 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
= 7 5739
imp 5878 89
all 5879
imp 5880 89
+ 5744 5
= 512 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
* 1195 364
s 5890
= 848 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 846
= 512 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
imp 5889 5904
imp 5877 5905
imp 5862 5906
imp 5733 5907
imp 5737 5908
all 5909
all 5910
+ 51 112
= 5912 51
* 717 690
s 5914
= 665 5915
imp 5916 89
all 5917
imp 5918 89
* 1 5915
+ 5920 112
= 797 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5919 5926
imp 5927 89
= 169 4624
imp 5929 89
all 5930
imp 5931 89
+ 4629 17
= 797 5933
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 5932 5938
imp 5939 89
= 7 5798
imp 5941 89
all 5942
imp 5943 89
+ 5803 5
= 519 5945
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 5944 5950
imp 5951 89
* 1195 512
s 5953
= 848 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 846
= 519 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
imp 5952 5967
imp 5940 5968
imp 5928 5969
imp 5913 5970
imp 5737 5971
all 5972
all 5973
all 5974
spec 1222 51 1647
spec 5975 0 5976
spec 5911 717 5977
spec 5847 51 5978
spec 5796 5523 5979
spec 92 51 1647
mp 5737 5980 5981
mp 5733 5982 4349
mp 1211 5983 1647
mp 1086 5984 1647
+ 0 51
= 5986 51
= 2 51
imp 5988 89
all 5989
imp 5990 89
+ 5 5522
s 5992
+ 5993 1
= 5994 4107
imp 5995 89
all 5996
imp 5997 89
+ 4112 5992
= 127 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
imp 4509 6006
imp 5752 6007
imp 5764 6008
imp 5987 6009
imp 5991 6010
= 718 5813
imp 6012 89
all 6013
imp 6014 89
+ 5818 51
= 519 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6015 6021
imp 6022 89
= 169 5798
imp 6024 89
all 6025
imp 6026 89
+ 5803 17
= 519 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6027 6033
imp 6034 89
+ 5 719
s 6036
+ 6037 1
= 6038 1198
imp 6039 89
all 6040
imp 6041 89
+ 1203 6036
= 364 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6042 6048
imp 6049 89
imp 4535 6050
imp 6035 6051
imp 6023 6052
imp 5987 6053
imp 5991 6054
all 6055
= 665 5864
imp 6057 89
all 6058
imp 6059 89
+ 5869 112
= 690 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
= 169 5849
imp 6069 89
all 6070
imp 6071 89
+ 5854 17
= 690 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
= 7 3119
imp 6081 89
all 6082
imp 6083 89
+ 3124 5
= 512 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
= 848 5739
imp 6093 89
all 6094
imp 6095 89
+ 5744 846
= 512 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 6092 6104
imp 6080 6105
imp 6068 6106
imp 5987 6107
imp 5991 6108
all 6109
all 6110
+ 0 112
= 6112 51
* 51 690
s 6114
= 665 6115
imp 6116 89
all 6117
imp 6118 89
* 1 6115
+ 6120 112
= 797 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6119 6126
imp 6127 89
= 7 5813
imp 6129 89
all 6130
imp 6131 89
+ 5818 5
= 519 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
= 848 5798
imp 6141 89
all 6142
imp 6143 89
+ 5803 846
= 519 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6144 6150
imp 6151 89
imp 6140 6152
imp 5940 6153
imp 6128 6154
imp 6113 6155
imp 5991 6156
all 6157
all 6158
all 6159
spec 1222 0 1647
spec 6160 51 6161
spec 6111 51 6162
spec 6056 717 6163
spec 6011 0 6164
spec 97 51 1647
mp 5991 6165 6166
spec 3 51 1647
mp 5987 6167 6168
mp 1086 6169 1647
mp 1211 6170 1647
mp 1098 6171 1647
mp 5732 5985 6172
mp 5655 5718 6173
subst 104 5524 1239 5641 6174
intro 6175
intro 6176
intro 6177
intro 6178
intro 6179
gen 6180
gen 6181
gen 6182
gen 6183
gen 6184
mp 1250 5521 6185
intro 6186
+ 0 4315
= 6188 1
= 6188 2
refl 6188
law 6191
subst 6190 4315 51 4320 6192
subst 6189 5986 51 6168 6193
s 6188
+ 6195 1
= 6196 1172
imp 6197 89
all 6198
imp 6199 89
+ 1177 6188
= 112 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
imp 5776 104
imp 4120 6209
= 169 1198
imp 6211 89
all 6212
imp 6213 89
+ 1203 17
= 364 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 6214 6220
imp 6221 89
imp 4158 104
imp 6222 6223
all 6224
spec 4567 51 4588
spec 6225 1 6226
spec 6210 6188 6227
mp 1185 6228 1647
+ 0 0
= 6230 0
= 2 0
imp 6232 89
all 6233
imp 6234 89
+ 5 4315
s 6236
+ 6237 1
= 6238 4107
imp 6239 89
all 6240
imp 6241 89
+ 4112 6236
= 127 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 4509 6250
imp 5764 6251
imp 5764 6252
imp 6231 6253
imp 6235 6254
imp 5826 6051
imp 6023 6256
imp 6231 6257
imp 6235 6258
all 6259
imp 5877 6105
imp 6068 6261
imp 6231 6262
imp 6235 6263
all 6264
all 6265
= 6112 0
imp 6267 6155
imp 6235 6268
all 6269
all 6270
all 6271
spec 1169 0 1647
spec 6272 0 6273
spec 6266 51 6274
spec 6260 51 6275
spec 6255 0 6276
spec 92 0 1647
mp 6235 6277 6278
add0 0
law 6280
mp 6231 6279 6281
mp 1086 6282 1647
mp 1086 6283 1647
mp 1098 6284 1647
mp 6208 6229 6285
subst 104 6188 51 6194 6286
intro 6287
intro 6288
intro 6289
intro 6290
gen 6291
gen 6292
gen 6293
gen 6294
gen 6295
mp 1194 6187 6296
intro 6297
+ 17 112
s 6299
+ 6300 1
= 6301 1044
imp 6302 89
all 6303
imp 6304 89
+ 1049 6299
= 797 6306
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
imp 6305 6311
imp 6312 89
= 169 2804
imp 6314 89
all 6315
imp 6316 89
+ 2809 17
= 791 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
imp 6317 6323
imp 6324 89
= 7 2804
imp 6326 89
all 6327
imp 6328 89
+ 2809 5
= 791 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6329 6335
imp 6336 89
imp 6337 104
imp 6325 6338
= 169 2833
imp 6340 89
all 6341
imp 6342 89
+ 2838 17
= 954 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6343 6349
imp 6350 89
imp 2858 104
imp 6351 6352
all 6353
* 283 954
s 6355
= 169 6356
imp 6357 89
all 6358
imp 6359 89
* 1 6356
+ 6361 17
= 753 6362
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 6360 6367
imp 6368 89
= 7 6356
imp 6370 89
all 6371
imp 6372 89
+ 6361 5
= 753 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6373 6379
imp 6380 89
imp 6381 104
imp 6369 6382
all 6383
all 6384
= 758 462
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 460 6390
imp 6391 89
= 758 617
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 616 6397
imp 6398 89
imp 6399 104
imp 6392 6400
all 6401
all 6402
all 6403
spec 630 690 1647
spec 6404 519 6405
spec 6385 563 6406
spec 6354 1 6407
spec 6339 890 6408
mp 1057 6409 1647
imp 2705 3199
imp 2690 6411
imp 2984 6412
imp 2983 6413
all 6414
all 6415
all 6416
all 6417
all 6418
* 2802 364
s 6420
= 562 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 127
= 512 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
+ 5 127
s 6435
+ 6436 1
= 6437 2804
imp 6438 89
all 6439
imp 6440 89
+ 2809 6435
= 791 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 6434 6449
imp 6419 6450
imp 3132 6451
imp 2763 6452
imp 2997 6453
= 216 5813
imp 6455 89
all 6456
imp 6457 89
+ 5818 0
= 519 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
* 849 954
s 6467
= 848 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 846
= 753 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
imp 5362 6481
imp 3053 6482
imp 3038 6483
imp 3022 6484
imp 3021 6485
all 6486
all 6487
all 6488
all 6489
all 6490
* 2831 512
s 6492
= 169 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 17
= 519 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
= 892 2833
imp 6507 89
all 6508
imp 6509 89
+ 2838 890
= 954 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6510 6516
imp 6517 89
imp 6506 6518
imp 6491 6519
imp 6466 6520
imp 3017 6521
imp 3002 6522
all 6523
= 690 782
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 780 6529
imp 6530 89
= 758 838
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 836 6536
imp 6537 89
= 758 857
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 855 6543
imp 6544 89
imp 6538 6545
imp 3168 6546
imp 3153 6547
imp 3137 6548
imp 3136 6549
all 6550
all 6551
all 6552
all 6553
all 6554
* 2862 112
s 6556
= 169 6557
imp 6558 89
all 6559
imp 6560 89
* 1 6557
+ 6562 17
= 690 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6561 6568
imp 6569 89
imp 6570 3235
imp 6555 6571
imp 6531 6572
imp 3117 6573
imp 3102 6574
all 6575
all 6576
imp 3304 865
imp 3289 6578
imp 3274 6579
imp 3273 6580
all 6581
all 6582
all 6583
all 6584
all 6585
= 127 3337
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 3335 6591
imp 6592 89
imp 6593 3359
imp 6586 6594
imp 789 6595
imp 3262 6596
imp 3247 6597
all 6598
all 6599
all 6600
spec 916 364 1647
spec 6601 127 6602
spec 6577 112 6603
spec 6524 17 6604
spec 6454 5 6605
mp 923 6606 1647
mp 938 6607 1647
mp 953 6608 1647
mp 1026 6609 1647
mp 1042 6610 1647
mp 6313 6410 6611
intro 6612
intro 6613
intro 6614
intro 6615
intro 6616
intro 6617
intro 6618
gen 6619
gen 6620
gen 6621
gen 6622
gen 6623
gen 6624
gen 6625
gen 6626
gen 6627
mp 1074 6298 6628
intro 6629
spec 4511 51 4590
mp 745 6631 1647
mp 733 6632 1647
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
mp 751 6630 6638
intro 6639
imp 363 268
imp 229 6641
all 6642
+ 364 17
+ 6644 1
= 6645 5
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6652 89
imp 229 6653
imp 6654 89
imp 6655 89
all 6656
+ 512 112
+ 6658 1
= 6659 5
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 271 6664
imp 6665 89
imp 6666 89
imp 229 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
spec 281 113 1647
spec 6672 5 6673
* 563 5
s 6675
= 562 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 127
= 17 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
= 169 519
imp 6690 89
all 6691
imp 6692 89
imp 4721 325
imp 6693 6694
all 6695
all 6696
imp 6697 89
imp 6689 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 699 650
imp 683 6707
all 6708
all 6709
imp 6710 89
all 6711
imp 2734 268
imp 229 6713
all 6714
imp 4721 650
imp 6693 6716
all 6717
all 6718
imp 6719 89
all 6720
imp 6721 89
imp 2302 6722
imp 6715 6723
imp 229 6724
imp 4654 650
imp 511 6726
all 6727
all 6728
imp 6729 89
all 6730
imp 6731 89
imp 5230 6732
imp 271 6733
imp 229 6734
all 6735
= 954 521
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 518 6741
imp 6742 89
imp 6743 650
imp 511 6744
all 6745
all 6746
imp 6747 89
all 6748
imp 6749 89
imp 3629 6750
imp 271 6751
imp 229 6752
all 6753
all 6754
spec 663 127 1647
spec 6755 112 6756
spec 6736 17 6757
spec 6725 1 6758
mp 229 6759 1647
mp 6643 6760 1647
= 790 6644
imp 6762 89
all 6763
imp 6764 89
= 2298 6658
imp 6766 89
all 6767
imp 6768 89
imp 6663 2302
imp 6769 6770
= 3556 17
imp 6772 89
all 6773
imp 6774 89
imp 108 5230
imp 6775 6776
all 6777
+ 127 5
spec 125 127 1647
spec 6778 6779 6780
spec 6771 1 6781
= 6779 6779
spec 6763 5 1647
refl 6779
law 6785
mp 6783 6784 6786
intro 6787
mp 6765 6782 6788
mp 6649 6789 1647
mp 5371 6761 6790
* 918 5
s 6792
= 752 6793
imp 6794 89
all 6795
imp 6796 89
* 1 6793
+ 6798 364
= 17 6799
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6797 6804
imp 6805 89
= 169 690
imp 6807 89
all 6808
imp 6809 89
imp 4654 325
imp 6810 6811
all 6812
all 6813
imp 6814 89
imp 6806 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
* 563 112
s 6824
= 562 6825
imp 6826 89
all 6827
imp 6828 89
* 1 6825
+ 6830 127
= 5 6831
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6829 6836
imp 6837 89
= 127 1506
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 1504 6843
imp 6844 89
= 112 1506
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 1504 6850
imp 6851 89
imp 6845 6852
imp 6693 6853
all 6854
all 6855
imp 6856 89
imp 6838 6857
imp 6858 89
imp 6859 89
all 6860
imp 2734 416
imp 229 6862
all 6863
imp 2306 497
imp 229 6865
all 6866
* 918 127
s 6868
= 169 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 17
= 5 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
= 364 521
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 518 6887
imp 6888 89
imp 6889 535
imp 6810 6890
all 6891
all 6892
imp 6893 89
imp 6882 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 264 6899
imp 6867 6900
imp 493 6901
imp 264 368
imp 229 6903
all 6904
= 5 4544
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 4542 6910
imp 6911 89
= 512 692
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 689 6917
imp 6918 89
= 112 692
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 689 6924
imp 6925 89
imp 6919 6926
imp 511 6927
all 6928
all 6929
imp 6930 89
imp 6912 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 363 6936
imp 6905 6937
imp 359 6938
all 6939
spec 551 1 1647
spec 550 5 6941
spec 6940 112 6942
spec 6902 17 6943
mp 225 6944 1647
mp 6864 6945 1647
= 6659 17
imp 6947 89
all 6948
imp 6949 89
= 113 6658
imp 6951 89
all 6952
imp 6953 89
+ 519 127
= 128 6955
imp 6956 89
all 6957
imp 6958 89
+ 6955 1
= 6960 5
imp 6961 89
all 6962
imp 6963 89
imp 6964 635
imp 6959 6965
= 790 17
imp 6967 89
all 6968
imp 6969 89
imp 108 5371
imp 6970 6971
all 6972
spec 125 17 1647
spec 6973 6644 6974
spec 6966 5 6975
+ 17 364
= 6977 6644
spec 6952 364 1647
+ 1 112
= 113 6980
spec 15 17 1647
spec 6981 364 6982
mp 6978 6979 6983
intro 6984
mp 6954 6976 6985
mp 6950 6986 1647
mp 117 6946 6987
* 2402 5
s 6989
= 919 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 512
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
= 169 797
imp 7004 89
all 7005
imp 7006 89
imp 2780 325
imp 7007 7008
all 7009
all 7010
imp 7011 89
imp 7003 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
spec 7018 1 1647
imp 4721 6852
imp 6693 7022
all 7023
all 7024
imp 7025 89
imp 6838 7026
imp 7027 89
spec 6818 17 1647
mp 6838 1647 1647
= 364 2590
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 2588 7035
imp 7036 89
= 127 2590
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 2588 7042
imp 7043 89
imp 7037 7044
imp 2080 7045
= 364 692
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 689 7051
imp 7052 89
imp 6919 7053
imp 7007 7054
all 7055
spec 7056 5 1647
spec 7046 1 7057
mp 6693 7058 1647
imp 4686 7037
imp 2080 7060
imp 2780 6919
imp 7007 7062
all 7063
spec 7064 5 1647
spec 7061 1 7065
mp 6693 7066 1647
mp 4721 7067 1647
mp 6845 7059 7068
intro 7069
intro 7070
gen 7071
gen 7072
mp 7025 7030 7073
intro 7074
mp 7028 7029 7075
intro 7076
mp 6820 7021 7077
intro 7078
intro 7079
mp 6856 1647 1647
intro 7081
intro 7082
mp 6858 1647 7083
intro 7084
dne 7085
mp 6856 7080 7086
intro 7087
intro 7030
intro 7089
mp 6858 1647 7090
intro 7091
dne 7092
mp 6838 7088 7093
intro 7094
mp 6859 7095 1647
mp 7020 1647 7096
intro 7097
gen 7098
mp 6861 6988 7099
intro 7100
dne 7101
mp 6823 1647 7102
intro 7103
gen 7104
mp 6712 6791 7105
intro 7106
dne 7107
intro 7108
mp 6649 1647 1647
intro 7110
intro 7111
mp 6651 1647 7112
intro 7113
dne 7114
mp 6649 7109 7115
intro 7116
mp 6643 1647 1647
intro 7118
intro 7119
mp 6651 1647 7120
intro 7121
dne 7122
mp 6643 7117 7123
intro 7124
mp 6652 1647 1647
intro 7126
intro 7127
mp 6654 1647 7128
intro 7129
dne 7130
mp 6652 7125 7131
intro 7132
mp 229 1647 1647
intro 7134
intro 7135
mp 6654 1647 7136
intro 7137
dne 7138
mp 229 7133 7139
intro 7140
mp 6655 7141 1647
mp 6706 1647 7142
intro 7143
gen 7144
mp 6657 6674 7145
intro 7146
dne 7147
gen 7148
gen 7149
gen 7150
gen 7151
mp 716 6640 7152
intro 7153
= 169 127
imp 7155 89
all 7156
imp 7157 89
imp 699 6852
imp 7158 7159
all 7160
all 7161
imp 7162 89
all 7163
imp 7164 89
imp 264 7165
all 7166
= 25 17
imp 7168 89
all 7169
imp 7170 89
spec 7166 5 1647
spec 92 5 1647
mp 7171 7172 7173
intro 7174
= 169 561
imp 7176 89
all 7177
imp 7178 89
imp 7179 7159
all 7180
all 7181
imp 7182 89
all 7183
imp 7184 89
imp 423 7185
imp 7166 7186
all 7187
= 2 17
imp 7189 89
all 7190
imp 7191 89
= 169 0
imp 7193 89
all 7194
imp 7195 89
imp 7196 651
all 7197
all 7198
imp 7199 89
all 7200
imp 7201 89
imp 7192 7202
ind 7166
= 0 318
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 307 7209
imp 7210 89
imp 1513 7211
imp 7196 7212
all 7213
all 7214
spec 7200 0 1647
= 169 17
imp 7217 89
all 7218
imp 7219 89
spec 181 5 1647
= 665 0
imp 7222 89
all 7223
imp 7224 89
imp 97 2472
imp 7225 7226
= 562 17
imp 7228 89
all 7229
imp 7230 89
imp 108 2254
imp 7231 7232
all 7233
spec 125 6 1647
spec 7234 0 7235
spec 7227 5 7236
mp 7196 7237 1647
spec 97 5 1647
mp 7192 7238 7239
mp 7220 7221 7240
intro 7241
dne 7242
intro 7243
intro 7244
gen 7245
gen 7246
mp 7215 7216 7247
intro 7248
intro 7249
mp 7203 7204 7250
mp 264 1647 1647
imp 4721 535
imp 4620 7253
all 7254
all 7255
imp 7256 89
all 7257
imp 7258 89
imp 2597 89
all 7260
imp 699 89
all 7262
imp 7263 89
= 797 318
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 307 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
all 7274
spec 335 364 1647
spec 7275 127 7276
spec 7264 5 7277
= 169 918
imp 7279 89
all 7280
imp 7281 89
imp 4654 6926
imp 7282 7283
all 7284
all 7285
imp 7286 89
all 7287
imp 7288 89
* 561 364
s 7290
= 169 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 17
= 5 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
imp 7053 6926
imp 683 7305
all 7306
all 7307
imp 7308 89
imp 7304 7309
imp 7310 89
imp 7311 89
all 7312
= 59 512
imp 7314 89
all 7315
imp 7316 89
imp 2734 7317
imp 229 7318
all 7319
= 169 1299
imp 7321 89
all 7322
imp 7323 89
+ 1304 17
= 5 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
= 512 4714
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 4712 7337
imp 7338 89
= 112 4714
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 4712 7344
imp 7345 89
imp 7339 7346
imp 6693 7347
all 7348
all 7349
imp 7350 89
imp 7332 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 2734 7356
imp 7320 7357
imp 1708 7358
= 59 519
imp 7360 89
all 7361
imp 7362 89
imp 264 7363
imp 229 7364
all 7365
* 283 519
s 7367
= 169 7368
imp 7369 89
all 7370
imp 7371 89
* 1 7368
+ 7373 17
= 5 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7372 7379
imp 7380 89
= 519 4647
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 4645 7386
imp 7387 89
= 112 4647
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 4645 7393
imp 7394 89
imp 7388 7395
imp 511 7396
all 7397
all 7398
imp 7399 89
imp 7381 7400
imp 7401 89
imp 7402 89
all 7403
imp 7404 89
imp 2306 7405
imp 7366 7406
imp 1747 7407
all 7408
= 690 521
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 518 7414
imp 7415 89
imp 7416 535
imp 511 7417
all 7418
all 7419
imp 7420 89
imp 507 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 264 7426
imp 500 7427
imp 493 7428
all 7429
all 7430
spec 551 5 1647
spec 7431 112 7432
spec 7409 17 7433
spec 7359 1 7434
mp 359 7435 1647
= 8 519
imp 7437 89
all 7438
imp 7439 89
imp 7440 7317
imp 229 7441
spec 7442 1 1647
mp 229 7443 1647
= 128 512
imp 7445 89
all 7446
imp 7447 89
imp 5371 108
imp 1267 7449
spec 125 1 1647
spec 124 112 7451
spec 7450 364 7452
mp 363 7453 1647
mp 7448 7454 1647
mp 2306 7444 7455
intro 7456
intro 7457
gen 7458
mp 371 7436 7459
= 3556 127
imp 7461 89
all 7462
imp 7463 89
= 25 690
imp 7465 89
all 7466
imp 7467 89
imp 3629 108
imp 7468 7469
spec 124 512 7451
spec 7470 112 7471
* 561 519
s 7473
= 7 7474
imp 7475 89
all 7476
imp 7477 89
* 1 7474
+ 7479 5
= 690 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7478 7485
imp 7486 89
= 8 690
imp 7488 89
all 7489
imp 7490 89
imp 7487 7491
imp 4721 3527
all 7493
= 8 791
imp 7495 89
all 7496
imp 7497 89
imp 4731 7498
all 7499
all 7500
spec 556 512 1647
spec 7501 364 7502
spec 7494 17 7503
spec 7492 1 7504
mp 2597 7505 1647
mp 7440 7472 7506
mp 7464 7507 1647
mp 363 7460 7508
= 169 2402
imp 7510 89
all 7511
imp 7512 89
imp 2780 7346
imp 7513 7514
all 7515
all 7516
imp 7517 89
all 7518
imp 7519 89
spec 7518 1 1647
= 5 364
imp 7522 89
= 665 519
imp 7524 89
all 7525
imp 7526 89
* 283 690
s 7528
= 7 7529
imp 7530 89
all 7531
imp 7532 89
* 1 7529
+ 7534 5
= 512 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7533 7540
imp 7541 89
= 127 7535
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7533 7547
imp 7548 89
imp 7542 7549
imp 7527 7550
= 364 4647
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 4645 7556
imp 7557 89
imp 7388 7558
imp 6810 7559
all 7560
spec 7561 5 1647
spec 7551 1 7562
mp 683 7563 1647
imp 4852 7542
imp 7527 7565
imp 3604 7388
imp 6810 7567
all 7568
spec 7569 5 1647
spec 7566 1 7570
mp 683 7571 1647
mp 4654 7572 1647
mp 7053 7564 7573
intro 7574
spec 2621 364 2622
spec 2617 364 2618
mp 7282 7577 1647
mp 2605 7576 7578
mp 7523 7579 1647
mp 683 7575 7580
mp 6926 1647 7581
intro 7582
* 6 690
s 7584
= 169 7585
imp 7586 89
all 7587
imp 7588 89
* 1 7585
+ 7590 17
= 127 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
subst 4105 5 364 1647 4309
* 918 797
s 7600
= 7 7601
imp 7602 89
all 7603
imp 7604 89
* 1 7601
+ 7606 5
= 791 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7605 7612
imp 7613 89
= 127 4946
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 4944 7619
imp 7620 89
= 562 7601
imp 7622 89
all 7623
imp 7624 89
+ 7606 127
= 791 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7625 7631
imp 7632 89
* 2402 791
s 7634
= 752 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 364
= 954 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
= 7 7635
imp 7649 89
all 7650
imp 7651 89
+ 7640 5
= 954 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7652 7658
imp 7659 89
= 127 1
imp 7660 7661
imp 7648 7662
* 2830 954
s 7664
= 169 7665
imp 7666 89
all 7667
imp 7668 89
* 1 7665
+ 7670 17
= 753 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7669 7676
imp 7677 89
= 7 7665
imp 7679 89
all 7680
imp 7681 89
+ 7670 5
= 753 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
imp 7690 104
imp 7678 7691
all 7692
spec 2923 364 2944
spec 7693 112 7694
spec 7663 1 7695
mp 7633 7696 1647
mp 7614 7697 1647
subst 7621 112 1 7698 1647
intro 7699
subst 5395 364 5 7599 5397
subst 4099 5 364 7701 1647
mp 7614 7700 7702
subst 7598 364 5 7599 7703
mp 6926 1647 7704
intro 7705
mp 7523 7583 7706
intro 7707
dne 7708
intro 7709
intro 7710
gen 7711
gen 7712
mp 7286 7521 7713
intro 7714
intro 7715
mp 7308 1647 1647
intro 7717
intro 7718
mp 7310 1647 7719
intro 7720
dne 7721
mp 7308 7716 7722
intro 7723
mp 7304 1647 1647
intro 7725
intro 7726
mp 7310 1647 7727
intro 7728
dne 7729
mp 7304 7724 7730
intro 7731
mp 7311 7732 1647
mp 7520 1647 7733
intro 7734
gen 7735
mp 7313 7509 7736
intro 7737
dne 7738
mp 7289 1647 7739
intro 7740
gen 7741
mp 7261 7278 7742
intro 7743
dne 7744
mp 7259 1647 7745
intro 7746
gen 7747
mp 7164 7252 7748
intro 7749
dne 7750
intro 7751
= 25 168
imp 7753 89
all 7754
imp 7755 89
imp 186 108
imp 7756 7757
spec 124 193 7451
spec 7758 17 7759
spec 102 1 1647
mp 102 7760 7761
mp 423 7762 1647
mp 264 7752 7763
intro 7764
intro 7765
gen 7766
mp 7188 7251 7767
mp 7167 7175 7768
intro 7769
intro 7770
intro 7771
gen 7772
gen 7773
gen 7774
gen 7775
mp 664 7154 7776
intro 7777
+ 470 5
= 7779 364
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 616 7784
imp 7785 89
+ 470 17
= 7787 364
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 460 7792
imp 7793 89
= 665 7291
imp 7795 89
all 7796
imp 7797 89
* 7291 1
+ 7799 112
= 7800 512
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 7798 7805
imp 7806 89
= 7 7291
imp 7808 89
all 7809
imp 7810 89
+ 7799 5
= 7812 512
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7811 7817
imp 7818 89
imp 7819 1549
imp 7807 7820
* 1299 1
+ 7822 17
= 7823 519
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7324 7828
imp 7829 89
+ 7822 5
= 7831 519
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 1303 7836
imp 7837 89
imp 7838 104
imp 7830 7839
all 7840
= 587 690
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 586 7846
imp 7847 89
= 289 690
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 287 7853
imp 7854 89
imp 7855 104
imp 7848 7856
all 7857
all 7858
spec 606 127 1647
spec 7859 302 7860
spec 7841 5 7861
spec 7821 1 7862
+ 7296 5
= 512 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7811 7869
imp 7870 89
imp 7871 7819
* 514 1
+ 7873 5
= 7874 519
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 518 7879
imp 7880 89
imp 528 7881
all 7882
= 690 318
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 307 7888
imp 7889 89
= 309 690
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 307 7895
imp 7896 89
imp 7890 7897
all 7898
all 7899
spec 611 127 1647
spec 7900 112 7901
spec 7883 17 7902
spec 7872 5 7903
mp 469 7904 1647
mp 7794 7863 7905
spec 7872 1 7903
mp 624 7907 1647
mp 7786 7906 7908
intro 7909
intro 7910
gen 7911
gen 7912
gen 7913
gen 7914
gen 7915
mp 631 7778 7916
intro 7917
mp 307 1647 1647
intro 7919
intro 7920
mp 324 1647 7921
intro 7922
dne 7923
mp 307 1647 7924
mp 322 1647 1647
intro 7926
intro 7927
mp 324 1647 7928
intro 7929
dne 7930
spec 7789 1 1647
* 428 5
+ 7933 17
= 7934 1
subst 2438 127 318 1647 2440
= 7934 42
= 470 461
spec 66 303 1647
spec 7938 1 7939
refl 309
law 7941
subst 7937 308 317 7940 7942
subst 7935 318 127 7936 7943
mp 310 7932 7944
intro 7945
mp 7791 1647 7946
intro 7947
gen 7948
mp 321 7931 7949
intro 7950
dne 7951
mp 313 7925 7952
intro 7953
intro 7954
gen 7955
gen 7956
gen 7957
gen 7958
mp 612 7918 7959
intro 7960
imp 573 89
all 7962
+ 568 17
= 569 7964
= 2425 6980
imp 7966 2050
spec 2431 17 2432
spec 7967 568 7968
* 563 17
+ 7970 127
= 7971 1
= 512 1
* 563 1
+ 7974 112
+ 7970 112
= 7975 7976
imp 264 1549
imp 121 7978
spec 214 5 1647
spec 7979 1 7980
= 665 563
imp 7982 89
all 7983
imp 7984 89
= 562 918
imp 7986 89
all 7987
imp 7988 89
+ 6675 112
= 7990 512
+ 7974 127
= 7992 512
imp 7993 204
imp 7991 7994
imp 7989 7995
= 752 2402
imp 7997 89
all 7998
imp 7999 89
+ 6792 127
= 8001 519
* 918 1
+ 8003 364
= 8004 519
imp 8005 204
imp 8002 8006
imp 8000 8007
all 8008
= 919 2830
imp 8010 89
all 8011
imp 8012 89
+ 6989 364
= 8014 690
* 2402 1
+ 8016 17
= 8017 690
imp 8018 204
imp 8015 8019
imp 8013 8020
all 8021
all 8022
= 562 2861
imp 8024 89
all 8025
imp 8026 89
* 2830 5
+ 8028 112
= 8029 797
* 2830 1
+ 8031 17
= 8032 797
imp 8033 204
imp 8030 8034
imp 8027 8035
all 8036
all 8037
all 8038
all 2358
spec 581 364 1647
spec 8040 127 8041
spec 8039 17 8042
spec 8023 112 8043
spec 8009 1 8044
spec 7996 5 8045
mp 7985 8046 1647
mp 573 8047 1647
mp 570 8048 1647
mp 108 7981 8049
= 752 918
imp 8051 89
all 8052
imp 8053 89
= 7971 512
= 7975 512
imp 8056 264
imp 8055 8057
imp 8054 8058
= 919 2402
imp 8060 89
all 8061
imp 8062 89
+ 6792 364
= 8064 519
+ 8003 127
= 8066 519
imp 8067 204
imp 8065 8068
imp 8063 8069
all 8070
= 2403 2830
imp 8072 89
all 8073
imp 8074 89
+ 6989 512
= 8076 690
imp 8077 8019
imp 8075 8078
all 8079
all 8080
spec 8039 112 8042
spec 8081 17 8082
spec 8071 5 8083
spec 8059 1 8084
mp 567 8085 1647
mp 570 8086 1647
mp 573 8087 1647
mp 204 8050 8088
subst 4105 5 1 8089 4309
subst 2207 1 5 8090 2216
refl 7964
law 8092
subst 7977 5 1 8091 8093
= 1 7990
refl 572
law 8096
subst 8095 572 364 1647 8097
subst 7973 572 7964 8094 8098
subst 7972 364 7964 8099 1647
mp 7965 7969 8100
mp 2029 1647 8101
intro 8102
gen 8103
mp 7963 1647 8104
intro 8105
dne 8106
mp 37 1647 8107
intro 8108
gen 8109
mp 590 1647 8110
intro 8111
dne 8112
intro 8113
mp 598 1647 1647
intro 8115
intro 8116
mp 600 1647 8117
intro 8118
dne 8119
mp 598 8114 8120
intro 8121
mp 287 1647 1647
intro 8123
intro 8124
mp 600 1647 8125
intro 8126
dne 8127
mp 287 8122 8128
intro 8129
mp 601 8130 1647
intro 8131
mp 591 1647 1647
intro 8133
intro 8134
mp 593 1647 8135
intro 8136
dne 8137
mp 591 8132 8138
intro 8139
mp 586 1647 1647
intro 8141
intro 8142
mp 593 1647 8143
intro 8144
dne 8145
mp 586 8140 8146
intro 8147
mp 594 8148 1647
intro 8149
intro 8150
gen 8151
gen 8152
gen 8153
gen 8154
mp 607 7961 8155
intro 8156
s 7971
+ 8158 1
= 8159 7971
imp 8160 89
all 8161
imp 8162 89
spec 181 569 1647
+ 7990 1
= 8165 7971
imp 8166 89
all 8167
imp 8168 89
= 8159 7990
imp 8170 89
all 8171
imp 8172 89
* 918 112
+ 8174 364
s 8175
+ 8176 1
* 918 17
+ 8178 127
= 8177 8179
imp 8180 89
all 8181
imp 8182 89
+ 8179 1
= 8184 5
imp 8185 89
all 8186
imp 8187 89
= 8177 5
imp 8189 89
all 8190
imp 8191 89
imp 8188 8192
imp 8183 8193
* 2402 127
+ 8195 512
s 8196
+ 8197 1
= 8198 17
imp 8199 89
all 8200
imp 8201 89
= 8198 5
imp 8203 89
all 8204
imp 8205 89
imp 108 8206
imp 8202 8207
all 8208
s 569
spec 125 8210 1647
spec 8209 572 8211
spec 8194 569 8212
+ 7970 563
+ 8214 1
= 8215 7990
imp 8216 89
all 8217
imp 8218 89
= 8159 8214
imp 8220 89
all 8221
imp 8222 89
+ 8174 918
= 8177 8224
imp 8225 89
all 8226
imp 8227 89
+ 8224 1
= 8229 5
imp 8230 89
all 8231
imp 8232 89
imp 8233 8192
imp 8228 8234
+ 568 561
spec 8209 8236 8211
spec 8235 572 8237
+ 7970 561
+ 8239 1
= 8240 8214
imp 8241 89
all 8242
imp 8243 89
= 8159 8239
imp 8245 89
all 8246
imp 8247 89
+ 8174 563
= 8177 8249
imp 8250 89
all 8251
imp 8252 89
+ 8249 1
= 8254 5
imp 8255 89
all 8256
imp 8257 89
imp 8258 8192
imp 8253 8259
+ 568 283
spec 8209 8261 8211
spec 8260 8236 8262
= 8210 8261
= 8158 1
imp 8265 8192
spec 110 8210 1647
spec 8266 8261 8267
= 1 8239
addS 568 112
law 8270
refl 8261
law 8272
subst 8269 8261 8210 8271 8273
mp 8264 8268 8274
mp 8248 8263 8275
+ 7970 1
= 8277 7970
imp 8278 89
all 8279
imp 8280 89
+ 8174 1
= 8282 8174
imp 8283 89
all 8284
imp 8285 89
+ 8174 5
= 8254 8287
imp 8288 89
all 8289
imp 8290 89
imp 2500 8291
imp 8286 8292
+ 8195 1
= 8294 8195
imp 8295 89
all 8296
imp 8297 89
+ 8195 17
+ 8299 1
+ 8195 5
= 8300 8301
imp 8302 89
all 8303
imp 8304 89
imp 108 8305
imp 8298 8306
all 8307
* 2830 364
+ 8309 1
= 8310 112
imp 8311 89
all 8312
imp 8313 89
+ 8309 17
+ 8315 1
= 8316 135
imp 8317 89
all 8318
imp 8319 89
imp 108 8320
imp 8314 8321
all 8322
all 8323
spec 144 568 1647
spec 8324 568 8325
spec 8308 283 8326
spec 8293 561 8327
spec 92 568 1647
mp 8281 8328 8329
mp 567 8330 1647
mp 8244 8276 8331
mp 8223 8238 8332
+ 6675 1
= 8334 7990
imp 8335 89
all 8336
imp 8337 89
= 8215 6675
imp 8339 89
all 8340
imp 8341 89
= 8229 8178
imp 8343 89
all 8344
imp 8345 89
+ 8178 1
= 8347 5
imp 8348 89
all 8349
imp 8350 89
imp 8351 8233
imp 8346 8352
+ 8195 2402
+ 8354 1
= 8355 17
imp 8356 89
all 8357
imp 8358 89
= 8355 5
imp 8360 89
all 8361
imp 8362 89
imp 108 8363
imp 8359 8364
all 8365
spec 125 8236 1647
spec 8366 571 8367
spec 8353 572 8368
* 563 168
+ 8370 1
= 8371 6675
imp 8372 89
all 8373
imp 8374 89
= 8215 8370
imp 8376 89
all 8377
imp 8378 89
* 918 283
= 8229 8380
imp 8381 89
all 8382
imp 8383 89
+ 8380 1
= 8385 5
imp 8386 89
all 8387
imp 8388 89
imp 8389 8233
imp 8384 8390
* 561 6
spec 8366 8392 8367
spec 8391 571 8393
= 8236 8392
= 8214 1
imp 8396 8233
spec 110 8236 1647
spec 8397 8392 8398
= 1 8370
mulS 561 5
law 8401
refl 8392
law 8403
subst 8400 8392 8236 8402 8404
mp 8395 8399 8405
mp 8379 8394 8406
= 752 563
imp 8408 89
all 8409
imp 8410 89
= 919 918
imp 8412 89
all 8413
imp 8414 89
= 8385 6792
imp 8416 89
all 8417
imp 8418 89
imp 2472 8419
imp 8415 8420
* 2402 17
+ 8422 1
= 8423 6989
imp 8424 89
all 8425
imp 8426 89
imp 108 8427
imp 3683 8428
all 8429
= 2998 112
imp 8431 89
all 8432
imp 8433 89
* 2830 17
+ 8435 1
= 8436 148
imp 8437 89
all 8438
imp 8439 89
imp 108 8440
imp 8434 8441
all 8442
all 8443
spec 157 561 1647
spec 8444 561 8445
spec 8430 6 8446
spec 8421 1 8447
spec 92 561 1647
mp 8411 8448 8449
mp 186 8450 1647
mp 8375 8407 8451
mp 8342 8369 8452
= 572 572
spec 8336 17 1647
mp 8454 8455 8097
intro 8456
mp 8338 8453 8457
mp 8219 8333 8458
mp 8173 8213 8459
= 572 569
= 7990 1
imp 8462 8188
spec 110 572 1647
spec 8463 569 8464
= 1 7971
refl 569
law 8467
subst 8466 569 364 1647 8468
subst 8462 364 569 8469 1647
mp 8461 8465 8470
mp 8169 8460 8471
mp 8163 8164 8472
intro 8473
imp 204 89
spec 559 1 1647
spec 558 5 8476
mp 8475 8477 1647
mp 186 8474 8478
intro 8479
dne 8480
intro 8481
intro 8482
intro 8483
gen 8484
gen 8485
gen 8486
gen 8487
gen 8488
gen 8489
mp 582 8157 8490
intro 8491
imp 2207 89
spec 210 1 1647
spec 209 5 8494
imp 272 264
spec 206 5 1647
spec 8496 1 8497
mp 200 8498 1647
mp 204 8495 8499
imp 1549 121
spec 110 5 1647
spec 8501 1 8502
subst 2207 1 5 1647 2216
mp 104 8503 8504
mp 108 1647 8505
intro 8506
mp 8493 8500 8507
intro 8508
gen 8509
gen 8510
mp 560 8492 8511
intro 8512
+ 5 317
= 8514 127
spec 1265 317 1647
* 5 428
+ 17 8517
= 8518 1
= 25 42
spec 15 5 1647
spec 8520 317 8521
subst 8519 318 127 7936 8522
mp 8515 8516 8523
intro 8524
mp 1267 1647 8525
intro 8526
gen 8527
mp 321 7931 8528
intro 8529
dne 8530
intro 8531
gen 8532
gen 8533
gen 8534
gen 8535
mp 557 8513 8536
intro 8537
s 2382
* 8539 1
* 7291 17
s 8541
= 8540 8542
imp 8543 89
all 8544
imp 8545 89
imp 1567 8546
all 8547
imp 8548 89
all 8549
imp 204 368
imp 229 8551
all 8552
* 6 512
s 8554
* 8555 1
* 2584 17
s 8557
= 8556 8558
imp 8559 89
all 8560
imp 8561 89
imp 423 8562
all 8563
imp 8564 89
all 8565
imp 8566 89
imp 8553 8567
imp 359 8568
spec 442 17 1647
spec 8569 5 8570
mp 493 8571 1647
mp 500 8572 1647
+ 7296 112
= 5 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 7798 8579
imp 8580 89
imp 699 6926
imp 683 8582
all 8583
all 8584
imp 8585 89
imp 8581 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
s 7933
* 427 364
+ 8593 17
* 8592 8594
+ 364 8595
= 8596 462
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 460 8601
imp 8602 89
* 1299 112
s 8604
* 1298 519
+ 8606 127
* 8605 8607
+ 519 8608
= 8609 521
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 518 8614
imp 8615 89
imp 528 8616
imp 511 8617
all 8618
all 8619
imp 8620 89
imp 8603 8621
imp 8622 89
s 308
* 302 127
+ 8625 5
* 8624 8626
+ 127 8627
spec 8589 8628 1647
= 25 427
imp 8630 89
all 8631
imp 8632 89
imp 121 2616
spec 175 5 1647
spec 8634 302 8635
= 128 427
imp 8637 89
all 8638
imp 8639 89
imp 5371 121
imp 2293 8641
spec 3933 112 3934
spec 8642 302 8643
mp 1500 8644 1647
+ 939 1
= 8646 427
imp 8647 89
all 8648
imp 8649 89
= 128 939
imp 8651 89
all 8652
imp 8653 89
= 790 3118
imp 8655 89
all 8656
imp 8657 89
+ 3118 1
= 8659 5
imp 8660 89
all 8661
imp 8662 89
imp 8663 5371
imp 8658 8664
= 2298 17
imp 8666 89
all 8667
imp 8668 89
imp 108 2302
imp 8669 8670
all 8671
spec 125 112 1647
spec 8672 775 8673
spec 8665 302 8674
= 112 775
imp 7661 5371
spec 110 112 1647
spec 8677 775 8678
= 1 939
spec 56 112 1647
refl 775
law 8682
subst 8680 775 112 8681 8683
mp 8676 8679 8684
mp 8654 8675 8685
= 128 127
imp 8687 89
all 8688
imp 8689 89
= 8659 568
imp 8691 89
all 8692
imp 8693 89
imp 5371 8694
imp 2250 8695
= 216 563
imp 8697 89
all 8698
imp 8699 89
+ 719 1
= 8701 6675
imp 8702 89
all 8703
imp 8704 89
imp 108 8705
imp 8700 8706
all 8707
= 8701 148
imp 8709 89
all 8710
imp 8711 89
imp 108 8712
imp 493 8713
all 8714
all 8715
spec 157 51 1647
spec 8716 168 8717
spec 8708 112 8718
spec 8696 112 8719
spec 220 17 1647
mp 2246 8720 8721
spec 92 112 1647
mp 8690 8722 8723
mp 8650 8686 8724
mp 8640 8645 8725
mp 8633 8636 8726
mp 460 1647 8727
* 1 8626
+ 8729 127
* 8730 303
+ 8731 5
= 8628 8732
spec 8598 8730 1647
s 470
* 8735 8594
+ 364 8736
* 1 8594
+ 8738 364
* 8739 428
+ 8740 17
= 8737 8741
s 7799
* 7290 512
+ 8744 5
* 8743 8745
+ 512 8746
* 1 8745
+ 8748 512
* 8749 7291
+ 8750 5
= 8747 8751
all 8752
s 7822
* 1298 17
+ 8755 5
* 8754 8756
+ 17 8757
* 1 8756
+ 8759 17
* 8760 1299
+ 8761 5
= 8758 8762
all 8763
all 8764
spec 455 302 1647
spec 8765 127 8766
spec 8753 5 8767
spec 8742 1 8768
mp 8733 8734 8769
intro 8770
mp 8600 8728 8771
intro 8772
mp 8603 1647 8773
= 7873 8608
imp 8775 89
all 8776
imp 8777 89
= 690 7374
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 7372 8783
imp 8784 89
* 7368 1
= 8786 5
imp 8787 89
all 8788
imp 8789 89
+ 690 5
= 8791 7374
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 7372 8796
imp 8797 89
imp 8790 8798
imp 8785 8799
+ 8744 112
* 8542 8801
* 4624 1
= 8803 5
imp 8804 89
all 8805
imp 8806 89
+ 797 5
= 8808 5933
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 5932 8813
imp 8814 89
imp 8807 8815
imp 5940 8816
all 8817
= 169 4673
imp 8819 89
all 8820
imp 8821 89
+ 4678 17
= 791 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8822 8828
imp 8829 89
* 4673 1
= 8831 5
imp 8832 89
all 8833
imp 8834 89
+ 791 5
= 8836 8823
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8822 8841
imp 8842 89
imp 8835 8843
imp 8830 8844
all 8845
all 8846
= 954 462
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
imp 460 8852
imp 8853 89
+ 954 5
= 8855 462
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 460 8860
imp 8861 89
imp 474 8862
imp 8854 8863
all 8864
all 8865
all 8866
spec 488 512 1647
spec 8867 364 8868
spec 8847 5 8869
spec 8818 1 8870
spec 8800 8802 8871
mp 528 8872 1647
= 7873 8605
imp 8874 89
all 8875
imp 8876 89
* 4691 127
s 8878
= 8786 8879
imp 8880 89
all 8881
imp 8882 89
* 8879 5
= 8786 8884
imp 8885 89
all 8886
imp 8887 89
imp 8883 8888
= 8803 17
imp 8890 89
all 8891
imp 8892 89
= 8803 69
imp 8894 89
all 8895
imp 8896 89
imp 8893 8897
all 8898
spec 249 8539 1647
spec 8899 8542 8900
spec 8889 8801 8901
* 6 519
s 8903
* 8904 1
= 8905 8879
imp 8906 89
all 8907
imp 8908 89
imp 1712 8909
spec 8910 5 1647
mp 511 8911 1647
mp 8877 8902 8912
mp 8778 8873 8913
intro 8914
intro 8915
gen 8916
gen 8917
mp 8620 8774 8918
intro 8919
mp 8623 8629 8920
intro 8921
mp 8591 1647 8922
intro 8923
gen 8924
mp 8550 8573 8925
intro 8926
dne 8927
intro 8928
intro 8929
intro 8930
gen 8931
gen 8932
gen 8933
gen 8934
mp 552 8538 8935
intro 8936
mp 460 1647 1647
intro 8938
intro 8939
mp 468 1647 8940
intro 8941
dne 8942
mp 460 1647 8943
mp 466 1647 1647
intro 8945
intro 8946
mp 468 1647 8947
intro 8948
dne 8949
+ 512 17
= 8951 8574
imp 8952 89
all 8953
imp 8954 89
= 7799 17
imp 8956 89
all 8957
+ 519 112
+ 1304 127
= 8959 8960
imp 8961 89
all 8962
imp 8963 89
* 8 7291
+ 8965 112
= 8951 8966
spec 8962 8 1647
* 18 1299
+ 8969 127
= 6980 8970
* 5 7291
+ 8972 112
= 1 519
refl 512
law 8975
subst 8974 512 8973 1647 8976
* 17 1299
+ 8978 127
+ 8979 1
= 8980 8970
* 1299 5
= 1 8982
refl 7799
law 8984
subst 8983 7799 17 1647 8985
subst 1970 17 7799 8986 1972
+ 8979 8982
= 8988 1
* 127 364
* 1 8990
* 5 8990
* 5 364
+ 8993 112
+ 8992 8994
+ 5 8995
+ 2501 8996
+ 8991 8997
+ 1 8998
= 1 8970
= 8970 1
+ 8992 8993
+ 5 9002
+ 2501 9003
+ 8991 9004
+ 1 9005
+ 9006 112
* 364 512
* 5 9008
* 5 512
* 17 9008
* 17 512
+ 9011 9012
+ 17 9013
+ 9010 9014
+ 9009 9015
+ 5 9016
+ 9017 127
= 9018 1
+ 9005 112
+ 1 9020
+ 9016 127
+ 5 9022
= 9023 8
= 9022 1
+ 9004 112
+ 8991 9026
+ 9015 127
+ 9009 9028
+ 9009 1
= 9029 9030
= 9028 1
+ 9003 112
+ 2501 9033
+ 9014 127
+ 9010 9035
+ 9010 1
= 9036 9037
= 9035 1
+ 9002 112
+ 5 9040
+ 9013 127
+ 17 9042
= 9043 25
+ 9013 1
+ 9012 1
+ 9011 9046
= 9045 9047
* 512 519
* 112 9049
+ 9050 5
+ 9051 1
+ 9050 8
= 9052 9053
all 9054
spec 23 8992 1647
spec 9055 8993 9056
spec 9048 112 9057
refl 9041
law 9059
subst 9044 9040 8995 9058 9060
+ 9014 1
+ 17 9045
= 9062 9063
+ 112 8
= 159 9065
all 9066
spec 23 5 1647
spec 9067 9002 9068
spec 9064 112 9069
subst 9039 9041 8996 9061 9070
refl 9034
law 9072
subst 9038 9033 8996 9071 9073
+ 9015 1
+ 9010 9062
= 9075 9076
* 17 519
+ 9078 5
+ 9079 1
+ 9078 8
= 9080 9081
all 9082
spec 23 2501 1647
spec 9083 9003 9084
spec 9077 112 9085
subst 9032 9034 8997 9074 9086
refl 9027
law 9088
subst 9031 9026 8997 9087 9089
+ 9016 1
+ 9009 9075
= 9091 9092
* 17 9049
+ 9094 5
+ 9095 1
+ 9094 8
= 9096 9097
all 9098
spec 23 8991 1647
spec 9099 9004 9100
spec 9093 112 9101
subst 9025 9027 8998 9090 9102
refl 9021
law 9104
subst 9024 9020 8998 9103 9105
+ 9017 1
+ 5 9091
= 9107 9108
spec 23 1 1647
spec 22 9005 9110
spec 9109 112 9111
subst 9019 9021 8999 9106 9112
= 8970 2425
= 8969 1
+ 8990 364
+ 51 9116
* 13 9117
+ 9008 512
+ 51 9119
* 890 9120
= 9121 1
+ 8991 2501
+ 1 9123
+ 9124 9003
+ 9009 9010
+ 5 9126
+ 9127 9014
= 9128 1
+ 9123 9003
+ 1 9130
+ 9126 9014
+ 5 9132
= 9133 8
+ 9126 1
+ 9009 9037
= 9135 9136
spec 9099 2501 9100
spec 9137 9003 9138
refl 9131
law 9140
subst 9134 9130 9005 9139 9141
+ 9127 1
+ 5 9135
= 9143 9144
spec 22 9123 9110
spec 9145 9003 9146
subst 9129 9131 9006 9142 9147
* 1 9117
* 5 9117
+ 9149 9150
* 5 9120
* 17 9120
+ 9152 9153
= 9154 1
+ 9124 9150
+ 9127 9153
= 9157 9143
= 9153 1
* 5 51
* 5 9116
+ 9160 9161
* 17 51
* 17 9119
+ 9163 9164
= 9165 1
+ 5 9161
+ 17 9164
= 9168 25
+ 9008 1
* 17 9170
+ 9011 70
= 9171 9172
* 112 8
+ 148 238
= 9174 9175
all 9176
spec 74 5 1647
spec 9177 8990 9178
spec 9173 364 9179
refl 9167
law 9181
subst 9169 9161 9002 9180 9182
+ 1 9164
= 9165 9184
spec 53 5 1647
refl 9162
law 9187
subst 9185 9160 5 9186 9188
subst 9166 9167 9003 9183 9189
* 17 216
+ 9163 70
= 9191 9192
spec 9177 51 9178
spec 9193 9116 9194
subst 9159 9162 9003 9190 9195
refl 9156
law 9197
subst 9158 9150 9003 9196 9198
+ 1 9153
= 9154 9200
= 9152 1
* 1 9116
+ 52 9203
* 5 9119
+ 9160 9205
= 9206 1
+ 1 9203
+ 5 9205
= 9209 8
* 5 9170
+ 9009 59
= 9211 9212
spec 74 1 1647
spec 73 8990 9214
spec 9213 364 9215
refl 9208
law 9217
subst 9210 9203 9123 9216 9218
+ 1 9205
= 9206 9220
spec 53 1 1647
refl 9204
law 9223
subst 9221 52 1 9222 9224
subst 9207 9208 9124 9219 9225
* 5 216
+ 9160 59
= 9227 9228
spec 73 51 9214
spec 9229 9116 9230
subst 9202 9204 9124 9226 9231
refl 9151
law 9233
subst 9201 9149 9124 9232 9234
subst 9155 9156 9125 9199 9235
* 890 1
+ 59 70
= 9237 9238
spec 80 1 1647
spec 79 5 9240
spec 9239 9117 9241
subst 9122 9151 9125 9236 9242
subst 9122 9125 9006 9148 9243
* 13 7291
* 890 1299
= 9246 9237
= 1299 1
+ 9116 51
+ 9119 51
= 9250 1
+ 51 364
+ 8990 9252
+ 9008 216
+ 51 9170
= 9254 9255
+ 9049 8
+ 9049 1
+ 5 9258
= 9257 9259
all 9260
spec 34 8990 1647
spec 9261 51 9262
spec 9256 364 9263
+ 364 51
+ 8990 9265
+ 512 51
+ 9008 9267
= 9268 9170
spec 5375 51 5376
refl 9266
law 9271
subst 9269 9265 9252 9270 9272
+ 9119 1
+ 9008 2298
= 9274 9275
+ 9049 5
+ 9277 1
= 9278 9257
all 9279
spec 23 8990 1647
spec 9280 364 9281
spec 9276 51 9282
subst 9251 9266 9253 9273 9283
subst 9251 9253 9117 9264 9284
s 9116
= 1 9250
+ 9116 0
s 9288
+ 9119 0
s 9290
= 9291 193
add0 9116
law 9293
refl 9289
law 9295
subst 9292 9288 9116 9294 9296
addS 9116 0
law 9298
subst 9251 9289 9286 9297 9299
refl 9249
law 9301
subst 9287 9249 9286 9300 9302
= 1299 193
= 1298 1
+ 51 127
* 9306 364
* 9252 512
= 9308 1
+ 364 8990
spec 5375 8990 5376
+ 3118 8990
+ 5812 9008
+ 1 9008
= 9313 9314
spec 56 364 1647
refl 9312
law 9317
subst 9315 3118 364 9316 9318
* 9252 1
+ 55 5464
= 9320 9321
spec 4337 127 4338
spec 9322 364 9323
subst 9309 9312 9310 9319 9324
subst 9309 9310 9116 9311 9325
* 1 512
= 1298 9327
= 563 1
+ 127 51
= 790 2428
spec 15 127 1647
spec 9331 51 9332
= 1 9265
= 9265 1
+ 127 0
s 9336
+ 364 0
s 9338
= 9339 193
add0 127
law 9341
refl 9337
law 9343
subst 9340 9336 127 9342 9344
addS 127 0
law 9346
subst 9335 9337 561 9345 9347
refl 9330
law 9349
subst 9334 9330 561 9348 9350
subst 9329 9330 9306 9333 9351
refl 7290
law 9353
subst 9328 561 9306 9352 9354
subst 9305 9307 9116 9326 9355
refl 7291
law 9357
subst 9304 7290 9116 9356 9358
subst 9248 9286 9249 9303 9359
subst 9248 9249 9117 9285 9360
refl 9245
law 9362
subst 9247 7291 9117 9361 9363
= 8969 1304
spec 8520 1 8521
refl 8965
law 9367
subst 9365 8 13 9366 9368
subst 9115 9245 9118 9364 9369
subst 9115 9118 9006 9244 9370
refl 8966
law 9372
subst 9114 8965 9006 9371 9373
subst 9001 9007 8999 9113 9374
subst 9000 8966 8999 9375 9373
+ 8996 9124
+ 9012 127
+ 9011 9378
+ 17 9379
+ 9380 9127
= 9381 1
+ 2501 8995
+ 8991 9383
+ 1 9384
+ 5 9385
+ 9010 9379
+ 9009 9387
+ 5 9388
+ 17 9389
= 9390 1
+ 5 9384
+ 1 9392
+ 17 9388
+ 5 9394
= 9395 8
= 9394 1
+ 5 9383
+ 8991 9398
+ 17 9387
+ 9009 9400
= 9401 9030
+ 17 9037
+ 9010 25
= 9403 9404
+ 5 113
= 9065 9406
all 9407
spec 34 5 1647
spec 9408 2501 9409
spec 9405 8995 9410
refl 9399
law 9412
subst 9402 9398 8997 9411 9413
+ 17 9030
+ 9009 25
= 9415 9416
spec 9408 8991 9409
spec 9417 9383 9418
subst 9397 9399 8998 9414 9419
refl 9393
law 9421
subst 9396 9392 8998 9420 9422
spec 9408 1 9409
spec 32 9384 9424
subst 9391 9393 8999 9423 9425
+ 8995 9124
+ 5 9427
+ 9379 9127
+ 17 9429
= 9430 25
= 9429 1
+ 2501 8994
+ 8991 9433
+ 1 9434
+ 8992 9435
+ 9010 9378
+ 9009 9437
+ 5 9438
+ 9011 9439
= 9440 1
+ 8992 9434
+ 1 9442
+ 9011 9438
+ 5 9444
= 9445 8
= 9444 1
+ 8992 9433
+ 8991 9448
+ 9011 9437
+ 9009 9450
= 9451 9030
+ 9011 9037
+ 9011 1
+ 9010 9454
= 9453 9455
+ 9050 1
+ 5 9457
= 9053 9458
all 9459
spec 34 8992 1647
spec 9460 2501 9461
spec 9456 8994 9462
refl 9449
law 9464
subst 9452 9448 9383 9463 9465
+ 9011 9030
+ 9009 9454
= 9467 9468
spec 9460 8991 9461
spec 9469 9433 9470
subst 9447 9449 9384 9466 9471
refl 9443
law 9473
subst 9446 9442 9384 9472 9474
+ 9011 8
+ 5 9454
= 9476 9477
spec 9460 1 9461
spec 9478 9434 9479
subst 9441 9443 9385 9475 9480
+ 8994 9124
+ 8992 9482
+ 9378 9127
+ 9011 9484
= 9485 9454
= 9484 1
+ 2501 112
+ 8991 9488
+ 1 9489
+ 8993 9490
+ 9010 127
+ 9009 9492
+ 5 9493
+ 9012 9494
= 9495 1
+ 8993 9489
+ 1 9497
+ 9012 9493
+ 5 9499
= 9500 8
= 9499 1
+ 8993 9488
+ 8991 9503
+ 9012 9492
+ 9009 9505
= 9506 9030
+ 9012 9037
+ 9010 9046
= 9508 9509
* 112 519
+ 9511 8
+ 9511 1
+ 5 9513
= 9512 9514
all 9515
spec 34 8993 1647
spec 9516 2501 9517
spec 9510 112 9518
refl 9504
law 9520
subst 9507 9503 9433 9519 9521
+ 9012 9030
+ 9009 9046
= 9523 9524
spec 9516 8991 9517
spec 9525 9488 9526
subst 9502 9504 9434 9522 9527
refl 9498
law 9529
subst 9501 9497 9434 9528 9530
+ 9012 8
+ 5 9046
= 9532 9533
spec 9516 1 9517
spec 9534 9489 9535
subst 9496 9498 9435 9531 9536
+ 112 9124
+ 8993 9538
+ 127 9127
+ 9012 9540
= 9541 9046
= 9540 1
+ 112 9123
+ 1 9544
+ 127 9126
+ 5 9546
= 9547 8
= 9546 1
+ 112 2501
+ 8991 9550
+ 127 9010
+ 9009 9552
= 9553 9030
= 128 2425
spec 15 112 1647
spec 9555 2501 9556
refl 9551
law 9558
subst 9554 9550 9488 9557 9559
+ 127 9030
+ 9009 128
= 9561 9562
+ 364 8
+ 5 790
= 9564 9565
all 9566
spec 34 112 1647
spec 9567 8991 9568
spec 9563 2501 9569
subst 9549 9551 9489 9560 9570
refl 9545
law 9572
subst 9548 9544 9489 9571 9573
+ 127 8
+ 5 128
= 9575 9576
spec 9567 1 9568
spec 9577 9123 9578
subst 9543 9545 9490 9574 9579
refl 9539
law 9581
subst 9542 9538 9490 9580 9582
+ 9378 1
+ 9012 128
= 9584 9585
+ 9511 5
+ 9587 1
= 9588 9512
all 9589
spec 23 8993 1647
spec 9590 112 9591
spec 9586 9124 9592
subst 9487 9539 9491 9583 9593
subst 9487 9491 9435 9537 9594
refl 9483
law 9596
subst 9486 9482 9435 9595 9597
+ 9379 1
+ 9011 9584
= 9599 9600
spec 9055 8994 9056
spec 9601 9124 9602
subst 9432 9483 9436 9598 9603
subst 9432 9436 9385 9481 9604
refl 9428
law 9606
subst 9431 9427 9385 9605 9607
+ 9380 1
+ 17 9599
= 9609 9610
spec 9067 8995 9068
spec 9611 9124 9612
subst 9382 9428 9386 9608 9613
subst 9382 9386 8999 9426 9614
+ 8996 7799
+ 9380 8982
= 9617 9609
= 8982 1
* 9117 1
* 9120 5
= 9621 1
* 9116 1
+ 55 9623
* 9119 5
+ 1278 9625
= 9626 1
+ 1 9623
+ 5 9625
= 9629 8
= 9625 1
* 8990 1
+ 9632 5464
* 9008 5
+ 9634 1766
= 9635 1
+ 8991 5464
+ 9009 1766
= 9638 9030
= 5493 9327
spec 66 364 1647
spec 9640 1 9641
refl 9637
law 9643
subst 9639 5464 2501 9642 9644
+ 1 1766
= 9635 9646
= 9634 1
* 127 2501
* 364 9010
= 9650 1
* 1871 364
* 8993 1
* 5 5464
= 9653 9654
spec 86 1 1647
spec 85 127 9656
spec 9655 364 9657
* 1677 364
* 1727 512
= 9660 9327
= 5464 2501
spec 66 127 1647
spec 9662 1 9663
refl 9659
law 9665
subst 9661 1677 1871 9664 9666
= 1 9660
* 1727 1
* 364 59
= 9669 9670
* 1766 1
* 512 59
= 9672 9673
all 9674
spec 86 127 1647
spec 9675 1 9676
spec 9671 364 9677
subst 9668 9659 9649 9678 9666
subst 9651 9659 9652 9667 9679
subst 9651 9652 8991 9658 9680
* 127 5464
* 364 1766
= 9683 5464
refl 9682
law 9685
subst 9684 5464 2501 9642 9686
* 9008 1
* 364 5493
= 9688 9689
spec 9675 364 9676
spec 9690 1 9691
subst 9648 9682 9649 9687 9692
subst 9648 9649 8991 9681 9693
refl 9633
law 9695
subst 9647 9632 8991 9694 9696
subst 9636 9637 9123 9645 9697
* 9119 1
+ 9688 5493
= 9699 9700
* 9277 1
* 9049 1
+ 9703 59
= 9702 9704
all 9705
spec 80 8990 1647
spec 9706 364 9707
spec 9701 1 9708
subst 9631 9633 9123 9698 9709
refl 9628
law 9711
subst 9630 9623 9123 9710 9712
+ 1 9625
= 9626 9714
spec 56 1 1647
refl 9624
law 9717
subst 9715 55 1 9716 9718
subst 9627 9628 9124 9713 9719
* 9120 1
+ 55 9699
= 9721 9722
spec 4337 9116 4338
spec 9723 1 9724
subst 9622 9624 9124 9720 9725
= 8982 64
subst 9727 7291 9117 9361 8985
subst 9619 9620 9124 9726 9728
refl 9616
law 9730
subst 9618 7799 9124 9729 9731
+ 1 8982
= 8988 9733
= 8979 1
= 8979 2425
= 8978 1
= 8978 70
refl 8972
law 9739
subst 9738 7291 9117 9361 9740
subst 9737 9150 9003 9196 9741
refl 8973
law 9743
subst 9736 8972 9003 9742 9744
subst 9735 9033 8996 9071 9745
+ 8973 7799
refl 9747
law 9748
subst 9734 8973 8996 9746 9749
subst 8989 9616 9377 9732 9750
subst 8989 9377 8999 9615 9751
subst 8989 8999 8966 9376 9752
subst 8981 7799 17 8987 9753
subst 8971 8973 512 8977 9754
mp 8967 8968 9755
intro 9756
mp 8964 1647 9757
intro 9758
gen 9759
mp 8958 1647 9760
intro 9761
dne 9762
mp 8955 1647 9763
intro 9764
gen 9765
mp 465 8950 9766
intro 9767
dne 9768
mp 479 8944 9769
intro 9770
intro 9771
intro 9772
gen 9773
gen 9774
gen 9775
gen 9776
gen 9777
mp 489 8937 9778
intro 9779
* 666 1533
+ 112 9781
= 9782 1
* 5 112
* 1 9784
* 17 112
* 1 9786
* 112 112
* 17 9788
* 1 9789
+ 17 9786
+ 5 9791
+ 9790 9792
+ 9787 9793
+ 9785 9794
+ 64 9795
* 5 1533
+ 9797 112
* 9798 561
+ 9799 17
= 1 9800
= 9800 1
+ 9790 9791
+ 9787 9803
+ 9785 9804
+ 64 9805
+ 9806 5
* 17 127
* 5 9808
* 112 127
* 5 9810
* 127 127
* 112 9812
* 5 9813
+ 112 9810
+ 9814 9815
+ 9811 9816
+ 9809 9817
+ 5332 9818
+ 9819 17
= 9820 1
+ 9805 5
+ 64 9822
+ 9818 17
+ 5332 9824
+ 5332 1
= 9825 9826
= 9824 1
+ 9804 5
+ 9785 9829
+ 9817 17
+ 9809 9831
+ 9809 1
= 9832 9833
= 9831 1
+ 9803 5
+ 9787 9836
+ 9816 17
+ 9811 9838
+ 9811 1
= 9839 9840
= 9838 1
+ 9791 5
+ 9790 9843
+ 9815 17
+ 9814 9845
+ 9814 1
= 9846 9847
= 9845 1
+ 5 9786
+ 17 9850
+ 112 25
+ 17 113
= 9852 9853
all 9577
spec 34 17 1647
spec 9855 5 9856
spec 9854 9786 9857
+ 9786 5
+ 17 9859
+ 9810 17
+ 112 9861
= 9862 113
+ 9810 1
+ 1 9810
= 9864 9865
spec 15 9786 1647
spec 9866 5 9867
refl 9860
law 9869
subst 9863 9859 9850 9868 9870
+ 9815 1
+ 112 9864
= 9872 9873
+ 6779 1
= 9875 9575
all 9876
spec 23 17 1647
spec 9877 9786 9878
spec 9874 5 9879
subst 9849 9860 9851 9871 9880
subst 9849 9851 9792 9858 9881
refl 9844
law 9883
subst 9848 9843 9792 9882 9884
+ 9816 1
+ 9814 9872
= 9886 9887
* 364 364
* 127 9889
* 17 9890
+ 9891 5
+ 9892 1
+ 9891 8
= 9893 9894
all 9895
spec 23 9790 1647
spec 9896 9791 9897
spec 9888 5 9898
subst 9842 9844 9793 9885 9899
refl 9837
law 9901
subst 9841 9836 9793 9900 9902
+ 9817 1
+ 9811 9886
= 9904 9905
* 17 8990
+ 9907 5
+ 9908 1
+ 9907 8
= 9909 9910
all 9911
spec 23 9787 1647
spec 9912 9803 9913
spec 9906 5 9914
subst 9835 9837 9794 9903 9915
refl 9830
law 9917
subst 9834 9829 9794 9916 9918
+ 9818 1
+ 9809 9904
= 9920 9921
* 112 364
* 17 9923
+ 9924 5
+ 9925 1
+ 9924 8
= 9926 9927
all 9928
spec 23 9785 1647
spec 9929 9804 9930
spec 9922 5 9931
subst 9828 9830 9795 9919 9932
refl 9823
law 9934
subst 9827 9822 9795 9933 9935
+ 9819 1
+ 5332 9920
= 9937 9938
+ 9859 1
+ 9786 8
= 9940 9941
all 9942
spec 23 64 1647
spec 9943 9805 9944
spec 9939 5 9945
subst 9821 9823 9796 9936 9946
= 9800 42
= 9799 1
+ 9787 17
+ 64 9950
* 9951 5912
+ 9811 112
+ 5332 9953
* 9954 9306
= 9955 1
+ 64 9785
+ 9957 9804
+ 5332 9809
+ 9959 1
+ 5332 9833
= 9960 9961
spec 9943 9785 9944
spec 9962 9804 9963
* 64 5912
* 9950 5912
+ 9965 9966
* 5332 9306
* 9953 9306
+ 9968 9969
= 9970 1
+ 9957 9966
+ 9959 9969
= 9973 9960
= 9969 1
+ 9787 9790
+ 9976 9791
+ 9811 9814
+ 9978 1
+ 9811 9847
= 9979 9980
spec 9912 9790 9913
spec 9981 9791 9982
* 9787 5912
* 17 5912
+ 9984 9985
* 9811 9306
* 112 9306
+ 9987 9988
= 9989 1
+ 9976 9985
+ 9978 9988
= 9992 9979
= 9988 1
+ 9163 9786
* 112 51
+ 9996 9810
= 9997 9865
spec 53 17 1647
refl 9995
law 10000
subst 9998 9163 17 9999 10001
* 112 216
+ 9996 238
= 10003 10004
= 5469 5474
all 10006
spec 74 17 1647
spec 10007 51 10008
spec 10005 112 10009
subst 9994 9995 9791 10002 10010
refl 9991
law 10012
subst 9993 9985 9791 10011 10013
+ 1 9988
= 9989 10015
= 9987 1
* 9787 51
* 9787 112
+ 10018 10019
* 9811 51
* 9811 127
+ 10021 10022
= 10023 1
+ 9787 10019
+ 9811 10022
= 10026 9840
= 10022 1
* 9786 112
* 1 10029
* 9810 127
* 5 10031
= 10032 59
* 9810 1
* 112 1677
= 10034 10035
* 1542 1
* 127 59
= 10037 10038
all 10039
spec 86 17 1647
spec 10040 112 10041
spec 10036 112 10042
refl 10030
law 10044
subst 10033 10029 9789 10043 10045
* 9811 1
* 5 10034
= 10047 10048
spec 85 9786 9656
spec 10049 112 10050
subst 10028 10030 9790 10046 10051
refl 10025
law 10053
subst 10027 10019 9790 10052 10054
+ 1 10022
= 10023 10056
spec 53 9787 1647
refl 10020
law 10059
subst 10057 10018 9787 10058 10060
subst 10024 10025 9976 10055 10061
* 9811 216
+ 10021 10047
= 10063 10064
* 9907 8
* 9907 5
* 9907 1
+ 10067 10068
= 10066 10069
all 10070
spec 74 9787 1647
spec 10071 51 10072
spec 10065 112 10073
subst 10017 10020 9976 10062 10074
refl 9986
law 10076
subst 10016 9984 9976 10075 10077
subst 9990 9991 9977 10014 10078
* 9953 1
+ 10047 238
= 10080 10081
* 9908 1
+ 10068 59
= 10083 10084
all 10085
spec 80 9787 1647
spec 10086 17 10087
spec 10082 5912 10088
subst 9975 9986 9977 10079 10089
subst 9975 9977 9804 9983 10090
refl 9972
law 10092
subst 9974 9966 9804 10091 10093
+ 1 9969
= 9970 10095
= 9968 1
* 64 51
* 64 112
+ 10098 10099
* 5332 51
* 5332 127
+ 10101 10102
= 10103 1
+ 64 10099
+ 5332 10102
= 10106 9826
* 5332 1
* 5 70
= 10108 10109
spec 85 5 9656
spec 10110 112 10111
refl 10105
law 10113
subst 10107 10099 9785 10112 10114
+ 1 10102
= 10103 10116
spec 53 64 1647
refl 10100
law 10119
subst 10117 10098 64 10118 10120
subst 10104 10105 9957 10115 10121
* 5332 216
+ 10101 10108
= 10123 10124
* 9786 8
* 9786 5
* 9786 1
+ 10127 10128
= 10126 10129
all 10130
spec 74 64 1647
spec 10131 51 10132
spec 10125 112 10133
subst 10097 10100 9957 10122 10134
refl 9967
law 10136
subst 10096 9965 9957 10135 10137
subst 9971 9972 9958 10094 10138
* 9954 1
+ 10108 10080
= 10140 10141
* 9859 1
+ 10128 59
= 10143 10144
all 10145
spec 80 64 1647
spec 10146 9950 10147
spec 10142 5912 10148
subst 9956 9967 9958 10139 10149
subst 9956 9958 9806 9964 10150
* 9951 283
* 9954 561
= 10153 10140
= 561 1
+ 112 51
spec 9555 51 9556
= 1 9330
= 9330 1
+ 112 0
s 10160
= 9337 193
add0 112
law 10163
refl 10161
law 10165
subst 10162 10160 112 10164 10166
addS 112 0
law 10168
subst 10159 10161 283 10167 10169
refl 10156
law 10171
subst 10158 10156 283 10170 10172
subst 10155 10156 5912 10157 10173
refl 10152
law 10175
subst 10154 283 5912 10174 10176
* 1 561
= 9799 10178
= 9798 1
+ 64 9787
+ 10181 17
+ 5332 9811
+ 10183 1
+ 5332 9840
= 10184 10185
spec 9943 9787 9944
spec 10186 17 10187
= 9798 6980
= 9797 1
* 1 9850
* 5 25
+ 5332 59
= 10192 10193
spec 73 5 9214
spec 10194 9786 10195
= 9797 59
= 1533 1
= 1533 42
spec 1872 17 1873
refl 445
law 10201
subst 10199 348 9786 10200 10202
subst 10198 9859 9850 9868 10203
refl 448
law 10205
subst 10197 445 9850 10204 10206
subst 10190 10191 10181 10196 10207
refl 449
law 10209
subst 10189 448 10181 10208 10210
subst 10180 10182 9951 10188 10211
refl 450
law 10213
subst 10179 449 9951 10212 10214
subst 9949 10152 9952 10177 10215
subst 9949 9952 9806 10151 10216
refl 451
law 10218
subst 9948 450 9806 10217 10219
subst 9802 9807 9796 9947 10220
subst 9801 451 9796 10221 10219
+ 9790 9850
+ 9787 10223
+ 9785 10224
+ 64 10225
+ 17 10226
+ 17 9810
+ 9814 10228
+ 9811 10229
+ 9809 10230
+ 5332 10231
+ 112 10232
= 10233 1
+ 17 10225
+ 64 10235
+ 112 10231
+ 5332 10237
= 10238 9826
= 10237 1
+ 17 10224
+ 9785 10241
+ 112 10230
+ 9809 10243
= 10244 9833
= 10243 1
+ 17 10223
+ 9787 10247
+ 112 10229
+ 9811 10249
= 10250 9840
= 10249 1
+ 9790 9851
+ 112 10228
+ 9814 10254
= 10255 9847
refl 10253
law 10257
subst 10256 9851 9792 9858 10258
+ 112 9847
+ 9814 113
= 10260 10261
spec 9855 9790 9856
spec 10262 9850 10263
subst 10252 10253 9793 10259 10264
refl 10248
law 10266
subst 10251 10247 9793 10265 10267
+ 112 9840
+ 9811 113
= 10269 10270
spec 9855 9787 9856
spec 10271 10223 10272
subst 10246 10248 9794 10268 10273
refl 10242
law 10275
subst 10245 10241 9794 10274 10276
+ 112 9833
+ 9809 113
= 10278 10279
spec 9855 9785 9856
spec 10280 10224 10281
subst 10240 10242 9795 10277 10282
refl 10236
law 10284
subst 10239 10235 9795 10283 10285
+ 112 9826
+ 5332 113
= 10287 10288
spec 9855 64 9856
spec 10289 10225 10290
subst 10234 10236 9796 10286 10291
= 9782 113
= 9781 1
+ 1 1869
+ 51 10295
* 10296 9850
* 5 127
+ 5 10298
+ 51 10299
* 10300 10228
= 10301 1
+ 9785 9976
+ 64 10303
+ 9850 10304
+ 9809 9978
+ 5332 10306
+ 10228 10307
= 10308 1
+ 9790 9786
+ 9787 10310
+ 9785 10311
+ 64 10312
+ 5 10313
+ 9814 9810
+ 9811 10315
+ 9809 10316
+ 5332 10317
+ 17 10318
= 10319 1
+ 5 10312
+ 64 10321
+ 17 10317
+ 5332 10323
= 10324 9826
= 10323 1
+ 5 10311
+ 9785 10327
+ 17 10316
+ 9809 10329
= 10330 9833
= 10329 1
+ 5 10310
+ 9787 10333
+ 17 10315
+ 9811 10335
= 10336 9840
+ 17 9847
+ 9814 25
= 10338 10339
spec 9408 9790 9409
spec 10340 9786 10341
refl 10334
law 10343
subst 10337 10333 10223 10342 10344
+ 17 9840
+ 9811 25
= 10346 10347
spec 9408 9787 9409
spec 10348 10310 10349
subst 10332 10334 10224 10345 10350
refl 10328
law 10352
subst 10331 10327 10224 10351 10353
+ 17 9833
+ 9809 25
= 10355 10356
spec 9408 9785 9409
spec 10357 10311 10358
subst 10326 10328 10225 10354 10359
refl 10322
law 10361
subst 10325 10321 10225 10360 10362
+ 17 9826
+ 5332 25
= 10364 10365
spec 9408 64 9409
spec 10366 10312 10367
subst 10320 10322 10226 10363 10368
+ 9786 10304
+ 5 10370
+ 9810 10307
+ 17 10372
= 10373 25
= 10372 1
+ 9786 10303
+ 64 10376
+ 9810 10306
+ 5332 10378
= 10379 9826
= 10378 1
+ 9786 9976
+ 9785 10382
+ 9810 9978
+ 9809 10384
= 10385 9833
= 10384 1
+ 9786 9790
+ 9787 10388
+ 9810 9814
+ 9811 10390
= 10391 9840
spec 9866 9790 9867
refl 10389
law 10394
subst 10392 10388 10310 10393 10395
+ 9810 9840
+ 9811 9864
= 10397 10398
+ 8990 8
+ 8990 1
+ 5 10401
= 10400 10402
all 10403
spec 34 9786 1647
spec 10404 9787 10405
spec 10399 9790 10406
subst 10387 10389 10311 10396 10407
refl 10383
law 10409
subst 10386 10382 10311 10408 10410
+ 9810 9833
+ 9809 9864
= 10412 10413
spec 10404 9785 10405
spec 10414 9976 10415
subst 10381 10383 10312 10411 10416
refl 10377
law 10418
subst 10380 10376 10312 10417 10419
+ 9810 9826
+ 5332 9864
= 10421 10422
spec 10404 64 10405
spec 10423 10303 10424
subst 10375 10377 10313 10420 10425
refl 10371
law 10427
subst 10374 10370 10313 10426 10428
+ 10228 1
+ 17 9864
= 10430 10431
spec 9067 9786 9068
spec 10432 10304 10433
subst 10309 10371 10314 10429 10434
subst 10309 10314 10226 10369 10435
* 51 9850
* 10295 9850
+ 10437 10438
* 51 10228
* 10299 10228
+ 10440 10441
= 10442 1
+ 9850 10438
+ 10228 10441
= 10445 10430
= 10441 1
+ 9785 9790
+ 10181 10448
+ 9809 9814
+ 10183 10450
= 10451 1
+ 9787 10448
+ 64 10453
+ 9811 10450
+ 5332 10455
= 10456 9826
+ 9811 9833
+ 9809 9840
= 10458 10459
+ 9907 1
+ 5 10461
= 9910 10462
all 10463
spec 34 9787 1647
spec 10464 9785 10465
spec 10460 9790 10466
refl 10454
law 10468
subst 10457 10453 10303 10467 10469
spec 10186 10448 10187
subst 10452 10454 10304 10470 10471
* 1869 9850
+ 10191 10473
* 5 10228
* 10298 10228
+ 10475 10476
= 10477 1
+ 10181 10473
+ 10183 10476
= 10480 10184
= 10476 1
* 1869 5
* 1869 9786
+ 10483 10484
* 10298 17
* 10298 9810
+ 10486 10487
= 10488 1
+ 9785 10484
+ 9809 10487
= 10491 9833
= 10487 1
* 112 9786
* 1 10494
* 127 9810
* 5 10496
= 10497 59
= 10496 1
* 348 112
* 1532 127
= 10501 1871
refl 10500
law 10503
subst 10502 348 9786 10200 10504
= 1 10501
* 1532 1
* 127 238
= 10507 10508
all 9671
spec 86 112 1647
spec 10510 17 10511
spec 10509 112 10512
subst 10506 10500 10494 10513 10504
subst 10499 10500 10029 10505 10514
subst 10499 10029 9789 10043 10515
refl 10495
law 10517
subst 10498 10494 9789 10516 10518
* 10298 1
* 5 1677
= 10520 10521
spec 85 112 9656
spec 10522 9786 10523
subst 10493 10495 9790 10519 10524
refl 10490
law 10526
subst 10492 10484 9790 10525 10527
+ 1 10487
= 10488 10529
= 10486 1
* 1 148
* 5 146
= 10533 59
spec 1872 5 1873
refl 10532
law 10536
subst 10534 148 9784 10535 10537
spec 10522 5 10523
subst 10531 10532 9785 10538 10539
refl 10485
law 10541
subst 10530 10483 9785 10540 10542
subst 10489 10490 10448 10528 10543
* 10298 25
+ 10486 10520
= 10545 10546
* 17 364
* 10548 8
* 10548 5
* 10548 1
+ 10550 10551
= 10549 10552
all 10553
spec 74 1869 1647
spec 10554 5 10555
spec 10547 9786 10556
subst 10482 10485 10448 10544 10557
refl 10479
law 10559
subst 10481 10473 10448 10558 10560
+ 1 10476
= 10477 10562
refl 10474
law 10564
subst 10563 10191 10181 10196 10565
subst 10478 10479 10449 10561 10566
* 10299 1
+ 59 10520
= 10568 10569
spec 79 1869 9240
spec 10570 9850 10571
subst 10447 10474 10449 10567 10572
subst 10447 10449 10304 10472 10573
refl 10444
law 10575
subst 10446 10438 10304 10574 10576
+ 1 10441
= 10442 10578
= 10440 1
* 51 9786
+ 1278 10581
* 51 9810
+ 719 10583
= 10584 1
+ 5 10581
+ 17 10583
= 10587 25
spec 56 9786 1647
refl 10586
law 10590
subst 10588 10581 9786 10589 10591
+ 1 10583
= 10584 10593
spec 56 5 1647
refl 10582
law 10596
subst 10594 1278 5 10595 10597
subst 10585 10586 9850 10592 10598
* 51 25
+ 719 55
= 10600 10601
spec 5622 5 5623
spec 10602 9786 10603
subst 10580 10582 9850 10599 10604
refl 10439
law 10606
subst 10579 10437 9850 10605 10607
subst 10443 10444 10305 10577 10608
* 10300 1
+ 55 10568
= 10610 10611
spec 4337 10295 4338
spec 10612 9850 10613
subst 10302 10439 10305 10609 10614
subst 10302 10305 10226 10436 10615
* 10296 445
* 10300 1533
= 10618 10610
refl 10617
law 10620
subst 10619 445 9850 10204 10621
* 1 1533
= 9781 10623
= 666 1
+ 10295 51
+ 10299 51
= 10627 1
+ 51 1869
+ 1 10629
+ 5 216
= 10631 5538
spec 34 1 1647
spec 33 51 10633
spec 10632 1869 10634
+ 1869 51
+ 1 10636
+ 10298 51
+ 5 10638
= 10639 8
+ 10298 1
+ 1 10298
= 10641 10642
spec 15 1869 1647
spec 10643 51 10644
refl 10637
law 10646
subst 10640 10636 10629 10645 10647
+ 10299 1
+ 5 10641
= 10649 10650
spec 22 1869 9110
spec 10651 51 10652
subst 10628 10637 10630 10648 10653
subst 10628 10630 10296 10635 10654
s 10295
= 1 10627
+ 10295 0
s 10658
+ 10299 0
s 10660
= 10661 193
add0 10295
law 10663
refl 10659
law 10665
subst 10662 10658 10295 10664 10666
addS 10295 0
law 10668
subst 10628 10659 10656 10667 10669
refl 10626
law 10671
subst 10657 10626 10656 10670 10672
= 666 193
= 568 1
* 5912 1
* 9306 5
= 10677 1
+ 55 238
+ 1278 1542
= 10680 1
+ 1 238
+ 5 1542
= 10683 8
refl 10682
law 10685
subst 10684 238 1869 1874 10686
+ 1 1542
= 10680 10688
refl 10679
law 10690
subst 10689 55 1 9716 10691
subst 10681 10682 10295 10687 10692
* 9306 1
+ 55 1677
= 10694 10695
spec 4337 112 4338
spec 10696 1 10697
subst 10678 10679 10295 10693 10698
= 568 64
refl 288
law 10701
subst 10700 283 5912 10174 10702
subst 10675 10676 10295 10699 10703
refl 444
law 10705
subst 10674 288 10295 10704 10706
subst 10625 10656 10626 10673 10707
subst 10625 10626 10296 10655 10708
refl 446
law 10710
subst 10624 444 10296 10709 10711
subst 10294 10617 10297 10622 10712
subst 10294 10297 10226 10616 10713
refl 447
law 10715
subst 10293 446 10226 10714 10716
subst 9783 10227 9796 10292 10717
subst 9783 9796 451 10222 10718
gen 10719
gen 10720
gen 10721
gen 10722
mp 456 9780 10723
intro 10724
imp 423 8546
all 10726
imp 10727 89
all 10728
imp 10729 89
imp 204 10730
all 10731
spec 10731 1 1647
spec 92 1 1647
mp 92 10733 10734
intro 10735
imp 287 8546
all 10737
imp 10738 89
all 10739
imp 10740 89
imp 379 10741
imp 10731 10742
all 10743
= 7 0
imp 10745 89
all 10746
imp 10747 89
imp 10748 434
all 10749
imp 10750 89
all 10751
imp 10752 89
imp 97 10753
ind 10731
s 2316
* 10756 1
* 303 0
s 10758
= 10757 10759
imp 10760 89
all 10761
imp 10762 89
imp 10748 10763
all 10764
spec 10751 0 1647
spec 181 1 1647
imp 97 186
imp 7196 10768
= 665 17
imp 10770 89
all 10771
imp 10772 89
imp 108 2472
imp 10773 10774
all 10775
spec 125 193 1647
spec 10776 0 10777
spec 10769 1 10778
mp 10748 10779 1647
mp 97 10780 1959
mp 180 10767 10781
intro 10782
dne 10783
intro 10784
gen 10785
mp 10765 10766 10786
intro 10787
intro 10788
mp 10754 10755 10789
spec 7758 5 7759
mp 102 10791 7761
mp 379 10792 1647
mp 204 1647 10793
* 1299 17
s 10795
= 8556 10796
imp 10797 89
all 10798
imp 10799 89
imp 4456 10800
all 10801
imp 10802 89
all 10803
imp 10804 89
* 384 5
= 10806 8743
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
= 169 112
imp 10813 89
all 10814
imp 10815 89
= 113 112
imp 10817 89
all 10818
imp 10819 89
* 514 5
= 10821 8754
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 1567 10828
imp 8690 10829
imp 7320 10830
imp 1708 10831
imp 2306 7363
imp 229 10833
all 10834
* 685 5
s 8786
= 10836 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 379 10844
imp 1267 10845
imp 10835 10846
imp 1747 10847
all 10848
= 59 690
imp 10850 89
all 10851
imp 10852 89
imp 363 10853
imp 229 10854
all 10855
* 4708 5
* 7529 1
s 10858
= 10857 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
imp 10865 89
imp 379 10866
imp 375 10867
imp 10856 10868
imp 3555 10869
all 10870
all 10871
spec 400 112 1647
spec 10872 17 10873
spec 10849 17 10874
spec 10832 5 10875
mp 359 10876 1647
mp 371 10877 1647
spec 92 17 1647
mp 10820 10878 10879
mp 10816 10880 1647
= 7 563
imp 10882 89
all 10883
imp 10884 89
* 4691 17
s 10886
= 8905 10887
imp 10888 89
all 10889
imp 10890 89
imp 10885 10891
all 10892
imp 10893 89
all 10894
imp 10895 89
= 7 918
imp 10897 89
all 10898
imp 10899 89
* 7585 1
* 4940 17
s 10902
= 10901 10903
imp 10904 89
all 10905
imp 10906 89
imp 10900 10907
all 10908
imp 10909 89
all 10910
imp 10911 89
* 127 10887
+ 10913 17
* 4691 10914
s 10915
= 8905 10916
imp 10917 89
all 10918
imp 10919 89
imp 10885 10920
all 10921
* 17 8743
+ 10923 1
spec 10910 10924 1647
* 4708 1
= 10926 5
imp 10927 89
all 10928
imp 10929 89
s 8982
* 8605 10931
* 112 10931
+ 10933 5
* 1299 10934
s 10935
= 1 10916
* 4691 1
s 10938
* 127 10939
+ 10940 1
* 4691 10941
s 10942
* 8879 10939
= 10943 10944
* 4940 1
s 10946
* 5 10947
+ 10948 1
* 4940 10949
s 10950
* 4940 5
s 10952
* 10953 10947
= 10951 10954
all 10955
spec 411 1299 1647
spec 10956 112 10957
spec 10945 5 10958
refl 10936
law 10960
subst 10937 10936 10932 10959 10961
imp 1904 89
* 8879 10887
= 8905 10964
imp 10965 89
all 10966
imp 10967 89
* 4940 364
s 10969
= 10926 10970
imp 10971 89
all 10972
imp 10973 89
* 10970 5
= 10926 10975
imp 10976 89
all 10977
imp 10978 89
imp 10974 10979
= 8831 17
imp 10981 89
all 10982
imp 10983 89
= 8831 69
imp 10985 89
all 10986
imp 10987 89
imp 10984 10988
all 10989
* 193 512
s 10991
spec 249 10992 1647
spec 10990 8605 10993
spec 10980 10931 10994
= 10901 10970
imp 10996 89
all 10997
imp 10998 89
imp 1712 10999
spec 11000 1 1647
spec 209 127 8494
spec 252 1 1647
spec 251 127 11003
mp 10885 11004 1647
mp 2734 11002 11005
mp 10963 11006 1647
mp 1541 11001 11007
mp 8909 10995 11008
mp 10968 1647 11009
intro 11010
* 4940 112
s 11012
* 10970 11013
= 10901 11014
imp 11015 89
all 11016
imp 11017 89
subst 2207 1 127 1647 2216
* 925 1
= 11020 5
imp 11021 89
all 11022
imp 11023 89
* 10931 8605
= 1 10964
* 8879 1
* 1 8879
= 11027 11028
spec 66 8605 1647
spec 11029 10931 11030
refl 10932
law 11032
subst 11026 10932 11025 11031 11033
* 1132 1
= 11035 10887
imp 11036 89
all 11037
imp 11038 89
= 11020 11013
imp 11040 89
all 11041
imp 11042 89
* 11013 5
= 11020 11044
imp 11045 89
all 11046
imp 11047 89
imp 11043 11048
* 2750 1
= 11050 17
imp 11051 89
all 11052
imp 11053 89
= 11050 69
imp 11055 89
all 11056
imp 11057 89
imp 11054 11058
all 11059
* 561 512
s 11061
spec 249 11062 1647
spec 11060 10931 11063
spec 11049 8605 11064
* 11062 17
= 11066 10931
spec 11037 17 1647
mp 11067 11068 1647
intro 11069
mp 11039 11065 11070
subst 11024 11025 10932 11034 11071
subst 11018 127 1 11019 11072
mp 10968 1647 11073
intro 11074
mp 10963 11011 11075
intro 11076
dne 11077
subst 10930 10932 10936 10962 11078
intro 11079
gen 11080
mp 10922 10925 11081
intro 11082
mp 10912 1647 11083
intro 11084
gen 11085
mp 10809 1647 11086
intro 11087
dne 11088
mp 10896 1647 11089
intro 11090
gen 11091
mp 10812 10881 11092
intro 11093
dne 11094
mp 10805 1647 11095
intro 11096
gen 11097
mp 10729 10794 11098
intro 11099
dne 11100
intro 11101
intro 11102
gen 11103
mp 10744 10790 11104
mp 10732 10736 11105
intro 11106
intro 11107
gen 11108
gen 11109
mp 443 10725 11110
intro 11111
s 148
* 17 11113
+ 11114 5
* 112 11115
s 11116
= 11117 1
* 17 17
* 5 11119
* 1 11120
+ 1918 5332
+ 11121 11122
+ 51 11123
s 348
* 11125 11113
= 1 11126
= 11126 1
+ 51 5332
+ 51 1918
* 11129 11130
+ 51 9786
+ 51 9784
* 11132 11133
= 11134 1
+ 11121 5332
+ 11130 11136
* 5 9789
+ 11138 9786
+ 11133 11139
= 11140 1
+ 1918 11136
+ 51 11142
+ 9784 11139
+ 51 11144
= 11145 216
+ 11138 1
+ 9784 11147
+ 9784 1
+ 11138 11149
= 11148 11150
+ 9808 8
+ 9808 1
+ 5 11153
= 11152 11154
all 11155
spec 34 1918 1647
spec 11156 11121 11157
spec 11151 5332 11158
refl 11143
law 11160
subst 11146 11142 11123 11159 11161
+ 11133 1
+ 51 11149
= 11163 11164
spec 5540 1918 5541
spec 11165 11136 11166
subst 11141 11143 11124 11162 11167
* 51 11130
* 5332 11130
+ 11169 11170
* 51 11133
* 9786 11133
+ 11172 11173
= 11174 1
+ 11130 11170
+ 11133 11173
= 11177 11163
= 11173 1
+ 5332 11121
+ 9786 1
+ 1 9786
= 11181 11182
spec 15 5332 1647
spec 11183 11121 11184
* 5332 1918
+ 10101 11186
* 9786 51
* 9786 9784
+ 11188 11189
= 11190 1
+ 5332 11186
+ 9786 11189
= 11193 11181
= 11189 1
* 1 11119
* 5 11196
* 5 9788
* 17 11198
= 11199 1
* 64 11119
spec 10110 11119 10111
* 59 11119
* 69 9788
* 1 9788
= 11204 11205
= 70 1918
spec 66 5 1647
spec 11207 1 11208
refl 11203
law 11210
subst 11206 59 64 11209 11211
= 1 11204
* 148 1
* 112 59
= 11214 11215
all 11216
spec 86 5 1647
spec 11217 1 11218
spec 84 11119 11219
subst 11213 11203 11197 11220 11211
subst 11200 11203 11201 11212 11221
subst 11200 11201 11121 11202 11222
* 17 1918
* 5 11224
* 112 9784
* 17 11226
= 11227 70
= 11226 1
* 1918 17
* 9784 1
* 5 238
= 11231 11232
spec 85 17 9656
spec 11233 17 11234
* 70 17
* 148 112
= 11237 1869
spec 5334 1 5335
refl 11236
law 11240
subst 11238 70 1918 11239 11241
= 1 11237
spec 10040 1 10041
spec 11216 17 11244
subst 11243 11236 11224 11245 11241
subst 11229 11236 11230 11242 11246
subst 11229 11230 11196 11235 11247
refl 11225
law 11249
subst 11228 11224 11196 11248 11250
* 17 238
= 10128 11252
spec 11217 17 11218
spec 11253 1918 11254
subst 11195 11225 11197 11251 11255
subst 11195 11197 11121 11223 11256
refl 11192
law 11258
subst 11194 11186 11121 11257 11259
+ 1 11189
= 11190 11261
spec 53 5332 1647
refl 11187
law 11264
subst 11262 10101 5332 11263 11265
subst 11191 11192 11180 11260 11266
* 9786 216
+ 11188 10128
= 11268 11269
* 9810 8
* 9810 5
+ 11272 10034
= 11271 11273
all 11274
spec 74 5332 1647
spec 11275 51 11276
spec 11270 1918 11277
subst 11179 11187 11180 11267 11278
subst 11179 11180 11136 11185 11279
refl 11176
law 11281
subst 11178 11170 11136 11280 11282
+ 1 11173
= 11174 11284
= 11172 1
* 51 1918
+ 4315 11287
* 51 9784
+ 4315 11289
= 11290 1
+ 51 11287
+ 51 11289
= 11293 216
spec 56 1918 1647
refl 11292
law 11296
subst 11294 11287 1918 11295 11297
+ 1 11289
= 11290 11299
refl 11288
law 11301
subst 11300 4315 51 4320 11302
subst 11291 11292 11130 11298 11303
spec 5618 1918 5624
subst 11286 11288 11130 11304 11305
refl 11171
law 11307
subst 11285 11169 11130 11306 11308
subst 11175 11176 11137 11283 11309
* 11132 1
+ 55 10128
= 11311 11312
spec 4337 5332 4338
spec 11313 11130 11314
subst 11135 11171 11137 11310 11315
subst 11135 11137 11124 11168 11316
* 11129 402
* 11132 11113
= 11319 11311
= 11113 1
+ 1918 51
+ 1 9784
= 11149 11323
spec 15 1918 1647
spec 11324 51 11325
s 1918
+ 9784 51
= 1 11328
= 11328 1
+ 1918 0
s 11331
+ 9784 0
s 11333
= 11334 193
add0 1918
law 11336
refl 11332
law 11338
subst 11335 11331 1918 11337 11339
addS 1918 0
law 11341
subst 11330 11332 11327 11340 11342
refl 11322
law 11344
subst 11329 11322 11327 11343 11345
= 11113 193
refl 402
law 11348
subst 11347 70 1918 11239 11349
subst 11321 11327 11322 11346 11350
subst 11321 11322 11130 11326 11351
refl 11318
law 11353
subst 11320 402 11130 11352 11354
* 1 11113
= 11126 11356
= 11125 1
+ 5332 51
spec 11183 51 11184
s 5332
+ 9786 51
= 1 11362
= 11362 1
+ 5332 0
s 11365
+ 9786 0
s 11367
= 11368 193
add0 5332
law 11370
refl 11366
law 11372
subst 11369 11365 5332 11371 11373
addS 5332 0
law 11375
subst 11364 11366 11361 11374 11376
refl 11359
law 11378
subst 11363 11359 11361 11377 11379
= 11125 193
refl 407
law 11382
subst 11381 69 5332 5336 11383
subst 11358 11361 11359 11380 11384
subst 11358 11359 11129 11360 11385
refl 408
law 11387
subst 11357 407 11129 11386 11388
subst 11128 11318 11131 11355 11389
subst 11128 11131 11124 11317 11390
subst 11127 408 11124 11391 11388
+ 11123 51
+ 9784 9786
+ 11138 11394
+ 11395 51
= 11396 1
+ 51 11122
+ 11121 11398
+ 11138 216
+ 51 11147
= 11400 11401
* 17 9813
+ 11403 8
+ 11403 1
+ 5 11405
= 11404 11406
all 11407
spec 34 11121 1647
spec 11408 51 11409
spec 11402 11122 11410
+ 11122 51
+ 11121 11412
+ 11394 51
+ 11138 11414
= 11415 11147
= 11414 1
+ 1918 11129
+ 9784 216
= 11419 11164
spec 11156 51 11157
spec 11420 5332 11421
+ 1918 11359
+ 9784 11362
= 11424 11149
refl 11423
law 11426
subst 11425 11359 11129 11360 11427
+ 11394 1
+ 9784 11181
= 11429 11430
+ 9808 5
+ 11432 1
= 11433 11152
all 11434
spec 23 1918 1647
spec 11435 5332 11436
spec 11431 51 11437
subst 11417 11423 11418 11428 11438
subst 11417 11418 11398 11422 11439
refl 11413
law 11441
subst 11416 11412 11398 11440 11442
+ 11395 1
+ 11138 11429
= 11444 11445
+ 11403 5
+ 11447 1
= 11448 11404
all 11449
spec 23 11121 1647
spec 11450 11122 11451
spec 11446 51 11452
subst 11397 11413 11399 11443 11453
subst 11397 11399 11124 11411 11454
s 11123
= 1 11396
+ 11123 0
s 11458
+ 11395 0
s 11460
= 11461 193
add0 11123
law 11463
refl 11459
law 11465
subst 11462 11458 11123 11464 11466
addS 11123 0
law 11468
subst 11397 11459 11456 11467 11469
refl 11393
law 11471
subst 11457 11393 11456 11470 11472
= 11117 193
= 11116 1
* 1 5332
+ 11476 5
+ 1 11477
* 17 11478
* 5 9786
+ 11480 17
+ 5 11481
* 112 11482
= 11483 1
* 17 11477
+ 70 11485
* 112 11481
+ 148 11487
= 11488 1
+ 1918 11485
+ 9784 11487
= 11491 11149
= 11487 1
* 17 11476
+ 11494 69
* 112 11480
+ 11496 348
= 11497 1
+ 11121 69
+ 11138 348
= 11500 11147
refl 11499
law 11502
subst 11501 69 5332 5336 11503
+ 1 348
= 11497 11505
= 11496 1
* 17 5332
* 1 11508
* 5 10494
= 11510 59
= 10494 1
* 5332 17
spec 11253 17 11254
* 69 17
= 10500 1869
refl 11515
law 11517
subst 11516 69 5332 5336 11518
= 1 10500
* 348 1
* 112 70
= 11521 11522
spec 10040 5 10041
spec 11523 17 11524
subst 11520 11515 11508 11525 11518
subst 11512 11515 11513 11519 11526
subst 11512 11513 11120 11514 11527
refl 11509
law 11529
subst 11511 11508 11120 11528 11530
* 1918 5332
spec 11233 5332 11234
* 70 5332
* 148 9786
= 11535 9787
refl 11534
law 11537
subst 11536 70 1918 11239 11538
= 1 11535
spec 11216 5332 11244
subst 11540 11534 11494 11541 11538
subst 11507 11534 11532 11539 11542
subst 11507 11532 11509 11533 11543
subst 11507 11509 11121 11531 11544
refl 11495
law 11546
subst 11506 11494 11121 11545 11547
subst 11498 11499 11136 11504 11548
+ 11480 1
* 112 11550
+ 11496 238
= 11551 11552
spec 10007 11476 10008
spec 11553 5 11554
subst 11493 11495 11136 11549 11555
refl 11490
law 11557
subst 11492 11485 11136 11556 11558
+ 1 11487
= 11488 11560
refl 11486
law 11562
subst 11561 70 1918 11239 11563
subst 11489 11490 11142 11559 11564
spec 10007 1 10008
spec 9176 11477 11566
subst 11484 11486 11142 11565 11567
subst 11484 11142 11123 11159 11568
= 11116 238
= 11115 1
+ 11477 1
+ 11481 5
= 11573 1
+ 11476 13
+ 11480 8
+ 5 11550
= 11576 11577
* 17 9810
+ 11579 8
+ 11579 1
+ 5 11581
= 11580 11582
all 11583
spec 34 11476 1647
spec 11584 1 11585
spec 11578 5 11586
+ 11476 8
+ 11480 18
= 11589 11550
refl 11588
law 11591
subst 11590 8 13 9366 11592
+ 11481 1
+ 11480 25
= 11594 11595
+ 11579 5
+ 11597 1
= 11598 11580
all 11599
spec 23 11476 1647
spec 11600 5 11601
spec 11596 1 11602
subst 11574 11588 11575 11593 11603
subst 11574 11575 11478 11587 11604
= 11115 13
= 11114 1
* 5 11130
* 17 11133
= 11609 1
+ 5 11476
spec 8520 11476 8521
* 5 1918
+ 9160 11613
* 17 9784
+ 9163 11615
= 11616 1
+ 5 11613
+ 17 11615
= 11619 25
= 11615 1
* 64 17
spec 10110 17 10111
* 59 17
* 69 112
= 11625 1869
refl 11624
law 11627
subst 11626 59 64 11209 11628
= 1 11625
spec 84 17 11219
subst 11630 11624 11613 11631 11628
subst 11621 11624 11622 11629 11632
subst 11621 11622 11476 11623 11633
refl 11618
law 11635
subst 11620 11613 11476 11634 11636
+ 1 11615
= 11616 11638
refl 11614
law 11640
subst 11639 9160 5 9186 11641
subst 11617 11618 11611 11637 11642
spec 9193 1918 9194
subst 11610 11614 11611 11643 11644
subst 11610 11611 11477 11612 11645
= 11114 70
refl 403
law 11648
subst 11647 402 11130 11352 11649
subst 11607 11608 11477 11646 11650
refl 404
law 11652
subst 11606 403 11477 11651 11653
subst 11571 11572 11478 11605 11654
refl 405
law 11656
subst 11570 404 11478 11655 11657
subst 11475 11479 11123 11569 11658
refl 406
law 11660
subst 11474 405 11123 11659 11661
subst 11118 11456 11393 11473 11662
subst 11118 11393 11124 11455 11663
subst 11118 11124 408 11392 11664
gen 11665
gen 11666
gen 11667
mp 412 11112 11668
intro 11669
* 2584 5
* 11062 1
s 11672
= 11671 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
= 58 364
imp 11681 89
all 11682
spec 7319 193 1647
spec 220 1 1647
mp 220 11684 11685
imp 635 186
imp 7158 11687
spec 10776 17 10777
spec 11688 112 11689
+ 193 5
= 11691 17
spec 421 5 1647
+ 6 17
= 11694 1
+ 51 13
+ 168 5
= 1 11697
= 11697 1
+ 51 17
+ 11700 5
= 11701 1
+ 51 18
= 11703 216
refl 5538
law 11705
subst 11704 8 13 9366 11706
+ 11700 1
+ 51 25
= 11708 11709
spec 5540 5 5541
spec 11710 1 11711
subst 11702 5538 11696 11707 11712
= 11697 13
= 168 1
+ 5 51
spec 8520 51 8521
+ 17 51
= 1 11718
= 11718 1
+ 5 0
s 11721
+ 17 0
s 11723
= 11724 193
add0 5
law 11726
refl 11722
law 11728
subst 11725 11721 5 11727 11729
addS 5 0
law 11731
subst 11720 11722 6 11730 11732
refl 11716
law 11734
subst 11719 11716 6 11733 11735
subst 11715 11716 4333 11717 11736
refl 7
law 11738
subst 11714 6 4333 11737 11739
subst 11699 5537 11696 11713 11740
subst 11698 7 11696 11741 11739
+ 216 5
spec 5540 1 5541
spec 5539 5 11744
= 11694 42
= 6 1
+ 1 51
spec 15 1 1647
spec 14 51 11749
= 1 11716
= 11716 1
s 1881
= 11722 193
add0 1
law 11755
refl 11753
law 11757
subst 11754 1881 1 11756 11758
addS 1 0
law 11760
subst 11752 11753 193 11759 11761
refl 11748
law 11763
subst 11751 11748 193 11762 11764
subst 11747 11748 216 11750 11765
refl 11691
law 11767
subst 11746 193 216 11766 11768
subst 11695 11743 11696 11745 11769
subst 11695 11696 7 11742 11770
subst 11695 7 17 1647 11771
mp 11692 11693 11772
intro 11773
mp 423 11690 11774
mp 2582 11775 1647
mp 1567 11686 11776
* 7474 5
s 11035
= 11778 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
* 2584 1
* 2583 2583
* 2583 11788
s 11789
= 11787 11790
imp 11791 89
all 11792
= 216 2583
imp 11794 89
all 11795
imp 11796 89
spec 346 380 1647
= 216 568
imp 11799 89
all 11800
imp 11801 89
imp 229 11802
imp 2250 11803
spec 236 168 1647
spec 11804 364 11805
mp 2246 11806 8721
mp 1747 11807 1647
mp 11797 11798 11808
* 832 5
s 11020
= 11810 11811
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
* 561 17
* 561 7473
* 11819 11820
+ 11821 5
* 7474 11822
= 11823 11779
imp 11824 89
all 11825
imp 11826 89
* 283 2583
* 2342 11828
+ 11829 1
spec 11816 11830 1647
* 2584 11830
* 11062 11829
s 11833
= 11832 11834
spec 11825 11829 1647
= 11823 1
* 2584 11829
+ 11838 11787
* 7474 11821
+ 11840 11778
= 11841 1
+ 11838 11790
* 7473 7473
* 7473 11844
s 11845
+ 11840 11846
= 11847 1
* 513 11829
s 11849
+ 11838 11850
* 7367 11821
s 11852
+ 11840 11853
= 11854 1
+ 2584 513
* 11856 11829
s 11857
+ 7474 7367
* 11859 11821
s 11860
* 1 11821
s 11862
= 11861 11863
= 1 1132
= 1132 1
+ 283 168
* 11867 512
s 11868
+ 561 283
* 11870 519
s 11871
= 11872 1
+ 2583 513
s 11874
= 1 11859
+ 7474 1
+ 7473 1
s 11878
= 11877 11879
spec 11 2583 1647
spec 11880 513 11881
refl 11856
law 11883
subst 11876 11856 11875 11882 11884
= 11872 193
* 11870 1
+ 571 288
= 11887 11888
+ 563 5
* 11890 1
+ 7974 59
= 11891 11892
all 11893
spec 80 283 1647
spec 11894 168 11895
spec 11889 512 11896
refl 11869
law 11898
subst 11886 11868 11874 11897 11899
subst 11873 11875 11856 11885 11900
* 1 519
s 11902
= 1132 11903
+ 283 17
s 11905
= 1 11870
addS 283 17
law 11908
refl 11867
law 11910
subst 11907 11867 11906 11909 11911
= 563 193
+ 561 112
= 1 11914
refl 11905
law 11916
subst 11915 11905 127 1647 11917
refl 561
law 11919
subst 11913 127 11905 11918 11920
subst 9329 11906 11867 11912 11921
refl 11062
law 11923
subst 11904 561 11867 11922 11924
subst 11866 11869 11856 11901 11925
subst 11865 11062 11856 11926 11924
refl 11858
law 11928
subst 11864 11856 11062 11927 11929
+ 11838 11849
s 11931
+ 11840 11852
s 11933
= 11934 193
= 1 11860
* 11859 1
* 7474 1
* 7367 1
+ 11938 11939
= 11937 11940
+ 832 5
* 11942 1
* 832 1
+ 11944 59
= 11943 11945
all 11946
spec 80 2584 1647
spec 11947 513 11948
spec 11941 11829 11949
refl 11857
law 11951
subst 11936 11857 11931 11950 11952
refl 11932
law 11954
subst 11935 11931 11857 11953 11955
addS 11838 11849
law 11957
subst 11855 11932 11858 11956 11958
subst 11855 11858 11834 11930 11959
+ 11840 193
= 11847 11961
= 1 11852
= 11852 1
* 168 2342
* 512 11828
* 11965 11966
* 519 11820
* 1 11968
= 11969 11845
* 283 11819
= 1 11971
= 11971 1
* 283 2328
* 283 17
* 561 11975
= 11976 571
refl 11974
law 11978
subst 11977 2328 512 1647 11979
+ 11480 9784
+ 5332 11981
+ 5 11982
= 1 11976
= 11976 1
+ 5 5332
* 5912 11986
* 9306 9791
= 11988 1
+ 11986 11981
+ 9791 1
+ 17 11181
= 11991 11992
spec 9067 5332 9068
spec 11993 11981 11994
* 51 11986
* 112 11986
+ 11996 11997
* 51 9791
* 127 9791
+ 11999 12000
= 12001 1
+ 11986 11997
+ 9791 12000
= 12004 11991
= 12000 1
+ 9784 11480
+ 1 9808
= 11153 12008
spec 15 9784 1647
spec 12009 11480 12010
* 112 5332
+ 148 12012
* 127 9786
+ 146 12014
= 12015 1
+ 9784 12012
+ 9808 12014
= 12018 11153
= 12014 1
* 5 348
* 17 1532
= 12022 70
refl 12021
law 12024
subst 12023 348 9786 10200 12025
* 9784 17
* 9808 1
* 17 1677
= 12028 12029
spec 11217 112 11218
spec 12030 17 12031
* 148 17
* 146 112
= 12034 1869
refl 12033
law 12036
subst 12035 148 9784 10535 12037
= 1 12034
* 146 1
* 127 70
= 12040 12041
spec 10510 5 10511
spec 12042 17 12043
subst 12039 12033 12012 12044 12037
subst 12020 12033 12027 12038 12045
subst 12020 12027 12021 12032 12046
subst 12020 12021 11480 12026 12047
refl 12017
law 12049
subst 12019 12012 11480 12048 12050
+ 1 12014
= 12015 12052
refl 12013
law 12054
subst 12053 148 9784 10535 12055
subst 12016 12017 12007 12051 12056
* 127 25
+ 146 1677
= 12058 12059
* 364 8
+ 1727 5464
= 12061 12062
all 12063
spec 74 112 1647
spec 12064 5 12065
spec 12060 5332 12066
subst 12006 12013 12007 12057 12067
subst 12006 12007 11981 12011 12068
refl 12003
law 12070
subst 12005 11997 11981 12069 12071
+ 1 12000
= 12001 12073
= 11999 1
* 51 5332
+ 1278 12076
+ 719 10581
= 12078 1
+ 5 12076
+ 17 10581
= 12081 25
spec 56 5332 1647
refl 12080
law 12084
subst 12082 12076 5332 12083 12085
+ 1 10581
= 12078 12087
refl 12077
law 12089
subst 12088 1278 5 10595 12090
subst 12079 12080 11986 12086 12091
spec 10602 5332 10603
subst 12075 12077 11986 12092 12093
refl 11998
law 12095
subst 12074 11996 11986 12094 12096
subst 12002 12003 11990 12072 12097
spec 10696 11986 10697
subst 11989 11998 11990 12098 12099
subst 11989 11990 11983 11995 12100
* 5912 2328
* 9306 11975
= 12103 10694
= 11975 1
* 11700 5
* 5912 17
= 12107 1
+ 1278 69
+ 719 348
= 12110 1
+ 5 69
+ 17 348
= 12113 25
refl 12112
law 12115
subst 12114 69 5332 5336 12116
= 12110 11505
refl 12109
law 12119
subst 12118 1278 5 10595 12120
subst 12111 12112 11986 12117 12121
= 10676 10679
spec 4337 17 4338
spec 12123 5 12124
subst 12108 12109 11986 12122 12125
= 11975 1918
= 283 1
spec 6981 51 6982
= 1 10156
= 10156 1
= 10161 193
add0 17
law 12133
refl 11724
law 12135
subst 12132 11723 17 12134 12136
addS 17 0
law 12138
subst 12131 11724 168 12137 12139
refl 11718
law 12141
subst 12130 11718 168 12140 12142
subst 12128 11718 11700 12129 12143
refl 2328
law 12145
subst 12127 168 11700 12144 12146
subst 12105 12106 11986 12126 12147
refl 12102
law 12149
subst 12104 2328 11986 12148 12150
* 1 11975
= 11976 12152
subst 12153 283 5912 10174 11979
subst 11985 12102 11987 12151 12154
subst 11985 11987 11983 12101 12155
subst 11984 11974 11983 12156 11979
+ 5 9784
* 11700 12158
+ 17 9808
* 5912 12160
= 12161 1
+ 5332 11480
+ 12158 12163
+ 9786 11579
+ 12160 12165
= 12166 1
+ 9784 12163
+ 5 12168
+ 9808 12165
+ 17 12170
= 12171 25
= 12170 1
+ 5332 12007
+ 9808 11579
+ 9786 12175
= 12176 11181
refl 12174
law 12178
subst 12177 12007 11981 12011 12179
+ 9808 11181
+ 9786 11153
= 12181 12182
+ 9923 8
+ 9923 1
+ 5 12185
= 12184 12186
all 12187
spec 34 9784 1647
spec 12188 5332 12189
spec 12183 11480 12190
subst 12173 12174 11982 12180 12191
refl 12169
law 12193
subst 12172 12168 11982 12192 12194
+ 12160 1
+ 17 11153
= 12196 12197
spec 9067 9784 9068
spec 12198 12163 12199
subst 12167 12169 11983 12195 12200
* 51 12158
* 17 12158
+ 12202 12203
* 51 12160
* 112 12160
+ 12205 12206
= 12207 1
+ 12158 12203
+ 12160 12206
= 12210 12196
= 12206 1
+ 69 11615
* 112 9808
+ 348 12214
= 12215 1
+ 5332 11615
+ 9786 12214
= 12218 11181
= 12214 1
* 5332 112
spec 11253 112 11254
* 348 127
= 12223 1871
refl 11625
law 12225
subst 12224 69 5332 5336 12226
= 1 12223
spec 11523 112 11524
subst 12228 11625 11615 12229 12226
subst 12220 11625 12221 12227 12230
subst 12220 12221 11480 12222 12231
refl 12217
law 12233
subst 12219 11615 11480 12232 12234
+ 1 12214
= 12215 12236
refl 12213
law 12238
subst 12237 69 5332 5336 12239
subst 12216 12217 12163 12235 12240
* 112 25
+ 348 238
= 12242 12243
spec 10007 5 10008
spec 12244 9784 12245
subst 12212 12213 12163 12241 12246
refl 12209
law 12248
subst 12211 12203 12163 12247 12249
+ 1 12206
= 12207 12251
= 12205 1
+ 1278 11289
* 51 9808
+ 719 12255
= 12256 1
+ 5 11289
+ 17 12255
= 12259 25
spec 56 9784 1647
refl 12258
law 12262
subst 12260 11289 9784 12261 12263
+ 1 12255
= 12256 12265
refl 12254
law 12267
subst 12266 1278 5 10595 12268
subst 12257 12258 12158 12264 12269
spec 10602 9784 10603
subst 12253 12254 12158 12270 12271
refl 12204
law 12273
subst 12252 12202 12158 12272 12274
subst 12208 12209 12164 12250 12275
spec 12123 12158 12124
subst 12162 12204 12164 12276 12277
subst 12162 12164 11983 12201 12278
* 11700 2342
* 5912 11819
= 12281 10676
= 11819 1
* 5912 5
* 9306 17
= 12285 1
+ 1278 148
+ 719 146
= 12288 1
+ 5 148
+ 17 146
= 12291 25
refl 12290
law 12293
subst 12292 148 9784 10535 12294
+ 1 146
= 12288 12296
refl 12287
law 12298
subst 12297 1278 5 10595 12299
subst 12289 12290 12158 12295 12300
spec 10696 5 10697
subst 12286 12287 12158 12301 12302
= 11819 1918
refl 2342
law 12305
subst 12304 283 5912 10174 12306
subst 12283 12284 12158 12303 12307
refl 12280
law 12309
subst 12282 2342 12158 12308 12310
* 1 11819
= 11971 12312
refl 11965
law 12314
subst 12313 168 11700 12144 12315
subst 11973 12280 12159 12311 12316
subst 11973 12159 11983 12279 12317
subst 11973 11983 11974 12157 12318
subst 11973 11974 2583 11980 12319
subst 11972 11965 2583 12320 12315
* 7473 1
= 12322 11845
= 1 11968
= 11968 1
* 512 283
* 12326 2583
* 519 561
* 12328 7473
* 1 7473
= 12329 12330
* 519 1
= 12332 11902
spec 66 512 1647
spec 12333 283 12334
refl 12327
law 12336
subst 12331 12326 2583 12335 12337
= 1 12329
* 12328 1
* 519 571
= 12340 12341
* 2118 1
* 690 59
= 12343 12344
all 12345
spec 86 512 1647
spec 12346 283 12347
spec 12342 2583 12348
subst 12339 12327 11966 12349 12337
subst 12325 12327 11788 12338 12350
refl 11966
law 12352
subst 12324 11966 11788 12351 12353
refl 11789
law 12355
subst 12323 11788 11966 12354 12356
subst 11970 2583 11965 12321 12357
* 11819 1
* 7367 12359
* 11971 12332
= 12360 12361
* 4623 59
* 690 1
* 568 12364
= 12363 12365
all 12366
* 7970 59
* 6675 70
= 12368 12369
all 12370
all 12371
spec 354 168 1647
spec 12372 512 12373
spec 12367 2342 12374
spec 12362 11828 12375
subst 11964 11967 11789 12358 12376
refl 11849
law 12378
subst 11963 11849 11789 12377 12379
refl 11843
law 12381
subst 11962 11789 11849 12380 12382
subst 11848 11851 11834 11960 12383
+ 11840 1
= 11841 12385
refl 11839
law 12387
subst 12386 11787 11790 1647 12388
subst 11842 11843 11834 12384 12389
+ 11821 1
* 7474 12391
+ 11840 11938
= 12392 12393
* 832 8
+ 11810 11944
= 12395 12396
all 12397
spec 74 2584 1647
spec 12398 11829 12399
spec 12394 1 12400
subst 11837 11839 11834 12390 12401
mp 11835 11836 12402
intro 12403
mp 11827 11831 12404
intro 12405
mp 11818 1647 12406
intro 12407
gen 12408
mp 11793 11809 12409
intro 12410
dne 12411
mp 11786 1647 12412
intro 12413
gen 12414
mp 11683 11777 12415
intro 12416
dne 12417
mp 11680 1647 12418
intro 12419
gen 12420
mp 378 1647 12421
intro 12422
dne 12423
intro 12424
intro 12425
intro 12426
intro 12427
gen 12428
gen 12429
gen 12430
gen 12431
mp 401 11670 12432
intro 12433
* 1532 69
= 12435 1
* 112 83
* 112 69
* 127 12438
= 12439 1
* 112 10109
* 146 148
= 1 12442
spec 12042 70 12043
refl 350
law 12445
subst 12443 350 12441 12444 12446
= 12439 1677
= 12438 1
* 17 148
= 1 12450
= 12450 1
= 12450 70
refl 10109
law 12454
subst 12453 70 1918 11239 12455
subst 12452 11613 11476 11634 12456
subst 12451 10109 11476 12457 12455
* 17 64
= 12012 1
* 1 69
= 12021 59
refl 12461
law 12463
subst 12462 69 5332 5336 12464
* 1918 5
spec 11233 5 11234
* 70 5
= 12033 1918
refl 12468
law 12470
subst 12469 70 1918 11239 12471
= 1 12033
spec 11216 5 11244
subst 12473 12468 12459 12474 12471
subst 12460 12468 12466 12472 12475
subst 12460 12466 12461 12467 12476
subst 12460 12461 11476 12465 12477
= 12438 238
refl 83
law 12480
subst 12479 59 64 11209 12481
subst 12449 12459 11476 12478 12482
subst 12449 11476 10109 12458 12483
refl 12437
law 12485
subst 12448 83 10109 12484 12486
subst 12440 12441 350 12447 12487
spec 10509 59 10512
subst 12436 12437 350 12488 12489
gen 12490
gen 12491
gen 12492
gen 12493
mp 355 12434 12494
intro 12495
spec 337 1 1647
mp 229 12497 1647
* 17 11119
s 12499
= 2331 12500
imp 12501 89
all 12502
imp 12503 89
s 59
* 6 12505
= 12506 341
spec 12502 12505 1647
s 64
* 193 12509
* 1 1
* 1 12511
s 12512
= 12510 12513
subst 4105 5 193 1647 4309
* 6 5
s 12516
* 4290 12517
= 12518 1
+ 12511 12512
+ 12511 12520
+ 12511 12521
+ 1 12522
+ 1 12523
+ 1 12524
+ 51 12525
+ 51 12526
* 193 193
* 193 12528
s 12529
* 6 6
* 6 12531
s 12532
= 1 12533
= 12533 1
+ 12526 51
+ 339 340
+ 339 12537
+ 339 12538
+ 5 12539
+ 5 12540
+ 5 12541
+ 51 12542
+ 12543 51
= 12544 1
+ 12525 51
+ 51 12546
+ 12542 51
+ 51 12548
= 12549 216
= 12548 1
+ 51 12524
+ 1 12552
spec 10632 12524 10634
+ 12524 51
+ 1 12555
+ 12541 51
+ 5 12557
= 12558 8
= 12557 1
+ 51 12523
+ 1 12561
spec 10632 12523 10634
+ 12523 51
+ 1 12564
+ 12540 51
+ 5 12566
= 12567 8
= 12566 1
+ 51 12522
+ 1 12570
spec 10632 12522 10634
+ 12522 51
+ 1 12573
+ 12539 51
+ 5 12575
= 12576 8
= 12575 1
+ 51 12521
+ 12511 12579
+ 339 216
+ 339 1
+ 51 12582
= 12581 12583
+ 11119 8
+ 11119 1
+ 5 12586
= 12585 12587
all 12588
spec 34 12511 1647
spec 12589 51 12590
spec 12584 12521 12591
+ 12521 51
+ 12511 12593
+ 12538 51
+ 339 12595
= 12596 12582
= 12595 1
+ 51 12520
+ 12511 12599
spec 12584 12520 12591
+ 12520 51
+ 12511 12602
+ 12537 51
+ 339 12604
= 12605 12582
= 12604 1
+ 51 12512
+ 12511 12608
spec 12584 12512 12591
+ 12512 51
+ 12511 12611
+ 340 51
+ 339 12613
= 12614 12582
+ 340 1
+ 1 340
= 12616 12617
spec 15 12512 1647
spec 12618 51 12619
refl 12612
law 12621
subst 12615 12611 12608 12620 12622
+ 12537 1
+ 339 12616
= 12624 12625
+ 11119 5
+ 12627 1
= 12628 12585
all 12629
spec 23 12511 1647
spec 12630 12512 12631
spec 12626 51 12632
subst 12607 12612 12609 12623 12633
subst 12607 12609 12599 12610 12634
refl 12603
law 12636
subst 12606 12602 12599 12635 12637
+ 12538 1
+ 339 12624
= 12639 12640
spec 12630 12520 12631
spec 12641 51 12642
subst 12598 12603 12600 12638 12643
subst 12598 12600 12579 12601 12644
refl 12594
law 12646
subst 12597 12593 12579 12645 12647
+ 12539 1
+ 339 12639
= 12649 12650
spec 12630 12521 12631
spec 12651 51 12652
subst 12578 12594 12580 12648 12653
subst 12578 12580 12570 12592 12654
refl 12574
law 12656
subst 12577 12573 12570 12655 12657
+ 12540 1
+ 5 12649
= 12659 12660
spec 22 12522 9110
spec 12661 51 12662
subst 12569 12574 12571 12658 12663
subst 12569 12571 12561 12572 12664
refl 12565
law 12666
subst 12568 12564 12561 12665 12667
+ 12541 1
+ 5 12659
= 12669 12670
spec 22 12523 9110
spec 12671 51 12672
subst 12560 12565 12562 12668 12673
subst 12560 12562 12552 12563 12674
refl 12556
law 12676
subst 12559 12555 12552 12675 12677
+ 12542 1
+ 5 12669
= 12679 12680
spec 22 12524 9110
spec 12681 51 12682
subst 12551 12556 12553 12678 12683
subst 12551 12553 12526 12554 12684
refl 12547
law 12686
subst 12550 12546 12526 12685 12687
+ 12543 1
+ 51 12679
= 12689 12690
spec 5540 12525 5541
spec 12691 51 12692
subst 12545 12547 12527 12688 12693
s 12526
= 1 12544
+ 12526 0
s 12697
+ 12543 0
s 12699
= 12700 193
add0 12526
law 12702
refl 12698
law 12704
subst 12701 12697 12526 12703 12705
addS 12526 0
law 12707
subst 12545 12698 12695 12706 12708
refl 12536
law 12710
subst 12696 12536 12695 12709 12711
= 12533 193
= 12532 1
+ 1 12511
+ 1 12715
+ 51 12716
* 216 12717
+ 5 339
+ 5 12719
+ 51 12720
* 4333 12721
= 12722 1
+ 1 12521
+ 12717 12724
+ 5 12538
+ 12721 12726
= 12727 1
+ 12716 12724
+ 51 12729
+ 12720 12726
+ 51 12731
= 12732 216
= 12731 1
+ 12715 12724
+ 1 12735
+ 12719 12726
+ 5 12737
= 12738 8
= 12737 1
+ 12511 12724
+ 1 12741
+ 339 12726
+ 5 12743
= 12744 8
+ 339 8
+ 5 12582
= 12746 12747
spec 12589 1 12590
spec 12748 12521 12749
refl 12742
law 12751
subst 12745 12741 12523 12750 12752
+ 12719 1
= 12754 12747
spec 22 12511 9110
spec 12755 12724 12756
subst 12740 12742 12524 12753 12757
refl 12736
law 12759
subst 12739 12735 12524 12758 12760
+ 12720 1
+ 5 12754
= 12762 12763
spec 22 12715 9110
spec 12764 12724 12765
subst 12734 12736 12525 12761 12766
refl 12730
law 12768
subst 12733 12729 12525 12767 12769
+ 12721 1
+ 51 12762
= 12771 12772
spec 5540 12716 5541
spec 12773 12724 12774
subst 12728 12730 12526 12770 12775
* 51 12717
* 1 12717
+ 12777 12778
* 51 12721
* 5 12721
+ 12780 12781
= 12782 1
+ 12717 12778
+ 12721 12781
= 12785 12771
= 12781 1
* 1 12716
+ 52 12788
* 5 12720
+ 9160 12790
= 12791 1
+ 1 12788
+ 5 12790
= 12794 8
= 12790 1
* 1 12715
+ 12511 12797
* 5 12719
+ 339 12799
= 12800 12582
* 5 8
+ 339 59
= 12802 12803
spec 73 1 9214
spec 12804 12511 12805
refl 12798
law 12807
subst 12801 12797 12520 12806 12808
spec 12804 12715 12805
subst 12796 12798 12521 12809 12810
refl 12793
law 12812
subst 12795 12788 12521 12811 12813
+ 1 12790
= 12791 12815
refl 12789
law 12817
subst 12816 52 1 9222 12818
subst 12792 12793 12724 12814 12819
spec 9229 12716 9230
subst 12787 12789 12724 12820 12821
refl 12784
law 12823
subst 12786 12778 12724 12822 12824
+ 1 12781
= 12782 12826
= 12780 1
* 51 12716
+ 4315 12829
* 51 12720
+ 4315 12831
= 12832 1
+ 51 12829
+ 51 12831
= 12835 216
= 12831 1
* 51 12715
+ 55 12838
* 51 12719
+ 1278 12840
= 12841 1
+ 1 12838
+ 5 12840
= 12844 8
= 12840 1
* 51 12511
+ 55 12847
* 51 339
+ 1278 12849
= 12850 1
+ 1 12847
+ 5 12849
= 12853 8
spec 56 12511 1647
refl 12852
law 12856
subst 12854 12847 12511 12855 12857
+ 1 12849
= 12850 12859
refl 12848
law 12861
subst 12860 55 1 9716 12862
subst 12851 12852 12715 12858 12863
spec 5622 1 5623
spec 5621 12511 12865
subst 12846 12848 12715 12864 12866
refl 12843
law 12868
subst 12845 12838 12715 12867 12869
+ 1 12840
= 12841 12871
refl 12839
law 12873
subst 12872 55 1 9716 12874
subst 12842 12843 12716 12870 12875
spec 5621 12715 12865
subst 12837 12839 12716 12876 12877
refl 12834
law 12879
subst 12836 12829 12716 12878 12880
+ 1 12831
= 12832 12882
refl 12830
law 12884
subst 12883 4315 51 4320 12885
subst 12833 12834 12717 12881 12886
spec 5618 12716 5624
subst 12828 12830 12717 12887 12888
refl 12779
law 12890
subst 12827 12777 12717 12889 12891
subst 12783 12784 12725 12825 12892
spec 4337 1 4338
spec 4336 12717 12894
subst 12723 12779 12725 12893 12895
subst 12723 12725 12526 12776 12896
* 216 12528
* 4333 12531
= 12899 4334
= 12531 1
* 216 216
* 4333 4333
= 12903 1
+ 216 12715
spec 5539 12715 11744
* 1 216
+ 5616 12907
* 51 4333
* 5 4333
+ 12909 12910
= 12911 1
+ 216 12907
+ 4333 12910
= 12914 5537
= 12910 1
+ 52 12511
+ 9160 339
+ 1 339
= 12918 12919
refl 12917
law 12921
subst 12920 52 1 9222 12922
spec 9229 1 9230
subst 12916 12917 12715 12923 12924
refl 12913
law 12926
subst 12915 12907 12715 12925 12927
+ 1 12910
= 12911 12929
= 12909 1
+ 4315 1278
= 12932 1
+ 51 55
+ 51 1278
= 12935 216
refl 12934
law 12937
subst 12936 55 1 9716 12938
+ 1 1278
= 12932 12940
refl 5617
law 12942
subst 12941 4315 51 4320 12943
subst 12933 12934 216 12939 12944
spec 5618 1 5624
subst 12931 5617 216 12945 12946
refl 12908
law 12948
subst 12930 5616 216 12947 12949
subst 12912 12913 12905 12928 12950
spec 4336 216 12894
subst 12904 12908 12905 12951 12952
subst 12904 12905 12717 12906 12953
* 216 193
* 4333 6
= 12956 4334
refl 12955
law 12958
subst 12957 193 216 11766 12959
* 1 6
= 12531 12961
refl 12528
law 12963
subst 12962 193 216 11766 12964
subst 12901 12955 12902 12960 12965
subst 12901 12902 12717 12954 12966
refl 12898
law 12968
subst 12900 12528 12717 12967 12969
* 1 12531
= 12532 12971
refl 12529
law 12973
subst 12972 193 216 11766 12974
subst 12714 12898 12718 12970 12975
subst 12714 12718 12526 12897 12976
refl 12530
law 12978
subst 12713 12529 12526 12977 12979
subst 12535 12695 12536 12712 12980
subst 12535 12536 12527 12694 12981
subst 12534 12530 12527 12982 12979
+ 51 12715
* 5535 12984
+ 51 4333
+ 51 12719
* 12986 12987
= 12988 1
+ 1 12724
+ 51 12990
+ 12984 12991
+ 5 12726
+ 51 12993
+ 12987 12994
= 12995 1
+ 12715 12991
+ 51 12997
+ 12719 12994
+ 51 12999
= 13000 216
= 12999 1
+ 12511 12991
+ 1 13003
+ 339 12994
+ 5 13005
= 13006 8
= 13005 1
+ 12511 12990
+ 51 13009
+ 339 12993
+ 51 13011
= 13012 216
= 13011 1
spec 12748 12724 12749
subst 13014 12742 12524 12753 13015
refl 13010
law 13017
subst 13013 13009 12524 13016 13018
spec 12584 12990 12591
subst 13008 13010 12552 13019 13020
refl 13004
law 13022
subst 13007 13003 12552 13021 13023
spec 12755 12991 12756
subst 13002 13004 12553 13024 13025
subst 13002 12553 12526 12554 13026
refl 12998
law 13028
subst 13001 12997 12526 13027 13029
+ 12987 1
+ 51 12754
= 13031 13032
spec 5540 12715 5541
spec 13033 12991 13034
subst 12996 12998 12527 13030 13035
* 51 12984
* 216 12984
+ 13037 13038
* 51 12987
* 4333 12987
+ 13040 13041
= 13042 1
+ 12984 13038
+ 12987 13041
= 13045 13031
= 13041 1
+ 1 12520
+ 12984 13048
+ 5 12537
+ 12987 13050
= 13051 1
+ 12715 13048
+ 51 13053
+ 12719 13050
+ 51 13055
= 13056 216
= 13055 1
+ 12511 13048
+ 1 13059
+ 339 13050
+ 5 13061
= 13062 8
spec 12748 12520 12749
refl 13060
law 13065
subst 13063 13059 12724 13064 13066
spec 12755 13048 12756
subst 13058 13060 12990 13067 13068
refl 13054
law 13070
subst 13057 13053 12990 13069 13071
spec 13033 13048 13034
subst 13052 13054 12991 13072 13073
* 1 12984
+ 13037 13075
* 5 12987
+ 13040 13077
= 13078 1
+ 12984 13075
+ 12987 13077
= 13081 13031
= 13077 1
+ 52 12797
+ 9160 12799
= 13085 1
+ 1 12797
+ 5 12799
= 13088 8
refl 13087
law 13090
subst 13089 12797 12520 12806 13091
+ 1 12799
= 13085 13093
refl 13084
law 13095
subst 13094 52 1 9222 13096
subst 13086 13087 13048 13092 13097
spec 9229 12715 9230
subst 13083 13084 13048 13098 13099
refl 13080
law 13101
subst 13082 13075 13048 13100 13102
+ 1 13077
= 13078 13104
= 13040 1
+ 4315 12838
+ 4315 12840
= 13108 1
+ 51 12838
+ 51 12840
= 13111 216
refl 13110
law 13113
subst 13112 12838 12715 12867 13114
= 13108 12871
refl 13107
law 13117
subst 13116 4315 51 4320 13118
subst 13109 13110 12984 13115 13119
spec 5618 12715 5624
subst 13106 13107 12984 13120 13121
refl 13076
law 13123
subst 13105 13037 12984 13122 13124
subst 13079 13080 13049 13103 13125
spec 4336 12984 12894
subst 13047 13076 13049 13126 13127
subst 13047 13049 12991 13074 13128
refl 13044
law 13130
subst 13046 13038 12991 13129 13131
+ 1 13041
= 13042 13133
refl 13039
law 13135
subst 13134 13037 12984 13122 13136
subst 13043 13044 12992 13132 13137
* 12986 1
+ 55 4334
= 13139 13140
spec 4337 216 4338
spec 13141 12984 13142
subst 12989 13039 12992 13138 13143
subst 12989 12992 12527 13036 13144
* 193 1
s 13146
* 5535 13147
* 12986 12517
= 13149 13139
= 12517 1
+ 12715 51
+ 12719 51
= 13153 1
+ 51 12511
+ 1 13155
spec 10632 12511 10634
+ 12511 51
+ 1 13158
+ 339 51
+ 5 13160
= 13161 8
= 12582 12919
spec 15 12511 1647
spec 13163 51 13164
refl 13159
law 13166
subst 13162 13158 13155 13165 13167
spec 12755 51 12756
subst 13154 13159 13156 13168 13169
subst 13154 13156 12984 13157 13170
s 12715
= 1 13153
+ 12715 0
s 13174
+ 12719 0
s 13176
= 13177 193
add0 12715
law 13179
refl 13175
law 13181
subst 13178 13174 12715 13180 13182
addS 12715 0
law 13184
subst 13154 13175 13172 13183 13185
refl 13152
law 13187
subst 13173 13152 13172 13186 13188
= 12517 193
= 12516 1
* 216 1
* 4333 5
= 13193 1
+ 55 12511
+ 1278 339
= 13196 12919
refl 13195
law 13198
subst 13197 55 1 9716 13199
spec 4336 1 12894
subst 13194 13195 12715 13200 13201
= 12516 64
refl 13146
law 13204
subst 13203 193 216 11766 13205
subst 13191 13192 12715 13202 13206
refl 13147
law 13208
subst 13190 13146 12715 13207 13209
subst 13151 13172 13152 13189 13210
subst 13151 13152 12984 13171 13211
refl 13148
law 13213
subst 13150 13147 12984 13212 13214
* 1 12517
= 12518 13216
s 193
= 4290 1
+ 216 51
+ 4333 51
= 13221 1
+ 51 11748
+ 51 11716
= 13224 216
refl 13223
law 13226
subst 13225 11748 216 11750 13227
spec 5539 51 11744
subst 13222 13223 5535 13228 13229
s 216
= 1 13221
+ 216 0
s 13233
+ 4333 0
s 13235
= 13236 193
add0 216
law 13238
refl 13234
law 13240
subst 13237 13233 216 13239 13241
addS 216 0
law 13243
subst 13222 13234 13231 13242 13244
refl 13220
law 13246
subst 13232 13220 13231 13245 13247
= 4290 193
refl 13218
law 13250
subst 13249 193 216 11766 13251
subst 13219 13231 13220 13248 13252
subst 13219 13220 5535 13230 13253
* 13218 13147
refl 13255
law 13256
subst 13217 13218 5535 13254 13257
subst 12519 13148 12985 13215 13258
subst 12519 12985 12527 13145 13259
subst 12519 12527 12530 12983 13260
subst 12514 193 5 12515 13261
mp 12507 12508 13262
intro 13263
mp 12504 1647 13264
intro 13265
gen 13266
mp 196 12498 13267
intro 13268
dne 13269
intro 13270
gen 13271
mp 347 12496 13272
intro 13273
spec 198 1 1647
spec 1941 1 1942
mp 229 13276 1647
subst 2207 1 0 1647 2216
mp 1852 13277 13278
intro 13279
mp 192 13275 13280
intro 13281
gen 13282
mp 338 13274 13283
intro 13284
imp 316 89
all 13286
= 7779 17
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 616 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
* 193 5
spec 300 13298 1647
spec 13297 17 13299
imp 624 89
all 13301
imp 13302 89
spec 13301 1 1647
imp 7786 624
* 381 1
+ 13306 5
= 13307 512
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 1504 13312
imp 13313 89
imp 13314 1513
all 13315
= 309 519
imp 13317 89
all 13318
imp 13319 89
imp 13320 89
imp 307 13321
imp 13322 89
imp 13323 3754
all 13324
all 13325
spec 329 112 1647
spec 13326 17 13327
spec 13316 5 13328
spec 13305 1 13329
mp 316 13330 1647
mp 325 13304 13331
intro 13332
mp 13303 1647 13333
intro 13334
gen 13335
mp 13287 13300 13336
intro 13337
dne 13338
gen 13339
gen 13340
gen 13341
mp 336 13285 13342
intro 13343
mp 315 1647 7921
intro 13345
dne 13346
mp 307 1647 13347
mp 313 1647 1647
intro 13349
intro 13350
mp 315 1647 13351
intro 13352
dne 13353
spec 464 1 1647
= 1 7934
subst 13356 309 127 1647 7942
subst 2307 309 318 7943 13357
mp 319 13355 13358
intro 13359
mp 466 1647 13360
intro 13361
gen 13362
mp 312 13354 13363
intro 13364
dne 13365
mp 322 13348 13366
intro 13367
intro 13368
gen 13369
gen 13370
gen 13371
gen 13372
mp 330 13344 13373
intro 13374
= 289 168
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 287 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 299 13385
all 13386
= 7 168
imp 13388 89
all 13389
imp 13390 89
+ 2331 5
= 13392 0
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13391 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
ind 299
+ 58 0
= 13404 0
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 220 13409
imp 13410 89
spec 13400 0 1647
mp 220 1647 11685
* 193 0
+ 13414 0
= 13415 0
spec 13406 0 1647
* 6 0
+ 13418 0
= 13419 1
mul0 193
law 13421
add0 13414
law 13423
subst 13420 13414 0 13422 13424
mp 13416 13417 13425
intro 13426
mp 13408 13413 13427
intro 13428
mp 13411 13412 13429
intro 13430
mp 13402 13403 13431
+ 571 5
= 13433 283
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
imp 4456 13438
imp 13439 89
imp 13440 89
all 13441
imp 13442 89
mp 293 1647 1647
intro 13444
intro 13445
mp 295 1647 13446
intro 13447
dne 13448
+ 7974 5
= 13450 561
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 10885 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
= 6 283
imp 13461 89
+ 4457 1
= 13463 561
imp 13464 89
all 13465
imp 13466 89
+ 571 168
= 13468 283
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 13467 13473
imp 13474 89
spec 13458 6 1647
imp 11715 89
s 283
+ 13478 1
= 13479 5
imp 13480 89
all 13481
imp 13482 89
imp 13477 13483
imp 2472 13484
spec 210 6 1647
spec 13485 283 13486
mp 7179 13487 1647
mp 13462 13488 1647
mp 13467 1647 13489
+ 288 6
= 13491 168
spec 13470 1 1647
+ 568 168
= 13494 1
s 289
s 7964
= 13497 193
refl 13496
law 13499
subst 13498 289 17 1647 13500
addS 288 5
law 13502
subst 13495 13496 168 13501 13503
mp 13492 13493 13504
intro 13505
mp 13472 13490 13506
intro 13507
mp 13475 13476 13508
intro 13509
mp 13460 1647 13510
intro 13511
+ 571 0
= 13513 283
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 2250 13518
imp 13519 89
spec 13458 0 1647
spec 220 112 1647
mp 2250 1647 13522
* 283 193
+ 13524 0
= 13525 168
spec 13515 193 1647
+ 8392 0
= 13528 1
+ 288 283
= 8236 1
+ 64 1
+ 64 168
= 13532 13533
= 1 561
= 1 168
refl 6
law 13537
subst 13536 6 283 1647 13538
refl 283
law 13540
subst 13535 283 6 13539 13541
+ 58 6
refl 13543
law 13544
subst 13534 6 283 13542 13545
subst 13531 13491 168 13504 13546
mulS 283 1
law 13548
add0 13524
law 13550
subst 13529 13524 13530 13549 13551
subst 13529 13530 168 13547 13552
mp 13526 13527 13553
intro 13554
mp 13517 13523 13555
intro 13556
mp 13520 13521 13557
intro 13558
mp 13460 1647 13559
intro 13560
mp 13462 13512 13561
intro 13562
dne 13563
mp 13460 1647 13564
intro 13565
gen 13566
mp 292 13449 13567
intro 13568
dne 13569
intro 13570
mp 295 1647 8125
intro 13572
dne 13573
mp 287 13571 13574
mp 13443 1647 13575
intro 13576
gen 13577
mp 298 1647 13578
intro 13579
dne 13580
intro 13581
gen 13582
mp 13387 13432 13583
gen 13584
mp 301 13375 13585
intro 13586
= 8 283
imp 13588 89
all 13589
imp 13590 89
imp 13591 268
imp 229 13592
all 13593
imp 13594 272
imp 13595 89
imp 13596 89
imp 229 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 280 13602
all 13603
= 8 0
imp 13605 89
all 13606
imp 13607 89
imp 13608 268
imp 229 13609
all 13610
imp 13611 200
imp 13612 89
imp 13613 89
imp 229 13614
imp 13615 89
imp 13616 89
all 13617
imp 13618 89
ind 280
= 59 168
imp 13621 89
all 13622
imp 13623 89
imp 13608 13624
imp 229 13625
all 13626
imp 102 89
imp 13627 13628
imp 13629 89
imp 13630 89
imp 220 13631
imp 13632 89
spec 13617 193 1647
spec 1952 1 1953
spec 1951 0 13635
mp 229 13636 1647
mp 13608 13637 1647
mp 2559 2560 13638
intro 13639
dne 13640
intro 13641
intro 13642
gen 13643
mp 13627 1647 13644
mp 102 13645 7761
intro 13646
mp 13630 13413 13647
intro 13648
mp 13633 13634 13649
intro 13650
mp 13619 13620 13651
imp 1341 268
imp 229 13653
all 13654
imp 635 89
imp 13655 13656
imp 13657 89
imp 13658 89
imp 229 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
* 5 168
= 216 13665
imp 13666 89
all 13667
imp 13668 89
* 17 283
= 59 13670
imp 13671 89
all 13672
imp 13673 89
imp 13591 13674
imp 229 13675
all 13676
= 113 13665
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13677 13682
imp 13683 89
imp 13684 89
imp 13669 13685
imp 13686 89
spec 13662 12961 1647
spec 236 1 1647
spec 235 6 13689
mp 229 13690 1647
spec 220 5 1647
mp 1947 13691 13692
mp 13669 1647 13693
imp 13536 89
= 70 112
imp 13696 89
all 13697
imp 13698 89
= 70 148
imp 13700 89
all 13701
imp 13702 89
imp 13699 13703
spec 249 1 1647
spec 248 5 13705
spec 13704 168 13706
imp 363 416
imp 229 13708
spec 13709 1 1647
mp 229 13710 1647
spec 251 17 11003
spec 209 168 8494
mp 13591 13713 1647
mp 13695 13714 1647
mp 287 13712 13715
mp 264 13711 13716
mp 268 13707 13717
mp 13674 1647 13718
intro 13719
= 64 13665
spec 13672 5 1647
= 1918 13670
subst 2207 1 168 1647 2216
* 1 283
= 288 13725
spec 66 168 1647
spec 13726 5 13727
subst 13723 168 1 13724 13728
mp 13721 13722 13729
intro 13730
mp 13674 1647 13731
intro 13732
mp 13695 13720 13733
intro 13734
dne 13735
intro 13736
intro 13737
gen 13738
mp 13677 1647 13739
= 8 13665
imp 13741 89
all 13742
imp 13743 89
spec 6973 1 6974
spec 3932 12961 13745
mp 121 13746 1647
spec 259 1 1647
spec 258 6 13748
mp 1947 13749 13692
mp 13744 13747 13750
mp 13681 13740 13751
intro 13752
mp 13684 13694 13753
intro 13754
mp 13687 13688 13755
intro 13756
intro 13757
mp 121 1647 1647
intro 13759
intro 13760
mp 273 1647 13761
intro 13762
dne 13763
mp 121 13758 13764
intro 13765
mp 271 1647 1647
intro 13767
intro 13768
mp 273 1647 13769
intro 13770
dne 13771
mp 271 13766 13772
intro 13773
mp 274 1647 1647
intro 13775
intro 13776
mp 276 1647 13777
intro 13778
dne 13779
mp 274 13774 13780
intro 13781
mp 276 1647 7136
intro 13783
dne 13784
mp 229 13782 13785
intro 13786
mp 277 13787 1647
mp 13664 1647 13788
intro 13789
gen 13790
mp 279 1647 13791
intro 13792
dne 13793
intro 13794
gen 13795
mp 13604 13652 13796
gen 13797
mp 282 13587 13798
intro 13799
+ 9163 1
= 13801 69
imp 13802 89
all 13803
imp 13804 89
= 25 9163
imp 13806 89
all 13807
imp 13808 89
= 113 9996
imp 13810 89
all 13811
imp 13812 89
+ 9996 1
= 13814 5
imp 13815 89
all 13816
imp 13817 89
imp 13818 121
imp 13813 13819
spec 3933 9160 3934
spec 13820 59 13821
= 5 9160
spec 8501 9160 8502
= 1 9163
refl 9160
law 13826
subst 13825 9160 5 9186 13827
mp 13823 13824 13828
mp 13809 13822 13829
= 13814 148
imp 13831 89
all 13832
imp 13833 89
imp 229 13834
imp 10820 13835
= 147 1542
imp 13837 89
all 13838
imp 13839 89
imp 108 13840
imp 8690 13841
all 13842
= 1820 148
imp 13844 89
all 13845
imp 13846 89
imp 108 13847
imp 2297 13848
all 13849
all 13850
spec 157 5 1647
spec 13851 5 13852
spec 13843 51 13853
spec 13836 1 13854
mp 7171 13855 7173
mp 229 13856 1647
mp 13805 13830 13857
intro 13858
gen 13859
gen 13860
mp 260 13800 13861
intro 13862
+ 11718 1
= 13864 11716
imp 13865 89
all 13866
imp 13867 89
= 9875 18
imp 13869 89
all 13870
imp 13871 89
imp 13872 3930
all 13873
spec 166 5 1647
spec 13874 1 13875
spec 164 51 13876
= 169 11716
imp 13878 89
all 13879
imp 13880 89
= 13864 168
imp 13882 89
all 13883
imp 13884 89
+ 10156 1
= 13886 283
imp 13887 89
all 13888
imp 13889 89
= 13886 5
imp 13891 89
all 13892
imp 13893 89
imp 2472 13894
imp 13890 13895
+ 9330 1
= 13897 17
imp 13898 89
all 13899
imp 13900 89
= 13897 5
imp 13902 89
all 13903
imp 13904 89
imp 108 13905
imp 13901 13906
all 13907
spec 125 11716 1647
spec 13908 6 13909
spec 13896 11748 13910
= 11716 6
imp 11720 13894
spec 110 11716 1647
spec 13913 6 13914
subst 13536 6 4333 11737 13538
subst 11720 4333 6 13916 11717
mp 13912 13915 13917
mp 13885 13911 13918
= 7 11716
imp 13920 89
all 13921
imp 13922 89
imp 186 2472
imp 2315 13924
spec 7234 193 7235
spec 13925 11748 13926
mp 173 13927 1647
= 193 11748
imp 11747 186
spec 110 193 1647
spec 13930 11748 13931
subst 11751 11748 216 11750 11764
subst 11747 216 11748 13933 11766
mp 13929 13932 13934
mp 13923 13928 13935
mp 13881 13919 13936
mp 13868 13877 13937
intro 13938
gen 13939
gen 13940
mp 253 13863 13941
intro 13942
= 1677 348
imp 13944 89
all 13945
imp 13946 89
* 112 64
= 13948 69
spec 13945 64 1647
* 127 5332
= 13951 1
* 238 5
* 1542 17
= 13954 1918
refl 13953
law 13956
subst 13955 238 17 1647 13957
= 1 13954
spec 10510 1 10511
spec 10039 5 13960
subst 13959 13953 13948 13961 13957
subst 13952 13953 69 13958 13962
mp 13949 13950 13963
intro 13964
mp 13947 1647 13965
intro 13966
gen 13967
mp 241 1647 13968
intro 13969
dne 13970
intro 13971
gen 13972
gen 13973
gen 13974
mp 250 13943 13975
intro 13976
+ 4315 1
= 13978 69
imp 13979 89
all 13980
imp 13981 89
= 216 4315
imp 13983 89
all 13984
imp 13985 89
= 13978 5
imp 13987 89
all 13988
imp 13989 89
imp 13990 229
imp 13986 13991
spec 1952 4315 1953
spec 13992 59 13993
= 51 4315
= 51 1
imp 13996 229
spec 110 51 1647
spec 13997 4315 13998
= 1 4315
refl 4315
law 14001
subst 14000 4315 51 4320 14002
mp 13995 13999 14003
mp 13986 13994 14004
= 13978 148
imp 14006 89
all 14007
imp 14008 89
imp 229 14009
imp 493 14010
= 8701 1542
imp 14012 89
all 14013
imp 14014 89
imp 108 14015
imp 359 14016
all 14017
spec 8716 5 8717
spec 14018 51 14019
spec 14011 1 14020
mp 225 14021 1647
mp 229 14022 1647
mp 13982 14005 14023
intro 14024
intro 14025
gen 14026
gen 14027
mp 237 13977 14028
intro 14029
gen 1960
mp 221 14030 14031
intro 14032
spec 7234 1 7235
spec 10775 5 14034
spec 2621 1 2622
mp 108 14036 1647
mp 187 14037 1647
mp 186 14035 14038
mp 204 14039 1647
mp 7220 7221 14040
intro 14041
dne 14042
intro 14043
intro 14044
gen 14045
gen 14046
mp 215 14033 14047
intro 14048
mp 192 13275 1647
= 562 112
imp 14051 89
all 14052
imp 14053 89
spec 14052 1 1647
+ 561 5
= 14056 1
= 1 133
refl 135
law 14059
subst 14058 135 17 1647 14060
subst 1970 17 135 14061 1972
= 14056 128
+ 51 6980
+ 112 193
+ 127 6
= 1 14066
= 14066 1
+ 112 216
+ 127 4333
= 14070 1
+ 51 113
+ 51 6779
= 14073 216
spec 9555 1 9556
refl 14072
law 14076
subst 14074 113 6980 14075 14077
+ 127 216
+ 51 128
= 14079 14080
spec 9567 51 9568
spec 14081 1 14082
subst 14071 14072 14064 14078 14083
= 14066 128
refl 14065
law 14086
subst 14085 193 216 11766 14087
subst 14068 14069 14064 14084 14088
subst 14067 14065 14064 14089 14087
+ 5912 1
+ 9306 5
= 14092 1
+ 9306 1
= 14094 14080
spec 5540 112 5541
spec 14095 1 14096
subst 14093 14072 14064 14078 14097
= 14056 13
refl 665
law 14100
subst 14099 283 5912 10174 14101
subst 14057 14091 14064 14098 14102
subst 14057 14064 14065 14090 14103
subst 14063 193 5 12515 14104
subst 14057 135 17 14062 14105
mp 10770 14055 14106
intro 14107
mp 14054 1647 14108
intro 14109
gen 14110
mp 196 14050 14111
intro 14112
dne 14113
mp 10773 1647 14114
intro 14115
= 112 113
= 1 10160
refl 11723
law 14119
subst 14118 11723 17 12134 14120
subst 14117 0 1 13278 14121
subst 2070 25 5 1647 14122
mp 37 1647 14123
intro 14124
dne 14125
mp 10773 1647 14126
intro 14127
mp 192 14116 14128
intro 14129
dne 14130
mp 10773 1647 14131
intro 14132
gen 14133
mp 107 1647 14134
intro 14135
dne 14136
intro 14137
intro 14138
gen 14139
gen 14140
mp 211 14049 14141
intro 14142
imp 186 89
= 8 168
imp 14145 89
all 14146
imp 14147 89
imp 14144 14148
all 14149
imp 206 14150
all 14151
imp 97 89
imp 14153 13608
all 14154
ind 206
mp 97 1647 1959
intro 14157
dne 14158
intro 14159
gen 14160
mp 14155 14156 14161
spec 175 1 1647
spec 174 17 14163
imp 13656 363
spec 14165 1 1647
imp 635 2277
spec 175 17 1647
spec 14167 1 14168
mp 121 14169 1647
subst 2254 193 5 12515 14170
mp 10773 1647 14171
intro 14172
mp 272 14166 14173
mp 264 14164 14174
subst 1341 193 5 12515 14175
mp 2532 1647 14176
intro 14177
gen 14178
mp 196 14050 14179
intro 14180
dne 14181
mp 14148 1647 14182
intro 14183
spec 97 6 1647
subst 13591 0 1 13278 14185
mp 14148 1647 14186
intro 14187
mp 192 14184 14188
intro 14189
dne 14190
intro 14191
gen 14192
intro 14193
gen 14194
mp 14152 14162 14195
mp 207 14143 14196
intro 14197
= 193 0
imp 14199 89
= 6 193
imp 14201 89
all 14202
imp 14203 89
imp 14200 14204
imp 198 14205
all 14206
= 0 0
imp 14208 89
= 0 193
imp 14210 89
all 14211
imp 14212 89
imp 14209 14213
ind 198
mp 14208 1647 1861
intro 14216
dne 14217
intro 14218
mp 14214 14215 14219
= 193 193
spec 14202 1 1647
refl 193
law 14223
mp 14221 14222 14224
intro 14225
intro 14226
intro 14227
gen 14228
mp 14207 14220 14229
mp 199 14198 14230
intro 14231
mp 186 14035 1647
spec 110 1 1647
spec 109 5 14234
subst 4105 5 1 1647 4309
mp 2207 14235 14236
mp 204 14233 14237
mp 7220 7221 14238
intro 14239
intro 14240
gen 14241
gen 14242
mp 190 14232 14243
intro 14244
nz 1
law 14246
+ 5 193
= 14248 11721
+ 1 6
= 14250 1881
= 6 0
imp 14251 14252
+ 1 168
= 14254 13
= 168 5
imp 14255 14256
all 14257
spec 46 193 1647
spec 14258 0 14259
spec 14253 5 14260
+ 17 6
= 14262 1
= 1 11723
refl 11721
law 14265
subst 14264 11721 5 11727 14266
subst 11699 5 11721 14267 1647
+ 17 4333
= 14269 1
+ 17 216
= 14271 11709
spec 9408 51 9409
spec 14272 1 14273
subst 14270 5538 11696 11707 14274
= 14262 25
refl 14248
law 14277
subst 14276 193 216 11766 14278
subst 14263 10631 11696 14275 14279
subst 14263 11696 7 11742 14280
subst 14263 7 11721 14268 14281
mp 14249 14261 14282
mp 14199 14247 14283
mp 89 1647 14284
intro 14285
gen 14286
mp 179 1647 14287
intro 14288
dne 14289
intro 14290
gen 14291
mp 182 14245 14292
intro 14293
spec 2313 1 1647
+ 283 5
= 14296 193
= 1 135
refl 25
law 14299
subst 14298 25 5 1647 14300
subst 4105 5 25 14301 4309
= 14296 1
+ 51 42
s 25
s 135
= 1 14306
= 14306 1
+ 42 51
+ 3078 51
= 14310 1
+ 1 11700
spec 10632 17 10634
+ 1 11718
+ 5 10156
= 14315 8
refl 14314
law 14317
subst 14316 11718 11700 12129 14318
+ 3078 1
= 14320 9406
spec 22 17 9110
spec 14321 51 14322
subst 14311 14314 14312 14319 14323
subst 14311 14312 14304 14313 14324
s 42
= 1 14310
+ 42 0
s 14328
+ 3078 0
s 14330
= 14331 193
add0 42
law 14333
refl 14329
law 14335
subst 14332 14328 42 14334 14336
addS 42 0
law 14338
subst 14311 14329 14326 14337 14339
refl 14309
law 14341
subst 14327 14309 14326 14340 14342
= 14306 193
spec 6981 1 6982
refl 14305
law 14346
subst 14344 25 42 14345 14347
subst 14308 14326 14309 14343 14348
subst 14308 14309 14304 14325 14349
subst 14307 14305 14304 14350 14347
+ 5912 5
= 14352 1
+ 51 135
= 14354 216
refl 11709
law 14356
subst 14355 25 42 14345 14357
= 14091 14072
spec 5540 17 5541
spec 14359 1 14360
subst 14353 11709 14304 14358 14361
= 14296 13
refl 169
law 14364
subst 14363 168 11700 12144 14365
subst 14303 11708 14304 14362 14366
subst 14303 14304 14305 14351 14367
subst 14297 25 5 14302 14368
mp 170 14295 14369
intro 14370
mp 2315 1647 14371
intro 14372
gen 14373
mp 107 1647 14374
intro 14375
dne 14376
intro 14377
gen 14378
gen 14379
mp 176 14294 14380
intro 14381
spec 130 1 1647
+ 113 5
= 14384 18
= 9875 113
= 6779 112
imp 14386 14387
= 6645 8
= 6644 5
imp 14389 14390
all 14391
spec 40 113 1647
spec 14392 17 14393
spec 14388 5 14394
+ 6779 17
= 14396 1
+ 1 3078
+ 133 5
= 1 14399
= 14399 1
+ 17 127
+ 14402 5
= 14403 1
+ 5 6980
spec 32 112 9424
+ 17 6779
= 14407 25
refl 9406
law 14409
subst 14408 113 6980 14075 14410
+ 14402 1
+ 17 128
= 14412 14413
spec 9067 112 9068
spec 14414 1 14415
subst 14404 9406 14405 14411 14416
subst 14404 14405 14398 14406 14417
= 14399 13
spec 9555 5 9556
refl 159
law 14421
subst 14419 135 3078 14420 14422
subst 14401 14320 14398 14418 14423
subst 14400 159 14398 14424 14422
+ 6980 5
+ 6435 17
= 14427 1
+ 1 135
+ 5 133
= 14430 8
refl 14429
law 14432
subst 14431 135 3078 14420 14433
+ 6435 1
= 14435 9576
spec 22 112 9110
spec 14436 5 14437
subst 14428 14429 14398 14434 14438
= 14396 42
refl 14384
law 14441
subst 14440 113 6980 14075 14442
subst 14397 14426 14398 14439 14443
subst 14397 14398 159 14425 14444
subst 14397 159 18 1647 14445
mp 14385 14395 14446
mp 114 14383 14447
intro 14448
mp 132 1647 14449
intro 14450
gen 14451
mp 162 1647 14452
intro 14453
dne 14454
intro 14455
gen 14456
gen 14457
gen 14458
mp 167 14382 14459
intro 14460
= 1714 146
imp 14462 89
all 14463
imp 14464 89
* 512 127
+ 14466 1
= 14467 1713
imp 14468 89
all 14469
imp 14470 89
+ 9784 1677
+ 1713 14472
= 14473 146
spec 14469 14472 1647
+ 9808 64
+ 14466 14476
= 14477 1869
= 1 8951
refl 475
law 14480
subst 14479 475 127 1647 14481
subst 2438 127 475 14482 2440
* 8951 5
+ 9808 14484
+ 14466 14485
* 8951 1
= 14486 14487
= 1 6779
refl 113
law 14490
subst 14489 113 17 1647 14491
subst 1970 17 113 14492 1972
= 14486 1
+ 9784 9923
+ 2501 14495
+ 64 14496
* 475 113
* 8951 6779
= 1 14499
= 14499 1
+ 5 364
* 14502 6980
+ 17 512
* 14504 6435
= 14505 1
+ 64 9784
+ 2501 9923
+ 14507 14508
+ 5332 9808
* 127 512
+ 9010 14511
+ 14510 14512
= 14513 1
+ 9784 14508
+ 64 14515
+ 9808 14512
+ 5332 14517
= 14518 9826
+ 9808 9037
+ 9010 11153
= 14520 14521
spec 12188 2501 12189
spec 14522 9923 14523
refl 14516
law 14525
subst 14519 14515 14496 14524 14526
+ 14510 1
+ 5332 11153
= 14528 14529
spec 9943 9784 9944
spec 14530 14508 14531
subst 14514 14516 14497 14527 14532
* 5 6980
* 364 6980
+ 14534 14535
* 17 6435
* 512 6435
+ 14537 14538
= 14539 1
+ 14507 14535
+ 14510 14538
= 14542 14528
= 14538 1
+ 5464 1713
+ 1766 14466
= 14546 1
+ 2501 1713
+ 9010 14466
= 14549 9037
spec 9640 112 9641
refl 14548
law 14552
subst 14550 1713 9923 14551 14553
+ 1 14466
= 14546 14555
refl 14545
law 14557
subst 14556 5464 2501 9642 14558
subst 14547 14548 14508 14554 14559
* 519 8
+ 2091 12332
= 14561 14562
all 14563
spec 74 364 1647
spec 14564 1 14565
spec 5495 112 14566
subst 14544 14545 14508 14560 14567
refl 14541
law 14569
subst 14543 14535 14508 14568 14570
+ 1 14538
= 14539 14572
= 14537 1
+ 59 9784
+ 69 9808
= 14576 12008
refl 14575
law 14578
subst 14577 59 64 11209 14579
spec 9177 1 9178
spec 72 112 14581
subst 14574 14575 14507 14580 14582
refl 14536
law 14584
subst 14573 14534 14507 14583 14585
subst 14540 14541 14509 14571 14586
* 14504 1
+ 70 5493
= 14588 14589
* 135 1
+ 238 59
= 14591 14592
all 14593
spec 80 5 1647
spec 14594 364 14595
spec 14590 6980 14596
subst 14506 14536 14509 14587 14597
subst 14506 14509 14497 14533 14598
* 14502 113
* 14504 6779
= 14601 14588
refl 14600
law 14603
subst 14602 113 6980 14075 14604
* 1 6779
= 14499 14606
spec 5375 5 5376
refl 14498
law 14609
subst 14607 475 14502 14608 14610
subst 14501 14600 14503 14605 14611
subst 14501 14503 14497 14599 14612
subst 14500 14498 14497 14613 14610
+ 2501 9784
+ 64 14615
+ 9923 14616
+ 9010 9808
+ 5332 14618
+ 14511 14619
= 14620 1
+ 9923 14615
+ 64 14622
+ 14511 14618
+ 5332 14624
= 14625 9826
= 14624 1
+ 9923 9784
+ 2501 14628
+ 14511 9808
+ 9010 14630
= 14631 9037
+ 14511 1
+ 1 14511
= 14633 14634
spec 15 9923 1647
spec 14635 9784 14636
refl 14629
law 14638
subst 14632 14628 14495 14637 14639
+ 14511 9037
+ 9010 14633
= 14641 14642
* 364 519
+ 14644 8
+ 14644 1
+ 5 14646
= 14645 14647
all 14648
spec 34 9923 1647
spec 14649 2501 14650
spec 14643 9784 14651
subst 14627 14629 14496 14640 14652
refl 14623
law 14654
subst 14626 14622 14496 14653 14655
+ 14511 9826
+ 5332 14633
= 14657 14658
spec 14649 64 14650
spec 14659 14615 14660
subst 14621 14623 14497 14656 14661
* 475 1
+ 9784 14663
+ 9923 14664
+ 14511 14485
= 14666 14633
= 14485 1
+ 64 2501
+ 9784 14669
+ 5332 9010
+ 9808 14671
= 14672 1
+ 9784 2501
+ 64 14674
+ 9808 9010
+ 5332 14676
= 14677 9826
spec 12009 2501 12010
refl 14675
law 14680
subst 14678 14674 14615 14679 14681
+ 9808 9826
= 14683 14529
spec 12188 64 12189
spec 14684 2501 14685
subst 14673 14675 14616 14682 14686
= 14485 11153
= 14484 1
* 14502 1
* 14504 5
= 14691 1
+ 59 5464
+ 69 1766
= 14694 1
+ 64 5464
+ 5332 1766
= 14697 9826
refl 14696
law 14699
subst 14698 5464 2501 9642 14700
= 14694 9646
refl 14693
law 14703
subst 14702 59 64 11209 14704
subst 14695 14696 14669 14701 14705
spec 14590 1 14596
subst 14692 14693 14669 14706 14707
= 14484 64
refl 14663
law 14710
subst 14709 475 14502 14608 14711
subst 14689 14690 14669 14708 14712
refl 14664
law 14714
subst 14688 14663 14669 14713 14715
subst 14668 14670 14616 14687 14716
refl 14665
law 14718
subst 14667 14664 14616 14717 14719
+ 1 14485
= 14486 14721
+ 1713 14664
refl 14723
law 14724
subst 14722 1713 9923 14551 14725
subst 14494 14665 14617 14720 14726
subst 14494 14617 14497 14662 14727
subst 14494 14497 14498 14614 14728
subst 14488 113 17 14493 14729
subst 14478 475 127 14483 14730
mp 14474 14475 14731
intro 14732
mp 14471 1647 14733
intro 14734
gen 14735
mp 116 1647 14736
intro 14737
dne 14738
mp 14465 1647 14739
intro 14740
gen 14741
mp 131 1647 14742
intro 14743
dne 14744
intro 14745
intro 14746
gen 14747
gen 14748
gen 14749
gen 14750
mp 158 14461 14751
intro 14752
+ 4912 1
= 14754 133
imp 14755 89
all 14756
imp 14757 89
+ 4922 1
= 14759 4912
imp 14760 89
all 14761
imp 14762 89
+ 4912 8
= 14764 133
spec 14761 8 1647
+ 4922 18
= 14767 6980
+ 8951 1
= 14767 14769
= 14767 1
+ 5 5372
+ 1 14772
+ 475 113
+ 8951 6779
= 1 14775
= 14775 1
+ 14502 6980
+ 14504 6435
= 14779 1
+ 1 5372
+ 5 14781
spec 32 5372 9424
+ 364 6980
+ 5 14784
+ 512 6435
+ 17 14786
= 14787 25
= 14786 1
+ 1 4912
+ 5 4922
= 14791 8
refl 14790
law 14793
subst 14792 4912 5372 5377 14794
+ 512 8
+ 5 2298
= 14796 14797
+ 519 8
+ 5 3556
= 14799 14800
all 14801
spec 34 364 1647
spec 14802 1 14803
spec 14798 112 14804
subst 14789 14790 14781 14795 14805
refl 14785
law 14807
subst 14788 14784 14781 14806 14808
+ 14504 1
+ 17 2298
= 14810 14811
spec 9067 364 9068
spec 14812 6980 14813
subst 14780 14785 14782 14809 14814
subst 14780 14782 14773 14783 14815
+ 14502 113
+ 14504 6779
= 14818 14810
refl 14817
law 14820
subst 14819 113 6980 14075 14821
+ 1 6779
= 14775 14823
refl 14774
law 14825
subst 14824 475 14502 14608 14826
subst 14777 14817 14778 14822 14827
subst 14777 14778 14773 14816 14828
subst 14776 14774 14773 14829 14826
+ 5372 13
+ 5382 890
= 14832 1
+ 1 14502
+ 112 14834
+ 5 14504
+ 127 14836
= 14837 1
+ 112 14502
+ 1 14839
+ 127 14504
+ 5 14841
= 14842 8
+ 127 25
= 14844 14413
spec 9567 5 9568
spec 14845 364 14846
refl 14840
law 14848
subst 14843 14839 14772 14847 14849
spec 9577 14502 9578
subst 14838 14840 14773 14850 14851
+ 364 13
+ 112 14853
+ 512 890
+ 127 14855
= 14856 128
= 14855 1
+ 1 475
+ 5 8951
= 14860 8
refl 14859
law 14862
subst 14861 475 14502 14608 14863
spec 14798 5 14804
subst 14858 14859 14834 14864 14865
refl 14854
law 14867
subst 14857 14853 14834 14866 14868
+ 5382 1
+ 127 2298
= 14870 14871
+ 475 1
= 14873 9564
all 14874
spec 23 112 1647
spec 14875 364 14876
spec 14872 13 14877
subst 14833 14854 14835 14869 14878
subst 14833 14835 14773 14852 14879
+ 5372 8
+ 5382 18
= 14882 14870
refl 14881
law 14884
subst 14883 8 13 9366 14885
+ 1 18
= 14767 14887
refl 14764
law 14889
subst 14888 4912 5372 5377 14890
subst 14771 14881 14831 14886 14891
subst 14771 14831 14773 14880 14892
subst 14771 14773 14774 14830 14893
subst 14770 113 17 14493 14894
subst 14768 475 127 14483 14895
mp 14765 14766 14896
intro 14897
mp 14763 1647 14898
intro 14899
gen 14900
mp 116 1647 14901
intro 14902
dne 14903
mp 14758 1647 14904
intro 14905
gen 14906
mp 131 1647 14907
intro 14908
dne 14909
intro 14910
intro 14911
gen 14912
gen 14913
gen 14914
gen 14915
mp 145 14753 14916
intro 14917
= 9575 17
spec 2295 8 1647
+ 364 18
= 14921 1
= 14921 13
= 1 6644
subst 14924 6779 112 1647 6786
subst 1904 112 6779 14925 1906
+ 1 6435
+ 6644 5
= 1 14928
= 14928 1
+ 6977 5
= 14931 1
+ 5 2425
spec 32 127 9424
+ 17 475
= 14935 25
spec 9331 1 9332
refl 9576
law 14938
subst 14936 128 2425 14937 14939
+ 6977 1
+ 17 790
= 14941 14942
spec 9067 127 9068
spec 14943 1 14944
subst 14932 9576 14933 14940 14945
subst 14932 14933 14927 14934 14946
= 14928 13
spec 9331 5 9332
refl 9875
law 14950
subst 14948 6779 6435 14949 14951
subst 14930 14435 14927 14947 14952
subst 14929 9875 14927 14953 14951
+ 127 13
+ 364 890
= 14956 1
+ 5 6644
= 14958 8
refl 14823
law 14960
subst 14959 6779 6435 14949 14961
all 14798
spec 34 127 1647
spec 14963 1 14964
spec 9566 5 14965
subst 14957 14823 14927 14962 14966
= 14921 790
refl 9575
law 14969
subst 14968 8 13 9366 14970
subst 14922 14955 14927 14967 14971
subst 14922 14927 9875 14954 14972
subst 14923 6779 112 14926 14973
subst 14922 113 17 14493 14974
mp 14919 14920 14975
intro 14976
mp 2297 1647 14977
intro 14978
gen 14979
mp 116 1647 14980
intro 14981
dne 14982
mp 3930 1647 14983
intro 14984
gen 14985
mp 116 1647 14986
intro 14987
dne 14988
intro 14989
intro 14990
gen 14991
gen 14992
gen 14993
mp 126 14918 14994
intro 14995
= 11721 1
spec 106 0 1647
= 11723 1
subst 14999 5 1 1647 11727
mp 14997 14998 15000
intro 15001
intro 15002
gen 15003
gen 15004
mp 111 14996 15005
intro 15006
= 11748 193
spec 100 51 1647
= 1 6
subst 15010 193 216 11766 14224
subst 11752 216 193 15011 11750
mp 15008 15009 15012
intro 15013
gen 15014
mp 103 15007 15015
intro 15016
spec 95 1 1647
spec 3 1 1647
mp 3 15018 15019
intro 15020
gen 15021
mp 98 15017 15022
intro 15023
= 1881 1
spec 90 0 1647
mp 15025 15026 11756
intro 15027
gen 15028
mp 93 15024 15029
intro 15030
* 69 193
* 5 193
* 17 15033
= 15032 15034
imp 84 15035
all 15036
* 59 0
* 5 4604
= 15038 15039
ind 84
* 69 0
= 15042 1
* 5 0
* 17 0
= 15045 70
= 1 15044
mul0 1
law 15048
refl 4604
law 15050
subst 15047 4604 0 15049 15051
refl 15044
law 15053
subst 15046 0 4604 15052 15054
= 1 15045
mul0 5
law 15057
subst 15056 15044 0 15058 15054
subst 1852 15044 15039 15055 15059
mul0 59
law 15061
subst 15043 0 15039 15060 15062
mp 15040 15041 15063
* 348 6
= 15065 1
+ 82 69
* 348 5
+ 15068 348
= 15069 1
+ 83 69
+ 12438 348
= 15072 1
+ 59 5
* 17 15074
+ 69 17
* 112 15076
= 15077 238
* 17 6
= 1 15079
mulS 5 1
law 15081
refl 15033
law 15083
subst 15080 15033 15074 15082 15084
refl 15075
law 15086
subst 15078 15074 15033 15085 15087
= 1 15077
* 112 1599
+ 12438 238
= 15090 15091
spec 10007 59 10008
spec 15092 5 15093
subst 15089 15075 15071 15094 15087
subst 15073 15075 15034 15088 15095
= 15069 11505
refl 15067
law 15098
subst 15097 82 83 1647 15099
subst 15070 15071 15034 15096 15100
mulS 69 1
law 15102
subst 15066 15067 15034 15101 15103
intro 15104
gen 15105
mp 15037 15064 15106
gen 15107
gen 15108
mp 87 15031 15109
intro 15110
* 5456 5
= 15112 1
* 1 18
* 5 5456
= 15115 1
+ 1918 64
+ 9784 5332
= 15118 1
+ 70 64
+ 148 5332
= 15121 1581
spec 66 1 1647
spec 65 5 15123
refl 15120
law 15125
subst 15122 64 59 15124 15126
+ 1 5332
= 15118 15128
spec 65 17 15123
refl 15117
law 15131
subst 15129 1918 70 15130 15132
subst 15119 15120 77 15127 15133
* 5 113
+ 9784 59
= 15135 15136
spec 73 17 9214
spec 15137 5 15138
subst 15116 15117 77 15134 15139
* 5456 1
* 1 5456
= 15141 15142
spec 66 18 1647
spec 15143 1 15144
subst 15113 15114 77 15140 15145
gen 15146
gen 15147
gen 15148
mp 81 15111 15149
intro 15150
* 17 14248
* 17 193
+ 69 15153
= 15152 15154
imp 72 15155
all 15156
* 5 1881
+ 59 15044
= 15158 15159
ind 72
* 17 11721
= 15162 1
= 69 1
+ 59 0
+ 69 0
= 15166 1599
refl 15165
law 15168
subst 15167 0 15044 15059 15169
= 1 15166
add0 59
law 15172
subst 15171 15165 59 15173 15169
subst 15164 15165 15159 15170 15174
= 15162 70
refl 15158
law 15177
subst 15176 1881 1 11756 15178
subst 15163 59 15159 15175 15179
mp 15160 15161 15180
* 112 14262
= 15182 1
* 17 9
s 18
* 112 15185
= 15186 1
+ 68 17
* 112 18
+ 15189 112
= 15190 1
+ 71 17
+ 348 148
+ 15193 112
= 15194 1
+ 70 17
+ 69 15196
+ 148 112
+ 348 15198
= 15199 1568
* 112 6
= 1 15201
mulS 17 1
law 15203
refl 15153
law 15205
subst 15202 15153 15196 15204 15206
refl 15197
law 15208
subst 15200 15196 15153 15207 15209
+ 15193 1
+ 348 1581
= 15211 15212
+ 2031 1
+ 1532 8
= 15214 15215
all 15216
spec 23 69 1647
spec 15217 70 15218
spec 15213 17 15219
subst 15195 15197 15154 15210 15220
= 15190 6980
refl 15188
law 15223
subst 15222 68 71 1647 15224
subst 15191 15192 15154 15221 15225
mulS 17 8
law 15227
subst 15187 15188 15154 15226 15228
= 15182 238
addS 5 1
law 15231
refl 15152
law 15233
subst 15230 14248 9 15232 15234
subst 15183 15184 15154 15229 15235
intro 15236
gen 15237
mp 15157 15181 15238
gen 15239
gen 15240
mp 75 15151 15241
intro 15242
= 15033 13298
imp 65 15244
all 15245
= 4604 48
ind 65
= 15044 1
subst 15249 0 48 1914 15049
mp 15247 15248 15250
= 15079 1
= 15076 1
+ 64 5
* 6 17
= 1 15255
spec 62 1 1647
spec 61 5 15257
refl 13298
law 15259
subst 15256 13298 15254 15258 15260
= 15076 42
refl 15074
law 15263
subst 15262 59 64 1647 15264
subst 15253 15254 13298 15261 15265
subst 15252 15074 13298 15266 15082
intro 15267
gen 15268
mp 15246 15251 15269
gen 15270
mp 67 15243 15271
intro 15272
* 6 193
+ 15033 193
= 15274 15275
imp 61 15276
all 15277
+ 4604 0
= 13414 15279
ind 61
= 13418 1
+ 15044 0
= 1 15283
add0 4604
law 15285
refl 15279
law 15287
subst 15284 15279 4604 15286 15288
subst 1852 4604 15279 15289 15052
subst 15282 0 15279 15290 13422
mp 15280 15281 15291
* 168 6
= 15293 1
+ 2328 168
= 15295 1
+ 60 6
+ 69 5
+ 15298 168
= 15299 1
+ 60 5
s 15301
+ 15298 17
s 15303
= 15304 1
+ 15074 1
s 15306
+ 15076 5
s 15308
= 15309 1
+ 15074 193
+ 15076 6
= 15312 14250
refl 15311
law 15314
subst 15313 15074 15033 15085 15315
= 1 15312
addS 15074 1
law 15318
subst 15317 15311 15307 15319 15315
subst 15310 15311 15275 15316 15320
= 15304 193
+ 15298 1
+ 1599 5
= 15323 15324
+ 445 1
+ 1568 5
= 15326 15327
all 15328
spec 29 59 1647
spec 15329 1 15330
spec 15325 5 15331
refl 15302
law 15333
subst 15322 15301 15306 15332 15334
subst 15305 15307 15275 15321 15335
addS 60 5
law 15337
subst 15300 15302 15275 15336 15338
= 15295 14254
subst 15340 58 60 1647 13545
subst 15296 15297 15275 15339 15341
mulS 6 1
law 15343
subst 15294 13543 15275 15342 15344
intro 15345
gen 15346
mp 15278 15292 15347
gen 15348
mp 63 15273 15349
intro 15350
* 51 193
= 15352 193
imp 56 15353
all 15354
* 51 0
= 15356 0
ind 56
mul0 51
law 15359
mp 15357 15358 15360
* 51 6
= 15362 1
+ 55 51
+ 1278 51
= 15365 1
+ 55 0
s 15367
+ 1278 0
s 15369
= 15370 1
s 55
= 1279 193
refl 15372
law 15374
subst 15373 55 1 1647 15375
= 15370 193
add0 55
law 15378
refl 15368
law 15380
subst 15377 15367 55 15379 15381
subst 15371 15372 193 15376 15382
addS 55 0
law 15384
subst 15366 15368 193 15383 15385
mulS 51 1
law 15387
subst 15363 15364 193 15386 15388
intro 15389
gen 15390
mp 15355 15361 15391
mp 57 15351 15392
intro 15393
= 9160 1
+ 4604 1
+ 15044 5
= 15397 1
= 15397 13
refl 15396
law 15400
subst 15399 4604 0 15049 15401
subst 15398 2 1 15019 15402
mulS 1 0
law 15404
subst 15395 15396 1 15403 15405
gen 15406
mp 54 15394 15407
intro 15408
* 0 193
= 15410 0
imp 49 15411
all 15412
* 0 0
= 15414 0
ind 49
mul0 0
law 15417
mp 15415 15416 15418
* 0 6
= 15420 1
+ 48 0
+ 1899 0
= 15423 1
add0 48
law 15425
subst 15424 48 0 1647 15426
mulS 0 1
law 15428
subst 15421 15422 0 15427 15429
intro 15430
gen 15431
mp 15413 15419 15432
mp 50 15409 15433
intro 15434
= 113 25
imp 15436 2029
= 128 8
= 127 5
imp 15438 15439
all 15440
spec 40 17 1647
spec 15441 5 15442
spec 15437 1 15443
= 135 1
= 3078 1
spec 14 5 11749
subst 15446 13 8 15447 1647
subst 15445 42 8 15448 14345
mp 36 15444 15449
intro 15450
gen 15451
gen 15452
gen 15453
mp 47 15435 15454
intro 15455
+ 17 193
= 15457 14248
imp 15458 37
imp 38 15459
all 15460
= 11721 1881
imp 15462 104
ind 38
subst 14999 1881 1 11756 1647
subst 1549 11721 1 15465 14267
intro 15466
mp 15463 15464 15467
= 14305 9
inj 25 8
law 15470
+ 112 6
= 15472 1
subst 15473 14248 9 15232 1647
= 1 15472
addS 17 1
law 15476
refl 15457
law 15478
subst 15475 15457 14305 15477 15479
subst 14308 15457 9 15474 15480
mp 15469 15471 15481
mp 36 1647 15482
intro 15483
intro 15484
gen 15485
mp 15461 15468 15486
gen 15487
gen 15488
mp 41 15456 15489
intro 15490
+ 112 18
= 15492 1
+ 5456 5
= 15494 1
+ 890 1
+ 6299 1
= 15497 9853
spec 9067 17 9068
spec 15498 1 15499
= 15494 13
spec 6981 5 6982
refl 19
law 15503
subst 15501 18 890 15502 15504
subst 15495 15496 31 15500 15505
= 1 15494
+ 5456 1
= 15508 9852
spec 9877 5 9878
spec 15509 1 15510
subst 15507 19 20 15511 15504
subst 15493 19 31 15506 15512
gen 15513
gen 15514
gen 15515
mp 35 15491 15516
intro 15517
+ 17 13
+ 135 17
= 1 15520
spec 9877 1 9878
spec 9066 5 15522
refl 26
law 15524
subst 15521 26 15519 15523 15525
= 15492 113
refl 20
law 15528
subst 15527 8 13 9366 15529
subst 15493 15519 26 15526 15530
subst 15495 20 26 15531 15511
gen 15532
gen 15533
gen 15534
mp 30 15518 15535
intro 15536
+ 18 193
+ 17 14248
= 15538 15539
imp 21 15540
all 15541
+ 8 0
+ 5 1881
= 15543 15544
ind 21
+ 18 0
= 15547 1
= 18 25
= 1 11721
refl 1881
law 15551
subst 15550 1881 1 11756 15552
refl 8
law 15554
subst 15549 1 1881 15553 15555
add0 8
law 15557
subst 15548 8 15544 15556 15558
mp 15545 15546 15559
+ 5456 6
= 15561 1
s 19
s 15494
= 15564 1
s 20
s 15492
= 15567 1
+ 17 9
+ 112 15185
= 15570 113
= 1 14262
subst 15572 14248 9 15232 14278
refl 15569
law 15574
subst 15571 9 14248 15573 15575
= 1 15570
addS 17 8
law 15578
subst 15577 15569 15566 15579 15575
subst 15568 15569 15539 15576 15580
= 15564 193
refl 15563
law 15583
subst 15582 19 20 1647 15584
subst 15565 15566 15539 15581 15585
addS 18 1
law 15587
subst 15562 15563 15539 15586 15588
intro 15589
gen 15590
mp 15542 15560 15591
gen 15592
gen 15593
mp 24 15537 15594
intro 15595
= 14248 11691
imp 14 15597
all 15598
= 1881 2
ind 14
+ 0 5
= 1 15602
refl 2
law 15604
subst 15603 2 1 15019 15605
subst 14997 1 2 15606 11756
mp 15600 15601 15607
= 15185 1
s 13
= 1 11694
spec 11 1 1647
spec 10 5 15612
subst 15611 11691 15610 15613 11768
= 15185 193
refl 9
law 15616
subst 15615 8 13 1647 15617
subst 15609 15610 11691 15614 15618
subst 14263 9 11691 15619 15232
intro 15620
gen 15621
mp 15599 15608 15622
gen 15623
mp 16 15596 15624
intro 15625
+ 6 193
s 14248
= 15627 15628
imp 10 15629
all 15630
+ 193 0
= 15632 11753
ind 10
+ 6 0
= 15635 1
subst 14201 1 1881 15553 14224
add0 193
law 15638
subst 15636 193 11753 15637 15639
mp 15633 15634 15640
+ 168 6
= 15642 1
s 7
s 11697
= 15645 1
s 9
s 15185
= 15648 193
refl 15647
law 15650
subst 15649 9 14248 15573 15651
= 15645 193
refl 15644
law 15654
subst 15653 7 9 1647 15655
subst 15646 15647 15628 15652 15656
addS 6 1
law 15658
subst 15643 15644 15628 15657 15659
intro 15660
gen 15661
mp 15631 15641 15662
gen 15663
mp 12 15626 15664
intro 15665
+ 0 193
= 15667 193
imp 3 15668
all 15669
ind 3
mp 6231 15671 6281
+ 0 6
= 15673 1
s 2
s 15602
= 15676 193
refl 15675
law 15678
subst 15677 2 1 1647 15679
addS 0 1
law 15681
subst 15674 15675 193 15680 15682
intro 15683
gen 15684
mp 15670 15672 15685
mp 4 15666 15686"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 8
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 8 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 4 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n9) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n13)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + 0)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, (((n14 + n19) = n9) → False)) → False) → (((n14 + n15) = n9) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n16)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n15) * n1))) + n17)) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ n14) * n11))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 + (n16 * n17))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) → False)) → False) → (((∀ n19 : Nat, ((n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + (n18 + (n16 * n17)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) + n12)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + (n13 + n12))) → False)) → False) → False)) → False))))))))))) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, (((n9 + n14) = n3) → False)) → False) → (((n9 + n10) = n3) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n9) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n9) * n5))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 + (n11 * n12))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (n13 + (n11 * n12)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = (n7 + n6)))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = 0) → False)) → False) → (((n5 + n6) = 0) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ 0))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (((n5 + n6) = (Nat.succ 0)) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n5 : Nat, ((n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n4)) → False)) → False) → False)) → False) → (n4 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n3 : Nat, ((n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, (((n8 + n13) = n3) → False)) → False) → (((n8 + n9) = n3) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) → False)) → False) → (((∀ n13 : Nat, ((n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + (n7 + n6))) → False)) → False) → False)) → False))))))))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + n12) = n3) → False)) → False) → (((n7 + n8) = n3) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))) → False)) → False) → False)) → False))))))))))) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n4) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) = n5) → False)) → False)))))))))))))) → (((((Nat.succ 0) = (Nat.succ 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (n2 = (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n9) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ 0) * n11))) + 0)))) → ((∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, ((n14 + n19) = n9)) → (((n14 + n15) = n9) → (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n14) * n1))) + n16)))) → (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n15) * n1))) + n17)))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n14) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ n14) * n11))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 + (n16 * n17))) + n19) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n11)))) ∧ (∃ n19 : Nat, (n10 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n11))) + (n18 + (n16 * n17)))))))))))))))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n11))) + n12)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + n12)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n1))) + (n13 + n12))))))))))))))) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, ((n9 + n14) = n3)) → (((n9 + n10) = n3) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n9) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n9) * n5))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 + (n11 * n12))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n5))) + (n13 + (n11 * n12)))))))))))))))) → (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + n8)))) → (n8 = (n7 + n6)))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = 0)) → (((n5 + n6) = 0) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n4)))) → (n4 = (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + (Nat.succ (Nat.succ 0)))))) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (((n5 + n6) = (Nat.succ 0)) → (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n5) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 + (n7 * n8))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n3))) + (n9 + (n7 * n8)))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))) ∧ (∃ n5 : Nat, (n2 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n4)))) → (n4 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n3 : Nat, (n0 = ((n3 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, ((n8 + n13) = n3)) → (((n8 + n9) = n3) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n8) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ n8) * n5))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 + (n10 * n11))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n5)))) ∧ (∃ n13 : Nat, (n4 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n5))) + (n12 + (n10 * n11)))))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6)))) → ((∃ n8 : Nat, (((Nat.succ (n7 + n6)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n1))) + (n7 + n6))))))))))))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, ((n7 + n12) = n3)) → (((n7 + n8) = n3) → (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n7) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 + (n9 * n10))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + (n11 + (n9 * n10)))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n5)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n5))) + n6))))))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, ((n4 + n6) = n3)) → ((∃ n6 : Nat, ((n4 + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n4)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) * n6) = n5))))))))))))))) ∧ (((Nat.succ 0) = (Nat.succ 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = n0))))) → (n2 = n3))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))))))))))) :=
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
