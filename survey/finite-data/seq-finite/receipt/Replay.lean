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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
= 9 0
imp 10 5
all 11
imp 12 5
= 3 1
imp 13 14
imp 8 15
all 16
all 17
s 3
+ 19 1
= 20 0
imp 21 5
all 22
imp 23 5
imp 24 5
imp 25 8
all 26
all 27
s 19
+ 29 1
s 0
= 30 31
imp 32 5
all 33
imp 34 5
imp 24 35
all 36
all 37
imp 35 24
all 39
all 40
z
s 42
+ 43 1
= 44 19
imp 45 5
all 46
imp 47 5
all 48
+ 31 1
= 50 19
imp 51 5
all 52
imp 53 5
imp 8 54
all 55
all 56
imp 54 8
all 58
all 59
imp 14 5
= 50 3
imp 62 5
all 63
imp 64 5
imp 61 65
imp 8 66
all 67
all 68
v n3
s 70
+ 71 1
= 72 0
imp 73 5
all 74
imp 75 5
= 72 3
imp 77 5
all 78
imp 79 5
imp 65 80
imp 76 81
all 82
all 83
all 84
s 9
= 86 0
= 20 70
imp 88 5
all 89
imp 90 5
imp 87 91
all 92
all 93
all 94
+ 70 3
s 96
v n4
= 97 98
s 2
= 100 98
s 98
+ 102 1
= 103 70
imp 104 5
all 105
imp 106 5
imp 107 24
imp 101 108
imp 99 109
all 110
all 111
all 112
all 113
all 114
imp 115 5
imp 95 116
imp 117 5
imp 118 5
imp 85 119
imp 120 5
imp 121 5
imp 69 122
imp 123 5
imp 124 5
imp 60 125
imp 126 5
imp 127 5
imp 57 128
imp 129 5
imp 130 5
imp 49 131
imp 132 5
imp 133 5
imp 41 134
imp 135 5
imp 136 5
imp 38 137
imp 138 5
imp 139 5
imp 28 140
imp 141 5
imp 142 5
imp 18 143
imp 144 5
* 102 3
s 146
= 72 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 70
= 0 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
v n6
= 50 161
imp 162 5
all 163
imp 164 5
v n7
* 31 166
s 167
= 20 168
imp 169 5
all 170
imp 171 5
v n8
* 1 168
+ 174 3
= 173 175
imp 176 5
all 177
imp 178 5
imp 179 5
imp 172 180
imp 181 5
* 31 70
s 183
= 20 184
imp 185 5
all 186
imp 187 5
* 1 184
+ 189 3
= 98 190
imp 191 5
all 192
imp 193 5
imp 194 5
imp 188 195
imp 196 5
imp 182 197
imp 165 198
all 199
all 200
imp 201 5
imp 160 202
imp 203 5
imp 204 5
all 205
imp 206 5
imp 207 5
all 208
imp 209 5
all 210
all 211
all 212
all 213
s 43
+ 215 1
* 19 98
s 217
= 216 218
imp 219 5
all 220
imp 221 5
v n5
* 1 218
+ 224 43
= 223 225
imp 226 5
all 227
imp 228 5
imp 229 5
imp 222 230
imp 231 5
imp 232 5
imp 91 233
all 234
* 19 70
s 236
= 216 237
imp 238 5
all 239
imp 240 5
* 1 237
+ 242 43
= 98 243
imp 244 5
all 245
imp 246 5
imp 247 5
imp 241 248
imp 249 5
imp 250 8
imp 235 251
all 252
all 253
all 254
all 255
imp 250 5
imp 24 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 24 233
all 263
imp 264 5
imp 250 265
imp 266 5
imp 267 5
imp 24 268
imp 269 5
imp 270 5
all 271
imp 272 5
imp 262 273
all 274
all 275
all 276
imp 277 5
imp 256 278
imp 279 5
imp 280 5
imp 214 281
imp 282 5
imp 283 5
imp 145 284
imp 285 5"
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
imp 173 108
all 227
all 228
+ 51 1
= 230 6
imp 231 89
all 232
imp 233 89
all 234
= 230 17
imp 236 89
all 237
imp 238 89
= 230 5
imp 240 89
all 241
imp 242 89
= 230 69
imp 244 89
all 245
imp 246 89
imp 243 247
imp 239 248
all 249
all 250
* 112 1
= 252 17
imp 253 89
all 254
imp 255 89
= 252 69
imp 257 89
all 258
imp 259 89
imp 256 260
all 261
all 262
all 263
= 25 69
imp 265 89
all 266
imp 267 89
imp 243 268
all 269
all 270
= 8 112
imp 272 89
all 273
imp 274 89
= 59 17
imp 276 89
all 277
imp 278 89
imp 275 279
imp 243 280
all 281
imp 121 89
imp 282 283
imp 284 89
imp 285 89
imp 243 286
imp 287 89
imp 288 89
all 289
imp 290 89
all 291
all 292
s 112
= 7 294
imp 295 89
all 296
imp 297 89
* 294 1
+ 299 5
= 300 17
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
* 168 112
s 313
= 7 314
imp 315 89
all 316
imp 317 89
* 314 1
+ 319 5
= 320 127
imp 321 89
all 322
imp 323 89
imp 324 89
imp 318 325
imp 326 89
* 1 314
+ 328 5
= 127 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 318 334
imp 335 89
imp 327 336
all 337
all 338
all 339
all 340
imp 336 89
all 342
imp 343 89
all 344
all 345
all 346
imp 243 197
all 348
* 5 5
* 5 350
s 351
= 58 352
imp 353 89
all 354
imp 355 89
imp 243 356
all 357
* 112 17
* 359 59
* 148 70
= 360 361
all 362
all 363
all 364
all 365
= 230 127
imp 367 89
all 368
imp 369 89
= 8 127
imp 371 89
all 372
imp 373 89
v n5
= 59 375
imp 376 89
all 377
imp 378 89
imp 374 379
imp 243 380
all 381
= 25 112
imp 383 89
all 384
imp 385 89
* 168 375
s 387
* 388 5
* 294 375
s 390
* 391 1
s 392
= 389 393
imp 394 89
all 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 219 400
imp 386 401
imp 382 402
imp 370 403
all 404
all 405
all 406
all 407
s 70
* 5 409
+ 410 1
* 17 411
s 412
s 69
* 414 409
= 413 415
all 416
all 417
all 418
= 59 112
imp 420 89
all 421
imp 422 89
imp 204 423
imp 243 424
all 425
= 7 112
imp 427 89
all 428
imp 429 89
* 6 127
s 431
* 432 1
* 294 127
s 434
* 435 17
s 436
= 433 437
imp 438 89
all 439
imp 440 89
imp 430 441
all 442
imp 443 89
all 444
imp 445 89
imp 426 446
imp 239 447
all 448
all 449
s 299
+ 359 5
* 451 452
+ 17 453
* 1 452
+ 455 17
* 456 294
+ 457 5
= 454 458
all 459
all 460
all 461
all 462
= 169 435
imp 464 89
all 465
imp 466 89
* 1 435
+ 468 17
= 375 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 467 474
imp 475 89
* 435 1
= 477 5
imp 478 89
all 479
imp 480 89
+ 375 5
= 482 469
imp 483 89
all 484
imp 485 89
imp 486 89
imp 467 487
imp 488 89
imp 481 489
imp 476 490
all 491
all 492
all 493
all 494
all 495
= 230 112
imp 497 89
all 498
imp 499 89
= 59 127
imp 501 89
all 502
imp 503 89
imp 275 504
imp 243 505
all 506
= 5 469
imp 508 89
all 509
imp 510 89
imp 511 89
imp 467 512
imp 513 89
= 169 375
imp 515 89
all 516
imp 517 89
v n6
* 168 519
s 520
= 7 521
imp 522 89
all 523
imp 524 89
v n7
* 1 521
+ 527 5
= 526 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 525 533
imp 534 89
= 112 528
imp 536 89
all 537
imp 538 89
imp 539 89
imp 525 540
imp 541 89
imp 535 542
imp 518 543
all 544
all 545
imp 546 89
imp 514 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 275 552
imp 507 553
imp 500 554
all 555
all 556
all 557
all 558
imp 336 374
all 560
all 561
all 562
all 563
s 127
+ 565 1
s 375
= 566 567
imp 568 89
all 569
imp 570 89
* 565 5
+ 572 112
= 573 375
* 565 1
+ 575 17
= 576 375
imp 577 204
imp 574 578
imp 571 579
all 580
all 581
all 582
all 583
all 584
all 585
= 169 294
imp 587 89
all 588
imp 589 89
+ 299 17
= 591 127
imp 592 89
all 593
imp 594 89
imp 595 89
imp 590 596
imp 597 89
= 300 127
imp 599 89
all 600
imp 601 89
imp 602 89
imp 298 603
imp 604 89
imp 605 104
imp 598 606
all 607
all 608
all 609
all 610
imp 336 327
all 612
all 613
all 614
all 615
= 7 435
imp 617 89
all 618
imp 619 89
+ 468 5
= 375 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 620 626
imp 627 89
imp 628 104
imp 476 629
all 630
all 631
all 632
all 633
all 634
= 128 5
imp 636 89
all 637
imp 638 89
* 168 127
s 640
= 7 641
imp 642 89
all 643
imp 644 89
* 1 641
+ 646 5
= 112 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 645 652
imp 653 89
imp 535 654
imp 518 655
all 656
all 657
imp 658 89
all 659
imp 660 89
imp 639 661
imp 282 662
imp 243 663
all 664
all 665
all 666
all 667
+ 294 1
s 572
= 669 670
imp 671 89
all 672
imp 673 89
* 1 670
+ 675 112
= 17 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 674 681
imp 682 89
= 169 519
imp 684 89
all 685
imp 686 89
* 168 526
s 688
= 7 689
imp 690 89
all 691
imp 692 89
v n8
* 1 689
+ 695 5
= 694 696
imp 697 89
all 698
imp 699 89
imp 700 89
imp 693 701
imp 702 89
imp 703 336
imp 687 704
all 705
all 706
imp 707 89
imp 683 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
all 716
all 717
all 718
all 719
imp 219 89
imp 721 108
all 722
all 723
s 6
+ 725 1
= 726 168
imp 727 89
all 728
imp 729 89
imp 219 730
all 731
all 732
imp 730 219
all 734
all 735
= 669 17
imp 737 89
all 738
imp 739 89
= 669 5
imp 741 89
all 742
imp 743 89
imp 186 744
imp 740 745
all 746
all 747
all 748
= 9 17
imp 750 430
all 751
all 752
all 753
s 135
= 755 127
s 25
= 757 127
= 566 112
imp 759 89
all 760
imp 761 89
imp 762 219
imp 758 763
imp 756 764
all 765
all 766
all 767
all 768
all 769
s 51
+ 771 1
= 772 432
imp 773 89
all 774
imp 775 89
* 1 432
+ 777 51
= 375 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 776 783
imp 784 89
imp 785 89
imp 430 786
all 787
* 6 112
s 789
= 772 790
imp 791 89
all 792
imp 793 89
* 1 790
+ 795 51
= 127 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 794 801
imp 802 89
imp 803 108
imp 788 804
all 805
all 806
all 807
all 808
imp 803 89
imp 219 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 219 786
all 816
imp 817 89
imp 803 818
imp 819 89
imp 820 89
imp 219 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 815 826
all 827
all 828
all 829
imp 830 89
imp 809 831
imp 832 89
imp 833 89
imp 720 834
imp 835 89
imp 770 89
imp 754 837
imp 838 89
imp 839 89
imp 749 840
imp 841 89
imp 842 89
imp 211 843
imp 844 89
imp 845 89
imp 229 846
imp 847 89
imp 848 89
imp 176 849
imp 850 89
imp 851 89
imp 235 852
imp 853 89
imp 854 89
imp 736 855
imp 856 89
imp 857 89
imp 733 858
imp 859 89
imp 860 89
imp 724 861
imp 862 89
imp 863 89
imp 215 864
imp 865 89
hyp
mp 215 867 867
mp 724 867 867
mp 733 867 867
mp 736 867 867
mp 235 867 867
mp 176 867 867
mp 229 867 867
mp 211 867 867
mp 749 867 867
mp 754 867 867
mp 770 877 867
intro 878
mp 839 876 879
intro 880
mp 842 875 881
intro 882
mp 845 874 883
intro 884
mp 848 873 885
intro 886
mp 851 872 887
intro 888
mp 854 871 889
intro 890
mp 857 870 891
intro 892
mp 860 869 893
intro 894
mp 863 868 895
intro 896
mp 866 867 897
mp 720 867 867
spec 225 1 867
spec 224 5 900
spec 787 1 867
mp 219 902 867
mp 803 903 867
intro 904
mp 721 901 905
intro 906
intro 907
gen 908
gen 909
gen 910
gen 911
mp 809 867 912
= 7 168
imp 914 89
all 915
imp 916 89
imp 917 810
imp 918 89
imp 919 89
all 920
imp 921 89
imp 917 821
imp 923 89
imp 924 89
all 925
imp 926 89
imp 922 927
imp 827 928
all 929
= 7 0
imp 931 89
all 932
imp 933 89
* 6 17
s 935
= 772 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 51
= 112 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 934 950
imp 951 89
imp 952 89
all 953
imp 954 89
all 811
imp 956 89
imp 949 957
imp 958 89
imp 959 89
imp 934 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 955 965
ind 827
imp 934 821
imp 968 89
imp 969 89
all 970
imp 971 89
spec 181 1 867
= 169 0
imp 974 89
all 975
imp 976 89
imp 97 186
imp 977 978
imp 108 744
imp 740 980
all 981
spec 125 193 867
spec 982 0 983
spec 979 1 984
mp 934 985 867
spec 97 1 867
mp 97 986 987
mp 180 973 988
intro 989
dne 990
intro 991
mp 949 867 867
intro 993
intro 994
mp 951 867 995
intro 996
dne 997
mp 949 992 998
intro 999
mp 934 867 867
intro 1001
intro 1002
mp 951 867 1003
intro 1004
dne 1005
mp 934 1000 1006
intro 1007
mp 952 1008 867
mp 972 867 1009
intro 1010
gen 1011
mp 954 867 1012
intro 1013
dne 1014
intro 1015
mp 966 967 1016
imp 815 89
* 6 375
s 1019
= 772 1020
imp 1021 89
all 1022
imp 1023 89
* 1 1020
+ 1025 51
= 519 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
imp 1033 89
imp 219 1034
all 1035
imp 1036 89
imp 785 1037
imp 1038 89
imp 1039 89
imp 298 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 1 5
imp 1046 89
imp 787 89
imp 1048 89
all 1049
imp 1050 89
spec 1049 1 867
spec 210 1 867
spec 209 5 1053
spec 228 1 867
spec 227 5 1055
mp 917 1056 867
mp 204 1054 1057
mp 1047 1058 867
mp 219 867 1059
mp 803 1060 867
intro 1061
mp 812 1052 1062
intro 1063
mp 1051 867 1064
intro 1065
dne 1066
mp 1045 867 1067
intro 1068
= 169 168
imp 1070 89
all 1071
imp 1072 89
= 772 314
imp 1074 89
all 1075
imp 1076 89
+ 328 51
= 127 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1077 1083
imp 1084 89
imp 788 89
imp 1085 1086
imp 1087 89
imp 1088 89
imp 1073 1089
imp 1090 89
spec 1043 5 867
spec 92 6 867
mp 1073 867 1093
subst 785 1 5 867 867
mp 1085 867 1095
= 7 127
imp 1097 89
all 1098
imp 1099 89
imp 1100 1034
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
spec 1103 1 867
mp 430 867 867
mp 785 1107 867
intro 1108
mp 1048 1106 1109
intro 1110
mp 1105 867 1111
intro 1112
intro 1113
gen 1114
mp 788 1096 1115
intro 1116
mp 1088 1094 1117
intro 1118
mp 1091 1092 1119
intro 1120
mp 1045 867 1121
intro 1122
mp 1047 1069 1123
intro 1124
dne 1125
intro 1126
mp 803 867 867
intro 1128
intro 1129
mp 918 867 1130
intro 1131
dne 1132
mp 803 1127 1133
intro 1134
mp 917 867 867
intro 1136
intro 1137
mp 918 867 1138
intro 1139
dne 1140
mp 917 1135 1141
intro 1142
mp 919 1143 867
mp 1045 867 1144
intro 1145
gen 1146
mp 921 867 1147
intro 1148
dne 1149
mp 927 867 1150
intro 1151
mp 815 867 867
spec 1043 1 867
= 25 168
imp 1155 89
all 1156
imp 1157 89
= 169 112
imp 1159 89
all 1160
imp 1161 89
imp 121 186
imp 1162 1163
spec 982 5 983
spec 1164 6 1165
mp 219 1166 867
spec 102 5 867
mp 1158 1167 1168
mp 917 867 1169
mp 817 1128 867
intro 1171
mp 820 1170 1172
intro 1173
mp 924 1154 1174
intro 1175
intro 1176
mp 817 867 867
intro 1178
intro 1179
mp 819 867 1180
intro 1181
dne 1182
mp 817 1177 1183
intro 1184
mp 819 867 1130
intro 1186
dne 1187
mp 803 1185 1188
intro 1189
mp 820 867 867
intro 1191
intro 1192
mp 822 867 1193
intro 1194
dne 1195
mp 820 1190 1196
intro 1197
mp 219 867 867
intro 1199
intro 1200
mp 822 867 1201
intro 1202
dne 1203
mp 219 1198 1204
intro 1205
mp 823 1206 867
mp 1045 867 1207
intro 1208
gen 1209
mp 825 1153 1210
intro 1211
dne 1212
mp 927 867 1213
intro 1214
mp 1018 1152 1215
intro 1216
dne 1217
intro 1218
intro 1219
gen 1220
mp 930 1017 1221
gen 1222
gen 1223
mp 830 913 1224
intro 1225
mp 833 899 1226
intro 1227
mp 836 898 1228
intro 1229
intro 1230
+ 6 127
+ 1232 1
+ 17 127
= 1233 1234
imp 1235 89
all 1236
imp 1237 89
+ 168 5
+ 1239 1
= 1240 135
imp 1241 89
all 1242
imp 1243 89
imp 1244 1162
+ 294 5
+ 1246 1
= 1247 18
imp 1248 89
all 1249
imp 1250 89
imp 1251 740
all 1252
spec 166 193 867
spec 1253 5 1254
spec 1245 112 1255
+ 565 5
+ 1257 1
= 1258 1234
imp 1259 89
all 1260
imp 1261 89
= 1233 1257
imp 1263 89
all 1264
imp 1265 89
+ 168 375
+ 1267 1
+ 567 17
= 1268 1269
imp 1270 89
all 1271
imp 1272 89
+ 1269 1
= 1274 5
imp 1275 89
all 1276
imp 1277 89
= 1268 5
imp 1279 89
all 1280
imp 1281 89
imp 1278 1282
imp 1273 1283
+ 5 112
+ 294 519
+ 1286 1
= 1287 17
imp 1288 89
all 1289
imp 1290 89
= 1287 5
imp 1292 89
all 1293
imp 1294 89
imp 108 1295
imp 1291 1296
all 1297
+ 193 112
spec 125 1299 867
spec 1298 669 1300
spec 1284 1285 1301
= 1299 669
= 1232 1
imp 1304 1282
spec 110 1299 867
spec 1305 669 1306
+ 1 112
+ 51 1308
= 1 1257
= 1257 1
+ 51 112
+ 1312 1
+ 51 127
+ 1314 5
= 1315 1
+ 51 113
+ 127 5
+ 51 1318
= 1319 230
+ 1 127
= 128 1321
spec 15 112 867
spec 1322 1 1323
refl 1317
law 1325
subst 1320 113 1308 1324 1326
+ 1314 1
+ 51 128
= 1328 1329
+ 51 5
+ 1331 1
+ 51 8
= 1332 1333
all 1334
spec 23 51 867
spec 1335 112 1336
spec 1330 1 1337
subst 1316 1317 1309 1327 1338
= 1257 13
= 565 1
+ 112 51
spec 1322 51 1323
+ 127 51
= 1 1344
= 1344 1
+ 112 0
s 1347
+ 127 0
s 1349
= 1350 193
add0 112
law 1352
refl 1348
law 1354
subst 1351 1347 112 1353 1355
addS 112 0
law 1357
subst 1346 1348 294 1356 1358
refl 1342
law 1360
subst 1345 1342 294 1359 1361
subst 1341 1342 1312 1343 1362
refl 669
law 1364
subst 1340 294 1312 1363 1365
subst 1311 1313 1309 1339 1366
subst 1310 669 1309 1367 1365
+ 230 112
spec 1335 1 1336
spec 1334 112 1370
= 1232 1321
= 6 1
+ 1 51
spec 15 1 867
spec 14 51 1375
+ 5 51
= 1 1377
= 1377 1
+ 1 0
s 1380
+ 5 0
s 1382
= 1383 193
add0 1
law 1385
refl 1381
law 1387
subst 1384 1380 1 1386 1388
addS 1 0
law 1390
subst 1379 1381 193 1389 1391
refl 1374
law 1393
subst 1378 1374 193 1392 1394
subst 1373 1374 230 1376 1395
refl 1299
law 1397
subst 1372 193 230 1396 1398
subst 1304 1369 1309 1371 1399
subst 1304 1309 669 1368 1400
mp 1303 1307 1401
mp 1266 1302 1402
= 134 1234
imp 1404 89
all 1405
imp 1406 89
= 1258 133
imp 1408 89
all 1409
imp 1410 89
+ 375 112
= 1274 1412
imp 1413 89
all 1414
imp 1415 89
+ 1412 1
= 1417 5
imp 1418 89
all 1419
imp 1420 89
imp 1421 1278
imp 1416 1422
s 519
+ 1424 112
+ 1425 1
= 1426 17
imp 1427 89
all 1428
imp 1429 89
= 1426 5
imp 1431 89
all 1432
imp 1433 89
imp 108 1434
imp 1430 1435
all 1436
spec 125 669 867
spec 1437 135 1438
spec 1423 1285 1439
= 159 133
imp 1441 89
all 1442
imp 1443 89
= 1258 135
imp 1445 89
all 1446
imp 1447 89
= 1274 133
imp 1449 89
all 1450
imp 1451 89
= 134 5
imp 1453 89
all 1454
imp 1455 89
imp 1456 1278
imp 1452 1457
spec 1437 25 1438
spec 1458 135 1459
+ 567 1
= 1461 127
imp 1462 89
all 1463
imp 1464 89
= 1274 1318
imp 1466 89
all 1467
imp 1468 89
imp 108 1469
imp 1465 1470
+ 1424 1
= 1472 375
imp 1473 89
all 1474
imp 1475 89
+ 1424 17
+ 1477 1
= 1478 482
imp 1479 89
all 1480
imp 1481 89
imp 108 1482
imp 1476 1483
all 1484
s 526
+ 1486 1
= 1487 112
imp 1488 89
all 1489
imp 1490 89
+ 1486 17
+ 1492 1
= 1493 135
imp 1494 89
all 1495
imp 1496 89
imp 108 1497
imp 1491 1498
all 1499
all 1500
spec 144 294 867
spec 1501 17 1502
spec 1485 1 1503
spec 1471 1 1504
mp 762 1505 867
spec 92 1 867
mp 92 1506 1507
mp 1448 1460 1508
+ 755 1
s 133
= 1510 1511
imp 1512 89
all 1513
imp 1514 89
+ 1511 1
= 1516 6
imp 1517 89
all 1518
imp 1519 89
imp 1520 1456
spec 228 25 867
spec 1521 135 1522
+ 375 1
= 1524 1511
imp 1525 89
all 1526
imp 1527 89
= 1510 375
imp 1529 89
all 1530
imp 1531 89
= 1516 519
imp 1533 89
all 1534
imp 1535 89
+ 519 1
= 1537 5
imp 1538 89
all 1539
imp 1540 89
= 1516 5
imp 1542 89
all 1543
imp 1544 89
imp 1541 1545
imp 1536 1546
s 1412
+ 1548 1
= 1549 17
imp 1550 89
all 1551
imp 1552 89
= 1549 5
imp 1554 89
all 1555
imp 1556 89
imp 108 1557
imp 1553 1558
all 1559
spec 125 757 867
spec 1560 127 1561
spec 1547 755 1562
= 755 1
imp 1564 1545
spec 110 757 867
spec 1565 127 1566
mp 758 1567 867
mp 1532 1563 1568
= 127 755
= 375 1
imp 1571 1541
spec 110 127 867
spec 1572 755 1573
= 1 1511
refl 755
law 1576
subst 1575 755 127 867 1577
mp 1570 1574 1578
mp 1528 1569 1579
mp 1515 1523 1580
mp 1444 1509 1581
mp 1411 1440 1582
= 135 1285
= 133 1
imp 1585 1421
spec 110 135 867
spec 1586 1285 1587
spec 1322 5 1323
mp 1584 1588 1589
mp 1407 1583 1590
mp 1262 1403 1591
mp 1238 1256 1592
intro 1593
intro 1594
intro 1595
gen 1596
gen 1597
gen 1598
gen 1599
gen 1600
mp 770 1231 1601
intro 1602
+ 193 5
= 1604 17
spec 428 5 867
+ 6 17
= 1607 1
+ 51 13
s 18
= 1 1610
= 1610 1
+ 13 51
+ 5 17
+ 1614 51
= 1615 1
+ 1 1331
+ 5 230
= 1618 1333
spec 34 1 867
spec 33 51 1620
spec 1619 5 1621
+ 1 1377
+ 17 51
+ 5 1624
= 1625 8
= 25 42
spec 15 5 867
spec 1627 51 1628
refl 1623
law 1630
subst 1626 1377 1331 1629 1631
+ 1614 1
= 1633 31
spec 23 1 867
spec 22 5 1635
spec 1634 51 1636
subst 1616 1623 1617 1632 1637
subst 1616 1617 1609 1622 1638
s 13
= 1 1615
+ 13 0
s 1642
+ 1614 0
s 1644
= 1645 193
add0 13
law 1647
refl 1643
law 1649
subst 1646 1642 13 1648 1650
addS 13 0
law 1652
subst 1616 1643 1640 1651 1653
refl 1613
law 1655
subst 1641 1613 1640 1654 1656
= 1610 193
spec 1627 1 1628
refl 9
law 1660
subst 1658 8 13 1659 1661
subst 1612 1640 1613 1657 1662
subst 1612 1613 1609 1639 1663
subst 1611 9 1609 1664 1661
+ 230 5
spec 1334 5 1370
= 1607 42
refl 1604
law 1669
subst 1668 193 230 1396 1670
subst 1608 1666 1609 1667 1671
subst 1608 1609 9 1665 1672
subst 1608 9 17 867 1673
mp 1605 1606 1674
intro 1675
intro 1676
gen 1677
gen 1678
gen 1679
mp 754 1603 1680
intro 1681
= 566 5
imp 1683 89
all 1684
imp 1685 89
imp 121 1686
imp 762 1687
= 1461 17
imp 1689 89
all 1690
imp 1691 89
= 1461 5
imp 1693 89
all 1694
imp 1695 89
imp 108 1696
imp 1692 1697
all 1698
spec 125 168 867
spec 1699 5 1700
spec 1688 1 1701
mp 740 1702 867
= 113 294
imp 1704 89
all 1705
imp 1706 89
imp 744 121
imp 1707 1708
= 128 17
imp 1710 89
all 1711
imp 1712 89
imp 108 639
imp 1713 1714
all 1715
spec 125 5 867
spec 1716 6 1717
spec 1709 1 1718
mp 1158 1719 1168
mp 186 1720 867
mp 108 1703 1721
intro 1722
intro 1723
gen 1724
gen 1725
gen 1726
mp 749 1682 1727
intro 1728
= 17 1
imp 1730 89
imp 1731 744
imp 121 1732
spec 210 5 867
spec 1733 1 1734
mp 108 1735 867
mp 187 1736 867
intro 1737
intro 1738
gen 1739
gen 1740
mp 211 1729 1741
intro 1742
= 669 6
imp 1744 89
all 1745
imp 1746 89
imp 1747 121
spec 228 5 867
spec 1748 1 1749
mp 173 1750 867
intro 1751
gen 1752
gen 1753
mp 229 1743 1754
intro 1755
imp 121 1747
spec 175 5 867
spec 1757 1 1758
mp 108 1759 867
intro 1760
gen 1761
gen 1762
mp 176 1756 1763
intro 1764
imp 97 234
spec 175 0 867
spec 1766 1 1767
mp 97 1768 987
gen 1769
mp 235 1765 1770
intro 1771
s 168
+ 1773 1
= 1774 6
imp 1775 89
all 1776
imp 1777 89
imp 1778 186
spec 228 193 867
spec 1779 5 1780
mp 730 1781 867
intro 1782
gen 1783
gen 1784
mp 736 1772 1785
intro 1786
imp 186 1778
spec 175 193 867
spec 1788 5 1789
mp 219 1790 867
intro 1791
gen 1792
gen 1793
mp 733 1787 1794
intro 1795
mp 721 901 867
intro 1797
gen 1798
gen 1799
mp 724 1796 1800
intro 1801
imp 275 1730
imp 121 1803
spec 214 5 867
spec 1804 1 1805
mp 108 1806 867
mp 204 1807 867
intro 1808
intro 1809
gen 1810
gen 1811
mp 215 1802 1812
intro 1813
imp 374 279
imp 243 1815
all 1816
+ 375 17
+ 1818 1
= 1819 5
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1826 89
imp 243 1827
imp 1828 89
imp 1829 89
all 1830
+ 519 112
+ 1832 1
= 1833 5
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
imp 282 1838
imp 1839 89
imp 1840 89
imp 243 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
spec 292 113 867
spec 1846 5 1847
* 567 5
s 1849
= 566 1850
imp 1851 89
all 1852
imp 1853 89
* 1 1850
+ 1855 127
= 17 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
= 169 526
imp 1864 89
all 1865
imp 1866 89
* 168 694
s 1868
= 7 1869
imp 1870 89
all 1871
imp 1872 89
v n9
* 1 1869
+ 1875 5
= 1874 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1873 1881
imp 1882 89
imp 1883 336
imp 1867 1884
all 1885
all 1886
imp 1887 89
imp 1863 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 703 654
imp 687 1897
all 1898
all 1899
imp 1900 89
all 1901
= 1524 5
imp 1903 89
all 1904
imp 1905 89
= 8 375
imp 1907 89
all 1908
imp 1909 89
imp 1910 279
imp 243 1911
all 1912
imp 1883 654
imp 1867 1914
all 1915
all 1916
imp 1917 89
all 1918
imp 1919 89
imp 1541 1920
imp 1913 1921
imp 243 1922
+ 526 1
= 1924 5
imp 1925 89
all 1926
imp 1927 89
* 168 1874
s 1929
= 7 1930
imp 1931 89
all 1932
imp 1933 89
v n10
* 1 1930
+ 1936 5
= 1935 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1934 1942
imp 1943 89
imp 1944 654
imp 518 1945
all 1946
all 1947
imp 1948 89
all 1949
imp 1950 89
imp 1928 1951
imp 282 1952
imp 243 1953
all 1954
+ 694 1
= 1956 5
imp 1957 89
all 1958
imp 1959 89
v n11
= 1961 528
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 525 1966
imp 1967 89
imp 1968 654
imp 518 1969
all 1970
all 1971
imp 1972 89
all 1973
imp 1974 89
imp 1960 1975
imp 282 1976
imp 243 1977
all 1978
all 1979
spec 667 127 867
spec 1980 112 1981
spec 1955 17 1982
spec 1923 1 1983
mp 243 1984 867
mp 1817 1985 867
= 1524 1818
imp 1987 89
all 1988
imp 1989 89
= 1537 1832
imp 1991 89
all 1992
imp 1993 89
imp 1837 1541
imp 1994 1995
= 1924 17
imp 1997 89
all 1998
imp 1999 89
imp 108 1928
imp 2000 2001
all 2002
spec 125 127 867
spec 2003 1318 2004
spec 1996 1 2005
= 1318 1318
spec 1988 5 867
refl 1318
law 2009
mp 2007 2008 2010
intro 2011
mp 1990 2006 2012
mp 1823 2013 867
mp 1906 1986 2014
* 1424 5
s 2016
= 1461 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 375
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
= 169 694
imp 2031 89
all 2032
imp 2033 89
imp 1944 336
imp 2034 2035
all 2036
all 2037
imp 2038 89
imp 2030 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
* 567 112
s 2048
= 566 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 127
= 5 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
= 7 388
imp 2063 89
all 2064
imp 2065 89
* 1 388
+ 2067 5
= 127 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
= 112 2068
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2066 2080
imp 2081 89
imp 2075 2082
imp 1867 2083
all 2084
all 2085
imp 2086 89
imp 2062 2087
imp 2088 89
imp 2089 89
all 2090
imp 1910 423
imp 243 2092
all 2093
= 8 519
imp 2095 89
all 2096
imp 2097 89
imp 2098 504
imp 243 2099
all 2100
* 1424 127
s 2102
= 169 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 17
= 5 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
= 375 528
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 525 2121
imp 2122 89
imp 2123 542
imp 2034 2124
all 2125
all 2126
imp 2127 89
imp 2116 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 275 2133
imp 2101 2134
imp 500 2135
imp 275 379
imp 243 2137
all 2138
= 169 391
imp 2140 89
all 2141
imp 2142 89
* 1 391
+ 2144 17
= 5 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
= 519 696
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 693 2157
imp 2158 89
= 112 696
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 693 2164
imp 2165 89
imp 2159 2166
imp 518 2167
all 2168
all 2169
imp 2170 89
imp 2152 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 374 2176
imp 2139 2177
imp 370 2178
all 2179
spec 558 1 867
spec 557 5 2181
spec 2180 112 2182
spec 2136 17 2183
mp 239 2184 867
mp 2094 2185 867
= 1833 17
imp 2187 89
all 2188
imp 2189 89
= 113 1832
imp 2191 89
all 2192
imp 2193 89
+ 526 127
= 128 2195
imp 2196 89
all 2197
imp 2198 89
+ 2195 1
= 2200 5
imp 2201 89
all 2202
imp 2203 89
imp 2204 639
imp 2199 2205
= 1524 17
imp 2207 89
all 2208
imp 2209 89
imp 108 1906
imp 2210 2211
all 2212
spec 125 17 867
spec 2213 1818 2214
spec 2206 5 2215
+ 17 375
= 2217 1818
spec 2192 375 867
= 113 1308
spec 15 17 867
spec 2220 375 2221
mp 2218 2219 2222
intro 2223
mp 2194 2216 2224
mp 2190 2225 867
mp 117 2186 2226
* 1486 5
s 2228
= 1472 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 519
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 169 1874
imp 2243 89
all 2244
imp 2245 89
* 168 1935
s 2247
= 7 2248
imp 2249 89
all 2250
imp 2251 89
* 1 2248
+ 2253 5
= 1961 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
imp 2261 336
imp 2246 2262
all 2263
all 2264
imp 2265 89
imp 2242 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
spec 2272 1 867
imp 1883 2082
imp 1867 2276
all 2277
all 2278
imp 2279 89
imp 2062 2280
imp 2281 89
spec 2042 17 867
mp 2062 867 867
= 669 694
imp 2285 89
all 2286
imp 2287 89
* 294 519
s 2289
= 7 2290
imp 2291 89
all 2292
imp 2293 89
* 1 2290
+ 2295 5
= 375 2296
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2294 2301
imp 2302 89
= 127 2296
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2294 2308
imp 2309 89
imp 2303 2310
imp 2288 2311
= 375 696
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 693 2317
imp 2318 89
imp 2159 2319
imp 2246 2320
all 2321
spec 2322 5 867
spec 2312 1 2323
mp 1867 2324 867
* 294 1874
s 2326
= 7 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 5
= 1935 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
imp 2340 2303
imp 2288 2341
imp 2261 2159
imp 2246 2343
all 2344
spec 2345 5 867
spec 2342 1 2346
mp 1867 2347 867
mp 1883 2348 867
mp 2075 2325 2349
intro 2350
intro 2351
gen 2352
gen 2353
mp 2279 2284 2354
intro 2355
mp 2282 2283 2356
intro 2357
mp 2044 2275 2358
intro 2359
intro 2360
mp 2086 867 867
intro 2362
intro 2363
mp 2088 867 2364
intro 2365
dne 2366
mp 2086 2361 2367
intro 2368
intro 2284
intro 2370
mp 2088 867 2371
intro 2372
dne 2373
mp 2062 2369 2374
intro 2375
mp 2089 2376 867
mp 2274 867 2377
intro 2378
gen 2379
mp 2091 2227 2380
intro 2381
dne 2382
mp 2047 867 2383
intro 2384
gen 2385
mp 1902 2015 2386
intro 2387
dne 2388
intro 2389
mp 1823 867 867
intro 2391
intro 2392
mp 1825 867 2393
intro 2394
dne 2395
mp 1823 2390 2396
intro 2397
mp 1817 867 867
intro 2399
intro 2400
mp 1825 867 2401
intro 2402
dne 2403
mp 1817 2398 2404
intro 2405
mp 1826 867 867
intro 2407
intro 2408
mp 1828 867 2409
intro 2410
dne 2411
mp 1826 2406 2412
intro 2413
mp 243 867 867
intro 2415
intro 2416
mp 1828 867 2417
intro 2418
dne 2419
mp 243 2414 2420
intro 2421
mp 1829 2422 867
mp 1896 867 2423
intro 2424
gen 2425
mp 1831 1848 2426
intro 2427
dne 2428
gen 2429
gen 2430
gen 2431
gen 2432
mp 720 1814 2433
intro 2434
= 169 127
imp 2436 89
all 2437
imp 2438 89
imp 703 2082
imp 2439 2440
all 2441
all 2442
imp 2443 89
all 2444
imp 2445 89
imp 275 2446
all 2447
= 25 17
imp 2449 89
all 2450
imp 2451 89
spec 2447 5 867
spec 92 5 867
mp 2452 2453 2454
intro 2455
= 169 565
imp 2457 89
all 2458
imp 2459 89
imp 2460 2440
all 2461
all 2462
imp 2463 89
all 2464
imp 2465 89
imp 430 2466
imp 2447 2467
all 2468
= 2 17
imp 2470 89
all 2471
imp 2472 89
imp 977 655
all 2474
all 2475
imp 2476 89
all 2477
imp 2478 89
imp 2473 2479
ind 2447
= 519 2068
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2066 2486
imp 2487 89
= 0 329
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 318 2493
imp 2494 89
imp 2488 2495
imp 977 2496
all 2497
all 2498
spec 2477 0 867
= 169 17
imp 2501 89
all 2502
imp 2503 89
spec 181 5 867
= 669 0
imp 2506 89
all 2507
imp 2508 89
imp 97 744
imp 2509 2510
= 566 17
imp 2512 89
all 2513
imp 2514 89
imp 108 1686
imp 2515 2516
all 2517
spec 125 6 867
spec 2518 0 2519
spec 2511 5 2520
mp 977 2521 867
spec 97 5 867
mp 2473 2522 2523
mp 2504 2505 2524
intro 2525
dne 2526
intro 2527
intro 2528
gen 2529
gen 2530
mp 2499 2500 2531
intro 2532
intro 2533
mp 2480 2481 2534
mp 275 867 867
= 169 567
imp 2537 89
all 2538
imp 2539 89
imp 1883 542
imp 2540 2541
all 2542
all 2543
imp 2544 89
all 2545
imp 2546 89
= 526 2296
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2294 2552
imp 2553 89
imp 2554 89
all 2555
imp 703 89
all 2557
imp 2558 89
= 1874 329
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 318 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
all 2569
spec 346 375 867
spec 2570 127 2571
spec 2559 5 2572
= 169 1424
imp 2574 89
all 2575
imp 2576 89
imp 1944 2166
imp 2577 2578
all 2579
all 2580
imp 2581 89
all 2582
imp 2583 89
* 565 375
s 2585
= 169 2586
imp 2587 89
all 2588
imp 2589 89
* 1 2586
+ 2591 17
= 5 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2590 2597
imp 2598 89
imp 2319 2166
imp 687 2600
all 2601
all 2602
imp 2603 89
imp 2599 2604
imp 2605 89
imp 2606 89
all 2607
= 230 375
imp 2609 89
all 2610
imp 2611 89
= 59 519
imp 2613 89
all 2614
imp 2615 89
imp 1910 2616
imp 243 2617
all 2618
* 567 519
s 2620
= 169 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 17
= 5 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
= 519 1876
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 1873 2639
imp 2640 89
= 112 1876
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 1873 2646
imp 2647 89
imp 2641 2648
imp 1867 2649
all 2650
all 2651
imp 2652 89
imp 2634 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 1910 2658
imp 2619 2659
imp 2612 2660
= 230 519
imp 2662 89
all 2663
imp 2664 89
= 59 526
imp 2666 89
all 2667
imp 2668 89
imp 275 2669
imp 243 2670
all 2671
* 294 526
s 2673
= 169 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 17
= 5 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
= 526 1937
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 1934 2692
imp 2693 89
= 112 1937
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 1934 2699
imp 2700 89
imp 2694 2701
imp 518 2702
all 2703
all 2704
imp 2705 89
imp 2687 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2098 2711
imp 2672 2712
imp 2665 2713
all 2714
= 694 528
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 525 2720
imp 2721 89
imp 2722 542
imp 518 2723
all 2724
all 2725
imp 2726 89
imp 514 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 275 2732
imp 507 2733
imp 500 2734
all 2735
all 2736
spec 558 5 867
spec 2737 112 2738
spec 2715 17 2739
spec 2661 1 2740
mp 370 2741 867
= 8 526
imp 2743 89
all 2744
imp 2745 89
imp 2746 2616
imp 243 2747
spec 2748 1 867
mp 243 2749 867
= 128 519
imp 2751 89
all 2752
imp 2753 89
= 25 375
imp 2755 89
all 2756
imp 2757 89
imp 1906 108
imp 2758 2759
spec 125 1 867
spec 124 112 2761
spec 2760 375 2762
mp 374 2763 867
mp 2754 2764 867
mp 2098 2750 2765
intro 2766
intro 2767
gen 2768
mp 382 2742 2769
= 1924 127
imp 2771 89
all 2772
imp 2773 89
= 25 694
imp 2775 89
all 2776
imp 2777 89
imp 1960 108
imp 2778 2779
spec 124 519 2761
spec 2780 112 2781
* 565 526
s 2783
= 7 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 5
= 694 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
= 8 694
imp 2798 89
all 2799
imp 2800 89
imp 2797 2801
= 8 1874
imp 2803 89
all 2804
imp 2805 89
imp 1883 2806
all 2807
= 1935 329
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 318 2813
imp 2814 89
= 8 1935
imp 2816 89
all 2817
imp 2818 89
imp 2815 2819
all 2820
all 2821
spec 563 519 867
spec 2822 375 2823
spec 2808 17 2824
spec 2802 1 2825
mp 2554 2826 867
mp 2746 2782 2827
mp 2774 2828 867
mp 374 2770 2829
= 169 1486
imp 2831 89
all 2832
imp 2833 89
imp 2261 2648
imp 2834 2835
all 2836
all 2837
imp 2838 89
all 2839
imp 2840 89
spec 2839 1 867
= 5 375
imp 2843 89
= 669 526
imp 2845 89
all 2846
imp 2847 89
* 294 694
s 2849
= 7 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 5
= 519 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
= 127 2856
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2854 2868
imp 2869 89
imp 2863 2870
imp 2848 2871
= 375 1937
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 1934 2877
imp 2878 89
imp 2694 2879
imp 2034 2880
all 2881
spec 2882 5 867
spec 2872 1 2883
mp 687 2884 867
* 294 1935
s 2886
= 7 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 5
= 1961 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
imp 2900 2863
imp 2848 2901
* 168 1961
s 2903
= 7 2904
imp 2905 89
all 2906
imp 2907 89
v n12
* 1 2904
+ 2910 5
= 2909 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2908 2916
imp 2917 89
imp 2918 2694
imp 2034 2919
all 2920
spec 2921 5 867
spec 2902 1 2922
mp 687 2923 867
mp 1944 2924 867
mp 2319 2885 2925
intro 2926
= 25 519
imp 2928 89
all 2929
imp 2930 89
spec 1733 375 1734
spec 1748 375 1749
mp 2577 2933 867
mp 2931 2932 2934
mp 2844 2935 867
mp 687 2927 2936
mp 2166 867 2937
intro 2938
* 6 694
s 2940
= 169 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 17
= 127 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
= 1 17
refl 5
law 2956
subst 2955 5 375 867 2957
* 1424 1874
s 2959
= 7 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 5
= 1935 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
* 1486 694
s 2974
= 7 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 5
= 127 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
= 566 2960
imp 2989 89
all 2990
imp 2991 89
+ 2965 127
= 1935 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
* 1486 1935
s 3001
= 1461 3002
imp 3003 89
all 3004
imp 3005 89
* 1 3002
+ 3007 375
= 1961 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3006 3013
imp 3014 89
= 7 3002
imp 3016 89
all 3017
imp 3018 89
+ 3007 5
= 1961 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3019 3025
imp 3026 89
= 127 1
imp 3027 3028
imp 3015 3029
s 694
* 3031 1961
s 3032
= 169 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 17
= 2909 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
= 7 3033
imp 3047 89
all 3048
imp 3049 89
+ 3038 5
= 2909 3051
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 3050 3056
imp 3057 89
imp 3058 104
imp 3046 3059
all 3060
* 294 2909
s 3062
= 169 3063
imp 3064 89
all 3065
imp 3066 89
v n13
* 1 3063
+ 3069 17
= 3068 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3067 3075
imp 3076 89
= 7 3063
imp 3078 89
all 3079
imp 3080 89
+ 3069 5
= 3068 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 104
imp 3077 3090
all 3091
all 3092
v n14
= 3094 469
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 467 3099
imp 3100 89
= 3094 621
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 620 3106
imp 3107 89
imp 3108 104
imp 3101 3109
all 3110
all 3111
all 3112
spec 634 1874 867
spec 3113 694 3114
spec 3093 375 3115
spec 3061 112 3116
spec 3030 1 3117
mp 3000 3118 867
mp 2973 3119 867
subst 2988 112 1 3120 867
intro 3121
* 6 1935
s 3123
= 169 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 17
= 1961 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
= 1 519
refl 375
law 3139
subst 3138 375 5 2958 3140
subst 3137 5 375 3141 867
mp 2973 3122 3142
subst 2954 375 5 2958 3143
mp 2166 867 3144
intro 3145
mp 2844 2939 3146
intro 3147
dne 3148
intro 3149
intro 3150
gen 3151
gen 3152
mp 2581 2842 3153
intro 3154
intro 3155
mp 2603 867 867
intro 3157
intro 3158
mp 2605 867 3159
intro 3160
dne 3161
mp 2603 3156 3162
intro 3163
mp 2599 867 867
intro 3165
intro 3166
mp 2605 867 3167
intro 3168
dne 3169
mp 2599 3164 3170
intro 3171
mp 2606 3172 867
mp 2841 867 3173
intro 3174
gen 3175
mp 2608 2830 3176
intro 3177
dne 3178
mp 2584 867 3179
intro 3180
gen 3181
mp 2556 2573 3182
intro 3183
dne 3184
mp 2547 867 3185
intro 3186
gen 3187
mp 2445 2536 3188
intro 3189
dne 3190
intro 3191
imp 186 108
imp 1158 3193
spec 124 193 2761
spec 3194 17 3195
spec 102 1 867
mp 102 3196 3197
mp 430 3198 867
mp 275 3192 3199
intro 3200
intro 3201
gen 3202
mp 2469 2535 3203
mp 2448 2456 3204
intro 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
gen 3211
mp 668 2435 3212
intro 3213
+ 477 5
= 3215 375
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 620 3220
imp 3221 89
+ 477 17
= 3223 375
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
imp 467 3228
imp 3229 89
= 669 2586
imp 3231 89
all 3232
imp 3233 89
* 2586 1
+ 3235 112
= 3236 519
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
= 7 2586
imp 3244 89
all 3245
imp 3246 89
+ 3235 5
= 3248 519
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 3255 1730
imp 3243 3256
* 2621 1
+ 3258 17
= 3259 526
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 2625 3264
imp 3265 89
= 7 2621
imp 3267 89
all 3268
imp 3269 89
+ 3258 5
= 3271 526
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
imp 3278 104
imp 3266 3279
all 3280
= 591 694
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 590 3286
imp 3287 89
= 300 694
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 298 3293
imp 3294 89
imp 3295 104
imp 3288 3296
all 3297
all 3298
spec 610 127 867
spec 3299 313 3300
spec 3281 5 3301
spec 3257 1 3302
+ 2591 5
= 519 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3247 3309
imp 3310 89
imp 3311 3255
* 521 1
+ 3313 5
= 3314 526
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 525 3319
imp 3320 89
imp 535 3321
all 3322
= 694 329
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 318 3328
imp 3329 89
= 320 694
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 318 3335
imp 3336 89
imp 3330 3337
all 3338
all 3339
spec 615 127 867
spec 3340 112 3341
spec 3323 17 3342
spec 3312 5 3343
mp 476 3344 867
mp 3230 3303 3345
spec 3312 1 3343
mp 628 3347 867
mp 3222 3346 3348
intro 3349
intro 3350
gen 3351
gen 3352
gen 3353
gen 3354
gen 3355
mp 635 3214 3356
intro 3357
mp 318 867 867
intro 3359
intro 3360
mp 335 867 3361
intro 3362
dne 3363
mp 318 867 3364
mp 333 867 867
intro 3366
intro 3367
mp 335 867 3368
intro 3369
dne 3370
spec 3225 1 867
* 435 5
+ 3373 17
= 3374 1
= 1 375
refl 127
law 3377
subst 3376 127 329 867 3378
= 3374 42
= 477 468
spec 66 314 867
spec 3381 1 3382
refl 320
law 3384
subst 3380 319 328 3383 3385
subst 3375 329 127 3379 3386
mp 321 3372 3387
intro 3388
mp 3227 867 3389
intro 3390
gen 3391
mp 332 3371 3392
intro 3393
dne 3394
mp 324 3365 3395
intro 3396
intro 3397
gen 3398
gen 3399
gen 3400
gen 3401
mp 616 3358 3402
intro 3403
imp 577 89
all 3405
= 112 17
+ 572 17
= 573 3408
= 1321 1308
= 127 112
imp 3410 3411
+ 1 375
= 3413 13
= 375 5
imp 3414 3415
all 3416
spec 46 112 867
spec 3417 17 3418
spec 3412 572 3419
* 567 17
+ 3421 127
= 3422 1
= 519 1
* 567 1
+ 3425 112
+ 3421 112
= 3426 3427
= 669 567
imp 3429 89
all 3430
imp 3431 89
= 566 1424
imp 3433 89
all 3434
imp 3435 89
+ 1849 112
= 3437 519
+ 3425 127
= 3439 519
imp 3440 204
imp 3438 3441
imp 3436 3442
= 1461 1486
imp 3444 89
all 3445
imp 3446 89
+ 2016 127
= 3448 526
* 1424 1
+ 3450 375
= 3451 526
imp 3452 204
imp 3449 3453
imp 3447 3454
all 3455
= 1472 3031
imp 3457 89
all 3458
imp 3459 89
+ 2228 375
= 3461 694
* 1486 1
+ 3463 17
= 3464 694
imp 3465 204
imp 3462 3466
imp 3460 3467
all 3468
all 3469
s 1874
= 566 3471
imp 3472 89
all 3473
imp 3474 89
* 3031 5
+ 3476 112
= 3477 1874
* 3031 1
+ 3479 17
= 3480 1874
imp 3481 204
imp 3478 3482
imp 3475 3483
all 3484
all 3485
all 3486
= 573 1935
= 576 1935
imp 3489 204
imp 3488 3490
imp 571 3491
all 3492
all 3493
all 3494
all 3495
spec 585 375 867
spec 3496 127 3497
spec 3487 17 3498
spec 3470 112 3499
spec 3456 1 3500
spec 3443 5 3501
mp 3432 3502 867
mp 577 3503 867
mp 574 3504 867
mp 108 1806 3505
= 1461 1424
imp 3507 89
all 3508
imp 3509 89
= 3422 519
= 3426 519
imp 3512 275
imp 3511 3513
imp 3510 3514
= 1472 1486
imp 3516 89
all 3517
imp 3518 89
+ 2016 375
= 3520 526
+ 3450 127
= 3522 526
imp 3523 204
imp 3521 3524
imp 3519 3525
all 3526
= 1487 3031
imp 3528 89
all 3529
imp 3530 89
+ 2228 519
= 3532 694
imp 3533 3466
imp 3531 3534
all 3535
all 3536
spec 3487 112 3498
spec 3537 17 3538
spec 3527 5 3539
spec 3515 1 3540
mp 571 3541 867
mp 574 3542 867
mp 577 3543 867
mp 204 3506 3544
subst 2955 5 1 3545 2957
refl 1
law 3547
subst 1046 1 5 3546 3548
refl 3408
law 3550
subst 3428 5 1 3549 3551
= 1 3437
refl 576
law 3554
subst 3553 576 375 867 3555
subst 3424 576 3408 3552 3556
subst 3423 375 3408 3557 867
mp 3409 3420 3558
mp 3407 867 3559
intro 3560
gen 3561
mp 3406 867 3562
intro 3563
dne 3564
mp 37 867 3565
intro 3566
gen 3567
mp 594 867 3568
intro 3569
dne 3570
intro 3571
mp 602 867 867
intro 3573
intro 3574
mp 604 867 3575
intro 3576
dne 3577
mp 602 3572 3578
intro 3579
mp 298 867 867
intro 3581
intro 3582
mp 604 867 3583
intro 3584
dne 3585
mp 298 3580 3586
intro 3587
mp 605 3588 867
intro 3589
mp 595 867 867
intro 3591
intro 3592
mp 597 867 3593
intro 3594
dne 3595
mp 595 3590 3596
intro 3597
mp 590 867 867
intro 3599
intro 3600
mp 597 867 3601
intro 3602
dne 3603
mp 590 3598 3604
intro 3605
mp 598 3606 867
intro 3607
intro 3608
gen 3609
gen 3610
gen 3611
gen 3612
mp 611 3404 3613
intro 3614
s 3422
+ 3616 1
= 3617 3422
imp 3618 89
all 3619
imp 3620 89
spec 181 573 867
+ 3437 1
= 3623 3422
imp 3624 89
all 3625
imp 3626 89
= 3617 3437
imp 3628 89
all 3629
imp 3630 89
* 1424 112
+ 3632 375
s 3633
+ 3634 1
* 1424 17
+ 3636 127
= 3635 3637
imp 3638 89
all 3639
imp 3640 89
+ 3637 1
= 3642 5
imp 3643 89
all 3644
imp 3645 89
= 3635 5
imp 3647 89
all 3648
imp 3649 89
imp 3646 3650
imp 3641 3651
* 1486 127
+ 3653 519
s 3654
+ 3655 1
= 3656 17
imp 3657 89
all 3658
imp 3659 89
= 3656 5
imp 3661 89
all 3662
imp 3663 89
imp 108 3664
imp 3660 3665
all 3666
s 573
spec 125 3668 867
spec 3667 576 3669
spec 3652 573 3670
+ 3421 567
+ 3672 1
= 3673 3437
imp 3674 89
all 3675
imp 3676 89
= 3617 3672
imp 3678 89
all 3679
imp 3680 89
+ 3632 1424
= 3635 3682
imp 3683 89
all 3684
imp 3685 89
+ 3682 1
= 3687 5
imp 3688 89
all 3689
imp 3690 89
imp 3691 3650
imp 3686 3692
+ 572 565
spec 3667 3694 3669
spec 3693 576 3695
+ 3421 565
+ 3697 1
= 3698 3672
imp 3699 89
all 3700
imp 3701 89
= 3617 3697
imp 3703 89
all 3704
imp 3705 89
+ 3632 567
= 3635 3707
imp 3708 89
all 3709
imp 3710 89
+ 3707 1
= 3712 5
imp 3713 89
all 3714
imp 3715 89
imp 3716 3650
imp 3711 3717
+ 572 294
spec 3667 3719 3669
spec 3718 3694 3720
= 3668 3719
= 3616 1
imp 3723 3650
spec 110 3668 867
spec 3724 3719 3725
= 1 3697
addS 572 112
law 3728
refl 3719
law 3730
subst 3727 3719 3668 3729 3731
mp 3722 3726 3732
mp 3706 3721 3733
+ 3421 1
= 3735 3421
imp 3736 89
all 3737
imp 3738 89
+ 3632 1
= 3740 3632
imp 3741 89
all 3742
imp 3743 89
+ 3632 5
= 3712 3745
imp 3746 89
all 3747
imp 3748 89
imp 1696 3749
imp 3744 3750
+ 3653 1
= 3752 3653
imp 3753 89
all 3754
imp 3755 89
+ 3653 17
+ 3757 1
+ 3653 5
= 3758 3759
imp 3760 89
all 3761
imp 3762 89
imp 108 3763
imp 3756 3764
all 3765
* 3031 375
+ 3767 1
= 3768 112
imp 3769 89
all 3770
imp 3771 89
+ 3767 17
+ 3773 1
= 3774 135
imp 3775 89
all 3776
imp 3777 89
imp 108 3778
imp 3772 3779
all 3780
all 3781
spec 144 572 867
spec 3782 572 3783
spec 3766 294 3784
spec 3751 565 3785
spec 92 572 867
mp 3739 3786 3787
mp 571 3788 867
mp 3702 3734 3789
mp 3681 3696 3790
+ 1849 1
= 3792 3437
imp 3793 89
all 3794
imp 3795 89
= 3673 1849
imp 3797 89
all 3798
imp 3799 89
= 3687 3636
imp 3801 89
all 3802
imp 3803 89
+ 3636 1
= 3805 5
imp 3806 89
all 3807
imp 3808 89
imp 3809 3691
imp 3804 3810
+ 3653 1486
+ 3812 1
= 3813 17
imp 3814 89
all 3815
imp 3816 89
= 3813 5
imp 3818 89
all 3819
imp 3820 89
imp 108 3821
imp 3817 3822
all 3823
spec 125 3694 867
spec 3824 575 3825
spec 3811 576 3826
* 567 168
+ 3828 1
= 3829 1849
imp 3830 89
all 3831
imp 3832 89
= 3673 3828
imp 3834 89
all 3835
imp 3836 89
* 1424 294
= 3687 3838
imp 3839 89
all 3840
imp 3841 89
+ 3838 1
= 3843 5
imp 3844 89
all 3845
imp 3846 89
imp 3847 3691
imp 3842 3848
* 565 6
spec 3824 3850 3825
spec 3849 575 3851
= 3694 3850
= 3672 1
imp 3854 3691
spec 110 3694 867
spec 3855 3850 3856
= 1 3828
mulS 565 5
law 3859
refl 3850
law 3861
subst 3858 3850 3694 3860 3862
mp 3853 3857 3863
mp 3837 3852 3864
= 1461 567
imp 3866 89
all 3867
imp 3868 89
= 1472 1424
imp 3870 89
all 3871
imp 3872 89
= 3843 2016
imp 3874 89
all 3875
imp 3876 89
imp 744 3877
imp 3873 3878
= 1487 1486
imp 3880 89
all 3881
imp 3882 89
* 1486 17
+ 3884 1
= 3885 2228
imp 3886 89
all 3887
imp 3888 89
imp 108 3889
imp 3883 3890
all 3891
+ 3031 1
= 3893 112
imp 3894 89
all 3895
imp 3896 89
* 3031 17
+ 3898 1
= 3899 148
imp 3900 89
all 3901
imp 3902 89
imp 108 3903
imp 3897 3904
all 3905
all 3906
spec 157 565 867
spec 3907 565 3908
spec 3892 6 3909
spec 3879 1 3910
spec 92 565 867
mp 3869 3911 3912
mp 186 3913 867
mp 3833 3865 3914
mp 3800 3827 3915
= 576 576
spec 3794 17 867
mp 3917 3918 3555
intro 3919
mp 3796 3916 3920
mp 3677 3791 3921
mp 3631 3671 3922
= 576 573
= 3437 1
imp 3925 3646
spec 110 576 867
spec 3926 573 3927
= 1 3422
refl 573
law 3930
subst 3929 573 375 867 3931
subst 3925 375 573 3932 867
mp 3924 3928 3933
mp 3627 3923 3934
mp 3621 3622 3935
intro 3936
imp 204 89
spec 221 1 867
spec 220 5 3939
mp 3938 3940 867
mp 186 3937 3941
intro 3942
dne 3943
intro 3944
intro 3945
intro 3946
gen 3947
gen 3948
gen 3949
gen 3950
gen 3951
gen 3952
mp 586 3615 3953
intro 3954
+ 5 328
= 3956 127
spec 2756 328 867
* 5 435
+ 17 3959
= 3960 1
spec 1627 328 1628
subst 3961 329 127 3379 3962
mp 3957 3958 3963
intro 3964
mp 2758 867 3965
intro 3966
gen 3967
mp 332 3371 3968
intro 3969
dne 3970
intro 3971
gen 3972
gen 3973
gen 3974
gen 3975
mp 564 3955 3976
intro 3977
* 1020 1
* 2586 17
s 3980
= 3979 3981
imp 3982 89
all 3983
imp 3984 89
imp 1100 3985
all 3986
imp 3987 89
all 3988
imp 204 379
imp 243 3990
all 3991
* 6 519
s 3993
* 3994 1
* 2290 17
s 3996
= 3995 3997
imp 3998 89
all 3999
imp 4000 89
imp 430 4001
all 4002
imp 4003 89
all 4004
imp 4005 89
imp 3992 4006
imp 370 4007
spec 449 17 867
spec 4008 5 4009
mp 500 4010 867
mp 507 4011 867
+ 2591 112
= 5 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 3234 4018
imp 4019 89
imp 703 2166
imp 687 4021
all 4022
all 4023
imp 4024 89
imp 4020 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
s 3373
* 434 375
+ 4032 17
* 4031 4033
+ 375 4034
= 4035 469
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 467 4040
imp 4041 89
* 2621 112
s 4043
* 2620 526
+ 4045 127
* 4044 4046
+ 526 4047
= 4048 528
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 525 4053
imp 4054 89
imp 535 4055
imp 518 4056
all 4057
all 4058
imp 4059 89
imp 4042 4060
imp 4061 89
s 319
* 313 127
+ 4064 5
* 4063 4065
+ 127 4066
spec 4028 4067 867
= 25 434
imp 4069 89
all 4070
imp 4071 89
spec 1757 313 1758
= 128 434
imp 4074 89
all 4075
imp 4076 89
= 25 127
imp 4078 89
all 4079
imp 4080 89
= 113 375
imp 4082 89
all 4083
imp 4084 89
imp 1906 121
imp 4085 4086
spec 1716 112 1717
spec 4087 313 4088
mp 4081 4089 867
* 51 127
+ 4091 1
= 4092 434
imp 4093 89
all 4094
imp 4095 89
= 128 4091
imp 4097 89
all 4098
imp 4099 89
* 51 375
= 1524 4101
imp 4102 89
all 4103
imp 4104 89
+ 4101 1
= 4106 5
imp 4107 89
all 4108
imp 4109 89
imp 4110 1906
imp 4105 4111
= 1537 17
imp 4113 89
all 4114
imp 4115 89
imp 108 1541
imp 4116 4117
all 4118
* 51 112
spec 125 112 867
spec 4119 4120 4121
spec 4112 313 4122
= 112 4120
imp 3028 1906
spec 110 112 867
spec 4125 4120 4126
= 1 4091
spec 56 112 867
refl 4120
law 4130
subst 4128 4120 112 4129 4131
mp 4124 4127 4132
mp 4100 4123 4133
= 128 127
imp 4135 89
all 4136
imp 4137 89
= 230 294
imp 4139 89
all 4140
imp 4141 89
= 230 565
imp 4143 89
all 4144
imp 4145 89
= 4106 572
imp 4147 89
all 4148
imp 4149 89
imp 1906 4150
imp 4146 4151
= 230 567
imp 4153 89
all 4154
imp 4155 89
* 51 17
+ 4157 1
= 4158 1849
imp 4159 89
all 4160
imp 4161 89
imp 108 4162
imp 4156 4163
all 4164
= 4158 148
imp 4166 89
all 4167
imp 4168 89
imp 108 4169
imp 500 4170
all 4171
all 4172
spec 157 51 867
spec 4173 168 4174
spec 4165 112 4175
spec 4152 112 4176
spec 234 17 867
mp 4142 4177 4178
spec 92 112 867
mp 4138 4179 4180
mp 4096 4134 4181
mp 4077 4090 4182
mp 4072 4073 4183
mp 467 867 4184
* 1 4065
+ 4186 127
* 4187 314
+ 4188 5
= 4067 4189
spec 4037 4187 867
s 477
* 4192 4033
+ 375 4193
* 1 4033
+ 4195 375
* 4196 435
+ 4197 17
= 4194 4198
s 3235
* 2585 519
+ 4201 5
* 4200 4202
+ 519 4203
* 1 4202
+ 4205 519
* 4206 2586
+ 4207 5
= 4204 4208
all 4209
s 3258
* 2620 17
+ 4212 5
* 4211 4213
+ 17 4214
* 1 4213
+ 4216 17
* 4217 2621
+ 4218 5
= 4215 4219
all 4220
all 4221
spec 462 313 867
spec 4222 127 4223
spec 4210 5 4224
spec 4199 1 4225
mp 4190 4191 4226
intro 4227
mp 4039 4185 4228
intro 4229
mp 4042 867 4230
= 3313 4047
imp 4232 89
all 4233
imp 4234 89
= 694 2680
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 2678 4240
imp 4241 89
* 2674 1
= 4243 5
imp 4244 89
all 4245
imp 4246 89
+ 694 5
= 4248 2680
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 2678 4253
imp 4254 89
imp 4247 4255
imp 4242 4256
+ 4201 112
* 3981 4258
* 565 694
s 4260
= 169 4261
imp 4262 89
all 4263
imp 4264 89
* 1 4261
+ 4266 17
= 1874 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
* 4261 1
= 4275 5
imp 4276 89
all 4277
imp 4278 89
+ 1874 5
= 4280 4267
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
imp 4265 4285
imp 4286 89
imp 4279 4287
imp 4274 4288
all 4289
= 169 2327
imp 4291 89
all 4292
imp 4293 89
+ 2332 17
= 1935 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
* 2327 1
= 4303 5
imp 4304 89
all 4305
imp 4306 89
+ 1935 5
= 4308 4295
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4294 4313
imp 4314 89
imp 4307 4315
imp 4302 4316
all 4317
all 4318
= 1961 469
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 467 4324
imp 4325 89
+ 1961 5
= 4327 469
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 467 4332
imp 4333 89
imp 481 4334
imp 4326 4335
all 4336
all 4337
all 4338
spec 495 519 867
spec 4339 375 4340
spec 4319 5 4341
spec 4290 1 4342
spec 4257 4259 4343
mp 535 4344 867
= 3313 4044
imp 4346 89
all 4347
imp 4348 89
* 1424 526
s 4350
* 4351 127
s 4352
= 4243 4353
imp 4354 89
all 4355
imp 4356 89
* 4353 5
= 4243 4358
imp 4359 89
all 4360
imp 4361 89
imp 4357 4362
= 4275 17
imp 4364 89
all 4365
imp 4366 89
= 4275 69
imp 4368 89
all 4369
imp 4370 89
imp 4367 4371
all 4372
spec 263 1020 867
spec 4373 3981 4374
spec 4363 4258 4375
= 7 519
imp 4377 89
all 4378
imp 4379 89
* 6 526
s 4381
* 4382 1
= 4383 4353
imp 4384 89
all 4385
imp 4386 89
imp 4380 4387
spec 4388 5 867
mp 518 4389 867
mp 4349 4376 4390
mp 4235 4345 4391
intro 4392
intro 4393
gen 4394
gen 4395
mp 4059 4231 4396
intro 4397
mp 4062 4068 4398
intro 4399
mp 4030 867 4400
intro 4401
gen 4402
mp 3989 4012 4403
intro 4404
dne 4405
intro 4406
intro 4407
intro 4408
gen 4409
gen 4410
gen 4411
gen 4412
mp 559 3978 4413
intro 4414
mp 467 867 867
intro 4416
intro 4417
mp 475 867 4418
intro 4419
dne 4420
mp 467 867 4421
mp 473 867 867
intro 4423
intro 4424
mp 475 867 4425
intro 4426
dne 4427
+ 519 17
= 4429 4013
imp 4430 89
all 4431
imp 4432 89
= 3235 17
imp 4434 89
all 4435
+ 526 112
+ 2626 127
= 4437 4438
imp 4439 89
all 4440
imp 4441 89
* 8 2586
+ 4443 112
= 4429 4444
spec 4440 8 867
* 18 2621
+ 4447 127
= 1308 4448
* 5 2586
+ 4450 112
= 1 526
refl 519
law 4453
subst 4452 519 4451 867 4454
* 17 2621
+ 4456 127
+ 4457 1
= 4458 4448
= 1 112
* 2621 5
= 1 4461
refl 3235
law 4463
subst 4462 3235 17 867 4464
refl 17
law 4466
subst 4460 17 3235 4465 4467
+ 4457 4461
= 4469 1
* 127 375
* 1 4471
* 1 375
* 5 4471
* 5 375
+ 4475 112
+ 4474 4476
+ 5 4477
+ 4473 4478
+ 4472 4479
+ 1 4480
= 1 4448
= 4448 1
+ 4474 4475
+ 5 4484
+ 4473 4485
+ 4472 4486
+ 1 4487
+ 4488 112
* 375 519
* 5 4490
* 5 519
* 17 4490
* 17 519
+ 4493 4494
+ 17 4495
+ 4492 4496
+ 4491 4497
+ 5 4498
+ 4499 127
= 4500 1
+ 4487 112
+ 1 4502
+ 4498 127
+ 5 4504
= 4505 8
= 4504 1
+ 4486 112
+ 4472 4508
+ 4497 127
+ 4491 4510
+ 4491 1
= 4511 4512
= 4510 1
+ 4485 112
+ 4473 4515
+ 4496 127
+ 4492 4517
+ 4492 1
= 4518 4519
= 4517 1
+ 4484 112
+ 5 4522
+ 4495 127
+ 17 4524
= 4525 25
+ 4495 1
+ 4494 1
+ 4493 4528
= 4527 4529
* 519 526
* 112 4531
+ 4532 5
+ 4533 1
+ 4532 8
= 4534 4535
all 4536
spec 23 4474 867
spec 4537 4475 4538
spec 4530 112 4539
refl 4523
law 4541
subst 4526 4522 4477 4540 4542
+ 4496 1
+ 17 4527
= 4544 4545
+ 112 8
= 159 4547
all 4548
spec 23 5 867
spec 4549 4484 4550
spec 4546 112 4551
subst 4521 4523 4478 4543 4552
refl 4516
law 4554
subst 4520 4515 4478 4553 4555
+ 4497 1
+ 4492 4544
= 4557 4558
* 17 526
+ 4560 5
+ 4561 1
+ 4560 8
= 4562 4563
all 4564
spec 23 4473 867
spec 4565 4485 4566
spec 4559 112 4567
subst 4514 4516 4479 4556 4568
refl 4509
law 4570
subst 4513 4508 4479 4569 4571
+ 4498 1
+ 4491 4557
= 4573 4574
* 17 4531
+ 4576 5
+ 4577 1
+ 4576 8
= 4578 4579
all 4580
spec 23 4472 867
spec 4581 4486 4582
spec 4575 112 4583
subst 4507 4509 4480 4572 4584
refl 4503
law 4586
subst 4506 4502 4480 4585 4587
+ 4499 1
+ 5 4573
= 4589 4590
spec 22 4487 1635
spec 4591 112 4592
subst 4501 4503 4481 4588 4593
= 4448 1321
= 4447 1
+ 4471 375
+ 51 4597
* 13 4598
+ 4490 519
+ 51 4600
* 1614 4601
= 4602 1
+ 4472 4473
+ 1 4604
+ 4605 4485
+ 4491 4492
+ 5 4607
+ 4608 4496
= 4609 1
+ 4604 4485
+ 1 4611
+ 4607 4496
+ 5 4613
= 4614 8
+ 4607 1
+ 4491 4519
= 4616 4617
spec 4581 4473 4582
spec 4618 4485 4619
refl 4612
law 4621
subst 4615 4611 4487 4620 4622
+ 4608 1
+ 5 4616
= 4624 4625
spec 22 4604 1635
spec 4626 4485 4627
subst 4610 4612 4488 4623 4628
* 1 4598
* 5 4598
+ 4630 4631
* 5 4601
* 17 4601
+ 4633 4634
= 4635 1
+ 4605 4631
+ 4608 4634
= 4638 4624
= 4634 1
* 5 51
* 5 4597
+ 4641 4642
* 17 51
* 17 4600
+ 4644 4645
= 4646 1
+ 5 4642
+ 17 4645
= 4649 25
+ 4490 1
* 17 4651
+ 4493 70
= 4652 4653
* 112 8
+ 148 252
= 4655 4656
all 4657
spec 74 5 867
spec 4658 4471 4659
spec 4654 375 4660
refl 4648
law 4662
subst 4650 4642 4484 4661 4663
+ 1 4645
= 4646 4665
spec 53 5 867
refl 4643
law 4668
subst 4666 4641 5 4667 4669
subst 4647 4648 4485 4664 4670
* 17 230
+ 4644 70
= 4672 4673
spec 4658 51 4659
spec 4674 4597 4675
subst 4640 4643 4485 4671 4676
refl 4637
law 4678
subst 4639 4631 4485 4677 4679
+ 1 4634
= 4635 4681
= 4633 1
* 1 4597
+ 52 4684
* 5 4600
+ 4641 4686
= 4687 1
+ 1 4684
+ 5 4686
= 4690 8
* 5 4651
+ 4491 59
= 4692 4693
spec 74 1 867
spec 73 4471 4695
spec 4694 375 4696
refl 4689
law 4698
subst 4691 4684 4604 4697 4699
+ 1 4686
= 4687 4701
spec 53 1 867
refl 4685
law 4704
subst 4702 52 1 4703 4705
subst 4688 4689 4605 4700 4706
* 5 230
+ 4641 59
= 4708 4709
spec 73 51 4695
spec 4710 4597 4711
subst 4683 4685 4605 4707 4712
refl 4632
law 4714
subst 4682 4630 4605 4713 4715
subst 4636 4637 4606 4680 4716
* 1614 1
+ 59 70
= 4718 4719
spec 80 1 867
spec 79 5 4721
spec 4720 4598 4722
subst 4603 4632 4606 4717 4723
subst 4603 4606 4488 4629 4724
* 13 2586
* 1614 2621
= 4727 4718
= 2621 1
+ 4597 51
+ 4600 51
= 4731 1
+ 51 375
+ 4471 4733
+ 4490 230
+ 51 4651
= 4735 4736
+ 4531 8
+ 4531 1
+ 5 4739
= 4738 4740
all 4741
spec 34 4471 867
spec 4742 51 4743
spec 4737 375 4744
+ 375 51
+ 4471 4746
+ 519 51
+ 4490 4748
= 4749 4651
+ 1 519
= 1537 4751
spec 15 375 867
spec 4752 51 4753
refl 4747
law 4755
subst 4750 4746 4733 4754 4756
+ 4600 1
+ 4490 1537
= 4758 4759
+ 4531 5
+ 4761 1
= 4762 4738
all 4763
spec 23 4471 867
spec 4764 375 4765
spec 4760 51 4766
subst 4732 4747 4734 4757 4767
subst 4732 4734 4598 4745 4768
s 4597
= 1 4731
+ 4597 0
s 4772
+ 4600 0
s 4774
= 4775 193
add0 4597
law 4777
refl 4773
law 4779
subst 4776 4772 4597 4778 4780
addS 4597 0
law 4782
subst 4732 4773 4770 4781 4783
refl 4730
law 4785
subst 4771 4730 4770 4784 4786
= 2621 193
= 2620 1
* 1314 375
* 4733 519
= 4791 1
+ 375 4471
spec 4752 4471 4753
+ 4101 4471
* 51 519
+ 4796 4490
+ 1 4490
= 4797 4798
spec 56 375 867
refl 4795
law 4801
subst 4799 4101 375 4800 4802
* 4733 1
* 375 1
+ 55 4805
= 4804 4806
* 1331 1
+ 55 59
= 4808 4809
all 4810
spec 80 51 867
spec 4811 127 4812
spec 4807 375 4813
subst 4792 4795 4793 4803 4814
subst 4792 4793 4597 4794 4815
* 1 519
= 2620 4817
= 567 1
= 1524 3413
spec 15 127 867
spec 4820 51 4821
= 1 4746
= 4746 1
+ 375 0
s 4825
= 4826 193
add0 127
law 4828
refl 1350
law 4830
subst 4827 1349 127 4829 4831
addS 127 0
law 4833
subst 4824 1350 565 4832 4834
refl 1344
law 4836
subst 4823 1344 565 4835 4837
subst 4819 1344 1314 4822 4838
refl 2585
law 4840
subst 4818 565 1314 4839 4841
subst 4789 4790 4597 4816 4842
refl 2586
law 4844
subst 4788 2585 4597 4843 4845
subst 4729 4770 4730 4787 4846
subst 4729 4730 4598 4769 4847
refl 4726
law 4849
subst 4728 2586 4598 4848 4850
= 4447 2626
refl 4443
law 4853
subst 4852 8 13 1659 4854
subst 4596 4726 4599 4851 4855
subst 4596 4599 4488 4725 4856
refl 4444
law 4858
subst 4595 4443 4488 4857 4859
subst 4483 4489 4481 4594 4860
subst 4482 4444 4481 4861 4859
+ 4478 4605
+ 4494 127
+ 4493 4864
+ 17 4865
+ 4866 4608
= 4867 1
+ 4473 4477
+ 4472 4869
+ 1 4870
+ 5 4871
+ 4492 4865
+ 4491 4873
+ 5 4874
+ 17 4875
= 4876 1
+ 5 4870
+ 1 4878
+ 17 4874
+ 5 4880
= 4881 8
= 4880 1
+ 5 4869
+ 4472 4884
+ 17 4873
+ 4491 4886
= 4887 4512
+ 17 4519
+ 4492 25
= 4889 4890
+ 5 113
= 4547 4892
all 4893
spec 34 5 867
spec 4894 4473 4895
spec 4891 4477 4896
refl 4885
law 4898
subst 4888 4884 4479 4897 4899
+ 17 4512
+ 4491 25
= 4901 4902
spec 4894 4472 4895
spec 4903 4869 4904
subst 4883 4885 4480 4900 4905
refl 4879
law 4907
subst 4882 4878 4480 4906 4908
spec 4894 1 4895
spec 32 4870 4910
subst 4877 4879 4481 4909 4911
+ 4477 4605
+ 5 4913
+ 4865 4608
+ 17 4915
= 4916 25
= 4915 1
+ 4473 4476
+ 4472 4919
+ 1 4920
+ 4474 4921
+ 4492 4864
+ 4491 4923
+ 5 4924
+ 4493 4925
= 4926 1
+ 4474 4920
+ 1 4928
+ 4493 4924
+ 5 4930
= 4931 8
= 4930 1
+ 4474 4919
+ 4472 4934
+ 4493 4923
+ 4491 4936
= 4937 4512
+ 4493 4519
+ 4493 1
+ 4492 4940
= 4939 4941
+ 4532 1
+ 5 4943
= 4535 4944
all 4945
spec 34 4474 867
spec 4946 4473 4947
spec 4942 4476 4948
refl 4935
law 4950
subst 4938 4934 4869 4949 4951
+ 4493 4512
+ 4491 4940
= 4953 4954
spec 4946 4472 4947
spec 4955 4919 4956
subst 4933 4935 4870 4952 4957
refl 4929
law 4959
subst 4932 4928 4870 4958 4960
+ 4493 8
+ 5 4940
= 4962 4963
spec 4946 1 4947
spec 4964 4920 4965
subst 4927 4929 4871 4961 4966
+ 4476 4605
+ 4474 4968
+ 4864 4608
+ 4493 4970
= 4971 4940
= 4970 1
+ 4473 112
+ 4472 4974
+ 1 4975
+ 4475 4976
+ 4492 127
+ 4491 4978
+ 5 4979
+ 4494 4980
= 4981 1
+ 4475 4975
+ 1 4983
+ 4494 4979
+ 5 4985
= 4986 8
= 4985 1
+ 4475 4974
+ 4472 4989
+ 4494 4978
+ 4491 4991
= 4992 4512
+ 4494 4519
+ 4492 4528
= 4994 4995
* 112 526
+ 4997 8
+ 4997 1
+ 5 4999
= 4998 5000
all 5001
spec 34 4475 867
spec 5002 4473 5003
spec 4996 112 5004
refl 4990
law 5006
subst 4993 4989 4919 5005 5007
+ 4494 4512
+ 4491 4528
= 5009 5010
spec 5002 4472 5003
spec 5011 4974 5012
subst 4988 4990 4920 5008 5013
refl 4984
law 5015
subst 4987 4983 4920 5014 5016
+ 4494 8
+ 5 4528
= 5018 5019
spec 5002 1 5003
spec 5020 4975 5021
subst 4982 4984 4921 5017 5022
+ 112 4605
+ 4475 5024
+ 127 4608
+ 4494 5026
= 5027 4528
= 5026 1
+ 112 4604
+ 1 5030
+ 127 4607
+ 5 5032
= 5033 8
= 5032 1
+ 112 4473
+ 4472 5036
+ 127 4492
+ 4491 5038
= 5039 4512
spec 1322 4473 1323
refl 5037
law 5042
subst 5040 5036 4974 5041 5043
+ 127 4512
+ 4491 128
= 5045 5046
+ 375 8
+ 5 1524
= 5048 5049
all 5050
spec 34 112 867
spec 5051 4472 5052
spec 5047 4473 5053
subst 5035 5037 4975 5044 5054
refl 5031
law 5056
subst 5034 5030 4975 5055 5057
+ 127 8
+ 5 128
= 5059 5060
spec 5051 1 5052
spec 5061 4604 5062
subst 5029 5031 4976 5058 5063
refl 5025
law 5065
subst 5028 5024 4976 5064 5066
+ 4864 1
+ 4494 128
= 5068 5069
+ 4997 5
+ 5071 1
= 5072 4998
all 5073
spec 23 4475 867
spec 5074 112 5075
spec 5070 4605 5076
subst 4973 5025 4977 5067 5077
subst 4973 4977 4921 5023 5078
refl 4969
law 5080
subst 4972 4968 4921 5079 5081
+ 4865 1
+ 4493 5068
= 5083 5084
spec 4537 4476 4538
spec 5085 4605 5086
subst 4918 4969 4922 5082 5087
subst 4918 4922 4871 4967 5088
refl 4914
law 5090
subst 4917 4913 4871 5089 5091
+ 4866 1
+ 17 5083
= 5093 5094
spec 4549 4477 4550
spec 5095 4605 5096
subst 4868 4914 4872 5092 5097
subst 4868 4872 4481 4912 5098
+ 4478 3235
+ 4866 4461
= 5101 5093
= 4461 1
* 4598 1
* 4601 5
= 5105 1
* 4597 1
+ 55 5107
* 51 5
* 4600 5
+ 5109 5110
= 5111 1
+ 1 5107
+ 5 5110
= 5114 8
= 5110 1
* 4471 1
+ 5117 4805
* 4490 5
* 519 5
+ 5119 5120
= 5121 1
+ 4472 4805
+ 4491 5120
= 5124 4512
* 519 1
= 5126 4817
spec 66 375 867
spec 5127 1 5128
refl 5123
law 5130
subst 5125 4805 4473 5129 5131
+ 1 5120
= 5121 5133
= 5119 1
* 127 4473
* 375 4492
= 5137 1
* 1 127
* 5139 375
* 4475 1
* 5 4805
= 5141 5142
spec 86 1 867
spec 85 127 5144
spec 5143 375 5145
* 127 1
* 5147 375
* 375 5
* 5149 519
= 5150 4817
= 4805 4473
spec 66 127 867
spec 5152 1 5153
refl 5148
law 5155
subst 5151 5147 5139 5154 5156
= 1 5150
* 5149 1
* 375 59
= 5159 5160
* 5120 1
* 519 59
= 5162 5163
all 5164
spec 86 127 867
spec 5165 1 5166
spec 5161 375 5167
subst 5158 5148 5136 5168 5156
subst 5138 5148 5140 5157 5169
subst 5138 5140 4472 5146 5170
* 127 4805
* 375 5120
= 5173 4805
refl 5172
law 5175
subst 5174 4805 4473 5129 5176
* 4490 1
* 375 5126
= 5178 5179
spec 5165 375 5166
spec 5180 1 5181
subst 5135 5172 5136 5177 5182
subst 5135 5136 4472 5171 5183
refl 5118
law 5185
subst 5134 5117 4472 5184 5186
subst 5122 5123 4604 5132 5187
* 4600 1
+ 5178 5126
= 5189 5190
* 4761 1
* 4531 1
+ 5193 59
= 5192 5194
all 5195
spec 80 4471 867
spec 5196 375 5197
spec 5191 1 5198
subst 5116 5118 4604 5188 5199
refl 5113
law 5201
subst 5115 5107 4604 5200 5202
+ 1 5110
= 5111 5204
spec 56 1 867
refl 5108
law 5207
subst 5205 55 1 5206 5208
subst 5112 5113 4605 5203 5209
* 4601 1
+ 55 5189
= 5211 5212
spec 4811 4597 4812
spec 5213 1 5214
subst 5106 5108 4605 5210 5215
= 4461 64
subst 5217 2586 4598 4848 4464
subst 5103 5104 4605 5216 5218
refl 5100
law 5220
subst 5102 3235 4605 5219 5221
+ 1 4461
= 4469 5223
= 4457 1
= 4457 1321
= 4456 1
= 4456 70
refl 4450
law 5229
subst 5228 2586 4598 4848 5230
subst 5227 4631 4485 4677 5231
refl 4451
law 5233
subst 5226 4450 4485 5232 5234
subst 5225 4515 4478 4553 5235
+ 4451 3235
refl 5237
law 5238
subst 5224 4451 4478 5236 5239
subst 4470 5100 4863 5222 5240
subst 4470 4863 4481 5099 5241
subst 4470 4481 4444 4862 5242
subst 4459 3235 17 4468 5243
subst 4449 4451 519 4455 5244
mp 4445 4446 5245
intro 5246
mp 4442 867 5247
intro 5248
gen 5249
mp 4436 867 5250
intro 5251
dne 5252
mp 4433 867 5253
intro 5254
gen 5255
mp 472 4428 5256
intro 5257
dne 5258
mp 486 4422 5259
intro 5260
intro 5261
intro 5262
gen 5263
gen 5264
gen 5265
gen 5266
gen 5267
mp 496 4415 5268
intro 5269
* 127 112
+ 5271 17
* 670 5272
+ 112 5273
= 5274 1
* 5 112
* 1 5276
* 17 112
* 1 5278
* 112 112
* 17 5280
* 1 5281
+ 17 5278
+ 5 5283
+ 5282 5284
+ 5279 5285
+ 5277 5286
+ 64 5287
* 5 5272
+ 5289 112
* 5290 565
+ 5291 17
= 1 5292
= 5292 1
+ 5282 5283
+ 5279 5295
+ 5277 5296
+ 64 5297
+ 5298 5
* 5 17
* 17 127
* 5 5301
* 112 127
* 5 5303
* 127 127
* 112 5305
* 5 5306
+ 112 5303
+ 5307 5308
+ 5304 5309
+ 5302 5310
+ 5300 5311
+ 5312 17
= 5313 1
+ 5297 5
+ 64 5315
+ 5311 17
+ 5300 5317
+ 5300 1
= 5318 5319
= 5317 1
+ 5296 5
+ 5277 5322
+ 5310 17
+ 5302 5324
+ 5302 1
= 5325 5326
= 5324 1
+ 5295 5
+ 5279 5329
+ 5309 17
+ 5304 5331
+ 5304 1
= 5332 5333
= 5331 1
+ 5283 5
+ 5282 5336
+ 5308 17
+ 5307 5338
+ 5307 1
= 5339 5340
= 5338 1
+ 5 5278
+ 17 5343
+ 112 25
+ 17 113
= 5345 5346
all 5061
spec 34 17 867
spec 5348 5 5349
spec 5347 5278 5350
+ 5278 5
+ 17 5352
+ 5303 17
+ 112 5354
= 5355 113
+ 5303 1
+ 1 5303
= 5357 5358
spec 15 5278 867
spec 5359 5 5360
refl 5353
law 5362
subst 5356 5352 5343 5361 5363
+ 5308 1
+ 112 5357
= 5365 5366
+ 1318 1
= 5368 5059
all 5369
spec 23 17 867
spec 5370 5278 5371
spec 5367 5 5372
subst 5342 5353 5344 5364 5373
subst 5342 5344 5284 5351 5374
refl 5337
law 5376
subst 5341 5336 5284 5375 5377
+ 5309 1
+ 5307 5365
= 5379 5380
* 375 375
* 127 5382
* 17 5383
+ 5384 5
+ 5385 1
+ 5384 8
= 5386 5387
all 5388
spec 23 5282 867
spec 5389 5283 5390
spec 5381 5 5391
subst 5335 5337 5285 5378 5392
refl 5330
law 5394
subst 5334 5329 5285 5393 5395
+ 5310 1
+ 5304 5379
= 5397 5398
* 17 4471
+ 5400 5
+ 5401 1
+ 5400 8
= 5402 5403
all 5404
spec 23 5279 867
spec 5405 5295 5406
spec 5399 5 5407
subst 5328 5330 5286 5396 5408
refl 5323
law 5410
subst 5327 5322 5286 5409 5411
+ 5311 1
+ 5302 5397
= 5413 5414
* 112 375
* 17 5416
+ 5417 5
+ 5418 1
+ 5417 8
= 5419 5420
all 5421
spec 23 5277 867
spec 5422 5296 5423
spec 5415 5 5424
subst 5321 5323 5287 5412 5425
refl 5316
law 5427
subst 5320 5315 5287 5426 5428
+ 5312 1
+ 5300 5413
= 5430 5431
+ 5352 1
+ 5278 8
= 5433 5434
all 5435
spec 23 64 867
spec 5436 5297 5437
spec 5432 5 5438
subst 5314 5316 5288 5429 5439
= 5292 42
= 5291 1
+ 5279 17
+ 64 5443
* 5444 1312
+ 5304 112
+ 5300 5446
* 5447 1314
= 5448 1
+ 64 5277
+ 5450 5296
+ 5300 5302
+ 5452 1
+ 5300 5326
= 5453 5454
spec 5436 5277 5437
spec 5455 5296 5456
* 64 1312
* 5443 1312
+ 5458 5459
* 5300 1314
* 5446 1314
+ 5461 5462
= 5463 1
+ 5450 5459
+ 5452 5462
= 5466 5453
= 5462 1
+ 5279 5282
+ 5469 5283
+ 5304 5307
+ 5471 1
+ 5304 5340
= 5472 5473
spec 5405 5282 5406
spec 5474 5283 5475
* 5279 1312
* 17 1312
+ 5477 5478
* 5304 1314
* 112 1314
+ 5480 5481
= 5482 1
+ 5469 5478
+ 5471 5481
= 5485 5472
= 5481 1
+ 4644 5278
* 112 51
+ 5489 5303
= 5490 5358
spec 53 17 867
refl 5488
law 5493
subst 5491 4644 17 5492 5494
* 112 230
+ 5489 252
= 5496 5497
* 127 8
* 127 5
+ 5500 5147
= 5499 5501
all 5502
spec 74 17 867
spec 5503 51 5504
spec 5498 112 5505
subst 5487 5488 5283 5495 5506
refl 5484
law 5508
subst 5486 5478 5283 5507 5509
+ 1 5481
= 5482 5511
= 5480 1
* 5279 51
* 5279 112
+ 5514 5515
* 5304 51
* 5304 127
+ 5517 5518
= 5519 1
+ 5279 5515
+ 5304 5518
= 5522 5333
= 5518 1
* 5278 112
* 1 5525
* 5303 127
* 5 5527
= 5528 59
* 5303 1
* 112 5147
= 5530 5531
* 5500 1
* 127 59
= 5533 5534
all 5535
spec 86 17 867
spec 5536 112 5537
spec 5532 112 5538
refl 5526
law 5540
subst 5529 5525 5281 5539 5541
* 5304 1
* 5 5530
= 5543 5544
spec 85 5278 5144
spec 5545 112 5546
subst 5524 5526 5282 5542 5547
refl 5521
law 5549
subst 5523 5515 5282 5548 5550
+ 1 5518
= 5519 5552
spec 53 5279 867
refl 5516
law 5555
subst 5553 5514 5279 5554 5556
subst 5520 5521 5469 5551 5557
* 5304 230
+ 5517 5543
= 5559 5560
* 5400 8
* 5400 5
* 5400 1
+ 5563 5564
= 5562 5565
all 5566
spec 74 5279 867
spec 5567 51 5568
spec 5561 112 5569
subst 5513 5516 5469 5558 5570
refl 5479
law 5572
subst 5512 5477 5469 5571 5573
subst 5483 5484 5470 5510 5574
* 5446 1
+ 5543 252
= 5576 5577
* 5401 1
+ 5564 59
= 5579 5580
all 5581
spec 80 5279 867
spec 5582 17 5583
spec 5578 1312 5584
subst 5468 5479 5470 5575 5585
subst 5468 5470 5296 5476 5586
refl 5465
law 5588
subst 5467 5459 5296 5587 5589
+ 1 5462
= 5463 5591
= 5461 1
* 64 51
* 64 112
+ 5594 5595
* 5300 51
* 5300 127
+ 5597 5598
= 5599 1
+ 64 5595
+ 5300 5598
= 5602 5319
* 5300 1
* 5 70
= 5604 5605
spec 85 5 5144
spec 5606 112 5607
refl 5601
law 5609
subst 5603 5595 5277 5608 5610
+ 1 5598
= 5599 5612
spec 53 64 867
refl 5596
law 5615
subst 5613 5594 64 5614 5616
subst 5600 5601 5450 5611 5617
* 5300 230
+ 5597 5604
= 5619 5620
* 5278 8
* 5278 5
* 5278 1
+ 5623 5624
= 5622 5625
all 5626
spec 74 64 867
spec 5627 51 5628
spec 5621 112 5629
subst 5593 5596 5450 5618 5630
refl 5460
law 5632
subst 5592 5458 5450 5631 5633
subst 5464 5465 5451 5590 5634
* 5447 1
+ 5604 5576
= 5636 5637
* 5352 1
+ 5624 59
= 5639 5640
all 5641
spec 80 64 867
spec 5642 5443 5643
spec 5638 1312 5644
subst 5449 5460 5451 5635 5645
subst 5449 5451 5298 5457 5646
* 5444 294
* 5447 565
= 5649 5636
refl 5648
law 5651
subst 5650 294 1312 1363 5652
* 1 565
= 5291 5654
= 5290 1
+ 64 5279
+ 5657 17
+ 5300 5304
+ 5659 1
+ 5300 5333
= 5660 5661
spec 5436 5279 5437
spec 5662 17 5663
= 5290 1308
= 5289 1
* 1 5343
* 5 25
+ 5300 59
= 5668 5669
spec 73 5 4695
spec 5670 5278 5671
= 5289 59
= 5272 1
= 5272 42
= 5147 5139
spec 66 112 867
spec 5676 17 5677
refl 452
law 5679
subst 5675 359 5278 5678 5680
subst 5674 5352 5343 5361 5681
refl 455
law 5683
subst 5673 452 5343 5682 5684
subst 5666 5667 5657 5672 5685
refl 456
law 5687
subst 5665 455 5657 5686 5688
subst 5656 5658 5444 5664 5689
refl 457
law 5691
subst 5655 456 5444 5690 5692
subst 5442 5648 5445 5653 5693
subst 5442 5445 5298 5647 5694
refl 458
law 5696
subst 5441 457 5298 5695 5697
subst 5294 5299 5288 5440 5698
subst 5293 458 5288 5699 5697
+ 5282 5343
+ 5279 5701
+ 5277 5702
+ 64 5703
+ 17 5704
+ 17 5303
+ 5307 5706
+ 5304 5707
+ 5302 5708
+ 5300 5709
+ 112 5710
= 5711 1
+ 17 5703
+ 64 5713
+ 112 5709
+ 5300 5715
= 5716 5319
= 5715 1
+ 17 5702
+ 5277 5719
+ 112 5708
+ 5302 5721
= 5722 5326
= 5721 1
+ 17 5701
+ 5279 5725
+ 112 5707
+ 5304 5727
= 5728 5333
= 5727 1
+ 5282 5344
+ 112 5706
+ 5307 5732
= 5733 5340
refl 5731
law 5735
subst 5734 5344 5284 5351 5736
+ 112 5340
+ 5307 113
= 5738 5739
spec 5348 5282 5349
spec 5740 5343 5741
subst 5730 5731 5285 5737 5742
refl 5726
law 5744
subst 5729 5725 5285 5743 5745
+ 112 5333
+ 5304 113
= 5747 5748
spec 5348 5279 5349
spec 5749 5701 5750
subst 5724 5726 5286 5746 5751
refl 5720
law 5753
subst 5723 5719 5286 5752 5754
+ 112 5326
+ 5302 113
= 5756 5757
spec 5348 5277 5349
spec 5758 5702 5759
subst 5718 5720 5287 5755 5760
refl 5714
law 5762
subst 5717 5713 5287 5761 5763
+ 112 5319
+ 5300 113
= 5765 5766
spec 5348 64 5349
spec 5767 5703 5768
subst 5712 5714 5288 5764 5769
= 5274 113
= 5273 1
* 1 112
+ 1 5773
+ 51 5774
* 5775 5343
* 5 127
+ 5 5777
+ 51 5778
* 5779 5706
= 5780 1
+ 5277 5469
+ 64 5782
+ 5343 5783
+ 5302 5471
+ 5300 5785
+ 5706 5786
= 5787 1
+ 5282 5278
+ 5279 5789
+ 5277 5790
+ 64 5791
+ 5 5792
+ 5307 5303
+ 5304 5794
+ 5302 5795
+ 5300 5796
+ 17 5797
= 5798 1
+ 5 5791
+ 64 5800
+ 17 5796
+ 5300 5802
= 5803 5319
= 5802 1
+ 5 5790
+ 5277 5806
+ 17 5795
+ 5302 5808
= 5809 5326
= 5808 1
+ 5 5789
+ 5279 5812
+ 17 5794
+ 5304 5814
= 5815 5333
+ 17 5340
+ 5307 25
= 5817 5818
spec 4894 5282 4895
spec 5819 5278 5820
refl 5813
law 5822
subst 5816 5812 5701 5821 5823
+ 17 5333
+ 5304 25
= 5825 5826
spec 4894 5279 4895
spec 5827 5789 5828
subst 5811 5813 5702 5824 5829
refl 5807
law 5831
subst 5810 5806 5702 5830 5832
+ 17 5326
+ 5302 25
= 5834 5835
spec 4894 5277 4895
spec 5836 5790 5837
subst 5805 5807 5703 5833 5838
refl 5801
law 5840
subst 5804 5800 5703 5839 5841
+ 17 5319
+ 5300 25
= 5843 5844
spec 4894 64 4895
spec 5845 5791 5846
subst 5799 5801 5704 5842 5847
+ 5278 5783
+ 5 5849
+ 5303 5786
+ 17 5851
= 5852 25
= 5851 1
+ 5278 5782
+ 64 5855
+ 5303 5785
+ 5300 5857
= 5858 5319
= 5857 1
+ 5278 5469
+ 5277 5861
+ 5303 5471
+ 5302 5863
= 5864 5326
= 5863 1
+ 5278 5282
+ 5279 5867
+ 5303 5307
+ 5304 5869
= 5870 5333
spec 5359 5282 5360
refl 5868
law 5873
subst 5871 5867 5789 5872 5874
+ 5303 5333
+ 5304 5357
= 5876 5877
+ 4471 8
+ 4471 1
+ 5 5880
= 5879 5881
all 5882
spec 34 5278 867
spec 5883 5279 5884
spec 5878 5282 5885
subst 5866 5868 5790 5875 5886
refl 5862
law 5888
subst 5865 5861 5790 5887 5889
+ 5303 5326
+ 5302 5357
= 5891 5892
spec 5883 5277 5884
spec 5893 5469 5894
subst 5860 5862 5791 5890 5895
refl 5856
law 5897
subst 5859 5855 5791 5896 5898
+ 5303 5319
+ 5300 5357
= 5900 5901
spec 5883 64 5884
spec 5902 5782 5903
subst 5854 5856 5792 5899 5904
refl 5850
law 5906
subst 5853 5849 5792 5905 5907
+ 5706 1
+ 17 5357
= 5909 5910
spec 4549 5278 4550
spec 5911 5783 5912
subst 5788 5850 5793 5908 5913
subst 5788 5793 5704 5848 5914
* 51 5343
* 5774 5343
+ 5916 5917
* 51 5706
* 5778 5706
+ 5919 5920
= 5921 1
+ 5343 5917
+ 5706 5920
= 5924 5909
= 5920 1
+ 5277 5282
+ 5657 5927
+ 5302 5307
+ 5659 5929
= 5930 1
+ 5279 5927
+ 64 5932
+ 5304 5929
+ 5300 5934
= 5935 5319
+ 5304 5326
+ 5302 5333
= 5937 5938
+ 5400 1
+ 5 5940
= 5403 5941
all 5942
spec 34 5279 867
spec 5943 5277 5944
spec 5939 5282 5945
refl 5933
law 5947
subst 5936 5932 5782 5946 5948
spec 5662 5927 5663
subst 5931 5933 5783 5949 5950
* 5773 5343
+ 5667 5952
* 5 5706
* 5777 5706
+ 5954 5955
= 5956 1
+ 5657 5952
+ 5659 5955
= 5959 5660
= 5955 1
* 5773 5
* 5773 5278
+ 5962 5963
* 5777 17
* 5777 5303
+ 5965 5966
= 5967 1
+ 5277 5963
+ 5302 5966
= 5970 5326
= 5966 1
* 112 5278
* 1 5973
* 127 5303
* 5 5975
= 5976 59
= 5975 1
* 359 112
* 5271 127
= 5980 5139
refl 5979
law 5982
subst 5981 359 5278 5678 5983
= 1 5980
* 5271 1
* 127 252
= 5986 5987
all 5161
spec 86 112 867
spec 5989 17 5990
spec 5988 112 5991
subst 5985 5979 5973 5992 5983
subst 5978 5979 5525 5984 5993
subst 5978 5525 5281 5539 5994
refl 5974
law 5996
subst 5977 5973 5281 5995 5997
* 5777 1
* 5 5147
= 5999 6000
spec 85 112 5144
spec 6001 5278 6002
subst 5972 5974 5282 5998 6003
refl 5969
law 6005
subst 5971 5963 5282 6004 6006
+ 1 5966
= 5967 6008
= 5965 1
* 1 148
* 5 146
= 6012 59
spec 5676 5 5677
refl 6011
law 6015
subst 6013 148 5276 6014 6016
spec 6001 5 6002
subst 6010 6011 5277 6017 6018
refl 5964
law 6020
subst 6009 5962 5277 6019 6021
subst 5968 5969 5927 6007 6022
* 5777 25
+ 5965 5999
= 6024 6025
* 17 375
* 6027 8
* 6027 5
* 6027 1
+ 6029 6030
= 6028 6031
all 6032
spec 74 5773 867
spec 6033 5 6034
spec 6026 5278 6035
subst 5961 5964 5927 6023 6036
refl 5958
law 6038
subst 5960 5952 5927 6037 6039
+ 1 5955
= 5956 6041
refl 5953
law 6043
subst 6042 5667 5657 5672 6044
subst 5957 5958 5928 6040 6045
* 5778 1
+ 59 5999
= 6047 6048
spec 79 5773 4721
spec 6049 5343 6050
subst 5926 5953 5928 6046 6051
subst 5926 5928 5783 5951 6052
refl 5923
law 6054
subst 5925 5917 5783 6053 6055
+ 1 5920
= 5921 6057
= 5919 1
* 51 5278
+ 5109 6060
* 51 5303
+ 4157 6062
= 6063 1
+ 5 6060
+ 17 6062
= 6066 25
spec 56 5278 867
refl 6065
law 6069
subst 6067 6060 5278 6068 6070
+ 1 6062
= 6063 6072
spec 56 5 867
refl 6061
law 6075
subst 6073 5109 5 6074 6076
subst 6064 6065 5343 6071 6077
* 51 25
+ 4157 55
= 6079 6080
* 51 8
+ 5109 55
= 6082 6083
all 6084
spec 74 51 867
spec 6085 5 6086
spec 6081 5278 6087
subst 6059 6061 5343 6078 6088
refl 5918
law 6090
subst 6058 5916 5343 6089 6091
subst 5922 5923 5784 6056 6092
* 5779 1
+ 55 6047
= 6094 6095
spec 4811 5774 4812
spec 6096 5343 6097
subst 5781 5918 5784 6093 6098
subst 5781 5784 5704 5915 6099
* 5775 452
* 5779 5272
= 6102 6094
refl 6101
law 6104
subst 6103 452 5343 5682 6105
* 1 5272
= 5273 6107
= 670 1
+ 5774 51
+ 5778 51
= 6111 1
+ 51 5773
+ 1 6113
spec 1619 5773 1621
+ 5773 51
+ 1 6116
+ 5777 51
+ 5 6118
= 6119 8
+ 5777 1
+ 1 5777
= 6121 6122
spec 15 5773 867
spec 6123 51 6124
refl 6117
law 6126
subst 6120 6116 6113 6125 6127
+ 5778 1
+ 5 6121
= 6129 6130
spec 22 5773 1635
spec 6131 51 6132
subst 6112 6117 6114 6128 6133
subst 6112 6114 5775 6115 6134
s 5774
= 1 6111
+ 5774 0
s 6138
+ 5778 0
s 6140
= 6141 193
add0 5774
law 6143
refl 6139
law 6145
subst 6142 6138 5774 6144 6146
addS 5774 0
law 6148
subst 6112 6139 6136 6147 6149
refl 6110
law 6151
subst 6137 6110 6136 6150 6152
= 670 193
= 572 1
* 1312 1
* 1314 5
= 6157 1
+ 55 252
+ 5109 5500
= 6160 1
+ 1 252
+ 5 5500
= 6163 8
spec 5676 1 5677
refl 6162
law 6166
subst 6164 252 5773 6165 6167
+ 1 5500
= 6160 6169
refl 6159
law 6171
subst 6170 55 1 5206 6172
subst 6161 6162 5774 6168 6173
* 1314 1
+ 55 5147
= 6175 6176
spec 4811 112 4812
spec 6177 1 6178
subst 6158 6159 5774 6174 6179
= 572 64
refl 299
law 6182
subst 6181 294 1312 1363 6183
subst 6155 6156 5774 6180 6184
refl 451
law 6186
subst 6154 299 5774 6185 6187
subst 6109 6136 6110 6153 6188
subst 6109 6110 5775 6135 6189
refl 453
law 6191
subst 6108 451 5775 6190 6192
subst 5772 6101 5776 6106 6193
subst 5772 5776 5704 6100 6194
refl 454
law 6196
subst 5771 453 5704 6195 6197
subst 5275 5705 5288 5770 6198
subst 5275 5288 458 5700 6199
gen 6200
gen 6201
gen 6202
gen 6203
mp 463 5270 6204
intro 6205
imp 430 3985
all 6207
imp 6208 89
all 6209
imp 6210 89
imp 204 6211
all 6212
spec 6212 1 867
mp 92 6214 1507
intro 6215
imp 298 3985
all 6217
imp 6218 89
all 6219
imp 6220 89
imp 219 6221
imp 6212 6222
all 6223
imp 934 441
all 6225
imp 6226 89
all 6227
imp 6228 89
imp 97 6229
ind 6212
* 790 1
* 314 0
s 6233
= 6232 6234
imp 6235 89
all 6236
imp 6237 89
imp 934 6238
all 6239
spec 6227 0 867
gen 992
mp 6240 6241 6242
intro 6243
intro 6244
mp 6230 6231 6245
spec 3194 5 3195
mp 102 6247 3197
mp 219 6248 867
mp 204 867 6249
= 7 565
imp 6251 89
all 6252
imp 6253 89
* 2621 17
s 6255
= 3995 6256
imp 6257 89
all 6258
imp 6259 89
imp 6254 6260
all 6261
imp 6262 89
all 6263
imp 6264 89
* 391 5
= 6266 4200
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
= 113 112
imp 6273 89
all 6274
imp 6275 89
* 521 5
= 6277 4211
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 1100 6284
imp 4138 6285
imp 2619 6286
imp 2612 6287
imp 2098 2669
imp 243 6289
all 6290
* 689 5
s 4243
= 6292 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 219 6300
imp 2758 6301
imp 6291 6302
imp 2665 6303
all 6304
= 230 526
imp 6306 89
all 6307
imp 6308 89
= 59 694
imp 6310 89
all 6311
imp 6312 89
imp 374 6313
imp 243 6314
all 6315
* 1869 5
* 2850 1
s 6318
= 6317 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 219 6326
imp 386 6327
imp 6316 6328
imp 6309 6329
all 6330
all 6331
spec 407 112 867
spec 6332 17 6333
spec 6305 17 6334
spec 6288 5 6335
mp 370 6336 867
mp 382 6337 867
spec 92 17 867
mp 6276 6338 6339
mp 1162 6340 867
= 7 567
imp 6342 89
all 6343
imp 6344 89
* 4351 17
s 6346
= 4383 6347
imp 6348 89
all 6349
imp 6350 89
imp 6345 6351
all 6352
imp 6353 89
all 6354
imp 6355 89
= 7 1424
imp 6357 89
all 6358
imp 6359 89
* 2941 1
* 2975 17
s 6362
= 6361 6363
imp 6364 89
all 6365
imp 6366 89
imp 6360 6367
all 6368
imp 6369 89
all 6370
imp 6371 89
* 127 6347
+ 6373 17
* 4351 6374
s 6375
= 4383 6376
imp 6377 89
all 6378
imp 6379 89
imp 6345 6380
all 6381
* 17 4200
+ 6383 1
spec 6370 6384 867
* 1869 1
= 6386 5
imp 6387 89
all 6388
imp 6389 89
s 4461
* 4044 6391
* 112 6391
+ 6393 5
* 2621 6394
s 6395
= 1 6376
* 4351 1
s 6398
* 127 6399
+ 6400 1
* 4351 6401
s 6402
* 4353 6399
= 6403 6404
* 2975 1
s 6406
* 5 6407
+ 6408 1
* 2975 6409
s 6410
* 2975 5
s 6412
* 6413 6407
= 6411 6414
all 6415
spec 418 2621 867
spec 6416 112 6417
spec 6405 5 6418
refl 6396
law 6420
subst 6397 6396 6392 6419 6421
= 1 127
imp 6423 89
* 4353 6347
= 4383 6425
imp 6426 89
all 6427
imp 6428 89
* 2975 375
s 6430
= 6386 6431
imp 6432 89
all 6433
imp 6434 89
* 6431 5
= 6386 6436
imp 6437 89
all 6438
imp 6439 89
imp 6435 6440
= 4303 17
imp 6442 89
all 6443
imp 6444 89
= 4303 69
imp 6446 89
all 6447
imp 6448 89
imp 6445 6449
all 6450
* 193 519
s 6452
spec 263 6453 867
spec 6451 4044 6454
spec 6441 6391 6455
= 7 375
imp 6457 89
all 6458
imp 6459 89
= 6361 6431
imp 6461 89
all 6462
imp 6463 89
imp 4380 6464
spec 6465 1 867
spec 209 127 1053
spec 227 127 1055
mp 6345 6468 867
mp 1910 6467 6469
mp 6424 6470 867
mp 6460 6466 6471
mp 4387 6456 6472
mp 6429 867 6473
intro 6474
* 2975 112
s 6476
* 6431 6477
= 6361 6478
imp 6479 89
all 6480
imp 6481 89
subst 1046 1 127 867 3548
* 1424 694
s 6484
* 6485 1
= 6486 5
imp 6487 89
all 6488
imp 6489 89
* 6391 4044
= 1 6425
* 4353 1
* 1 4353
= 6493 6494
spec 66 4044 867
spec 6495 6391 6496
refl 6392
law 6498
subst 6492 6392 6491 6497 6499
* 567 526
s 6501
* 6502 1
= 6503 6347
imp 6504 89
all 6505
imp 6506 89
= 6486 6477
imp 6508 89
all 6509
imp 6510 89
* 6477 5
= 6486 6512
imp 6513 89
all 6514
imp 6515 89
imp 6511 6516
* 1486 1874
s 6518
* 6519 1
= 6520 17
imp 6521 89
all 6522
imp 6523 89
= 6520 69
imp 6525 89
all 6526
imp 6527 89
imp 6524 6528
all 6529
* 565 519
s 6531
spec 263 6532 867
spec 6530 6391 6533
spec 6517 4044 6534
* 6532 17
= 6536 6391
spec 6505 17 867
mp 6537 6538 867
intro 6539
mp 6507 6535 6540
subst 6490 6491 6392 6500 6541
subst 6482 127 1 6483 6542
mp 6429 867 6543
intro 6544
mp 6424 6475 6545
intro 6546
dne 6547
subst 6390 6392 6396 6422 6548
intro 6549
gen 6550
mp 6382 6385 6551
intro 6552
mp 6372 867 6553
intro 6554
gen 6555
mp 6269 867 6556
intro 6557
dne 6558
mp 6356 867 6559
intro 6560
gen 6561
mp 6272 6341 6562
intro 6563
dne 6564
mp 6265 867 6565
intro 6566
gen 6567
mp 6210 6250 6568
intro 6569
dne 6570
intro 6571
intro 6572
gen 6573
mp 6224 6246 6574
mp 6213 6216 6575
intro 6576
intro 6577
gen 6578
gen 6579
mp 450 6206 6580
intro 6581
s 148
* 17 6583
+ 6584 5
* 112 6585
s 6586
= 6587 1
* 17 17
* 5 6589
* 1 6590
* 1 17
+ 6592 5300
+ 6591 6593
+ 51 6594
s 359
* 6596 6583
= 1 6597
= 6597 1
+ 51 5300
+ 51 6592
* 6600 6601
+ 51 5278
+ 51 5276
* 6603 6604
= 6605 1
+ 6591 5300
+ 6601 6607
* 5 5281
+ 6609 5278
+ 6604 6610
= 6611 1
+ 6592 6607
+ 51 6613
+ 5276 6610
+ 51 6615
= 6616 230
+ 6609 1
+ 5276 6618
+ 5276 1
+ 6609 6620
= 6619 6621
+ 5301 8
+ 5301 1
+ 5 6624
= 6623 6625
all 6626
spec 34 6592 867
spec 6627 6591 6628
spec 6622 5300 6629
refl 6614
law 6631
subst 6617 6613 6594 6630 6632
+ 6604 1
+ 51 6620
= 6634 6635
spec 1335 6592 1336
spec 6636 6607 6637
subst 6612 6614 6595 6633 6638
* 51 6601
* 5300 6601
+ 6640 6641
* 51 6604
* 5278 6604
+ 6643 6644
= 6645 1
+ 6601 6641
+ 6604 6644
= 6648 6634
= 6644 1
+ 5300 6591
+ 5278 1
+ 1 5278
= 6652 6653
spec 15 5300 867
spec 6654 6591 6655
* 5300 6592
+ 5597 6657
* 5278 51
* 5278 5276
+ 6659 6660
= 6661 1
+ 5300 6657
+ 5278 6660
= 6664 6652
= 6660 1
* 1 6589
* 5 6667
* 5 5280
* 17 6669
= 6670 1
* 64 6589
spec 5606 6589 5607
* 59 6589
* 69 5280
* 1 5280
= 6675 6676
= 70 6592
spec 66 5 867
spec 6678 1 6679
refl 6674
law 6681
subst 6677 59 64 6680 6682
= 1 6675
* 148 1
* 112 59
= 6685 6686
all 6687
spec 86 5 867
spec 6688 1 6689
spec 84 6589 6690
subst 6684 6674 6668 6691 6682
subst 6671 6674 6672 6683 6692
subst 6671 6672 6591 6673 6693
* 17 6592
* 5 6695
* 112 5276
* 17 6697
= 6698 70
= 6697 1
* 6592 17
* 5276 1
* 5 252
= 6702 6703
spec 85 17 5144
spec 6704 17 6705
* 70 17
* 148 112
= 6708 5773
= 252 5773
spec 66 17 867
spec 6710 1 6711
refl 6707
law 6713
subst 6709 70 6592 6712 6714
= 1 6708
spec 5536 1 5537
spec 6687 17 6717
subst 6716 6707 6695 6718 6714
subst 6700 6707 6701 6715 6719
subst 6700 6701 6667 6706 6720
refl 6696
law 6722
subst 6699 6695 6667 6721 6723
* 17 252
= 5624 6725
spec 6688 17 6689
spec 6726 6592 6727
subst 6666 6696 6668 6724 6728
subst 6666 6668 6591 6694 6729
refl 6663
law 6731
subst 6665 6657 6591 6730 6732
+ 1 6660
= 6661 6734
spec 53 5300 867
refl 6658
law 6737
subst 6735 5597 5300 6736 6738
subst 6662 6663 6651 6733 6739
* 5278 230
+ 6659 5624
= 6741 6742
* 5303 8
* 5303 5
+ 6745 5530
= 6744 6746
all 6747
spec 74 5300 867
spec 6748 51 6749
spec 6743 6592 6750
subst 6650 6658 6651 6740 6751
subst 6650 6651 6607 6656 6752
refl 6647
law 6754
subst 6649 6641 6607 6753 6755
+ 1 6644
= 6645 6757
= 6643 1
* 51 51
* 51 6592
+ 6760 6761
* 51 5276
+ 6760 6763
= 6764 1
+ 51 6761
+ 51 6763
= 6767 230
spec 56 6592 867
refl 6766
law 6770
subst 6768 6761 6592 6769 6771
+ 1 6763
= 6764 6773
spec 56 51 867
refl 6762
law 6776
subst 6774 6760 51 6775 6777
subst 6765 6766 6601 6772 6778
* 51 230
+ 6760 55
= 6780 6781
spec 6085 51 6086
spec 6782 6592 6783
subst 6759 6762 6601 6779 6784
refl 6642
law 6786
subst 6758 6640 6601 6785 6787
subst 6646 6647 6608 6756 6788
* 6603 1
+ 55 5624
= 6790 6791
spec 4811 5300 4812
spec 6792 6601 6793
subst 6606 6642 6608 6789 6794
subst 6606 6608 6595 6639 6795
* 6600 409
* 6603 6583
= 6798 6790
= 6583 1
+ 6592 51
+ 1 5276
= 6620 6802
spec 15 6592 867
spec 6803 51 6804
s 6592
+ 5276 51
= 1 6807
= 6807 1
+ 6592 0
s 6810
+ 5276 0
s 6812
= 6813 193
add0 6592
law 6815
refl 6811
law 6817
subst 6814 6810 6592 6816 6818
addS 6592 0
law 6820
subst 6809 6811 6806 6819 6821
refl 6801
law 6823
subst 6808 6801 6806 6822 6824
= 6583 193
refl 409
law 6827
subst 6826 70 6592 6712 6828
subst 6800 6806 6801 6825 6829
subst 6800 6801 6601 6805 6830
refl 6797
law 6832
subst 6799 409 6601 6831 6833
* 1 6583
= 6597 6835
= 6596 1
+ 5300 51
spec 6654 51 6655
s 5300
+ 5278 51
= 1 6841
= 6841 1
+ 5300 0
s 6844
+ 5278 0
s 6846
= 6847 193
add0 5300
law 6849
refl 6845
law 6851
subst 6848 6844 5300 6850 6852
addS 5300 0
law 6854
subst 6843 6845 6840 6853 6855
refl 6838
law 6857
subst 6842 6838 6840 6856 6858
= 6596 193
spec 6710 5 6711
refl 414
law 6862
subst 6860 69 5300 6861 6863
subst 6837 6840 6838 6859 6864
subst 6837 6838 6600 6839 6865
refl 415
law 6867
subst 6836 414 6600 6866 6868
subst 6599 6797 6602 6834 6869
subst 6599 6602 6595 6796 6870
subst 6598 415 6595 6871 6868
+ 6594 51
+ 5276 5278
+ 6609 6874
+ 6875 51
= 6876 1
+ 51 6593
+ 6591 6878
+ 6609 230
+ 51 6618
= 6880 6881
* 17 5306
+ 6883 8
+ 6883 1
+ 5 6885
= 6884 6886
all 6887
spec 34 6591 867
spec 6888 51 6889
spec 6882 6593 6890
+ 6593 51
+ 6591 6892
+ 6874 51
+ 6609 6894
= 6895 6618
= 6894 1
+ 6592 6600
+ 5276 230
= 6899 6635
spec 6627 51 6628
spec 6900 5300 6901
+ 6592 6838
+ 5276 6841
= 6904 6620
refl 6903
law 6906
subst 6905 6838 6600 6839 6907
+ 6874 1
+ 5276 6652
= 6909 6910
+ 5301 5
+ 6912 1
= 6913 6623
all 6914
spec 23 6592 867
spec 6915 5300 6916
spec 6911 51 6917
subst 6897 6903 6898 6908 6918
subst 6897 6898 6878 6902 6919
refl 6893
law 6921
subst 6896 6892 6878 6920 6922
+ 6875 1
+ 6609 6909
= 6924 6925
+ 6883 5
+ 6927 1
= 6928 6884
all 6929
spec 23 6591 867
spec 6930 6593 6931
spec 6926 51 6932
subst 6877 6893 6879 6923 6933
subst 6877 6879 6595 6891 6934
s 6594
= 1 6876
+ 6594 0
s 6938
+ 6875 0
s 6940
= 6941 193
add0 6594
law 6943
refl 6939
law 6945
subst 6942 6938 6594 6944 6946
addS 6594 0
law 6948
subst 6877 6939 6936 6947 6949
refl 6873
law 6951
subst 6937 6873 6936 6950 6952
= 6587 193
= 6586 1
* 1 5300
+ 6956 5
+ 1 6957
* 17 6958
* 5 5278
+ 6960 17
+ 5 6961
* 112 6962
= 6963 1
* 17 6957
+ 70 6965
* 112 6961
+ 148 6967
= 6968 1
+ 6592 6965
+ 5276 6967
= 6971 6620
= 6967 1
* 17 6956
+ 6974 69
* 112 6960
+ 6976 359
= 6977 1
+ 6591 69
+ 6609 359
= 6980 6618
refl 6979
law 6982
subst 6981 69 5300 6861 6983
+ 1 359
= 6977 6985
= 6976 1
* 17 5300
* 1 6988
* 5 5973
= 6990 59
= 5973 1
* 5300 17
spec 6726 17 6727
* 69 17
= 5979 5773
refl 6995
law 6997
subst 6996 69 5300 6861 6998
= 1 5979
* 359 1
* 112 70
= 7001 7002
spec 5536 5 5537
spec 7003 17 7004
subst 7000 6995 6988 7005 6998
subst 6992 6995 6993 6999 7006
subst 6992 6993 6590 6994 7007
refl 6989
law 7009
subst 6991 6988 6590 7008 7010
* 6592 5300
spec 6704 5300 6705
* 70 5300
* 148 5278
= 7015 5279
refl 7014
law 7017
subst 7016 70 6592 6712 7018
= 1 7015
spec 6687 5300 6717
subst 7020 7014 6974 7021 7018
subst 6987 7014 7012 7019 7022
subst 6987 7012 6989 7013 7023
subst 6987 6989 6591 7011 7024
refl 6975
law 7026
subst 6986 6974 6591 7025 7027
subst 6978 6979 6607 6984 7028
+ 6960 1
* 112 7030
+ 6976 252
= 7031 7032
spec 5503 6956 5504
spec 7033 5 7034
subst 6973 6975 6607 7029 7035
refl 6970
law 7037
subst 6972 6965 6607 7036 7038
+ 1 6967
= 6968 7040
refl 6966
law 7042
subst 7041 70 6592 6712 7043
subst 6969 6970 6613 7039 7044
spec 5503 1 5504
spec 4657 6957 7046
subst 6964 6966 6613 7045 7047
subst 6964 6613 6594 6630 7048
= 6586 252
= 6585 1
+ 6957 1
+ 6961 5
= 7053 1
+ 6956 13
+ 6960 8
+ 5 7030
= 7056 7057
* 17 5303
+ 7059 8
+ 7059 1
+ 5 7061
= 7060 7062
all 7063
spec 34 6956 867
spec 7064 1 7065
spec 7058 5 7066
+ 6956 8
+ 6960 18
= 7069 7030
refl 7068
law 7071
subst 7070 8 13 1659 7072
+ 6961 1
+ 6960 25
= 7074 7075
+ 7059 5
+ 7077 1
= 7078 7060
all 7079
spec 23 6956 867
spec 7080 5 7081
spec 7076 1 7082
subst 7054 7068 7055 7073 7083
subst 7054 7055 6958 7067 7084
= 6585 13
= 6584 1
* 5 6601
* 17 6604
= 7089 1
+ 5 6956
spec 1627 6956 1628
* 5 6592
+ 4641 7093
* 17 5276
+ 4644 7095
= 7096 1
+ 5 7093
+ 17 7095
= 7099 25
= 7095 1
* 64 17
spec 5606 17 5607
* 59 17
* 69 112
= 7105 5773
refl 7104
law 7107
subst 7106 59 64 6680 7108
= 1 7105
spec 84 17 6690
subst 7110 7104 7093 7111 7108
subst 7101 7104 7102 7109 7112
subst 7101 7102 6956 7103 7113
refl 7098
law 7115
subst 7100 7093 6956 7114 7116
+ 1 7095
= 7096 7118
refl 7094
law 7120
subst 7119 4641 5 4667 7121
subst 7097 7098 7091 7117 7122
spec 4674 6592 4675
subst 7090 7094 7091 7123 7124
subst 7090 7091 6957 7092 7125
= 6584 70
refl 410
law 7128
subst 7127 409 6601 6831 7129
subst 7087 7088 6957 7126 7130
refl 411
law 7132
subst 7086 410 6957 7131 7133
subst 7051 7052 6958 7085 7134
refl 412
law 7136
subst 7050 411 6958 7135 7137
subst 6955 6959 6594 7049 7138
refl 413
law 7140
subst 6954 412 6594 7139 7141
subst 6588 6936 6873 6953 7142
subst 6588 6873 6595 6935 7143
subst 6588 6595 415 6872 7144
gen 7145
gen 7146
gen 7147
mp 419 6582 7148
intro 7149
* 2290 5
* 6532 1
s 7152
= 7151 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
= 58 375
imp 7161 89
all 7162
spec 2618 193 867
spec 234 1 867
mp 234 7164 7165
= 113 127
imp 7167 89
all 7168
imp 7169 89
imp 639 186
imp 2439 7171
spec 982 17 983
spec 7172 112 7173
= 1 1239
= 1239 1
+ 51 17
+ 7177 5
= 7178 1
+ 51 18
= 7180 230
refl 1333
law 7182
subst 7181 8 13 1659 7183
+ 7177 1
+ 51 25
= 7185 7186
spec 1335 5 1336
spec 7187 1 7188
subst 7179 1333 1609 7184 7189
= 1239 13
= 168 1
= 1 1624
= 1624 1
+ 17 0
s 7195
= 7196 193
add0 5
law 7198
refl 1383
law 7200
subst 7197 1382 5 7199 7201
addS 5 0
law 7203
subst 7194 1383 6 7202 7204
refl 1377
law 7206
subst 7193 1377 6 7205 7207
subst 7192 1377 1331 1629 7208
refl 7
law 7210
subst 7191 6 1331 7209 7211
subst 7176 1332 1609 7190 7212
subst 7175 7 1609 7213 7211
subst 1608 1609 7 7214 1672
subst 1608 7 17 867 7215
mp 1605 1606 7216
intro 7217
mp 430 7174 7218
mp 7170 7219 867
mp 1100 7166 7220
* 2784 5
s 6503
= 7222 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
* 2290 1
* 2289 2289
* 2289 7232
s 7233
= 7231 7234
imp 7235 89
all 7236
= 230 2289
imp 7238 89
all 7239
imp 7240 89
spec 357 387 867
= 230 572
imp 7243 89
all 7244
imp 7245 89
imp 243 7246
imp 4146 7247
spec 250 168 867
spec 7248 375 7249
mp 4142 7250 4178
mp 2665 7251 867
mp 7241 7242 7252
* 567 694
s 7254
* 7255 5
s 6486
= 7256 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
* 565 17
* 565 2783
* 7265 7266
+ 7267 5
* 2784 7268
= 7269 7223
imp 7270 89
all 7271
imp 7272 89
* 294 5
* 294 2289
* 7274 7275
+ 7276 1
spec 7262 7277 867
* 2290 7277
* 6532 7276
s 7280
= 7279 7281
spec 7271 7276 867
= 7269 1
* 2290 7276
+ 7285 7231
* 2784 7267
+ 7287 7222
= 7288 1
+ 7285 7234
* 2783 2783
* 2783 7291
s 7292
+ 7287 7293
= 7294 1
* 520 7276
s 7296
+ 7285 7297
* 2673 7267
s 7299
+ 7287 7300
= 7301 1
+ 2290 520
* 7303 7276
s 7304
+ 2784 2673
* 7306 7267
s 7307
* 1 7267
s 7309
= 7308 7310
= 1 6502
= 6502 1
+ 294 168
* 7314 519
s 7315
+ 565 294
* 7317 526
s 7318
= 7319 1
+ 2289 520
s 7321
= 1 7306
+ 2784 1
+ 2783 1
s 7325
= 7324 7326
spec 11 2289 867
spec 7327 520 7328
refl 7303
law 7330
subst 7323 7303 7322 7329 7331
= 7319 193
* 7317 1
+ 575 299
= 7334 7335
+ 567 5
* 7337 1
+ 3425 59
= 7338 7339
all 7340
spec 80 294 867
spec 7341 168 7342
spec 7336 519 7343
refl 7316
law 7345
subst 7333 7315 7321 7344 7346
subst 7320 7322 7303 7332 7347
* 1 526
s 7349
= 6502 7350
+ 294 17
s 7352
= 1 7317
addS 294 17
law 7355
refl 7314
law 7357
subst 7354 7314 7353 7356 7358
= 567 193
+ 565 112
= 1 7361
refl 7352
law 7363
subst 7362 7352 127 867 7364
refl 565
law 7366
subst 7360 127 7352 7365 7367
subst 4819 7353 7314 7359 7368
refl 6532
law 7370
subst 7351 565 7314 7369 7371
subst 7313 7316 7303 7348 7372
subst 7312 6532 7303 7373 7371
refl 7305
law 7375
subst 7311 7303 6532 7374 7376
+ 7285 7296
s 7378
+ 7287 7299
s 7380
= 7381 193
= 1 7307
* 7306 1
* 2784 1
* 2673 1
+ 7385 7386
= 7384 7387
+ 7255 5
* 7389 1
* 7255 1
+ 7391 59
= 7390 7392
all 7393
spec 80 2290 867
spec 7394 520 7395
spec 7388 7276 7396
refl 7304
law 7398
subst 7383 7304 7378 7397 7399
refl 7379
law 7401
subst 7382 7378 7304 7400 7402
addS 7285 7296
law 7404
subst 7302 7379 7305 7403 7405
subst 7302 7305 7281 7377 7406
+ 7287 193
= 7294 7408
= 1 7299
= 7299 1
* 168 7274
* 519 7275
* 7412 7413
* 526 7266
* 1 7415
= 7416 7292
* 294 7265
= 1 7418
= 7418 1
* 168 5
* 294 7421
* 294 17
* 565 7423
= 7424 575
refl 7422
law 7426
subst 7425 7421 519 867 7427
+ 6960 5276
+ 5300 7429
+ 5 7430
= 1 7424
= 7424 1
+ 5 5300
* 1312 7434
* 1314 5283
= 7436 1
+ 7434 7429
+ 5283 1
+ 17 6652
= 7439 7440
spec 4549 5300 4550
spec 7441 7429 7442
* 51 7434
* 112 7434
+ 7444 7445
* 51 5283
* 127 5283
+ 7447 7448
= 7449 1
+ 7434 7445
+ 5283 7448
= 7452 7439
= 7448 1
+ 5276 6960
+ 1 5301
= 6624 7456
spec 15 5276 867
spec 7457 6960 7458
* 112 5300
+ 148 7460
* 127 5278
+ 146 7462
= 7463 1
+ 5276 7460
+ 5301 7462
= 7466 6624
= 7462 1
* 5 359
* 17 5271
= 7470 70
refl 7469
law 7472
subst 7471 359 5278 5678 7473
* 5276 17
* 5301 1
* 17 5147
= 7476 7477
spec 6688 112 6689
spec 7478 17 7479
* 148 17
* 146 112
= 7482 5773
refl 7481
law 7484
subst 7483 148 5276 6014 7485
= 1 7482
* 146 1
* 127 70
= 7488 7489
spec 5989 5 5990
spec 7490 17 7491
subst 7487 7481 7460 7492 7485
subst 7468 7481 7475 7486 7493
subst 7468 7475 7469 7480 7494
subst 7468 7469 6960 7474 7495
refl 7465
law 7497
subst 7467 7460 6960 7496 7498
+ 1 7462
= 7463 7500
refl 7461
law 7502
subst 7501 148 5276 6014 7503
subst 7464 7465 7455 7499 7504
* 127 25
+ 146 5147
= 7506 7507
* 375 8
+ 5149 4805
= 7509 7510
all 7511
spec 74 112 867
spec 7512 5 7513
spec 7508 5300 7514
subst 7454 7461 7455 7505 7515
subst 7454 7455 7429 7459 7516
refl 7451
law 7518
subst 7453 7445 7429 7517 7519
+ 1 7448
= 7449 7521
= 7447 1
* 51 5300
+ 5109 7524
+ 4157 6060
= 7526 1
+ 5 7524
+ 17 6060
= 7529 25
spec 56 5300 867
refl 7528
law 7532
subst 7530 7524 5300 7531 7533
+ 1 6060
= 7526 7535
refl 7525
law 7537
subst 7536 5109 5 6074 7538
subst 7527 7528 7434 7534 7539
spec 6081 5300 6087
subst 7523 7525 7434 7540 7541
refl 7446
law 7543
subst 7522 7444 7434 7542 7544
subst 7450 7451 7438 7520 7545
spec 6177 7434 6178
subst 7437 7446 7438 7546 7547
subst 7437 7438 7431 7443 7548
* 1312 7421
* 1314 7423
= 7551 6175
= 7423 1
* 7177 5
* 1312 17
= 7555 1
+ 5109 69
+ 4157 359
= 7558 1
+ 5 69
+ 17 359
= 7561 25
refl 7560
law 7563
subst 7562 69 5300 6861 7564
= 7558 6985
refl 7557
law 7567
subst 7566 5109 5 6074 7568
subst 7559 7560 7434 7565 7569
= 6156 6159
spec 4811 17 4812
spec 7571 5 7572
subst 7556 7557 7434 7570 7573
= 7423 6592
= 294 1
spec 2220 51 2221
= 1 1342
= 1342 1
= 1348 193
add0 17
law 7581
refl 7196
law 7583
subst 7580 7195 17 7582 7584
addS 17 0
law 7586
subst 7579 7196 168 7585 7587
refl 1624
law 7589
subst 7578 1624 168 7588 7590
subst 7576 1624 7177 7577 7591
refl 7421
law 7593
subst 7575 168 7177 7592 7594
subst 7553 7554 7434 7574 7595
refl 7550
law 7597
subst 7552 7421 7434 7596 7598
* 1 7423
= 7424 7600
subst 7601 294 1312 1363 7427
subst 7433 7550 7435 7599 7602
subst 7433 7435 7431 7549 7603
subst 7432 7422 7431 7604 7427
+ 5 5276
* 7177 7606
+ 17 5301
* 1312 7608
= 7609 1
+ 5300 6960
+ 7606 7611
+ 5278 7059
+ 7608 7613
= 7614 1
+ 5276 7611
+ 5 7616
+ 5301 7613
+ 17 7618
= 7619 25
= 7618 1
+ 5300 7455
+ 5301 7059
+ 5278 7623
= 7624 6652
refl 7622
law 7626
subst 7625 7455 7429 7459 7627
+ 5301 6652
+ 5278 6624
= 7629 7630
+ 5416 8
+ 5416 1
+ 5 7633
= 7632 7634
all 7635
spec 34 5276 867
spec 7636 5300 7637
spec 7631 6960 7638
subst 7621 7622 7430 7628 7639
refl 7617
law 7641
subst 7620 7616 7430 7640 7642
+ 7608 1
+ 17 6624
= 7644 7645
spec 4549 5276 4550
spec 7646 7611 7647
subst 7615 7617 7431 7643 7648
* 51 7606
* 17 7606
+ 7650 7651
* 51 7608
* 112 7608
+ 7653 7654
= 7655 1
+ 7606 7651
+ 7608 7654
= 7658 7644
= 7654 1
+ 69 7095
* 112 5301
+ 359 7662
= 7663 1
+ 5300 7095
+ 5278 7662
= 7666 6652
= 7662 1
* 5300 112
spec 6726 112 6727
* 359 127
= 7671 5139
refl 7105
law 7673
subst 7672 69 5300 6861 7674
= 1 7671
spec 7003 112 7004
subst 7676 7105 7095 7677 7674
subst 7668 7105 7669 7675 7678
subst 7668 7669 6960 7670 7679
refl 7665
law 7681
subst 7667 7095 6960 7680 7682
+ 1 7662
= 7663 7684
refl 7661
law 7686
subst 7685 69 5300 6861 7687
subst 7664 7665 7611 7683 7688
* 112 25
+ 359 252
= 7690 7691
spec 5503 5 5504
spec 7692 5276 7693
subst 7660 7661 7611 7689 7694
refl 7657
law 7696
subst 7659 7651 7611 7695 7697
+ 1 7654
= 7655 7699
= 7653 1
+ 5109 6763
* 51 5301
+ 4157 7703
= 7704 1
+ 5 6763
+ 17 7703
= 7707 25
spec 56 5276 867
refl 7706
law 7710
subst 7708 6763 5276 7709 7711
+ 1 7703
= 7704 7713
refl 7702
law 7715
subst 7714 5109 5 6074 7716
subst 7705 7706 7606 7712 7717
spec 6081 5276 6087
subst 7701 7702 7606 7718 7719
refl 7652
law 7721
subst 7700 7650 7606 7720 7722
subst 7656 7657 7612 7698 7723
spec 7571 7606 7572
subst 7610 7652 7612 7724 7725
subst 7610 7612 7431 7649 7726
* 7177 7274
* 1312 7265
= 7729 6156
= 7265 1
* 1312 5
* 1314 17
= 7733 1
+ 5109 148
+ 4157 146
= 7736 1
+ 5 148
+ 17 146
= 7739 25
refl 7738
law 7741
subst 7740 148 5276 6014 7742
+ 1 146
= 7736 7744
refl 7735
law 7746
subst 7745 5109 5 6074 7747
subst 7737 7738 7606 7743 7748
spec 6177 5 6178
subst 7734 7735 7606 7749 7750
= 7265 6592
refl 7274
law 7753
subst 7752 294 1312 1363 7754
subst 7731 7732 7606 7751 7755
refl 7728
law 7757
subst 7730 7274 7606 7756 7758
* 1 7265
= 7418 7760
refl 7412
law 7762
subst 7761 168 7177 7592 7763
subst 7420 7728 7607 7759 7764
subst 7420 7607 7431 7727 7765
subst 7420 7431 7422 7605 7766
subst 7420 7422 2289 7428 7767
subst 7419 7412 2289 7768 7763
* 2783 1
= 7770 7292
= 1 7415
= 7415 1
* 519 294
* 7774 2289
* 526 565
* 7776 2783
* 1 2783
= 7777 7778
* 526 1
= 7780 7349
spec 66 519 867
spec 7781 294 7782
refl 7775
law 7784
subst 7779 7774 2289 7783 7785
= 1 7777
* 7776 1
* 526 575
= 7788 7789
* 694 5
* 7791 1
* 694 59
= 7792 7793
all 7794
spec 86 519 867
spec 7795 294 7796
spec 7790 2289 7797
subst 7787 7775 7413 7798 7785
subst 7773 7775 7232 7786 7799
refl 7413
law 7801
subst 7772 7413 7232 7800 7802
refl 7233
law 7804
subst 7771 7232 7413 7803 7805
subst 7417 2289 7412 7769 7806
* 7265 1
* 2673 7808
* 7418 7780
= 7809 7810
* 4260 59
* 694 1
* 572 7813
= 7812 7814
all 7815
* 3421 59
* 1849 70
= 7817 7818
all 7819
all 7820
spec 365 168 867
spec 7821 519 7822
spec 7816 7274 7823
spec 7811 7275 7824
subst 7411 7414 7233 7807 7825
refl 7296
law 7827
subst 7410 7296 7233 7826 7828
refl 7290
law 7830
subst 7409 7233 7296 7829 7831
subst 7295 7298 7281 7407 7832
+ 7287 1
= 7288 7834
refl 7286
law 7836
subst 7835 7231 7234 867 7837
subst 7289 7290 7281 7833 7838
+ 7267 1
* 2784 7840
+ 7287 7385
= 7841 7842
* 7255 8
+ 7256 7391
= 7844 7845
all 7846
spec 74 2290 867
spec 7847 7276 7848
spec 7843 1 7849
subst 7284 7286 7281 7839 7850
mp 7282 7283 7851
intro 7852
mp 7273 7278 7853
intro 7854
mp 7264 867 7855
intro 7856
gen 7857
mp 7237 7253 7858
intro 7859
dne 7860
mp 7230 867 7861
intro 7862
gen 7863
mp 7163 7221 7864
intro 7865
dne 7866
mp 7160 867 7867
intro 7868
gen 7869
mp 218 867 7870
intro 7871
dne 7872
intro 7873
intro 7874
intro 7875
intro 7876
gen 7877
gen 7878
gen 7879
gen 7880
mp 408 7150 7881
intro 7882
* 5271 69
= 7884 1
* 112 83
* 112 69
* 127 7887
= 7888 1
* 112 5605
* 146 148
= 1 7891
spec 7490 70 7491
refl 361
law 7894
subst 7892 361 7890 7893 7895
= 7888 5147
= 7887 1
* 17 148
= 1 7899
= 7899 1
= 7899 70
refl 5605
law 7903
subst 7902 70 6592 6712 7904
subst 7901 7093 6956 7114 7905
subst 7900 5605 6956 7906 7904
* 17 64
= 7460 1
* 1 69
= 7469 59
refl 7910
law 7912
subst 7911 69 5300 6861 7913
* 6592 5
spec 6704 5 6705
* 70 5
= 7481 6592
refl 7917
law 7919
subst 7918 70 6592 6712 7920
= 1 7481
spec 6687 5 6717
subst 7922 7917 7908 7923 7920
subst 7909 7917 7915 7921 7924
subst 7909 7915 7910 7916 7925
subst 7909 7910 6956 7914 7926
= 7887 252
refl 83
law 7929
subst 7928 59 64 6680 7930
subst 7898 7908 6956 7927 7931
subst 7898 6956 5605 7907 7932
refl 7886
law 7934
subst 7897 83 5605 7933 7935
subst 7889 7890 361 7896 7936
spec 5988 59 5991
subst 7885 7886 361 7937 7938
gen 7939
gen 7940
gen 7941
gen 7942
mp 366 7883 7943
intro 7944
spec 348 1 867
mp 243 7946 867
* 168 1
* 17 6589
s 7949
= 7948 7950
imp 7951 89
all 7952
imp 7953 89
s 59
* 6 7955
= 7956 352
spec 7952 7955 867
s 64
* 193 7959
* 1 1
* 1 7961
s 7962
= 7960 7963
subst 2955 5 193 867 2957
* 6 5
s 7966
* 725 7967
= 7968 1
+ 7961 7962
+ 7961 7970
+ 7961 7971
+ 1 7972
+ 1 7973
+ 1 7974
+ 51 7975
+ 51 7976
* 193 193
* 193 7978
s 7979
* 6 6
* 6 7981
s 7982
= 1 7983
= 7983 1
+ 7976 51
+ 350 351
+ 350 7987
+ 350 7988
+ 5 7989
+ 5 7990
+ 5 7991
+ 51 7992
+ 7993 51
= 7994 1
+ 7975 51
+ 51 7996
+ 7992 51
+ 51 7998
= 7999 230
= 7998 1
+ 51 7974
+ 1 8002
spec 1619 7974 1621
+ 7974 51
+ 1 8005
+ 7991 51
+ 5 8007
= 8008 8
= 8007 1
+ 51 7973
+ 1 8011
spec 1619 7973 1621
+ 7973 51
+ 1 8014
+ 7990 51
+ 5 8016
= 8017 8
= 8016 1
+ 51 7972
+ 1 8020
spec 1619 7972 1621
+ 7972 51
+ 1 8023
+ 7989 51
+ 5 8025
= 8026 8
= 8025 1
+ 51 7971
+ 7961 8029
+ 350 230
+ 350 1
+ 51 8032
= 8031 8033
+ 6589 8
+ 6589 1
+ 5 8036
= 8035 8037
all 8038
spec 34 7961 867
spec 8039 51 8040
spec 8034 7971 8041
+ 7971 51
+ 7961 8043
+ 7988 51
+ 350 8045
= 8046 8032
= 8045 1
+ 51 7970
+ 7961 8049
spec 8034 7970 8041
+ 7970 51
+ 7961 8052
+ 7987 51
+ 350 8054
= 8055 8032
= 8054 1
+ 51 7962
+ 7961 8058
spec 8034 7962 8041
+ 7962 51
+ 7961 8061
+ 351 51
+ 350 8063
= 8064 8032
+ 351 1
+ 1 351
= 8066 8067
spec 15 7962 867
spec 8068 51 8069
refl 8062
law 8071
subst 8065 8061 8058 8070 8072
+ 7987 1
+ 350 8066
= 8074 8075
+ 6589 5
+ 8077 1
= 8078 8035
all 8079
spec 23 7961 867
spec 8080 7962 8081
spec 8076 51 8082
subst 8057 8062 8059 8073 8083
subst 8057 8059 8049 8060 8084
refl 8053
law 8086
subst 8056 8052 8049 8085 8087
+ 7988 1
+ 350 8074
= 8089 8090
spec 8080 7970 8081
spec 8091 51 8092
subst 8048 8053 8050 8088 8093
subst 8048 8050 8029 8051 8094
refl 8044
law 8096
subst 8047 8043 8029 8095 8097
+ 7989 1
+ 350 8089
= 8099 8100
spec 8080 7971 8081
spec 8101 51 8102
subst 8028 8044 8030 8098 8103
subst 8028 8030 8020 8042 8104
refl 8024
law 8106
subst 8027 8023 8020 8105 8107
+ 7990 1
+ 5 8099
= 8109 8110
spec 22 7972 1635
spec 8111 51 8112
subst 8019 8024 8021 8108 8113
subst 8019 8021 8011 8022 8114
refl 8015
law 8116
subst 8018 8014 8011 8115 8117
+ 7991 1
+ 5 8109
= 8119 8120
spec 22 7973 1635
spec 8121 51 8122
subst 8010 8015 8012 8118 8123
subst 8010 8012 8002 8013 8124
refl 8006
law 8126
subst 8009 8005 8002 8125 8127
+ 7992 1
+ 5 8119
= 8129 8130
spec 22 7974 1635
spec 8131 51 8132
subst 8001 8006 8003 8128 8133
subst 8001 8003 7976 8004 8134
refl 7997
law 8136
subst 8000 7996 7976 8135 8137
+ 7993 1
+ 51 8129
= 8139 8140
spec 1335 7975 1336
spec 8141 51 8142
subst 7995 7997 7977 8138 8143
s 7976
= 1 7994
+ 7976 0
s 8147
+ 7993 0
s 8149
= 8150 193
add0 7976
law 8152
refl 8148
law 8154
subst 8151 8147 7976 8153 8155
addS 7976 0
law 8157
subst 7995 8148 8145 8156 8158
refl 7986
law 8160
subst 8146 7986 8145 8159 8161
= 7983 193
= 7982 1
+ 1 7961
+ 1 8165
+ 51 8166
* 230 8167
+ 5 350
+ 5 8169
+ 51 8170
* 1331 8171
= 8172 1
+ 1 7971
+ 8167 8174
+ 5 7988
+ 8171 8176
= 8177 1
+ 8166 8174
+ 51 8179
+ 8170 8176
+ 51 8181
= 8182 230
= 8181 1
+ 8165 8174
+ 1 8185
+ 8169 8176
+ 5 8187
= 8188 8
= 8187 1
+ 7961 8174
+ 1 8191
+ 350 8176
+ 5 8193
= 8194 8
+ 350 8
+ 5 8032
= 8196 8197
spec 8039 1 8040
spec 8198 7971 8199
refl 8192
law 8201
subst 8195 8191 7973 8200 8202
+ 8169 1
= 8204 8197
spec 22 7961 1635
spec 8205 8174 8206
subst 8190 8192 7974 8203 8207
refl 8186
law 8209
subst 8189 8185 7974 8208 8210
+ 8170 1
+ 5 8204
= 8212 8213
spec 22 8165 1635
spec 8214 8174 8215
subst 8184 8186 7975 8211 8216
refl 8180
law 8218
subst 8183 8179 7975 8217 8219
+ 8171 1
+ 51 8212
= 8221 8222
spec 1335 8166 1336
spec 8223 8174 8224
subst 8178 8180 7976 8220 8225
* 51 8167
* 1 8167
+ 8227 8228
* 51 8171
* 5 8171
+ 8230 8231
= 8232 1
+ 8167 8228
+ 8171 8231
= 8235 8221
= 8231 1
* 1 8166
+ 52 8238
* 5 8170
+ 4641 8240
= 8241 1
+ 1 8238
+ 5 8240
= 8244 8
= 8240 1
* 1 8165
+ 7961 8247
* 5 8169
+ 350 8249
= 8250 8032
* 5 8
+ 350 59
= 8252 8253
spec 73 1 4695
spec 8254 7961 8255
refl 8248
law 8257
subst 8251 8247 7970 8256 8258
spec 8254 8165 8255
subst 8246 8248 7971 8259 8260
refl 8243
law 8262
subst 8245 8238 7971 8261 8263
+ 1 8240
= 8241 8265
refl 8239
law 8267
subst 8266 52 1 4703 8268
subst 8242 8243 8174 8264 8269
spec 4710 8166 4711
subst 8237 8239 8174 8270 8271
refl 8234
law 8273
subst 8236 8228 8174 8272 8274
+ 1 8231
= 8232 8276
= 8230 1
* 51 8166
+ 6760 8279
* 51 8170
+ 6760 8281
= 8282 1
+ 51 8279
+ 51 8281
= 8285 230
= 8281 1
* 51 8165
+ 55 8288
* 51 8169
+ 5109 8290
= 8291 1
+ 1 8288
+ 5 8290
= 8294 8
= 8290 1
* 51 7961
+ 55 8297
* 51 350
+ 5109 8299
= 8300 1
+ 1 8297
+ 5 8299
= 8303 8
spec 56 7961 867
refl 8302
law 8306
subst 8304 8297 7961 8305 8307
+ 1 8299
= 8300 8309
refl 8298
law 8311
subst 8310 55 1 5206 8312
subst 8301 8302 8165 8308 8313
spec 6085 1 6086
spec 6084 7961 8315
subst 8296 8298 8165 8314 8316
refl 8293
law 8318
subst 8295 8288 8165 8317 8319
+ 1 8290
= 8291 8321
refl 8289
law 8323
subst 8322 55 1 5206 8324
subst 8292 8293 8166 8320 8325
spec 6084 8165 8315
subst 8287 8289 8166 8326 8327
refl 8284
law 8329
subst 8286 8279 8166 8328 8330
+ 1 8281
= 8282 8332
refl 8280
law 8334
subst 8333 6760 51 6775 8335
subst 8283 8284 8167 8331 8336
spec 6782 8166 6783
subst 8278 8280 8167 8337 8338
refl 8229
law 8340
subst 8277 8227 8167 8339 8341
subst 8233 8234 8175 8275 8342
spec 4811 1 4812
spec 4810 8167 8344
subst 8173 8229 8175 8343 8345
subst 8173 8175 7976 8226 8346
* 230 7978
* 1331 7981
= 8349 4808
= 7981 1
* 230 230
* 1331 1331
= 8353 1
+ 230 8165
spec 1334 8165 1370
* 1 230
+ 6780 8357
* 51 1331
* 5 1331
+ 8359 8360
= 8361 1
+ 230 8357
+ 1331 8360
= 8364 1332
= 8360 1
+ 52 7961
+ 4641 350
+ 1 350
= 8368 8369
refl 8367
law 8371
subst 8370 52 1 4703 8372
spec 4710 1 4711
subst 8366 8367 8165 8373 8374
refl 8363
law 8376
subst 8365 8357 8165 8375 8377
+ 1 8360
= 8361 8379
= 8359 1
+ 6760 5109
= 8382 1
+ 51 55
+ 51 5109
= 8385 230
refl 8384
law 8387
subst 8386 55 1 5206 8388
+ 1 5109
= 8382 8390
refl 6781
law 8392
subst 8391 6760 51 6775 8393
subst 8383 8384 230 8389 8394
spec 6782 1 6783
subst 8381 6781 230 8395 8396
refl 8358
law 8398
subst 8380 6780 230 8397 8399
subst 8362 8363 8355 8378 8400
spec 4810 230 8344
subst 8354 8358 8355 8401 8402
subst 8354 8355 8167 8356 8403
* 230 193
* 1331 6
= 8406 4808
refl 8405
law 8408
subst 8407 193 230 1396 8409
* 1 6
= 7981 8411
refl 7978
law 8413
subst 8412 193 230 1396 8414
subst 8351 8405 8352 8410 8415
subst 8351 8352 8167 8404 8416
refl 8348
law 8418
subst 8350 7978 8167 8417 8419
* 1 7981
= 7982 8421
refl 7979
law 8423
subst 8422 193 230 1396 8424
subst 8164 8348 8168 8420 8425
subst 8164 8168 7976 8347 8426
refl 7980
law 8428
subst 8163 7979 7976 8427 8429
subst 7985 8145 7986 8162 8430
subst 7985 7986 7977 8144 8431
subst 7984 7980 7977 8432 8429
+ 51 230
+ 51 8165
* 8434 8435
+ 51 1331
+ 51 8169
* 8437 8438
= 8439 1
+ 1 8174
+ 51 8441
+ 8435 8442
+ 5 8176
+ 51 8444
+ 8438 8445
= 8446 1
+ 8165 8442
+ 51 8448
+ 8169 8445
+ 51 8450
= 8451 230
= 8450 1
+ 7961 8442
+ 1 8454
+ 350 8445
+ 5 8456
= 8457 8
= 8456 1
+ 7961 8441
+ 51 8460
+ 350 8444
+ 51 8462
= 8463 230
= 8462 1
spec 8198 8174 8199
subst 8465 8192 7974 8203 8466
refl 8461
law 8468
subst 8464 8460 7974 8467 8469
spec 8034 8441 8041
subst 8459 8461 8002 8470 8471
refl 8455
law 8473
subst 8458 8454 8002 8472 8474
spec 8205 8442 8206
subst 8453 8455 8003 8475 8476
subst 8453 8003 7976 8004 8477
refl 8449
law 8479
subst 8452 8448 7976 8478 8480
+ 8438 1
+ 51 8204
= 8482 8483
spec 1335 8165 1336
spec 8484 8442 8485
subst 8447 8449 7977 8481 8486
* 51 8435
* 230 8435
+ 8488 8489
* 51 8438
* 1331 8438
+ 8491 8492
= 8493 1
+ 8435 8489
+ 8438 8492
= 8496 8482
= 8492 1
+ 1 7970
+ 8435 8499
+ 5 7987
+ 8438 8501
= 8502 1
+ 8165 8499
+ 51 8504
+ 8169 8501
+ 51 8506
= 8507 230
= 8506 1
+ 7961 8499
+ 1 8510
+ 350 8501
+ 5 8512
= 8513 8
spec 8198 7970 8199
refl 8511
law 8516
subst 8514 8510 8174 8515 8517
spec 8205 8499 8206
subst 8509 8511 8441 8518 8519
refl 8505
law 8521
subst 8508 8504 8441 8520 8522
spec 8484 8499 8485
subst 8503 8505 8442 8523 8524
* 1 8435
+ 8488 8526
* 5 8438
+ 8491 8528
= 8529 1
+ 8435 8526
+ 8438 8528
= 8532 8482
= 8528 1
+ 52 8247
+ 4641 8249
= 8536 1
+ 1 8247
+ 5 8249
= 8539 8
refl 8538
law 8541
subst 8540 8247 7970 8256 8542
+ 1 8249
= 8536 8544
refl 8535
law 8546
subst 8545 52 1 4703 8547
subst 8537 8538 8499 8543 8548
spec 4710 8165 4711
subst 8534 8535 8499 8549 8550
refl 8531
law 8552
subst 8533 8526 8499 8551 8553
+ 1 8528
= 8529 8555
= 8491 1
+ 6760 8288
+ 6760 8290
= 8559 1
+ 51 8288
+ 51 8290
= 8562 230
refl 8561
law 8564
subst 8563 8288 8165 8317 8565
= 8559 8321
refl 8558
law 8568
subst 8567 6760 51 6775 8569
subst 8560 8561 8435 8566 8570
spec 6782 8165 6783
subst 8557 8558 8435 8571 8572
refl 8527
law 8574
subst 8556 8488 8435 8573 8575
subst 8530 8531 8500 8554 8576
spec 4810 8435 8344
subst 8498 8527 8500 8577 8578
subst 8498 8500 8442 8525 8579
refl 8495
law 8581
subst 8497 8489 8442 8580 8582
+ 1 8492
= 8493 8584
refl 8490
law 8586
subst 8585 8488 8435 8573 8587
subst 8494 8495 8443 8583 8588
* 8437 1
+ 55 4808
= 8590 8591
spec 4811 230 4812
spec 8592 8435 8593
subst 8440 8490 8443 8589 8594
subst 8440 8443 7977 8487 8595
* 193 1
s 8597
* 8434 8598
* 8437 7967
= 8600 8590
= 7967 1
+ 8165 51
+ 8169 51
= 8604 1
+ 51 7961
+ 1 8606
spec 1619 7961 1621
+ 7961 51
+ 1 8609
+ 350 51
+ 5 8611
= 8612 8
= 8032 8369
spec 15 7961 867
spec 8614 51 8615
refl 8610
law 8617
subst 8613 8609 8606 8616 8618
spec 8205 51 8206
subst 8605 8610 8607 8619 8620
subst 8605 8607 8435 8608 8621
s 8165
= 1 8604
+ 8165 0
s 8625
+ 8169 0
s 8627
= 8628 193
add0 8165
law 8630
refl 8626
law 8632
subst 8629 8625 8165 8631 8633
addS 8165 0
law 8635
subst 8605 8626 8623 8634 8636
refl 8603
law 8638
subst 8624 8603 8623 8637 8639
= 7967 193
= 7966 1
* 230 1
* 1331 5
= 8644 1
+ 55 7961
+ 5109 350
= 8647 8369
refl 8646
law 8649
subst 8648 55 1 5206 8650
spec 4810 1 8344
subst 8645 8646 8165 8651 8652
= 7966 64
refl 8597
law 8655
subst 8654 193 230 1396 8656
subst 8642 8643 8165 8653 8657
refl 8598
law 8659
subst 8641 8597 8165 8658 8660
subst 8602 8623 8603 8640 8661
subst 8602 8603 8435 8622 8662
refl 8599
law 8664
subst 8601 8598 8435 8663 8665
* 1 7967
= 7968 8667
s 193
= 725 1
+ 230 51
+ 1331 51
= 8672 1
+ 51 1374
+ 51 1377
= 8675 230
refl 8674
law 8677
subst 8676 1374 230 1376 8678
spec 1334 51 1370
subst 8673 8674 8434 8679 8680
s 230
= 1 8672
+ 230 0
s 8684
+ 1331 0
s 8686
= 8687 193
add0 230
law 8689
refl 8685
law 8691
subst 8688 8684 230 8690 8692
addS 230 0
law 8694
subst 8673 8685 8682 8693 8695
refl 8671
law 8697
subst 8683 8671 8682 8696 8698
= 725 193
refl 8669
law 8701
subst 8700 193 230 1396 8702
subst 8670 8682 8671 8699 8703
subst 8670 8671 8434 8681 8704
* 8669 8598
refl 8706
law 8707
subst 8668 8669 8434 8705 8708
subst 7969 8599 8436 8666 8709
subst 7969 8436 7977 8596 8710
subst 7969 7977 7980 8433 8711
subst 7964 193 5 7965 8712
mp 7957 7958 8713
intro 8714
mp 7954 867 8715
intro 8716
gen 8717
mp 196 7947 8718
intro 8719
dne 8720
intro 8721
gen 8722
mp 358 7945 8723
intro 8724
spec 198 1 867
= 0 1
imp 8727 89
imp 243 8728
spec 189 0 867
spec 8729 1 8730
mp 243 8731 867
subst 1046 1 0 867 3548
mp 8727 8732 8733
intro 8734
mp 192 8726 8735
intro 8736
gen 8737
mp 349 8725 8738
intro 8739
imp 327 89
all 8741
= 3215 17
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 620 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
* 193 5
spec 311 8753 867
spec 8752 17 8754
imp 628 89
all 8756
imp 8757 89
spec 8756 1 867
imp 3222 628
* 388 1
+ 8761 5
= 8762 519
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
imp 2066 8767
imp 8768 89
imp 8769 2488
all 8770
= 320 526
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 318 8776
imp 8777 89
= 526 329
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 318 8783
imp 8784 89
imp 8778 8785
all 8786
all 8787
spec 340 112 867
spec 8788 17 8789
spec 8771 5 8790
spec 8760 1 8791
mp 327 8792 867
mp 336 8759 8793
intro 8794
mp 8758 867 8795
intro 8796
gen 8797
mp 8742 8755 8798
intro 8799
dne 8800
gen 8801
gen 8802
gen 8803
mp 347 8740 8804
intro 8805
mp 326 867 3361
intro 8807
dne 8808
mp 318 867 8809
mp 324 867 867
intro 8811
intro 8812
mp 326 867 8813
intro 8814
dne 8815
spec 471 1 867
= 1 3374
subst 8818 320 127 867 3385
subst 1571 320 329 3386 8819
mp 330 8817 8820
intro 8821
mp 473 867 8822
intro 8823
gen 8824
mp 323 8816 8825
intro 8826
dne 8827
mp 333 8810 8828
intro 8829
intro 8830
gen 8831
gen 8832
gen 8833
gen 8834
mp 341 8806 8835
intro 8836
= 300 168
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 298 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 310 8847
all 8848
+ 7948 5
= 8850 0
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 917 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
ind 310
+ 58 0
= 8862 0
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 234 8867
imp 8868 89
spec 8858 0 867
mp 234 867 7165
* 193 0
+ 8872 0
= 8873 0
spec 8864 0 867
* 6 0
+ 8876 0
= 8877 1
mul0 193
law 8879
add0 8872
law 8881
subst 8878 8872 0 8880 8882
mp 8874 8875 8883
intro 8884
mp 8866 8871 8885
intro 8886
mp 8869 8870 8887
intro 8888
mp 8860 8861 8889
+ 575 5
= 8891 294
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 6254 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
mp 304 867 867
intro 8902
intro 8903
mp 306 867 8904
intro 8905
dne 8906
+ 3425 5
= 8908 565
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 6345 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
= 6 294
imp 8919 89
= 1774 565
imp 8921 89
all 8922
imp 8923 89
+ 575 168
= 8925 294
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8924 8930
imp 8931 89
spec 8916 6 867
imp 7192 89
s 294
+ 8935 1
= 8936 5
imp 8937 89
all 8938
imp 8939 89
imp 8934 8940
imp 744 8941
spec 210 6 867
spec 8942 294 8943
mp 2460 8944 867
mp 8920 8945 867
mp 8924 867 8946
+ 299 6
= 8948 168
spec 8927 1 867
+ 572 168
= 8951 1
s 300
s 3408
= 8954 193
refl 8953
law 8956
subst 8955 300 17 867 8957
addS 299 5
law 8959
subst 8952 8953 168 8958 8960
mp 8949 8950 8961
intro 8962
mp 8929 8947 8963
intro 8964
mp 8932 8933 8965
intro 8966
mp 8918 867 8967
intro 8968
+ 575 0
= 8970 294
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
imp 4146 8975
imp 8976 89
spec 8916 0 867
spec 234 112 867
mp 4146 867 8979
* 294 193
+ 8981 0
= 8982 168
spec 8972 193 867
+ 3850 0
= 8985 1
+ 299 294
= 3694 1
+ 64 1
+ 64 168
= 8989 8990
= 1 565
= 1 168
refl 6
law 8994
subst 8993 6 294 867 8995
refl 294
law 8997
subst 8992 294 6 8996 8998
+ 58 6
refl 9000
law 9001
subst 8991 6 294 8999 9002
subst 8988 8948 168 8961 9003
mulS 294 1
law 9005
add0 8981
law 9007
subst 8986 8981 8987 9006 9008
subst 8986 8987 168 9004 9009
mp 8983 8984 9010
intro 9011
mp 8974 8980 9012
intro 9013
mp 8977 8978 9014
intro 9015
mp 8918 867 9016
intro 9017
mp 8920 8969 9018
intro 9019
dne 9020
mp 8918 867 9021
intro 9022
gen 9023
mp 303 8907 9024
intro 9025
dne 9026
intro 9027
mp 306 867 3583
intro 9029
dne 9030
mp 298 9028 9031
mp 8901 867 9032
intro 9033
gen 9034
mp 309 867 9035
intro 9036
dne 9037
intro 9038
gen 9039
mp 8849 8890 9040
gen 9041
mp 312 8837 9042
intro 9043
= 8 294
imp 9045 89
all 9046
imp 9047 89
imp 9048 279
imp 243 9049
all 9050
imp 9051 283
imp 9052 89
imp 9053 89
imp 243 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 291 9059
all 9060
= 8 0
imp 9062 89
all 9063
imp 9064 89
imp 9065 279
imp 243 9066
all 9067
imp 9068 200
imp 9069 89
imp 9070 89
imp 243 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
ind 291
= 59 168
imp 9078 89
all 9079
imp 9080 89
imp 9065 9081
imp 243 9082
all 9083
imp 102 89
imp 9084 9085
imp 9086 89
imp 9087 89
imp 234 9088
imp 9089 89
spec 9074 193 867
= 230 0
imp 9092 89
all 9093
imp 9094 89
spec 181 0 867
imp 108 243
imp 239 9097
all 9098
spec 125 51 867
spec 9099 1 9100
spec 9098 0 9101
mp 243 9102 867
mp 9065 9103 867
mp 9095 9096 9104
intro 9105
dne 9106
intro 9107
intro 9108
gen 9109
mp 9084 867 9110
mp 102 9111 3197
intro 9112
mp 9087 8871 9113
intro 9114
mp 9090 9091 9115
intro 9116
mp 9076 9077 9117
= 8 565
imp 9119 89
all 9120
imp 9121 89
imp 9122 279
imp 243 9123
all 9124
imp 639 89
imp 9125 9126
imp 9127 89
imp 9128 89
imp 243 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
* 5 168
= 230 9135
imp 9136 89
all 9137
imp 9138 89
* 17 294
= 59 9140
imp 9141 89
all 9142
imp 9143 89
imp 9048 9144
imp 243 9145
all 9146
= 113 9135
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9147 9152
imp 9153 89
imp 9154 89
imp 9139 9155
imp 9156 89
spec 9132 8411 867
= 230 168
imp 9159 89
all 9160
imp 9161 89
spec 250 1 867
spec 249 6 9163
mp 243 9164 867
spec 234 5 867
mp 9162 9165 9166
mp 9139 867 9167
imp 8993 89
= 70 112
imp 9170 89
all 9171
imp 9172 89
= 70 148
imp 9174 89
all 9175
imp 9176 89
imp 9173 9177
spec 263 1 867
spec 262 5 9179
spec 9178 168 9180
imp 374 423
imp 243 9182
spec 9183 1 867
mp 243 9184 867
spec 227 17 1055
spec 209 168 1053
mp 9048 9187 867
mp 9169 9188 867
mp 298 9186 9189
mp 275 9185 9190
mp 279 9181 9191
mp 9144 867 9192
intro 9193
= 64 9135
spec 9142 5 867
= 6592 9140
subst 1046 1 168 867 3548
* 1 294
= 299 9199
spec 66 168 867
spec 9200 5 9201
subst 9197 168 1 9198 9202
mp 9195 9196 9203
intro 9204
mp 9144 867 9205
intro 9206
mp 9169 9194 9207
intro 9208
dne 9209
intro 9210
intro 9211
gen 9212
mp 9147 867 9213
= 8 9135
imp 9215 89
all 9216
imp 9217 89
spec 2213 1 2214
spec 1715 8411 9219
mp 121 9220 867
spec 270 1 867
spec 269 6 9222
mp 9162 9223 9166
mp 9218 9221 9224
mp 9151 9214 9225
intro 9226
mp 9154 9168 9227
intro 9228
mp 9157 9158 9229
intro 9230
intro 9231
mp 121 867 867
intro 9233
intro 9234
mp 284 867 9235
intro 9236
dne 9237
mp 121 9232 9238
intro 9239
mp 282 867 867
intro 9241
intro 9242
mp 284 867 9243
intro 9244
dne 9245
mp 282 9240 9246
intro 9247
mp 285 867 867
intro 9249
intro 9250
mp 287 867 9251
intro 9252
dne 9253
mp 285 9248 9254
intro 9255
mp 287 867 2417
intro 9257
dne 9258
mp 243 9256 9259
intro 9260
mp 288 9261 867
mp 9134 867 9262
intro 9263
gen 9264
mp 290 867 9265
intro 9266
dne 9267
intro 9268
gen 9269
mp 9061 9118 9270
gen 9271
mp 293 9044 9272
intro 9273
+ 4644 1
= 9275 69
imp 9276 89
all 9277
imp 9278 89
= 25 4644
imp 9280 89
all 9281
imp 9282 89
= 113 5489
imp 9284 89
all 9285
imp 9286 89
+ 5489 1
= 9288 5
imp 9289 89
all 9290
imp 9291 89
imp 9292 121
imp 9287 9293
spec 1716 4641 1717
spec 9294 59 9295
= 5 4641
imp 1730 121
spec 110 5 867
spec 9298 4641 9299
= 1 4644
refl 4641
law 9302
subst 9301 4641 5 4667 9303
mp 9297 9300 9304
mp 9283 9296 9305
= 9288 148
imp 9307 89
all 9308
imp 9309 89
imp 243 9310
imp 6276 9311
= 147 5500
imp 9313 89
all 9314
imp 9315 89
imp 108 9316
imp 4138 9317
all 9318
= 1524 112
imp 9320 89
all 9321
imp 9322 89
* 375 17
+ 9324 1
= 9325 148
imp 9326 89
all 9327
imp 9328 89
imp 108 9329
imp 9323 9330
all 9331
all 9332
spec 157 5 867
spec 9333 5 9334
spec 9319 51 9335
spec 9312 1 9336
mp 2452 9337 2454
mp 243 9338 867
mp 9279 9306 9339
intro 9340
gen 9341
gen 9342
mp 271 9274 9343
intro 9344
= 5147 359
imp 9346 89
all 9347
imp 9348 89
* 112 64
= 9350 69
spec 9347 64 867
* 127 5300
= 9353 1
* 252 5
* 5500 17
= 9356 6592
refl 9355
law 9358
subst 9357 252 17 867 9359
= 1 9356
spec 5989 1 5990
spec 5535 5 9362
subst 9361 9355 9350 9363 9359
subst 9354 9355 69 9360 9364
mp 9351 9352 9365
intro 9366
mp 9349 867 9367
intro 9368
gen 9369
mp 255 867 9370
intro 9371
dne 9372
intro 9373
gen 9374
gen 9375
gen 9376
mp 264 9345 9377
intro 9378
+ 6760 1
= 9380 69
imp 9381 89
all 9382
imp 9383 89
= 230 6760
imp 9385 89
all 9386
imp 9387 89
= 9380 5
imp 9389 89
all 9390
imp 9391 89
imp 9392 243
imp 9388 9393
spec 9099 6760 9100
spec 9394 59 9395
= 51 6760
= 51 1
imp 9398 243
spec 110 51 867
spec 9399 6760 9400
= 1 6760
refl 6760
law 9403
subst 9402 6760 51 6775 9404
mp 9397 9401 9405
mp 9388 9396 9406
= 9380 148
imp 9408 89
all 9409
imp 9410 89
imp 243 9411
imp 500 9412
= 4158 5500
imp 9414 89
all 9415
imp 9416 89
imp 108 9417
imp 370 9418
all 9419
spec 4173 5 4174
spec 9420 51 9421
spec 9413 1 9422
mp 239 9423 867
mp 243 9424 867
mp 9384 9407 9425
intro 9426
intro 9427
gen 9428
gen 9429
mp 251 9379 9430
intro 9431
mp 235 9432 1770
intro 9433
+ 1624 1
= 9435 1377
imp 9436 89
all 9437
imp 9438 89
= 5368 18
imp 9440 89
all 9441
imp 9442 89
imp 9443 1713
all 9444
spec 166 5 867
spec 9445 1 9446
spec 164 51 9447
= 169 1377
imp 9449 89
all 9450
imp 9451 89
= 9435 168
imp 9453 89
all 9454
imp 9455 89
+ 1342 1
= 9457 294
imp 9458 89
all 9459
imp 9460 89
= 9457 5
imp 9462 89
all 9463
imp 9464 89
imp 744 9465
imp 9461 9466
+ 1344 1
= 9468 17
imp 9469 89
all 9470
imp 9471 89
= 9468 5
imp 9473 89
all 9474
imp 9475 89
imp 108 9476
imp 9472 9477
all 9478
spec 125 1377 867
spec 9479 6 9480
spec 9467 1374 9481
= 1377 6
imp 7194 9465
spec 110 1377 867
spec 9484 6 9485
subst 8993 6 1331 7209 8995
subst 7194 1331 6 9487 1629
mp 9483 9486 9488
mp 9456 9482 9489
= 7 1377
imp 9491 89
all 9492
imp 9493 89
= 669 168
imp 9495 89
all 9496
imp 9497 89
imp 9498 745
spec 2518 193 2519
spec 9499 1374 9500
mp 173 9501 867
= 193 1374
imp 1373 186
spec 110 193 867
spec 9504 1374 9505
subst 1378 1374 230 1376 1394
subst 1373 230 1374 9507 1396
mp 9503 9506 9508
mp 9494 9502 9509
mp 9452 9490 9510
mp 9439 9448 9511
intro 9512
gen 9513
gen 9514
mp 229 9434 9515
intro 9516
mp 186 867 3941
intro 9518
dne 9519
intro 9520
gen 9521
gen 9522
mp 226 9517 9523
intro 9524
imp 283 275
spec 206 5 867
spec 9526 1 9527
mp 200 9528 867
mp 204 1054 9529
spec 9298 1 9299
subst 1046 1 5 867 3548
mp 104 9531 9532
mp 108 867 9533
intro 9534
mp 1047 9530 9535
intro 9536
gen 9537
gen 9538
mp 222 9525 9539
intro 9540
spec 2518 1 2519
spec 981 5 9542
mp 186 9543 1737
mp 204 9544 867
mp 2504 2505 9545
intro 9546
dne 9547
intro 9548
intro 9549
gen 9550
gen 9551
mp 215 9541 9552
intro 9553
mp 192 8726 867
spec 760 1 867
= 1 133
refl 135
law 9558
subst 9557 135 17 867 9559
subst 4460 17 135 9560 4467
= 1257 128
+ 112 193
+ 127 6
= 1 9564
= 9564 1
+ 112 230
+ 127 1331
= 9568 1
+ 127 230
= 9570 1329
spec 5051 51 5052
spec 9571 1 9572
subst 9569 1317 1309 1327 9573
= 9564 128
refl 9563
law 9576
subst 9575 193 230 1396 9577
subst 9566 9567 1309 9574 9578
subst 9565 9563 1309 9579 9577
subst 1311 1309 9563 9580 1367
subst 9562 193 5 7965 9581
subst 1311 135 17 9561 9582
mp 737 9556 9583
intro 9584
mp 762 867 9585
intro 9586
gen 9587
mp 196 9555 9588
intro 9589
dne 9590
mp 740 867 9591
intro 9592
= 112 1
= 112 113
= 1 1347
refl 7195
law 9597
subst 9596 7195 17 7582 9598
subst 9595 0 1 8733 9599
subst 9594 25 5 867 9600
mp 37 867 9601
intro 9602
dne 9603
mp 740 867 9604
intro 9605
mp 192 9593 9606
intro 9607
dne 9608
mp 740 867 9609
intro 9610
gen 9611
mp 107 867 9612
intro 9613
dne 9614
intro 9615
intro 9616
gen 9617
gen 9618
mp 211 9554 9619
intro 9620
= 8 168
imp 9622 89
all 9623
imp 9624 89
imp 223 9625
all 9626
imp 206 9627
all 9628
imp 97 89
imp 9630 9065
all 9631
ind 206
mp 97 867 987
intro 9634
dne 9635
intro 9636
gen 9637
mp 9632 9633 9638
= 25 294
imp 9640 89
all 9641
imp 9642 89
spec 175 1 867
spec 174 17 9644
imp 9126 374
spec 9646 1 867
= 566 6
imp 9648 89
all 9649
imp 9650 89
imp 639 9651
spec 175 17 867
spec 9652 1 9653
mp 121 9654 867
subst 1686 193 5 7965 9655
mp 740 867 9656
intro 9657
mp 283 9647 9658
mp 275 9645 9659
subst 9122 193 5 7965 9660
mp 9643 867 9661
intro 9662
gen 9663
mp 196 9555 9664
intro 9665
dne 9666
mp 9625 867 9667
intro 9668
spec 97 6 867
subst 9048 0 1 8733 9670
mp 9625 867 9671
intro 9672
mp 192 9669 9673
intro 9674
dne 9675
intro 9676
gen 9677
intro 9678
gen 9679
mp 9629 9639 9680
mp 207 9621 9681
intro 9682
= 193 0
imp 9684 89
= 6 193
imp 9686 89
all 9687
imp 9688 89
imp 9685 9689
imp 198 9690
all 9691
= 0 0
imp 9693 89
= 0 193
imp 9695 89
all 9696
imp 9697 89
imp 9694 9698
ind 198
refl 0
law 9701
mp 9693 867 9702
intro 9703
dne 9704
intro 9705
mp 9699 9700 9706
= 193 193
spec 9687 1 867
refl 193
law 9710
mp 9708 9709 9711
intro 9712
intro 9713
intro 9714
gen 9715
mp 9692 9707 9716
mp 199 9683 9717
intro 9718
mp 186 9543 867
spec 110 1 867
spec 109 5 9721
subst 2955 5 1 867 2957
mp 1046 9722 9723
mp 204 9720 9724
mp 2504 2505 9725
intro 9726
intro 9727
gen 9728
gen 9729
mp 190 9719 9730
intro 9731
nz 1
law 9733
+ 5 193
= 9735 1382
+ 1 6
= 9737 1380
= 6 0
imp 9738 9739
+ 1 168
= 9741 13
= 168 5
imp 9742 9743
all 9744
spec 46 193 867
spec 9745 0 9746
spec 9740 5 9747
+ 17 6
= 9749 1
= 1 7195
refl 1382
law 9752
subst 9751 1382 5 7199 9753
subst 7176 5 1382 9754 867
+ 17 1331
= 9756 1
+ 17 230
= 9758 7186
spec 4894 51 4895
spec 9759 1 9760
subst 9757 1333 1609 7184 9761
= 9749 25
refl 9735
law 9764
subst 9763 193 230 1396 9765
subst 9750 1618 1609 9762 9766
subst 9750 1609 7 7214 9767
subst 9750 7 1382 9755 9768
mp 9736 9748 9769
mp 9684 9734 9770
mp 89 867 9771
intro 9772
gen 9773
mp 179 867 9774
intro 9775
dne 9776
intro 9777
gen 9778
mp 182 9732 9779
intro 9780
spec 9496 1 867
= 1246 193
= 1 135
refl 25
law 9785
subst 9784 25 5 867 9786
subst 2955 5 25 9787 2957
= 1246 1
+ 51 42
= 1 755
+ 42 51
+ 1285 51
= 9793 1
+ 1 7177
spec 1619 17 1621
+ 1 1624
+ 5 1342
= 9798 8
refl 9797
law 9800
subst 9799 1624 7177 7577 9801
+ 1285 1
= 9803 4892
spec 22 17 1635
spec 9804 51 9805
subst 9794 9797 9795 9802 9806
subst 9794 9795 9790 9796 9807
s 42
= 1 9793
+ 42 0
s 9811
+ 1285 0
s 9813
= 9814 193
add0 42
law 9816
refl 9812
law 9818
subst 9815 9811 42 9817 9819
addS 42 0
law 9821
subst 9794 9812 9809 9820 9822
refl 9792
law 9824
subst 9810 9792 9809 9823 9825
= 755 193
spec 2220 1 2221
refl 757
law 9829
subst 9827 25 42 9828 9830
subst 1564 9809 9792 9826 9831
subst 1564 9792 9790 9808 9832
subst 9791 757 9790 9833 9830
+ 1312 5
= 9835 1
+ 51 135
= 9837 230
refl 7186
law 9839
subst 9838 25 42 9828 9840
= 1313 1317
spec 1335 17 1336
spec 9842 1 9843
subst 9836 7186 9790 9841 9844
= 1246 13
refl 169
law 9847
subst 9846 168 7177 7592 9848
subst 9789 7185 9790 9845 9849
subst 9789 9790 757 9834 9850
subst 9783 25 5 9788 9851
mp 170 9782 9852
intro 9853
mp 9498 867 9854
intro 9855
gen 9856
mp 107 867 9857
intro 9858
dne 9859
intro 9860
gen 9861
gen 9862
mp 176 9781 9863
intro 9864
spec 130 1 867
+ 113 5
= 9867 18
= 5368 113
= 1318 112
imp 9869 9870
= 1819 8
= 1818 5
imp 9872 9873
all 9874
spec 40 113 867
spec 9875 17 9876
spec 9871 5 9877
+ 1318 17
= 9879 1
+ 1 1285
+ 133 5
= 1 9882
= 9882 1
+ 1234 5
= 9885 1
+ 5 1308
spec 32 112 4910
+ 17 1318
= 9889 25
refl 4892
law 9891
subst 9890 113 1308 1324 9892
+ 1234 1
+ 17 128
= 9894 9895
spec 4549 112 4550
spec 9896 1 9897
subst 9886 4892 9887 9893 9898
subst 9886 9887 9881 9888 9899
= 9882 13
refl 159
law 9902
subst 9901 135 1285 1589 9903
subst 9884 9803 9881 9900 9904
subst 9883 159 9881 9905 9903
+ 1308 5
+ 5 127
+ 9908 17
= 9909 1
+ 1 135
+ 5 133
= 9912 8
refl 9911
law 9914
subst 9913 135 1285 1589 9915
+ 9908 1
= 9917 5060
spec 22 112 1635
spec 9918 5 9919
subst 9910 9911 9881 9916 9920
= 9879 42
refl 9867
law 9923
subst 9922 113 1308 1324 9924
subst 9880 9907 9881 9921 9925
subst 9880 9881 159 9906 9926
subst 9880 159 18 867 9927
mp 9868 9878 9928
mp 114 9866 9929
intro 9930
mp 132 867 9931
intro 9932
gen 9933
mp 162 867 9934
intro 9935
dne 9936
intro 9937
gen 9938
gen 9939
gen 9940
mp 167 9865 9941
intro 9942
* 375 112
+ 9944 1
= 9945 146
imp 9946 89
all 9947
imp 9948 89
* 519 127
+ 9950 1
= 9951 9944
imp 9952 89
all 9953
imp 9954 89
+ 5276 5147
+ 9944 9956
= 9957 146
spec 9953 9956 867
+ 5301 64
+ 9950 9960
= 9961 5773
= 1 4429
refl 482
law 9964
subst 9963 482 127 867 9965
subst 3376 127 482 9966 3378
* 4429 5
+ 5301 9968
+ 9950 9969
* 4429 1
= 9970 9971
= 1 1318
refl 113
law 9974
subst 9973 113 17 867 9975
subst 4460 17 113 9976 4467
= 9970 1
+ 5276 5416
+ 4473 9979
+ 64 9980
* 482 113
* 4429 1318
= 1 9983
= 9983 1
+ 5 375
* 9986 1308
+ 17 519
* 9988 9908
= 9989 1
+ 64 5276
+ 4473 5416
+ 9991 9992
+ 5300 5301
* 127 519
+ 4492 9995
+ 9994 9996
= 9997 1
+ 5276 9992
+ 64 9999
+ 5301 9996
+ 5300 10001
= 10002 5319
+ 5301 4519
+ 4492 6624
= 10004 10005
spec 7636 4473 7637
spec 10006 5416 10007
refl 10000
law 10009
subst 10003 9999 9980 10008 10010
+ 9994 1
+ 5300 6624
= 10012 10013
spec 5436 5276 5437
spec 10014 9992 10015
subst 9998 10000 9981 10011 10016
* 5 1308
* 375 1308
+ 10018 10019
* 17 9908
* 519 9908
+ 10021 10022
= 10023 1
+ 9991 10019
+ 9994 10022
= 10026 10012
= 10022 1
+ 4805 9944
+ 5120 9950
= 10030 1
+ 4473 9944
+ 4492 9950
= 10033 4519
spec 5127 112 5128
refl 10032
law 10036
subst 10034 9944 5416 10035 10037
+ 1 9950
= 10030 10039
refl 10029
law 10041
subst 10040 4805 4473 5129 10042
subst 10031 10032 9992 10038 10043
* 519 8
+ 5120 5126
= 10045 10046
* 526 8
* 526 5
+ 10049 7780
= 10048 10050
all 10051
spec 74 375 867
spec 10052 1 10053
spec 10047 112 10054
subst 10028 10029 9992 10044 10055
refl 10025
law 10057
subst 10027 10019 9992 10056 10058
+ 1 10022
= 10023 10060
= 10021 1
+ 59 5276
+ 69 5301
= 10064 7456
refl 10063
law 10066
subst 10065 59 64 6680 10067
spec 4658 1 4659
spec 72 112 10069
subst 10062 10063 9991 10068 10070
refl 10020
law 10072
subst 10061 10018 9991 10071 10073
subst 10024 10025 9993 10059 10074
* 9988 1
+ 70 5126
= 10076 10077
* 135 1
+ 252 59
= 10079 10080
all 10081
spec 80 5 867
spec 10082 375 10083
spec 10078 1308 10084
subst 9990 10020 9993 10075 10085
subst 9990 9993 9981 10017 10086
* 9986 113
* 9988 1318
= 10089 10076
refl 10088
law 10091
subst 10090 113 1308 1324 10092
* 1 1318
= 9983 10094
spec 4752 5 4753
refl 9982
law 10097
subst 10095 482 9986 10096 10098
subst 9985 10088 9987 10093 10099
subst 9985 9987 9981 10087 10100
subst 9984 9982 9981 10101 10098
+ 4473 5276
+ 64 10103
+ 5416 10104
+ 4492 5301
+ 5300 10106
+ 9995 10107
= 10108 1
+ 5416 10103
+ 64 10110
+ 9995 10106
+ 5300 10112
= 10113 5319
= 10112 1
+ 5416 5276
+ 4473 10116
+ 9995 5301
+ 4492 10118
= 10119 4519
+ 9995 1
+ 1 9995
= 10121 10122
spec 15 5416 867
spec 10123 5276 10124
refl 10117
law 10126
subst 10120 10116 9979 10125 10127
+ 9995 4519
+ 4492 10121
= 10129 10130
* 375 526
+ 10132 8
+ 10132 1
+ 5 10134
= 10133 10135
all 10136
spec 34 5416 867
spec 10137 4473 10138
spec 10131 5276 10139
subst 10115 10117 9980 10128 10140
refl 10111
law 10142
subst 10114 10110 9980 10141 10143
+ 9995 5319
+ 5300 10121
= 10145 10146
spec 10137 64 10138
spec 10147 10103 10148
subst 10109 10111 9981 10144 10149
* 482 1
+ 5276 10151
+ 5416 10152
+ 9995 9969
= 10154 10121
= 9969 1
+ 64 4473
+ 5276 10157
+ 5300 4492
+ 5301 10159
= 10160 1
+ 5276 4473
+ 64 10162
+ 5301 4492
+ 5300 10164
= 10165 5319
spec 7457 4473 7458
refl 10163
law 10168
subst 10166 10162 10103 10167 10169
+ 5301 5319
= 10171 10013
spec 7636 64 7637
spec 10172 4473 10173
subst 10161 10163 10104 10170 10174
= 9969 6624
= 9968 1
* 9986 1
* 9988 5
= 10179 1
+ 59 4805
+ 69 5120
= 10182 1
+ 64 4805
+ 5300 5120
= 10185 5319
refl 10184
law 10187
subst 10186 4805 4473 5129 10188
= 10182 5133
refl 10181
law 10191
subst 10190 59 64 6680 10192
subst 10183 10184 10157 10189 10193
spec 10078 1 10084
subst 10180 10181 10157 10194 10195
= 9968 64
refl 10151
law 10198
subst 10197 482 9986 10096 10199
subst 10177 10178 10157 10196 10200
refl 10152
law 10202
subst 10176 10151 10157 10201 10203
subst 10156 10158 10104 10175 10204
refl 10153
law 10206
subst 10155 10152 10104 10205 10207
+ 1 9969
= 9970 10209
+ 9944 10152
refl 10211
law 10212
subst 10210 9944 5416 10035 10213
subst 9978 10153 10105 10208 10214
subst 9978 10105 9981 10150 10215
subst 9978 9981 9982 10102 10216
subst 9972 113 17 9977 10217
subst 9962 482 127 9967 10218
mp 9958 9959 10219
intro 10220
mp 9955 867 10221
intro 10222
gen 10223
mp 116 867 10224
intro 10225
dne 10226
mp 9949 867 10227
intro 10228
gen 10229
mp 131 867 10230
intro 10231
dne 10232
intro 10233
intro 10234
gen 10235
gen 10236
gen 10237
gen 10238
mp 158 9943 10239
intro 10240
= 1417 133
imp 10242 89
all 10243
imp 10244 89
+ 519 127
+ 10246 1
= 10247 1412
imp 10248 89
all 10249
imp 10250 89
+ 1412 8
= 10252 133
spec 10249 8 867
+ 10246 18
= 10255 1308
+ 4429 1
= 10255 10257
= 10255 1
+ 112 375
+ 5 10260
+ 1 10261
+ 482 113
+ 4429 1318
= 1 10264
= 10264 1
+ 9986 1308
+ 9988 9908
= 10268 1
+ 1 10260
+ 5 10270
spec 32 10260 4910
+ 375 1308
+ 5 10273
+ 519 9908
+ 17 10275
= 10276 25
= 10275 1
+ 1 1412
+ 5 10246
= 10280 8
spec 4752 112 4753
refl 10279
law 10283
subst 10281 1412 10260 10282 10284
+ 519 8
+ 5 1537
= 10286 10287
+ 526 8
+ 5 1924
= 10289 10290
all 10291
spec 34 375 867
spec 10292 1 10293
spec 10288 112 10294
subst 10278 10279 10270 10285 10295
refl 10274
law 10297
subst 10277 10273 10270 10296 10298
+ 9988 1
+ 17 1537
= 10300 10301
spec 4549 375 4550
spec 10302 1308 10303
subst 10269 10274 10271 10299 10304
subst 10269 10271 10262 10272 10305
+ 9986 113
+ 9988 1318
= 10308 10300
refl 10307
law 10310
subst 10309 113 1308 1324 10311
+ 1 1318
= 10264 10313
refl 10263
law 10315
subst 10314 482 9986 10096 10316
subst 10266 10307 10267 10312 10317
subst 10266 10267 10262 10306 10318
subst 10265 10263 10262 10319 10316
+ 10260 13
+ 127 519
+ 10322 1614
= 10323 1
+ 1 9986
+ 112 10325
+ 5 9988
+ 127 10327
= 10328 1
+ 112 9986
+ 1 10330
+ 127 9988
+ 5 10332
= 10333 8
+ 127 25
= 10335 9895
spec 5051 5 5052
spec 10336 375 10337
refl 10331
law 10339
subst 10334 10330 10261 10338 10340
spec 5061 9986 5062
subst 10329 10331 10262 10341 10342
+ 375 13
+ 112 10344
+ 519 1614
+ 127 10346
= 10347 128
= 10346 1
+ 1 482
+ 5 4429
= 10351 8
refl 10350
law 10353
subst 10352 482 9986 10096 10354
spec 10288 5 10294
subst 10349 10350 10325 10355 10356
refl 10345
law 10358
subst 10348 10344 10325 10357 10359
+ 10322 1
+ 127 1537
= 10361 10362
+ 482 1
= 10364 5048
all 10365
spec 23 112 867
spec 10366 375 10367
spec 10363 13 10368
subst 10324 10345 10326 10360 10369
subst 10324 10326 10262 10343 10370
+ 10260 8
+ 10322 18
= 10373 10361
refl 10372
law 10375
subst 10374 8 13 1659 10376
+ 1 18
= 10255 10378
refl 10252
law 10380
subst 10379 1412 10260 10282 10381
subst 10259 10372 10321 10377 10382
subst 10259 10321 10262 10371 10383
subst 10259 10262 10263 10320 10384
subst 10258 113 17 9977 10385
subst 10256 482 127 9967 10386
mp 10253 10254 10387
intro 10388
mp 10251 867 10389
intro 10390
gen 10391
mp 116 867 10392
intro 10393
dne 10394
mp 10245 867 10395
intro 10396
gen 10397
mp 131 867 10398
intro 10399
dne 10400
intro 10401
intro 10402
gen 10403
gen 10404
gen 10405
gen 10406
mp 145 10241 10407
intro 10408
= 5059 17
spec 9321 8 867
+ 375 18
= 10412 1
= 10412 13
= 1 1818
subst 10415 1318 112 867 2010
refl 112
law 10417
subst 6423 112 1318 10416 10418
+ 1 9908
+ 1818 5
= 1 10421
= 10421 1
+ 2217 5
= 10424 1
+ 5 1321
spec 32 127 4910
+ 17 482
= 10428 25
spec 4820 1 4821
refl 5060
law 10431
subst 10429 128 1321 10430 10432
+ 2217 1
+ 17 1524
= 10434 10435
spec 4549 127 4550
spec 10436 1 10437
subst 10425 5060 10426 10433 10438
subst 10425 10426 10420 10427 10439
= 10421 13
spec 4820 5 4821
refl 5368
law 10443
subst 10441 1318 9908 10442 10444
subst 10423 9917 10420 10440 10445
subst 10422 5368 10420 10446 10444
+ 127 13
+ 375 1614
= 10449 1
+ 5 1818
= 10451 8
refl 10313
law 10453
subst 10452 1318 9908 10442 10454
all 10288
spec 34 127 867
spec 10456 1 10457
spec 5050 5 10458
subst 10450 10313 10420 10455 10459
= 10412 1524
refl 5059
law 10462
subst 10461 8 13 1659 10463
subst 10413 10448 10420 10460 10464
subst 10413 10420 5368 10447 10465
subst 10414 1318 112 10419 10466
subst 10413 113 17 9977 10467
mp 10410 10411 10468
intro 10469
mp 9323 867 10470
intro 10471
gen 10472
mp 116 867 10473
intro 10474
dne 10475
mp 1713 867 10476
intro 10477
gen 10478
mp 116 867 10479
intro 10480
dne 10481
intro 10482
intro 10483
gen 10484
gen 10485
gen 10486
mp 126 10409 10487
intro 10488
= 1382 1
spec 106 0 867
= 7195 1
subst 10492 5 1 867 7199
mp 10490 10491 10493
intro 10494
intro 10495
gen 10496
gen 10497
mp 111 10489 10498
intro 10499
= 1374 193
spec 100 51 867
= 1 6
subst 10503 193 230 1396 9711
subst 1379 230 193 10504 1376
mp 10501 10502 10505
intro 10506
gen 10507
mp 103 10500 10508
intro 10509
spec 95 1 867
spec 3 1 867
mp 3 10511 10512
intro 10513
gen 10514
mp 98 10510 10515
intro 10516
= 1380 1
spec 90 0 867
mp 10518 10519 1386
intro 10520
gen 10521
mp 93 10517 10522
intro 10523
* 69 193
* 5 193
* 17 10526
= 10525 10527
imp 84 10528
all 10529
* 59 0
* 1 0
* 5 10532
= 10531 10533
ind 84
* 69 0
= 10536 1
* 5 0
* 17 0
= 10539 70
= 1 10538
mul0 1
law 10542
refl 10532
law 10544
subst 10541 10532 0 10543 10545
refl 10538
law 10547
subst 10540 0 10532 10546 10548
= 1 10539
mul0 5
law 10551
subst 10550 10538 0 10552 10548
subst 8727 10538 10533 10549 10553
mul0 59
law 10555
subst 10537 0 10533 10554 10556
mp 10534 10535 10557
* 359 6
= 10559 1
+ 82 69
* 359 5
+ 10562 359
= 10563 1
+ 83 69
+ 7887 359
= 10566 1
+ 59 5
* 17 10568
+ 69 17
* 112 10570
= 10571 252
* 17 6
= 1 10573
mulS 5 1
law 10575
refl 10526
law 10577
subst 10574 10526 10568 10576 10578
refl 10569
law 10580
subst 10572 10568 10526 10579 10581
= 1 10571
+ 69 1
* 112 10584
+ 7887 252
= 10585 10586
spec 5503 59 5504
spec 10587 5 10588
subst 10583 10569 10565 10589 10581
subst 10567 10569 10527 10582 10590
= 10563 6985
refl 10561
law 10593
subst 10592 82 83 867 10594
subst 10564 10565 10527 10591 10595
mulS 69 1
law 10597
subst 10560 10561 10527 10596 10598
intro 10599
gen 10600
mp 10530 10558 10601
gen 10602
gen 10603
mp 87 10524 10604
intro 10605
+ 112 17
* 10607 5
= 10608 1
* 1 18
* 5 10607
= 10611 1
+ 6592 64
+ 5276 5300
= 10614 1
+ 70 64
+ 148 5300
+ 148 1
= 10617 10618
spec 66 1 867
spec 65 5 10620
refl 10616
law 10622
subst 10619 64 59 10621 10623
+ 1 5300
= 10614 10625
spec 65 17 10620
refl 10613
law 10628
subst 10626 6592 70 10627 10629
subst 10615 10616 77 10624 10630
* 5 113
+ 5276 59
= 10632 10633
spec 73 17 4695
spec 10634 5 10635
subst 10612 10613 77 10631 10636
* 10607 1
* 1 10607
= 10638 10639
spec 66 18 867
spec 10640 1 10641
subst 10609 10610 77 10637 10642
gen 10643
gen 10644
gen 10645
mp 81 10606 10646
intro 10647
* 17 9735
* 17 193
+ 69 10650
= 10649 10651
imp 72 10652
all 10653
* 5 1380
+ 59 10538
= 10655 10656
ind 72
* 17 1382
= 10659 1
= 69 1
+ 59 0
+ 69 0
= 10663 10584
refl 10662
law 10665
subst 10664 0 10538 10553 10666
= 1 10663
add0 59
law 10669
subst 10668 10662 59 10670 10666
subst 10661 10662 10656 10667 10671
= 10659 70
refl 10655
law 10674
subst 10673 1380 1 1386 10675
subst 10660 59 10656 10672 10676
mp 10657 10658 10677
* 112 9749
= 10679 1
* 17 9
* 112 1610
= 10682 1
+ 68 17
* 112 18
+ 10685 112
= 10686 1
+ 71 17
+ 359 148
+ 10689 112
= 10690 1
+ 70 17
+ 69 10692
+ 148 112
+ 359 10694
+ 359 1
= 10695 10696
* 112 6
= 1 10698
mulS 17 1
law 10700
refl 10650
law 10702
subst 10699 10650 10692 10701 10703
refl 10693
law 10705
subst 10697 10692 10650 10704 10706
+ 10689 1
+ 359 10618
= 10708 10709
+ 5271 5
+ 10711 1
+ 5271 8
= 10712 10713
all 10714
spec 23 69 867
spec 10715 70 10716
spec 10710 17 10717
subst 10691 10693 10651 10707 10718
= 10686 1308
refl 10684
law 10721
subst 10720 68 71 867 10722
subst 10687 10688 10651 10719 10723
mulS 17 8
law 10725
subst 10683 10684 10651 10724 10726
= 10679 252
addS 5 1
law 10729
refl 10649
law 10731
subst 10728 9735 9 10730 10732
subst 10680 10681 10651 10727 10733
intro 10734
gen 10735
mp 10654 10678 10736
gen 10737
gen 10738
mp 75 10648 10739
intro 10740
= 10526 8753
imp 65 10742
all 10743
= 10532 48
ind 65
= 10538 1
* 0 5
= 1 10748
spec 49 1 867
refl 48
law 10751
subst 10749 48 0 10750 10752
subst 10747 0 48 10753 10543
mp 10745 10746 10754
= 10573 1
= 10570 1
+ 64 5
= 1 935
spec 62 1 867
spec 61 5 10760
refl 8753
law 10762
subst 10759 8753 10758 10761 10763
= 10570 42
refl 10568
law 10766
subst 10765 59 64 867 10767
subst 10757 10758 8753 10764 10768
subst 10756 10568 8753 10769 10576
intro 10770
gen 10771
mp 10744 10755 10772
gen 10773
mp 67 10741 10774
intro 10775
* 6 193
+ 10526 193
= 10777 10778
imp 61 10779
all 10780
+ 10532 0
= 8872 10782
ind 61
= 8876 1
+ 10538 0
= 1 10786
add0 10532
law 10788
refl 10782
law 10790
subst 10787 10782 10532 10789 10791
subst 8727 10532 10782 10792 10546
subst 10785 0 10782 10793 8880
mp 10783 10784 10794
* 168 6
= 10796 1
+ 7421 168
= 10798 1
+ 60 6
+ 69 5
+ 10801 168
= 10802 1
+ 60 5
s 10804
+ 10801 17
s 10806
= 10807 1
+ 10568 1
s 10809
+ 10570 5
s 10811
= 10812 1
+ 10568 193
+ 10570 6
= 10815 9737
refl 10814
law 10817
subst 10816 10568 10526 10579 10818
= 1 10815
addS 10568 1
law 10821
subst 10820 10814 10810 10822 10818
subst 10813 10814 10778 10819 10823
= 10807 193
+ 10801 1
+ 10584 5
= 10826 10827
+ 452 1
+ 10696 5
= 10829 10830
all 10831
spec 29 59 867
spec 10832 1 10833
spec 10828 5 10834
refl 10805
law 10836
subst 10825 10804 10809 10835 10837
subst 10808 10810 10778 10824 10838
addS 60 5
law 10840
subst 10803 10805 10778 10839 10841
= 10798 9741
subst 10843 58 60 867 9002
subst 10799 10800 10778 10842 10844
mulS 6 1
law 10846
subst 10797 9000 10778 10845 10847
intro 10848
gen 10849
mp 10781 10795 10850
gen 10851
mp 63 10776 10852
intro 10853
* 51 193
= 10855 193
imp 56 10856
all 10857
* 51 0
= 10859 0
ind 56
mul0 51
law 10862
mp 10860 10861 10863
* 51 6
= 10865 1
+ 55 51
+ 5109 51
= 10868 1
+ 55 0
s 10870
+ 5109 0
s 10872
= 10873 1
s 55
s 5109
= 10876 193
refl 10875
law 10878
subst 10877 55 1 867 10879
= 10873 193
add0 55
law 10882
refl 10871
law 10884
subst 10881 10870 55 10883 10885
subst 10874 10875 193 10880 10886
addS 55 0
law 10888
subst 10869 10871 193 10887 10889
mulS 51 1
law 10891
subst 10866 10867 193 10890 10892
intro 10893
gen 10894
mp 10858 10864 10895
mp 57 10854 10896
intro 10897
= 4641 1
+ 10532 1
+ 10538 5
= 10901 1
= 10901 13
refl 10900
law 10904
subst 10903 10532 0 10543 10905
subst 10902 2 1 10512 10906
mulS 1 0
law 10908
subst 10899 10900 1 10907 10909
gen 10910
mp 54 10898 10911
intro 10912
* 0 193
= 10914 0
imp 49 10915
all 10916
* 0 0
= 10918 0
ind 49
mul0 0
law 10921
mp 10919 10920 10922
* 0 6
= 10924 1
+ 48 0
+ 10748 0
= 10927 1
add0 48
law 10929
subst 10928 48 0 867 10930
mulS 0 1
law 10932
subst 10925 10926 0 10931 10933
intro 10934
gen 10935
mp 10917 10923 10936
mp 50 10913 10937
intro 10938
= 113 25
imp 10940 3407
= 128 8
= 127 5
imp 10942 10943
all 10944
spec 40 17 867
spec 10945 5 10946
spec 10941 1 10947
= 135 1
= 1285 1
spec 14 5 1375
subst 10950 13 8 10951 867
subst 10949 42 8 10952 9828
mp 36 10948 10953
intro 10954
gen 10955
gen 10956
gen 10957
mp 47 10939 10958
intro 10959
+ 17 193
= 10961 9735
imp 10962 37
imp 38 10963
all 10964
= 1382 1380
imp 10966 104
ind 38
subst 10492 1380 1 1386 867
subst 1730 1382 1 10969 9754
intro 10970
mp 10967 10968 10971
= 757 9
inj 25 8
law 10974
+ 112 6
= 10976 1
subst 10977 9735 9 10730 867
= 1 10976
addS 17 1
law 10980
refl 10961
law 10982
subst 10979 10961 757 10981 10983
subst 1564 10961 9 10978 10984
mp 10973 10975 10985
mp 36 867 10986
intro 10987
intro 10988
gen 10989
mp 10965 10972 10990
gen 10991
gen 10992
mp 41 10960 10993
intro 10994
+ 112 18
= 10996 1
+ 10607 5
= 10998 1
+ 17 112
+ 11000 1
= 11001 5346
spec 4549 17 4550
spec 11002 1 11003
= 10998 13
spec 2220 5 2221
refl 19
law 11007
subst 11005 18 1614 11006 11008
subst 10999 1633 31 11004 11009
= 1 10998
+ 10607 1
= 11012 5345
spec 5370 5 5371
spec 11013 1 11014
subst 11011 19 20 11015 11008
subst 10997 19 31 11010 11016
gen 11017
gen 11018
gen 11019
mp 35 10995 11020
intro 11021
+ 17 13
+ 135 17
= 1 11024
spec 5370 1 5371
spec 4548 5 11026
refl 26
law 11028
subst 11025 26 11023 11027 11029
= 10996 113
refl 20
law 11032
subst 11031 8 13 1659 11033
subst 10997 11023 26 11030 11034
subst 10999 20 26 11035 11015
gen 11036
gen 11037
gen 11038
mp 30 11022 11039
intro 11040
+ 18 193
+ 17 9735
= 11042 11043
imp 21 11044
all 11045
+ 8 0
+ 5 1380
= 11047 11048
ind 21
+ 18 0
= 11051 1
= 18 25
= 1 1382
refl 1380
law 11055
subst 11054 1380 1 1386 11056
refl 8
law 11058
subst 11053 1 1380 11057 11059
add0 8
law 11061
subst 11052 8 11048 11060 11062
mp 11049 11050 11063
+ 10607 6
= 11065 1
s 19
s 10998
= 11068 1
s 20
s 10996
= 11071 1
+ 17 9
+ 112 1610
= 11074 113
= 1 9749
subst 11076 9735 9 10730 9765
refl 11073
law 11078
subst 11075 9 9735 11077 11079
= 1 11074
addS 17 8
law 11082
subst 11081 11073 11070 11083 11079
subst 11072 11073 11043 11080 11084
= 11068 193
refl 11067
law 11087
subst 11086 19 20 867 11088
subst 11069 11070 11043 11085 11089
addS 18 1
law 11091
subst 11066 11067 11043 11090 11092
intro 11093
gen 11094
mp 11046 11064 11095
gen 11096
gen 11097
mp 24 11041 11098
intro 11099
= 9735 1604
imp 14 11101
all 11102
= 1380 2
ind 14
+ 0 5
= 1 11106
refl 2
law 11108
subst 11107 2 1 10512 11109
subst 10490 1 2 11110 1386
mp 11104 11105 11111
= 1 1607
spec 11 1 867
spec 10 5 11114
subst 11113 1604 1640 11115 1670
subst 1658 8 13 867 1661
subst 1612 1640 1604 11116 11117
subst 9750 9 1604 11118 10730
intro 11119
gen 11120
mp 11103 11112 11121
gen 11122
mp 16 11100 11123
intro 11124
+ 6 193
s 9735
= 11126 11127
imp 10 11128
all 11129
+ 193 0
= 11131 1381
ind 10
+ 6 0
= 11134 1
subst 9686 1 1380 11057 9711
add0 193
law 11137
subst 11135 193 1381 11136 11138
mp 11132 11133 11139
+ 168 6
= 11141 1
s 7
s 1239
= 11144 1
s 9
s 1610
= 11147 193
refl 11146
law 11149
subst 11148 9 9735 11077 11150
= 11144 193
refl 11143
law 11153
subst 11152 7 9 867 11154
subst 11145 11146 11127 11151 11155
addS 6 1
law 11157
subst 11142 11143 11127 11156 11158
intro 11159
gen 11160
mp 11130 11140 11161
gen 11162
mp 12 11125 11163
intro 11164
+ 0 193
= 11166 193
imp 3 11167
all 11168
+ 0 0
= 11170 0
ind 3
add0 0
law 11173
mp 11171 11172 11174
+ 0 6
= 11176 1
s 2
s 11106
= 11179 193
refl 11178
law 11181
subst 11180 2 1 867 11182
addS 0 1
law 11184
subst 11177 11178 193 11183 11185
intro 11186
gen 11187
mp 11169 11175 11188
mp 4 11165 11189"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 15
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 15 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False))) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → False))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n3) * n1))) + (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n4) * n1))) + (Nat.succ 0))))) → False))))))))))))) :=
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
