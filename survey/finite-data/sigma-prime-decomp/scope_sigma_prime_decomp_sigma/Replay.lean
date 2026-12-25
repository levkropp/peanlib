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
imp 839 10
imp 680 840
imp 841 10
imp 842 10
imp 625 843
imp 844 10
imp 845 10
imp 614 846
imp 847 10
imp 848 10
imp 525 849
imp 850 10
imp 851 10
imp 507 852
imp 853 10
imp 854 10
imp 472 855
imp 856 10
imp 857 10
imp 435 858
imp 859 10
imp 860 10
imp 416 861
imp 862 10
imp 863 10
imp 391 864
imp 865 10
imp 866 10
imp 283 867
imp 868 10
imp 869 10
imp 81 870
imp 871 10
imp 410 514
imp 378 873
all 874
= 208 107
imp 876 10
all 877
imp 878 10
= 208 4
imp 880 10
all 881
imp 882 10
= 374 26
imp 884 10
all 885
imp 886 10
= 374 107
imp 888 10
all 889
imp 890 10
imp 891 378
imp 887 892
all 893
imp 894 10
imp 883 895
imp 896 10
imp 897 10
imp 879 898
imp 899 10
= 374 4
imp 901 10
all 902
imp 903 10
imp 904 410
imp 887 905
all 906
imp 907 10
imp 378 908
imp 909 10
imp 910 10
imp 891 911
imp 912 10
imp 913 901
imp 900 914
all 915
all 916
* 0 2
= 918 619
imp 919 10
all 920
imp 921 10
imp 917 922
imp 922 917
imp 924 10
imp 923 925
imp 926 10
imp 875 927
all 928
all 929
all 930
imp 904 873
all 932
* 4 0
= 374 934
imp 935 10
all 936
imp 937 10
* 107 4
= 374 939
imp 940 10
all 941
imp 942 10
imp 378 410
imp 943 944
all 945
imp 946 10
imp 410 947
imp 948 10
imp 949 10
imp 938 950
imp 951 10
imp 952 526
all 953
imp 212 954
imp 933 955
all 956
all 957
all 958
imp 378 514
imp 904 960
all 961
imp 933 962
imp 212 963
all 964
all 965
all 966
= 918 14
imp 968 10
all 969
imp 970 10
imp 875 933
imp 971 972
all 973
all 974
all 975
imp 410 960
all 977
imp 875 978
all 979
all 980
imp 904 944
all 982
imp 983 10
imp 410 984
imp 985 10
imp 986 10
imp 378 987
imp 988 10
imp 989 410
all 990
all 991
all 992
* 6 151
s 994
+ 995 2
= 996 646
imp 997 10
all 998
imp 999 10
+ 651 994
= 4 1001
imp 1002 10
all 1003
imp 1004 10
imp 1005 10
imp 1000 1006
imp 1007 10
imp 64 1008
imp 776 1009
all 1010
all 1011
+ 5 2
= 1013 781
imp 1014 10
all 1015
imp 1016 10
+ 786 4
= 14 1018
imp 1019 10
all 1020
imp 1021 10
imp 1022 10
imp 1017 1023
imp 1024 10
imp 1025 10
imp 1012 1026
imp 1027 10
imp 1028 10
imp 640 1029
imp 1030 10
imp 1031 10
all 1032
imp 1033 10
imp 1034 10
all 1035
imp 1036 10
* 6 40
s 1038
+ 1039 2
= 1040 646
imp 1041 10
all 1042
imp 1043 10
+ 651 1038
= 4 1045
imp 1046 10
all 1047
imp 1048 10
imp 1049 10
imp 1044 1050
imp 1051 10
imp 64 1052
imp 776 1053
all 1054
all 1055
imp 1056 795
imp 1057 10
imp 1058 10
imp 640 1059
imp 1060 10
imp 1061 10
all 1062
imp 1063 10
imp 1064 10
all 1065
imp 1066 10
* 151 40
* 6 1068
s 1069
+ 1070 2
= 1071 646
imp 1072 10
all 1073
imp 1074 10
+ 651 1069
= 4 1076
imp 1077 10
all 1078
imp 1079 10
imp 1080 10
imp 1075 1081
imp 1082 10
imp 64 1083
imp 776 1084
all 1085
all 1086
s 934
+ 1088 2
= 1089 781
imp 1090 10
all 1091
imp 1092 10
+ 786 934
= 14 1094
imp 1095 10
all 1096
imp 1097 10
imp 1098 10
imp 1093 1099
imp 1100 10
imp 1101 10
imp 1087 1102
imp 1103 10
imp 1104 10
imp 640 1105
imp 1106 10
imp 1107 10
all 1108
imp 1109 10
imp 1110 10
all 1111
imp 1112 10
imp 1067 1113
imp 1037 1114
all 1115
all 1116
all 1117
all 1118
all 1119
* 6 83
s 1121
+ 1122 2
= 1123 646
imp 1124 10
all 1125
imp 1126 10
+ 651 1121
= 4 1128
imp 1129 10
all 1130
imp 1131 10
imp 1132 10
imp 1127 1133
imp 1134 10
imp 64 1135
imp 557 1136
all 1137
all 1138
* 1 6
s 1140
= 85 1141
imp 1142 10
all 1143
imp 1144 10
* 2 1141
+ 1146 83
= 14 1147
imp 1148 10
all 1149
imp 1150 10
imp 1151 10
imp 1145 1152
imp 1153 10
imp 1154 10
imp 1139 1155
imp 1156 10
imp 1157 10
imp 640 1158
imp 1159 10
imp 1160 10
all 1161
imp 1162 10
imp 1163 10
all 1164
imp 1165 10
all 1166
= 25 83
imp 1168 10
all 1169
imp 1170 10
* 6 107
s 1172
+ 1173 2
= 1174 646
imp 1175 10
all 1176
imp 1177 10
+ 651 1172
= 4 1179
imp 1180 10
all 1181
imp 1182 10
imp 1183 10
imp 1178 1184
imp 1185 10
imp 64 1186
imp 1171 1187
all 1188
all 1189
s 446
= 3 1191
imp 1192 10
all 1193
imp 1194 10
* 2 1191
+ 1196 0
= 14 1197
imp 1198 10
all 1199
imp 1200 10
imp 1201 10
imp 1195 1202
imp 1203 10
imp 1204 10
imp 1190 1205
imp 1206 10
imp 1207 10
imp 640 1208
imp 1209 10
imp 1210 10
all 1211
imp 1212 10
imp 1213 10
all 1214
imp 1215 10
all 1216
= 918 6
imp 1218 10
all 1219
imp 1220 10
imp 212 1221
imp 971 1222
all 1223
all 1224
all 1225
imp 183 10
= 186 6
imp 1228 10
all 1229
imp 1230 10
+ 6 2
= 1232 14
imp 1233 10
all 1234
imp 1235 10
imp 1236 10
imp 1231 1237
imp 1238 10
imp 410 1239
imp 1227 1240
all 1241
all 1242
imp 1236 1227
imp 1231 1244
all 1245
all 1246
* 83 2
= 1248 6
imp 1249 10
all 1250
imp 1251 10
all 1252
= 25 82
imp 1254 10
all 1255
imp 1256 10
* 6 26
s 1258
+ 1259 2
= 1260 646
imp 1261 10
all 1262
imp 1263 10
+ 651 1258
= 4 1265
imp 1266 10
all 1267
imp 1268 10
imp 1269 10
imp 1264 1270
imp 1271 10
imp 64 1272
imp 1257 1273
all 1274
all 1275
= 3 627
imp 1277 10
all 1278
imp 1279 10
+ 632 0
= 14 1281
imp 1282 10
all 1283
imp 1284 10
imp 1285 10
imp 1280 1286
imp 1287 10
imp 1288 10
imp 1276 1289
imp 1290 10
imp 1291 10
imp 640 1292
imp 1293 10
imp 1294 10
all 1295
imp 1296 10
imp 1297 10
all 1298
imp 1299 10
imp 1300 514
all 1301
all 1302
imp 1303 10
imp 1253 1304
imp 1305 10
imp 1306 10
imp 1247 1307
imp 1308 10
imp 1309 10
imp 1243 1310
imp 1311 10
imp 1312 10
imp 81 1313
imp 1314 10
imp 1315 10
imp 1226 1316
imp 1317 10
imp 1318 10
imp 1217 1319
imp 1320 10
imp 1321 10
imp 1167 1322
imp 1323 10
imp 1324 10
imp 1120 1325
imp 1326 10
imp 1327 10
imp 993 1328
imp 1329 10
imp 1330 10
imp 981 1331
imp 1332 10
imp 1333 10
imp 976 1334
imp 1335 10
imp 1336 10
imp 967 1337
imp 1338 10
imp 1339 10
imp 959 1340
imp 1341 10
imp 1342 10
imp 931 1343
imp 1344 10
= 25 6
imp 1346 10
all 1347
imp 1348 10
imp 1349 1349
all 1350
all 1351
imp 1056 1026
imp 1353 10
imp 1354 10
imp 640 1355
imp 1356 10
imp 1357 10
all 1358
imp 1359 10
imp 1360 10
all 1361
imp 1362 10
= 1232 4
imp 1364 10
all 1365
imp 1366 10
imp 557 1009
all 1368
all 1369
= 1013 1141
imp 1371 10
all 1372
imp 1373 10
+ 1146 4
= 14 1375
imp 1376 10
all 1377
imp 1378 10
imp 1379 10
imp 1374 1380
imp 1381 10
imp 1382 10
imp 1370 1383
imp 1384 10
imp 1385 10
imp 640 1386
imp 1387 10
imp 1388 10
all 1389
imp 1390 10
imp 1391 10
all 1392
imp 1393 10
imp 1394 10
imp 1367 1395
imp 1396 10
imp 1397 10
all 1398
imp 1399 10
imp 410 1400
imp 1363 1401
all 1402
all 1403
all 1404
imp 522 1405
all 1406
imp 675 1231
all 1408
all 1409
imp 1231 1410
all 1411
+ 4 2
= 1413 0
imp 1414 10
all 1415
imp 1416 10
= 25 40
imp 1418 10
all 1419
imp 1420 10
imp 1421 1009
all 1422
all 1423
s 26
* 1425 6
s 1426
= 1013 1427
imp 1428 10
all 1429
imp 1430 10
* 2 1427
+ 1432 4
= 14 1433
imp 1434 10
all 1435
imp 1436 10
imp 1437 10
imp 1431 1438
imp 1439 10
imp 1440 10
imp 1424 1441
imp 1442 10
imp 1443 10
imp 640 1444
imp 1445 10
imp 1446 10
all 1447
imp 1448 10
imp 1449 10
all 1450
imp 1451 10
imp 1012 795
imp 1453 10
imp 1454 10
imp 640 1455
imp 1456 10
imp 1457 10
all 1458
imp 1459 10
imp 1460 10
all 1461
imp 1462 10
imp 1463 212
imp 1452 1464
imp 1417 1465
all 1466
all 1467
all 1468
all 1469
all 1470
= 85 107
imp 1472 10
all 1473
imp 1474 10
= 1013 0
imp 1476 10
all 1477
imp 1478 10
imp 1463 1349
imp 1452 1480
imp 1479 1481
imp 1475 1482
all 1483
all 1484
all 1485
all 1486
all 1487
* 40 26
= 25 1489
imp 1490 10
all 1491
imp 1492 10
imp 1493 1009
all 1494
all 1495
* 26 4
s 1497
* 1498 6
s 1499
= 3 1500
imp 1501 10
all 1502
imp 1503 10
* 2 1500
+ 1505 0
= 14 1506
imp 1507 10
all 1508
imp 1509 10
imp 1510 10
imp 1504 1511
imp 1512 10
imp 1513 10
imp 1496 1514
imp 1515 10
imp 1516 10
imp 640 1517
imp 1518 10
imp 1519 10
all 1520
imp 1521 10
imp 1522 10
all 1523
imp 1524 10
imp 675 1525
all 1526
all 1527
imp 675 1528
all 1529
all 1530
all 1531
imp 1217 10
imp 1303 1533
imp 1534 10
imp 1535 10
imp 1532 1536
imp 1537 10
imp 1538 10
imp 1488 1539
imp 1540 10
imp 1541 10
imp 1471 1542
imp 1543 10
imp 1544 10
imp 1412 1545
imp 1546 10
imp 1547 10
imp 1407 1548
imp 1549 10
imp 1550 10
imp 1352 1551
imp 1552 10
imp 1553 10
imp 1247 1554
imp 1555 10
imp 1556 10
imp 1243 1557
imp 1558 10
imp 1559 10
imp 81 1560
imp 1561 10
= 85 0
imp 1563 10
all 1564
imp 1565 10
= 2 0
imp 515 1567
imp 904 1568
all 1569
imp 1570 10
imp 1566 1571
imp 1572 10
imp 971 10
imp 1221 10
imp 922 10
imp 1575 1576
imp 1574 1577
imp 1573 1578
all 1579
all 1580
all 1581
imp 212 10
imp 875 1583
imp 1583 875
imp 1585 10
imp 1584 1586
imp 1587 10
imp 532 1588
all 1589
all 1590
imp 271 10
imp 875 1592
imp 1592 875
imp 1594 10
imp 1593 1595
imp 1596 10
imp 522 1597
imp 532 1598
all 1599
all 1600
imp 1226 10
imp 1601 1602
imp 1603 10
imp 1604 10
imp 1591 1605
imp 1606 10
imp 1607 10
imp 1582 1608
imp 1609 10
imp 1610 10
imp 1562 1611
imp 1612 10
imp 1613 10
imp 1345 1614
imp 1615 10
imp 1616 10
imp 872 1617
imp 1618 10"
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
imp 2782 89
imp 2125 2783
imp 2784 89
imp 2785 89
imp 1951 2786
imp 2787 89
imp 2788 89
imp 1945 2789
imp 2790 89
imp 2791 89
imp 1463 2792
imp 2793 89
imp 2794 89
imp 1442 2795
imp 2796 89
imp 2797 89
imp 1200 2798
imp 2799 89
imp 2800 89
imp 1150 2801
imp 2802 89
imp 2803 89
imp 1131 2804
imp 2805 89
imp 2806 89
imp 1110 2807
imp 2808 89
imp 2809 89
imp 1013 2810
imp 2811 89
imp 2812 89
imp 746 2813
imp 2814 89
imp 2638 206
= 246 0
imp 2817 89
all 2818
imp 2819 89
= 7 0
imp 2821 89
all 2822
imp 2823 89
* 0 5
+ 2825 1
= 2826 17
imp 2827 89
imp 2824 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2820 2833
imp 2834 89
imp 2816 2835
imp 2836 89
imp 2837 206
all 2838
all 2839
= 70 142
imp 2841 89
all 2842
imp 2843 89
= 70 127
imp 2845 89
all 2846
imp 2847 89
imp 527 446
imp 398 2849
all 2850
imp 2851 89
imp 2848 2852
imp 2853 89
imp 2854 89
imp 2844 2855
imp 2856 89
= 818 751
imp 2858 89
imp 453 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 255 2864
imp 2865 89
imp 1678 2866
imp 2867 89
imp 2602 944
imp 2461 2869
all 2870
imp 2871 89
imp 1154 2872
imp 2873 89
imp 2874 89
imp 2602 2875
imp 2876 89
imp 2868 2877
imp 2857 2878
all 2879
all 2880
all 2881
all 2882
= 70 69
imp 2884 89
all 2885
imp 2886 89
= 59 69
imp 2888 89
all 2889
imp 2890 89
= 1751 5
imp 2892 89
all 2893
imp 2894 89
imp 944 2895
imp 1154 2896
all 2897
imp 2898 89
imp 2891 2899
imp 2900 89
imp 2901 89
imp 2887 2902
imp 2903 89
imp 1813 2904
all 2905
all 2906
imp 527 1811
all 2908
imp 398 1830
all 2910
imp 2909 2911
imp 944 2912
imp 1645 2913
all 2914
all 2915
all 2916
all 2917
= 70 394
imp 2919 89
all 2920
imp 2921 89
imp 398 446
imp 1777 2923
all 2924
imp 2925 89
imp 2844 2926
imp 2927 89
imp 2928 89
imp 2922 2929
imp 2930 89
imp 1777 1547
all 2932
imp 2933 89
imp 446 2934
imp 2935 89
imp 2936 89
imp 398 2937
imp 2938 89
imp 2939 524
imp 2931 2940
all 2941
all 2942
imp 2943 276
imp 276 2943
imp 2945 89
imp 2944 2946
imp 2947 89
imp 1813 2948
all 2949
all 2950
all 2951
imp 1735 119
imp 2857 2953
all 2954
all 2955
all 2956
all 2957
imp 1813 2909
imp 272 2959
all 2960
all 2961
all 2962
imp 1813 1832
all 2964
all 2965
= 59 751
imp 2967 89
all 2968
imp 2969 89
* 394 142
= 59 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 1538
all 2976
imp 2977 89
imp 298 2978
imp 2979 89
imp 2980 89
imp 2970 2981
imp 2982 89
imp 2983 1399
all 2984
imp 944 2985
imp 2909 2986
all 2987
all 2988
all 2989
imp 527 1830
all 2991
imp 2909 2992
imp 944 2993
all 2994
all 2995
all 2996
imp 1546 298
all 2998
all 2999
all 3000
imp 2401 2270
imp 3002 89
imp 3003 89
imp 1966 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
* 896 720
* 5 3013
s 3014
+ 3015 1
= 3016 1976
imp 3017 89
all 3018
imp 3019 89
+ 1981 3014
= 142 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 355 3028
imp 2199 3029
all 3030
all 3031
s 751
+ 3033 1
= 3034 2220
imp 3035 89
all 3036
imp 3037 89
+ 2225 751
= 17 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3038 3044
imp 3045 89
imp 3046 89
imp 3032 3047
imp 3048 89
imp 3049 89
imp 1966 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 2245 3058
imp 3012 3059
all 3060
all 3061
all 3062
all 3063
all 3064
* 5 51
s 3066
+ 3067 1
= 3068 1976
imp 3069 89
all 3070
imp 3071 89
+ 1981 3066
= 142 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
imp 355 3080
imp 541 3081
all 3082
all 3083
* 313 5
s 3085
= 846 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 51
= 17 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
imp 3099 89
imp 3084 3100
imp 3101 89
imp 3102 89
imp 1966 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
all 3111
= 184 51
imp 3113 89
all 3114
imp 3115 89
imp 3116 1990
all 3117
all 3118
s 1174
= 695 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 127
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 89
imp 3119 3134
imp 3135 89
imp 3136 89
imp 1966 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
all 3145
imp 219 89
imp 259 3147
imp 3148 89
imp 298 3149
imp 1340 3150
all 3151
all 3152
imp 219 1340
imp 259 3154
all 3155
all 3156
imp 2171 89
imp 98 3158
imp 3159 89
imp 3160 89
imp 3157 3161
imp 3162 89
imp 3163 89
imp 3153 3164
imp 3165 89
imp 3166 89
imp 746 3167
imp 3168 89
imp 3169 89
imp 1159 3170
imp 3171 89
imp 3172 89
imp 3146 3173
imp 3174 89
imp 3175 89
imp 3112 3176
imp 3177 89
imp 3178 89
imp 3065 3179
imp 3180 89
imp 3181 89
imp 3001 3182
imp 3183 89
imp 3184 89
imp 2966 3185
imp 3186 89
imp 3187 89
imp 2963 3188
imp 3189 89
imp 3190 89
imp 2997 3191
imp 3192 89
imp 3193 89
imp 2990 3194
imp 3195 89
imp 3196 89
imp 2952 3197
imp 3198 89
imp 201 201
all 3200
all 3201
imp 944 89
imp 1813 3203
imp 3203 1813
imp 3205 89
imp 3204 3206
imp 3207 89
imp 1405 3208
all 3209
all 3210
imp 541 2303
all 3212
all 3213
= 592 3086
imp 3215 89
all 3216
imp 3217 89
+ 3091 142
= 17 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
imp 3214 3227
imp 3228 89
imp 3229 89
imp 1966 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 393 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 298 3244
imp 2281 3245
all 3246
all 3247
all 3248
imp 1211 3249
all 3250
imp 2077 259
all 3252
all 3253
imp 259 3254
all 3255
= 246 394
imp 3257 89
all 3258
imp 3259 89
imp 2412 123
imp 2398 3261
imp 147 3262
imp 3260 3263
all 3264
all 3265
all 3266
all 3267
all 3268
imp 2412 201
imp 2398 3270
imp 1294 3271
imp 2424 3272
all 3273
all 3274
all 3275
all 3276
all 3277
* 720 542
= 184 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 2303
all 3284
all 3285
* 542 142
s 3287
* 3288 5
s 3289
= 695 3290
imp 3291 89
all 3292
imp 3293 89
* 1 3290
+ 3295 127
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3294 3301
imp 3302 89
imp 3303 89
imp 3286 3304
imp 3305 89
imp 3306 89
imp 1966 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 2077 3315
all 3316
all 3317
imp 2077 3318
all 3319
all 3320
all 3321
imp 3146 89
imp 2171 3323
imp 3324 89
imp 3325 89
imp 3322 3326
imp 3327 89
imp 3328 89
imp 3278 3329
imp 3330 89
imp 3331 89
imp 2420 3332
imp 3333 89
imp 3334 89
imp 3256 3335
imp 3336 89
imp 3337 89
imp 3251 3338
imp 3339 89
imp 3340 89
imp 3202 3341
imp 3342 89
imp 3343 89
imp 3157 3344
imp 3345 89
imp 3346 89
imp 3153 3347
imp 3348 89
imp 3349 89
imp 746 3350
imp 3351 89
imp 276 89
imp 2648 3353
imp 1868 3354
imp 1867 3355
all 3356
all 3357
all 3358
imp 1813 202
imp 202 1813
imp 3361 89
imp 3360 3362
imp 3363 89
imp 1211 3364
imp 1405 3365
all 3366
all 3367
imp 1159 89
imp 3368 3369
imp 3370 89
imp 3371 89
imp 3211 3372
imp 3373 89
imp 3374 89
imp 3359 3375
imp 3376 89
imp 3377 89
imp 3352 3378
imp 3379 89
imp 3380 89
imp 3199 3381
imp 3382 89
hyp
mp 2815 3384 3384
mp 3199 3384 3384
mp 3352 3384 3384
mp 3359 3384 3384
mp 3211 3384 3384
mp 3368 3384 3384
mp 1159 3390 3384
intro 3391
mp 3371 3389 3392
intro 3393
mp 3374 3388 3394
intro 3395
mp 3377 3387 3396
intro 3397
mp 3380 3386 3398
intro 3399
mp 3383 3385 3400
intro 3401
intro 3402
= 51 5
= 51 1
imp 3405 89
imp 1120 3406
spec 204 51 3384
spec 3407 5 3408
mp 1221 3384 3384
intro 3410
intro 3411
mp 1404 3384 3412
intro 3413
dne 3414
mp 1221 3409 3415
refl 5
law 3417
subst 1399 5 51 3384 3418
mp 3404 3416 3419
intro 3420
spec 1812 5 3384
spec 92 5 3384
mp 1427 3422 3423
mp 944 3424 3384
mp 1201 3421 3425
intro 3426
subst 1154 5 1 3384 3423
mp 944 3427 3428
intro 3429
intro 3430
mp 3360 3384 3431
= 17 51
imp 3433 89
mp 1402 3384 3384
intro 3435
intro 3436
mp 1404 3384 3437
intro 3438
dne 3439
spec 1401 17 3440
mp 272 3441 3384
= 51 17
spec 3407 17 3408
mp 1861 3384 3384
intro 3445
intro 3446
mp 1866 3384 3447
intro 3448
dne 3449
mp 1861 3444 3450
refl 17
law 3452
subst 1501 17 51 3384 3453
mp 3443 3451 3454
intro 3455
mp 3434 3442 3456
mp 37 3384 3457
intro 3458
mp 1864 3384 3384
intro 3460
intro 3461
mp 1866 3384 3462
intro 3463
dne 3464
spec 1863 1 3465
mp 446 3466 3384
mp 1204 3467 3384
subst 446 1 17 3468 3384
mp 272 3459 3469
intro 3470
dne 3471
intro 3472
intro 3473
gen 3474
intro 3475
mp 3361 3432 3476
intro 3477
intro 3478
intro 3479
gen 3480
gen 3481
mp 3368 3403 3482
intro 3483
imp 276 1154
imp 1154 276
imp 3486 89
imp 3485 3487
imp 398 1203
imp 298 3489
all 3490
= 59 161
imp 3492 89
all 3493
imp 3494 89
imp 3495 298
imp 298 3495
imp 3497 89
imp 3496 3498
imp 3499 89
imp 3491 3500
all 3501
spec 1856 5 3384
spec 3502 1 3503
spec 1854 17 3504
= 1 142
imp 1204 3506
imp 398 3507
all 3508
imp 3509 89
imp 2598 3510
mp 3509 3384 3384
intro 3512
intro 3513
mp 3511 3384 3514
intro 3515
dne 3516
spec 3508 1 3517
mp 527 3518 3384
mp 1204 3519 3384
subst 527 1 127 3520 3384
mp 1645 3384 3521
intro 3522
dne 3523
intro 3524
intro 3525
gen 3526
mp 2992 3505 3527
mp 3485 3384 3384
intro 3529
intro 3530
mp 3488 3528 3531
intro 3532
dne 3533
mp 276 3534 3384
mp 1154 3384 3535
intro 3536
intro 3537
intro 3538
intro 3539
gen 3540
gen 3541
gen 3542
mp 3359 3484 3543
intro 3544
mp 746 3384 3384
mp 3153 3384 3384
mp 3157 3384 3384
mp 3202 3384 3384
mp 3251 3384 3384
mp 3256 3384 3384
mp 2420 3384 3384
mp 3278 3384 3384
mp 3322 3384 3384
mp 2171 3384 3384
mp 3146 3555 3384
intro 3556
mp 3325 3554 3557
intro 3558
mp 3328 3553 3559
intro 3560
mp 3331 3552 3561
intro 3562
mp 3334 3551 3563
intro 3564
mp 3337 3550 3565
intro 3566
mp 3340 3549 3567
intro 3568
mp 3343 3548 3569
intro 3570
mp 3346 3547 3571
intro 3572
mp 3349 3546 3573
intro 3574
mp 3352 3545 3575
intro 3576
* 720 2078
= 184 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 2303
all 3583
all 3584
* 542 591
s 3586
* 3587 5
s 3588
= 695 3589
imp 3590 89
all 3591
imp 3592 89
* 1 3589
+ 3594 127
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3593 3600
imp 3601 89
imp 3602 89
imp 3585 3603
imp 3604 89
imp 3605 89
imp 1966 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 2195 3614
all 3615
imp 3317 3616
all 3617
* 549 0
= 184 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 2215
all 3624
all 3625
* 394 0
s 3627
* 3628 5
s 3629
= 695 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 127
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
imp 3643 89
imp 3626 3644
imp 3645 89
imp 3646 89
imp 1966 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 2168 3655
all 3656
ind 3317
* 720 0
= 184 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 2303
all 3664
all 3665
* 542 0
s 3667
* 3668 5
s 3669
= 695 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 127
= 17 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3683 89
imp 3666 3684
imp 3685 89
imp 3686 89
imp 1966 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 1970 2062
all 3696
all 3697
imp 3698 2157
imp 3699 89
imp 3700 89
imp 1966 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 1203
spec 2170 5 3384
spec 3710 1 3711
mp 2168 3712 3384
refl 1
law 3714
subst 1205 1 51 3713 3715
imp 3214 3100
imp 3717 89
imp 3718 89
imp 1966 3719
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
* 17 0
* 127 0
= 1 3729
mul0 17
law 3731
refl 3728
law 3733
subst 3730 3728 0 3732 3734
spec 2005 127 3384
subst 3727 0 3728 3735 3736
subst 3695 51 1 3716 3737
intro 3738
gen 3739
mp 3657 3658 3740
= 184 2470
imp 3742 89
all 3743
imp 3744 89
imp 3745 2215
all 3746
all 3747
* 948 5
s 3749
= 695 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 127
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3748 3764
imp 3765 89
imp 3766 89
imp 1966 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 2371 2540
imp 3776 89
imp 3777 89
imp 1966 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
* 1 142
= 5 3787
imp 3788 89
imp 3786 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3775 3794
imp 2082 2303
all 3796
all 3797
imp 3798 2184
imp 3799 89
imp 3800 89
imp 1966 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
* 1 394
= 5 3810
imp 3811 89
imp 2454 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3809 3817
all 3818
spec 2256 17 3384
spec 3819 5 3820
spec 3795 1 3821
mp 2195 3822 3384
* 896 2470
= 184 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 2440
all 3829
all 3830
* 549 593
s 3832
* 3833 5
s 3834
= 592 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 142
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3831 3849
imp 3850 89
imp 3851 89
imp 1966 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
s 720
* 903 3861
= 184 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 2692
all 3867
all 3868
s 3578
* 3870 5
s 3871
= 695 3872
imp 3873 89
all 3874
imp 3875 89
* 1 3872
+ 3877 127
= 17 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3876 3883
imp 3884 89
imp 3885 89
imp 3869 3886
imp 3887 89
imp 3888 89
imp 1966 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
subst 1399 5 2246 3384 3418
imp 541 2692
all 3899
all 3900
* 142 549
s 3902
+ 3903 1
= 3904 3086
imp 3905 89
all 3906
imp 3907 89
+ 3091 3902
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3916 89
imp 3901 3917
imp 3918 89
imp 3919 89
imp 1966 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 161 142
* 142 183
+ 2326 394
= 3931 1
+ 945 142
* 394 313
= 1 3934
= 3934 1
+ 51 17
* 142 3937
+ 51 127
* 394 3939
= 3940 1
+ 142 945
+ 1 394
= 2518 3943
spec 15 142 3384
spec 3944 945 3945
* 142 51
+ 3947 161
* 394 51
+ 3949 2326
= 3950 1
+ 142 161
+ 394 2326
= 3953 2518
= 1588 3810
spec 66 142 3384
spec 3955 17 3956
refl 3952
law 3958
subst 3954 161 945 3957 3959
+ 1 2326
= 3950 3961
spec 53 142 3384
refl 3948
law 3964
subst 3962 3947 142 3963 3965
subst 3951 3952 3942 3960 3966
* 394 246
+ 3949 1588
= 3968 3969
* 542 8
* 542 5
+ 3972 2719
= 3971 3973
all 3974
spec 74 142 3384
spec 3975 51 3976
spec 3970 17 3977
subst 3941 3948 3942 3967 3978
subst 3941 3942 3933 3946 3979
= 3934 1588
= 313 1
+ 17 51
+ 1 127
= 128 3984
spec 15 17 3384
spec 3985 51 3986
+ 127 51
= 1 3988
= 3988 1
+ 17 0
s 3991
+ 127 0
s 3993
= 3994 208
add0 17
law 3996
refl 3992
law 3998
subst 3995 3991 17 3997 3999
addS 17 0
law 4001
subst 3990 3992 183 4000 4002
refl 3983
law 4004
subst 3989 3983 183 4003 4005
subst 3982 3983 3937 3987 4006
refl 3930
law 4008
subst 3981 183 3937 4007 4009
subst 3936 3938 3933 3980 4010
subst 3935 3930 3933 4011 4009
= 3931 3943
refl 3929
law 4014
subst 4013 161 945 3957 4015
subst 3932 3933 3930 4012 4016
+ 2078 1
= 4018 2472
imp 4019 89
all 4020
imp 4021 89
+ 2477 542
= 17 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4022 4028
imp 4029 89
imp 4030 89
imp 2469 4031
imp 4032 89
imp 4033 89
imp 1966 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
= 184 903
imp 4043 89
all 4044
imp 4045 89
imp 4046 2692
all 4047
all 4048
* 3861 5
s 4050
= 695 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 127
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
imp 4064 89
imp 4049 4065
imp 4066 89
imp 4067 89
imp 1966 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
* 903 720
+ 4077 903
= 184 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 2692
all 4083
all 4084
+ 3279 720
s 4086
* 4087 5
s 4088
= 3034 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 751
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 89
imp 4085 4103
imp 4104 89
imp 4105 89
imp 1966 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4076 4114
* 5 956
s 4116
+ 4117 1
= 4118 1976
imp 4119 89
all 4120
imp 4121 89
+ 1981 4116
= 142 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 355 4130
imp 713 4131
all 4132
all 4133
imp 4134 2066
imp 4135 89
imp 4136 89
imp 1966 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
* 949 896
+ 4146 542
= 184 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 4131
all 4152
all 4153
* 896 549
+ 4155 142
s 4156
* 4157 5
s 4158
= 2328 4159
imp 4160 89
all 4161
imp 4162 89
* 1 4159
+ 4164 2326
= 17 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 4163 4170
imp 4171 89
imp 4172 89
imp 4154 4173
imp 4174 89
imp 4175 89
imp 1966 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4145 4184
all 4185
= 184 4155
imp 4187 89
all 4188
imp 4189 89
imp 4190 2440
all 4191
all 4192
* 549 394
s 4194
* 4195 5
s 4196
= 695 4197
imp 4198 89
all 4199
imp 4200 89
* 1 4197
+ 4202 127
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4201 4208
imp 4209 89
imp 4210 89
imp 4193 4211
imp 4212 89
imp 4213 89
imp 1966 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 184 4077
imp 4223 89
all 4224
imp 4225 89
imp 4226 2692
all 4227
all 4228
s 3279
* 4230 5
s 4231
= 695 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 127
= 17 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4245 89
imp 4229 4246
imp 4247 89
imp 4248 89
imp 1966 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
v n13
* 5 4258
s 4259
+ 4260 1
= 4261 1976
imp 4262 89
all 4263
imp 4264 89
+ 1981 4259
= 142 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 355 4273
imp 713 4274
all 4275
all 4276
imp 4277 2066
imp 4278 89
imp 4279 89
imp 1966 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
* 956 903
+ 4289 542
= 184 4290
imp 4291 89
all 4292
imp 4293 89
imp 4294 4274
all 4295
all 4296
+ 4077 142
s 4298
* 4299 5
s 4300
= 2328 4301
imp 4302 89
all 4303
imp 4304 89
* 1 4301
+ 4306 2326
= 17 4307
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
imp 4305 4312
imp 4313 89
imp 4314 89
imp 4297 4315
imp 4316 89
imp 4317 89
imp 1966 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4288 4326
all 4327
all 4328
imp 4257 4329
v n14
* 5 4331
s 4332
+ 4333 1
= 4334 1976
imp 4335 89
all 4336
imp 4337 89
+ 1981 4332
= 142 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 355 4346
imp 713 4347
all 4348
all 4349
imp 4350 2066
imp 4351 89
imp 4352 89
imp 1966 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 2322 4347
all 4362
all 4363
imp 4364 2346
imp 4365 89
imp 4366 89
imp 1966 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4361 4375
all 4376
all 4377
imp 4145 4378
all 4379
spec 2363 394 3384
spec 4380 161 4381
spec 4330 1 4382
imp 3786 4257
spec 4384 1 3384
mp 2245 4385 3384
mp 4222 4383 4386
spec 4186 142 4387
spec 4115 127 4388
mp 4042 4389 3384
subst 3928 3929 3930 4017 4390
subst 3897 2246 5 3898 4391
intro 4392
mp 2247 3384 3384
intro 4394
intro 4395
mp 2249 3384 4396
intro 4397
dne 4398
mp 2247 4393 4399
intro 4400
mp 2245 3384 3384
intro 4402
intro 4403
mp 2249 3384 4404
intro 4405
dne 4406
mp 2245 4401 4407
intro 4408
mp 2250 4409 3384
mp 3860 3384 4410
intro 4411
gen 4412
mp 2252 3823 4413
intro 4414
dne 4415
intro 4416
gen 4417
intro 4418
gen 4419
mp 3618 3741 4420
intro 4421
gen 4422
gen 4423
gen 4424
mp 3322 3577 4425
intro 4426
+ 1787 1
= 4428 5
imp 4429 89
all 4430
imp 4431 89
= 184 1787
imp 4433 89
all 4434
imp 4435 89
* 127 542
= 695 4437
imp 4438 89
all 4439
imp 4440 89
+ 4437 1
= 4442 5
imp 4443 89
all 4444
imp 4445 89
= 695 5
imp 4447 89
all 4448
imp 4449 89
imp 4446 4450
imp 4441 4451
= 592 17
imp 4453 89
all 4454
imp 4455 89
= 592 5
imp 4457 89
all 4458
imp 4459 89
imp 123 4460
imp 4456 4461
all 4462
* 5 142
spec 140 6 3384
spec 4463 4464 4465
spec 4452 1 4466
* 51 17
s 4468
+ 4469 1
= 4470 1787
imp 4471 89
all 4472
imp 4473 89
= 184 4469
imp 4475 89
all 4476
imp 4477 89
* 51 127
s 4479
= 695 4480
imp 4481 89
all 4482
imp 4483 89
+ 4480 1
= 4485 5
imp 4486 89
all 4487
imp 4488 89
imp 4489 4450
imp 4484 4490
spec 4463 1953 4465
spec 4491 4464 4492
= 6 1953
= 183 1
imp 4495 4450
spec 125 6 3384
spec 4496 1953 4497
+ 51 5
= 1 4469
= 4469 1
+ 5 51
= 25 42
spec 15 5 3384
spec 4503 51 4504
= 1 3983
= 3983 1
+ 5 0
s 4508
= 3992 208
add0 5
law 4511
refl 4509
law 4513
subst 4510 4508 5 4512 4514
addS 5 0
law 4516
subst 4507 4509 6 4515 4517
refl 4502
law 4519
subst 4506 4502 6 4518 4520
= 4469 208
spec 56 5 3384
refl 1953
law 4524
subst 4522 1952 5 4523 4525
subst 4501 6 4502 4521 4526
subst 4501 4502 4499 4505 4527
subst 4500 1953 4499 4528 4525
subst 4495 4502 4499 4505 4521
subst 4495 4499 1953 4529 4530
mp 4494 4498 4531
mp 4478 4493 4532
* 394 17
+ 4534 1
= 4535 1787
imp 4536 89
all 4537
imp 4538 89
= 4470 4534
imp 4540 89
all 4541
imp 4542 89
* 542 127
= 4485 4544
imp 4545 89
all 4546
imp 4547 89
+ 4544 1
= 4549 5
imp 4550 89
all 4551
imp 4552 89
imp 4553 4489
imp 4548 4554
+ 863 1
= 4556 17
imp 4557 89
all 4558
imp 4559 89
= 4556 5
imp 4561 89
all 4562
imp 4563 89
imp 123 4564
imp 4560 4565
all 4566
spec 140 1953 3384
spec 4567 761 4568
spec 4555 4464 4569
= 25 17
imp 4571 89
all 4572
imp 4573 89
= 4485 3972
imp 4575 89
all 4576
imp 4577 89
imp 136 4578
imp 523 4579
imp 2717 4580
= 846 549
imp 4582 89
all 4583
imp 4584 89
* 549 5
= 4470 4586
imp 4587 89
all 4588
imp 4589 89
imp 123 4590
imp 255 4591
imp 4585 4592
all 4593
= 4470 163
imp 4595 89
all 4596
imp 4597 89
imp 123 4598
imp 255 4599
imp 1861 4600
all 4601
all 4602
spec 1306 51 3384
spec 4603 142 4604
spec 4594 5 4605
spec 4581 5 4606
mp 2424 4607 3384
imp 2497 259
imp 713 2692
all 4610
all 4611
imp 4612 2066
imp 4613 89
imp 4614 89
imp 1966 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 259
all 4624
spec 3255 142 3384
= 246 845
imp 4627 89
all 4628
imp 4629 89
imp 1120 259
imp 4630 4631
imp 123 259
imp 255 4633
all 4634
spec 140 51 3384
spec 4635 845 4636
spec 4632 142 4637
spec 117 51 3384
mp 4630 4638 4639
mp 2424 4640 3384
mp 3260 4626 4641
spec 4625 127 4642
spec 4609 5 4643
mp 2398 4644 3384
mp 255 4608 4645
spec 107 5 3384
mp 4574 4646 4647
mp 4543 4570 4648
= 761 4464
= 4534 1
imp 4651 4553
spec 125 761 3384
spec 4652 4464 4653
spec 3955 5 3956
mp 4650 4654 4655
mp 4539 4649 4656
mp 4474 4533 4657
mp 4436 4467 4658
= 184 3861
imp 4660 89
all 4661
imp 4662 89
imp 4663 2303
all 4664
all 4665
s 2078
* 4667 5
s 4668
= 3904 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 3902
= 17 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 89
imp 4666 4683
imp 4684 89
imp 4685 89
imp 1966 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
= 246 542
imp 4695 89
all 4696
imp 4697 89
+ 593 1
= 4699 142
imp 4700 89
all 4701
imp 4702 89
s 896
= 184 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 2440
all 4709
all 4710
* 394 720
s 4712
+ 4713 1
s 2470
* 4715 5
s 4716
= 4714 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 4712
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 89
imp 4711 4731
imp 4732 89
imp 4733 89
imp 1966 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 2551 4446
imp 4742 4743
imp 4703 4744
imp 4698 4745
= 246 549
imp 4747 89
all 4748
imp 4749 89
= 4018 394
imp 4751 89
all 4752
imp 4753 89
s 903
= 184 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 2692
all 4760
all 4761
s 3861
* 4763 5
s 4764
= 592 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 142
= 17 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
imp 4778 89
imp 4762 4779
imp 4780 89
imp 4781 89
imp 1966 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 2706 123
imp 4790 4791
imp 4754 4792
imp 4750 4793
all 4794
= 246 720
imp 4796 89
all 4797
imp 4798 89
+ 2470 1
= 4800 127
imp 4801 89
all 4802
imp 4803 89
s 949
= 184 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 4131
all 4810
all 4811
s 4704
* 4813 5
s 4814
= 592 4815
imp 4816 89
all 4817
imp 4818 89
* 1 4815
+ 4820 142
= 17 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4819 4826
imp 4827 89
imp 4828 89
imp 4812 4829
imp 4830 89
imp 4831 89
imp 1966 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 2199 4131
all 4841
all 4842
imp 4843 2234
imp 4844 89
imp 4845 89
imp 1966 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 123
imp 4840 4855
imp 4804 4856
imp 4799 4857
all 4858
all 4859
= 246 896
imp 4861 89
all 4862
imp 4863 89
imp 2368 4274
all 4865
all 4866
imp 4867 2387
imp 4868 89
imp 4869 89
imp 1966 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 2199 4274
all 4879
all 4880
imp 4881 2234
imp 4882 89
imp 4883 89
imp 1966 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 123
imp 4878 4893
imp 147 4894
imp 4864 4895
all 4896
all 4897
all 4898
spec 3268 142 3384
spec 4899 313 4900
spec 4860 17 4901
spec 4795 4464 4902
spec 4746 1 4903
mp 3260 4904 4641
mp 1294 4905 3384
* 127 720
s 4907
+ 4908 1
= 4909 4717
imp 4910 89
all 4911
imp 4912 89
+ 4722 4907
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
imp 4921 89
imp 4711 4922
imp 4923 89
imp 4924 89
imp 1966 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 2497 4933
imp 2082 2692
all 4935
all 4936
* 127 896
s 4938
+ 4939 1
= 4940 2091
imp 4941 89
all 4942
imp 4943 89
+ 2096 4938
= 17 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 4937 4953
imp 4954 89
imp 4955 89
imp 1966 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4623 4964
all 4965
spec 2119 142 3384
spec 4966 127 4967
spec 4934 5 4968
mp 2398 4969 3384
mp 4694 4906 4970
mp 2412 4971 3384
mp 4432 4659 4972
intro 4973
intro 4974
intro 4975
intro 4976
gen 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 3278 4427 4982
intro 4983
imp 207 136
imp 1154 4985
spec 1347 5 3384
spec 4986 1 4987
= 2518 142
imp 4989 89
all 4990
imp 4991 89
= 4699 2472
imp 4993 89
all 4994
imp 4995 89
+ 2477 394
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
imp 2469 5005
imp 5006 89
imp 5007 89
imp 1966 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 2551 1154
imp 5016 5017
imp 4992 5018
= 2669 394
imp 5020 89
all 5021
imp 5022 89
= 592 4051
imp 5024 89
all 5025
imp 5026 89
+ 4056 142
= 17 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
imp 5035 89
imp 4049 5036
imp 5037 89
imp 5038 89
imp 1966 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 2706 944
imp 5047 5048
imp 5023 5049
all 5050
+ 549 1
= 5052 127
imp 5053 89
all 5054
imp 5055 89
= 184 949
imp 5057 89
all 5058
imp 5059 89
imp 5060 4131
all 5061
all 5062
* 4704 5
s 5064
= 592 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 142
= 17 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
imp 5078 89
imp 5063 5079
imp 5080 89
imp 5081 89
imp 1966 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 4854 944
imp 5090 5091
imp 5056 5092
all 5093
all 5094
imp 4892 944
imp 4878 5096
imp 147 5097
all 5098
all 5099
all 5100
spec 2419 142 3384
spec 5101 127 5102
spec 5095 17 5103
spec 5051 5 5104
spec 5019 1 5105
mp 147 5106 3384
mp 2398 5107 3384
mp 2412 5108 3384
mp 944 4988 5109
= 0 1
imp 5111 89
imp 259 5112
spec 204 0 3384
spec 5113 1 5114
imp 2551 259
mp 3260 4626 3384
spec 4625 17 5117
spec 5116 1 5118
mp 2412 5119 3384
mp 259 5115 5120
subst 1205 1 0 3384 3715
mp 5111 5121 5122
intro 5123
mp 207 5110 5124
intro 5125
intro 5126
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
gen 5132
gen 5133
mp 3269 4984 5134
intro 5135
imp 2195 259
all 5137
imp 3253 5138
all 5139
imp 2168 259
all 5141
ind 3253
spec 107 51 3384
subst 259 51 1 3716 5144
intro 5145
gen 5146
mp 5142 5143 5147
subst 1399 5 2246 4399 3418
spec 266 1 3384
spec 265 127 5150
imp 3786 259
spec 5152 1 3384
mp 2245 5153 4407
mp 259 5151 5154
mp 389 5155 3384
subst 259 2246 5 5149 5156
mp 255 3384 5157
intro 5158
gen 5159
mp 2252 3823 5160
intro 5161
dne 5162
intro 5163
gen 5164
intro 5165
gen 5166
mp 5140 5148 5167
intro 5168
gen 5169
mp 3256 5136 5170
intro 5171
= 592 3750
imp 5173 89
all 5174
imp 5175 89
+ 3755 142
= 17 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5176 5182
imp 5183 89
imp 5184 89
imp 3748 5185
imp 5186 89
imp 5187 89
imp 1966 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
= 8 591
imp 5197 89
all 5198
imp 5199 89
imp 5200 3239
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 298 5205
imp 5196 5206
all 5207
all 5208
imp 3248 5209
all 5210
= 592 1953
imp 5212 89
all 5213
imp 5214 89
+ 1958 142
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 3698 5224
imp 5225 89
imp 5226 89
imp 1966 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 541 2215
all 5236
all 5237
imp 5238 3227
imp 5239 89
imp 5240 89
imp 1966 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 1479 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 298 5255
imp 5235 5256
all 5257
all 5258
ind 3248
= 2 0
imp 5261 89
all 5262
imp 5263 89
imp 3709 89
imp 5264 5265
imp 5266 89
spec 5253 0 3384
spec 107 0 3384
mp 5264 3384 5269
imp 1970 2215
all 5271
all 5272
imp 5273 2157
imp 5274 89
imp 5275 89
imp 1966 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
spec 1472 1 3384
imp 5284 1203
spec 2170 17 3384
spec 5286 5 5287
mp 5235 5288 3384
subst 944 5 51 5289 3384
mp 1471 5285 5290
subst 1205 1 51 5291 3715
spec 2005 17 3384
subst 5284 51 1 5292 5293
mp 3709 5270 5294
intro 5295
mp 5267 5268 5296
intro 5297
intro 5298
intro 5299
gen 5300
gen 5301
mp 5259 5260 5302
= 17 3787
imp 5304 89
imp 3786 5305
imp 5306 89
imp 5307 89
all 5308
= 695 4669
imp 5310 89
all 5311
imp 5312 89
+ 4674 127
= 17 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
imp 5321 89
imp 4666 5322
imp 5323 89
imp 5324 89
imp 1966 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 2497 3812
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5333 5338
imp 2082 2440
all 5340
all 5341
imp 5342 2184
imp 5343 89
imp 5344 89
imp 1966 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
* 1 542
= 5 5354
imp 5355 89
imp 2751 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5353 5361
all 5362
spec 2256 127 3384
spec 5363 17 5364
spec 5339 5 5365
mp 5196 5366 3384
= 8 593
imp 5368 89
all 5369
imp 5370 89
imp 541 2440
all 5372
all 5373
= 4699 3086
imp 5375 89
all 5376
imp 5377 89
+ 3091 394
= 17 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5378 5384
imp 5385 89
imp 5386 89
imp 5374 5387
imp 5388 89
imp 5389 89
imp 1966 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5371 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
= 8 394
imp 5405 89
all 5406
imp 5407 89
imp 5408 5399
imp 5409 89
imp 5410 89
all 5411
= 592 2472
imp 5413 89
all 5414
imp 5415 89
+ 2477 142
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
imp 5424 89
imp 2469 5425
imp 5426 89
imp 5427 89
imp 1966 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
= 8 542
imp 5437 89
all 5438
imp 5439 89
imp 3901 3227
imp 5441 89
imp 5442 89
imp 1966 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5440 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 298 5457
imp 5436 5458
= 8 549
imp 5460 89
all 5461
imp 5462 89
imp 541 4131
all 5464
all 5465
imp 5466 3227
imp 5467 89
imp 5468 89
imp 1966 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5463 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 298 5483
imp 5047 5484
all 5485
spec 5486 1 3384
spec 5459 5 5487
mp 3786 5488 3384
= 70 1971
imp 5490 89
all 5491
imp 5492 89
imp 5493 944
imp 944 5493
imp 5495 89
imp 5494 5496
imp 1777 1203
imp 446 5498
all 5499
= 59 549
imp 5501 89
all 5502
imp 5503 89
imp 5504 1203
imp 298 5505
all 5506
* 17 542
= 59 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 298
imp 298 5512
imp 5514 89
imp 5513 5515
imp 5516 89
imp 5507 5517
spec 1844 1 3384
spec 1843 142 5519
spec 5518 5 5520
imp 1777 1830
all 5522
imp 5504 1811
all 5524
imp 5525 5507
spec 2965 142 3384
spec 5526 5 5527
imp 5523 2565
imp 2565 5523
imp 5530 89
imp 5529 5531
= 1 394
imp 1204 5533
imp 1777 5534
all 5535
imp 5536 89
imp 2424 5537
imp 5538 89
= 1 542
imp 1204 5540
imp 5504 5541
all 5542
imp 5543 89
imp 2717 5544
imp 5545 89
imp 5525 2763
imp 2763 5525
imp 5548 89
imp 5547 5549
imp 5550 89
imp 5546 5551
spec 3210 142 3384
spec 5552 5 5553
mp 5539 5554 3384
mp 5530 3384 3384
intro 5556
intro 5557
mp 5532 5555 5558
intro 5559
dne 5560
mp 2565 5561 3384
mp 5523 5528 5562
mp 5500 5521 5563
mp 5494 3384 3384
intro 5565
intro 5566
mp 5497 5564 5567
intro 5568
dne 5569
subst 1154 17 3787 3384 3384
mp 5493 5570 5571
mp 944 5489 5572
= 8 2078
imp 5574 89
all 5575
imp 5576 89
= 4018 3086
imp 5578 89
all 5579
imp 5580 89
+ 3091 542
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5581 5587
imp 5588 89
imp 5589 89
imp 3901 5590
imp 5591 89
imp 5592 89
imp 1966 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
imp 5577 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
spec 5605 1 3384
= 2518 593
imp 5609 89
all 5610
imp 5611 89
= 25 542
imp 5613 89
all 5614
imp 5615 89
= 2669 5
imp 5617 89
all 5618
imp 5619 89
imp 5620 123
imp 5616 5621
spec 140 1 3384
spec 139 142 5623
spec 5622 591 5624
mp 5408 5625 3384
spec 117 142 3384
mp 5612 5626 5627
mp 5371 3384 5628
mp 5398 5629 3384
intro 5630
mp 5401 5608 5631
intro 5632
intro 5633
mp 5398 3384 3384
intro 5635
intro 5636
mp 5409 3384 5637
intro 5638
dne 5639
mp 5398 5634 5640
intro 5641
mp 5408 3384 3384
intro 5643
intro 5644
mp 5409 3384 5645
intro 5646
dne 5647
mp 5408 5642 5648
intro 5649
mp 5410 5650 3384
mp 5607 3384 5651
intro 5652
gen 5653
mp 5412 5573 5654
intro 5655
dne 5656
mp 5404 3384 5657
intro 5658
= 8 2470
imp 5660 89
all 5661
imp 5662 89
= 4800 3086
imp 5664 89
all 5665
imp 5666 89
+ 3091 549
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 5466 5676
imp 5677 89
imp 5678 89
imp 1966 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5663 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5466 5387
imp 5694 89
imp 5695 89
imp 1966 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5463 5705
imp 5706 89
imp 5707 89
all 5708
= 4699 4051
imp 5710 89
all 5711
imp 5712 89
+ 4056 394
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 89
imp 4049 5722
imp 5723 89
imp 5724 89
imp 1966 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
= 4018 5065
imp 5734 89
all 5735
imp 5736 89
+ 5070 542
= 17 5738
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
imp 5737 5743
imp 5744 89
imp 5745 89
imp 5063 5746
imp 5747 89
imp 5748 89
imp 1966 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
= 8 720
imp 5758 89
all 5759
imp 5760 89
imp 541 4274
all 5762
all 5763
imp 5764 3227
imp 5765 89
imp 5766 89
imp 1966 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5761 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 527 5781
imp 5757 5782
= 184 956
imp 5784 89
all 5785
imp 5786 89
imp 5787 4274
all 5788
all 5789
* 4755 5
s 5791
= 592 5792
imp 5793 89
all 5794
imp 5795 89
* 1 5792
+ 5797 142
= 17 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
imp 5805 89
imp 5790 5806
imp 5807 89
imp 5808 89
imp 1966 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
= 8 896
imp 5818 89
all 5819
imp 5820 89
imp 541 4347
all 5822
all 5823
imp 5824 3227
imp 5825 89
imp 5826 89
imp 1966 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5821 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 298 5841
imp 5817 5842
all 5843
spec 5844 17 3384
spec 5783 5 5845
mp 5733 5846 3384
spec 2846 1 3384
= 549 208
imp 5849 89
all 5850
= 542 0
imp 5852 89
spec 213 542 3384
= 0 542
spec 5113 542 5114
spec 4632 542 4637
mp 4630 5857 4639
= 59 720
imp 5859 89
all 5860
imp 5861 89
= 1 549
imp 1204 5863
imp 5862 5864
all 5865
imp 5866 89
imp 4585 5867
mp 4585 3384 3384
intro 5869
intro 5870
mp 5868 3384 5871
intro 5872
dne 5873
mp 4585 5858 5874
mp 4750 5856 5875
refl 542
law 5877
subst 5863 542 0 3384 5878
mp 5855 5876 5879
intro 5880
mp 5853 5854 5881
= 69 127
* 69 208
* 127 208
= 5884 5885
* 378 208
* 142 208
= 5887 5888
= 378 142
imp 5889 5890
* 751 208
= 5892 236
= 751 5
imp 5893 5894
all 5895
spec 244 69 3384
spec 5896 127 5897
spec 5891 1 5898
= 1751 1620
* 378 720
= 5901 1
* 549 17
* 5903 5
* 127 549
* 720 127
* 5906 17
= 5907 1
= 542 1
refl 5905
law 5910
subst 5909 5905 5905 5911 3384
subst 4651 394 5905 5912 3384
= 2552 4534
= 1 5906
refl 5903
law 5916
subst 5915 5903 142 3384 5917
refl 761
law 5919
subst 5914 142 5903 5918 5920
subst 5908 761 5905 5913 5921
* 17 549
* 5 5923
= 1 5907
* 5923 5
* 4907 17
= 5927 1
* 17 2047
* 17 720
* 127 5930
= 5931 1
* 1069 549
* 929 1
* 17 268
= 5934 5935
* 163 1
* 127 59
= 5937 5938
all 5939
spec 86 5 3384
spec 5940 17 5941
spec 5936 549 5942
* 69 549
* 1 720
= 5901 5945
= 268 2246
spec 66 17 3384
spec 5947 5 5948
refl 5944
law 5950
subst 5946 69 1069 5949 5951
= 1 5901
* 127 70
= 1751 5954
* 761 1
* 142 59
= 5956 5957
all 5958
spec 86 17 3384
spec 5959 5 5960
spec 5955 549 5961
subst 5953 5944 5929 5962 5951
subst 5932 5944 5933 5952 5963
subst 5932 5933 5924 5943 5964
* 17 4586
* 720 17
* 127 5967
= 5968 268
* 720 1
= 5970 5945
spec 66 549 3384
spec 5971 5 5972
refl 5966
law 5974
subst 5969 4586 2047 5973 5975
* 4907 1
* 127 5970
= 5977 5978
spec 5959 549 5960
spec 5979 5 5980
subst 5928 5966 5929 5976 5981
subst 5928 5929 5924 5965 5982
= 5907 2552
spec 5971 17 5972
refl 5904
law 5986
subst 5984 5903 5923 5985 5987
subst 5908 5926 5924 5983 5988
subst 5925 5904 5924 5989 5987
subst 5902 5933 5924 5943 5952
subst 5902 5924 5904 5990 5991
subst 5902 5904 5905 5922 5992
subst 5900 549 208 3384 5993
mp 5886 5899 5994
mp 5883 3384 5995
intro 5996
gen 5997
mp 5851 5882 5998
intro 5999
dne 6000
mp 295 5848 6001
intro 6002
mp 2848 5847 6003
= 8 3861
imp 6005 89
all 6006
imp 6007 89
+ 3861 1
= 6009 3086
imp 6010 89
all 6011
imp 6012 89
+ 3091 720
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
imp 6021 89
imp 5764 6022
imp 6023 89
imp 6024 89
imp 1966 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6008 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
= 7 2470
imp 6040 89
all 6041
imp 6042 89
= 184 593
imp 6044 89
all 6045
imp 6046 89
imp 6047 4131
all 6048
all 6049
* 1072 5
s 6051
= 4800 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 549
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6050 6066
imp 6067 89
imp 6068 89
imp 1966 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6043 6078
imp 6079 89
spec 6037 208 3384
spec 190 1 3384
spec 189 542 6082
mp 5463 6083 3384
mp 6043 3384 6084
imp 2082 4274
all 6086
all 6087
imp 6088 2184
imp 6089 89
imp 6090 89
imp 1966 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
= 4907 1
subst 5915 5903 5923 5985 5917
subst 6100 5903 142 3384 6101
* 127 949
s 6103
+ 6104 1
= 6105 2091
imp 6106 89
all 6107
imp 6108 89
+ 2096 6103
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6109 6115
imp 6116 89
imp 6117 89
imp 6088 6118
imp 6119 89
imp 6120 89
imp 1966 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 4288 6129
imp 2082 4347
all 6131
all 6132
* 127 956
s 6134
+ 6135 1
= 6136 2091
imp 6137 89
all 6138
imp 6139 89
+ 2096 6134
= 17 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6148 89
imp 6133 6149
imp 6150 89
imp 6151 89
imp 1966 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 4361 6160
all 6161
spec 2119 549 3384
spec 6162 1 6163
spec 6130 17 6164
mp 5704 6165 3384
subst 6099 5923 142 6102 6166
mp 6077 6085 6167
intro 6168
mp 6080 6081 6169
intro 6170
intro 6171
mp 5704 3384 3384
intro 6173
intro 6174
mp 5706 3384 6175
intro 6176
dne 6177
mp 5704 6172 6178
intro 6179
mp 5463 3384 3384
intro 6181
intro 6182
mp 5706 3384 6183
intro 6184
dne 6185
mp 5463 6180 6186
intro 6187
mp 5707 6188 3384
mp 6039 3384 6189
intro 6190
gen 6191
mp 5709 6004 6192
intro 6193
dne 6194
mp 5693 3384 6195
intro 6196
gen 6197
mp 1772 3384 6198
intro 6199
dne 6200
mp 5607 3384 6201
intro 6202
gen 6203
mp 2563 3384 6204
intro 6205
dne 6206
mp 5404 3384 6207
intro 6208
mp 2565 5659 6209
intro 6210
dne 6211
intro 6212
mp 5304 3384 3384
intro 6214
intro 6215
mp 5306 3384 6216
intro 6217
dne 6218
mp 5304 6213 6219
intro 6220
mp 3786 3384 3384
intro 6222
intro 6223
mp 5306 3384 6224
intro 6225
dne 6226
mp 3786 6221 6227
intro 6228
mp 5307 6229 3384
mp 5404 3384 6230
intro 6231
gen 6232
mp 5309 5367 6233
intro 6234
dne 6235
intro 6236
intro 6237
gen 6238
gen 6239
intro 6240
gen 6241
mp 5211 5303 6242
intro 6243
gen 6244
mp 3251 5172 6245
intro 6246
intro 3427
mp 3204 3384 6248
mp 272 3384 3469
intro 6250
dne 6251
intro 6252
intro 6253
gen 6254
intro 6255
mp 3205 6249 6256
intro 6257
intro 6258
gen 6259
gen 6260
mp 3211 6247 6261
intro 6262
intro 3384
gen 6264
gen 6265
mp 3202 6263 6266
intro 6267
spec 196 0 3384
spec 4635 1 4636
spec 4634 0 6270
mp 259 6271 3384
subst 123 5 0 3384 3384
mp 1479 6272 6273
mp 2820 6269 6274
intro 6275
intro 6276
intro 6277
gen 6278
gen 6279
mp 3157 6268 6280
intro 6281
imp 5112 259
imp 112 6283
spec 225 0 3384
spec 6284 1 6285
spec 112 1 3384
mp 112 6286 6287
= 48 17
imp 6289 89
all 6290
imp 6291 89
spec 1338 5 3384
subst 446 1 0 3384 3384
mp 6292 6293 6294
mp 781 3384 6295
intro 6296
refl 0
law 6298
subst 206 0 1 3384 6299
mp 206 6297 6300
intro 6301
mp 5112 6288 6302
mp 259 3384 6303
spec 1347 1 3384
spec 1346 5 6305
mp 298 6306 3384
mp 1340 6307 3384
mp 219 6304 6308
intro 6309
intro 6310
intro 6311
gen 6312
gen 6313
mp 3153 6282 6314
intro 6315
mp 2952 3384 3384
mp 2990 3384 3384
mp 2997 3384 3384
mp 2963 3384 3384
mp 2966 3384 3384
mp 3001 3384 3384
mp 3065 3384 3384
mp 3112 3384 3384
mp 3146 3384 3384
mp 1159 3384 3384
mp 98 3384 3384
mp 2171 6327 3384
intro 6328
mp 3160 3548 6329
intro 6330
mp 3163 3547 6331
intro 6332
mp 3166 3546 6333
intro 6334
mp 3169 6326 6335
intro 6336
mp 3172 6325 6337
intro 6338
mp 3175 6324 6339
intro 6340
mp 3178 6323 6341
intro 6342
mp 3181 6322 6343
intro 6344
mp 3184 6321 6345
intro 6346
mp 3187 6320 6347
intro 6348
mp 3190 6319 6349
intro 6350
mp 3193 6318 6351
intro 6352
mp 3196 6317 6353
intro 6354
mp 3199 6316 6355
intro 6356
spec 97 1 3384
gen 6358
mp 98 6357 6359
intro 6360
mp 3157 6361 6280
intro 6362
mp 3153 6363 6314
intro 6364
imp 3116 2141
all 6366
all 6367
imp 6368 3134
imp 6369 89
imp 6370 89
imp 1966 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
spec 56 1 3384
* 127 142
s 6381
+ 6382 1
= 6383 3120
imp 6384 89
all 6385
imp 6386 89
+ 3125 6381
= 17 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 6395 89
imp 6368 6396
imp 6397 89
imp 6398 89
imp 1966 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 2168 6407
spec 2119 1 3384
spec 2118 0 6409
spec 6408 51 6410
spec 2005 1 3384
mp 2005 6411 6412
subst 6379 55 1 6380 6413
gen 6414
mp 3146 6365 6415
intro 6416
imp 6047 3081
all 6418
all 6419
= 846 6052
imp 6421 89
all 6422
imp 6423 89
+ 6057 51
= 17 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6424 6430
imp 6431 89
imp 6432 89
imp 6420 6433
imp 6434 89
imp 6435 89
imp 1966 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 3111 6444
all 6445
imp 1970 3081
all 6447
all 6448
imp 6449 1994
imp 6450 89
imp 6451 89
imp 1966 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
ind 3111
spec 2005 51 3384
mp 6460 6461 6462
imp 2082 3081
all 6464
all 6465
imp 6466 2184
imp 6467 89
imp 6468 89
imp 1966 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
spec 56 51 3384
imp 713 3081
all 6479
all 6480
imp 6481 2066
imp 6482 89
imp 6483 89
imp 1966 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
* 127 51
s 6493
+ 6494 1
= 6495 2091
imp 6496 89
all 6497
imp 6498 89
+ 2096 6493
= 17 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 6499 6505
imp 6506 89
imp 6507 89
imp 6466 6508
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
imp 6492 6519
all 6520
spec 2119 51 3384
spec 6521 1 6522
spec 6520 51 6523
mp 3111 6524 3384
subst 6477 1233 51 6478 6525
intro 6526
gen 6527
mp 6446 6463 6528
mp 3112 6417 6529
intro 6530
imp 3745 2303
all 6532
all 6533
imp 6534 5185
imp 6535 89
imp 6536 89
imp 1966 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 3745 3029
all 6546
all 6547
= 3034 3750
imp 6549 89
all 6550
imp 6551 89
+ 3755 751
= 17 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6552 6558
imp 6559 89
imp 6560 89
imp 6548 6561
imp 6562 89
imp 6563 89
imp 1966 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 3775 6572
imp 6545 6573
all 6574
all 6575
imp 3062 6576
all 6577
imp 5273 5224
imp 6579 89
imp 6580 89
imp 1966 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
* 720 549
* 5 6590
s 6591
+ 6592 1
= 6593 1976
imp 6594 89
all 6595
imp 6596 89
+ 1981 6591
= 142 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 355 6605
imp 1970 6606
all 6607
all 6608
= 3034 1953
imp 6610 89
all 6611
imp 6612 89
+ 1958 751
= 17 6614
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
imp 6613 6619
imp 6620 89
imp 6621 89
imp 6609 6622
imp 6623 89
imp 6624 89
imp 1966 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 3709 6633
imp 6589 6634
all 6635
all 6636
ind 3062
imp 1970 3029
all 6639
all 6640
imp 6641 2157
imp 6642 89
imp 6643 89
imp 1966 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
= 1 69
= 64 51
imp 1970 2303
all 6655
all 6656
imp 6657 2157
imp 6658 89
imp 6659 89
imp 1966 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 1203
spec 2170 127 3384
spec 6669 5 6670
mp 6589 6671 3384
subst 1399 5 51 6672 3418
= 55 51
spec 5286 1 5287
mp 3709 6675 3384
subst 1205 1 51 6676 3715
subst 6674 51 1 6677 6478
subst 6654 51 5 6673 6678
refl 59
law 6680
subst 6653 59 51 6679 6681
spec 2005 378 3384
subst 6652 51 59 6682 6683
intro 6684
intro 6685
gen 6686
gen 6687
mp 6637 6638 6688
= 17 3810
imp 6690 89
imp 2551 6691
imp 6692 89
imp 6693 89
all 6694
imp 4663 2440
all 6696
all 6697
imp 6698 5322
imp 6699 89
imp 6700 89
imp 1966 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
all 6707
imp 6708 89
imp 2706 5356
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6709 6714
imp 4937 2184
imp 6716 89
imp 6717 89
imp 1966 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
* 1 549
= 5 6727
imp 6728 89
imp 4854 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6726 6734
all 6735
spec 2256 142 3384
spec 6736 17 6737
spec 6715 5 6738
mp 6545 6739 3384
* 903 896
* 5 6741
s 6742
+ 6743 1
= 6744 1976
imp 6745 89
all 6746
imp 6747 89
+ 1981 6742
= 142 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 355 6756
imp 4663 6757
all 6758
all 6759
s 2971
+ 6761 1
= 6762 4669
imp 6763 89
all 6764
imp 6765 89
+ 4674 2971
= 17 6767
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
imp 6766 6772
imp 6773 89
imp 6774 89
imp 6760 6775
imp 6776 89
imp 6777 89
imp 1966 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 2497 6691
imp 6787 89
imp 6788 89
all 6789
= 592 4669
imp 6791 89
all 6792
imp 6793 89
+ 4674 142
= 17 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6802 89
imp 4666 6803
imp 6804 89
imp 6805 89
imp 1966 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
= 695 4717
imp 6815 89
all 6816
imp 6817 89
+ 4722 127
= 17 6819
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 6818 6824
imp 6825 89
imp 6826 89
imp 4711 6827
imp 6828 89
imp 6829 89
imp 1966 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 4076 5356
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6838 6843
spec 6736 127 6737
spec 6844 5 6845
mp 6814 6846 3384
* 949 903
* 5 6848
s 6849
+ 6850 1
= 6851 1976
imp 6852 89
all 6853
imp 6854 89
+ 1981 6849
= 142 6856
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6855 6861
imp 6862 89
imp 355 6863
imp 4708 6864
all 6865
all 6866
* 542 394
s 6868
+ 6869 1
= 6870 4717
imp 6871 89
all 6872
imp 6873 89
+ 4722 6868
= 17 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 89
imp 6867 6883
imp 6884 89
imp 6885 89
imp 1966 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
* 956 949
* 5 6895
s 6896
+ 6897 1
= 6898 1976
imp 6899 89
all 6900
imp 6901 89
+ 1981 6896
= 142 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 6902 6908
imp 6909 89
imp 355 6910
imp 4759 6911
all 6912
all 6913
= 695 4765
imp 6915 89
all 6916
imp 6917 89
+ 4770 127
= 17 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6918 6924
imp 6925 89
imp 6926 89
imp 6914 6927
imp 6928 89
imp 6929 89
imp 1966 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
* 59 6868
= 1 751
* 549 542
* 69 6941
= 2246 6942
refl 127
law 6944
subst 3506 127 2126 3384 6945
* 5923 1
= 6947 6942
subst 1501 17 3810 3384 3453
* 5923 2126
= 6950 1
* 394 542
* 5 6952
* 1 6953
= 1 6942
= 6942 1
* 64 6952
* 1069 1
* 5 70
= 6958 6959
spec 86 1 3384
spec 85 5 6961
spec 6960 6952 6962
* 64 6868
* 1069 6941
= 6965 6958
* 549 1
= 6967 6727
spec 66 542 3384
spec 6968 394 6969
refl 6964
law 6971
subst 6966 6868 6952 6970 6972
* 1 6941
= 6942 6974
= 70 2552
spec 66 5 3384
spec 6976 1 6977
refl 6939
law 6979
subst 6975 59 64 6978 6980
subst 6956 6964 6957 6973 6981
subst 6956 6957 6954 6963 6982
subst 6955 6939 6954 6983 6980
* 1 6952
* 5 6985
* 542 549
* 5 6987
* 17 6988
= 6989 1
* 59 6952
* 69 6987
* 1 6987
= 6992 6993
refl 6991
law 6995
subst 6994 59 64 6978 6996
= 1 6992
spec 5940 1 5941
spec 84 6952 6999
subst 6998 6991 6986 7000 6996
subst 6990 6991 6957 6997 7001
subst 6990 6957 6954 6963 7002
* 542 3810
* 5 7004
* 549 2126
* 17 7006
= 7007 70
= 7006 1
* 1 6868
* 5 6941
= 7011 59
refl 7010
law 7013
subst 7012 6868 6952 6970 7014
* 5354 394
* 2047 1
* 5 6967
= 7017 7018
spec 85 542 6961
spec 7019 394 7020
* 2719 394
* 4586 542
= 7023 5354
spec 6968 1 6969
refl 7022
law 7026
subst 7024 2719 5354 7025 7027
= 1 7023
* 4586 1
* 549 59
= 7030 7031
* 720 5
* 7033 1
* 720 59
= 7034 7035
all 7036
spec 86 542 3384
spec 7037 1 7038
spec 7032 394 7039
subst 7029 7022 7004 7040 7027
subst 7009 7022 7016 7028 7041
subst 7009 7016 7010 7021 7042
subst 7009 7010 6985 7015 7043
refl 7005
law 7045
subst 7008 7004 6985 7044 7046
* 17 6967
= 6947 7048
spec 5940 542 5941
spec 7049 3810 7050
subst 6951 7005 6986 7047 7051
subst 6951 6986 6954 7003 7052
subst 6951 6954 6939 6984 7053
subst 6948 3810 17 6949 7054
subst 6943 2126 127 6946 7055
refl 378
law 7057
subst 6940 378 6939 7056 7058
imp 2466 6864
all 7060
all 7061
= 3034 2472
imp 7063 89
all 7064
imp 7065 89
+ 2477 751
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 89
imp 7062 7075
imp 7076 89
imp 7077 89
imp 1966 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 4046 6911
all 7087
all 7088
imp 7089 4065
imp 7090 89
imp 7091 89
imp 1966 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
* 127 6741
s 7101
+ 7102 1
= 7103 4765
imp 7104 89
all 7105
imp 7106 89
+ 4770 7101
= 17 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7107 7113
imp 7114 89
imp 7115 89
imp 6914 7116
imp 7117 89
imp 7118 89
imp 1966 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7100 7127
* 4258 956
* 5 7129
s 7130
+ 7131 1
= 7132 1976
imp 7133 89
all 7134
imp 7135 89
+ 1981 7130
= 142 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7136 7142
imp 7143 89
imp 355 7144
imp 713 7145
all 7146
all 7147
imp 7148 2066
imp 7149 89
imp 7150 89
imp 1966 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 2082 7145
all 7160
all 7161
* 127 6848
s 7163
+ 7164 1
= 7165 2091
imp 7166 89
all 7167
imp 7168 89
+ 2096 7163
= 17 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
imp 7177 89
imp 7162 7178
imp 7179 89
imp 7180 89
imp 1966 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7159 7189
all 7190
spec 2119 6868 3384
spec 7191 142 7192
spec 7128 59 7193
imp 2695 5425
imp 7195 89
imp 7196 89
imp 1966 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 4046 4131
all 7206
all 7207
imp 7208 5722
imp 7209 89
imp 7210 89
imp 1966 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
= 2328 4051
imp 7220 89
all 7221
imp 7222 89
+ 4056 2326
= 17 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7223 7229
imp 7230 89
imp 7231 89
imp 7089 7232
imp 7233 89
imp 7234 89
imp 1966 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 4076 7243
imp 7219 7244
imp 5060 4274
all 7246
all 7247
imp 7248 5079
imp 7249 89
imp 7250 89
imp 1966 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
= 695 5065
imp 7260 89
all 7261
imp 7262 89
+ 5070 127
= 17 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
imp 7271 89
imp 5063 7272
imp 7273 89
imp 7274 89
imp 1966 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
imp 7282 89
imp 5060 7145
all 7284
all 7285
= 3034 5065
imp 7287 89
all 7288
imp 7289 89
+ 5070 751
= 17 7291
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 7290 7296
imp 7297 89
imp 7298 89
imp 7286 7299
imp 7300 89
imp 7301 89
imp 1966 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7283 7310
imp 7259 7311
all 7312
spec 7313 5 3384
spec 7245 1 7314
mp 7205 7315 3384
mp 2497 7316 3384
mp 7086 7194 7317
subst 6938 6939 378 7059 7318
intro 7319
mp 6690 3384 3384
intro 7321
intro 7322
mp 6787 3384 7323
intro 7324
dne 7325
mp 6690 7320 7326
intro 7327
mp 2497 3384 3384
intro 7329
intro 7330
mp 6787 3384 7331
intro 7332
dne 7333
mp 2497 7328 7334
intro 7335
mp 6788 7336 3384
mp 6894 3384 7337
intro 7338
gen 7339
mp 6790 6847 7340
intro 7341
dne 7342
intro 7343
mp 6692 3384 7323
intro 7345
dne 7346
mp 6690 7344 7347
intro 7348
mp 2551 3384 3384
intro 7350
intro 7351
mp 6692 3384 7352
intro 7353
dne 7354
mp 2551 7349 7355
intro 7356
mp 6693 7357 3384
mp 6786 3384 7358
intro 7359
gen 7360
mp 6695 6740 7361
intro 7362
dne 7363
intro 7364
intro 7365
gen 7366
gen 7367
intro 7368
gen 7369
mp 6578 6689 7370
gen 7371
gen 7372
mp 3065 6531 7373
intro 7374
mp 1543 3384 3384
intro 7376
intro 7377
mp 1545 3384 7378
intro 7379
dne 7380
mp 298 3384 3384
intro 7382
intro 7383
mp 1542 7381 7384
intro 7385
dne 7386
intro 7387
gen 7388
gen 7389
gen 7390
mp 3001 7375 7391
intro 7392
spec 2910 1 3384
mp 527 7394 3384
imp 2844 2869
spec 1158 1 3384
spec 1157 17 7397
spec 7396 5 7398
mp 446 7399 3384
mp 272 7400 3384
mp 298 7395 7401
intro 7402
intro 7403
gen 7404
intro 7405
intro 7406
gen 7407
gen 7408
gen 7409
mp 2997 7393 7410
intro 7411
= 268 751
imp 7413 89
all 7414
imp 7415 89
imp 446 527
imp 2975 7417
all 7418
imp 7419 89
imp 272 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
= 70 2971
imp 7426 89
all 7427
imp 7428 89
= 59 6868
imp 7430 89
all 7431
imp 7432 89
imp 7433 2849
all 7434
imp 7435 89
imp 2848 7436
imp 7437 89
imp 7438 89
imp 7429 7439
imp 7440 89
imp 7433 1547
all 7442
imp 7443 89
imp 446 7444
imp 7445 89
imp 7446 89
imp 2975 7447
imp 7448 89
imp 7449 119
imp 7441 7450
= 70 6868
imp 7452 89
all 7453
imp 7454 89
= 59 6941
imp 7456 89
all 7457
imp 7458 89
imp 7459 2923
all 7460
imp 7461 89
imp 2844 7462
imp 7463 89
imp 7464 89
imp 7455 7465
imp 7466 89
imp 7459 1655
all 7468
imp 7469 89
imp 527 7470
imp 7471 89
imp 7472 89
imp 7433 7473
imp 7474 89
imp 7475 119
imp 7467 7476
all 7477
= 70 6941
imp 7479 89
all 7480
imp 7481 89
= 59 6590
imp 7483 89
all 7484
imp 7485 89
imp 7486 2849
all 7487
imp 7488 89
imp 2848 7489
imp 7490 89
imp 7491 89
imp 7482 7492
imp 7493 89
imp 7486 1547
all 7495
imp 7496 89
imp 446 7497
imp 7498 89
imp 7499 89
imp 7459 7500
imp 7501 89
imp 7502 119
imp 7494 7503
all 7504
all 7505
spec 2957 378 3384
spec 7506 5 7507
spec 7478 1 7508
spec 7451 17 7509
mp 2983 7510 3384
= 929 378
spec 7414 127 3384
= 1620 3787
spec 66 127 3384
spec 7514 17 7515
subst 6940 378 929 7516 7058
mp 7512 7513 7517
intro 7518
mp 7416 3384 7519
mp 272 3384 3384
* 142 394
= 59 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 527
imp 527 7526
imp 7528 89
imp 7527 7529
imp 298 5498
all 7531
= 59 6952
imp 7533 89
all 7534
imp 7535 89
imp 7536 398
imp 398 7536
imp 7538 89
imp 7537 7539
imp 7540 89
imp 5507 7541
* 542 17
= 59 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 1777
imp 1777 7547
imp 7549 89
imp 7548 7550
imp 7551 89
imp 1832 7552
all 7553
spec 1844 127 3384
spec 7554 142 7555
spec 7542 1 7556
imp 527 5498
all 7558
imp 398 1811
all 7560
imp 7561 1813
imp 2844 7562
spec 2962 1 3384
spec 2961 17 7564
spec 7563 142 7565
mp 446 7566 3384
imp 1777 1846
all 7568
spec 5526 17 5527
mp 7569 7570 3384
mp 7559 7567 7571
mp 7532 7557 7572
mp 7527 3384 3384
intro 7574
intro 7575
mp 7530 7573 7576
intro 7577
dne 7578
spec 3955 127 3956
subst 944 751 6381 7580 3384
mp 7526 7579 7581
intro 7582
intro 7583
gen 7584
mp 7419 7521 7585
intro 7586
mp 7422 7520 7587
intro 7588
mp 7425 7511 7589
intro 7590
gen 7591
intro 7592
intro 7593
gen 7594
gen 7595
gen 7596
mp 2990 7412 7597
intro 7598
spec 2991 1 3384
mp 446 7600 3384
mp 298 7601 3384
intro 7602
intro 7603
gen 7604
intro 7605
gen 7606
gen 7607
mp 2966 7599 7608
intro 7609
imp 2461 944
imp 2922 7611
spec 1157 127 7397
spec 7612 17 7613
mp 527 7614 3384
mp 1645 7615 3384
mp 446 7600 7616
mp 298 7617 3384
intro 7618
intro 7619
gen 7620
intro 7621
intro 7622
gen 7623
gen 7624
gen 7625
mp 2963 7610 7626
intro 7627
imp 446 768
imp 1154 7629
spec 1466 5 3384
spec 7630 1 7631
mp 1732 3384 3384
intro 7633
intro 7634
mp 1734 3384 7635
intro 7636
dne 7637
mp 1729 3384 3384
intro 7639
intro 7640
mp 1731 7638 7641
intro 7642
dne 7643
spec 1728 5 7644
mp 2844 3384 3384
intro 7646
intro 7647
mp 2856 3384 7648
intro 7649
dne 7650
mp 2844 7645 7651
mp 2854 3384 3384
intro 7653
intro 7654
mp 2856 3384 7655
intro 7656
dne 7657
mp 2848 3384 3384
intro 7659
intro 7660
mp 2853 7658 7661
intro 7662
dne 7663
mp 2848 7652 7664
mp 944 7632 7665
mp 2851 3384 3384
intro 7667
intro 7668
mp 2853 7658 7669
intro 7670
dne 7671
spec 2850 1 7672
mp 527 3384 3384
intro 7674
intro 7675
mp 1734 3384 7676
intro 7677
dne 7678
mp 527 7673 7679
mp 446 3384 3384
intro 7681
intro 7682
mp 1731 7638 7683
intro 7684
dne 7685
mp 446 7680 7686
mp 298 7666 7687
intro 7688
intro 7689
gen 7690
gen 7691
gen 7692
gen 7693
mp 2958 7628 7694
intro 7695
imp 1735 89
all 7697
imp 1777 1538
all 7699
imp 7700 89
imp 298 7701
imp 7702 89
imp 7703 89
imp 398 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
spec 1749 17 3384
spec 7709 5 7710
= 1620 378
imp 7712 89
all 7713
imp 7714 89
imp 2939 89
all 7716
imp 5504 1538
all 7718
imp 7719 89
imp 298 7720
imp 7721 89
imp 7722 89
imp 1777 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
spec 1749 127 3384
spec 7728 5 7729
= 1588 751
imp 7731 89
all 7732
imp 7733 89
= 268 542
imp 7735 89
all 7736
imp 7737 89
imp 1777 527
imp 5504 7739
all 7740
imp 7741 89
imp 1769 7742
imp 7743 89
imp 7744 89
imp 7738 7745
imp 7746 89
imp 5504 1655
all 7748
imp 7749 89
imp 527 7750
imp 7751 89
imp 7752 89
imp 1777 7753
imp 7754 89
imp 7755 2919
imp 7747 7756
= 70 549
imp 7758 89
all 7759
imp 7760 89
= 70 542
imp 7762 89
all 7763
imp 7764 89
imp 5504 446
imp 5862 7766
all 7767
imp 7768 89
imp 7765 7769
imp 7770 89
imp 7771 89
imp 7761 7772
imp 7773 89
imp 1777 298
imp 5862 7775
all 7776
imp 7777 89
imp 398 7778
imp 7779 89
imp 7780 89
imp 5504 7781
imp 7782 89
imp 7783 1774
imp 7774 7784
all 7785
spec 7786 5 3384
spec 7757 1 7787
mp 2931 7788 3384
mp 2939 7789 3384
= 5934 751
imp 7791 89
all 7792
imp 7793 89
= 82 929
imp 7795 89
all 7796
imp 7797 89
= 1751 6381
imp 7799 89
all 7800
imp 7801 89
* 6381 1
= 7803 5
imp 7804 89
all 7805
imp 7806 89
imp 7807 2895
imp 7802 7808
* 751 1
= 7810 17
imp 7811 89
all 7812
imp 7813 89
= 7810 5
imp 7815 89
all 7816
imp 7817 89
imp 944 7818
imp 7814 7819
all 7820
spec 1158 59 3384
spec 7821 1069 7822
spec 7809 378 7823
* 161 1
= 7825 761
imp 7826 89
all 7827
imp 7828 89
imp 944 7829
all 7830
spec 1758 5 3384
spec 7831 1 7832
spec 1756 17 7833
mp 2936 3384 3384
intro 7835
intro 7836
mp 2938 3384 7837
intro 7838
dne 7839
mp 2935 7840 7683
intro 7841
dne 7842
mp 446 7834 7843
mp 7798 7824 7844
mp 2928 3384 3384
intro 7846
intro 7847
mp 2930 3384 7848
intro 7849
dne 7850
mp 2927 7851 7648
intro 7852
dne 7853
= 7803 2971
imp 7855 89
all 7856
imp 7857 89
spec 7856 1 3384
* 6381 5
= 7860 1
* 70 127
* 163 142
= 7863 3787
refl 7862
law 7865
subst 7864 70 142 3384 7866
* 1 929
= 1 7863
= 7863 1
* 2552 127
* 5 127
* 7872 1
* 5 268
= 7873 7874
spec 85 17 6961
spec 7875 127 7876
spec 5947 1 5948
subst 7864 70 2552 7878 7866
subst 7870 7871 7868 7877 7879
subst 7869 7862 7868 7880 7866
* 17 2246
* 127 4464
= 7883 1
spec 5959 1 5960
spec 5939 127 7885
subst 7869 7862 7882 7886 7866
subst 7884 7862 7871 7879 7887
subst 7884 7871 7868 7877 7888
* 127 761
= 7890 268
spec 7514 1 7515
refl 5935
law 7893
subst 7891 268 2246 7892 7894
* 127 1620
= 7803 7896
spec 5959 127 5960
spec 7897 1 7898
subst 7861 5935 7882 7895 7899
subst 7861 7882 7868 7889 7900
subst 7861 7868 7862 7881 7901
subst 7861 7862 751 7867 7902
mp 7791 7859 7903
intro 7904
mp 7858 3384 7905
intro 7906
gen 7907
mp 2843 7854 7908
intro 7909
dne 7910
mp 7794 7845 7911
subst 2975 59 142 7790 7912
mp 7734 3384 7913
intro 7914
gen 7915
mp 7717 7730 7916
intro 7917
dne 7918
mp 7715 3384 7919
intro 7920
gen 7921
mp 7698 7711 7922
intro 7923
dne 7924
intro 7925
mp 2944 3384 7926
= 1588 69
imp 7928 89
all 7929
imp 7930 89
= 82 394
imp 7932 89
all 7933
imp 7934 89
= 69 1
imp 1836 7936
imp 2895 7937
spec 1466 59 3384
spec 7938 142 7939
= 268 163
imp 7941 89
all 7942
imp 7943 89
= 59 163
imp 7945 89
all 7946
imp 7947 89
= 7825 5
imp 7949 89
all 7950
imp 7951 89
imp 944 7952
imp 2602 7953
all 7954
imp 7955 89
imp 7948 7956
imp 7957 89
imp 7958 89
imp 7944 7959
imp 7960 89
imp 2909 7961
spec 2906 5 3384
spec 7962 1 7963
imp 398 1846
all 7965
imp 1777 1811
all 7967
imp 7968 2992
imp 944 7969
imp 1769 7970
= 1620 542
imp 7972 89
all 7973
imp 7974 89
imp 5525 2911
imp 944 7976
imp 7975 7977
all 7978
= 1588 127
imp 7980 89
all 7981
imp 7982 89
imp 2909 5523
imp 944 7984
imp 7983 7985
all 7986
all 7987
spec 2917 5 3384
spec 7988 127 7989
spec 7979 1 7990
spec 7971 17 7991
mp 2844 7992 7854
mp 446 7993 7843
mp 7966 7994 3384
mp 1813 7964 7995
mp 2901 3384 3384
intro 7997
intro 7998
mp 2903 7996 7999
intro 8000
dne 8001
mp 2898 3384 3384
intro 8003
intro 8004
mp 2900 8002 8005
intro 8006
dne 8007
spec 2897 142 8008
mp 2922 3384 3384
intro 8010
intro 8011
mp 2930 3384 8012
intro 8013
dne 8014
mp 2922 8009 8015
mp 398 3384 3384
intro 8017
intro 8018
mp 2938 3384 8019
intro 8020
dne 8021
mp 398 8016 8022
mp 7935 7940 8023
= 1588 929
imp 8025 89
all 8026
imp 8027 89
= 1588 1787
imp 8029 89
all 8030
imp 8031 89
imp 5504 2923
all 8033
imp 8034 89
imp 2844 8035
imp 8036 89
imp 8037 89
imp 7765 8038
imp 8039 89
= 59 4437
imp 8041 89
all 8042
imp 8043 89
= 59 6381
imp 8045 89
all 8046
imp 8047 89
imp 8048 1836
imp 8044 8049
imp 8040 8050
= 268 549
imp 8052 89
all 8053
imp 8054 89
imp 5862 7739
all 8056
imp 8057 89
imp 1769 8058
imp 8059 89
imp 8060 89
imp 8055 8061
imp 8062 89
= 59 5923
imp 8064 89
all 8065
imp 8066 89
imp 1791 1799
imp 8067 8068
imp 8063 8069
all 8070
= 268 720
imp 8072 89
all 8073
imp 8074 89
= 59 896
imp 8076 89
all 8077
imp 8078 89
imp 5504 527
imp 8079 8080
all 8081
imp 8082 89
imp 7738 8083
imp 8084 89
imp 8085 89
imp 8075 8086
imp 8087 89
= 59 5930
imp 8089 89
all 8090
imp 8091 89
imp 5512 1799
imp 8092 8093
imp 8088 8094
all 8095
all 8096
= 268 896
imp 8098 89
all 8099
imp 8100 89
= 59 903
imp 8102 89
all 8103
imp 8104 89
imp 8105 1778
all 8106
imp 8107 89
imp 1773 8108
imp 8109 89
imp 8110 89
imp 8101 8111
imp 8112 89
* 17 896
= 59 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 1800
imp 8113 8119
all 8120
all 8121
all 8122
spec 1806 142 3384
spec 8123 17 8124
spec 8097 1 8125
spec 8071 5 8126
spec 8051 142 8127
mp 2939 8128 3384
spec 8030 5 3384
mp 4650 8130 4655
intro 8131
mp 8032 8129 8132
= 1588 6381
imp 8134 89
all 8135
imp 8136 89
= 1588 2086
imp 8138 89
all 8139
imp 8140 89
* 142 542
= 59 8142
imp 8143 89
all 8144
imp 8145 89
imp 7526 2970
imp 8146 8147
imp 7747 8148
= 1620 549
imp 8150 89
all 8151
imp 8152 89
imp 5504 398
imp 5862 8154
all 8155
imp 8156 89
imp 7975 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
imp 5512 1795
imp 8067 8163
imp 8162 8164
all 8165
imp 5862 527
imp 8079 8167
all 8168
imp 8169 89
imp 8055 8170
imp 8171 89
imp 8172 89
imp 8075 8173
imp 8174 89
imp 8067 1799
imp 8092 8176
imp 8175 8177
all 8178
all 8179
spec 8123 127 8124
spec 8180 5 8181
spec 8166 17 8182
spec 8149 142 8183
mp 2931 8184 3384
= 161 945
spec 8139 17 3384
mp 8186 8187 3957
intro 8188
mp 8141 8185 8189
subst 2762 378 929 7516 3384
mp 8137 8190 8191
subst 2762 69 1069 5949 8192
mp 8028 8133 8193
mp 7931 8024 8194
intro 8195
intro 8196
gen 8197
gen 8198
intro 8199
mp 2945 7927 8200
intro 8201
intro 8202
gen 8203
gen 8204
gen 8205
mp 2952 7696 8206
intro 8207
= 1588 142
imp 8209 89
all 8210
imp 8211 89
imp 2762 944
imp 7765 8213
spec 1157 142 7397
spec 8214 127 8215
mp 398 8216 3384
mp 8212 8217 3384
mp 527 7394 8218
mp 298 8219 7401
intro 8220
intro 8221
gen 8222
intro 8223
intro 8224
intro 8225
gen 8226
gen 8227
gen 8228
gen 8229
mp 2918 8208 8230
intro 8231
= 51 0
imp 8233 99
= 246 51
imp 8235 89
all 8236
imp 8237 89
= 7 51
imp 8239 89
all 8240
imp 8241 89
* 51 69
+ 8243 1
= 8244 69
imp 8245 89
imp 8242 8246
imp 8247 89
imp 8248 89
all 8249
imp 8250 89
imp 8238 8251
imp 8252 89
imp 8234 8253
imp 8254 89
= 55 127
imp 8256 89
all 8257
imp 8258 89
imp 446 1471
imp 527 8260
all 8261
imp 8262 89
imp 1817 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
imp 8233 206
+ 1952 1
= 8270 378
imp 8271 89
imp 8242 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8238 8277
imp 8278 89
imp 8269 8279
imp 8280 89
imp 1154 944
imp 2602 8282
all 8283
imp 8284 89
imp 944 8285
imp 8286 89
imp 8287 89
imp 1154 8288
imp 8289 89
imp 8281 8290
imp 8268 8291
imp 1777 2849
all 8293
imp 8294 89
imp 2848 8295
imp 8296 89
imp 8297 89
imp 2922 8298
imp 8299 89
= 818 2326
imp 8301 89
imp 453 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 255 8307
imp 8308 89
imp 1678 8309
imp 8310 89
imp 2762 2869
all 8312
imp 8313 89
imp 1154 8314
imp 8315 89
imp 8316 89
imp 2461 8317
imp 8318 89
imp 8311 8319
imp 8300 8320
all 8321
all 8322
spec 2882 5 3384
spec 8323 1 8324
spec 2880 51 8325
spec 8292 59 8326
imp 527 1818
all 8328
imp 8329 89
imp 97 8330
imp 8331 89
imp 8332 89
imp 8259 8333
imp 8334 89
imp 2909 8335
spec 1828 5 3384
spec 8336 1 8337
mp 1813 8338 3384
mp 1826 8327 8339
* 51 59
+ 8341 0
= 8342 59
imp 8343 89
imp 8238 8344
imp 8345 89
= 69 0
imp 8233 8347
* 51 378
+ 8349 1
= 8350 378
imp 8351 89
imp 8242 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8238 8357
imp 8358 89
imp 8348 8359
imp 8360 89
imp 8248 8361
imp 8233 781
+ 4468 1
= 8364 751
imp 8365 89
imp 8242 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8238 8371
imp 8372 89
imp 8363 8373
imp 8374 89
imp 8274 8375
all 8376
= 787 2971
imp 8378 89
imp 786 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 523 8384
imp 8385 89
imp 782 8386
imp 8387 89
imp 2861 8388
all 8389
all 8390
spec 826 59 3384
spec 8391 51 8392
spec 8377 59 8393
spec 8362 0 8394
spec 250 0 3384
mp 8238 3384 8396
+ 8243 0
= 8398 1
subst 6653 59 64 6978 6681
+ 64 0
add0 64
law 8402
+ 1 0
= 8398 8404
= 8243 1
* 51 64
spec 56 64 3384
= 8243 55
refl 8341
law 8410
subst 8409 59 64 6978 8411
subst 8406 8407 64 8408 8412
refl 8342
law 8414
subst 8405 8341 64 8413 8415
subst 8399 8401 64 8403 8416
subst 8399 64 59 8400 8417
mp 8343 8397 8418
intro 8419
mp 8346 8395 8420
mp 8255 8340 8421
intro 8422
gen 8423
gen 8424
mp 2907 8232 8425
intro 8426
spec 2562 1 3384
= 127 208
imp 8429 89
all 8430
spec 213 17 3384
mp 1760 8432 3384
= 1586 17
* 1586 208
= 8435 235
* 7543 208
= 8437 5885
= 7543 127
imp 8438 8439
* 549 127
* 8441 208
= 8442 236
= 8441 5
imp 8443 8444
all 8445
spec 244 1586 3384
spec 8446 17 8447
spec 8440 1 8448
* 7543 1
= 8450 268
* 7543 142
= 8452 1
* 394 163
* 542 161
= 8455 1
= 6868 1
+ 751 1
= 8458 6868
imp 8459 89
imp 760 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 389 8465
imp 8466 89
imp 2524 8467
imp 8468 89
= 1620 6868
imp 8470 89
all 8471
imp 8472 89
= 1588 6941
imp 8474 89
all 8475
imp 8476 89
imp 2675 206
= 7 542
imp 8479 89
all 8480
imp 8481 89
+ 1586 1
= 8483 6941
imp 8484 89
imp 8482 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 3260 8490
imp 8491 89
imp 8478 8492
imp 8493 89
imp 8494 8470
imp 8477 8495
= 2719 17
imp 8497 89
all 8498
imp 8499 89
= 394 0
imp 8501 206
= 7 549
imp 8503 89
all 8504
imp 8505 89
+ 3972 1
= 8507 17
imp 8508 89
imp 8506 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 4698 8514
imp 8515 89
imp 8502 8516
imp 8517 89
imp 8518 2458
imp 8500 8519
all 8520
spec 843 127 3384
spec 8521 2971 8522
spec 8496 17 8523
= 1588 549
imp 8525 89
all 8526
imp 8527 89
= 1588 4586
imp 8529 89
all 8530
imp 8531 89
imp 8528 8532
= 2719 69
imp 8534 89
all 8535
imp 8536 89
imp 8500 8537
all 8538
spec 279 127 3384
spec 8539 394 8540
spec 8533 142 8541
= 1620 394
imp 8543 89
all 8544
imp 8545 89
imp 1777 398
imp 5504 8547
all 8548
imp 8549 89
imp 8546 8550
imp 8551 89
imp 8552 89
imp 7975 8553
mp 7975 3384 3384
intro 8555
intro 8556
mp 8554 3384 8557
intro 8558
dne 8559
mp 7975 8542 8560
mp 8473 8524 8561
mp 8469 8562 3384
subst 6940 378 2971 8563 7058
subst 8457 378 929 7516 8564
= 8455 2719
refl 8454
law 8567
subst 8566 163 142 3384 8568
subst 8456 2971 929 8565 8569
* 5 2086
= 1 8455
* 394 7872
* 542 945
= 8574 1
* 5 2326
* 17 3287
= 8577 70
= 2719 5354
spec 66 394 3384
spec 8579 127 8580
refl 8576
law 8582
subst 8578 2326 2086 8581 8583
* 1971 127
* 5508 1
* 17 2719
= 8586 8587
spec 5940 394 5941
spec 8588 127 8589
* 1586 127
= 8452 3787
spec 8579 5 8580
refl 8591
law 8594
subst 8592 1586 1971 8593 8595
= 1 8452
* 542 70
= 8450 8598
all 7032
spec 86 394 3384
spec 8600 5 8601
spec 8599 127 8602
subst 8597 8591 8573 8603 8595
subst 8575 8591 8585 8596 8604
subst 8575 8585 8576 8590 8605
subst 8575 8576 8571 8584 8606
spec 7514 5 7515
subst 8566 163 7872 8608 8568
subst 8456 8573 8571 8607 8609
subst 8572 8454 8571 8610 8568
* 5508 142
= 8612 1
subst 8613 8576 8571 8584 8590
subst 8453 8585 8571 8614 8596
subst 8453 8571 8454 8611 8615
subst 8453 8454 929 8570 8616
subst 8451 127 208 3384 8617
mp 8436 8449 8618
mp 8434 3384 8619
intro 8620
gen 8621
mp 8431 8433 8622
intro 8623
dne 8624
mp 2599 8428 8625
intro 8626
mp 2564 3384 8627
intro 8628
gen 8629
mp 2847 7664 8630
intro 8631
dne 8632
mp 2602 3384 8633
= 1620 17
imp 8635 89
all 8636
imp 8637 89
spec 8636 1 3384
= 761 17
* 761 208
= 8641 235
* 4534 208
= 8643 5885
= 4534 127
imp 8644 8645
* 4544 208
= 8647 236
= 4544 5
imp 8648 8649
all 8650
spec 244 761 3384
spec 8651 17 8652
spec 8646 1 8653
* 4534 1
= 8655 268
* 4534 142
= 8657 1
* 161 394
= 8659 1
= 8659 3810
refl 7863
law 8662
subst 8661 163 394 3384 8663
subst 8660 2971 929 8565 8664
* 5 6381
= 1 8659
* 7872 142
* 945 1
* 17 1620
= 8669 8670
spec 5940 127 5941
spec 8671 142 8672
subst 8661 163 7872 8608 8663
subst 8660 8668 8666 8673 8674
subst 8667 7863 8666 8675 8663
* 4464 127
* 1787 142
= 8678 1
* 5 751
* 17 2971
= 8681 70
refl 8680
law 8683
subst 8682 751 6381 7580 8684
* 1787 1
* 17 1588
= 8686 8687
spec 5940 142 5941
spec 8688 127 8689
subst 8679 8680 8666 8685 8690
= 8657 3787
* 761 127
refl 8693
law 8694
subst 8692 761 4464 4655 8695
subst 8658 8677 8666 8691 8696
subst 8658 8666 7863 8676 8697
subst 8658 7863 929 8665 8698
subst 8656 127 208 3384 8699
mp 8642 8654 8700
mp 8640 3384 8701
intro 8702
gen 8703
mp 8431 8433 8704
intro 8705
dne 8706
mp 1151 8639 8707
intro 8708
mp 8638 3384 8709
intro 8710
gen 8711
mp 2843 7651 8712
intro 8713
dne 8714
mp 1154 3384 8715
= 1588 4464
imp 8717 89
all 8718
= 1588 1971
imp 8720 89
all 8721
imp 8722 89
= 1588 2126
imp 8724 89
all 8725
imp 8726 89
imp 8554 89
= 1588 542
imp 8729 89
all 8730
imp 8731 89
imp 5504 1777
imp 5862 8733
all 8734
imp 8735 89
imp 8732 8736
imp 8737 89
imp 8738 89
imp 8528 8739
imp 8740 89
imp 5512 1791
imp 8067 8742
imp 8741 8743
= 2719 720
imp 8745 89
all 8746
imp 8747 89
= 2719 549
imp 8749 89
all 8750
imp 8751 89
imp 5862 5504
imp 8079 8753
all 8754
imp 8755 89
imp 8752 8756
imp 8757 89
imp 8758 89
imp 8748 8759
imp 8760 89
imp 8067 5512
imp 8092 8762
imp 8761 8763
all 8764
imp 8079 527
imp 8105 8766
all 8767
imp 8768 89
imp 8075 8769
imp 8770 89
imp 8771 89
imp 8101 8772
imp 8773 89
imp 8092 1799
imp 8118 8775
imp 8774 8776
all 8777
all 8778
= 268 903
imp 8780 89
all 8781
imp 8782 89
= 59 949
imp 8784 89
all 8785
imp 8786 89
imp 8787 1778
all 8788
imp 8789 89
imp 1773 8790
imp 8791 89
imp 8792 89
imp 8783 8793
imp 8794 89
* 17 903
= 59 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 1800
imp 8795 8801
all 8802
all 8803
all 8804
spec 1806 394 3384
spec 8805 142 8806
spec 8779 127 8807
spec 8765 1 8808
spec 8744 142 8809
mp 8728 8810 3384
spec 8579 1 8580
= 1 3972
refl 1588
law 8814
subst 8813 1588 5 3384 8815
subst 768 1588 3810 8812 8816
subst 2762 5 3810 8817 3384
mp 8727 8811 8818
spec 8721 1 3384
spec 3955 1 3956
mp 7514 8820 8821
intro 8822
mp 8723 8819 8823
spec 1643 1 3384
= 394 208
imp 8826 89
all 8827
spec 213 142 3384
mp 2718 8829 3384
= 761 127
= 8641 5885
= 8643 5888
= 4534 142
imp 8833 8834
spec 8651 127 8652
spec 8835 1 8836
= 8655 1620
* 4534 542
= 8839 1
* 2971 5
* 6868 17
= 8842 1
* 6941 5
* 6590 17
= 8845 1
* 549 3972
* 720 5903
= 8848 1
* 549 1787
* 720 4437
= 8851 1
* 5903 394
* 5906 542
= 8854 5354
refl 8853
law 8856
subst 8855 5903 127 3384 8857
* 394 549
* 17 8859
= 1 8854
= 8854 1
* 5923 394
* 4907 542
= 8864 1
* 17 4194
* 127 3279
= 8867 268
spec 5971 394 5972
refl 8866
law 8870
subst 8868 4194 8859 8869 8871
spec 5979 394 5980
subst 8865 8866 8860 8872 8873
subst 8855 5903 5923 5985 8857
subst 8862 8863 8860 8874 8875
subst 8861 8853 8860 8876 8857
* 5906 1
* 720 268
= 8878 8879
* 896 5
* 8881 1
* 896 59
= 8882 8883
all 8884
spec 86 549 3384
spec 8885 17 8886
spec 8880 394 8887
subst 8861 8853 8850 8888 8857
subst 8852 8853 8863 8875 8889
subst 8852 8863 8866 8873 8890
subst 8852 8866 8860 8872 8891
subst 8852 8860 8853 8877 8892
subst 8852 8853 2086 8858 8893
= 8848 5970
refl 8847
law 8896
subst 8895 3972 1787 3384 8897
subst 8849 8850 2086 8894 8898
= 1 8848
* 720 5923
= 8901 1
* 17 6590
= 8903 70
spec 5971 542 5972
refl 7011
law 8906
subst 8904 6941 6987 8905 8907
* 2047 542
* 5930 1
* 17 5970
= 8910 8911
spec 5940 549 5941
spec 8912 542 8913
* 5967 549
= 8915 6727
refl 7023
law 8917
subst 8916 4586 2047 5973 8918
= 1 8915
* 5967 1
* 720 70
= 8921 8922
spec 8885 5 8886
spec 8923 542 8924
subst 8920 7023 7006 8925 8918
subst 8902 7023 8909 8919 8926
subst 8902 8909 7011 8914 8927
subst 8902 7011 6988 8908 8928
spec 6968 5 6969
subst 8895 3972 2126 8930 8897
subst 8849 7006 6988 8929 8931
subst 8900 8847 6988 8932 8897
* 6987 5
* 549 720
* 8935 17
= 8936 1
* 542 2047
* 549 5930
= 8939 1
* 2126 549
spec 7049 549 7050
* 3972 549
* 5903 720
= 8944 5945
refl 8943
law 8946
subst 8945 3972 2126 8930 8947
= 1 8944
* 5903 1
* 549 70
= 8950 8951
spec 7037 5 7038
spec 8952 549 8953
subst 8949 8943 8938 8954 8947
subst 8940 8943 8941 8948 8955
subst 8940 8941 6988 8942 8956
* 542 4586
* 549 5967
= 8959 6967
refl 8958
law 8961
subst 8960 4586 2047 5973 8962
* 8935 1
* 549 5970
= 8964 8965
spec 7037 549 7038
spec 8966 5 8967
subst 8937 8958 8938 8963 8968
subst 8937 8938 6988 8957 8969
= 8845 2552
refl 8844
law 8972
subst 8971 6941 6987 8905 8973
subst 8846 8934 6988 8970 8974
subst 8846 6988 8847 8933 8975
subst 8846 8847 2086 8899 8976
= 8842 2552
imp 8501 2675
+ 6868 1
= 8980 6590
imp 8981 89
imp 8506 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 4698 8987
imp 8988 89
imp 8979 8989
imp 8990 89
= 2719 6590
imp 8992 89
all 8993
imp 8994 89
= 6967 3013
imp 8996 89
all 8997
imp 8998 89
imp 5852 206
= 7 720
imp 9001 89
all 9002
imp 9003 89
+ 4586 1
= 9005 3013
imp 9006 89
imp 9004 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 4750 9012
imp 9013 89
imp 9000 9014
imp 9015 89
imp 9016 8992
imp 8999 9017
= 5970 17
imp 9019 89
all 9020
imp 9021 89
= 549 0
imp 9023 206
= 7 896
imp 9025 89
all 9026
imp 9027 89
+ 7033 1
= 9029 17
imp 9030 89
imp 9028 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 4799 9036
imp 9037 89
imp 9024 9038
imp 9039 89
= 6967 5
imp 9040 9041
imp 9022 9042
all 9043
spec 843 394 3384
spec 9044 6941 9045
spec 9018 142 9046
= 6967 896
imp 9048 89
all 9049
imp 9050 89
= 6967 8881
imp 9052 89
all 9053
imp 9054 89
imp 9051 9055
= 5970 69
imp 9057 89
all 9058
imp 9059 89
imp 9022 9060
all 9061
spec 279 394 3384
spec 9062 549 9063
spec 9056 542 9064
mp 8748 3384 3384
intro 9066
intro 9067
mp 8760 3384 9068
intro 9069
dne 9070
mp 8748 9065 9071
mp 8995 9047 9072
mp 8991 9073 3384
refl 8841
law 9075
subst 8978 2971 6941 9074 9076
subst 8843 8844 2086 8977 9077
* 5 7522
= 1 8842
* 7522 5
* 6952 17
= 9082 1
* 142 1971
* 394 5508
= 9085 1
* 4464 394
spec 8688 394 8689
* 761 394
= 8839 5354
refl 9089
law 9091
subst 9090 761 4464 4655 9092
= 1 8839
* 394 70
= 8655 9095
* 3972 1
* 542 59
= 9097 9098
all 9099
spec 86 142 3384
spec 9100 5 9101
spec 9096 394 9102
subst 9094 9089 9084 9103 9092
subst 9086 9089 9087 9093 9104
subst 9086 9087 9079 9088 9105
* 142 1586
* 394 7543
= 9108 1588
refl 9107
law 9110
subst 9109 1586 1971 8593 9111
* 6952 1
* 394 2719
= 9113 9114
spec 9100 394 9101
spec 9115 5 9116
subst 9083 9107 9084 9112 9117
subst 9083 9084 9079 9106 9118
spec 8579 142 8580
subst 8978 2971 7522 9120 9076
subst 8843 9081 9079 9119 9121
subst 9080 8841 9079 9122 9076
subst 8840 9087 9079 9088 9093
subst 8840 9079 8841 9123 9124
subst 8840 8841 2086 9078 9125
subst 8838 394 208 3384 9126
mp 8832 8837 9127
mp 8831 3384 9128
intro 9129
gen 9130
mp 8828 8830 9131
intro 9132
dne 9133
mp 269 8825 9134
intro 9135
mp 1645 3384 9136
intro 9137
gen 9138
mp 8719 8824 9139
intro 9140
dne 9141
mp 272 3384 9142
intro 9143
gen 9144
mp 2460 3384 9145
intro 9146
dne 9147
intro 9148
intro 9149
gen 9150
mp 2871 8716 9151
intro 9152
mp 2874 8634 9153
intro 9154
mp 2877 3384 9155
intro 9156
imp 2762 7611
all 9158
imp 9159 89
imp 2602 9160
imp 9161 89
imp 9162 89
imp 2461 9163
imp 9164 89
= 2826 751
imp 9166 89
imp 2824 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 2820 9172
imp 9173 89
imp 2816 9174
imp 9175 89
= 2826 2971
imp 9177 89
imp 2824 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 2820 9183
imp 9184 89
imp 2816 9185
imp 9186 89
imp 9187 206
spec 2839 378 3384
spec 9188 1 9189
imp 206 781
+ 1069 1
= 9192 2971
imp 9193 89
imp 409 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 259 9199
imp 9200 89
imp 9191 9201
imp 9202 89
subst 9203 5 0 3384 3384
mp 9176 9190 9204
subst 1205 1 0 9205 3715
= 268 0
imp 9207 89
all 9208
imp 9209 89
imp 2602 1337
imp 2461 9211
all 9212
imp 9213 89
imp 9210 9214
imp 9215 89
= 1620 0
imp 9217 89
all 9218
imp 9219 89
spec 102 127 3384
mp 9220 3384 9221
spec 102 17 3384
mp 9210 3384 9223
imp 2762 2602
imp 7975 9225
imp 944 2461
imp 2564 9227
all 9228
spec 1158 17 3384
spec 9229 142 9230
spec 9226 1 9231
mp 1769 3384 3384
intro 9233
intro 9234
mp 1785 3384 9235
intro 9236
dne 9237
mp 1769 9232 9238
mp 2461 9239 3384
subst 298 17 0 3384 9240
intro 9241
intro 9242
gen 9243
mp 9213 9224 9244
intro 9245
mp 9216 9222 9246
intro 9247
subst 9165 0 1 9206 9248
mp 2877 3384 9249
intro 9250
mp 1340 9157 9251
intro 9252
dne 9253
intro 9254
intro 9255
gen 9256
gen 9257
gen 9258
gen 9259
mp 2883 8427 9260
intro 9261
mp 2816 3384 3384
intro 9263
intro 9264
mp 2836 3384 9265
intro 9266
dne 9267
mp 2638 9268 6299
intro 9269
gen 9270
gen 9271
mp 2840 9262 9272
intro 9273
mp 1013 3384 3384
mp 1110 3384 3384
mp 1131 3384 3384
mp 1150 3384 3384
mp 1200 3384 3384
mp 1442 3384 3384
mp 1463 3384 3384
mp 1945 3384 3384
mp 1951 3384 3384
mp 2125 3384 3384
mp 2782 9284 3384
intro 9285
mp 2785 9283 9286
intro 9287
mp 2788 9282 9288
intro 9289
mp 2791 9281 9290
intro 9291
mp 2794 9280 9292
intro 9293
mp 2797 9279 9294
intro 9295
mp 2800 9278 9296
intro 9297
mp 2803 9277 9298
intro 9299
mp 2806 9276 9300
intro 9301
mp 2809 9275 9302
intro 9303
mp 2812 3546 9304
intro 9305
mp 2815 9274 9306
intro 9307
imp 2673 89
= 25 142
imp 9310 89
all 9311
imp 9312 89
= 2518 5
imp 9314 89
all 9315
imp 9316 89
= 142 1
imp 5408 9318
imp 9317 9319
spec 229 127 3384
spec 9320 5 9321
imp 2706 1777
all 9323
imp 9324 2503
imp 2503 9324
imp 9326 89
imp 9325 9327
imp 2751 2752
all 9329
imp 8501 89
imp 2368 4131
all 9332
all 9333
imp 9334 2540
imp 9335 89
imp 9336 89
imp 1966 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
= 64 542
imp 9345 9346
all 9347
imp 9041 89
all 9349
imp 9350 89
imp 9351 89
imp 7208 4065
imp 9353 89
imp 9354 89
imp 1966 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 5504
all 9364
= 2518 127
imp 9366 89
all 9367
imp 9368 89
imp 9365 9369
imp 9369 9365
imp 9371 89
imp 9370 9372
imp 9373 89
imp 9352 9374
imp 9348 9375
imp 9331 9376
imp 4585 9377
= 846 720
imp 9379 89
all 9380
imp 9381 89
= 64 549
imp 4892 9383
all 9384
= 5970 5
imp 9386 89
all 9387
imp 9388 89
imp 9389 89
imp 7248 7272
imp 9391 89
imp 9392 89
imp 1966 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 5862
all 9402
= 2669 17
imp 9404 89
all 9405
imp 9406 89
imp 9403 9407
imp 9407 9403
imp 9409 89
imp 9408 9410
imp 9411 89
imp 9390 9412
imp 9385 9413
imp 5853 9414
imp 9382 9415
all 9416
= 846 896
imp 9418 89
all 9419
imp 9420 89
imp 2199 4347
all 9422
all 9423
imp 9424 2234
imp 9425 89
imp 9426 89
imp 1966 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 2455
all 9436
* 896 1
= 9438 5
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 5787 4347
all 9444
all 9445
= 695 5792
imp 9447 89
all 9448
imp 9449 89
+ 5797 127
= 17 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 9458 89
imp 9446 9459
imp 9460 89
imp 9461 89
imp 1966 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 527
all 9471
= 5052 17
imp 9473 89
all 9474
imp 9475 89
imp 9472 9476
imp 9476 9472
imp 9478 89
imp 9477 9479
imp 9480 89
imp 9443 9481
imp 9437 9482
imp 1760 9483
imp 9421 9484
all 9485
all 9486
= 846 903
imp 9488 89
all 9489
imp 9490 89
v n15
* 5 9492
s 9493
+ 9494 1
= 9495 1976
imp 9496 89
all 9497
imp 9498 89
+ 1981 9493
= 142 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 355 9507
imp 2199 9508
all 9509
all 9510
imp 9511 2234
imp 9512 89
imp 9513 89
imp 1966 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 2455
all 9523
* 903 1
= 9525 5
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 2466 9508
all 9531
all 9532
imp 9533 2486
imp 9534 89
imp 9535 89
imp 1966 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 527
all 9545
imp 9546 2503
imp 2503 9546
imp 9548 89
imp 9547 9549
imp 9550 89
imp 9530 9551
imp 9524 9552
imp 1760 9553
imp 9491 9554
all 9555
all 9556
all 9557
spec 2516 394 3384
spec 9558 127 9559
spec 9487 142 9560
spec 9417 5 9561
spec 9378 1 9562
= 5052 5
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9568 8506
spec 589 394 3384
spec 9569 51 9570
mp 9309 9571 3384
mp 2717 9563 9572
mp 2718 9573 3384
= 5052 51
imp 9575 89
all 9576
imp 9577 89
imp 9578 780
imp 8501 780
imp 9346 89
imp 9345 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9331 9352
imp 4585 9587
imp 9588 89
imp 9586 9589
imp 9590 89
imp 9591 89
imp 9580 9592
imp 9593 89
imp 9594 89
imp 9579 9595
imp 9596 89
imp 9597 9348
+ 720 1
= 9599 51
imp 9600 89
all 9601
imp 9602 89
imp 9603 781
imp 5852 781
imp 9383 89
imp 4892 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 5853 9390
imp 9382 9612
imp 9613 89
imp 9611 9614
imp 9615 89
imp 9616 89
imp 9605 9617
imp 9618 89
imp 9619 89
imp 9604 9620
imp 9621 89
imp 9622 9385
all 9623
+ 896 1
= 9625 51
imp 9626 89
all 9627
imp 9628 89
imp 9629 781
imp 9435 2589
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 1760 9443
imp 9421 9636
imp 9637 89
imp 9635 9638
imp 9639 89
imp 9640 89
imp 782 9641
imp 9642 89
imp 9643 89
imp 9630 9644
imp 9645 89
imp 9646 9437
all 9647
all 9648
spec 2619 394 3384
spec 9649 142 9650
spec 9624 5 9651
spec 9598 1 9652
mp 2774 9653 3384
mp 9330 9574 9654
imp 9597 9588
imp 9622 9613
all 9657
imp 9646 9637
all 9659
all 9660
spec 2624 394 3384
spec 9661 142 9662
spec 9658 5 9663
spec 9656 1 9664
mp 2774 9665 3384
mp 2717 9666 9572
mp 2718 9667 3384
mp 2763 9655 9668
mp 9325 3384 3384
intro 9670
intro 9671
mp 9328 9669 9672
intro 9673
dne 9674
imp 9578 2675
imp 9363 9581
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 9589
imp 9682 89
imp 9683 89
imp 8979 9684
imp 9685 89
imp 9686 89
imp 9676 9687
imp 9688 89
imp 9689 9365
imp 4892 5862
all 9691
imp 9622 9692
all 9693
imp 9435 527
all 9695
imp 9646 9696
all 9697
all 9698
spec 2631 394 3384
spec 9699 142 9700
spec 9694 127 9701
spec 9690 17 9702
mp 2735 9703 3384
mp 9324 9675 9704
mp 2503 9322 9705
imp 2751 1777
all 9707
imp 9708 9313
imp 9313 9708
imp 9710 89
imp 9709 9711
imp 2706 2707
all 9713
imp 9363 9346
all 9715
imp 9345 5504
all 9717
= 128 394
imp 9719 89
all 9720
imp 9721 89
imp 9718 9722
imp 9722 9718
imp 9724 89
imp 9723 9725
imp 9726 89
imp 9352 9727
imp 9716 9728
imp 9331 9729
imp 4585 9730
imp 2466 4274
all 9732
all 9733
imp 9734 2486
imp 9735 89
imp 9736 89
imp 1966 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 5862
all 9746
imp 9747 2503
imp 2503 9747
imp 9749 89
imp 9748 9750
imp 9751 89
imp 9390 9752
imp 9385 9753
imp 5853 9754
imp 9382 9755
all 9756
imp 4046 4347
all 9758
all 9759
imp 9760 4065
imp 9761 89
imp 9762 89
imp 1966 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9771 527
all 9772
= 2518 17
imp 9774 89
all 9775
imp 9776 89
imp 9773 9777
imp 9777 9773
imp 9779 89
imp 9778 9780
imp 9781 89
imp 9443 9782
imp 9437 9783
imp 1760 9784
imp 9421 9785
all 9786
all 9787
spec 9558 5 9559
spec 9788 142 9789
spec 9757 127 9790
spec 9731 17 9791
mp 2717 9792 9572
mp 2718 9793 3384
imp 9689 9716
spec 9624 127 9651
spec 9795 17 9796
mp 2735 9797 3384
mp 9714 9794 9798
imp 9689 9588
spec 9658 127 9663
spec 9800 17 9801
mp 2735 9802 3384
mp 2717 9803 9572
mp 2718 9804 3384
mp 2724 9799 9805
mp 9709 3384 3384
intro 9807
intro 9808
mp 9712 9806 9809
intro 9810
dne 9811
imp 9597 9718
spec 9694 5 9701
spec 9813 1 9814
mp 2774 9815 3384
mp 9708 9812 9816
mp 9313 9706 9817
mp 767 3384 9818
intro 9819
imp 2751 2641
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 2647 2763
imp 2717 9826
imp 9827 89
imp 9825 9828
imp 9829 89
imp 9830 89
imp 2639 9831
imp 9832 89
imp 9833 89
imp 2736 9834
imp 9835 89
imp 2638 780
imp 9345 2641
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 2647 9352
imp 4585 9843
imp 9844 89
imp 9842 9845
imp 9846 89
imp 9847 89
imp 9837 9848
imp 9849 89
imp 9850 89
imp 9579 9851
imp 9852 89
imp 9853 780
imp 4892 2641
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 2647 9390
imp 9382 9860
imp 9861 89
imp 9859 9862
imp 9863 89
imp 9864 89
imp 2639 9865
imp 9866 89
imp 9867 89
imp 9604 9868
imp 9869 89
imp 9870 781
all 9871
spec 2662 394 3384
spec 9872 5 9873
spec 9854 1 9874
imp 206 780
= 2552 5
imp 9877 89
imp 9345 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
= 6967 17
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 207 9888
imp 4585 9889
imp 9890 89
imp 9883 9891
imp 9892 89
imp 9893 89
imp 9876 9894
imp 9895 89
imp 9896 89
imp 9579 9897
imp 9898 89
subst 9899 142 0 3384 3384
mp 9836 9875 9900
subst 1399 5 0 9901 3418
imp 2638 1713
= 2246 0
imp 9904 89
imp 2706 9905
imp 9906 89
imp 9907 89
all 9908
imp 9909 89
imp 2647 2724
imp 2717 9911
imp 9912 89
imp 9910 9913
imp 9914 89
imp 9915 89
imp 9903 9916
imp 9917 89
imp 9918 89
imp 2674 9919
imp 9920 89
imp 2638 2675
imp 9363 2641
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 9845
imp 9928 89
imp 9929 89
imp 9922 9930
imp 9931 89
imp 9932 89
imp 9676 9933
imp 9934 89
imp 9935 2675
spec 9872 127 9873
spec 9936 17 9937
imp 206 2675
= 3787 5
imp 9940 89
imp 9363 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
= 6967 142
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
imp 207 9951
imp 4585 9952
imp 9953 89
imp 9946 9954
imp 9955 89
imp 9956 89
imp 9939 9957
imp 9958 89
imp 9959 89
imp 9676 9960
imp 9961 89
subst 9962 142 0 3384 3384
mp 9921 9938 9963
subst 9318 0 5 9902 9964
mp 767 3384 9965
intro 9966
mp 2718 9820 9967
intro 9968
dne 9969
mp 767 3384 9970
intro 9971
imp 9597 9579
imp 9622 9604
all 9974
imp 9646 9630
all 9976
all 9977
spec 2667 394 3384
spec 9978 142 9979
spec 9975 5 9980
spec 9973 1 9981
mp 2774 9982 3384
mp 2673 9983 3384
subst 1399 5 0 9984 3418
imp 9689 9676
spec 9975 127 9980
spec 9986 17 9987
mp 2735 9988 3384
mp 2673 9989 3384
subst 9318 0 5 9985 9990
mp 767 3384 9991
intro 9992
mp 9309 9972 9993
intro 9994
dne 9995
intro 9996
intro 9997
gen 9998
gen 9999
gen 10000
gen 10001
gen 10002
gen 10003
mp 2782 9308 10004
intro 10005
mp 2587 3384 3384
intro 10007
mp 2605 3384 3384
intro 10009
intro 10010
mp 2607 3384 10011
intro 10012
dne 10013
mp 2605 10008 10014
intro 10015
mp 2594 3384 3384
intro 10017
intro 10018
mp 2607 3384 10019
intro 10020
dne 10021
mp 2594 10016 10022
intro 10023
mp 2608 3384 3384
intro 10025
intro 10026
mp 2610 3384 10027
intro 10028
dne 10029
mp 2608 10024 10030
intro 10031
mp 782 3384 3384
intro 10033
intro 10034
mp 2610 3384 10035
intro 10036
dne 10037
mp 782 10032 10038
intro 10039
mp 2611 3384 3384
intro 10041
intro 10042
mp 2613 3384 10043
intro 10044
dne 10045
mp 2611 10040 10046
intro 10047
mp 2588 3384 3384
intro 10049
intro 10050
mp 2613 3384 10051
intro 10052
dne 10053
mp 2588 10048 10054
intro 10055
mp 2614 10056 3384
intro 10057
intro 10058
gen 10059
gen 10060
gen 10061
gen 10062
mp 2668 10006 10063
intro 10064
mp 2638 3384 6299
intro 10066
mp 2650 3384 3384
intro 10068
intro 10069
mp 2652 3384 10070
intro 10071
dne 10072
mp 2650 10067 10073
intro 10074
mp 2646 3384 3384
intro 10076
intro 10077
mp 2652 3384 10078
intro 10079
dne 10080
mp 2646 10075 10081
intro 10082
mp 2653 3384 3384
intro 10084
intro 10085
mp 2655 3384 10086
intro 10087
dne 10088
mp 2653 10083 10089
intro 10090
mp 2639 3384 3384
intro 10092
intro 10093
mp 2655 3384 10094
intro 10095
dne 10096
mp 2639 10091 10097
intro 10098
mp 2656 3384 3384
intro 10100
intro 10101
mp 2658 3384 10102
intro 10103
dne 10104
mp 2656 10099 10105
intro 10106
mp 2637 3384 3384
intro 10108
intro 10109
mp 2658 3384 10110
intro 10111
dne 10112
mp 2637 10107 10113
intro 10114
mp 2659 10115 3384
intro 10116
gen 10117
gen 10118
gen 10119
mp 2663 10065 10120
intro 10121
spec 525 5 3384
imp 2551 2553
imp 2735 10124
= 2552 542
imp 10126 89
imp 9363 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 9331 9888
imp 4585 10133
imp 10134 89
imp 10132 10135
imp 10136 89
imp 10137 89
imp 8979 10138
imp 10139 89
imp 10140 89
imp 9676 10141
imp 10142 89
imp 2706 2752
imp 10143 10144
all 10145
imp 9603 780
imp 5852 780
imp 4867 2540
imp 10149 89
imp 10150 89
imp 1966 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
= 2552 549
imp 10160 89
imp 10159 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 9022 89
imp 5853 10167
imp 9382 10168
imp 10169 89
imp 10166 10170
imp 10171 89
imp 10172 89
imp 10148 10173
imp 10174 89
imp 10175 89
imp 10147 10176
imp 10177 89
imp 4854 9346
imp 10178 10179
all 10180
all 10181
imp 9629 780
imp 2368 4347
all 10184
all 10185
imp 10186 2540
imp 10187 89
imp 10188 89
imp 1966 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 2554
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
= 9438 17
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 2560 10207
imp 9421 10208
imp 10209 89
imp 10202 10210
imp 10211 89
imp 10212 89
imp 2524 10213
imp 10214 89
imp 10215 89
imp 10183 10216
imp 10217 89
imp 4892 2455
imp 10218 10219
all 10220
all 10221
all 10222
spec 2582 142 3384
spec 10223 127 10224
spec 10182 17 10225
spec 10146 5 10226
spec 10125 1 10227
mp 2576 10228 3384
mp 2412 10229 3384
mp 2455 10123 10230
intro 10231
intro 10232
gen 10233
intro 10234
gen 10235
gen 10236
gen 10237
gen 10238
mp 2632 10122 10239
intro 10240
mp 2598 3384 3384
mp 1760 10242 3384
intro 10243
mp 2605 10244 10014
intro 10245
mp 2594 10246 10022
intro 10247
mp 2608 10248 10030
intro 10249
mp 782 10250 10038
intro 10251
mp 2611 10252 10046
intro 10253
mp 2588 10254 10054
intro 10255
mp 2614 10256 3384
intro 10257
intro 10258
intro 10259
gen 10260
gen 10261
gen 10262
gen 10263
mp 2625 10241 10264
intro 10265
intro 10230
gen 10267
intro 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 2620 10266 10273
intro 10274
= 1069 142
imp 2527 2387
imp 10277 89
imp 10278 89
imp 1966 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 2706 119
imp 7205 10288
imp 7208 5036
imp 10290 89
imp 10291 89
imp 1966 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 9363 119
imp 10300 10301
all 10302
imp 4881 2270
imp 10304 89
imp 10305 89
imp 1966 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 4892 119
imp 10314 10315
all 10316
all 10317
spec 2286 394 3384
spec 10318 127 10319
spec 10303 1 10320
spec 10289 5 10321
mp 2551 10322 3384
mp 10287 10323 3384
subst 2707 1 5 10324 3384
intro 10325
mp 2553 3384 3384
intro 10327
intro 10328
mp 2555 3384 10329
intro 10330
dne 10331
mp 2553 10326 10332
intro 10333
mp 2555 3384 7352
intro 10335
dne 10336
mp 2551 10334 10337
intro 10338
mp 2556 10339 3384
mp 10276 3384 10340
intro 10341
gen 10342
mp 2558 3384 10343
intro 10344
dne 10345
intro 10346
mp 2567 3384 3384
intro 10348
intro 10349
mp 2569 3384 10350
intro 10351
dne 10352
mp 2567 10347 10353
intro 10354
mp 2559 3384 3384
intro 10356
intro 10357
mp 2569 3384 10358
intro 10359
dne 10360
mp 2559 10355 10361
intro 10362
mp 2570 3384 3384
intro 10364
intro 10365
mp 2572 3384 10366
intro 10367
dne 10368
mp 2570 10363 10369
intro 10370
mp 2524 3384 3384
intro 10372
intro 10373
mp 2572 3384 10374
intro 10375
dne 10376
mp 2524 10371 10377
intro 10378
mp 2573 3384 3384
intro 10380
intro 10381
mp 2575 3384 10382
intro 10383
dne 10384
mp 2573 10379 10385
intro 10386
mp 2523 3384 3384
intro 10388
intro 10389
mp 2575 3384 10390
intro 10391
dne 10392
mp 2523 10387 10393
intro 10394
mp 2576 10395 3384
intro 10396
intro 10397
gen 10398
gen 10399
gen 10400
gen 10401
gen 10402
mp 2583 10275 10403
intro 10404
imp 2454 89
all 10406
imp 4623 89
all 10408
imp 10409 89
spec 2124 142 3384
spec 10410 5 10411
imp 4076 89
all 10413
imp 4145 89
all 10415
imp 10416 89
spec 2124 394 3384
spec 10417 142 10418
= 6947 394
imp 10420 89
all 10421
imp 10422 89
= 6967 127
imp 10424 89
all 10425
imp 10426 89
= 6947 929
imp 10428 89
all 10429
imp 10430 89
= 5977 163
imp 10432 89
all 10433
imp 10434 89
imp 10435 9389
imp 1760 10436
imp 7829 944
imp 2560 10438
all 10439
spec 1764 5 3384
spec 10440 542 10441
spec 10437 17 10442
= 394 1
subst 1399 5 0 3384 3418
spec 49 17 3384
subst 9904 0 5 10445 10446
= 1 929
refl 1069
law 10449
subst 10448 1069 142 3384 10450
subst 10444 1069 0 10447 10451
mp 2675 3384 10452
intro 10453
mp 1340 10443 10454
= 5977 5
imp 10456 89
all 10457
imp 10458 89
subst 10459 142 1069 10451 3384
mp 10431 10455 10460
mp 10427 3384 10461
intro 10462
= 6947 5
imp 10464 89
all 10465
imp 10466 89
= 5977 17
imp 10468 89
all 10469
imp 10470 89
imp 944 10459
imp 10471 10472
* 142 896
* 10474 1
= 10475 17
imp 10476 89
all 10477
imp 10478 89
= 10475 5
imp 10480 89
all 10481
imp 10482 89
imp 944 10483
imp 10479 10484
all 10485
spec 1158 2126 3384
spec 10486 1 10487
spec 10473 142 10488
imp 4663 2692
all 10490
all 10491
s 10474
+ 10493 1
= 10494 4669
imp 10495 89
all 10496
imp 10497 89
+ 4674 10474
= 17 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10498 10504
imp 10505 89
imp 10506 89
imp 10492 10507
imp 10508 89
imp 10509 89
imp 1966 10510
imp 10511 89
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
= 592 542
imp 10519 89
all 10520
imp 10521 89
= 4699 549
imp 10523 89
all 10524
imp 10525 89
imp 4708 4131
all 10527
all 10528
* 394 903
s 10530
+ 10531 1
= 10532 4717
imp 10533 89
all 10534
imp 10535 89
+ 4722 10530
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 10529 10545
imp 10546 89
imp 10547 89
imp 1966 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 7283 10459
imp 10556 10557
imp 10526 10558
= 4018 720
imp 10560 89
all 10561
imp 10562 89
imp 4759 4274
all 10564
all 10565
imp 10566 4779
imp 10567 89
imp 10568 89
imp 1966 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 5790 9459
imp 10578 89
imp 10579 89
imp 1966 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 944
imp 10577 10589
imp 10563 10590
all 10591
imp 4809 4347
all 10593
all 10594
imp 10595 4829
imp 10596 89
imp 10597 89
imp 1966 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 9435 944
imp 10606 10607
imp 4804 10608
all 10609
all 10610
imp 2368 9508
all 10612
all 10613
imp 10614 2387
imp 10615 89
imp 10616 89
imp 1966 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 9522 944
imp 10625 10626
imp 147 10627
all 10628
all 10629
all 10630
spec 2419 542 3384
spec 10631 313 10632
spec 10611 394 10633
spec 10592 2126 10634
spec 10559 1 10635
= 2669 142
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
spec 9569 127 9570
mp 10641 10642 3384
mp 10522 10636 10643
imp 2368 2692
all 10645
all 10646
imp 10647 2387
imp 10648 89
imp 10649 89
imp 1966 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 2466 4131
all 10659
all 10660
imp 10661 2486
imp 10662 89
imp 10663 89
imp 1966 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
* 127 903
s 10673
+ 10674 1
= 10675 4717
imp 10676 89
all 10677
imp 10678 89
+ 4722 10673
= 17 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10679 10685
imp 10686 89
imp 10687 89
imp 10529 10688
imp 10689 89
imp 10690 89
imp 1966 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10672 10699
all 6130
spec 2119 542 3384
spec 10701 127 10702
spec 10700 5 10703
mp 10658 10704 3384
mp 10518 10644 10705
mp 4076 10706 3384
mp 10467 10489 10707
imp 7283 1777
spec 10709 1 3384
mp 4076 10710 3384
mp 398 10708 10711
mp 10423 10463 10712
intro 10713
imp 10672 2707
spec 10715 5 3384
mp 10658 10716 3384
mp 10276 10714 10717
mp 89 3384 10718
intro 10719
gen 10720
mp 10414 10419 10721
intro 10722
dne 10723
mp 89 3384 10724
intro 10725
gen 10726
mp 10407 10412 10727
intro 10728
dne 10729
intro 10730
dne 10731
intro 10732
mp 2504 3384 10733
imp 10647 2540
imp 10735 89
imp 10736 89
imp 1966 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
spec 10417 17 10418
imp 944 2602
imp 8638 10749
all 10750
spec 1158 5 3384
spec 10751 1 10752
spec 1156 142 10753
= 5052 394
imp 10755 89
all 10756
imp 10757 89
= 4699 5065
imp 10759 89
all 10760
imp 10761 89
+ 5070 394
= 17 10763
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 10762 10768
imp 10769 89
imp 10770 89
imp 5063 10771
imp 10772 89
imp 10773 89
imp 1966 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
imp 10672 1154
imp 10782 10783
imp 10758 10784
= 9599 542
imp 10786 89
all 10787
imp 10788 89
imp 4046 4274
all 10790
all 10791
imp 10792 4065
imp 10793 89
imp 10794 89
imp 1966 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 10803 944
imp 5817 10804
imp 10789 10805
all 10806
= 9625 127
imp 10808 89
all 10809
imp 10810 89
= 184 4258
imp 10812 89
all 10813
imp 10814 89
imp 10815 4347
all 10816
all 10817
* 4805 5
s 10819
= 592 10820
imp 10821 89
all 10822
imp 10823 89
* 1 10820
+ 10825 142
= 17 10826
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 10824 10831
imp 10832 89
imp 10833 89
imp 10818 10834
imp 10835 89
imp 10836 89
imp 1966 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 10607
imp 10811 10846
all 10847
all 10848
spec 10631 394 10632
spec 10849 127 10850
spec 10807 5 10851
spec 10785 1 10852
mp 10640 10853 3384
mp 5047 10854 3384
mp 10745 10855 3384
mp 944 10754 10856
spec 396 17 3384
spec 10715 1 3384
mp 10745 10859 3384
mp 2553 10858 10860
intro 10861
mp 398 10857 10862
mp 2922 3384 10863
intro 10864
gen 10865
mp 10747 10748 10866
intro 10867
dne 10868
intro 10869
gen 10870
intro 10871
mp 2505 10734 10872
intro 10873
intro 10874
intro 10875
intro 10876
intro 10877
gen 10878
gen 10879
gen 10880
gen 10881
gen 10882
mp 2517 10405 10883
intro 10884
spec 10417 1 10418
imp 2695 5005
imp 10887 89
imp 10888 89
imp 1966 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
s 4544
+ 10898 1
= 10899 2472
imp 10900 89
all 10901
imp 10902 89
+ 2477 4544
= 17 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10903 10909
imp 10910 89
imp 10911 89
imp 2695 10912
imp 10913 89
imp 10914 89
imp 1966 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
* 549 142
s 10924
+ 10925 1
= 10926 4051
imp 10927 89
all 10928
imp 10929 89
+ 4056 10924
= 17 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10930 10936
imp 10937 89
imp 10938 89
imp 7208 10939
imp 10940 89
imp 10941 89
imp 1966 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
= 761 1
imp 9363 10951
imp 10950 10952
imp 9401 119
imp 7259 10954
all 10955
imp 9424 2270
imp 10957 89
imp 10958 89
imp 1966 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 9435 119
imp 10967 10968
all 10969
all 10970
spec 2286 542 3384
spec 10971 142 10972
spec 10956 268 10973
spec 10953 17 10974
= 10926 3086
imp 10976 89
all 10977
imp 10978 89
+ 3091 10924
= 17 10980
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 10979 10985
imp 10986 89
imp 10987 89
imp 5466 10988
imp 10989 89
imp 10990 89
imp 1966 10991
imp 10992 89
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
all 10997
imp 10998 89
+ 949 549
= 184 11000
imp 11001 89
all 11002
imp 11003 89
imp 11004 4131
all 11005
all 11006
s 8441
+ 11008 1
+ 896 394
s 11010
* 11011 5
s 11012
= 11009 11013
imp 11014 89
all 11015
imp 11016 89
* 1 11013
+ 11018 8441
= 17 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11017 11024
imp 11025 89
imp 11026 89
imp 11007 11027
imp 11028 89
imp 11029 89
imp 1966 11030
imp 11031 89
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
imp 4854 11038
+ 956 542
= 184 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 4274
all 11045
all 11046
s 5906
+ 11048 1
+ 903 142
s 11050
* 11051 5
s 11052
= 11049 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 5906
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 11066 89
imp 11047 11067
imp 11068 89
imp 11069 89
imp 1966 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 4288 11078
all 11079
= 4018 4051
imp 11081 89
all 11082
imp 11083 89
+ 4056 542
= 17 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11084 11090
imp 11091 89
imp 11092 89
imp 4049 11093
imp 11094 89
imp 11095 89
imp 1966 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
+ 4258 542
= 184 11105
imp 11106 89
all 11107
imp 11108 89
imp 11109 4347
all 11110
all 11111
+ 949 142
s 11113
* 11114 5
s 11115
= 2328 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 2326
= 17 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
imp 11129 89
imp 11112 11130
imp 11131 89
imp 11132 89
imp 1966 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 4361 11141
all 11142
all 11143
imp 7283 11144
imp 713 9508
all 11146
all 11147
imp 11148 2066
imp 11149 89
imp 11150 89
imp 1966 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 2322 9508
all 11160
all 11161
imp 11162 2346
imp 11163 89
imp 11164 89
imp 1966 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11159 11173
all 11174
all 11175
imp 4288 11176
all 11177
spec 2363 542 3384
spec 11178 394 11179
spec 11145 127 11180
mp 11104 11181 3384
spec 11080 5 11182
spec 11039 1 11183
mp 4623 11184 3384
subst 10999 505 142 3384 11185
mp 10923 10975 11186
mp 10897 11187 3384
= 268 268
= 1620 761
imp 11190 89
spec 11191 1 3384
refl 268
law 11193
mp 11189 11192 11194
intro 11195
subst 2461 268 17 11188 11196
mp 1645 3384 11197
intro 11198
gen 11199
mp 10409 10886 11200
intro 11201
dne 11202
mp 272 3384 11203
intro 11204
gen 11205
mp 146 3384 11206
intro 11207
dne 11208
intro 11209
intro 11210
intro 11211
gen 11212
gen 11213
gen 11214
gen 11215
gen 11216
mp 2420 10885 11217
intro 11218
+ 720 2078
= 184 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 2303
all 11225
all 11226
+ 542 591
s 11228
* 11229 5
s 11230
= 2328 11231
imp 11232 89
all 11233
imp 11234 89
* 1 11231
+ 11236 2326
= 17 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11235 11242
imp 11243 89
imp 11244 89
imp 11227 11245
imp 11246 89
imp 11247 89
imp 1966 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 3809 11256
all 11257
imp 2359 11258
all 11259
+ 549 0
= 184 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 2215
all 11266
all 11267
+ 394 0
s 11269
* 11270 5
s 11271
= 3034 11272
imp 11273 89
all 11274
imp 11275 89
* 1 11272
+ 11277 751
= 17 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11276 11283
imp 11284 89
imp 11285 89
imp 11268 11286
imp 11287 89
imp 11288 89
imp 1966 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 5284 11297
all 11298
ind 2359
+ 720 0
= 184 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 2303
all 11306
all 11307
+ 542 0
s 11309
* 11310 5
s 11311
= 695 11312
imp 11313 89
all 11314
imp 11315 89
* 1 11312
+ 11317 127
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
imp 11325 89
imp 11308 11326
imp 11327 89
imp 11328 89
imp 1966 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
spec 6669 1 6670
mp 5284 11338 3384
subst 1205 1 51 11339 3715
spec 53 5 3384
subst 1424 51 1 11340 11341
subst 6653 59 5 11342 6681
imp 3214 5387
imp 11344 89
imp 11345 89
imp 1966 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
= 1 3993
refl 3991
law 11356
subst 11355 3991 17 3997 11357
subst 11354 17 3991 11358 3384
subst 11337 5 59 11343 11359
intro 11360
gen 11361
mp 11299 11300 11362
imp 3745 2440
all 11364
all 11365
imp 11366 3764
imp 11367 89
imp 11368 89
imp 1966 11369
imp 11370 89
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 10745 5356
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11377 11382
spec 6736 5 6737
spec 11383 1 11384
mp 3809 11385 3384
+ 896 2470
= 184 11387
imp 11388 89
all 11389
imp 11390 89
imp 11391 2440
all 11392
all 11393
+ 3288 1
+ 549 593
s 11396
* 11397 5
s 11398
= 11395 11399
imp 11400 89
all 11401
imp 11402 89
* 1 11399
+ 11404 3287
= 17 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11403 11410
imp 11411 89
imp 11412 89
imp 11394 11413
imp 11414 89
imp 11415 89
imp 1966 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
+ 903 3861
= 184 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 2692
all 11430
all 11431
s 11220
* 11433 5
s 11434
= 695 11435
imp 11436 89
all 11437
imp 11438 89
* 1 11435
+ 11440 127
= 17 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11439 11446
imp 11447 89
imp 11448 89
imp 11432 11449
imp 11450 89
imp 11451 89
imp 1966 11452
imp 11453 89
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
* 268 394
* 761 542
= 11462 1
* 127 3810
* 142 2126
= 11465 1620
subst 1399 5 3810 3384 3418
refl 11464
law 11468
subst 11466 3810 5 11467 11469
* 1 2086
= 1 11465
= 11465 1
* 2246 394
* 4464 1
* 5 1620
= 11475 11476
spec 85 127 6961
spec 11477 394 11478
= 11462 5354
refl 11461
law 11481
subst 11480 268 2246 7892 11482
= 1 11462
* 1586 1
* 394 59
= 11485 11486
all 11487
spec 86 127 3384
spec 11488 1 11489
spec 5958 394 11490
subst 11484 11461 11464 11491 11482
subst 11473 11461 11474 11483 11492
subst 11473 11474 11471 11479 11493
subst 11472 11464 11471 11494 11469
subst 11463 11474 11471 11479 11483
subst 11463 11471 11464 11495 11496
subst 11463 11464 163 11470 11497
* 10924 896
s 11499
+ 11500 1
= 11501 3086
imp 11502 89
all 11503
imp 11504 89
+ 3091 11499
= 17 11506
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
imp 11505 11511
imp 11512 89
imp 11513 89
imp 3901 11514
imp 11515 89
imp 11516 89
imp 1966 11517
imp 11518 89
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
s 148
+ 142 183
+ 394 127
s 11528
= 11529 1
+ 17 142
+ 51 11531
+ 394 313
= 1 11533
= 11533 1
+ 142 3937
+ 394 3939
= 11537 1
+ 51 148
+ 51 11528
= 11540 246
spec 3944 17 3945
refl 11539
law 11543
subst 11541 148 11531 11542 11544
+ 394 246
+ 51 2518
= 11546 11547
+ 542 8
+ 5 2669
= 11549 11550
all 11551
spec 34 142 3384
spec 11552 51 11553
spec 11548 17 11554
subst 11538 11539 11532 11545 11555
= 11533 2518
refl 11527
law 11558
subst 11557 183 3937 4007 11559
subst 11535 11536 11532 11556 11560
subst 11534 11527 11532 11561 11559
+ 11531 51
+ 127 394
+ 11564 51
= 11565 1
+ 51 142
+ 17 11567
+ 127 246
+ 51 128
= 11569 11570
+ 142 8
+ 5 143
= 11572 11573
all 11574
spec 34 17 3384
spec 11575 51 11576
spec 11571 142 11577
+ 142 51
+ 17 11579
+ 394 51
+ 127 11581
= 11582 128
spec 3944 51 3945
refl 11580
law 11585
subst 11583 11579 11567 11584 11586
+ 11564 1
+ 127 2518
= 11588 11589
+ 142 5
+ 11591 1
= 11592 11572
all 11593
spec 23 17 3384
spec 11594 142 11595
spec 11590 51 11596
subst 11566 11580 11568 11587 11597
subst 11566 11568 11532 11578 11598
s 11531
= 1 11565
+ 11531 0
s 11602
+ 11564 0
s 11604
= 11605 208
add0 11531
law 11607
refl 11603
law 11609
subst 11606 11602 11531 11608 11610
addS 11531 0
law 11612
subst 11566 11603 11600 11611 11613
refl 11563
law 11615
subst 11601 11563 11600 11614 11616
= 11529 208
refl 11526
law 11619
subst 11618 148 11531 11542 11620
subst 11530 11600 11563 11617 11621
subst 11530 11563 11532 11599 11622
subst 11530 11532 11527 11562 11623
+ 896 549
= 184 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 2440
all 11630
all 11631
+ 549 394
s 11633
* 11634 5
s 11635
= 10899 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 4544
= 17 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
imp 11649 89
imp 11632 11650
imp 11651 89
imp 11652 89
imp 1966 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
+ 903 720
= 184 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 2692
all 11667
all 11668
s 2318
* 11670 5
s 11671
= 695 11672
imp 11673 89
all 11674
imp 11675 89
* 1 11672
+ 11677 127
= 17 11678
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11676 11683
imp 11684 89
imp 11685 89
imp 11669 11686
imp 11687 89
imp 11688 89
imp 1966 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
s 11662
= 184 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 2692
all 11703
all 11704
s 11670
* 11706 5
s 11707
= 4940 11708
imp 11709 89
all 11710
imp 11711 89
* 1 11708
+ 11713 4938
= 17 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 11712 11719
imp 11720 89
imp 11721 89
imp 11705 11722
imp 11723 89
imp 11724 89
imp 1966 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11697 11733
imp 2082 4131
all 11735
all 11736
= 10675 2091
imp 11738 89
all 11739
imp 11740 89
+ 2096 10673
= 17 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
imp 11749 89
imp 11737 11750
imp 11751 89
imp 11752 89
imp 1966 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 4145 11761
all 11762
spec 2119 394 3384
spec 11763 148 11764
spec 11734 268 11765
= 11009 11672
imp 11767 89
all 11768
imp 11769 89
+ 11677 8441
= 17 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11770 11776
imp 11777 89
imp 11778 89
imp 11669 11779
imp 11780 89
imp 11781 89
imp 1966 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 10745 11790
spec 11791 1 3384
mp 2454 11792 3384
mp 11661 11766 11793
subst 11525 11526 11527 11624 11794
subst 11460 11461 163 11498 11795
intro 11796
mp 3811 3384 3384
intro 11798
intro 11799
mp 3813 3384 11800
intro 11801
dne 11802
mp 3811 11797 11803
intro 11804
mp 2454 3384 3384
intro 11806
intro 11807
mp 3813 3384 11808
intro 11809
dne 11810
mp 2454 11805 11811
intro 11812
mp 3814 11813 3384
mp 11424 3384 11814
intro 11815
gen 11816
mp 3816 11386 11817
intro 11818
dne 11819
intro 11820
gen 11821
intro 11822
gen 11823
mp 11260 11363 11824
intro 11825
gen 11826
gen 11827
gen 11828
mp 2364 11219 11829
intro 11830
imp 3775 119
imp 5196 11832
all 11833
all 11834
imp 2285 11835
all 11836
imp 3709 119
imp 5235 11838
all 11839
all 11840
ind 2285
subst 768 51 1 6677 5289
intro 11843
intro 11844
gen 11845
gen 11846
mp 11841 11842 11847
= 127 17
= 5508 1
subst 1501 17 3810 7326 3453
= 5508 5354
imp 4076 768
imp 5733 11853
imp 7283 119
imp 5090 11855
all 11856
spec 11857 5 3384
spec 11854 1 11858
= 127 1971
imp 11860 89
imp 5436 11861
mp 5436 3384 3384
intro 11863
intro 11864
mp 11862 3384 11865
intro 11866
dne 11867
mp 5436 11859 11868
mp 2497 11869 7334
refl 1971
law 11871
subst 11852 5 1 11870 11872
subst 11850 3810 17 11851 11873
mp 11860 3384 3384
intro 11875
intro 11876
mp 11862 3384 11877
intro 11878
dne 11879
subst 9318 1971 17 11874 11880
mp 11849 3384 11881
intro 11882
gen 11883
mp 6790 6847 11884
intro 11885
dne 11886
mp 37 3384 11887
intro 11888
gen 11889
mp 5309 5367 11890
intro 11891
dne 11892
intro 11893
intro 11894
gen 11895
gen 11896
intro 11897
gen 11898
mp 11837 11848 11899
gen 11900
mp 2287 11831 11901
intro 11902
imp 5309 89
= 127 3810
imp 11905 89
imp 2497 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
* 593 17
s 11912
= 7 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 5
= 127 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
imp 11926 89
all 11927
= 394 348
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 337 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
all 11938
spec 365 5 3384
spec 11939 1 11940
spec 363 127 11941
= 142 5354
imp 11943 89
imp 4076 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
spec 11947 1 3384
= 142 1959
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 1957 11955
imp 11956 89
= 542 348
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 337 11962
imp 11963 89
= 542 2295
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 2294 11969
imp 11970 89
imp 11964 11971
imp 2368 11972
all 11973
all 11974
= 184 2373
imp 11976 89
all 11977
imp 11978 89
+ 2378 17
= 142 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 11987 89
imp 11975 11988
imp 11989 89
imp 11990 89
imp 11957 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
spec 2495 17 3384
= 846 4469
imp 11998 89
all 11999
imp 12000 89
* 1 4469
+ 12002 51
= 127 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
* 1974 142
s 12011
= 2202 12012
imp 12013 89
all 12014
imp 12015 89
* 1 12012
+ 12017 2200
= 394 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 12016 12023
imp 12024 89
imp 2036 12025
imp 2199 12026
all 12027
all 12028
imp 12029 11927
imp 12030 89
imp 12031 89
imp 12010 12032
imp 12033 89
spec 11994 5 3384
mp 12010 3384 3384
= 695 3861
imp 12037 89
all 12038
imp 12039 89
= 7 414
imp 12041 89
all 12042
imp 12043 89
* 1 414
+ 12045 5
= 542 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 12044 12051
imp 12052 89
* 1072 394
s 12054
= 2290 12055
imp 12056 89
all 12057
imp 12058 89
* 1 12055
+ 12060 2288
= 542 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12059 12066
imp 12067 89
imp 12053 12068
imp 12040 12069
* 1974 542
s 12071
= 2427 12072
imp 12073 89
all 12074
imp 12075 89
* 1 12072
+ 12077 2425
= 549 12078
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 12076 12083
imp 12084 89
imp 558 12085
imp 4708 12086
all 12087
spec 12088 5 3384
spec 12070 1 12089
= 5052 2470
imp 12091 89
all 12092
imp 12093 89
= 695 720
imp 12095 89
all 12096
imp 12097 89
= 9599 5
imp 12099 89
all 12100
imp 12101 89
imp 12102 4450
imp 12098 12103
spec 4463 542 4465
spec 12104 2078 12105
mp 2199 12106 3384
spec 117 542 3384
mp 12094 12107 12108
mp 3745 12090 12109
mp 2036 12110 3384
intro 12111
intro 12112
gen 12113
gen 12114
mp 12029 3384 12115
mp 11926 12116 3384
intro 12117
mp 12031 12036 12118
intro 12119
mp 12034 12035 12120
intro 12121
mp 11996 11997 12122
intro 12123
mp 2497 3384 12124
* 948 17
s 12126
= 2128 12127
imp 12128 89
all 12129
imp 12130 89
* 1 12127
+ 12132 2126
= 127 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
imp 12131 12138
imp 12139 89
= 592 12127
imp 12141 89
all 12142
imp 12143 89
+ 12132 142
= 127 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12144 12150
imp 12151 89
* 4667 127
s 12153
= 4699 12154
imp 12155 89
all 12156
imp 12157 89
* 1 12154
+ 12159 394
= 142 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12158 12165
imp 12166 89
= 7 12154
imp 12168 89
all 12169
imp 12170 89
+ 12159 5
= 142 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 12179 9318
imp 12167 12180
* 4715 142
s 12182
= 184 12183
imp 12184 89
all 12185
imp 12186 89
* 1 12183
+ 12188 17
= 394 12189
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12187 12194
imp 12195 89
= 7 12183
imp 12197 89
all 12198
imp 12199 89
+ 12188 5
= 394 12201
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12200 12206
imp 12207 89
imp 12208 119
imp 12196 12209
all 12210
= 184 414
imp 12212 89
all 12213
imp 12214 89
+ 12045 17
= 542 12216
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
imp 12215 12221
imp 12222 89
imp 12053 119
imp 12223 12224
all 12225
all 12226
= 549 492
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 490 12232
imp 12233 89
= 549 647
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
imp 646 12239
imp 12240 89
imp 12241 119
imp 12234 12242
all 12243
all 12244
all 12245
spec 660 17 3384
spec 12246 5 12247
spec 12227 591 12248
spec 12211 127 12249
spec 12181 3810 12250
mp 12152 12251 3384
= 4699 593
imp 12253 89
all 12254
imp 12255 89
= 4018 2078
imp 12257 89
all 12258
imp 12259 89
* 2078 127
s 12261
= 7 12262
imp 12263 89
all 12264
imp 12265 89
* 1 12262
+ 12267 5
= 142 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 12266 12273
imp 12274 89
= 2049 12154
imp 12276 89
all 12277
imp 12278 89
+ 12159 2047
= 142 12280
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
imp 12279 12285
imp 12286 89
imp 12275 12287
imp 12260 12288
imp 3745 12026
all 12290
spec 12291 142 3384
spec 12289 1 12292
spec 107 591 3384
mp 12256 12293 12294
mp 11926 12295 3384
mp 12140 12252 12296
mp 11905 12125 12297
intro 12298
mp 11908 11950 12299
intro 12300
mp 11949 3384 12301
intro 12302
gen 12303
mp 11928 11942 12304
intro 12305
dne 12306
intro 12307
mp 2183 3384 3384
intro 12309
intro 12310
mp 2185 3384 12311
intro 12312
dne 12313
mp 2183 12308 12314
intro 12315
mp 2085 3384 3384
intro 12317
intro 12318
mp 2185 3384 12319
intro 12320
dne 12321
mp 2085 12316 12322
intro 12323
mp 2186 3384 3384
intro 12325
intro 12326
mp 2188 3384 12327
intro 12328
dne 12329
mp 2186 12324 12330
intro 12331
mp 1966 3384 3384
intro 12333
intro 12334
mp 2188 3384 12335
intro 12336
dne 12337
mp 1966 12332 12338
intro 12339
mp 2189 12340 3384
mp 11911 3384 12341
intro 12342
gen 12343
mp 2191 3384 12344
intro 12345
dne 12346
mp 11904 3384 12347
intro 12348
gen 12349
mp 2194 3384 12350
intro 12351
dne 12352
intro 12353
gen 12354
gen 12355
gen 12356
mp 2257 11903 12357
intro 12358
= 592 4469
imp 12360 89
all 12361
imp 12362 89
+ 12002 142
= 127 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12363 12369
imp 12370 89
= 7 4469
imp 12372 89
all 12373
imp 12374 89
+ 12002 5
= 127 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12375 12381
imp 12382 89
= 127 1
imp 12383 12384
imp 12371 12385
= 184 4480
imp 12387 89
all 12388
imp 12389 89
* 1 4480
+ 12391 17
= 142 12392
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 12390 12397
imp 12398 89
= 7 4480
imp 12400 89
all 12401
imp 12402 89
+ 12391 5
= 142 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12403 12409
imp 12410 89
imp 12411 119
imp 12399 12412
all 12413
= 542 492
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 490 12419
imp 12420 89
= 542 647
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 646 12426
imp 12427 89
imp 12428 119
imp 12421 12429
all 12430
all 12431
all 12432
spec 660 5 3384
spec 12433 1 12434
spec 658 0 12435
spec 12414 17 12436
spec 12386 51 12437
mp 2156 12438 3384
mp 1966 12439 3384
intro 12440
mp 2156 3384 3384
intro 12442
intro 12443
mp 2158 3384 12444
intro 12445
dne 12446
mp 2156 12441 12447
intro 12448
mp 2144 3384 3384
intro 12450
intro 12451
mp 2158 3384 12452
intro 12453
dne 12454
mp 2144 12449 12455
intro 12456
mp 2159 3384 3384
intro 12458
intro 12459
mp 2161 3384 12460
intro 12461
dne 12462
mp 2159 12457 12463
intro 12464
mp 2161 3384 12335
intro 12466
dne 12467
mp 1966 12465 12468
intro 12469
mp 2162 12470 3384
mp 3433 3384 12471
intro 12472
gen 12473
mp 2164 3384 12474
intro 12475
dne 12476
mp 1201 3384 12477
intro 12478
gen 12479
mp 2167 3384 12480
intro 12481
dne 12482
intro 12483
gen 12484
gen 12485
mp 2171 12359 12486
intro 12487
imp 2195 89
all 12489
imp 12490 89
imp 2123 12491
all 12492
imp 2168 89
all 12494
imp 12495 89
ind 2123
spec 12494 51 3384
mp 2005 12498 6412
intro 12499
mp 12496 12497 12500
imp 3775 89
all 12502
imp 12503 89
spec 12502 2552 3384
s 4437
+ 12506 1
= 12507 3750
imp 12508 89
all 12509
imp 12510 89
+ 3755 4437
= 17 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12511 12517
imp 12518 89
imp 12519 89
imp 3748 12520
imp 12521 89
imp 12522 89
imp 1966 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 2245 12531
s 5905
+ 12533 1
= 12534 2091
imp 12535 89
all 12536
imp 12537 89
+ 2096 5905
= 17 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12538 12544
imp 12545 89
imp 12546 89
imp 3798 12547
imp 12548 89
imp 12549 89
imp 1966 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 2317 12558
all 12559
spec 2119 17 3384
spec 12560 5 12561
spec 12532 1 12562
mp 2077 12563 3384
mp 2116 12505 12564
intro 12565
mp 12504 3384 12566
intro 12567
gen 12568
mp 2122 3384 12569
intro 12570
dne 12571
intro 12572
gen 12573
mp 12493 12501 12574
gen 12575
mp 2125 12488 12576
intro 12577
s 8142
+ 12579 1
= 12580 3750
imp 12581 89
all 12582
imp 12583 89
+ 3755 8142
= 17 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12584 12590
imp 12591 89
imp 12592 89
imp 3748 12593
imp 12594 89
imp 12595 89
imp 1966 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
s 8859
+ 12605 1
= 12606 4669
imp 12607 89
all 12608
imp 12609 89
+ 4674 8859
= 17 12611
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 12610 12616
imp 12617 89
imp 12618 89
imp 4666 12619
imp 12620 89
imp 12621 89
imp 1966 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
all 12628
imp 12629 89
imp 1041 355
imp 4663 12631
all 12632
all 12633
imp 12634 89
imp 12618 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 558 355
imp 4708 12643
all 12644
all 12645
imp 12646 89
imp 6826 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 12652 89
all 12653
imp 12654 89
= 896 722
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 719 12660
imp 12661 89
imp 12662 355
imp 713 12663
all 12664
all 12665
imp 12666 89
imp 709 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
all 12675
all 12676
spec 745 5 3384
spec 12677 1 12678
spec 743 313 12679
spec 12655 945 12680
* 542 720
s 12682
+ 12683 1
= 12684 4717
imp 12685 89
all 12686
imp 12687 89
+ 4722 12682
= 17 12689
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 12688 12694
imp 12695 89
imp 12696 89
imp 4711 12697
imp 12698 89
imp 12699 89
imp 1966 12700
imp 12701 89
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
* 549 896
s 12709
+ 12710 1
= 12711 4765
imp 12712 89
all 12713
imp 12714 89
+ 4770 12709
= 17 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12715 12721
imp 12722 89
imp 12723 89
imp 4762 12724
imp 12725 89
imp 12726 89
imp 1966 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
= 127 1959
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 1957 12740
imp 12741 89
= 394 2432
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 2431 12747
imp 12748 89
imp 11935 12749
imp 4708 12750
all 12751
all 12752
= 127 12689
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12688 12758
imp 12759 89
imp 12760 89
imp 12753 12761
imp 12762 89
imp 12763 89
imp 12742 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
spec 12733 5 3384
spec 12767 1 3384
= 846 4480
imp 12772 89
all 12773
imp 12774 89
+ 12391 51
= 142 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12775 12781
imp 12782 89
= 246 2078
imp 12784 89
all 12785
imp 12786 89
= 246 2470
imp 12788 89
all 12789
imp 12790 89
= 7 863
imp 12792 89
all 12793
imp 12794 89
+ 868 5
= 394 12796
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
imp 12795 12801
imp 12802 89
imp 12803 12383
imp 12791 12804
spec 12633 0 3384
spec 12805 51 12806
spec 250 394 3384
mp 12787 12807 12808
mp 12783 12809 3384
mp 1966 3384 12810
= 5 549
imp 12812 89
* 1974 394
s 12814
= 2290 12815
imp 12816 89
all 12817
imp 12818 89
* 1 12815
+ 12820 2288
= 542 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12819 12826
imp 12827 89
+ 1974 1
= 12829 3861
imp 12830 89
all 12831
imp 12832 89
= 1273 4704
imp 12834 89
all 12835
imp 12836 89
* 1072 542
s 12838
= 7 12839
imp 12840 89
all 12841
imp 12842 89
* 1 12839
+ 12844 5
= 549 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12843 12850
imp 12851 89
* 1072 142
s 12853
= 7 12854
imp 12855 89
all 12856
imp 12857 89
* 1 12854
+ 12859 5
= 394 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12858 12865
imp 12866 89
imp 12852 12867
imp 12837 12868
imp 729 1041
imp 4759 12870
all 12871
spec 12872 6 3384
spec 12869 5945 12873
= 1273 6
imp 12875 89
all 12876
imp 12877 89
imp 4450 12878
spec 190 6 3384
spec 12879 549 12880
mp 2368 12881 3384
mp 12833 12874 12882
= 695 896
imp 12884 89
all 12885
imp 12886 89
= 2427 12839
imp 12888 89
all 12889
imp 12890 89
+ 12844 2425
= 549 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 1068 12899
imp 12887 12900
* 1974 549
s 12902
= 2679 12903
imp 12904 89
all 12905
imp 12906 89
* 1 12903
+ 12908 2677
= 720 12909
imp 12910 89
all 12911
imp 12912 89
imp 12913 89
imp 12907 12914
imp 12915 89
imp 729 12916
imp 4046 12917
all 12918
spec 12919 5 3384
spec 12901 1 12920
mp 2368 12921 3384
all 12872
imp 4809 2022
all 12924
all 12925
= 695 4704
imp 12927 89
all 12928
imp 12929 89
imp 654 1068
imp 12930 12931
imp 12926 12932
s 956
= 184 12934
imp 12935 89
all 12936
imp 12937 89
* 183 896
s 12939
= 7 12940
imp 12941 89
all 12942
imp 12943 89
* 1 12940
+ 12945 5
= 903 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 12944 12951
imp 12952 89
imp 12953 729
imp 12938 12954
all 12955
all 12956
imp 1041 729
imp 4759 12958
imp 12957 12959
all 12960
* 183 903
s 12962
= 7 12963
imp 12964 89
all 12965
imp 12966 89
* 1 12963
+ 12968 5
= 949 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12967 12974
imp 12975 89
imp 12976 2021
imp 541 12977
all 12978
all 12979
imp 558 2021
imp 2029 12981
imp 12980 12982
all 12983
all 12984
* 183 949
s 12986
= 7 12987
imp 12988 89
all 12989
imp 12990 89
* 1 12987
+ 12992 5
= 956 12993
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12991 12998
imp 12999 89
= 903 551
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 548 13005
imp 13006 89
imp 13000 13007
imp 541 13008
all 13009
all 13010
= 720 673
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 671 13016
imp 13017 89
imp 13018 12953
imp 2029 13019
imp 13011 13020
all 13021
all 13022
all 13023
* 183 956
s 13025
= 7 13026
imp 13027 89
all 13028
imp 13029 89
* 1 13026
+ 13031 5
= 4258 13032
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 13030 13037
imp 13038 89
imp 13039 558
imp 541 13040
all 13041
all 13042
imp 2036 12976
imp 2029 13044
imp 13043 13045
all 13046
all 13047
all 13048
all 13049
= 4331 2014
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 2012 13055
imp 13056 89
imp 13057 558
imp 541 13058
all 13059
all 13060
= 956 551
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
imp 548 13066
imp 13067 89
imp 2036 13068
imp 2029 13069
imp 13061 13070
all 13071
all 13072
all 13073
all 13074
all 13075
spec 2045 394 3384
spec 13076 142 13077
spec 13050 127 13078
spec 13024 17 13079
spec 12985 2470 13080
spec 12961 5 13081
spec 12933 1 13082
mp 12923 13083 3384
mp 4663 13084 3384
mp 355 13085 3384
mp 1041 12922 13086
mp 12828 12883 13087
intro 13088
= 25 720
imp 13090 89
all 13091
imp 13092 89
imp 769 4450
imp 136 13094
spec 225 5 3384
spec 13095 549 13096
= 695 6
imp 13098 89
all 13099
imp 13100 89
imp 13101 136
spec 282 5 3384
spec 13102 549 13103
mp 4663 13104 3384
mp 13093 13097 13105
mp 12813 13106 3384
mp 2368 13089 13107
mp 2302 3384 13108
intro 13109
s 8796
+ 13111 1
s 6
* 13113 142
s 13114
= 13112 13115
imp 13116 89
all 13117
imp 13118 89
* 1 13115
+ 13120 8796
= 394 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
imp 13119 13126
imp 13127 89
subst 1399 5 549 3384 3418
* 4813 142
s 13130
= 2427 13131
imp 13132 89
all 13133
imp 13134 89
* 1 13131
+ 13136 2425
= 394 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13135 13142
imp 13143 89
* 3861 127
s 13145
= 7 13146
imp 13147 89
all 13148
imp 13149 89
* 1 13146
+ 13151 5
= 142 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13150 13157
imp 13158 89
= 4800 13146
imp 13160 89
all 13161
imp 13162 89
+ 13151 549
= 142 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13163 13169
imp 13170 89
* 4704 142
s 13172
= 6009 13173
imp 13174 89
all 13175
imp 13176 89
* 1 13173
+ 13178 720
= 394 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13177 13184
imp 13185 89
= 7 13173
imp 13187 89
all 13188
imp 13189 89
+ 13178 5
= 394 13191
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13190 13196
imp 13197 89
= 549 1
imp 13198 13199
imp 13186 13200
* 4755 394
s 13202
= 184 13203
imp 13204 89
all 13205
imp 13206 89
* 1 13203
+ 13208 17
= 542 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13207 13214
imp 13215 89
= 7 13203
imp 13217 89
all 13218
imp 13219 89
+ 13208 5
= 542 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13220 13226
imp 13227 89
imp 13228 119
imp 13216 13229
all 13230
imp 1068 119
imp 891 13232
all 13233
all 13234
= 720 492
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 490 13240
imp 13241 89
= 720 647
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
imp 646 13247
imp 13248 89
imp 13249 119
imp 13242 13250
all 13251
all 13252
all 13253
spec 660 127 3384
spec 13254 17 13255
spec 13235 549 13256
spec 13231 542 13257
spec 13201 1 13258
* 3861 394
s 13260
= 4800 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 549
= 542 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
= 6009 3861
imp 13275 89
all 13276
imp 13277 89
+ 4704 1
= 13279 4704
imp 13280 89
all 13281
imp 13282 89
* 4704 542
s 13284
= 7 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 5
= 549 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
imp 13298 13198
imp 13283 13299
spec 12872 549 3384
spec 13300 542 13301
spec 107 2470 3384
mp 13278 13302 13303
mp 13274 13304 3384
mp 13171 13259 13305
= 184 455
imp 13307 89
all 13308
imp 13309 89
* 1 455
+ 13311 17
= 394 13312
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 13310 13317
imp 13318 89
subst 13319 5 549 3384 3384
mp 13159 13306 13320
subst 13144 542 1 13321 3384
subst 13128 549 5 13129 13322
mp 2302 3384 13323
intro 13324
mp 12813 13110 13325
intro 13326
dne 13327
intro 13328
intro 13329
gen 13330
gen 13331
mp 4666 3384 13332
mp 12618 13333 3384
intro 13334
mp 12621 12811 13335
intro 13336
mp 12624 12771 13337
intro 13338
mp 12769 12770 13339
intro 13340
intro 13341
mp 12634 3384 3384
intro 13343
intro 13344
mp 12636 3384 13345
intro 13346
dne 13347
mp 12634 13342 13348
intro 13349
mp 12618 3384 3384
intro 13351
intro 13352
mp 12636 3384 13353
intro 13354
dne 13355
mp 12618 13350 13356
intro 13357
mp 12637 13358 3384
mp 12735 3384 13359
intro 13360
gen 13361
mp 12639 3384 13362
intro 13363
dne 13364
mp 12708 3384 13365
intro 13366
gen 13367
mp 12642 12681 13368
intro 13369
dne 13370
intro 13371
mp 709 3384 3384
intro 13373
intro 13374
mp 2067 3384 13375
intro 13376
dne 13377
mp 709 13372 13378
intro 13379
mp 2065 3384 3384
intro 13381
intro 13382
mp 2067 3384 13383
intro 13384
dne 13385
mp 2065 13380 13386
intro 13387
mp 2068 3384 3384
intro 13389
intro 13390
mp 2070 3384 13391
intro 13392
dne 13393
mp 2068 13388 13394
intro 13395
mp 2070 3384 12335
intro 13397
dne 13398
mp 1966 13396 13399
intro 13400
mp 2071 13401 3384
mp 12630 3384 13402
intro 13403
gen 13404
mp 2073 3384 13405
intro 13406
dne 13407
mp 12604 3384 13408
intro 13409
gen 13410
mp 2076 3384 13411
intro 13412
dne 13413
intro 13414
gen 13415
gen 13416
gen 13417
mp 2120 12578 13418
intro 13419
imp 927 89
all 13421
imp 2021 89
all 13423
imp 13424 89
= 903 348
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 337 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
all 13435
spec 365 542 3384
spec 13436 394 13437
spec 13425 5 13438
= 184 914
imp 13440 89
all 13441
imp 13442 89
+ 919 17
= 720 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13443 13449
imp 13450 89
* 591 720
s 13452
= 7 13453
imp 13454 89
all 13455
imp 13456 89
* 1 13453
+ 13458 5
= 896 13459
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 13457 13464
imp 13465 89
* 591 542
s 13467
= 184 13468
imp 13469 89
all 13470
imp 13471 89
* 1 13468
+ 13473 17
= 549 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
imp 13472 13479
imp 13480 89
= 7 13468
imp 13482 89
all 13483
imp 13484 89
+ 13473 5
= 549 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
imp 13493 119
imp 13481 13494
* 593 549
s 13496
= 184 13497
imp 13498 89
all 13499
imp 13500 89
* 1 13497
+ 13502 17
= 720 13503
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 13501 13508
imp 13509 89
= 7 13497
imp 13511 89
all 13512
imp 13513 89
+ 13502 5
= 720 13515
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 13514 13520
imp 13521 89
imp 13522 119
imp 13510 13523
all 13524
= 7 1043
imp 13526 89
all 13527
imp 13528 89
+ 1048 5
= 896 13530
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 13529 13535
imp 13536 89
imp 13537 119
imp 1056 13538
all 13539
all 13540
= 903 492
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 490 13546
imp 13547 89
= 903 647
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 646 13553
imp 13554 89
imp 13555 119
imp 13548 13556
all 13557
all 13558
all 13559
spec 660 394 3384
spec 13560 142 13561
spec 13541 17 13562
spec 13525 1 13563
spec 13495 5 13564
= 695 142
imp 13566 89
all 13567
imp 13568 89
= 592 394
imp 13570 89
all 13571
imp 13572 89
imp 13466 13493
imp 13573 13574
imp 713 12954
all 13576
spec 13577 17 3384
spec 13575 1 13578
mp 13569 13579 3384
mp 927 13580 3384
mp 12053 13565 13581
mp 12223 13582 3384
subst 13466 1 5 13583 3384
mp 13451 3384 13584
intro 13585
gen 13586
mp 13422 13439 13587
intro 13588
dne 13589
intro 13590
intro 13591
intro 13592
gen 13593
gen 13594
gen 13595
gen 13596
gen 13597
gen 13598
gen 13599
mp 2046 13420 13600
intro 13601
= 51 1959
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 1957 13607
imp 13608 89
= 51 348
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 337 13614
imp 13615 89
s 4464
+ 13617 1
= 13618 1976
imp 13619 89
all 13620
imp 13621 89
+ 1981 4464
= 51 13623
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 13622 13628
imp 13629 89
imp 13616 13630
imp 1970 13631
all 13632
all 13633
imp 13609 89
imp 13634 13635
imp 13636 89
imp 13637 89
imp 13609 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
spec 2003 51 3384
s 1233
= 846 13645
imp 13646 89
all 13647
imp 13648 89
* 1 13645
+ 13650 51
= 51 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13649 13656
imp 13657 89
* 183 51
s 13659
= 7 13660
imp 13661 89
all 13662
imp 13663 89
* 1 13660
+ 13665 5
= 51 13666
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 13664 13671
imp 13672 89
s 7872
+ 13674 1
* 1974 51
s 13676
= 13675 13677
imp 13678 89
all 13679
imp 13680 89
* 1 13677
+ 13682 7872
= 51 13683
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 13681 13688
imp 13689 89
imp 13673 13690
imp 1970 13691
all 13692
all 13693
imp 13658 89
imp 13694 13695
imp 13696 89
imp 13697 89
imp 13658 13698
imp 13699 89
spec 13641 51 3384
+ 845 0
= 13702 13645
spec 13647 0 3384
= 13702 1
+ 51 51
= 1 13645
= 13645 1
= 1 13706
= 13706 1
+ 51 0
s 13711
= 13712 208
add0 51
law 13714
refl 13712
law 13716
subst 13713 13711 51 13715 13717
addS 51 0
law 13719
subst 13710 13712 845 13718 13720
refl 13706
law 13722
subst 13709 13706 845 13721 13723
= 13645 208
refl 13645
law 13726
subst 13725 1233 51 6478 13727
subst 13708 845 13706 13724 13728
subst 13707 13645 13706 13729 13727
+ 13706 0
add0 13706
law 13732
= 13702 8404
refl 13702
law 13735
subst 13734 845 13706 13724 13736
subst 13705 13731 13706 13733 13737
subst 13705 13706 13645 13730 13738
mp 13703 13704 13739
intro 13740
mp 13649 3384 13741
* 0 13645
+ 13743 51
= 51 13744
spec 13653 0 3384
= 1 13744
= 13744 1
+ 0 51
spec 3 51 3384
+ 1 51
= 13744 13751
= 13743 1
* 0 13706
spec 49 13706 3384
= 13743 48
refl 13743
law 13757
subst 13756 13645 13706 13729 13758
subst 13753 13754 0 13755 13759
refl 13744
law 13761
subst 13752 13743 0 13760 13762
subst 13748 13749 51 13750 13763
subst 13747 13744 51 13764 13762
mp 13745 13746 13765
intro 13766
mp 13655 13742 13767
intro 13768
mp 13658 3384 13769
= 184 17
imp 13771 89
all 13772
imp 13773 89
spec 196 5 3384
= 2 17
imp 13776 89
all 13777
imp 13778 89
= 695 0
imp 13780 89
all 13781
imp 13782 89
imp 112 4450
imp 13783 13784
spec 4463 0 4465
spec 13785 5 13786
mp 1970 13787 3384
spec 112 5 3384
mp 13779 13788 13789
mp 13774 13775 13790
intro 13791
dne 13792
intro 13793
intro 13794
gen 13795
gen 13796
mp 13694 3384 13797
mp 13658 13798 13769
intro 13799
mp 13697 13770 13800
intro 13801
mp 13700 13701 13802
intro 13803
mp 13643 13644 13804
intro 13805
gen 13806
mp 2006 13602 13807
intro 13808
= 0 17
spec 5113 17 5114
mp 523 13811 3384
subst 1501 17 0 3384 3453
mp 13810 13812 13813
intro 13814
mp 1760 8432 13815
= 5885 235
imp 13817 11849
= 5888 236
= 142 5
imp 13819 13820
all 13821
spec 244 17 3384
spec 13822 5 13823
spec 13818 1 13824
= 268 70
= 6381 1
= 751 1
subst 13828 163 7872 8608 3384
subst 13827 378 7872 13829 7517
subst 13826 127 208 3384 13830
mp 237 13825 13831
mp 37 3384 13832
intro 13833
gen 13834
mp 8431 13816 13835
intro 13836
dne 13837
intro 13838
intro 13839
gen 13840
gen 13841
gen 13842
mp 1951 13809 13843
intro 13844
* 6 549
s 13846
= 4699 13847
imp 13848 89
all 13849
imp 13850 89
* 1 13847
+ 13852 394
= 720 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
imp 13860 89
imp 453 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 2602 13866
imp 2021 13867
all 13868
imp 393 13869
all 13870
* 591 549
s 13872
= 7 13873
imp 13874 89
all 13875
imp 13876 89
* 1 13873
+ 13878 5
= 720 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13877 13884
imp 13885 89
* 6 542
s 13887
= 592 13888
imp 13889 89
all 13890
imp 13891 89
* 1 13888
+ 13893 142
= 549 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13892 13899
imp 13900 89
imp 13901 89
imp 760 13902
imp 13903 89
imp 13904 89
all 13905
imp 13906 89
imp 1154 13907
imp 13886 13908
= 128 127
imp 13910 89
all 13911
imp 13912 89
spec 13870 17 3384
spec 107 17 3384
mp 13913 13914 13915
spec 13909 1 13916
mp 1068 13917 3384
mp 944 13918 3384
intro 13919
* 1974 720
s 13921
= 7 13922
imp 13923 89
all 13924
imp 13925 89
* 1 13922
+ 13927 5
= 896 13928
imp 13929 89
all 13930
imp 13931 89
imp 13932 89
imp 13926 13933
imp 13934 89
imp 317 13861
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 2602 13940
imp 13935 13941
all 13942
imp 786 13943
imp 13870 13944
all 13945
= 2 127
imp 13947 89
all 13948
imp 13949 89
* 51 549
s 13951
= 7 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 5
= 720 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
imp 2824 13902
imp 13966 89
imp 13967 89
all 13968
imp 13969 89
imp 1154 13970
imp 13965 13971
all 13972
imp 13950 13973
ind 13870
= 268 51
imp 13976 89
all 13977
imp 13978 89
spec 1475 17 3384
mp 1867 13980 3384
= 846 13952
imp 13982 89
all 13983
imp 13984 89
+ 13957 51
= 720 13986
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 13985 13991
imp 13992 89
* 51 720
s 13994
= 184 13995
imp 13996 89
all 13997
imp 13998 89
* 1 13995
+ 14000 17
= 896 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13999 14006
imp 14007 89
= 7 13995
imp 14009 89
all 14010
imp 14011 89
+ 14000 5
= 896 14013
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 14012 14018
imp 14019 89
imp 14020 119
imp 14008 14021
* 51 896
s 14023
= 184 14024
imp 14025 89
all 14026
imp 14027 89
* 1 14024
+ 14029 17
= 903 14030
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
imp 14028 14035
imp 14036 89
= 7 14024
imp 14038 89
all 14039
imp 14040 89
+ 14029 5
= 903 14042
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 14041 14047
imp 14048 89
imp 14049 119
imp 14037 14050
all 14051
* 313 903
s 14053
= 184 14054
imp 14055 89
all 14056
imp 14057 89
* 1 14054
+ 14059 17
= 949 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14058 14065
imp 14066 89
= 7 14054
imp 14068 89
all 14069
imp 14070 89
+ 14059 5
= 949 14072
imp 14073 89
all 14074
imp 14075 89
imp 14076 89
imp 14071 14077
imp 14078 89
imp 14079 119
imp 14067 14080
all 14081
all 14082
= 956 492
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 490 14088
imp 14089 89
= 956 647
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 646 14095
imp 14096 89
imp 14097 119
imp 14090 14098
all 14099
all 14100
all 14101
spec 660 549 3384
spec 14102 542 14103
spec 14083 0 14104
spec 14052 1 14105
spec 14022 51 14106
mp 13965 14107 3384
mp 13993 14108 3384
subst 2602 1 51 14109 3384
mp 13979 13981 14110
intro 14111
dne 14112
intro 14113
intro 14114
gen 14115
intro 14116
mp 13974 13975 14117
= 7 898
imp 14119 89
all 14120
imp 14121 89
+ 904 5
= 903 14123
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 14122 14128
imp 14129 89
imp 14130 89
all 14131
imp 12976 89
all 14133
imp 14134 89
= 956 348
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 337 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
all 14145
spec 365 720 3384
spec 14146 549 14147
spec 14135 5 14148
= 7 591
imp 14150 89
all 14151
imp 14152 89
* 6 720
s 14154
= 4018 14155
imp 14156 89
all 14157
imp 14158 89
* 1 14155
+ 14160 542
= 896 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14159 14166
imp 14167 89
imp 14168 89
imp 14153 14169
imp 14170 89
imp 14171 89
all 14172
imp 14173 89
imp 13466 89
all 14175
imp 12953 89
all 14177
imp 14178 89
= 949 348
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 337 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
all 14189
spec 365 549 3384
spec 14190 542 14191
spec 14179 17 14192
= 7 593
imp 14194 89
all 14195
imp 14196 89
* 6 896
s 14198
= 4800 14199
imp 14200 89
all 14201
imp 14202 89
* 1 14199
+ 14204 549
= 903 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14203 14210
imp 14211 89
imp 14212 89
imp 14197 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 760 14213
imp 14219 89
imp 14220 89
all 14221
* 591 903
s 14223
= 184 14224
imp 14225 89
all 14226
imp 14227 89
* 1 14224
+ 14229 17
= 949 14230
imp 14231 89
all 14232
imp 14233 89
imp 14234 89
imp 14228 14235
imp 14236 89
* 593 949
s 14238
= 7 14239
imp 14240 89
all 14241
imp 14242 89
* 1 14239
+ 14244 5
= 956 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14243 14250
imp 14251 89
* 6 903
s 14253
= 6009 14254
imp 14255 89
all 14256
imp 14257 89
* 1 14254
+ 14259 720
= 949 14260
imp 14261 89
all 14262
imp 14263 89
imp 14264 89
imp 14258 14265
imp 14266 89
imp 14267 89
imp 8482 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 9351 14273
imp 14252 14274
= 143 549
imp 14276 89
all 14277
imp 14278 89
= 592 549
imp 14280 89
all 14281
imp 14282 89
= 143 591
imp 14284 89
all 14285
imp 14286 89
= 4699 5
imp 14288 89
all 14289
imp 14290 89
imp 14291 9317
imp 5612 14292
imp 123 5620
imp 9407 14294
all 14295
spec 140 127 3384
spec 14296 313 14297
spec 14293 542 14298
spec 117 127 3384
mp 14287 14299 14300
mp 14283 14301 3384
mp 14279 3384 14302
spec 14275 5 14303
mp 14237 14304 3384
= 2719 1069
imp 14306 89
all 14307
imp 14308 89
imp 2763 8500
imp 14309 14310
imp 14310 14309
imp 14312 89
imp 14311 14313
imp 5868 89
= 6967 69
imp 14316 89
all 14317
imp 14318 89
imp 9888 9351
imp 14319 14320
imp 14320 14319
imp 14322 89
imp 14321 14323
imp 14324 89
imp 14315 14325
= 1 720
imp 1204 14327
imp 8079 14328
all 14329
imp 14330 89
imp 9382 14331
imp 14332 89
imp 10167 9389
imp 9060 14334
imp 14334 9060
imp 14336 89
imp 14335 14337
imp 14338 89
imp 14333 14339
all 14340
spec 1877 394 3384
spec 14341 1 14342
spec 14326 5 14343
mp 5546 14344 3384
mp 14311 3384 3384
intro 14346
intro 14347
mp 14314 14345 14348
intro 14349
dne 14350
= 1 1069
* 2089 903
s 14353
= 695 14354
imp 14355 89
all 14356
imp 14357 89
* 1 14354
+ 14359 127
= 949 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14358 14365
imp 14366 89
= 1071 14354
imp 14368 89
all 14369
imp 14370 89
+ 14359 1069
= 949 14372
imp 14373 89
all 14374
imp 14375 89
imp 14376 89
imp 14371 14377
imp 14378 89
s 929
+ 14380 1
= 14381 951
imp 14382 89
all 14383
imp 14384 89
+ 957 929
= 956 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14385 14391
imp 14392 89
= 7 951
imp 14394 89
all 14395
imp 14396 89
+ 957 5
= 956 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14397 14403
imp 14404 89
= 1069 1
imp 14405 14406
imp 14393 14407
* 4667 956
s 14409
= 184 14410
imp 14411 89
all 14412
imp 14413 89
* 1 14410
+ 14415 17
= 4258 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14414 14421
imp 14422 89
= 7 14410
imp 14424 89
all 14425
imp 14426 89
+ 14415 5
= 4258 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14427 14433
imp 14434 89
imp 14435 119
imp 14423 14436
all 14437
* 313 4258
s 14439
= 184 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 17
= 4331 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
= 7 14440
imp 14454 89
all 14455
imp 14456 89
+ 14445 5
= 4331 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
imp 14465 119
imp 14453 14466
all 14467
all 14468
= 9492 492
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 490 14474
imp 14475 89
= 9492 647
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 646 14481
imp 14482 89
imp 14483 119
imp 14476 14484
all 14485
all 14486
all 14487
spec 660 903 3384
spec 14488 896 14489
spec 14469 313 14490
spec 14438 64 14491
spec 14408 17 14492
= 4699 720
imp 14494 89
all 14495
imp 14496 89
= 695 14239
imp 14498 89
all 14499
imp 14500 89
+ 14244 127
= 956 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14501 14507
imp 14508 89
* 593 896
s 14510
= 7 14511
imp 14512 89
all 14513
imp 14514 89
* 1 14511
+ 14516 5
= 903 14517
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
imp 14515 14522
imp 14523 89
= 13675 951
imp 14525 89
all 14526
imp 14527 89
+ 957 7872
= 956 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14528 14534
imp 14535 89
imp 14524 14536
imp 14509 14537
imp 14497 14538
= 4018 896
imp 14540 89
all 14541
imp 14542 89
* 2078 956
s 14544
= 184 14545
imp 14546 89
all 14547
imp 14548 89
* 1 14545
+ 14550 17
= 4258 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14549 14556
imp 14557 89
* 2078 903
s 14559
= 7 14560
imp 14561 89
all 14562
imp 14563 89
* 1 14560
+ 14565 5
= 949 14566
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14564 14571
imp 14572 89
= 1071 14410
imp 14574 89
all 14575
imp 14576 89
+ 14415 1069
= 4258 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 14577 14583
imp 14584 89
imp 14573 14585
imp 14558 14586
imp 14543 14587
all 14588
= 695 903
imp 14590 89
all 14591
imp 14592 89
* 313 949
s 14594
= 7 14595
imp 14596 89
all 14597
imp 14598 89
* 1 14595
+ 14600 5
= 956 14601
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
imp 14599 14606
imp 14607 89
* 1072 4258
s 14609
= 1071 14610
imp 14611 89
all 14612
imp 14613 89
* 1 14610
+ 14615 1069
= 4331 14616
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 14614 14621
imp 14622 89
imp 14608 14623
imp 14453 14624
imp 14593 14625
all 14626
all 14627
spec 14628 127 3384
spec 14589 5 14629
spec 14539 1 14630
mp 14283 14631 3384
mp 14237 14632 3384
mp 13466 14633 3384
mp 14379 14493 14634
mp 14367 14635 3384
refl 64
law 14637
subst 14352 64 17 14636 14638
subst 9351 17 64 14639 3384
mp 14309 14351 14640
mp 2763 14641 3384
mp 8500 14305 14642
= 7 2078
imp 14644 89
all 14645
imp 14646 89
imp 14647 14268
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
spec 14650 1 3384
imp 5620 201
imp 713 14654
= 695 17
imp 14656 89
all 14657
imp 14658 89
imp 123 4450
imp 14659 14660
all 14661
spec 140 208 3384
spec 14662 142 14663
spec 14655 591 14664
mp 760 14665 3384
mp 5612 14666 5627
mp 14197 3384 14667
mp 14212 14668 3384
intro 14669
mp 14215 14653 14670
intro 14671
intro 14672
mp 14212 3384 3384
intro 14674
intro 14675
mp 14219 3384 14676
intro 14677
dne 14678
mp 14212 14673 14679
intro 14680
mp 760 3384 3384
intro 14682
intro 14683
mp 14219 3384 14684
intro 14685
dne 14686
mp 760 14681 14687
intro 14688
mp 14220 14689 3384
mp 14652 3384 14690
intro 14691
gen 14692
mp 14222 14643 14693
intro 14694
dne 14695
mp 14218 3384 14696
intro 14697
= 592 591
imp 14699 89
all 14700
imp 14701 89
= 4018 13453
imp 14703 89
all 14704
imp 14705 89
+ 13458 542
= 896 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14706 14712
imp 14713 89
imp 14714 89
imp 14702 14715
imp 14716 89
spec 14216 127 3384
spec 107 313 3384
mp 14702 3384 14719
imp 2762 10444
imp 10444 2762
imp 14722 89
imp 14721 14723
imp 9351 5909
imp 5909 9351
imp 14726 89
imp 14725 14727
imp 14728 89
imp 1211 14729
imp 14315 14730
spec 1885 394 3384
spec 14731 1 14732
mp 5546 14733 3384
imp 14524 1211
imp 14497 14735
imp 12976 1211
imp 2466 14737
all 14738
spec 14739 127 3384
spec 14736 1 14740
mp 14283 14741 3384
mp 13466 14742 3384
mp 1211 14734 14743
mp 14721 3384 3384
intro 14745
intro 14746
mp 14724 14744 14747
intro 14748
dne 14749
mp 2762 14750 3384
refl 394
law 14752
subst 5540 394 1 14751 14753
subst 14524 1 394 14754 3384
mp 14714 14720 14755
intro 14756
mp 14717 14718 14757
intro 14758
mp 14218 3384 14759
intro 14760
mp 2763 14698 14761
intro 14762
dne 14763
mp 14218 3384 14764
intro 14765
gen 14766
mp 14176 14193 14767
intro 14768
dne 14769
mp 14174 3384 14770
intro 14771
gen 14772
mp 14132 14149 14773
intro 14774
dne 14775
intro 14776
intro 14777
gen 14778
intro 14779
intro 14780
gen 14781
mp 13946 14118 14782
mp 13871 13920 14783
intro 14784
intro 14785
intro 14786
intro 14787
intro 14788
intro 14789
gen 14790
gen 14791
gen 14792
gen 14793
gen 14794
gen 14795
gen 14796
mp 1945 13845 14797
intro 14798
mp 1208 3384 3384
intro 14800
intro 14801
mp 1210 3384 14802
intro 14803
dne 14804
spec 1207 5 14805
mp 944 14806 3384
mp 1202 14807 3421
intro 14808
mp 1879 3384 14809
intro 3428
mp 1808 14810 14811
intro 14812
intro 14813
intro 14814
gen 14815
gen 14816
mp 1886 14799 14817
intro 14818
intro 3535
intro 14820
mp 1870 3384 14821
= 1620 69
imp 14823 89
all 14824
imp 14825 89
imp 8638 14826
imp 2564 7931
all 14828
spec 279 17 3384
spec 14829 1 14830
spec 14827 5 14831
mp 1868 3384 3384
mp 1154 14832 14833
subst 2602 64 59 8400 14834
mp 276 3384 14835
intro 14836
= 1620 163
imp 14838 89
all 14839
imp 14840 89
imp 1645 14841
spec 14829 5 14830
spec 14842 1 14843
mp 272 14844 3384
mp 276 3384 14845
intro 14846
mp 1868 14837 14847
intro 14848
dne 14849
intro 14850
mp 1871 14822 14851
intro 14852
intro 14853
gen 14854
gen 14855
gen 14856
mp 1878 14819 14857
intro 14858
imp 1799 298
imp 298 1799
imp 14861 89
imp 14860 14862
imp 8048 446
imp 446 8048
imp 14865 89
imp 14864 14866
imp 14867 89
imp 3491 14868
imp 3495 527
imp 527 3495
imp 14871 89
imp 14870 14872
imp 14873 89
imp 1832 14874
all 14875
spec 1844 5 3384
spec 14876 17 14877
spec 14869 1 14878
mp 1848 14879 3384
mp 14860 3384 3384
intro 14881
intro 14882
mp 14863 14880 14883
intro 14884
dne 14885
subst 944 69 1069 5949 3384
mp 1799 14886 14887
intro 14888
mp 1849 3384 14889
= 1 378
refl 69
law 14892
subst 14891 69 1069 5949 14893
= 70 163
imp 14895 89
all 14896
imp 14897 89
imp 2848 14898
spec 279 1 3384
spec 278 5 14900
spec 14899 17 14901
mp 298 14902 3384
subst 944 1069 69 14894 14903
intro 14904
mp 1850 14890 14905
intro 14906
intro 14907
gen 14908
gen 14909
gen 14910
mp 1857 14859 14911
intro 14912
* 17 51
spec 53 17 3384
imp 298 8260
all 14916
imp 14917 89
imp 1817 14918
imp 14919 89
imp 14920 89
imp 97 14921
imp 14922 89
imp 527 1471
imp 446 14924
all 14925
imp 14926 89
imp 8259 14927
imp 14928 89
imp 14929 89
imp 1817 14930
imp 14931 89
= 59 3947
imp 14933 89
all 14934
imp 14935 89
imp 2970 14936
imp 3495 14937
imp 14932 14938
= 55 142
imp 14940 89
all 14941
imp 14942 89
imp 398 1471
imp 527 14944
all 14945
imp 14946 89
imp 14943 14947
imp 14948 89
imp 14949 89
imp 8259 14950
imp 14951 89
= 59 14914
imp 14953 89
all 14954
imp 14955 89
imp 1795 14956
imp 1799 14957
imp 14952 14958
all 14959
imp 398 7739
all 14961
imp 14962 89
imp 1769 14963
imp 14964 89
imp 14965 89
imp 1773 14966
imp 14967 89
imp 1795 8068
imp 14968 14969
all 14970
all 14971
spec 1806 1 3384
spec 1805 5 14973
spec 14972 51 14974
spec 14960 17 14975
spec 14939 1 14976
spec 1828 1 3384
spec 1827 5 14978
mp 1832 14979 3384
mp 14923 14977 14980
= 2552 70
spec 7946 17 3384
= 1 163
refl 70
law 14985
subst 14984 70 2552 7878 14986
mp 14982 14983 14987
intro 14988
mp 7948 14981 14989
mp 1836 14990 3384
subst 944 14914 17 14915 14991
intro 14992
mp 1837 3384 14993
= 70 761
imp 14995 89
all 14996
imp 14997 89
imp 2844 14998
spec 278 17 14900
spec 14999 5 15000
mp 446 15001 3384
intro 15002
mp 1838 14994 15003
intro 15004
intro 15005
gen 15006
gen 15007
gen 15008
mp 1845 14913 15009
intro 15010
spec 97 5 3384
mp 1817 3384 15012
mp 97 3384 6358
spec 1809 1 3384
spec 1808 51 15015
mp 1203 15016 7602
intro 15017
intro 15018
gen 15019
mp 1820 15014 15020
intro 15021
mp 1823 15013 15022
intro 15023
intro 15024
gen 15025
gen 15026
mp 1829 15011 15027
intro 15028
gen 14811
gen 15030
mp 1810 15029 15031
intro 15032
= 59 2086
imp 15034 89
all 15035
imp 15036 89
= 59 3902
imp 15038 89
all 15039
imp 15040 89
imp 8146 298
imp 15041 15042
all 15043
imp 15044 89
imp 15037 15045
imp 15046 89
imp 15047 89
imp 8044 15048
imp 15049 89
imp 15050 89
all 15051
= 59 4712
imp 15053 89
all 15054
imp 15055 89
imp 15056 1538
all 15057
imp 15058 89
imp 298 15059
imp 15060 89
imp 15061 89
imp 15041 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
spec 1749 4464 3384
spec 15067 7872 15068
= 70 6381
imp 15070 89
all 15071
imp 15072 89
= 268 2086
imp 15074 89
all 15075
imp 15076 89
= 268 4437
imp 15078 89
all 15079
imp 15080 89
mp 15047 3384 3384
intro 15082
intro 15083
mp 15049 3384 15084
intro 15085
dne 15086
mp 15044 3384 3384
intro 15088
intro 15089
mp 15046 15087 15090
intro 15091
dne 15092
spec 15043 17 15093
= 1787 1787
spec 15079 394 3384
refl 1787
law 15097
mp 15095 15096 15098
intro 15099
mp 15081 15094 15100
= 945 945
spec 15075 142 3384
refl 945
law 15104
mp 15102 15103 15105
intro 15106
mp 15077 15101 15107
= 268 7522
imp 15109 89
all 15110
imp 15111 89
= 70 7522
imp 15113 89
all 15114
imp 15115 89
imp 1154 2602
imp 1645 15117
spec 9229 5 9230
spec 15118 6381 15119
= 268 8142
imp 15121 89
all 15122
imp 15123 89
= 268 3902
imp 15125 89
all 15126
imp 15127 89
= 59 8859
imp 15129 89
all 15130
imp 15131 89
imp 15132 446
imp 15056 15133
= 70 8142
imp 15135 89
all 15136
imp 15137 89
all 15134
imp 15139 89
imp 15138 15140
= 70 3902
imp 15142 89
all 15143
imp 15144 89
imp 15141 89
imp 15146 89
imp 15145 15147
mp 15146 3384 3384
intro 15149
intro 15150
mp 15148 3384 15151
intro 15152
dne 15153
mp 15139 3384 3384
intro 15155
intro 15156
mp 15141 15154 15157
intro 15158
dne 15159
spec 15134 17 15160
mp 15128 15161 3384
mp 15124 15162 3384
mp 272 15120 15163
= 8655 1586
imp 15165 89
all 15166
imp 15167 89
imp 944 15168
= 8450 3972
imp 15170 89
all 15171
imp 15172 89
imp 944 15173
all 15174
spec 1758 127 3384
spec 15175 1 15176
spec 15169 142 15177
mp 8738 3384 3384
intro 15179
intro 15180
mp 8740 3384 15181
intro 15182
dne 15183
mp 8735 3384 3384
intro 15185
intro 15186
mp 8737 15184 15187
intro 15188
dne 15189
spec 8734 1 15190
= 5956 3902
imp 15192 89
all 15193
imp 15194 89
imp 15168 944
imp 2718 15196
imp 15173 944
imp 9331 15198
all 15199
spec 1764 127 3384
spec 15200 1 15201
spec 15197 542 15202
mp 2560 15203 3384
= 1 761
subst 15205 268 5 3384 11194
mp 15145 3384 3384
intro 15207
intro 15208
mp 15148 3384 15209
intro 15210
dne 15211
subst 15056 5 268 15206 15212
mp 15195 15204 15213
mp 5504 15191 15214
= 5956 8142
imp 15216 89
all 15217
imp 15218 89
spec 15197 394 15202
mp 2560 15220 3384
mp 15138 3384 3384
intro 15222
intro 15223
mp 15141 15154 15224
intro 15225
dne 15226
subst 15132 5 268 15206 15227
mp 15219 15221 15228
mp 1777 15215 15229
mp 398 15178 15230
subst 7536 268 5 3384 15231
mp 15116 15164 15232
mp 15112 3384 15233
intro 15234
gen 15235
mp 1153 15108 15236
intro 15237
dne 15238
mp 15073 3384 15239
intro 15240
gen 15241
mp 15052 15069 15242
intro 15243
dne 15244
mp 1799 3384 15245
intro 15246
subst 10448 1069 0 10447 10450
spec 102 1 3384
subst 944 0 1069 15248 15249
mp 1799 3384 15250
intro 15251
mp 1340 15247 15252
intro 15253
dne 15254
intro 15255
intro 15256
intro 15257
gen 15258
gen 15259
gen 15260
gen 15261
gen 15262
mp 1807 15033 15263
intro 15264
spec 270 1 3384
= 142 208
imp 15267 89
all 15268
spec 213 127 3384
mp 2560 15270 3384
= 163 17
* 163 208
= 15273 235
* 161 208
= 15275 5885
= 161 127
imp 15276 15277
* 2326 208
= 15279 236
= 2326 5
imp 15280 15281
all 15282
spec 244 163 3384
spec 15283 17 15284
spec 15278 1 15285
= 7825 268
* 751 5
* 2971 17
= 15289 1
subst 15290 161 945 3957 3384
= 1 15289
* 7522 17
= 15293 1
* 142 1787
= 15295 1
* 142 70
= 7825 15297
spec 11488 5 11489
spec 15298 142 15299
subst 8667 7863 7883 15300 8663
subst 15296 7863 8668 8674 15301
subst 15296 8668 8666 8673 15302
* 142 4534
= 15304 1620
refl 7890
law 15306
subst 15305 761 4464 4655 15307
* 7522 1
* 142 1588
= 15309 15310
spec 11488 142 11489
spec 15311 5 15312
subst 15294 7890 7883 15308 15313
subst 15294 7883 8666 15303 15314
= 15289 2552
refl 15288
law 15317
subst 15316 751 6381 7580 15318
subst 15290 7860 8666 15315 15319
subst 15292 15288 8666 15320 15318
subst 8660 8666 15288 15321 8675
subst 8660 15288 945 15291 15322
subst 15287 142 208 3384 15323
mp 15274 15286 15324
mp 15272 3384 15325
intro 15326
gen 15327
mp 15269 15271 15328
intro 15329
dne 15330
mp 839 15266 15331
intro 15332
mp 272 3384 15333
intro 15334
gen 15335
mp 1754 3384 15336
intro 15337
dne 15338
intro 15339
intro 15340
gen 15341
gen 15342
gen 15343
mp 1765 15265 15344
intro 15345
= 7810 161
imp 15347 89
all 15348
imp 15349 89
spec 15348 1 3384
= 15288 1
* 142 163
= 15353 1620
refl 5954
law 15355
subst 15354 70 5 3384 15356
= 1 15353
= 15353 1
* 127 2552
* 142 7872
= 15361 1
* 1 378
= 8680 59
refl 15363
law 15365
subst 15364 378 929 7516 15366
* 2246 17
spec 11477 17 11478
* 268 17
= 8693 2246
refl 15370
law 15372
subst 15371 268 2246 7892 15373
= 1 8693
spec 5958 17 11490
subst 15375 15370 15360 15376 15373
subst 15362 15370 15368 15374 15377
subst 15362 15368 15363 15369 15378
subst 15362 15363 7868 15367 15379
subst 15354 70 2552 7878 15356
subst 15359 15360 7868 15380 15381
subst 15358 5954 7868 15382 15356
= 15288 64
refl 1751
law 15385
subst 15384 378 929 7516 15386
subst 15352 5934 7868 7901 15387
subst 15352 7868 5954 15383 15388
subst 15352 5954 163 15357 15389
mp 1752 15351 15390
intro 15391
mp 15350 3384 15392
intro 15393
gen 15394
mp 943 3384 15395
intro 15396
dne 15397
intro 15398
gen 15399
gen 15400
gen 15401
mp 1759 15346 15402
intro 15403
imp 398 1538
all 15405
imp 15406 89
imp 298 15407
imp 15408 89
imp 15409 89
imp 527 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 13913 15415
imp 9313 1744
all 15417
spec 1747 5 3384
spec 15418 5 15419
spec 15416 1 15420
mp 4574 15421 4647
gen 15422
gen 15423
mp 1750 15404 15424
intro 15425
= 25 313
imp 15427 89
all 15428
imp 15429 89
imp 15430 1744
all 15431
all 15432
imp 1747 15433
all 15434
= 25 0
imp 15436 89
all 15437
imp 15438 89
imp 15439 1744
all 15440
all 15441
ind 1747
imp 446 1482
all 15444
imp 15445 89
imp 92 15446
imp 15447 89
imp 15448 89
imp 298 15449
imp 15450 89
spec 1742 1 3384
imp 446 446
imp 298 15453
all 15454
imp 15455 89
imp 1427 15456
imp 15457 89
imp 15458 89
imp 944 15459
imp 15460 89
spec 1480 5 3384
mp 15439 15462 3384
subst 1399 5 0 15463 3418
spec 1490 1 3384
subst 15461 0 5 15464 15465
mp 15451 15452 15466
intro 15467
intro 15468
gen 15469
gen 15470
mp 15442 15443 15471
imp 780 1205
= 1503 17
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 453 15478
imp 15479 89
imp 523 15480
imp 15481 89
imp 15473 15482
imp 15483 89
imp 15484 89
all 15485
spec 1536 1 3384
spec 1535 5 15487
imp 7698 89
imp 1671 89
all 15490
= 25 394
imp 15492 89
all 15493
imp 15494 89
imp 15495 1744
imp 5616 1744
all 15497
spec 15498 1 3384
spec 15496 17 15499
spec 282 1 3384
spec 281 127 15501
= 128 591
imp 15503 89
all 15504
imp 15505 89
imp 665 201
imp 1097 15507
spec 14662 17 14663
spec 15508 313 15509
mp 15481 3384 3384
intro 15511
intro 15512
mp 15483 3384 15513
intro 15514
dne 15515
imp 13810 89
spec 6284 17 6285
spec 112 17 3384
mp 13950 15518 15519
subst 206 0 17 3384 6299
mp 780 3384 15521
intro 15522
mp 15517 15520 15523
mp 523 15516 15524
mp 453 3384 3384
intro 15526
intro 15527
mp 15479 15525 15528
intro 15529
dne 15530
mp 453 15510 15531
mp 15506 15532 3384
mp 14153 15502 15533
mp 393 15500 15534
imp 1777 1655
all 15536
imp 15537 89
imp 527 15538
imp 15539 89
imp 15540 89
imp 398 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
spec 15544 1 3384
= 17 127
imp 2675 15548
+ 1588 127
= 15550 142
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
imp 750 15555
imp 15556 89
imp 3260 15557
imp 15558 89
imp 15549 15559
imp 15560 89
imp 527 7775
all 15562
imp 15563 89
imp 398 15564
imp 15565 89
imp 15566 89
imp 446 15567
imp 15568 89
imp 15569 15543
imp 15561 15570
= 5 142
imp 8501 15572
+ 2719 17
= 15574 394
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
imp 713 15579
imp 15580 89
imp 4698 15581
imp 15582 89
imp 15573 15583
imp 15584 89
imp 5504 298
imp 446 15586
all 15587
imp 15588 89
imp 1777 15589
imp 15590 89
imp 15591 89
imp 298 15592
imp 15593 89
imp 5504 7775
all 15595
imp 15596 89
imp 398 15597
imp 15598 89
imp 15599 89
imp 1777 15600
imp 15601 89
imp 15594 15602
imp 15585 15603
all 15604
imp 5852 1714
+ 6967 17
= 15607 127
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 2199 15612
imp 15613 89
imp 4750 15614
imp 15615 89
imp 15606 15616
imp 15617 89
imp 5862 298
imp 446 15619
all 15620
imp 15621 89
imp 5504 15622
imp 15623 89
imp 15624 89
imp 298 15625
imp 15626 89
imp 5862 1547
all 15628
imp 15629 89
imp 446 15630
imp 15631 89
imp 15632 89
imp 5504 15633
imp 15634 89
imp 15627 15635
imp 15618 15636
all 15637
all 15638
spec 1740 127 3384
spec 15639 17 15640
spec 15605 5 15641
spec 15571 1 15642
mp 1727 15643 3384
mp 1671 15644 3384
mp 1735 15547 15645
intro 15646
mp 15546 3384 15647
intro 15648
gen 15649
mp 15491 15535 15650
intro 15651
dne 15652
mp 15489 3384 15653
intro 15654
gen 15655
mp 15486 15488 15656
intro 15657
dne 15658
mp 1744 3384 15659
intro 15660
subst 15461 0 5 10445 15465
mp 15451 15452 15662
intro 15663
mp 1744 3384 15664
intro 15665
mp 1340 15661 15666
intro 15667
dne 15668
intro 15669
gen 15670
gen 15671
intro 15672
gen 15673
mp 15435 15472 15674
mp 1748 15426 15675
intro 15676
imp 398 7775
all 15678
imp 15679 89
imp 398 15680
imp 15681 89
imp 15682 89
imp 527 15683
imp 15684 89
imp 15685 15543
imp 446 7775
all 15687
imp 15688 89
imp 398 15689
imp 15690 89
imp 15691 89
imp 298 15692
imp 15693 89
imp 7706 15694
all 15695
spec 1558 17 3384
spec 15696 127 15697
spec 15686 1 15698
+ 142 1588
= 1597 15700
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
+ 142 3972
+ 394 2719
= 15708 15709
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15569 15685
imp 15716 15717
+ 394 4586
+ 127 6967
= 15719 15720
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
all 15725
imp 15726 89
imp 398 15586
all 15728
imp 15729 89
imp 1777 15730
imp 15731 89
imp 15732 89
imp 527 15733
imp 15734 89
imp 15735 15594
imp 15727 15736
all 15737
+ 142 7033
+ 127 5970
= 15739 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
all 15745
imp 15746 89
imp 527 15619
all 15748
imp 15749 89
imp 5504 15750
imp 15751 89
imp 15752 89
imp 446 15753
imp 15754 89
imp 15755 15627
imp 15747 15756
all 15757
all 15758
spec 1676 127 3384
spec 15759 5 15760
spec 15738 17 15761
spec 15718 1 15762
imp 2675 1501
+ 1588 5
= 15765 142
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 760 15770
imp 15771 89
imp 3260 15772
imp 15773 89
imp 15764 15774
imp 15775 89
+ 17 3972
= 15777 15709
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
all 15782
imp 15783 89
imp 15776 15784
imp 781 3506
= 1521 394
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 409 15791
imp 15792 89
imp 255 15793
imp 15794 89
imp 15786 15795
imp 15796 89
+ 542 268
= 1574 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
all 15803
imp 15804 89
imp 15797 15805
all 15806
spec 1711 17 3384
spec 15807 127 15808
spec 15785 5 15809
mp 1727 15810 3384
mp 15707 15763 15811
mp 1671 15812 3384
mp 1663 15699 15813
intro 15814
intro 15815
gen 15816
gen 15817
gen 15818
gen 15819
mp 1741 15677 15820
intro 15821
imp 811 89
all 15823
= 818 394
imp 15825 89
imp 453 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 255 15831
imp 15832 89
imp 1678 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
spec 1686 17 3384
spec 15838 5 15839
+ 394 1620
= 1619 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
spec 15846 1 3384
+ 5 70
+ 127 3728
= 15850 15851
spec 1703 0 3384
= 1574 1
+ 163 17
= 15855 1
+ 142 3729
= 1 15857
= 15857 1
add0 127
law 15860
= 15857 143
refl 15851
law 15863
subst 15862 3728 0 3732 15864
subst 15859 3993 127 15861 15865
subst 15858 15851 127 15866 15864
= 5 127
imp 780 15868
+ 268 17
= 15870 142
imp 15871 89
all 15872
imp 15873 89
imp 15874 89
imp 2029 15875
imp 15876 89
imp 523 15877
imp 15878 89
imp 15869 15879
imp 15880 89
imp 1713 781
= 162 394
imp 15883 89
imp 760 15884
imp 15885 89
imp 15886 89
all 15887
imp 15888 89
imp 389 15889
imp 15890 89
imp 15882 15891
imp 15892 89
imp 1713 3506
+ 1620 5
= 15895 394
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 786 15900
imp 15901 89
imp 389 15902
imp 15903 89
imp 15894 15904
imp 15905 89
imp 15906 801
imp 15893 15907
= 4535 542
imp 15909 89
imp 8482 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 3260 15915
imp 15916 89
imp 2737 15917
imp 15918 89
imp 2675 5533
= 15765 542
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
imp 760 15925
imp 15926 89
imp 3260 15927
imp 15928 89
imp 15920 15929
imp 15930 89
imp 15931 763
imp 15919 15932
all 15933
= 787 549
imp 15935 89
imp 786 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 523 15941
imp 15942 89
imp 782 15943
imp 15944 89
imp 780 5540
= 1503 549
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 453 15951
imp 15952 89
imp 523 15953
imp 15954 89
imp 15946 15955
imp 15956 89
= 818 542
imp 15957 15958
imp 15945 15959
all 15960
all 15961
spec 1699 127 3384
spec 15962 17 15963
spec 15934 1 15964
spec 15908 5 15965
mp 811 15966 3384
mp 15881 15967 3384
subst 15856 127 15851 15867 15968
+ 2552 5
= 1 15855
= 15855 42
refl 1521
law 15973
subst 15972 70 2552 7878 15974
subst 15971 1521 15970 15975 15974
+ 5 2552
spec 4503 2552 4504
= 1574 25
refl 15850
law 15980
subst 15979 70 2552 7878 15981
subst 15854 15977 15970 15978 15982
subst 15854 15970 1521 15976 15983
subst 15854 1521 15851 15969 15984
mp 15852 15853 15985
intro 15986
mp 1705 15849 15987
intro 15988
mp 15848 3384 15989
intro 15990
gen 15991
mp 15824 15840 15992
intro 15993
dne 15994
intro 15995
gen 15996
gen 15997
gen 15998
mp 1712 15822 15999
intro 16000
= 8458 394
imp 16002 89
imp 760 16003
imp 16004 89
imp 16005 89
all 16006
imp 16007 89
imp 389 16008
imp 16009 89
imp 2524 16010
imp 16011 89
imp 15906 791
imp 16012 16013
imp 389 16014
imp 15931 766
imp 15919 16016
imp 3260 16017
all 16018
imp 15958 89
imp 453 16020
imp 16021 89
imp 15957 16022
imp 15945 16023
imp 523 16024
all 16025
all 16026
spec 1693 127 3384
spec 16027 17 16028
spec 16019 5 16029
spec 16015 1 16030
mp 523 16031 15524
mp 798 16032 3384
mp 1514 16033 3384
mp 819 3384 3384
intro 16035
intro 16036
mp 821 16034 16037
intro 16038
dne 16039
mp 819 3384 16040
intro 16041
= 475 1
mp 1502 3384 3384
intro 16044
intro 16045
mp 1513 3384 16046
intro 16047
dne 16048
mp 780 16049 3384
spec 3 1 3384
= 475 13
= 378 1
spec 49 5 3384
= 378 2552
subst 16055 17 0 3384 14893
subst 16053 2825 0 16054 16056
refl 818
law 16058
subst 16052 69 0 16057 16059
subst 16043 2 1 16051 16060
subst 16043 1 127 16050 16061
mp 819 3384 16062
intro 16063
mp 1760 16042 16064
intro 16065
dne 16066
intro 16067
intro 16068
gen 16069
gen 16070
gen 16071
gen 16072
mp 1700 16001 16073
intro 16074
mp 795 3384 3384
intro 16076
intro 16077
mp 797 3384 16078
intro 16079
dne 16080
mp 523 16081 3384
= 475 142
imp 16083 89
imp 1097 16084
imp 16085 89
= 1716 394
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 1097 16091
imp 16092 89
imp 750 16088
imp 16094 89
+ 2971 1
= 16096 542
imp 16097 89
imp 8482 16098
imp 16099 89
imp 1714 89
imp 12384 16101
+ 751 5
= 16103 394
imp 16104 89
imp 541 16105
imp 16106 89
+ 2971 17
= 16108 542
imp 16109 89
imp 895 16110
imp 16111 89
= 8483 542
imp 16113 89
imp 8482 16114
imp 16115 89
imp 13820 769
imp 16117 89
imp 16116 16118
imp 16112 16119
+ 6868 127
= 16121 549
imp 16122 89
imp 14283 16123
imp 16124 89
= 8507 549
imp 16126 89
imp 8506 16127
imp 16128 89
= 394 5
imp 12384 89
imp 16130 16131
imp 16132 89
imp 16129 16133
imp 16125 16134
all 16135
+ 6941 17
= 16137 720
imp 16138 89
imp 12098 16139
imp 16140 89
= 9005 720
imp 16142 89
imp 9004 16143
imp 16144 89
= 542 5
imp 16146 769
imp 16147 89
imp 16145 16148
imp 16141 16149
all 16150
all 16151
+ 5906 17
= 16153 896
imp 16154 89
imp 12887 16155
imp 16156 89
= 9029 896
imp 16158 89
imp 9028 16159
imp 16160 89
imp 16161 771
imp 16157 16162
all 16163
all 16164
all 16165
= 752 903
imp 16167 89
imp 750 16168
imp 16169 89
= 762 903
imp 16171 89
imp 760 16172
imp 16173 89
imp 16174 771
imp 16170 16175
all 16176
all 16177
all 16178
all 16179
spec 778 394 3384
spec 16180 142 16181
spec 16166 127 16182
spec 16152 5 16183
spec 16136 1 16184
spec 16120 17 16185
mp 16107 16186 3384
mp 16095 16187 3384
mp 1714 3384 3384
intro 16189
intro 16190
mp 16102 16188 16191
intro 16192
dne 16193
subst 16100 5 17 16194 3384
intro 16195
mp 750 3384 3384
mp 16087 16197 3384
intro 16198
mp 16095 16196 16199
mp 756 3384 16200
intro 16201
gen 16202
mp 16089 3384 16203
intro 16204
dne 16205
intro 16206
mp 16090 3384 3384
intro 16208
intro 16209
mp 16092 3384 16210
intro 16211
dne 16212
mp 16090 16207 16213
intro 16214
mp 1097 3384 3384
intro 16216
intro 16217
mp 16092 3384 16218
intro 16219
dne 16220
mp 1097 16215 16221
intro 16222
imp 1713 15572
imp 389 16093
imp 16225 89
imp 16224 16226
mp 16225 3384 3384
intro 16228
intro 16229
mp 16227 3384 16230
intro 16231
dne 16232
mp 389 16233 3384
mp 16093 16223 16234
intro 16235
mp 788 3384 3384
intro 16237
intro 16238
mp 790 3384 16239
intro 16240
dne 16241
mp 788 16236 16242
intro 16243
mp 786 3384 3384
intro 16245
intro 16246
mp 790 3384 16247
intro 16248
dne 16249
mp 786 16244 16250
intro 16251
mp 791 16252 3384
mp 16086 3384 16253
intro 16254
gen 16255
mp 793 16082 16256
intro 16257
dne 16258
intro 16259
intro 16260
intro 16261
gen 16262
gen 16263
gen 16264
gen 16265
mp 1694 16075 16266
intro 16267
= 818 142
imp 16269 89
imp 453 16270
imp 16271 89
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
all 16276
imp 16277 89
imp 259 16278
spec 1499 5 3384
spec 16279 1 16280
mp 206 3384 6300
intro 16282
mp 5112 6288 16283
mp 259 16281 16284
imp 15824 89
imp 1713 206
imp 766 89
all 16288
imp 16289 89
imp 389 16290
imp 16291 89
imp 16287 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
spec 16295 5 3384
imp 791 16012
imp 766 15919
all 16300
imp 16022 15945
all 16302
all 16303
spec 826 127 3384
spec 16304 17 16305
spec 16301 5 16306
spec 16299 1 16307
mp 822 16308 3384
mp 798 16298 16309
intro 16310
mp 16297 3384 16311
intro 16312
gen 16313
mp 1493 3384 16314
intro 16315
dne 16316
mp 16286 3384 16317
intro 16318
gen 16319
mp 1496 16285 16320
intro 16321
dne 16322
mp 1685 3384 16323
intro 16324
imp 206 2638
* 5 0
+ 16327 1
= 16328 17
imp 16329 89
imp 409 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 259 16335
imp 16336 89
imp 16326 16337
imp 16338 89
spec 1683 0 3384
intro 6299
mp 16326 3384 16341
mp 259 5115 3384
mp 5111 16343 5122
intro 16344
dne 16345
intro 16346
mp 16336 16342 16347
intro 16348
mp 16339 16340 16349
intro 16350
mp 1685 3384 16351
intro 16352
mp 207 16325 16353
intro 16354
dne 16355
gen 16356
gen 16357
mp 1687 16268 16358
intro 16359
+ 127 69
+ 0 70
= 16361 16362
imp 16363 89
all 16364
imp 16365 89
imp 16366 89
all 16367
imp 16368 89
spec 1584 1 3384
spec 1583 5 16370
+ 142 69
= 16372 16362
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
+ 142 70
= 16361 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
+ 142 163
+ 394 268
= 16388 16389
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
+ 394 163
+ 17 268
= 16397 16398
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
= 16388 16398
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 16405 16412
imp 16396 16413
+ 394 761
= 16415 1630
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
= 16415 1621
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
all 16427
imp 16428 89
imp 1628 16429
imp 16422 16430
all 16431
spec 1617 1 3384
spec 1616 5 16433
spec 16432 17 16434
spec 16414 0 16435
+ 127 70
= 16372 16437
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
= 1574 16389
imp 16445 89
all 16446
imp 16447 89
imp 16448 89
all 16449
imp 16450 89
imp 16405 16451
spec 1640 1 3384
spec 1639 17 16453
spec 16452 5 16454
+ 394 3972
+ 17 2719
= 16456 16457
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
all 16462
imp 16463 89
imp 16464 16405
imp 2922 16465
+ 127 4586
+ 17 6967
= 16467 16468
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
all 16473
imp 16474 89
imp 16475 1628
imp 7738 16476
all 16477
spec 1650 1 3384
spec 1649 127 16479
spec 16478 17 16480
spec 16466 5 16481
mp 1660 3384 3384
intro 16483
intro 16484
mp 1662 3384 16485
intro 16486
dne 16487
mp 1659 16488 7676
intro 16489
dne 16490
mp 527 16482 16491
mp 1596 16492 3384
mp 16444 16455 16493
mp 16387 16436 16494
spec 1653 1 3384
spec 1652 17 16496
mp 1662 3384 7683
intro 16498
dne 16499
mp 446 16497 16500
mp 16379 16495 16501
mp 16369 16371 16502
mp 298 3384 16503
mp 527 3384 16491
imp 1777 446
imp 398 16506
all 16507
imp 16508 89
imp 2922 16509
imp 16510 89
imp 16511 89
imp 2844 16512
mp 16511 3384 3384
intro 16514
intro 16515
mp 16513 3384 16516
intro 16517
dne 16518
mp 16508 3384 3384
intro 16520
intro 16521
mp 16510 16519 16522
intro 16523
dne 16524
spec 16507 1 16525
+ 394 69
= 16527 16362
imp 16528 89
all 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
spec 1583 127 16370
= 16527 16380
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
+ 542 163
= 16543 16389
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
all 16548
imp 16549 89
= 16543 16398
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 16405 16557
imp 16550 16558
+ 549 761
= 16560 1630
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
= 16560 1621
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 1628 16574
imp 16567 16575
all 16576
spec 1616 127 16433
spec 16577 17 16578
spec 16559 0 16579
+ 394 70
= 16372 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
spec 16452 127 16454
= 15719 16468
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
imp 16596 16405
imp 7765 16597
+ 127 7033
+ 17 5970
= 16599 16600
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
all 16605
imp 16606 89
imp 16607 1628
imp 8055 16608
all 16609
spec 1649 142 16479
spec 16610 17 16611
spec 16598 127 16612
mp 398 16613 3384
+ 142 2719
= 16456 16615
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
+ 542 4586
= 16623 16468
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
+ 17 4586
+ 542 6967
= 16631 16632
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16630 16639
+ 17 7033
= 16641 15740
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16607 16648
all 16649
spec 1640 142 3384
spec 16650 127 16651
spec 16640 17 16652
mp 16622 16653 3384
mp 15716 16614 16654
mp 16588 16589 16655
mp 16542 16580 16656
mp 446 16497 3384
mp 16379 16657 16658
mp 16534 16535 16659
mp 527 16526 16660
mp 398 16661 3384
intro 16662
intro 16663
gen 16664
mp 1665 16505 16665
intro 16666
mp 1668 16504 16667
intro 16668
intro 16669
intro 16670
gen 16671
gen 16672
gen 16673
gen 16674
mp 1677 16360 16675
intro 16676
+ 0 1620
= 1619 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
+ 17 3729
= 16686 1575
imp 16687 89
all 16688
imp 16689 89
spec 16683 0 3384
+ 5 3728
= 16692 16362
spec 16688 1 3384
= 16686 1
= 163 1
+ 0 163
= 1 16697
= 16697 1
+ 0 2552
spec 3 2552 3384
= 16697 2
refl 16362
law 16703
subst 16702 70 2552 7878 16704
subst 16699 16700 2552 16701 16705
subst 16698 16362 2552 16706 16704
subst 16696 2552 16362 16707 7878
subst 14984 70 5 3384 14986
subst 768 70 16362 16708 16709
= 16686 25
refl 16692
law 16712
subst 16711 3728 0 3732 16713
subst 16695 4508 5 4512 16714
subst 16695 5 16362 16710 16715
mp 16693 16694 16716
intro 16717
mp 16690 16691 16718
intro 16719
mp 16685 3384 16720
intro 16721
gen 16722
mp 943 3384 16723
intro 16724
dne 16725
intro 16726
gen 16727
gen 16728
mp 1654 16677 16729
intro 16730
+ 127 2719
= 15708 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
+ 142 6967
= 15719 16740
imp 16741 89
all 16742
imp 16743 89
imp 16744 89
all 16745
imp 16746 89
+ 542 7033
+ 394 5970
= 16748 16749
imp 16750 89
all 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
* 549 378
+ 394 16757
= 16758 16740
imp 16759 89
all 16760
imp 16761 89
spec 16754 69 3384
* 542 69
+ 142 16764
+ 127 8598
= 16765 16766
spec 16760 70 3384
= 16758 1
* 7543 5
+ 142 16770
* 8441 17
+ 394 16772
= 16773 1
+ 394 7543
= 16775 1
= 15708 1
+ 127 8450
* 8441 5
+ 142 16779
= 16780 1
* 1 5508
+ 16782 127
* 549 163
+ 142 16784
= 1 16785
= 16785 1
+ 127 16782
+ 1 142
= 143 16789
spec 15 127 3384
spec 16790 16782 16791
= 16785 143
= 16784 1
* 542 2552
* 549 7872
= 16796 1
* 1 7543
* 5 8441
= 16799 59
spec 6968 17 6969
refl 16798
law 16802
subst 16800 7543 5508 16801 16803
* 5354 17
spec 7019 17 7020
* 2719 17
* 4586 127
= 16808 2246
refl 16807
law 16810
subst 16809 2719 5354 7025 16811
= 1 16808
spec 7032 17 7039
subst 16813 16807 16795 16814 16811
subst 16797 16807 16805 16812 16815
subst 16797 16805 16798 16806 16816
subst 16797 16798 16782 16804 16817
= 16784 6967
refl 8598
law 16820
subst 16819 70 2552 7878 16821
subst 16794 16795 16782 16818 16822
refl 16766
law 16824
subst 16793 8598 16782 16823 16825
subst 16787 16788 16783 16792 16826
subst 16786 16766 16783 16827 16825
= 16780 143
= 16779 1
* 5905 5
= 16831 1
* 17 5354
* 127 2047
= 16834 1
* 2552 542
spec 7875 542 7876
* 70 542
* 163 549
= 16839 6727
refl 16838
law 16841
subst 16840 70 2552 7878 16842
= 1 16839
spec 5939 542 7885
subst 16844 16838 16833 16845 16842
subst 16835 16838 16836 16843 16846
subst 16835 16836 16782 16837 16847
* 127 4586
= 16849 268
refl 8587
law 16851
subst 16850 2719 5354 7025 16852
* 5905 1
* 127 6967
= 16854 16855
spec 5959 542 5960
spec 16856 1 16857
subst 16832 8587 16833 16853 16858
subst 16832 16833 16782 16848 16859
= 16779 64
refl 8450
law 16862
subst 16861 7543 5508 16801 16863
subst 16830 8586 16782 16860 16864
refl 16778
law 16866
subst 16829 8450 16782 16865 16867
subst 16781 16788 16783 16792 16868
subst 16781 16783 16766 16828 16869
+ 142 64
= 15708 16871
= 1 8441
refl 7543
law 16874
subst 16873 7543 394 3384 16875
refl 1589
law 16877
subst 16872 394 7543 16876 16878
subst 16777 16778 16766 16870 16879
subst 16776 1589 16766 16880 3384
+ 394 2552
= 16773 16882
refl 16771
law 16884
subst 16883 7543 394 3384 16885
subst 16774 1587 16766 16881 16886
* 5 5508
+ 16888 142
= 1 16773
+ 142 16888
spec 3944 16888 3945
= 16773 2518
= 16772 1
* 5508 5
* 5905 17
= 16896 1
* 17 2126
* 127 5923
= 16899 1
* 1069 542
spec 5936 542 5942
* 69 542
* 378 549
= 16904 6727
refl 16903
law 16906
subst 16905 69 1069 5949 16907
= 1 16904
spec 5955 542 5961
subst 16909 16903 16898 16910 16907
subst 16900 16903 16901 16908 16911
subst 16900 16901 16888 16902 16912
* 17 3972
* 127 5903
= 16915 268
refl 16914
law 16917
subst 16916 3972 2126 8930 16918
spec 16856 5 16857
subst 16897 16914 16898 16919 16920
subst 16897 16898 16888 16913 16921
= 16772 2552
refl 16770
law 16924
subst 16923 7543 5508 16801 16925
subst 16894 16895 16888 16922 16926
subst 16893 16770 16888 16927 16885
subst 16774 16891 16889 16892 16928
subst 16890 16771 16889 16929 16885
= 16758 2518
= 16757 1
* 542 1069
* 549 929
= 16934 1
* 5 7543
* 17 8441
= 16937 70
refl 16936
law 16939
subst 16938 7543 5508 16801 16940
* 2126 17
spec 7049 17 7050
* 3972 17
* 5903 127
= 16945 2246
refl 16944
law 16947
subst 16946 3972 2126 8930 16948
= 1 16945
spec 8952 17 8953
subst 16950 16944 16933 16951 16948
subst 16935 16944 16942 16949 16952
subst 16935 16942 16936 16943 16953
subst 16935 16936 16888 16941 16954
= 16757 6967
refl 16764
law 16957
subst 16956 69 1069 5949 16958
subst 16932 16933 16888 16955 16959
refl 16765
law 16961
subst 16931 16764 16888 16960 16962
subst 16769 16891 16889 16892 16963
subst 16769 16889 16771 16930 16964
subst 16769 16771 16766 16887 16965
mp 16767 16768 16966
intro 16967
mp 16762 16763 16968
intro 16969
mp 16756 3384 16970
intro 16971
gen 16972
mp 1592 3384 16973
intro 16974
dne 16975
mp 16747 3384 16976
intro 16977
gen 16978
mp 1595 3384 16979
intro 16980
dne 16981
mp 16739 3384 16982
intro 16983
gen 16984
mp 1644 3384 16985
intro 16986
dne 16987
intro 16988
intro 16989
gen 16990
gen 16991
gen 16992
gen 16993
mp 1651 16731 16994
intro 16995
spec 15714 1 3384
= 1621 1619
spec 15702 5 3384
+ 142 4534
= 1 17000
refl 1619
law 17002
subst 17001 1619 1621 3384 17003
mp 16998 16999 17004
intro 17005
mp 15704 16997 17006
intro 17007
mp 15716 3384 17008
intro 17009
gen 17010
mp 1624 3384 17011
intro 17012
dne 17013
mp 15707 3384 17014
intro 17015
gen 17016
mp 1627 3384 17017
intro 17018
dne 17019
intro 17020
gen 17021
gen 17022
gen 17023
mp 1641 16996 17024
intro 17025
= 16456 16732
imp 17027 89
all 17028
imp 17029 89
imp 17030 89
all 17031
imp 17032 89
= 16623 16740
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
+ 549 7033
= 17041 16749
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
+ 720 8881
+ 542 9438
= 17049 17050
imp 17051 89
all 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
* 720 148
+ 549 17058
= 17059 16749
imp 17060 89
all 17061
imp 17062 89
spec 17055 150 3384
* 549 150
+ 542 17065
* 549 25
+ 142 17067
= 17066 17068
spec 17061 25 3384
= 17059 1
+ 542 8441
+ 17072 4586
* 720 142
+ 549 17074
+ 17075 5967
= 17076 1
+ 394 5903
+ 17078 4586
+ 542 5906
+ 17080 5967
= 17081 1
+ 15719 5903
+ 542 5967
+ 17084 5906
= 17085 1
+ 16740 5903
+ 394 7033
+ 17088 5906
= 17089 1
+ 5923 142
+ 6727 17091
* 720 150
+ 394 17093
= 1 17094
= 17094 1
+ 6727 5923
+ 142 17097
+ 2200 4907
+ 394 17099
= 17100 1
+ 142 5923
+ 6727 17102
+ 394 4907
+ 2200 17104
+ 2200 1
= 17105 17106
spec 3944 5923 3945
refl 17103
law 17109
subst 17107 17102 17091 17108 17110
+ 394 17106
+ 2200 2518
= 17112 17113
spec 11552 6727 11553
spec 17114 5923 17115
subst 17101 17103 17092 17111 17116
= 17094 2518
= 17093 1
* 549 42
+ 5 127
* 720 17121
= 17122 1
+ 6967 5903
+ 7033 5906
= 17125 1
+ 6727 5903
+ 2200 5906
= 17128 17106
refl 17127
law 17130
subst 17129 5903 5923 5985 17131
+ 1 5906
= 17125 17133
spec 5971 1 5972
refl 17124
law 17136
subst 17134 6967 6727 17135 17137
subst 17126 17127 17097 17132 17138
* 720 8
+ 7033 5970
= 17140 17141
* 896 8
+ 8881 9438
= 17143 17144
all 17145
spec 74 549 3384
spec 17146 1 17147
spec 17142 17 17148
subst 17123 17124 17097 17139 17149
= 17093 5970
spec 3985 1 3986
refl 17067
law 17153
subst 17151 25 42 17152 17154
subst 17119 17120 17097 17150 17155
refl 17068
law 17157
subst 17118 17067 17097 17156 17158
subst 17096 17098 17092 17117 17159
subst 17095 17068 17092 17160 17158
+ 6727 142
+ 17162 5923
+ 2200 394
+ 17164 4907
= 17165 1
+ 17164 1
= 17167 17113
+ 8114 5
+ 17169 1
+ 8114 8
= 17170 17171
all 17172
spec 23 6727 3384
spec 17173 142 17174
spec 17168 5923 17175
subst 17166 17103 17092 17111 17176
+ 17162 5903
+ 17164 5906
= 17179 17167
refl 17178
law 17181
subst 17180 5903 5923 5985 17182
= 17089 17133
= 17088 1
+ 142 6727
spec 3944 6727 3945
= 17088 2518
refl 16740
law 17189
subst 17188 6967 6727 17135 17190
subst 17185 17186 17162 17187 17191
refl 17087
law 17193
subst 17184 16740 17162 17192 17194
subst 17090 17178 17163 17183 17195
subst 17090 17163 17092 17177 17196
subst 17090 17092 17068 17161 17197
= 17085 17133
refl 17083
law 17200
subst 17199 15719 16740 3384 17201
subst 17086 17087 17068 17198 17202
+ 5923 394
+ 2047 17204
= 1 17085
+ 2047 394
+ 17207 5923
+ 5930 542
+ 17209 4907
= 17210 1
+ 394 5923
+ 2047 17212
+ 542 4907
+ 5930 17214
+ 5930 1
= 17215 17216
+ 1 542
= 2669 17218
spec 15 394 3384
spec 17219 5923 17220
refl 17213
law 17222
subst 17217 17212 17204 17221 17223
+ 17209 1
+ 5930 2669
= 17225 17226
+ 4938 5
+ 17228 1
+ 4938 8
= 17229 17230
all 17231
spec 23 2047 3384
spec 17232 394 17233
spec 17227 5923 17234
subst 17211 17213 17205 17224 17235
+ 17207 5903
+ 17209 5906
= 17238 17225
refl 17237
law 17240
subst 17239 5903 5923 5985 17241
= 17084 1
+ 394 2047
spec 17219 2047 17220
= 17084 2669
refl 15719
law 17247
subst 17246 4586 2047 5973 17248
subst 17243 17244 17207 17245 17249
subst 17199 15719 17207 17250 17201
subst 17086 17237 17208 17242 17251
subst 17086 17208 17205 17236 17252
subst 17206 17083 17205 17253 17201
+ 17204 2047
+ 4907 542
+ 17256 5930
= 17257 1
+ 5923 17207
+ 4907 17216
+ 4907 1
+ 5930 17261
= 17260 17262
+ 10474 8
+ 10474 1
+ 5 17265
= 17264 17266
all 17267
spec 34 5923 3384
spec 17268 2047 17269
spec 17263 394 17270
+ 5923 17244
+ 542 5930
+ 4907 17273
= 17274 17261
refl 17272
law 17276
subst 17275 17244 17207 17245 17277
+ 17256 1
+ 4907 2669
= 17279 17280
+ 10474 5
+ 17282 1
= 17283 17264
all 17284
spec 23 5923 3384
spec 17285 394 17286
spec 17281 2047 17287
subst 17258 17272 17259 17278 17288
subst 17258 17259 17205 17271 17289
+ 17204 4586
+ 17256 5967
= 17292 17279
refl 17291
law 17294
subst 17293 4586 2047 5973 17295
+ 1 5967
= 17081 17297
= 17080 1
= 17080 2669
refl 17078
law 17301
subst 17300 5903 5923 5985 17302
subst 17299 17212 17204 17221 17303
refl 17079
law 17305
subst 17298 17078 17204 17304 17306
subst 17082 17291 17255 17296 17307
subst 17082 17255 17205 17290 17308
subst 17082 17205 17083 17254 17309
subst 17082 17083 17068 17203 17310
= 17076 17297
refl 17073
law 17313
subst 17312 17072 17078 3384 17314
subst 17077 17079 17068 17311 17315
+ 5905 542
+ 2047 17317
= 1 17076
+ 17317 2047
* 142 720
+ 17321 549
+ 17322 5930
= 17323 1
+ 2047 542
+ 5905 17325
+ 17321 17216
+ 17321 1
+ 5930 17328
= 17327 17329
* 394 896
+ 17331 8
+ 17331 1
+ 5 17333
= 17332 17334
all 17335
spec 34 5905 3384
spec 17336 2047 17337
spec 17330 542 17338
+ 542 2047
+ 5905 17340
+ 549 5930
+ 17321 17342
= 17343 17328
+ 1 549
= 5052 17345
spec 15 542 3384
spec 17346 2047 17347
refl 17341
law 17349
subst 17344 17340 17325 17348 17350
+ 17322 1
+ 17321 5052
= 17352 17353
+ 17331 5
+ 17355 1
= 17356 17332
all 17357
spec 23 5905 3384
spec 17358 542 17359
spec 17354 2047 17360
subst 17324 17341 17326 17351 17361
subst 17324 17326 17318 17339 17362
+ 17317 4586
+ 17322 5967
= 17365 17352
refl 17364
law 17367
subst 17366 4586 2047 5973 17368
= 17075 1
+ 542 5905
spec 17346 5905 17347
= 17075 5052
spec 5971 127 5972
refl 17072
law 17375
subst 17373 8441 5905 17374 17376
subst 17370 17371 17317 17372 17377
subst 17312 17072 17317 17378 17314
subst 17077 17364 17320 17369 17379
subst 17077 17320 17318 17363 17380
subst 17319 17073 17318 17381 17314
+ 2047 5905
+ 542 17383
+ 5930 17321
+ 549 17385
= 17386 1
+ 2047 17371
+ 549 17321
+ 5930 17389
= 17390 17216
refl 17388
law 17392
subst 17391 17371 17317 17372 17393
+ 549 17216
+ 5930 5052
= 17395 17396
+ 720 8
+ 5 9599
= 17398 17399
all 17400
spec 34 542 3384
spec 17401 2047 17402
spec 17397 5905 17403
subst 17387 17388 17318 17394 17404
= 17059 5052
= 17058 1
* 549 17121
* 720 11531
= 17409 1
+ 4586 8441
+ 5967 17074
= 17412 1
+ 2047 8441
+ 5930 17074
= 17415 17216
refl 17414
law 17417
subst 17416 8441 5905 17374 17418
+ 1 17074
= 17412 17420
refl 17411
law 17422
subst 17421 4586 2047 5973 17423
subst 17413 17414 17383 17419 17424
* 720 25
+ 5967 5970
= 17426 17427
spec 17146 5 17147
spec 17428 127 17429
subst 17410 17411 17383 17425 17430
= 17058 5970
spec 16790 5 16791
refl 17065
law 17434
subst 17432 150 17121 17433 17435
subst 17407 17408 17383 17431 17436
refl 17066
law 17438
subst 17406 17065 17383 17437 17439
subst 17071 17384 17318 17405 17440
subst 17071 17318 17073 17382 17441
subst 17071 17073 17068 17316 17442
mp 17069 17070 17443
intro 17444
mp 17063 17064 17445
intro 17446
mp 17057 3384 17447
intro 17448
gen 17449
mp 16743 3384 17450
intro 17451
dne 17452
mp 17048 3384 17453
intro 17454
gen 17455
mp 16746 3384 17456
intro 17457
dne 17458
mp 17040 3384 17459
intro 17460
gen 17461
mp 1592 3384 17462
intro 17463
dne 17464
mp 17033 3384 17465
intro 17466
gen 17467
mp 1595 3384 17468
intro 17469
dne 17470
intro 17471
intro 17472
gen 17473
gen 17474
gen 17475
gen 17476
mp 1618 17026 17477
intro 17478
+ 127 161
= 1620 17480
imp 17481 89
all 17482
imp 17483 89
= 1620 161
imp 17485 89
all 17486
imp 17487 89
= 1588 11591
imp 17489 89
all 17490
imp 17491 89
imp 17492 8212
imp 2461 17493
= 2719 18
imp 17495 89
all 17496
imp 17497 89
imp 17498 8500
imp 2762 17499
all 17500
spec 1572 127 3384
spec 17501 17 17502
spec 17494 163 17503
= 163 163
spec 17486 5 3384
refl 163
law 17507
mp 17505 17506 17508
intro 17509
mp 17488 17504 17510
= 268 1574
spec 17482 1 3384
= 1 17480
refl 1574
law 17515
subst 17514 1574 1575 3384 17516
+ 0 761
= 1 17518
= 17518 1
+ 0 2246
spec 3 2246 3384
= 17518 2
refl 1575
law 17524
subst 17523 268 2246 7892 17525
subst 17520 17521 2246 17522 17526
subst 17519 1575 2246 17527 17525
subst 10951 2246 1575 17528 7892
subst 10951 1575 1574 17517 17529
mp 17512 17513 17530
intro 17531
mp 17484 17511 17532
mp 1645 3384 17533
intro 17534
gen 17535
mp 1578 3384 17536
intro 17537
dne 17538
mp 272 3384 17539
intro 17540
gen 17541
mp 1581 3384 17542
intro 17543
dne 17544
intro 17545
gen 17546
gen 17547
mp 1585 17479 17548
intro 17549
+ 5 17
= 268 17551
imp 17552 89
all 17553
imp 17554 89
= 1620 18
imp 17556 89
all 17557
imp 17558 89
imp 17559 2602
imp 8638 17560
= 1588 18
imp 17562 89
all 17563
imp 17564 89
imp 17565 2461
imp 2564 17566
all 17567
spec 1567 17 3384
spec 17568 1 17569
spec 17561 5 17570
mp 1154 17571 3384
spec 4503 1 4504
subst 2602 8 13 17573 3384
mp 17555 17572 17574
intro 17575
intro 17576
gen 17577
gen 17578
gen 17579
mp 1573 17550 17580
intro 17581
+ 127 17
= 1620 17583
imp 17584 89
all 17585
+ 142 127
+ 17587 1
= 17588 142
imp 17589 89
all 17590
imp 17591 89
spec 102 142 3384
subst 2762 0 17 13813 17593
intro 17594
= 128 0
imp 17596 89
all 17597
imp 17598 89
spec 1480 17 3384
+ 127 142
+ 17601 1
+ 0 142
= 17602 17603
imp 17604 89
all 17605
imp 17606 89
+ 0 5
= 11592 17608
imp 17609 89
all 17610
imp 17611 89
= 143 0
imp 17613 89
all 17614
imp 17615 89
imp 17612 17616
+ 505 1
= 17618 18
imp 17619 89
all 17620
imp 17621 89
imp 17622 9777
all 17623
spec 181 17 3384
spec 17624 0 17625
spec 17617 127 17626
= 17588 17603
imp 17628 89
all 17629
imp 17630 89
= 17602 17587
imp 17632 89
all 17633
imp 17634 89
+ 142 394
+ 17636 1
+ 394 142
= 17637 17638
imp 17639 89
all 17640
imp 17641 89
+ 17638 1
= 17643 5
imp 17644 89
all 17645
imp 17646 89
= 17637 5
imp 17648 89
all 17649
imp 17650 89
imp 17647 17651
imp 17642 17652
+ 0 127
+ 394 542
+ 17655 1
= 17656 17
imp 17657 89
all 17658
imp 17659 89
= 17656 5
imp 17661 89
all 17662
imp 17663 89
imp 123 17664
imp 17660 17665
all 17666
+ 17 127
spec 140 17668 3384
spec 17667 17583 17669
spec 17653 17654 17670
= 17668 17583
= 17601 1
imp 17673 17651
spec 125 17668 3384
spec 17674 17583 17675
= 1 17587
spec 16790 17 16791
refl 17583
law 17679
subst 17677 17583 17668 17678 17680
mp 17672 17676 17681
mp 17635 17671 17682
= 143 17603
imp 17684 89
all 17685
imp 17686 89
= 17643 394
imp 17688 89
all 17689
imp 17690 89
imp 9317 17647
imp 17691 17692
+ 542 394
+ 17694 1
= 17695 17
imp 17696 89
all 17697
imp 17698 89
= 17695 5
imp 17700 89
all 17701
imp 17702 89
imp 123 17703
imp 17699 17704
all 17705
spec 140 17583 3384
spec 17706 127 17707
spec 17693 17654 17708
mp 17592 17709 3384
= 127 17654
imp 9318 9317
spec 125 127 3384
spec 17712 17654 17713
= 1 17603
spec 3 127 3384
refl 17654
law 17717
subst 17715 17654 127 17716 17718
mp 17711 17714 17719
mp 17687 17710 17720
mp 17631 17683 17721
mp 17607 17627 17722
mp 17599 17600 17723
mp 780 17595 17724
intro 17725
= 8483 142
imp 17727 89
all 17728
imp 17729 89
= 17588 1586
imp 17731 89
all 17732
imp 17733 89
= 17643 7543
imp 17735 89
all 17736
imp 17737 89
+ 7543 1
= 17739 5
imp 17740 89
all 17741
imp 17742 89
imp 17743 17647
imp 17738 17744
spec 17706 1620 17707
spec 17745 127 17746
= 17583 1620
= 17587 1
imp 17749 17647
spec 125 17583 3384
spec 17750 1620 17751
= 1 1586
refl 1620
law 17754
subst 17753 1620 17583 3384 17755
mp 17748 17752 17756
mp 17734 17747 17757
= 4535 142
imp 17759 89
all 17760
imp 17761 89
= 8483 4534
imp 17763 89
all 17764
imp 17765 89
= 17739 4544
imp 17767 89
all 17768
imp 17769 89
imp 4553 17743
imp 17770 17771
+ 8441 1
= 17773 17
imp 17774 89
all 17775
imp 17776 89
= 17773 5
imp 17778 89
all 17779
imp 17780 89
imp 123 17781
imp 17777 17782
all 17783
spec 140 1620 3384
spec 17784 761 17785
spec 17772 127 17786
= 2518 394
imp 17788 89
all 17789
imp 17790 89
= 2669 542
imp 17792 89
all 17793
imp 17794 89
= 17739 3972
imp 17796 89
all 17797
imp 17798 89
imp 123 17799
imp 17795 17800
= 5052 549
imp 17802 89
all 17803
imp 17804 89
+ 5903 1
= 17806 4586
imp 17807 89
all 17808
imp 17809 89
imp 123 17810
imp 17805 17811
all 17812
= 9599 127
imp 17814 89
all 17815
imp 17816 89
+ 5967 1
= 17818 163
imp 17819 89
all 17820
imp 17821 89
imp 123 17822
imp 17817 17823
all 17824
all 17825
spec 172 142 3384
spec 17826 142 17827
spec 17813 1 17828
spec 17801 5 17829
spec 107 142 3384
mp 17791 17830 17831
imp 302 294
spec 221 5 3384
spec 17833 1 17834
mp 215 17835 3384
mp 219 17832 17836
mp 17766 17787 17837
spec 4652 127 4653
mp 8831 17839 3384
mp 17762 17838 17840
mp 17730 17758 17841
mp 17592 17726 17842
mp 7983 3384 17843
intro 17844
= 2719 142
imp 17846 89
all 17847
imp 17848 89
spec 17847 1 3384
= 15700 17587
+ 1 3972
= 17852 16789
= 3972 142
imp 17853 17854
+ 1 5903
= 17856 13
= 5903 5
imp 17857 17858
all 17859
spec 46 1588 3384
spec 17860 127 17861
spec 17855 142 17862
= 16456 1
+ 4534 1588
+ 4544 3972
= 17866 1
* 394 25
* 542 150
= 17869 1
= 17869 2719
refl 17868
law 17872
subst 17871 25 5 3384 17873
subst 17870 1586 17587 3384 17874
= 1 17869
* 542 128
+ 4544 2719
= 17877 17878
* 549 8
+ 4586 6967
= 17880 17881
all 17882
spec 74 394 3384
spec 17883 17 17884
spec 17879 1 17885
subst 17876 17868 17865 17886 17873
subst 17867 17868 17587 17875 17887
= 16456 17852
= 1 4544
refl 4534
law 17891
subst 17890 4534 142 3384 17892
refl 15700
law 17894
subst 17889 142 4534 17893 17895
subst 17864 17865 17587 17888 17896
mp 17851 17863 17897
mp 7980 17850 17898
intro 17899
mp 17849 3384 17900
intro 17901
gen 17902
mp 122 3384 17903
intro 17904
dne 17905
mp 7983 3384 17906
intro 17907
mp 215 17845 17908
intro 17909
dne 17910
mp 7983 3384 17911
intro 17912
gen 17913
mp 17586 3384 17914
intro 17915
dne 17916
mp 8638 3384 17917
intro 17918
gen 17919
mp 271 3384 17920
intro 17921
dne 17922
intro 17923
intro 17924
gen 17925
gen 17926
gen 17927
mp 1568 17582 17928
intro 17929
mp 298 3384 7387
mp 1545 3384 7683
intro 17932
dne 17933
mp 446 3384 17934
mp 527 7673 3384
mp 446 17936 3384
intro 17937
intro 17938
gen 17939
mp 1549 17935 17940
intro 17941
mp 1552 17931 17942
intro 17943
intro 17944
gen 17945
gen 17946
gen 17947
mp 1559 17930 17948
intro 17949
imp 1514 89
all 17951
imp 17952 89
imp 15906 89
all 17954
imp 17955 89
spec 17954 1 3384
imp 791 15906
imp 766 15931
all 17959
imp 16022 15957
all 17961
all 17962
spec 1518 127 3384
spec 17963 17 17964
spec 17960 5 17965
spec 17958 1 17966
mp 822 17967 3384
mp 1514 17957 17968
intro 17969
mp 17956 3384 17970
intro 17971
gen 17972
mp 1493 3384 17973
intro 17974
dne 17975
mp 17953 3384 17976
intro 17977
gen 17978
mp 1496 16285 17979
intro 17980
dne 17981
mp 1535 3384 17982
intro 17983
= 5 5
imp 206 17985
+ 59 17
= 17987 17
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
imp 201 17992
imp 17993 89
imp 259 17994
imp 17995 89
imp 17986 17996
imp 17997 89
spec 1533 5 3384
intro 3418
mp 17986 3384 18000
mp 17995 18001 16347
intro 18002
mp 17998 17999 18003
intro 18004
mp 1535 3384 18005
intro 18006
mp 207 17984 18007
intro 18008
dne 18009
gen 18010
gen 18011
mp 1537 17950 18012
intro 18013
= 246 183
imp 18015 89
all 18016
imp 18017 89
imp 201 259
imp 18018 18019
spec 4635 208 4636
spec 18020 17 18021
imp 112 250
spec 190 0 3384
spec 18023 1 18024
mp 112 18025 6287
mp 250 18022 18026
mp 821 3384 15528
intro 18028
dne 18029
mp 453 18027 18030
mp 523 13811 18031
mp 13810 18032 13813
intro 18033
dne 18034
intro 18035
mp 1502 3384 18036
mp 453 3384 18030
spec 1505 5 3384
mp 821 3384 16037
intro 18040
dne 18041
mp 819 18039 18042
intro 18043
mp 1507 18038 18044
intro 18045
intro 18046
mp 1511 18037 18047
intro 18048
intro 18049
gen 18050
gen 18051
gen 18052
gen 18053
mp 1519 18014 18054
intro 18055
spec 367 1 3384
mp 259 18057 3384
imp 807 89
all 18059
imp 18060 89
imp 15831 89
all 18062
imp 18063 89
subst 1399 5 208 3384 3418
= 7 183
imp 18066 89
all 18067
imp 18068 89
* 183 1
+ 18070 5
= 18071 142
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
imp 18069 18076
imp 18077 89
imp 18078 89
all 18079
spec 330 1 3384
spec 329 17 18081
+ 3085 1
= 18083 394
imp 18084 89
imp 14153 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
+ 598 1
= 18094 542
imp 18095 89
imp 14197 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
spec 18102 1 3384
imp 616 18073
imp 18106 89
spec 18088 5 3384
mp 616 3384 3384
mp 18072 18109 3384
intro 18110
mp 18107 18108 18111
intro 18112
mp 18090 18105 18113
intro 18114
mp 18104 3384 18115
intro 18116
gen 18117
mp 18074 3384 18118
intro 18119
dne 18120
intro 18121
mp 18075 3384 3384
intro 18123
intro 18124
mp 18077 3384 18125
intro 18126
dne 18127
mp 18075 18122 18128
intro 18129
mp 18069 3384 3384
intro 18131
intro 18132
mp 18077 3384 18133
intro 18134
dne 18135
mp 18069 18130 18136
intro 18137
mp 18078 18138 3384
mp 18093 3384 18139
intro 18140
gen 18141
mp 18080 18082 18142
intro 18143
dne 18144
subst 18064 208 5 18065 18145
mp 18061 3384 18146
intro 18147
gen 18148
mp 211 18058 18149
intro 18150
dne 18151
intro 18152
gen 18153
gen 18154
mp 1500 18056 18155
intro 18156
mp 102 3384 15249
spec 92 1 3384
mp 92 3384 18159
intro 6264
gen 18161
mp 1484 18160 18162
intro 18163
mp 1487 18158 18164
intro 18165
gen 18166
mp 1491 18157 18167
intro 18168
spec 229 1 3384
spec 228 0 18170
mp 1479 18171 3384
mp 112 18172 6287
intro 18173
gen 18174
mp 1481 18169 18175
intro 18176
spec 3407 1 3408
mp 1120 3384 3384
intro 18179
intro 18180
mp 1210 3384 18181
intro 18182
dne 18183
mp 1120 18178 18184
subst 1205 1 51 3384 3715
mp 3405 18185 18186
intro 18187
mp 1471 5285 3384
mp 1203 18188 18189
intro 18190
intro 18191
gen 18192
mp 1476 18177 18193
intro 18194
spec 1466 1 3384
spec 1465 51 18196
mp 1471 18197 3384
mp 97 18198 6358
intro 18199
gen 18200
mp 1473 18195 18201
intro 18202
imp 294 768
imp 136 18204
spec 229 5 3384
spec 18205 1 18206
mp 944 4988 3384
mp 207 18208 3384
mp 123 18207 18209
mp 219 18210 6308
mp 119 3384 18211
intro 18212
subst 119 0 5 10445 3384
intro 18214
mp 781 18215 6295
subst 1205 1 5 18216 3715
mp 119 3384 18217
intro 18218
mp 207 18213 18219
intro 18220
dne 18221
mp 119 3384 18222
intro 18223
subst 768 0 1 5122 3384
intro 18225
spec 1338 1 3384
subst 298 5 0 3384 3384
mp 1337 18227 18228
mp 206 18226 18229
mp 119 3384 18230
intro 18231
mp 1340 18224 18232
intro 18233
dne 18234
intro 18235
intro 18236
gen 18237
gen 18238
mp 1467 18203 18239
intro 18240
spec 1453 1 3384
mp 1450 3384 3384
intro 18243
intro 18244
mp 1452 18242 18245
intro 18246
dne 18247
imp 527 89
imp 453 18249
imp 1120 18250
spec 18251 1 3384
mp 1120 18252 3384
mp 409 18253 3384
imp 2848 8282
spec 1157 5 7397
spec 18255 17 18256
mp 298 18257 3384
mp 2848 18258 3384
mp 446 18254 18259
intro 18260
intro 18261
intro 18262
gen 18263
mp 1445 18179 18264
intro 18265
mp 1448 18248 18266
intro 18267
mp 1417 3384 3384
intro 18269
intro 18270
mp 1456 3384 18271
intro 18272
dne 18273
mp 1417 18268 18274
intro 18275
mp 1456 3384 7384
intro 18277
dne 18278
mp 298 18276 18279
intro 18280
mp 1457 3384 3384
intro 18282
intro 18283
mp 1459 3384 18284
intro 18285
dne 18286
mp 1457 18281 18287
intro 18288
mp 1459 3384 18181
intro 18290
dne 18291
mp 1120 18289 18292
intro 18293
mp 1460 18294 3384
intro 18295
gen 18296
gen 18297
mp 1463 18241 18298
intro 18299
mp 1120 3384 18184
spec 1225 1 3384
spec 1224 5 18302
mp 298 18303 3384
mp 1120 18304 3384
mp 409 18305 3384
mp 1405 18306 3384
intro 18307
intro 18308
intro 18309
gen 18310
mp 1445 18301 18311
intro 18312
intro 18313
mp 1449 3384 18314
spec 1359 1 3384
mp 1120 18316 3384
mp 1212 18317 3384
spec 1429 1 3384
mp 1120 18319 3384
mp 409 18320 3384
mp 298 18321 3384
intro 18322
mp 409 3384 3384
intro 18324
intro 18325
mp 1350 3384 18326
intro 18327
dne 18328
mp 409 18323 18329
intro 18330
mp 1350 3384 18181
intro 18332
dne 18333
mp 1120 18331 18334
intro 18335
mp 1351 3384 3384
intro 18337
intro 18338
mp 1353 3384 18339
intro 18340
dne 18341
mp 1351 18336 18342
intro 18343
mp 1353 3384 7384
intro 18345
dne 18346
mp 298 18344 18347
intro 18348
mp 1354 18349 3384
mp 89 3384 18350
intro 18351
gen 18352
mp 1356 18318 18353
intro 18354
dne 18355
intro 18356
dne 18357
intro 18358
mp 1445 3384 3384
intro 18360
intro 18361
mp 1447 3384 18362
intro 18363
dne 18364
mp 1445 18359 18365
intro 18366
mp 1447 3384 18181
intro 18368
dne 18369
mp 1120 18367 18370
intro 18371
mp 1448 18372 3384
intro 18373
mp 1450 18315 18374
intro 18375
gen 18376
mp 1454 18300 18377
intro 18378
mp 1427 3384 3423
spec 1224 17 18302
mp 446 18381 3384
mp 1120 18382 3384
mp 453 18383 3384
all 18251
= 695 1361
imp 18386 89
all 18387
imp 18388 89
= 592 369
imp 18390 89
all 18391
imp 18392 89
imp 398 89
imp 409 18394
imp 1120 18395
all 18396
imp 3511 89
imp 18397 18398
imp 18393 18399
imp 1120 18400
imp 2598 18401
spec 1422 17 3384
spec 18402 5 18403
mp 1861 18404 3384
mp 1221 18405 3384
mp 18389 18406 3384
mp 18385 18407 3384
mp 1867 18384 18408
intro 18409
intro 18410
intro 18411
gen 18412
mp 1430 18380 18413
intro 18414
mp 1433 3410 18415
intro 18416
intro 18417
intro 18418
intro 18419
intro 18420
gen 18421
gen 18422
mp 1442 18379 18423
intro 18424
spec 4632 1 4637
mp 4630 18426 4639
mp 1120 18427 3384
mp 259 18057 18428
imp 219 18249
imp 1120 18430
all 18431
= 592 1243
imp 18433 89
all 18434
imp 18435 89
imp 219 18394
imp 1120 18437
all 18438
imp 18439 18398
imp 18436 18440
imp 2598 18441
spec 1409 17 3384
spec 18442 1 18443
mp 1861 18444 3384
subst 18393 5 208 3384 3384
mp 1374 18445 18446
imp 786 18394
imp 1120 18448
spec 18449 1 3384
mp 1120 18450 3384
subst 1501 17 6 3384 3453
spec 189 5 6082
mp 219 18453 3384
subst 201 6 17 18452 18454
mp 453 18451 18455
intro 18456
intro 18457
gen 18458
mp 18432 18447 18459
mp 1867 3384 18460
intro 18461
gen 18462
mp 211 18429 18463
intro 18464
dne 18465
intro 18466
intro 18467
intro 18468
intro 18469
gen 18470
gen 18471
mp 1423 18425 18472
intro 18473
= 1249 142
imp 18475 89
all 18476
imp 18477 89
imp 18436 89
imp 18478 18479
imp 18480 89
imp 18481 123
all 18482
imp 18483 1170
imp 1120 18484
all 18485
imp 18486 89
imp 1221 18487
imp 18488 89
imp 1405 18489
imp 18489 1405
imp 18491 89
imp 18490 18492
spec 1394 5 3384
mp 18491 3384 3384
intro 18495
intro 18496
mp 18493 18494 18497
intro 18498
dne 18499
imp 294 18249
imp 1120 18501
spec 18502 1 3384
mp 1120 18503 3384
imp 4450 89
imp 18505 294
spec 1162 5 3384
spec 18506 1 18507
imp 18481 89
all 18509
spec 1289 17 3384
= 592 142
imp 18512 89
all 18513
imp 18514 89
spec 196 127 3384
* 313 313
+ 18517 1
= 18518 142
imp 18519 89
all 18520
imp 18521 89
= 592 18517
imp 18523 89
all 18524
imp 18525 89
* 591 591
= 4699 18527
imp 18528 89
all 18529
imp 18530 89
+ 18527 1
= 18532 5
imp 18533 89
all 18534
imp 18535 89
imp 18536 14291
imp 18531 18537
= 4018 17
imp 18539 89
all 18540
imp 18541 89
= 4018 5
imp 18543 89
all 18544
imp 18545 89
imp 123 18546
imp 18542 18547
all 18548
* 183 183
spec 140 313 3384
spec 18549 18550 18551
spec 18538 127 18552
mp 18526 18553 3384
= 18518 369
imp 18555 89
all 18556
imp 18557 89
= 18532 1361
imp 18559 89
all 18560
imp 18561 89
= 1362 5
imp 18563 89
all 18564
imp 18565 89
imp 18566 18536
imp 18562 18567
* 593 593
+ 18569 1
= 18570 17
imp 18571 89
all 18572
imp 18573 89
= 18570 5
imp 18575 89
all 18576
imp 18577 89
imp 123 18578
imp 18574 18579
all 18580
* 1 1
spec 140 18550 3384
spec 18581 18582 18583
spec 18568 127 18584
= 18532 69
imp 18586 89
all 18587
imp 18588 89
imp 4460 18589
imp 4456 18590
= 4699 127
imp 18592 89
all 18593
imp 18594 89
+ 11912 1
= 18596 163
imp 18597 89
all 18598
imp 18599 89
imp 123 18600
imp 18595 18601
all 18602
= 4018 127
imp 18604 89
all 18605
imp 18606 89
* 2078 17
+ 18608 1
= 18609 163
imp 18610 89
all 18611
imp 18612 89
imp 123 18613
imp 18607 18614
all 18615
all 18616
spec 172 183 3384
spec 18617 1 18618
spec 18603 183 18619
spec 18591 1 18620
imp 136 4460
imp 1294 18622
= 4699 17
imp 18624 89
all 18625
imp 18626 89
imp 123 14291
imp 18627 18628
all 18629
spec 140 183 3384
spec 18630 5 18631
spec 18623 1 18632
mp 14659 18633 3384
= 1249 394
imp 18635 89
all 18636
imp 18637 89
= 4699 1243
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18638 18643
imp 18644 89
imp 18645 136
spec 18646 1 3384
mp 18481 18647 3384
mp 123 18634 18648
mp 4450 18621 18649
mp 4450 18650 18649
mp 18558 18585 18651
mp 18478 3384 3384
intro 18653
intro 18654
mp 18480 3384 18655
intro 18656
dne 18657
mp 18478 18652 18658
mp 18522 18554 18659
mp 18515 18516 18660
mp 89 3384 18661
intro 18662
gen 18663
mp 18510 18511 18664
intro 18665
dne 18666
intro 18667
mp 1160 18508 18668
mp 219 18504 18669
mp 446 18670 3384
intro 18671
intro 18672
intro 18673
gen 18674
mp 18486 3410 18675
intro 18676
mp 18489 18500 18677
intro 18678
intro 18679
intro 18680
gen 18681
gen 18682
mp 1410 18474 18683
intro 18684
imp 1377 89
all 18686
spec 1289 5 3384
imp 4450 1212
imp 1861 18689
imp 1154 18690
spec 1225 5 3384
spec 18691 17 18692
mp 2848 18693 3384
mp 1221 18694 3384
= 695 183
imp 18696 89
all 18697
imp 18698 89
imp 201 4450
imp 18699 18700
spec 4463 208 4465
spec 18701 17 18702
imp 136 13101
spec 190 5 3384
spec 18704 1 18705
imp 18481 136
spec 18707 1 3384
mp 1377 18708 3384
mp 123 18706 18709
mp 188 18703 18710
imp 18481 786
spec 1319 17 3384
mp 1861 18713 3450
spec 18712 1 18714
mp 1377 18715 3384
mp 453 18711 18716
mp 2029 18695 18717
mp 1867 18718 3384
mp 89 3384 18719
intro 18720
gen 18721
mp 18687 18688 18722
intro 18723
dne 18724
intro 18725
intro 18726
intro 18727
gen 18728
mp 1386 18301 18729
intro 18730
intro 18731
mp 1390 3384 18732
imp 18645 123
all 18734
imp 18735 18249
imp 1120 18736
spec 18737 1 3384
imp 3406 1120
imp 259 18739
spec 225 51 3384
spec 18740 1 18741
spec 1343 1 3384
spec 1342 17 18743
= 64 17
spec 444 5 3384
subst 14406 59 17 3384 8400
mp 18745 18746 18747
intro 18748
mp 446 18744 18749
spec 4632 17 4637
mp 4630 18751 4639
mp 1861 18752 3384
mp 523 13811 18753
mp 13810 18754 13813
intro 18755
mp 1760 18750 18756
mp 206 18757 6300
intro 18758
mp 5112 6288 18759
mp 259 18742 18760
imp 4450 769
spec 204 5 3384
spec 18762 17 18763
mp 2029 18764 3384
subst 1424 51 1 18186 11341
subst 6653 59 5 18766 6681
subst 768 59 17 3384 18767
mp 1714 18765 18768
intro 18769
refl 51
law 18771
subst 1203 51 1 3384 18772
mp 1203 18770 18773
intro 18774
mp 3406 18761 18775
mp 1120 18738 18776
= 1362 142
imp 18778 89
all 18779
imp 18780 89
* 127 127
+ 18782 1
= 18783 394
imp 18784 89
all 18785
imp 18786 89
imp 18787 18646
= 1362 542
imp 18789 89
all 18790
imp 18791 89
= 1249 542
imp 18793 89
all 18794
imp 18795 89
= 4018 1243
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18796 18801
imp 18802 89
imp 18803 123
imp 18792 18804
all 18805
spec 1381 127 3384
spec 18806 5 18807
spec 18788 1 18808
all 789
imp 18810 89
= 1362 378
imp 18812 89
all 18813
imp 18814 89
= 18783 751
imp 18816 89
all 18817
imp 18818 89
= 8458 5
imp 18820 89
all 18821
imp 18822 89
= 18783 5
imp 18824 89
all 18825
imp 18826 89
imp 18823 18827
imp 18819 18828
* 142 142
+ 18830 1
= 18831 17
imp 18832 89
all 18833
imp 18834 89
= 18831 5
imp 18836 89
all 18837
imp 18838 89
imp 123 18839
imp 18835 18840
all 18841
spec 140 369 3384
spec 18842 69 18843
spec 18829 127 18844
= 128 142
imp 18846 89
all 18847
imp 18848 89
= 18783 761
imp 18850 89
all 18851
imp 18852 89
imp 136 18853
imp 18849 18854
= 143 394
imp 18856 89
all 18857
imp 18858 89
= 162 1586
imp 18860 89
all 18861
imp 18862 89
imp 123 18863
imp 18859 18864
all 18865
= 4535 163
imp 18867 89
all 18868
imp 18869 89
imp 123 18870
imp 9369 18871
all 18872
all 18873
spec 172 5 3384
spec 18874 17 18875
spec 18866 5 18876
spec 18855 5 18877
imp 132 89
imp 665 89
imp 18880 393
spec 221 17 3384
spec 18881 5 18882
mp 18879 18883 3384
mp 405 18878 18884
mp 4574 18885 4647
mp 18815 18845 18886
imp 16053 18823
spec 125 69 3384
spec 18888 127 18889
mp 5883 18890 3384
mp 18811 18887 18891
mp 18781 18809 18892
mp 18481 18893 3384
intro 18894
gen 18895
mp 18483 18777 18896
mp 446 18897 18749
mp 89 3384 18898
intro 18899
all 18707
spec 18737 5 3384
mp 1221 18902 3384
= 18783 142
imp 18904 89
all 18905
imp 18906 89
= 18831 394
imp 18908 89
all 18909
imp 18910 89
imp 18645 665
imp 18911 18912
spec 18806 17 18807
spec 18913 1 18914
= 18783 378
imp 18916 89
all 18917
imp 18918 89
= 18831 751
imp 18920 89
all 18921
imp 18922 89
imp 18823 18839
imp 18923 18924
* 394 394
+ 18926 1
= 18927 17
imp 18928 89
all 18929
imp 18930 89
= 18927 5
imp 18932 89
all 18933
imp 18934 89
imp 123 18935
imp 18931 18936
all 18937
spec 140 1361 3384
spec 18938 69 18939
spec 18925 127 18940
= 143 142
imp 18942 89
all 18943
imp 18944 89
= 18831 761
imp 18946 89
all 18947
imp 18948 89
imp 665 18949
imp 18945 18950
= 4535 1586
imp 18952 89
all 18953
imp 18954 89
imp 123 18955
imp 17791 18956
all 18957
= 2669 127
imp 18959 89
all 18960
imp 18961 89
= 17739 163
imp 18963 89
all 18964
imp 18965 89
imp 123 18966
imp 18962 18967
all 18968
all 18969
spec 172 17 3384
spec 18970 17 18971
spec 18958 17 18972
spec 18951 5 18973
mp 13913 18974 13915
mp 132 18975 3384
mp 18919 18941 18976
mp 18811 18977 18891
mp 18907 18915 18978
mp 18481 18979 3384
intro 18980
gen 18981
mp 18901 18903 18982
mp 2848 18983 3384
mp 89 3384 18984
intro 18985
mp 215 18900 18986
intro 18987
dne 18988
mp 89 3384 18989
intro 18990
gen 18991
mp 297 3384 18992
intro 18993
dne 18994
intro 18995
mp 409 18996 18329
intro 18997
mp 1120 18998 18334
intro 18999
mp 1351 19000 18342
intro 19001
mp 298 19002 18347
intro 19003
mp 1354 19004 3384
mp 89 3384 19005
intro 19006
gen 19007
mp 1356 18318 19008
intro 19009
dne 19010
intro 19011
dne 19012
intro 19013
mp 1386 3384 3384
intro 19015
intro 19016
mp 1388 3384 19017
intro 19018
dne 19019
mp 1386 19014 19020
intro 19021
mp 1388 3384 18181
intro 19023
dne 19024
mp 1120 19022 19025
intro 19026
mp 1389 19027 3384
intro 19028
mp 1391 18733 19029
intro 19030
gen 19031
mp 1395 18685 19032
intro 19033
spec 1162 1 3384
spec 1161 5 19035
= 695 127
imp 19037 89
all 19038
imp 19039 89
spec 196 17 3384
+ 1243 1
= 19042 127
imp 19043 89
all 19044
imp 19045 89
= 592 18550
imp 19047 89
all 19048
imp 19049 89
+ 18550 1
= 19051 5
imp 19052 89
all 19053
imp 19054 89
imp 19055 4460
imp 19050 19056
* 208 208
spec 18630 19058 18631
spec 19057 17 19059
mp 1374 3384 3384
intro 19061
intro 19062
mp 1376 3384 19063
intro 19064
dne 19065
mp 1374 19060 19066
= 19042 1361
imp 19068 89
all 19069
imp 19070 89
= 19051 18782
imp 19072 89
all 19073
imp 19074 89
imp 18827 19055
imp 19075 19076
= 18518 17
imp 19078 89
all 19079
imp 19080 89
= 18518 5
imp 19082 89
all 19083
imp 19084 89
imp 123 19085
imp 19081 19086
all 19087
spec 140 19058 3384
spec 19088 369 19089
spec 19077 17 19090
= 19051 163
imp 19092 89
all 19093
imp 19094 89
imp 201 19095
imp 2029 19096
* 313 17
+ 19098 1
= 19099 761
imp 19100 89
all 19101
imp 19102 89
imp 123 19103
imp 13569 19104
all 19105
* 591 17
+ 19107 1
= 19108 163
imp 19109 89
all 19110
imp 19111 89
imp 123 19112
imp 1294 19113
all 19114
all 19115
spec 172 208 3384
spec 19116 5 19117
spec 19106 208 19118
spec 19097 5 19119
mp 409 19120 3384
mp 409 19121 3384
mp 19071 19091 19122
mp 1366 19123 3384
mp 19046 19067 19124
mp 19040 19041 19125
intro 19126
mp 1349 19036 19127
intro 19128
intro 19129
gen 19130
gen 19131
gen 19132
mp 1382 19034 19133
intro 19134
spec 1332 1 3384
mp 1120 19136 3384
mp 1212 19137 3384
imp 453 89
imp 1120 19139
imp 19140 89
imp 19141 89
imp 446 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
spec 19145 1 3384
spec 1342 5 18743
mp 298 19149 3384
= 0 5
spec 5113 5 5114
spec 4632 5 4637
mp 4630 19153 4639
mp 1221 19154 3384
mp 255 19152 19155
mp 19151 19156 10445
intro 19157
mp 1340 19150 19158
mp 206 19159 6300
intro 19160
mp 5112 6288 19161
mp 259 18742 19162
mp 1203 3384 18773
intro 19164
mp 3406 19163 19165
mp 1120 3384 19166
spec 225 1 3384
spec 224 5 19168
mp 1340 6307 19158
mp 219 19169 19170
mp 1321 19171 3384
mp 409 19167 19172
intro 19173
mp 1351 7382 19174
intro 19175
mp 1354 19148 19176
intro 19177
intro 19178
mp 1321 3384 3384
intro 19180
intro 19181
mp 1323 3384 19182
intro 19183
dne 19184
mp 1321 19179 19185
intro 19186
mp 1204 3384 3384
intro 19188
intro 19189
mp 1323 3384 19190
intro 19191
dne 19192
mp 1204 19187 19193
intro 19194
mp 1324 3384 3384
intro 19196
intro 19197
mp 1326 3384 19198
intro 19199
dne 19200
mp 1324 19195 19201
intro 19202
mp 1326 3384 7384
intro 19204
dne 19205
mp 298 19203 19206
intro 19207
mp 1327 19208 3384
mp 19147 3384 19209
intro 19210
gen 19211
mp 1329 19138 19212
intro 19213
dne 19214
intro 19215
intro 19216
gen 19217
mp 1360 19135 19218
intro 19219
all 829
imp 19221 89
= 128 163
imp 19223 89
all 19224
imp 19225 89
= 143 161
imp 19227 89
all 19228
imp 19229 89
= 162 5
imp 19231 89
all 19232
imp 19233 89
imp 19234 665
imp 19230 19235
imp 123 9317
imp 9777 19237
all 19238
spec 140 17 3384
spec 19239 70 19240
spec 19236 5 19241
= 143 761
imp 19243 89
all 19244
imp 19245 89
imp 259 19246
spec 289 17 3384
spec 19247 1 19248
mp 259 19249 16284
mp 19226 19242 19250
imp 16696 19234
spec 125 70 3384
spec 19252 5 19253
mp 839 19254 3384
mp 19222 19251 19255
intro 19256
= 163 268
subst 19258 1 0 3384 14986
subst 16696 3728 0 3732 19259
subst 768 70 0 19260 16709
mp 781 3384 19261
intro 19262
mp 207 19257 19263
mp 132 3384 19264
intro 19265
gen 19266
mp 943 3384 19267
intro 19268
dne 19269
intro 19270
intro 19271
gen 19272
gen 19273
mp 1348 19220 19274
intro 19275
mp 206 3384 18229
intro 19277
intro 19278
intro 19279
gen 19280
gen 19281
mp 1344 19276 19282
intro 19283
spec 49 1 3384
= 1 2825
refl 48
law 19287
subst 19286 48 5 3384 19288
subst 768 48 0 19285 19289
mp 781 3384 19290
intro 19291
gen 19292
mp 1336 3384 19293
intro 19294
dne 19295
intro 19296
gen 19297
mp 1339 19284 19298
intro 19299
imp 1399 89
imp 19301 89
imp 1204 19302
imp 19303 89
imp 19304 89
imp 446 19305
imp 19306 89
imp 19307 89
all 19308
imp 19309 89
spec 19308 1 3384
mp 1321 19188 3384
intro 19312
mp 1324 7382 19313
intro 19314
mp 1327 19311 19315
intro 19316
mp 19310 3384 19317
intro 19318
dne 19319
intro 19320
intro 19321
gen 19322
mp 1208 18179 19323
intro 19324
mp 1211 3384 19325
intro 19326
dne 19327
intro 19328
intro 19329
gen 19330
mp 1333 19300 19331
intro 19332
imp 1377 453
imp 1861 19334
spec 1316 5 3384
spec 19335 1 19336
mp 1221 19337 3384
mp 1268 19338 3384
intro 19339
gen 19340
intro 19341
gen 19342
mp 1320 19333 19343
intro 19344
imp 302 453
spec 589 5 3384
spec 19346 1 19347
= 1362 17
imp 19349 89
all 19350
imp 19351 89
= 184 1361
imp 19353 89
all 19354
imp 19355 89
= 695 18782
imp 19357 89
all 19358
imp 19359 89
imp 18827 4450
imp 19360 19361
spec 4463 369 4465
spec 19362 5 19363
spec 1312 5 3384
mp 1221 19365 3384
mp 19356 19364 19366
= 1362 369
imp 19368 89
all 19369
imp 19370 89
= 18783 1361
imp 19372 89
all 19373
imp 19374 89
imp 18566 18827
imp 19375 19376
spec 18842 18582 18843
spec 19377 5 19378
= 18783 69
imp 19380 89
all 19381
imp 19382 89
imp 136 19383
imp 132 19384
spec 18874 1 18875
spec 170 5 19386
spec 19385 1 19387
mp 123 19388 3384
mp 123 19389 3384
mp 19371 19379 19390
mp 1261 3384 3384
intro 19392
intro 19393
mp 1267 3384 19394
intro 19395
dne 19396
mp 1261 19391 19397
mp 19352 19367 19398
mp 13774 13775 19399
intro 19400
mp 215 19348 19401
intro 19402
intro 19403
gen 19404
gen 19405
mp 1317 19345 19406
intro 19407
+ 1953 1
= 19409 369
imp 19410 89
all 19411
imp 19412 89
= 7 1953
imp 19414 89
all 19415
imp 19416 89
= 4470 5
imp 19418 89
all 19419
imp 19420 89
imp 19421 201
imp 4478 19422
s 55
spec 14662 19424 14663
spec 19423 18582 19425
= 208 19424
= 6 1
imp 19428 201
spec 125 208 3384
spec 19429 19424 19430
= 1 1953
= 1953 1
spec 15 1 3384
spec 14 51 19434
= 1 4502
= 4502 1
s 8404
= 4509 208
add0 1
law 19440
refl 19438
law 19442
subst 19439 8404 1 19441 19443
addS 1 0
law 19445
subst 19437 19438 208 19444 19446
refl 13751
law 19448
subst 19436 13751 208 19447 19449
= 1953 208
refl 19424
law 19452
subst 19451 55 1 6380 19453
subst 19433 208 13751 19450 19454
subst 19433 13751 246 19435 19455
subst 19432 19424 246 19456 19453
subst 19428 13751 246 19435 19450
subst 19428 246 19424 19457 19458
mp 19427 19431 19459
mp 19417 19426 19460
= 4470 1361
imp 19462 89
all 19463
imp 19464 89
imp 18566 19421
imp 19465 19466
= 4485 17
imp 19468 89
all 19469
imp 19470 89
imp 123 4489
imp 19471 19472
all 19473
spec 140 19424 3384
spec 19474 18582 19475
spec 19467 18582 19476
= 4470 69
imp 19478 89
all 19479
imp 19480 89
imp 123 19481
imp 255 19482
imp 1221 19483
spec 4603 1 4604
spec 4602 1 19485
spec 19484 1 19486
mp 1120 19487 3384
mp 259 19488 18428
spec 107 1 3384
mp 107 19489 19490
mp 19413 19477 19491
= 18582 18582
= 369 1
imp 19494 18566
spec 125 18582 3384
spec 19495 18582 19496
refl 18582
law 19498
mp 19493 19497 19499
mp 1253 19492 19500
mp 19413 19461 19501
intro 19502
gen 19503
mp 1313 19408 19504
intro 19505
= 1296 19107
imp 19507 89
all 19508
imp 19509 89
* 593 127
= 2328 19511
imp 19512 89
all 19513
imp 19514 89
+ 19511 1
= 19516 5
imp 19517 89
all 19518
imp 19519 89
= 2328 5
imp 19521 89
all 19522
imp 19523 89
imp 19520 19524
imp 19515 19525
= 11395 17
imp 19527 89
all 19528
imp 19529 89
= 11395 5
imp 19531 89
all 19532
imp 19533 89
imp 123 19534
imp 19530 19535
all 19536
s 163
spec 140 19538 3384
spec 19537 3085 19539
spec 19526 70 19540
+ 161 51
+ 19542 1
= 19543 19107
imp 19544 89
all 19545
imp 19546 89
= 1296 19542
imp 19548 89
all 19549
imp 19550 89
+ 2326 51
= 2328 19552
imp 19553 89
all 19554
imp 19555 89
+ 19552 1
= 19557 5
imp 19558 89
all 19559
imp 19560 89
imp 19561 19524
imp 19556 19562
+ 163 51
spec 19537 19564 19539
spec 19563 3085 19565
= 19538 19564
= 1295 1
imp 19568 19524
spec 125 19538 3384
spec 19569 19564 19570
+ 51 7872
= 1 19542
= 19542 1
+ 7872 51
+ 945 1
+ 1 945
= 19576 19577
spec 15 7872 3384
spec 19578 51 19579
= 19542 13751
refl 19564
law 19582
subst 19581 163 7872 8608 19583
subst 19574 19575 19572 19580 19584
subst 19573 19564 19572 19585 19583
+ 945 51
= 1 19587
= 19587 1
+ 7872 0
s 19590
+ 945 0
s 19592
= 19593 208
add0 7872
law 19595
refl 19591
law 19597
subst 19594 19590 7872 19596 19598
addS 7872 0
law 19600
subst 19589 19591 13674 19599 19601
refl 19575
law 19603
subst 19588 19575 13674 19602 19604
= 1295 208
refl 19538
law 19607
subst 19606 163 7872 8608 19608
subst 19568 13674 19575 19605 19609
subst 19568 19575 19572 19580 19610
subst 19568 19572 19564 19586 19611
mp 19567 19571 19612
mp 19551 19566 19613
+ 161 17
+ 19615 1
= 19616 19107
imp 19617 89
all 19618
imp 19619 89
= 19543 19615
imp 19621 89
all 19622
imp 19623 89
+ 2326 127
= 19557 19625
imp 19626 89
all 19627
imp 19628 89
+ 19625 1
= 19630 5
imp 19631 89
all 19632
imp 19633 89
imp 19634 19561
imp 19629 19635
+ 3287 51
+ 19637 1
= 19638 17
imp 19639 89
all 19640
imp 19641 89
= 19638 5
imp 19643 89
all 19644
imp 19645 89
imp 123 19646
imp 19642 19647
all 19648
+ 163 5
spec 140 19564 3384
spec 19649 19650 19651
spec 19636 3085 19652
= 162 161
imp 19654 89
all 19655
imp 19656 89
+ 2326 1
= 19658 2326
imp 19659 89
all 19660
imp 19661 89
+ 2326 5
= 19557 19663
imp 19664 89
all 19665
imp 19666 89
imp 259 19667
imp 19662 19668
+ 3287 1
= 19670 3287
imp 19671 89
all 19672
imp 19673 89
+ 3287 17
+ 19675 1
+ 3287 5
= 19676 19677
imp 19678 89
all 19679
imp 19680 89
imp 123 19681
imp 19674 19682
all 19683
+ 4194 1
= 19685 127
imp 19686 89
all 19687
imp 19688 89
+ 4194 17
+ 19690 1
= 19691 150
imp 19692 89
all 19693
imp 19694 89
imp 123 19695
imp 19689 19696
all 19697
all 19698
spec 159 163 3384
spec 19699 163 19700
spec 19684 51 19701
spec 19669 5 19702
spec 107 163 3384
mp 19657 19703 19704
mp 255 19705 3384
mp 19624 19653 19706
= 19650 3085
= 19615 1
imp 19709 19634
spec 125 19650 3384
spec 19710 3085 19711
+ 5 7872
= 1 19107
= 19107 1
* 3939 5
* 11567 17
= 19717 1
+ 1952 163
+ 4468 161
= 19720 1
+ 5 163
+ 17 161
= 19723 25
refl 19722
law 19725
subst 19724 163 7872 8608 19726
+ 1 161
= 19720 19728
refl 19719
law 19730
subst 19729 1952 5 4523 19731
subst 19721 19722 19713 19727 19732
* 11567 1
+ 55 1620
= 19734 19735
* 4499 1
+ 55 59
= 19737 19738
all 19739
spec 80 51 3384
spec 19740 127 19741
spec 19736 5 19742
subst 19718 19719 19713 19733 19743
= 19107 2552
= 591 1
spec 16790 51 16791
= 1 11579
= 11579 1
+ 142 0
s 19750
= 19751 208
refl 3994
law 19753
subst 19752 3993 127 15861 19754
addS 127 0
law 19756
subst 19749 3994 313 19755 19757
refl 3988
law 19759
subst 19748 3988 313 19758 19760
subst 19746 3988 3939 19747 19761
refl 3085
law 19763
subst 19745 313 3939 19762 19764
subst 19715 19716 19713 19744 19765
subst 19714 3085 19713 19766 19764
+ 7872 5
spec 19578 5 19579
= 19615 42
refl 19650
law 19771
subst 19770 163 7872 8608 19772
subst 19709 19768 19713 19769 19773
subst 19709 19713 3085 19767 19774
mp 19708 19712 19775
mp 19620 19707 19776
mp 19547 19614 19777
mp 19510 19541 19778
= 19516 761
imp 19780 89
all 19781
imp 19782 89
imp 136 19783
imp 4703 19784
= 18609 1586
imp 19786 89
all 19787
imp 19788 89
imp 123 19789
imp 4754 19790
all 19791
* 2470 17
+ 19793 1
= 19794 163
imp 19795 89
all 19796
imp 19797 89
imp 123 19798
imp 4804 19799
all 19800
all 19801
spec 172 313 3384
spec 19802 17 19803
spec 19792 5 19804
spec 19785 1 19805
mp 1294 19806 3384
mp 123 19807 3384
mp 19112 19779 19808
intro 19809
intro 19810
intro 19811
gen 19812
gen 19813
gen 19814
gen 19815
mp 1307 19506 19816
intro 19817
= 1249 183
imp 19819 89
all 19820
imp 19821 89
= 12829 1243
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
imp 19822 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
imp 1289 19832
all 19833
= 1249 0
imp 19835 89
all 19836
imp 19837 89
= 246 1243
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19838 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
ind 1289
spec 19846 0 3384
mp 1240 19850 3384
intro 19851
mp 19848 19849 19852
= 1249 591
imp 19854 89
all 19855
imp 19856 89
+ 2089 1
= 19858 1243
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 19857 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 1377 19868
spec 1285 5 3384
spec 19869 1 19870
mp 1268 19871 3384
mp 1283 3384 19872
intro 19873
gen 19874
mp 1288 3384 19875
intro 19876
dne 19877
intro 19878
gen 19879
mp 19834 19853 19880
mp 1290 19818 19881
intro 19882
= 19042 183
imp 19884 89
all 19885
imp 19886 89
* 13113 13113
= 12829 19888
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 19887 19893
imp 19894 89
spec 1281 208 3384
* 1974 1974
= 7 19897
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 19055 19902
imp 19903 89
= 8 18550
imp 19905 89
all 19906
imp 19907 89
= 1243 1
imp 19908 19909
imp 19055 19910
spec 229 19058 3384
spec 19911 6 19912
= 1273 5
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
= 8 313
imp 19919 89
all 19920
imp 19921 89
imp 19918 19922
spec 1162 6 3384
spec 19923 19058 19924
mp 19827 19925 3384
mp 19887 19913 19926
mp 1265 3384 3384
intro 19928
intro 19929
mp 1267 3384 19930
intro 19931
dne 19932
mp 1265 19927 19933
spec 1256 208 3384
subst 19904 19058 6 19934 19935
mp 19895 19896 19936
intro 19937
mp 1283 3384 19938
intro 19939
spec 1281 1 3384
= 25 183
imp 19942 89
all 19943
imp 19944 89
imp 136 18566
imp 1366 19946
= 18783 17
imp 19948 89
all 19949
imp 19950 89
imp 123 18827
imp 19951 19952
all 19953
spec 140 18582 3384
spec 19954 5 19955
spec 19947 6 19956
mp 1261 19957 19397
spec 117 5 3384
mp 19945 19958 19959
mp 19822 3384 19960
mp 19826 19961 3384
intro 19962
mp 19829 19941 19963
intro 19964
mp 1283 3384 19965
intro 19966
mp 19827 19940 19967
intro 19968
dne 19969
intro 19970
gen 19971
gen 19972
mp 1286 19883 19973
intro 19974
spec 107 18582 3384
mp 1253 3384 19976
spec 1247 1 3384
mp 1247 19977 19978
intro 19979
gen 19980
mp 1257 19975 19981
intro 19982
s 18582
+ 1 1
+ 19984 19985
= 19986 19058
spec 1245 19985 3384
+ 5 5
+ 1241 19989
= 19990 1
+ 1 18582
+ 1 19992
+ 51 19993
= 1 1243
* 246 246
* 4499 4499
= 19997 1
+ 246 19992
+ 4499 1
+ 51 8
= 20000 20001
all 20002
spec 23 51 3384
spec 20003 1 20004
spec 20002 19992 20005
* 51 246
* 1 246
+ 20007 20008
* 51 4499
* 5 4499
+ 20010 20011
= 20012 1
+ 246 20008
+ 4499 20011
= 20015 20000
= 20011 1
+ 52 18582
+ 3066 369
+ 1 369
= 20019 20020
spec 53 1 3384
refl 20018
law 20023
subst 20021 52 1 20022 20024
* 5 246
+ 3066 59
= 20026 20027
spec 74 1 3384
spec 73 51 20029
spec 20028 1 20030
subst 20017 20018 19992 20025 20031
refl 20014
law 20033
subst 20016 20008 19992 20032 20034
+ 1 20011
= 20012 20036
= 20010 1
+ 1233 55
+ 1233 1952
= 20040 1
+ 51 55
+ 51 1952
= 20043 246
refl 20042
law 20045
subst 20044 55 1 6380 20046
+ 1 1952
= 20040 20048
refl 20039
law 20050
subst 20049 1233 51 6478 20051
subst 20041 20042 246 20047 20052
= 20007 20039
* 51 8
+ 1952 55
= 20055 20056
all 20057
spec 74 51 3384
spec 20058 51 20059
spec 20054 1 20060
subst 20038 20039 246 20053 20061
refl 20009
law 20063
subst 20037 20007 246 20062 20064
subst 20013 20014 19999 20035 20065
spec 19740 1 19741
spec 19739 246 20067
subst 19998 20009 19999 20066 20068
subst 19998 19999 19994 20006 20069
* 246 208
* 4499 6
= 20072 19737
refl 20071
law 20074
subst 20073 208 246 19458 20075
* 1 6
= 1243 20077
refl 19058
law 20079
subst 20078 208 246 19458 20080
subst 19909 20071 19996 20076 20081
subst 19909 19996 19994 20070 20082
subst 19995 19058 19994 20083 20080
+ 51 18582
+ 20085 19985
+ 51 369
+ 20087 19989
= 20088 1
+ 18582 19985
+ 51 20090
+ 369 19989
+ 51 20092
= 20093 246
= 20092 1
+ 18582 1
+ 1 20096
+ 369 5
+ 5 20098
= 20099 8
= 1249 20020
spec 15 18582 3384
spec 20101 1 20102
refl 20097
law 20104
subst 20100 20096 19992 20103 20105
+ 369 8
+ 5 1249
= 20107 20108
+ 1361 8
+ 5 1362
= 20110 20111
all 20112
spec 34 18582 3384
spec 20113 1 20114
spec 20109 1 20115
subst 20095 20097 19993 20106 20116
refl 20091
law 20118
subst 20094 20090 19993 20117 20119
+ 20087 1
+ 51 1249
= 20121 20122
spec 20003 18582 20004
spec 20123 19985 20124
subst 20089 20091 19994 20120 20125
+ 1 19989
= 19990 20127
= 1241 1
+ 18582 51
spec 20101 51 20102
+ 369 51
= 1 20132
= 20132 1
+ 18582 0
s 20135
+ 369 0
s 20137
= 20138 208
add0 18582
law 20140
refl 20136
law 20142
subst 20139 20135 18582 20141 20143
addS 18582 0
law 20145
subst 20134 20136 19984 20144 20146
refl 20130
law 20148
subst 20133 20130 19984 20147 20149
subst 20129 20130 20085 20131 20150
refl 19986
law 20152
subst 20128 19984 20085 20151 20153
subst 19991 20086 19994 20126 20154
subst 19991 19994 19058 20084 20155
mp 19987 19988 20156
intro 20157
gen 20158
mp 1248 19983 20159
intro 20160
+ 1227 0
= 20162 0
spec 1230 0 3384
= 20162 1
+ 0 0
add0 0
law 20167
= 20162 8404
mul0 0
law 20170
refl 20162
law 20172
subst 20169 1227 0 20171 20173
subst 20165 20166 0 20168 20174
mp 20163 20164 20175
intro 20176
mp 1232 3384 20177
= 13711 1233
spec 1235 0 3384
= 13711 1
= 1 1233
refl 1233
law 20183
subst 20182 1233 51 6478 20184
subst 20181 51 1233 20185 13715
mp 20179 20180 20186
intro 20187
mp 1237 20178 20188
intro 20189
mp 1240 20161 20190
intro 20191
imp 769 1212
imp 3434 20193
imp 1154 20194
spec 1216 5 3384
spec 20195 1 20196
mp 944 20197 3384
mp 1221 3409 3384
mp 3404 20199 3419
intro 20200
mp 1202 20198 20201
spec 18762 1 18763
mp 201 20203 3384
mp 202 20202 20204
intro 20205
intro 20206
intro 20207
gen 20208
gen 20209
mp 1226 20192 20210
intro 20211
mp 1202 14807 3384
mp 119 3384 20213
intro 20214
intro 20215
intro 20216
intro 20217
gen 20218
gen 20219
mp 1217 20212 20220
intro 20221
imp 1169 89
= 1 1175
imp 20224 89
= 1111 127
imp 20226 89
all 20227
imp 20228 89
imp 944 1115
imp 1185 20230
all 20231
spec 1158 845 3384
spec 20232 1 20233
spec 20231 17 20234
* 845 6
= 20236 1
spec 1113 6 3384
* 845 183
= 20239 1
s 1175
+ 1187 1
= 20242 5
imp 20243 89
all 20244
imp 20245 89
= 8 1187
imp 20247 89
all 20248
imp 20249 89
spec 228 20241 18170
spec 281 20241 15501
mp 1192 20252 3384
mp 20250 20251 20253
= 1175 1
imp 20255 89
+ 1165 1
= 20257 5
imp 20258 89
all 20259
imp 20260 89
* 845 127
+ 20262 51
+ 20263 1
= 20264 5
imp 20265 89
all 20266
imp 20267 89
= 1165 1
imp 20269 89
s 20263
+ 20271 1
= 20272 5
imp 20273 89
all 20274
imp 20275 89
imp 20270 20276
imp 20268 20277
spec 225 1175 3384
spec 20278 1 20279
spec 1161 1175 19035
mp 20223 20281 3384
mp 20261 20280 20282
= 1 1165
refl 1175
law 20285
subst 20284 1175 1 3384 20286
mp 20224 3384 20287
intro 20288
mp 20256 20283 20289
mp 20246 20254 20290
subst 1205 1 20241 20291 3715
+ 51 19989
+ 51 20293
= 1 1187
= 1187 1
+ 20293 51
+ 17 17
+ 51 20298
+ 20299 51
= 20300 1
+ 19989 51
+ 51 20302
+ 20298 51
+ 51 20304
= 20305 246
= 20304 1
+ 5 4499
+ 17 246
+ 51 25
= 20309 20310
+ 127 8
+ 5 128
= 20312 20313
all 20314
spec 34 5 3384
spec 20315 51 20316
spec 20311 5 20317
+ 5 4502
+ 17 3983
= 20320 25
refl 20319
law 20322
subst 20321 4502 4499 4505 20323
+ 20298 1
+ 17 25
= 20325 20326
= 174 20312
all 20328
spec 23 5 3384
spec 20329 5 20330
spec 20327 51 20331
subst 20307 20319 20308 20324 20332
subst 20307 20308 20293 20318 20333
refl 20303
law 20335
subst 20306 20302 20293 20334 20336
+ 20299 1
+ 51 20325
= 20338 20339
spec 20003 19989 20004
spec 20340 51 20341
subst 20301 20303 20294 20337 20342
s 20293
= 1 20300
+ 20293 0
s 20346
+ 20299 0
s 20348
= 20349 208
add0 20293
law 20351
refl 20347
law 20353
subst 20350 20346 20293 20352 20354
addS 20293 0
law 20356
subst 20301 20347 20344 20355 20357
refl 20297
law 20359
subst 20345 20297 20344 20358 20360
= 1187 208
= 1165 13751
= 1164 1
* 13706 5
* 13706 17
= 20366 1
+ 1952 1952
+ 4468 4468
= 20369 1
+ 5 1952
+ 17 4468
= 20372 25
refl 20371
law 20374
subst 20373 1952 5 4523 20375
+ 1 4468
= 20369 20377
refl 20368
law 20379
subst 20378 1952 5 4523 20380
subst 20370 20371 19989 20376 20381
* 13706 1
+ 55 55
= 20383 20384
spec 19740 51 19741
spec 20385 5 20386
subst 20367 20368 19989 20382 20387
= 1164 2552
refl 1174
law 20390
subst 20389 845 13706 13724 20391
subst 20364 20365 19989 20388 20392
subst 20363 1174 19989 20393 20286
subst 20269 20302 20293 20334 20394
refl 20241
law 20396
subst 20362 1175 20293 20395 20397
subst 20296 20344 20297 20361 20398
subst 20296 20297 20294 20343 20399
subst 20295 20241 20294 20400 20397
* 13706 4499
* 13706 3937
= 20403 1
+ 4499 4499
+ 3937 3937
= 20406 1
+ 51 20308
+ 17 3937
+ 51 20409
= 20410 246
refl 20408
law 20412
subst 20411 20308 20293 20318 20413
+ 3937 1
= 20415 20310
spec 20003 5 20004
spec 20416 4499 20417
subst 20407 20408 20294 20414 20418
+ 20010 20010
* 51 3937
+ 20421 20421
= 20422 1
+ 4499 20010
+ 3937 20421
= 20425 20415
= 20421 1
+ 1233 4468
= 20428 1
+ 51 4468
= 20430 246
refl 20043
law 20432
subst 20431 1952 5 4523 20433
= 20428 20377
refl 20040
law 20436
subst 20435 1233 51 6478 20437
subst 20429 20043 4499 20434 20438
spec 20054 5 20060
subst 20427 20040 4499 20439 20440
refl 20424
law 20442
subst 20426 20010 4499 20441 20443
+ 1 20421
= 20422 20445
refl 20420
law 20447
subst 20446 20010 4499 20441 20448
subst 20423 20424 20405 20444 20449
spec 20385 4499 20386
subst 20404 20420 20405 20450 20451
subst 20404 20405 20294 20419 20452
* 13706 6
* 13706 183
= 20455 20383
refl 20454
law 20457
subst 20456 6 4499 4530 20458
* 1 183
= 20239 20460
refl 20236
law 20462
subst 20461 845 13706 13724 20463
subst 20240 20454 20402 20459 20464
subst 20240 20402 20294 20453 20465
subst 20240 20294 20241 20401 20466
subst 20240 20241 1 20292 20467
mp 20237 20238 20468
intro 20469
mp 1115 20235 20470
mp 446 20471 3384
mp 20229 3384 20472
intro 20473
mp 1170 3384 20474
intro 20475
subst 1205 1 1175 3384 3715
subst 18249 1175 1 20477 3384
mp 1170 3384 20478
intro 20479
mp 20225 20476 20480
intro 20481
dne 20482
mp 1170 3384 20483
intro 20484
= 7 20263
imp 20486 89
all 20487
imp 20488 89
imp 20489 18249
imp 1120 20490
spec 20491 1 3384
mp 1120 20492 3384
mp 1169 20493 3384
mp 1170 3384 20494
intro 20495
mp 20223 20485 20496
intro 20497
dne 20498
intro 20499
intro 20500
gen 20501
intro 20502
intro 20503
intro 20504
gen 20505
gen 20506
mp 1200 20222 20507
intro 20508
spec 589 1 3384
spec 588 5 20510
mp 3147 20511 3384
mp 201 3384 20512
intro 20513
dne 20514
intro 20515
gen 20516
gen 20517
mp 1163 20509 20518
intro 20519
= 5957 17
spec 7981 59 3384
* 394 69
= 20523 1
* 4534 5
= 20525 1
= 20525 64
refl 5956
law 20528
subst 20527 761 127 3384 20529
subst 20526 268 17 3384 20530
= 1 20525
spec 9096 1 9102
subst 20532 5956 5957 20533 20529
subst 20524 5956 17 20531 20534
mp 20521 20522 20535
intro 20536
mp 7983 3384 20537
intro 20538
gen 20539
mp 271 3384 20540
intro 20541
dne 20542
mp 8638 3384 20543
intro 20544
gen 20545
mp 271 3384 20546
intro 20547
dne 20548
intro 20549
intro 20550
gen 20551
gen 20552
gen 20553
mp 1159 20520 20554
intro 20555
spec 107 845 3384
mp 1135 3384 20557
mp 1115 3384 3384
spec 196 1 3384
= 184 845
imp 20561 89
all 20562
imp 20563 89
imp 1120 201
imp 20564 20565
spec 14662 845 14663
spec 20566 1 20567
mp 1139 20568 3384
mp 1120 20569 3384
mp 195 20560 20570
intro 20571
dne 20572
intro 20573
intro 20574
gen 20575
mp 1142 20559 20576
intro 20577
mp 1145 20558 20578
intro 20579
intro 20580
gen 20581
mp 1150 20556 20582
intro 20583
= 8 845
imp 20585 89
all 20586
imp 20587 89
spec 228 845 18170
spec 281 845 15501
mp 1125 20590 3384
mp 20588 20589 20591
mp 1120 20592 3384
subst 1205 1 845 20593 3715
subst 1170 845 1 20594 3384
intro 20595
intro 20596
gen 20597
intro 20598
gen 20599
mp 1131 20584 20600
intro 20601
imp 729 446
imp 1097 20603
all 20604
all 20605
imp 729 20606
all 20607
imp 294 20608
all 20609
imp 558 446
imp 541 20611
all 20612
all 20613
imp 1068 20614
spec 20609 5 3384
mp 4574 20616 4647
spec 20615 1 20617
mp 1041 20618 3384
intro 20619
= 7 12903
imp 20621 89
all 20622
imp 20623 89
+ 12908 5
= 720 20625
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
imp 20624 20630
imp 20631 89
= 184 591
imp 20633 89
all 20634
imp 20635 89
imp 20636 20603
all 20637
all 20638
imp 20632 20639
all 20640
imp 453 20641
imp 20609 20642
all 20643
= 7 848
imp 20645 89
all 20646
imp 20647 89
+ 853 5
= 549 20649
imp 20650 89
all 20651
imp 20652 89
imp 20653 89
imp 20648 20654
imp 20655 89
imp 1970 20611
all 20657
all 20658
imp 20656 20659
all 20660
imp 13779 20661
ind 20609
intro 13797
gen 20664
intro 20665
mp 20662 20663 20666
* 593 903
s 20668
= 7 20669
imp 20670 89
all 20671
imp 20672 89
* 1 20669
+ 20674 5
= 949 20675
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
imp 20673 20680
imp 20681 89
imp 20682 89
all 20683
imp 13000 89
all 20685
imp 20686 89
= 4258 348
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
imp 337 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
all 20697
spec 365 896 3384
spec 20698 720 20699
spec 20687 127 20700
* 2078 896
s 20702
= 7 20703
imp 20704 89
all 20705
imp 20706 89
* 1 20703
+ 20708 5
= 903 20709
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 20707 20714
imp 20715 89
imp 20716 89
all 20717
spec 14135 142 14148
= 127 394
imp 20720 89
* 4667 949
s 20722
= 4699 20723
imp 20724 89
all 20725
imp 20726 89
* 1 20723
+ 20728 394
= 956 20729
imp 20730 89
all 20731
imp 20732 89
imp 20733 89
imp 20727 20734
imp 20735 89
= 1071 20723
imp 20737 89
all 20738
imp 20739 89
+ 20728 1069
= 956 20741
imp 20742 89
all 20743
imp 20744 89
imp 20745 89
imp 20740 20746
imp 20747 89
* 4715 956
s 20749
= 14381 20750
imp 20751 89
all 20752
imp 20753 89
* 1 20750
+ 20755 929
= 4258 20756
imp 20757 89
all 20758
imp 20759 89
imp 20760 89
imp 20754 20761
imp 20762 89
= 7 20750
imp 20764 89
all 20765
imp 20766 89
+ 20755 5
= 4258 20768
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 20767 20773
imp 20774 89
imp 20775 14406
imp 20763 20776
* 4763 4258
s 20778
= 184 20779
imp 20780 89
all 20781
imp 20782 89
* 1 20779
+ 20784 17
= 4331 20785
imp 20786 89
all 20787
imp 20788 89
imp 20789 89
imp 20783 20790
imp 20791 89
= 7 20779
imp 20793 89
all 20794
imp 20795 89
+ 20784 5
= 4331 20797
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 20796 20802
imp 20803 89
imp 20804 119
imp 20792 20805
all 20806
* 313 4331
s 20808
= 184 20809
imp 20810 89
all 20811
imp 20812 89
* 1 20809
+ 20814 17
= 9492 20815
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20813 20820
imp 20821 89
= 7 20809
imp 20823 89
all 20824
imp 20825 89
+ 20814 5
= 9492 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 20826 20832
imp 20833 89
imp 20834 119
imp 20822 20835
all 20836
all 20837
v n16
= 20839 492
imp 20840 89
all 20841
imp 20842 89
imp 20843 89
imp 490 20844
imp 20845 89
= 20839 647
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
imp 646 20851
imp 20852 89
imp 20853 119
imp 20846 20854
all 20855
all 20856
all 20857
spec 660 949 3384
spec 20858 903 20859
spec 20838 593 20860
spec 20807 64 20861
spec 20777 142 20862
* 2078 949
s 20864
= 184 20865
imp 20866 89
all 20867
imp 20868 89
* 1 20865
+ 20870 17
= 956 20871
imp 20872 89
all 20873
imp 20874 89
imp 20875 89
imp 20869 20876
imp 20877 89
= 4800 896
imp 20879 89
all 20880
imp 20881 89
* 2470 956
s 20883
= 695 20884
imp 20885 89
all 20886
imp 20887 89
* 1 20884
+ 20889 127
= 4258 20890
imp 20891 89
all 20892
imp 20893 89
imp 20894 89
imp 20888 20895
imp 20896 89
* 2470 903
s 20898
= 7 20899
imp 20900 89
all 20901
imp 20902 89
* 1 20899
+ 20904 5
= 949 20905
imp 20906 89
all 20907
imp 20908 89
imp 20909 89
imp 20903 20910
imp 20911 89
= 13675 20750
imp 20913 89
all 20914
imp 20915 89
+ 20755 7872
= 4258 20917
imp 20918 89
all 20919
imp 20920 89
imp 20921 89
imp 20916 20922
imp 20923 89
imp 20912 20924
imp 20897 20925
imp 20882 20926
= 6009 903
imp 20928 89
all 20929
imp 20930 89
* 3861 4258
s 20932
= 184 20933
imp 20934 89
all 20935
imp 20936 89
* 1 20933
+ 20938 17
= 4331 20939
imp 20940 89
all 20941
imp 20942 89
imp 20943 89
imp 20937 20944
imp 20945 89
* 3861 949
s 20947
= 7 20948
imp 20949 89
all 20950
imp 20951 89
* 1 20948
+ 20953 5
= 956 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 20952 20959
imp 20960 89
= 1071 20779
imp 20962 89
all 20963
imp 20964 89
+ 20784 1069
= 4331 20966
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 20965 20971
imp 20972 89
imp 20961 20973
imp 20946 20974
imp 20931 20975
all 20976
= 695 949
imp 20978 89
all 20979
imp 20980 89
* 313 956
s 20982
= 7 20983
imp 20984 89
all 20985
imp 20986 89
* 1 20983
+ 20988 5
= 4258 20989
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
imp 20987 20994
imp 20995 89
* 1072 4331
s 20997
= 1071 20998
imp 20999 89
all 21000
imp 21001 89
* 1 20998
+ 21003 1069
= 9492 21004
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 21002 21009
imp 21010 89
imp 20996 21011
imp 20822 21012
imp 20981 21013
all 21014
all 21015
spec 21016 394 3384
spec 20977 5 21017
spec 20927 1 21018
mp 10563 21019 3384
mp 20878 21020 3384
mp 20716 21021 3384
mp 20748 20863 21022
mp 20736 21023 3384
* 591 896
s 21025
= 695 21026
imp 21027 89
all 21028
imp 21029 89
* 1 21026
+ 21031 127
= 903 21032
imp 21033 89
all 21034
imp 21035 89
imp 21036 89
imp 21030 21037
imp 21038 89
imp 20682 446
imp 10526 21040
imp 13000 527
imp 2368 21042
all 21043
= 7 20884
imp 21045 89
all 21046
imp 21047 89
+ 20889 5
= 4258 21049
imp 21050 89
all 21051
imp 21052 89
imp 21053 89
imp 21048 21054
imp 21055 89
imp 13039 446
imp 2466 21057
all 21058
all 21059
imp 21056 21060
= 2669 720
imp 21062 89
all 21063
imp 21064 89
= 2669 2078
imp 21066 89
all 21067
imp 21068 89
= 4800 5
imp 21070 89
all 21071
imp 21072 89
imp 21073 9567
imp 12094 21074
= 9599 17
imp 21076 89
all 21077
imp 21078 89
imp 123 12102
imp 21079 21080
all 21081
spec 140 394 3384
spec 21082 593 21083
spec 21075 549 21084
spec 117 394 3384
mp 21069 21085 21086
mp 10563 21087 3384
mp 21065 3384 21088
spec 21061 5 21089
mp 20878 21090 3384
spec 21044 127 21091
spec 21041 17 21092
= 143 542
imp 21094 89
all 21095
imp 21096 89
imp 9318 89
imp 21098 14291
imp 9317 21099
spec 225 127 3384
spec 21100 394 21101
= 592 2078
imp 21103 89
all 21104
imp 21105 89
= 4699 6
imp 21107 89
all 21108
imp 21109 89
imp 21110 9317
spec 282 127 3384
spec 21111 394 21112
mp 21106 21113 3384
mp 21097 21102 21114
mp 20721 21115 3384
mp 10522 21093 21116
mp 21039 21117 3384
mp 272 14844 21118
subst 2602 59 64 6978 21119
subst 2602 64 142 21024 21120
mp 1769 3384 21121
intro 21122
= 695 20703
imp 21124 89
all 21125
imp 21126 89
+ 20708 127
= 903 21128
imp 21129 89
all 21130
imp 21131 89
imp 21132 89
imp 21127 21133
imp 21134 89
= 592 20899
imp 21136 89
all 21137
imp 21138 89
+ 20904 142
= 949 21140
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
imp 21139 21145
imp 21146 89
imp 20912 12384
imp 21147 21148
= 184 20948
imp 21150 89
all 21151
imp 21152 89
+ 20953 17
= 956 21154
imp 21155 89
all 21156
imp 21157 89
imp 21158 89
imp 21153 21159
imp 21160 89
imp 20961 119
imp 21161 21162
all 21163
= 184 20983
imp 21165 89
all 21166
imp 21167 89
+ 20988 17
= 4258 21169
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 21168 21174
imp 21175 89
imp 20996 119
imp 21176 21177
all 21178
all 21179
= 4331 492
imp 21181 89
all 21182
imp 21183 89
imp 21184 89
imp 490 21185
imp 21186 89
= 4331 647
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
imp 646 21192
imp 21193 89
imp 21194 119
imp 21187 21195
all 21196
all 21197
all 21198
spec 660 896 3384
spec 21199 720 21200
spec 21180 394 21201
spec 21164 17 21202
spec 21149 1 21203
= 592 14254
imp 21205 89
all 21206
imp 21207 89
+ 14259 142
= 949 21209
imp 21210 89
all 21211
imp 21212 89
imp 21213 89
imp 21208 21214
imp 21215 89
subst 21216 127 394 3384 3384
mp 21135 21204 21217
mp 20716 21218 3384
subst 1501 17 1 21219 3453
= 64 64
= 59 1069
imp 21222 89
spec 21223 5 3384
mp 21221 21224 14638
intro 21225
subst 944 64 142 21024 21226
subst 1777 1 17 21220 21227
mp 1769 3384 21228
intro 21229
mp 20721 21123 21230
intro 21231
dne 21232
mp 1769 3384 21233
intro 21234
gen 21235
mp 20718 20719 21236
intro 21237
dne 21238
mp 2844 3384 21239
intro 21240
gen 21241
mp 20684 20701 21242
intro 21243
dne 21244
intro 21245
intro 21246
gen 21247
gen 21248
intro 21249
gen 21250
intro 21251
intro 21252
gen 21253
mp 20644 20667 21254
mp 20610 20620 21255
intro 21256
intro 21257
intro 21258
gen 21259
gen 21260
gen 21261
gen 21262
gen 21263
gen 21264
mp 1110 20602 21265
intro 21266
imp 927 119
imp 912 21268
all 21269
all 21270
imp 393 21271
all 21272
= 695 13873
imp 21274 89
all 21275
imp 21276 89
+ 13878 127
= 720 21278
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
imp 21277 21283
imp 21284 89
* 591 394
s 21286
= 7 21287
imp 21288 89
all 21289
imp 21290 89
* 1 21287
+ 21292 5
= 542 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 21291 21298
imp 21299 89
imp 21300 768
imp 21285 21301
* 593 720
s 21303
= 184 21304
imp 21305 89
all 21306
imp 21307 89
* 1 21304
+ 21309 17
= 896 21310
imp 21311 89
all 21312
imp 21313 89
imp 21314 89
imp 21308 21315
imp 21316 89
* 593 542
s 21318
= 7 21319
imp 21320 89
all 21321
imp 21322 89
* 1 21319
+ 21324 5
= 549 21325
imp 21326 89
all 21327
imp 21328 89
imp 21329 89
imp 21323 21330
imp 21331 89
imp 21332 119
imp 21317 21333
all 21334
spec 21272 17 3384
mp 13913 21336 13915
spec 21335 5 21337
spec 21302 1 21338
mp 891 21339 3384
mp 654 21340 3384
intro 21341
= 184 1888
imp 21343 89
all 21344
imp 21345 89
+ 1893 17
= 903 21347
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
imp 21346 21352
imp 21353 89
* 1072 549
s 21355
= 7 21356
imp 21357 89
all 21358
imp 21359 89
* 1 21356
+ 21361 5
= 720 21362
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 21360 21367
imp 21368 89
imp 21369 119
imp 21354 21370
all 21371
all 21372
imp 786 21373
imp 21272 21374
all 21375
imp 20656 119
imp 14008 21377
all 21378
all 21379
imp 13950 21380
ind 21272
= 184 13952
imp 21383 89
all 21384
imp 21385 89
+ 13957 17
= 720 21387
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
imp 21386 21392
imp 21393 89
imp 13965 119
imp 21394 21395
all 14022
imp 14130 119
imp 912 21398
all 21399
all 21400
= 949 492
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 490 21406
imp 21407 89
= 949 647
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 646 21413
imp 21414 89
imp 21415 119
imp 21408 21416
all 21417
all 21418
all 21419
spec 660 542 3384
spec 21420 394 21421
spec 21401 0 21422
spec 21397 1 21423
spec 21396 51 21424
mp 20656 21425 3384
mp 861 21426 3384
subst 1205 1 51 21427 3715
= 846 13995
imp 21429 89
all 21430
imp 21431 89
+ 14000 51
= 896 21433
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
imp 21432 21438
imp 21439 89
= 695 14024
imp 21441 89
all 21442
imp 21443 89
+ 14029 127
= 903 21445
imp 21446 89
all 21447
imp 21448 89
imp 21449 89
imp 21444 21450
imp 21451 89
imp 14049 768
imp 21452 21453
* 51 903
s 21455
= 184 21456
imp 21457 89
all 21458
imp 21459 89
* 1 21456
+ 21461 17
= 949 21462
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
imp 21460 21467
imp 21468 89
= 7 21456
imp 21470 89
all 21471
imp 21472 89
+ 21461 5
= 949 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21473 21479
imp 21480 89
imp 21481 119
imp 21469 21482
all 21483
= 184 14595
imp 21485 89
all 21486
imp 21487 89
+ 14600 17
= 956 21489
imp 21490 89
all 21491
imp 21492 89
imp 21493 89
imp 21488 21494
imp 21495 89
imp 14608 119
imp 21496 21497
all 21498
all 21499
= 4258 492
imp 21501 89
all 21502
imp 21503 89
imp 21504 89
imp 490 21505
imp 21506 89
= 4258 647
imp 21508 89
all 21509
imp 21510 89
imp 21511 89
imp 646 21512
imp 21513 89
imp 21514 119
imp 21507 21515
all 21516
all 21517
all 21518
spec 660 720 3384
spec 21519 549 21520
spec 21500 0 21521
spec 21484 5 21522
spec 21454 51 21523
mp 14008 21524 3384
mp 21440 21525 3384
subst 768 51 1 21428 21526
intro 21527
intro 21528
gen 21529
gen 21530
intro 21531
mp 21381 21382 21532
= 7 14224
imp 21534 89
all 21535
imp 21536 89
+ 14229 5
= 949 21538
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
imp 21537 21543
imp 21544 89
imp 21545 89
all 21546
spec 20687 17 20700
imp 14524 89
all 21549
spec 14135 127 14148
* 4715 4258
s 21552
= 947 21553
imp 21554 89
all 21555
imp 21556 89
* 1 21553
+ 21558 945
= 4331 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 21557 21564
imp 21565 89
* 4715 949
s 21567
= 7 21568
imp 21569 89
all 21570
imp 21571 89
* 1 21568
+ 21573 5
= 956 21574
imp 21575 89
all 21576
imp 21577 89
imp 21578 89
imp 21572 21579
imp 21580 89
imp 21581 89
imp 21566 21582
imp 21583 89
imp 21584 89
imp 944 21585
imp 21586 89
imp 21587 89
imp 941 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
all 21594
= 184 14239
imp 21596 89
all 21597
imp 21598 89
+ 14244 17
= 956 21600
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 21599 21605
imp 21606 89
= 695 14545
imp 21608 89
all 21609
imp 21610 89
+ 14550 127
= 4258 21612
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
imp 21611 21617
imp 21618 89
s 1787
+ 21620 1
* 4763 4331
s 21622
= 21621 21623
imp 21624 89
all 21625
imp 21626 89
* 1 21623
+ 21628 1787
= 9492 21629
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
imp 21627 21634
imp 21635 89
* 4763 956
s 21637
= 7 21638
imp 21639 89
all 21640
imp 21641 89
* 1 21638
+ 21643 5
= 4258 21644
imp 21645 89
all 21646
imp 21647 89
imp 21648 89
imp 21642 21649
imp 21650 89
imp 21651 89
imp 21636 21652
imp 21653 89
imp 21654 89
imp 944 21655
imp 21656 89
imp 21657 89
imp 941 21658
imp 21659 89
imp 21660 89
all 21661
imp 21662 89
imp 21663 89
all 21664
imp 21665 89
imp 14573 21666
imp 21619 21667
imp 14543 21668
= 4800 903
imp 21670 89
all 21671
imp 21672 89
* 2470 4258
s 21674
= 184 21675
imp 21676 89
all 21677
imp 21678 89
* 1 21675
+ 21680 17
= 4331 21681
imp 21682 89
all 21683
imp 21684 89
imp 21685 89
imp 21679 21686
imp 21687 89
* 2470 949
s 21689
= 7 21690
imp 21691 89
all 21692
imp 21693 89
* 1 21690
+ 21695 5
= 956 21696
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
imp 21694 21701
imp 21702 89
* 4813 9492
s 21704
= 947 21705
imp 21706 89
all 21707
imp 21708 89
* 1 21705
+ 21710 945
= 20839 21711
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 21709 21716
imp 21717 89
* 4813 4258
s 21719
= 7 21720
imp 21721 89
all 21722
imp 21723 89
* 1 21720
+ 21725 5
= 4331 21726
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
imp 21724 21731
imp 21732 89
imp 21733 89
imp 21718 21734
imp 21735 89
imp 21736 89
imp 944 21737
imp 21738 89
imp 21739 89
imp 941 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21703 21748
imp 21688 21749
imp 21673 21750
all 21751
* 948 20839
s 21753
= 947 21754
imp 21755 89
all 21756
imp 21757 89
v n17
* 1 21754
+ 21760 945
= 21759 21761
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
imp 21758 21766
imp 21767 89
* 948 4331
s 21769
= 7 21770
imp 21771 89
all 21772
imp 21773 89
* 1 21770
+ 21775 5
= 9492 21776
imp 21777 89
all 21778
imp 21779 89
imp 21780 89
imp 21774 21781
imp 21782 89
imp 21783 89
imp 21768 21784
imp 21785 89
imp 21786 89
imp 944 21787
imp 21788 89
imp 21789 89
imp 941 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
imp 20996 21798
imp 20822 21799
imp 20981 21800
all 21801
all 21802
spec 21803 142 3384
spec 21752 5 21804
spec 21669 1 21805
mp 14497 21806 3384
mp 21607 21807 3384
mp 14524 21808 3384
= 142 127
= 394 142
= 945 1
= 929 1
= 4699 21568
imp 21814 89
all 21815
imp 21816 89
+ 21573 394
= 956 21818
imp 21819 89
all 21820
imp 21821 89
imp 21822 89
imp 21817 21823
imp 21824 89
= 184 21638
imp 21826 89
all 21827
imp 21828 89
+ 21643 17
= 4258 21830
imp 21831 89
all 21832
imp 21833 89
imp 21834 89
imp 21829 21835
imp 21836 89
imp 21651 119
imp 21837 21838
= 184 21720
imp 21840 89
all 21841
imp 21842 89
+ 21725 17
= 4331 21844
imp 21845 89
all 21846
imp 21847 89
imp 21848 89
imp 21843 21849
imp 21850 89
imp 21733 119
imp 21851 21852
all 21853
spec 20838 2078 20860
spec 21854 1 21855
spec 21839 142 21856
mp 21581 21857 3384
mp 21825 21858 3384
= 762 17
imp 21860 89
imp 760 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 389 21866
imp 21867 89
imp 16287 21868
imp 21869 89
imp 21870 1151
imp 8638 21871
all 21872
spec 843 5 3384
spec 21873 1 21874
spec 841 17 21875
mp 944 21876 3384
mp 941 21877 3384
subst 21813 1 142 21859 21878
= 70 929
= 695 21690
imp 21881 89
all 21882
imp 21883 89
+ 21695 127
= 956 21885
imp 21886 89
all 21887
imp 21888 89
imp 21889 89
imp 21884 21890
imp 21891 89
= 592 21675
imp 21893 89
all 21894
imp 21895 89
+ 21680 142
= 4331 21897
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
imp 21896 21902
imp 21903 89
* 3861 4331
s 21905
= 4699 21906
imp 21907 89
all 21908
imp 21909 89
* 1 21906
+ 21911 394
= 9492 21912
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
imp 21910 21917
imp 21918 89
* 3861 956
s 21920
= 7 21921
imp 21922 89
all 21923
imp 21924 89
* 1 21921
+ 21926 5
= 4258 21927
imp 21928 89
all 21929
imp 21930 89
imp 21931 89
imp 21925 21932
imp 21933 89
imp 21934 9318
imp 21919 21935
* 4704 9492
s 21937
= 184 21938
imp 21939 89
all 21940
imp 21941 89
* 1 21938
+ 21943 17
= 20839 21944
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 21942 21949
imp 21950 89
* 4704 4258
s 21952
= 7 21953
imp 21954 89
all 21955
imp 21956 89
* 1 21953
+ 21958 5
= 4331 21959
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
imp 21957 21964
imp 21965 89
imp 21966 119
imp 21951 21967
all 21968
= 5052 903
imp 21970 89
all 21971
imp 21972 89
= 9599 3861
imp 21974 89
all 21975
imp 21976 89
= 6009 5
imp 21978 89
all 21979
imp 21980 89
imp 21981 12102
imp 21977 21982
= 9625 17
imp 21984 89
all 21985
imp 21986 89
= 9625 5
imp 21988 89
all 21989
imp 21990 89
imp 123 21991
imp 21987 21992
all 21993
spec 140 542 3384
spec 21994 2078 21995
spec 21983 896 21996
mp 12094 21997 12108
mp 21673 21998 3384
mp 21973 3384 21999
spec 21969 127 22000
spec 21936 17 22001
mp 21904 22002 3384
mp 21892 22003 3384
subst 3506 127 17 22004 6945
subst 21880 17 127 22005 10450
subst 21812 1069 142 21879 22006
= 4018 21553
imp 22008 89
all 22009
imp 22010 89
+ 21558 542
= 4331 22012
imp 22013 89
all 22014
imp 22015 89
imp 22016 89
imp 22011 22017
imp 22018 89
= 4800 21623
imp 22020 89
all 22021
imp 22022 89
+ 21628 549
= 9492 22024
imp 22025 89
all 22026
imp 22027 89
imp 22028 89
imp 22023 22029
imp 22030 89
= 7 21623
imp 22032 89
all 22033
imp 22034 89
+ 21628 5
= 9492 22036
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
imp 22035 22041
imp 22042 89
imp 22043 5909
imp 22031 22044
= 184 21705
imp 22046 89
all 22047
imp 22048 89
+ 21710 17
= 20839 22050
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 22049 22055
imp 22056 89
= 7 21705
imp 22058 89
all 22059
imp 22060 89
+ 21710 5
= 20839 22062
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 22061 22067
imp 22068 89
imp 22069 119
imp 22057 22070
all 22071
* 313 20839
s 22073
= 184 22074
imp 22075 89
all 22076
imp 22077 89
* 1 22074
+ 22079 17
= 21759 22080
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
imp 22078 22085
imp 22086 89
= 7 22074
imp 22088 89
all 22089
imp 22090 89
+ 22079 5
= 21759 22092
imp 22093 89
all 22094
imp 22095 89
imp 22096 89
imp 22091 22097
imp 22098 89
imp 22099 119
imp 22087 22100
all 22101
all 22102
v n18
= 22104 492
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
imp 490 22109
imp 22110 89
= 22104 647
imp 22112 89
all 22113
imp 22114 89
imp 22115 89
imp 646 22116
imp 22117 89
imp 22118 119
imp 22111 22119
all 22120
all 22121
all 22122
spec 660 4258 3384
spec 22123 956 22124
spec 22103 2078 22125
spec 22072 394 22126
spec 22045 7872 22127
mp 22019 22128 3384
mp 21566 22129 3384
subst 5909 7872 142 22007 22130
intro 22131
mp 21581 3384 3384
intro 22133
intro 22134
mp 21583 3384 22135
intro 22136
dne 22137
mp 21581 22132 22138
intro 22139
mp 21566 3384 3384
intro 22141
intro 22142
mp 21583 3384 22143
intro 22144
dne 22145
mp 21566 22140 22146
intro 22147
mp 21584 3384 3384
intro 22149
intro 22150
mp 21586 3384 22151
intro 22152
dne 22153
mp 21584 22148 22154
intro 22155
mp 944 3384 3384
intro 22157
intro 22158
mp 21586 3384 22159
intro 22160
dne 22161
mp 944 22156 22162
intro 22163
mp 21587 3384 3384
intro 22165
intro 22166
mp 21589 3384 22167
intro 22168
dne 22169
mp 21587 22164 22170
intro 22171
mp 941 3384 3384
intro 22173
intro 22174
mp 21589 3384 22175
intro 22176
dne 22177
mp 941 22172 22178
intro 22179
mp 21590 22180 3384
mp 21811 3384 22181
intro 22182
gen 22183
mp 21592 3384 22184
intro 22185
dne 22186
mp 21810 3384 22187
intro 22188
gen 22189
mp 21595 21809 22190
intro 22191
dne 22192
mp 11849 3384 22193
intro 22194
gen 22195
mp 21550 21551 22196
intro 22197
dne 22198
mp 37 3384 22199
intro 22200
gen 22201
mp 21547 21548 22202
intro 22203
dne 22204
intro 22205
intro 22206
gen 22207
gen 22208
intro 22209
intro 22210
gen 22211
mp 21376 21533 22212
mp 21273 21342 22213
intro 22214
intro 22215
intro 22216
intro 22217
intro 22218
gen 22219
gen 22220
gen 22221
gen 22222
gen 22223
gen 22224
gen 22225
mp 1013 21267 22226
intro 22227
= 161 1
= 161 1620
= 762 127
imp 22231 89
imp 760 22232
imp 22233 89
imp 22234 89
all 22235
imp 22236 89
imp 389 22237
imp 22238 89
imp 16287 22239
imp 22240 89
= 162 127
imp 22242 89
imp 760 22243
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 389 22248
imp 22249 89
imp 15882 22250
imp 22251 89
imp 2675 780
= 19658 142
imp 22254 89
imp 8482 22255
imp 22256 89
imp 22257 89
all 22258
imp 22259 89
imp 3260 22260
imp 22261 89
imp 22253 22262
imp 22263 89
imp 8482 17728
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
imp 3260 22269
imp 22270 89
imp 8478 22271
imp 22272 89
imp 22273 768
imp 22264 22274
imp 8501 781
= 17739 394
imp 22277 89
imp 8506 22278
imp 22279 89
imp 22280 89
all 22281
imp 22282 89
imp 4698 22283
imp 22284 89
imp 22276 22285
imp 22286 89
= 8507 394
imp 22288 89
imp 8506 22289
imp 22290 89
imp 22291 89
all 22292
imp 22293 89
imp 4698 22294
imp 22295 89
imp 8502 22296
imp 22297 89
imp 22298 119
imp 22287 22299
all 22300
= 787 542
imp 22302 89
imp 786 22303
imp 22304 89
imp 22305 89
all 22306
imp 22307 89
imp 523 22308
imp 22309 89
imp 782 22310
imp 22311 89
= 800 542
imp 22313 89
imp 786 22314
imp 22315 89
imp 22316 89
all 22317
imp 22318 89
imp 523 22319
imp 22320 89
imp 799 22321
imp 22322 89
imp 22323 119
imp 22312 22324
all 22325
all 22326
spec 816 17 3384
spec 22327 127 22328
spec 22301 5 22329
spec 22275 1 22330
mp 22252 22331 3384
+ 268 0
= 22333 17
imp 22334 89
imp 389 22335
imp 22336 89
imp 8482 17760
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 3260 22342
imp 22343 89
imp 2737 22344
imp 22345 89
imp 22234 22346
imp 22266 22287
all 22348
imp 15828 22312
all 22350
all 22351
spec 826 17 3384
spec 22352 127 22353
spec 22349 1 22354
spec 22347 0 22355
= 0 127
imp 22357 89
= 2 142
imp 22359 89
all 22360
imp 22361 89
spec 6284 127 6285
spec 112 127 3384
mp 22362 22363 22364
subst 206 0 127 3384 6299
mp 1713 3384 22366
intro 22367
mp 22358 22365 22368
mp 389 3384 22369
+ 761 0
= 22371 1
subst 15205 268 2246 7892 11194
+ 2246 0
add0 2246
law 22375
= 22371 8404
refl 22333
law 22378
subst 22377 268 2246 7892 22379
subst 22372 22374 2246 22376 22380
subst 22372 2246 268 22373 22381
subst 22372 268 17 3384 22382
mp 22334 22370 22383
intro 22384
mp 22337 22356 22385
mp 22241 22332 22386
subst 22230 5 1 22387 17508
subst 22229 268 17 3384 22388
mp 15272 3384 22389
intro 22390
* 0 17
= 22392 1
= 2825 1
= 2825 64
subst 3506 127 0 3384 6945
subst 22395 0 127 22396 19288
subst 22394 268 17 3384 22397
subst 19286 48 0 19285 19288
subst 22393 0 48 22399 16054
subst 22393 48 17 22398 22400
= 161 2552
subst 22402 127 0 3384 17508
subst 22229 2825 17 22401 22403
mp 15272 3384 22404
intro 22405
mp 2560 22391 22406
intro 22407
dne 22408
mp 15272 3384 22409
intro 22410
gen 22411
mp 271 3384 22412
intro 22413
dne 22414
intro 22415
intro 22416
gen 22417
gen 22418
gen 22419
mp 844 22228 22420
intro 22421
mp 782 3384 18036
spec 792 1 3384
mp 822 22424 3384
intro 22425
intro 22426
mp 795 22423 22427
intro 22428
intro 22429
gen 22430
gen 22431
gen 22432
gen 22433
mp 827 22422 22434
intro 22435
mp 523 16081 15524
mp 15890 3384 3384
intro 22438
intro 22439
mp 15892 3384 22440
intro 22441
dne 22442
mp 389 22443 22369
imp 11849 202
= 19658 542
imp 22446 89
imp 8482 22447
imp 22448 89
imp 21810 769
imp 22450 89
imp 22449 22451
imp 16112 22452
spec 16136 17 16184
spec 22453 1 22454
mp 16107 22455 3384
mp 15886 22456 3384
mp 11849 3384 3384
intro 22458
intro 22459
mp 22445 22457 22460
intro 22461
dne 22462
intro 22463
mp 15883 3384 3384
intro 22465
intro 22466
mp 15885 3384 22467
intro 22468
dne 22469
mp 15883 22464 22470
intro 22471
mp 15885 3384 14684
intro 22473
dne 22474
mp 760 22472 22475
intro 22476
mp 15886 22477 3384
mp 11849 3384 22478
intro 22479
gen 22480
mp 15888 22444 22481
intro 22482
dne 22483
intro 22484
mp 788 22485 16242
intro 22486
mp 786 22487 16250
intro 22488
mp 791 22489 3384
mp 37 3384 22490
intro 22491
gen 22492
mp 793 22437 22493
intro 22494
dne 22495
mp 119 3384 22496
intro 22497
mp 799 3384 3384
intro 22499
intro 22500
mp 810 3384 22501
intro 22502
dne 22503
mp 780 22504 3384
subst 1205 1 0 22505 3715
mp 797 3384 10035
intro 22507
dne 22508
mp 780 22509 3384
subst 768 0 1 22506 22510
mp 119 3384 22511
intro 22512
mp 1760 22498 22513
intro 22514
dne 22515
intro 22516
intro 22517
gen 22518
gen 22519
gen 22520
gen 22521
mp 817 22436 22522
intro 22523
spec 367 142 3384
= 246 313
imp 22526 89
all 22527
imp 22528 89
= 246 591
imp 22530 89
all 22531
imp 22532 89
imp 4460 259
imp 22533 22534
spec 4635 183 4636
spec 22535 142 22536
spec 18023 17 18024
mp 13950 22538 15519
mp 22529 22537 22539
intro 16197
intro 22541
mp 755 3384 22542
intro 22543
dne 22544
mp 750 22540 22545
mp 3260 22525 22546
= 142 17
imp 767 89
imp 22548 22549
imp 22550 89
= 592 6
imp 22552 89
all 22553
imp 22554 89
* 208 142
+ 22556 127
= 22557 542
imp 22558 89
imp 22555 22559
imp 22560 89
* 208 17
+ 22562 5
= 22563 542
imp 22564 89
imp 188 22565
imp 22566 89
imp 5440 10444
imp 5620 22568
spec 229 142 3384
spec 22569 17 22570
* 6 127
+ 22572 17
= 22573 549
+ 58 142
= 22575 549
imp 22576 393
imp 22574 22577
imp 18699 22578
= 592 313
imp 22580 89
all 22581
imp 22582 89
* 183 5
+ 22584 127
= 22585 720
+ 18070 394
= 22587 720
imp 22588 219
imp 22586 22589
imp 22583 22590
all 22591
= 4699 591
imp 22593 89
all 22594
imp 22595 89
+ 3085 142
= 22597 896
= 617 896
imp 22599 219
imp 22598 22600
imp 22596 22601
all 22602
all 22603
= 599 903
= 602 903
imp 22606 219
imp 22605 22607
imp 597 22608
all 22609
all 22610
all 22611
= 599 949
= 602 949
imp 22614 219
imp 22613 22615
imp 597 22616
all 22617
all 22618
all 22619
all 22620
spec 611 542 3384
spec 22621 1 22622
spec 22612 5 22623
spec 22604 127 22624
spec 22592 17 22625
spec 22579 142 22626
mp 188 22627 3384
mp 22564 22628 3384
mp 22558 22629 3384
mp 9369 22571 22630
= 4699 183
imp 22632 89
all 22633
imp 22634 89
+ 1912 142
= 22636 549
+ 58 17
= 22638 549
imp 22639 5440
imp 22637 22640
imp 22635 22641
= 4018 313
imp 22643 89
all 22644
imp 22645 89
+ 22584 394
= 22647 720
+ 18070 127
= 22649 720
imp 22650 219
imp 22648 22651
imp 22646 22652
all 22653
= 4800 591
imp 22655 89
all 22656
imp 22657 89
+ 3085 542
= 22659 896
imp 22660 22600
imp 22658 22661
all 22662
all 22663
spec 22612 127 22623
spec 22664 5 22665
spec 22654 142 22666
spec 22642 17 22667
mp 22555 22668 3384
mp 22558 22669 3384
mp 22564 22670 3384
mp 9722 22631 22671
mp 22548 3384 22672
+ 22556 5
= 22557 22674
= 16789 42
imp 22676 22548
= 3943 13
imp 22678 16130
all 22679
spec 46 127 3384
spec 22680 5 22681
spec 22677 22556 22682
= 22636 1
= 22573 22638
refl 142
law 22686
subst 5533 142 17 22672 22687
refl 22563
law 22689
subst 22685 17 142 22688 22690
= 1 22573
subst 22692 22563 542 3384 22690
subst 13199 22563 22674 22691 22693
subst 22684 542 22674 22694 3384
mp 22675 22683 22695
mp 767 22673 22696
intro 22697
intro 22698
mp 22564 3384 3384
intro 22700
intro 22701
mp 22566 3384 22702
intro 22703
dne 22704
mp 22564 22699 22705
intro 22706
mp 188 3384 3384
intro 22708
intro 22709
mp 22566 3384 22710
intro 22711
dne 22712
mp 188 22707 22713
intro 22714
+ 2246 17
= 22716 549
imp 22717 89
imp 4450 22718
imp 22719 89
subst 22720 394 208 3384 3384
mp 22567 22715 22721
intro 22722
mp 22558 3384 3384
intro 22724
intro 22725
mp 22560 3384 22726
intro 22727
dne 22728
mp 22558 22723 22729
intro 22730
mp 22555 3384 3384
intro 22732
intro 22733
mp 22560 3384 22734
intro 22735
dne 22736
mp 22555 22731 22737
intro 22738
+ 3810 142
= 22740 549
imp 22741 89
imp 14291 22742
imp 22743 89
subst 22744 394 208 3384 3384
mp 22561 22739 22745
mp 22551 3384 22746
intro 22747
gen 22748
mp 8828 22547 22749
intro 22750
dne 22751
intro 22752
intro 22753
gen 22754
gen 22755
gen 22756
gen 22757
gen 22758
gen 22759
mp 779 22524 22760
intro 22761
imp 393 298
imp 259 22763
all 22764
+ 394 17
+ 22766 1
= 22767 5
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
imp 22765 22772
imp 22773 89
imp 22774 89
imp 259 22775
imp 22776 89
imp 22777 89
all 22778
+ 542 127
+ 22780 1
= 22781 5
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
imp 301 22786
imp 22787 89
imp 22788 89
imp 259 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
spec 311 128 3384
spec 22794 5 22795
imp 2021 355
imp 2199 22797
all 22798
all 22799
imp 22800 89
imp 2269 22801
imp 22802 89
imp 22803 89
all 22804
imp 22805 89
imp 22806 89
all 22807
imp 22808 89
imp 729 680
imp 713 22810
all 22811
all 22812
imp 22813 89
all 22814
imp 5408 298
imp 259 22816
all 22817
imp 2021 680
imp 2199 22819
all 22820
all 22821
imp 22822 89
all 22823
imp 22824 89
imp 5620 22825
imp 22818 22826
imp 259 22827
imp 12953 680
imp 541 22829
all 22830
all 22831
imp 22832 89
all 22833
imp 22834 89
imp 9567 22835
imp 301 22836
imp 259 22837
all 22838
= 949 551
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
imp 548 22844
imp 22845 89
imp 22846 680
imp 541 22847
all 22848
all 22849
imp 22850 89
all 22851
imp 22852 89
imp 12102 22853
imp 301 22854
imp 259 22855
all 22856
all 22857
spec 693 142 3384
spec 22858 127 22859
spec 22839 17 22860
spec 22828 1 22861
mp 259 22862 3384
mp 22765 22863 3384
= 2518 22766
imp 22865 89
all 22866
imp 22867 89
= 2669 22780
imp 22869 89
all 22870
imp 22871 89
imp 22785 5620
imp 22872 22873
imp 123 9567
imp 9476 22875
all 22876
spec 140 142 3384
spec 22877 11591 22878
spec 22874 1 22879
= 11591 11591
spec 22866 5 3384
refl 11591
law 22883
mp 22881 22882 22884
intro 22885
mp 22868 22880 22886
mp 22771 22887 3384
mp 9317 22864 22888
= 4699 2373
imp 22890 89
all 22891
imp 22892 89
+ 2378 394
= 17 22894
imp 22895 89
all 22896
imp 22897 89
imp 22898 89
imp 22893 22899
imp 22900 89
imp 12953 355
imp 2368 22902
all 22903
all 22904
imp 22905 89
imp 22901 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
s 19511
= 592 22915
imp 22916 89
all 22917
imp 22918 89
* 1 22915
+ 22920 142
= 5 22921
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
imp 22919 22926
imp 22927 89
= 142 1034
imp 22929 89
all 22930
imp 22931 89
imp 22932 89
imp 1032 22933
imp 22934 89
= 127 1034
imp 22936 89
all 22937
imp 22938 89
imp 22939 89
imp 1032 22940
imp 22941 89
imp 22935 22942
imp 2199 22943
all 22944
all 22945
imp 22946 89
imp 22928 22947
imp 22948 89
imp 22949 89
all 22950
imp 5408 446
imp 259 22952
all 22953
imp 5440 527
imp 259 22955
all 22956
* 2078 142
s 22958
= 184 22959
imp 22960 89
all 22961
imp 22962 89
* 1 22959
+ 22964 17
= 5 22965
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
imp 22963 22970
imp 22971 89
= 394 551
imp 22973 89
all 22974
imp 22975 89
imp 22976 89
imp 548 22977
imp 22978 89
imp 22979 565
imp 2368 22980
all 22981
all 22982
imp 22983 89
imp 22972 22984
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 294 22989
imp 22957 22990
imp 523 22991
imp 294 398
imp 259 22993
all 22994
= 5 12216
imp 22996 89
all 22997
imp 22998 89
imp 22999 89
imp 12215 23000
imp 23001 89
= 542 722
imp 23003 89
all 23004
imp 23005 89
imp 23006 89
imp 719 23007
imp 23008 89
= 127 722
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
imp 719 23014
imp 23015 89
imp 23009 23016
imp 541 23017
all 23018
all 23019
imp 23020 89
imp 23002 23021
imp 23022 89
imp 23023 89
all 23024
imp 23025 89
imp 393 23026
imp 22995 23027
imp 389 23028
all 23029
spec 581 1 3384
spec 580 5 23031
spec 23030 127 23032
spec 22992 17 23033
mp 255 23034 3384
mp 22954 23035 3384
= 22781 17
imp 23037 89
all 23038
imp 23039 89
= 128 22780
imp 23041 89
all 23042
imp 23043 89
+ 549 142
= 143 23045
imp 23046 89
all 23047
imp 23048 89
+ 23045 1
= 23050 5
imp 23051 89
all 23052
imp 23053 89
imp 23054 665
imp 23049 23055
spec 19239 22766 19240
spec 23056 5 23057
+ 17 394
= 23059 22766
spec 23042 394 3384
spec 3985 394 3986
mp 23060 23061 23062
intro 23063
mp 23044 23058 23064
mp 23040 23065 3384
mp 132 23036 23066
imp 12976 355
imp 2466 23068
all 23069
all 23070
imp 23071 89
imp 4030 23072
imp 23073 89
imp 23074 89
all 23075
imp 23076 89
imp 23077 89
all 23078
imp 23079 89
spec 23078 1 3384
imp 2021 22942
imp 2199 23082
all 23083
all 23084
imp 23085 89
imp 22928 23086
imp 23087 89
spec 22909 17 3384
mp 22928 3384 3384
= 394 1061
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
imp 1060 23095
imp 23096 89
= 142 1061
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 1060 23102
imp 23103 89
imp 23097 23104
imp 12098 23105
= 394 722
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
imp 719 23111
imp 23112 89
imp 23009 23113
imp 2466 23114
all 23115
spec 23116 5 3384
spec 23106 1 23117
mp 2199 23118 3384
imp 14130 23097
imp 12098 23120
imp 12976 23009
imp 2466 23122
all 23123
spec 23124 5 3384
spec 23121 1 23125
mp 2199 23126 3384
mp 2021 23127 3384
mp 22935 23119 23128
intro 23129
intro 23130
gen 23131
gen 23132
mp 23085 23090 23133
intro 23134
mp 23088 23089 23135
intro 23136
mp 22911 23081 23137
intro 23138
intro 23139
mp 22946 3384 3384
intro 23141
intro 23142
mp 22948 3384 23143
intro 23144
dne 23145
mp 22946 23140 23146
intro 23147
intro 23090
intro 23149
mp 22948 3384 23150
intro 23151
dne 23152
mp 22928 23148 23153
intro 23154
mp 22949 23155 3384
mp 23080 3384 23156
intro 23157
gen 23158
mp 22951 23067 23159
intro 23160
dne 23161
mp 22914 3384 23162
intro 23163
gen 23164
mp 22815 22889 23165
intro 23166
dne 23167
intro 23168
mp 22771 3384 3384
intro 23170
intro 23171
mp 22773 3384 23172
intro 23173
dne 23174
mp 22771 23169 23175
intro 23176
mp 22765 3384 3384
intro 23178
intro 23179
mp 22773 3384 23180
intro 23181
dne 23182
mp 22765 23177 23183
intro 23184
mp 22774 3384 3384
intro 23186
intro 23187
mp 22776 3384 23188
intro 23189
dne 23190
mp 22774 23185 23191
intro 23192
mp 259 3384 3384
intro 23194
intro 23195
mp 22776 3384 23196
intro 23197
dne 23198
mp 259 23193 23199
intro 23200
mp 22777 23201 3384
mp 22809 3384 23202
intro 23203
gen 23204
mp 22779 22796 23205
intro 23206
dne 23207
gen 23208
gen 23209
gen 23210
gen 23211
mp 746 22762 23212
intro 23213
imp 729 22942
imp 1097 23215
all 23216
all 23217
imp 23218 89
all 23219
imp 23220 89
imp 294 23221
all 23222
spec 23222 5 3384
mp 4574 23224 4647
intro 23225
imp 20636 23215
all 23227
all 23228
imp 23229 89
all 23230
imp 23231 89
imp 453 23232
imp 23222 23233
all 23234
imp 1970 681
all 23236
all 23237
imp 23238 89
all 23239
imp 23240 89
imp 13779 23241
ind 23222
= 0 348
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 337 23248
imp 23249 89
imp 1041 23250
imp 1970 23251
all 23252
all 23253
spec 23239 0 3384
mp 23254 23255 13797
intro 23256
intro 23257
mp 23242 23243 23258
mp 294 3384 3384
imp 2021 565
imp 6047 23261
all 23262
all 23263
imp 23264 89
all 23265
imp 23266 89
imp 1068 89
all 23268
imp 729 89
all 23270
imp 23271 89
= 896 348
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
imp 337 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
all 23282
spec 365 394 3384
spec 23283 142 23284
spec 23272 5 23285
imp 12953 23016
imp 2082 23287
all 23288
all 23289
imp 23290 89
all 23291
imp 23292 89
= 184 21287
imp 23294 89
all 23295
imp 23296 89
+ 21292 17
= 5 23298
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
imp 23297 23303
imp 23304 89
imp 23113 23016
imp 713 23306
all 23307
all 23308
imp 23309 89
imp 23305 23310
imp 23311 89
imp 23312 89
all 23313
imp 5408 1777
imp 259 23315
all 23316
= 184 21319
imp 23318 89
all 23319
imp 23320 89
+ 21324 17
= 5 23322
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
imp 23321 23327
imp 23328 89
= 542 2014
imp 23330 89
all 23331
imp 23332 89
imp 23333 89
imp 2012 23334
imp 23335 89
= 127 2014
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
imp 2012 23341
imp 23342 89
imp 23336 23343
imp 2199 23344
all 23345
all 23346
imp 23347 89
imp 23329 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
imp 5408 23353
imp 23317 23354
imp 3260 23355
imp 294 5504
imp 259 23357
all 23358
= 5 13444
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 13443 23364
imp 23365 89
= 549 12946
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
imp 12944 23371
imp 23372 89
= 127 12946
imp 23374 89
all 23375
imp 23376 89
imp 23377 89
imp 12944 23378
imp 23379 89
imp 23373 23380
imp 541 23381
all 23382
all 23383
imp 23384 89
imp 23366 23385
imp 23386 89
imp 23387 89
all 23388
imp 23389 89
imp 5440 23390
imp 23359 23391
imp 4698 23392
all 23393
= 720 551
imp 23395 89
all 23396
imp 23397 89
imp 23398 89
imp 548 23399
imp 23400 89
imp 23401 565
imp 541 23402
all 23403
all 23404
imp 23405 89
imp 537 23406
imp 23407 89
imp 23408 89
all 23409
imp 23410 89
imp 294 23411
imp 530 23412
imp 523 23413
all 23414
all 23415
spec 581 5 3384
spec 23416 127 23417
spec 23394 17 23418
spec 23356 1 23419
mp 389 23420 3384
imp 5463 1777
imp 259 23422
spec 23423 1 3384
mp 259 23424 3384
imp 9317 123
imp 15495 23426
spec 139 127 5623
spec 23427 394 23428
mp 393 23429 3384
mp 21097 23430 3384
mp 5440 23425 23431
intro 23432
intro 23433
gen 23434
mp 401 23421 23435
= 5052 142
imp 23437 89
all 23438
imp 23439 89
imp 12102 123
imp 13093 23441
spec 139 542 5623
spec 23442 127 23443
imp 13886 5761
imp 2021 5821
all 23446
= 8 903
imp 23448 89
all 23449
imp 23450 89
imp 13432 23451
all 23452
all 23453
spec 586 542 3384
spec 23454 394 23455
spec 23447 17 23456
spec 23445 1 23457
mp 1068 23458 3384
mp 5463 23444 23459
mp 23440 23460 3384
mp 393 23436 23461
imp 12976 23343
imp 3745 23463
all 23464
all 23465
imp 23466 89
all 23467
imp 23468 89
spec 23467 1 3384
= 5 394
imp 23471 89
= 695 549
imp 23473 89
all 23474
imp 23475 89
= 542 13530
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
imp 13529 23481
imp 23482 89
= 142 13530
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
imp 13529 23488
imp 23489 89
imp 23483 23490
imp 23476 23491
= 394 12946
imp 23493 89
all 23494
imp 23495 89
imp 23496 89
imp 12944 23497
imp 23498 89
imp 23373 23499
imp 2368 23500
all 23501
spec 23502 5 3384
spec 23492 1 23503
mp 713 23504 3384
imp 14079 23483
imp 23476 23506
imp 13000 23373
imp 2368 23508
all 23509
spec 23510 5 3384
spec 23507 1 23511
mp 713 23512 3384
mp 12953 23513 3384
mp 23113 23505 23514
intro 23515
spec 13095 394 13096
spec 13102 394 13103
mp 2082 23518 3384
mp 5616 23517 23519
mp 23472 23520 3384
mp 713 23516 23521
mp 23016 3384 23522
intro 23523
= 184 14155
imp 23525 89
all 23526
imp 23527 89
+ 14160 17
= 142 23529
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
imp 23528 23534
imp 23535 89
subst 1399 5 394 3384 3418
* 2470 720
s 23538
= 7 23539
imp 23540 89
all 23541
imp 23542 89
* 1 23539
+ 23544 5
= 142 23545
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 23543 23550
imp 23551 89
= 592 20703
imp 23553 89
all 23554
imp 23555 89
+ 20708 142
= 903 23557
imp 23558 89
all 23559
imp 23560 89
imp 23561 89
imp 23556 23562
imp 23563 89
= 4699 20899
imp 23565 89
all 23566
imp 23567 89
+ 20904 394
= 949 23569
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
imp 23568 23574
imp 23575 89
imp 20912 9318
imp 23576 23577
spec 21164 127 21202
spec 23578 1 23579
mp 23564 23580 3384
mp 20716 23581 3384
subst 23552 127 1 23582 3384
intro 23583
= 184 14254
imp 23585 89
all 23586
imp 23587 89
+ 14259 17
= 949 23589
imp 23590 89
all 23591
imp 23592 89
imp 23593 89
imp 23588 23594
imp 23595 89
subst 5540 394 5 23537 14753
subst 23596 5 394 23597 3384
mp 20716 23584 23598
subst 23536 394 5 23537 23599
mp 23016 3384 23600
intro 23601
mp 23472 23524 23602
intro 23603
dne 23604
intro 23605
intro 23606
gen 23607
gen 23608
mp 23290 23470 23609
intro 23610
intro 23611
mp 23309 3384 3384
intro 23613
intro 23614
mp 23311 3384 23615
intro 23616
dne 23617
mp 23309 23612 23618
intro 23619
mp 23305 3384 3384
intro 23621
intro 23622
mp 23311 3384 23623
intro 23624
dne 23625
mp 23305 23620 23626
intro 23627
mp 23312 23628 3384
mp 23469 3384 23629
intro 23630
gen 23631
mp 23314 23462 23632
intro 23633
dne 23634
mp 23293 3384 23635
intro 23636
gen 23637
mp 23269 23286 23638
intro 23639
dne 23640
mp 23267 3384 23641
intro 23642
gen 23643
mp 23220 23260 23644
intro 23645
dne 23646
intro 23647
imp 201 123
imp 19945 23649
spec 139 208 5623
spec 23650 17 23651
spec 117 1 3384
mp 117 23652 23653
mp 453 23654 3384
mp 294 23648 23655
intro 23656
intro 23657
gen 23658
mp 23235 23259 23659
mp 23223 23226 23660
intro 23661
intro 23662
intro 23663
gen 23664
gen 23665
gen 23666
gen 23667
mp 694 23214 23668
intro 23669
+ 500 5
= 23671 394
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 646 23676
imp 23677 89
+ 500 17
= 23679 394
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
imp 490 23684
imp 23685 89
= 695 21287
imp 23687 89
all 23688
imp 23689 89
* 21287 1
+ 23691 127
= 23692 542
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 23690 23697
imp 23698 89
+ 23691 5
= 23700 542
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
imp 21291 23705
imp 23706 89
imp 23707 768
imp 23699 23708
* 21319 1
+ 23710 17
= 23711 549
imp 23712 89
all 23713
imp 23714 89
imp 23715 89
imp 23321 23716
imp 23717 89
+ 23710 5
= 23719 549
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
imp 21323 23724
imp 23725 89
imp 23726 119
imp 23718 23727
all 23728
= 617 720
imp 23730 89
all 23731
imp 23732 89
imp 23733 89
imp 616 23734
imp 23735 89
= 319 720
imp 23737 89
all 23738
imp 23739 89
imp 23740 89
imp 317 23741
imp 23742 89
imp 23743 119
imp 23736 23744
all 23745
all 23746
spec 636 142 3384
spec 23747 332 23748
spec 23729 5 23749
spec 23709 1 23750
imp 21300 23707
* 544 1
+ 23753 5
= 23754 549
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
imp 548 23759
imp 23760 89
imp 558 23761
all 23762
= 720 348
imp 23764 89
all 23765
imp 23766 89
imp 23767 89
imp 337 23768
imp 23769 89
= 339 720
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
imp 337 23775
imp 23776 89
imp 23770 23777
all 23778
all 23779
spec 641 142 3384
spec 23780 127 23781
spec 23763 17 23782
spec 23752 5 23783
mp 499 23784 3384
mp 23686 23751 23785
spec 23752 1 23783
mp 654 23787 3384
mp 23678 23786 23788
intro 23789
intro 23790
gen 23791
gen 23792
gen 23793
gen 23794
gen 23795
mp 661 23670 23796
intro 23797
mp 337 3384 3384
intro 23799
intro 23800
mp 354 3384 23801
intro 23802
dne 23803
mp 337 3384 23804
mp 352 3384 3384
intro 23806
intro 23807
mp 354 3384 23808
intro 23809
dne 23810
spec 23681 1 3384
* 458 5
+ 23813 17
= 23814 1
subst 5533 142 348 3384 22687
= 23814 42
= 500 491
spec 66 333 3384
spec 23818 1 23819
refl 339
law 23821
subst 23817 338 347 23820 23822
subst 23815 348 142 23816 23823
mp 340 23812 23824
intro 23825
mp 23683 3384 23826
intro 23827
gen 23828
mp 351 23811 23829
intro 23830
dne 23831
mp 343 23805 23832
intro 23833
intro 23834
gen 23835
gen 23836
gen 23837
gen 23838
mp 642 23798 23839
intro 23840
imp 603 89
all 23842
+ 598 17
= 599 23844
= 16789 3984
imp 23846 21810
spec 22680 17 22681
spec 23847 598 23848
+ 11912 142
= 23850 1
* 593 1
+ 23852 127
+ 11912 127
= 23853 23854
= 695 593
imp 23856 89
all 23857
imp 23858 89
+ 2219 127
= 23860 542
+ 23852 142
= 23862 542
imp 23863 219
imp 23861 23864
imp 21106 23865
= 4699 2470
imp 23867 89
all 23868
imp 23869 89
+ 2372 142
= 23871 549
* 2078 1
+ 23873 394
= 23874 549
imp 23875 219
imp 23872 23876
imp 23870 23877
all 23878
= 4018 3861
imp 23880 89
all 23881
imp 23882 89
+ 2471 394
= 23884 720
* 2470 1
+ 23886 17
= 23887 720
imp 23888 219
imp 23885 23889
imp 23883 23890
all 23891
all 23892
= 592 4704
imp 23894 89
all 23895
imp 23896 89
+ 4050 127
= 23898 896
* 3861 1
+ 23900 17
= 23901 896
imp 23902 219
imp 23899 23903
imp 23897 23904
all 23905
all 23906
all 23907
all 22612
spec 611 394 3384
spec 23909 142 23910
spec 23908 17 23911
spec 23893 127 23912
spec 23879 1 23913
spec 23866 5 23914
mp 23859 23915 3384
mp 603 23916 3384
mp 600 23917 3384
mp 123 18207 23918
= 4699 2078
imp 23920 89
all 23921
imp 23922 89
= 23850 542
= 23853 542
imp 23925 294
imp 23924 23926
imp 23923 23927
= 4018 2470
imp 23929 89
all 23930
imp 23931 89
+ 2372 394
= 23933 549
+ 23873 142
= 23935 549
imp 23936 219
imp 23934 23937
imp 23932 23938
all 23939
= 4800 3861
imp 23941 89
all 23942
imp 23943 89
+ 2471 542
= 23945 720
imp 23946 23889
imp 23944 23947
all 23948
all 23949
spec 23908 127 23911
spec 23950 17 23951
spec 23940 5 23952
spec 23928 1 23953
mp 597 23954 3384
mp 600 23955 3384
mp 603 23956 3384
mp 219 23919 23957
subst 1399 5 1 23958 3418
subst 1205 1 5 23959 3715
refl 23844
law 23961
subst 23855 5 1 23960 23962
= 1 23860
refl 602
law 23965
subst 23964 602 394 3384 23966
subst 5909 602 23844 23963 23967
subst 23851 394 23844 23968 3384
mp 23845 23849 23969
mp 11849 3384 23970
intro 23971
gen 23972
mp 23843 3384 23973
intro 23974
dne 23975
mp 37 3384 23976
intro 23977
gen 23978
mp 620 3384 23979
intro 23980
dne 23981
intro 23982
mp 628 3384 3384
intro 23984
intro 23985
mp 630 3384 23986
intro 23987
dne 23988
mp 628 23983 23989
intro 23990
mp 317 3384 3384
intro 23992
intro 23993
mp 630 3384 23994
intro 23995
dne 23996
mp 317 23991 23997
intro 23998
mp 631 23999 3384
intro 24000
mp 621 3384 3384
intro 24002
intro 24003
mp 623 3384 24004
intro 24005
dne 24006
mp 621 24001 24007
intro 24008
intro 18109
intro 24010
mp 623 3384 24011
intro 24012
dne 24013
mp 616 24009 24014
intro 24015
mp 624 24016 3384
intro 24017
intro 24018
gen 24019
gen 24020
gen 24021
gen 24022
mp 637 23841 24023
intro 24024
s 23850
+ 24026 1
= 24027 23850
imp 24028 89
all 24029
imp 24030 89
spec 196 599 3384
+ 23860 1
= 24033 23850
imp 24034 89
all 24035
imp 24036 89
= 24027 23860
imp 24038 89
all 24039
imp 24040 89
+ 12261 394
s 24042
+ 24043 1
+ 18608 142
= 24044 24045
imp 24046 89
all 24047
imp 24048 89
+ 24045 1
= 24050 5
imp 24051 89
all 24052
imp 24053 89
= 24044 5
imp 24055 89
all 24056
imp 24057 89
imp 24054 24058
imp 24049 24059
* 2470 142
+ 24061 542
s 24062
+ 24063 1
= 24064 17
imp 24065 89
all 24066
imp 24067 89
= 24064 5
imp 24069 89
all 24070
imp 24071 89
imp 123 24072
imp 24068 24073
all 24074
s 599
spec 140 24076 3384
spec 24075 602 24077
spec 24060 599 24078
+ 11912 593
+ 24080 1
= 24081 23860
imp 24082 89
all 24083
imp 24084 89
= 24027 24080
imp 24086 89
all 24087
imp 24088 89
+ 12261 2078
= 24044 24090
imp 24091 89
all 24092
imp 24093 89
+ 24090 1
= 24095 5
imp 24096 89
all 24097
imp 24098 89
imp 24099 24058
imp 24094 24100
+ 598 591
spec 24075 24102 24077
spec 24101 602 24103
+ 11912 591
+ 24105 1
= 24106 24080
imp 24107 89
all 24108
imp 24109 89
= 24027 24105
imp 24111 89
all 24112
imp 24113 89
+ 12261 593
= 24044 24115
imp 24116 89
all 24117
imp 24118 89
+ 24115 1
= 24120 5
imp 24121 89
all 24122
imp 24123 89
imp 24124 24058
imp 24119 24125
+ 598 313
spec 24075 24127 24077
spec 24126 24102 24128
= 24076 24127
= 24026 1
imp 24131 24058
spec 125 24076 3384
spec 24132 24127 24133
= 1 24105
addS 598 127
law 24136
refl 24127
law 24138
subst 24135 24127 24076 24137 24139
mp 24130 24134 24140
mp 24114 24129 24141
= 18596 11912
imp 24143 89
all 24144
imp 24145 89
+ 12261 1
= 24147 12261
imp 24148 89
all 24149
imp 24150 89
+ 12261 5
= 24120 24152
imp 24153 89
all 24154
imp 24155 89
imp 14291 24156
imp 24151 24157
+ 24061 1
= 24159 24061
imp 24160 89
all 24161
imp 24162 89
+ 24061 17
+ 24164 1
+ 24061 5
= 24165 24166
imp 24167 89
all 24168
imp 24169 89
imp 123 24170
imp 24163 24171
all 24172
+ 13260 1
= 24174 127
imp 24175 89
all 24176
imp 24177 89
+ 13260 17
+ 24179 1
= 24180 150
imp 24181 89
all 24182
imp 24183 89
imp 123 24184
imp 24178 24185
all 24186
all 24187
spec 159 598 3384
spec 24188 598 24189
spec 24173 313 24190
spec 24158 591 24191
spec 107 598 3384
mp 24146 24192 24193
mp 597 24194 3384
mp 24110 24142 24195
mp 24089 24104 24196
+ 2219 1
= 24198 23860
imp 24199 89
all 24200
imp 24201 89
= 24081 2219
imp 24203 89
all 24204
imp 24205 89
= 24095 18608
imp 24207 89
all 24208
imp 24209 89
= 18609 5
imp 24211 89
all 24212
imp 24213 89
imp 24214 24099
imp 24210 24215
+ 24061 2470
+ 24217 1
= 24218 17
imp 24219 89
all 24220
imp 24221 89
= 24218 5
imp 24223 89
all 24224
imp 24225 89
imp 123 24226
imp 24222 24227
all 24228
spec 140 24102 3384
spec 24229 601 24230
spec 24216 602 24231
* 593 183
+ 24233 1
= 24234 2219
imp 24235 89
all 24236
imp 24237 89
= 24081 24233
imp 24239 89
all 24240
imp 24241 89
* 2078 313
= 24095 24243
imp 24244 89
all 24245
imp 24246 89
+ 24243 1
= 24248 5
imp 24249 89
all 24250
imp 24251 89
imp 24252 24099
imp 24247 24253
* 591 6
spec 24229 24255 24230
spec 24254 601 24256
= 24102 24255
= 24080 1
imp 24259 24099
spec 125 24102 3384
spec 24260 24255 24261
= 1 24233
mulS 591 5
law 24264
refl 24255
law 24266
subst 24263 24255 24102 24265 24267
mp 24258 24262 24268
mp 24242 24257 24269
= 24248 2372
imp 24271 89
all 24272
imp 24273 89
imp 4450 24274
imp 12260 24275
= 4800 2470
imp 24277 89
all 24278
imp 24279 89
= 19794 2471
imp 24281 89
all 24282
imp 24283 89
imp 123 24284
imp 24280 24285
all 24286
= 6009 127
imp 24288 89
all 24289
imp 24290 89
* 3861 17
+ 24292 1
= 24293 163
imp 24294 89
all 24295
imp 24296 89
imp 123 24297
imp 24291 24298
all 24299
all 24300
spec 172 591 3384
spec 24301 591 24302
spec 24287 6 24303
spec 24276 1 24304
mp 12256 24305 12294
mp 201 24306 3384
mp 24238 24270 24307
mp 24206 24232 24308
= 602 602
spec 24200 17 3384
mp 24310 24311 23966
intro 24312
mp 24202 24309 24313
mp 24085 24197 24314
mp 24041 24079 24315
= 602 599
= 23860 1
imp 24318 24054
spec 125 602 3384
spec 24319 599 24320
= 1 23850
refl 599
law 24323
subst 24322 599 394 3384 24324
subst 24318 394 599 24325 3384
mp 24317 24321 24326
mp 24037 24316 24327
mp 24031 24032 24328
intro 24329
mp 201 24330 20512
intro 24331
dne 24332
intro 24333
intro 24334
intro 24335
gen 24336
gen 24337
gen 24338
gen 24339
gen 24340
gen 24341
mp 612 24025 24342
intro 24343
mp 219 19169 17836
imp 768 136
spec 125 5 3384
spec 24346 1 24347
subst 1205 1 5 3384 3715
mp 119 24348 24349
mp 123 3384 24350
intro 24351
mp 1321 24345 24352
intro 24353
gen 24354
gen 24355
mp 590 24344 24356
intro 24357
+ 5 347
= 24359 142
spec 15493 347 3384
* 5 458
+ 17 24362
= 24363 1
spec 4503 347 4504
subst 24364 348 142 23816 24365
mp 24360 24361 24366
intro 24367
mp 15495 3384 24368
intro 24369
gen 24370
mp 351 23811 24371
intro 24372
dne 24373
intro 24374
gen 24375
gen 24376
gen 24377
gen 24378
mp 587 24358 24379
intro 24380
* 1913 1
* 21287 17
s 24383
= 24382 24384
imp 24385 89
all 24386
imp 24387 89
imp 786 24388
all 24389
imp 24390 89
all 24391
imp 219 398
imp 259 24393
all 24394
* 13888 1
* 878 17
s 24397
= 24396 24398
imp 24399 89
all 24400
imp 24401 89
imp 453 24402
all 24403
imp 24404 89
all 24405
imp 24406 89
imp 24395 24407
imp 389 24408
spec 472 17 3384
spec 24409 5 24410
mp 523 24411 3384
mp 530 24412 3384
+ 21292 127
= 5 24414
imp 24415 89
all 24416
imp 24417 89
imp 24418 89
imp 23690 24419
imp 24420 89
imp 729 23016
imp 713 24422
all 24423
all 24424
imp 24425 89
imp 24421 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
s 23813
* 457 394
+ 24433 17
* 24432 24434
+ 394 24435
= 24436 492
imp 24437 89
all 24438
imp 24439 89
imp 24440 89
imp 490 24441
imp 24442 89
* 21319 127
s 24444
* 21318 549
+ 24446 142
* 24445 24447
+ 549 24448
= 24449 551
imp 24450 89
all 24451
imp 24452 89
imp 24453 89
imp 548 24454
imp 24455 89
imp 558 24456
imp 541 24457
all 24458
all 24459
imp 24460 89
imp 24443 24461
imp 24462 89
s 338
* 332 142
+ 24465 5
* 24464 24466
+ 142 24467
spec 24429 24468 3384
= 25 457
imp 24470 89
all 24471
imp 24472 89
spec 18704 332 18705
= 143 457
imp 24475 89
all 24476
imp 24477 89
imp 9317 136
imp 9722 24479
imp 123 665
imp 2503 24481
all 24482
spec 140 5 3384
spec 24483 127 24484
spec 24480 332 24485
mp 9313 24486 3384
+ 862 1
= 24488 457
imp 24489 89
all 24490
imp 24491 89
= 143 862
imp 24493 89
all 24494
imp 24495 89
= 2518 1014
imp 24497 89
all 24498
imp 24499 89
+ 1014 1
= 24501 5
imp 24502 89
all 24503
imp 24504 89
imp 24505 9317
imp 24500 24506
spec 14296 4479 14297
spec 24507 332 24508
= 127 4479
spec 17712 4479 17713
= 1 862
spec 56 127 3384
refl 4479
law 24514
subst 24512 4479 127 24513 24515
mp 24510 24511 24516
mp 24496 24509 24517
= 24501 598
imp 24519 89
all 24520
imp 24521 89
imp 9317 24522
imp 22533 24523
= 246 593
imp 24525 89
all 24526
imp 24527 89
= 8364 2219
imp 24529 89
all 24530
imp 24531 89
imp 123 24532
imp 24528 24533
all 24534
= 8364 163
imp 24536 89
all 24537
imp 24538 89
imp 123 24539
imp 523 24540
all 24541
all 24542
spec 172 51 3384
spec 24543 183 24544
spec 24535 127 24545
spec 24524 127 24546
spec 250 17 3384
mp 22529 24547 24548
spec 107 127 3384
mp 18945 24549 24550
mp 24492 24518 24551
mp 24478 24487 24552
mp 24473 24474 24553
mp 490 3384 24554
* 1 24466
+ 24556 142
* 24557 333
+ 24558 5
= 24468 24559
spec 24438 24557 3384
s 500
* 24562 24434
+ 394 24563
* 1 24434
+ 24565 394
* 24566 458
+ 24567 17
= 24564 24568
s 23691
* 21286 542
+ 24571 5
* 24570 24572
+ 542 24573
* 1 24572
+ 24575 542
* 24576 21287
+ 24577 5
= 24574 24578
all 24579
s 23710
* 21318 17
+ 24582 5
* 24581 24583
+ 17 24584
* 1 24583
+ 24586 17
* 24587 21319
+ 24588 5
= 24585 24589
all 24590
all 24591
spec 485 332 3384
spec 24592 142 24593
spec 24580 5 24594
spec 24569 1 24595
mp 24560 24561 24596
intro 24597
mp 24440 24555 24598
intro 24599
mp 24443 3384 24600
= 23753 24448
imp 24602 89
all 24603
imp 24604 89
* 914 1
= 24606 5
imp 24607 89
all 24608
imp 24609 89
+ 720 5
= 24611 13444
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
imp 13443 24616
imp 24617 89
imp 24610 24618
imp 13451 24619
+ 24571 127
* 24384 24621
= 184 13453
imp 24623 89
all 24624
imp 24625 89
+ 13458 17
= 896 24627
imp 24628 89
all 24629
imp 24630 89
imp 24631 89
imp 24626 24632
imp 24633 89
* 13453 1
= 24635 5
imp 24636 89
all 24637
imp 24638 89
+ 896 5
= 24640 24627
imp 24641 89
all 24642
imp 24643 89
imp 24644 89
imp 24626 24645
imp 24646 89
imp 24639 24647
imp 24634 24648
all 24649
* 898 1
= 24651 5
imp 24652 89
all 24653
imp 24654 89
+ 903 5
= 24656 905
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
imp 902 24661
imp 24662 89
imp 24655 24663
imp 912 24664
all 24665
all 24666
+ 949 5
= 24668 492
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
imp 490 24673
imp 24674 89
imp 504 24675
imp 21408 24676
all 24677
all 24678
all 24679
spec 518 542 3384
spec 24680 394 24681
spec 24667 5 24682
spec 24650 1 24683
spec 24620 24622 24684
mp 558 24685 3384
= 23753 24445
imp 24687 89
all 24688
imp 24689 89
* 2078 549
s 24691
* 24692 142
s 24693
= 24606 24694
imp 24695 89
all 24696
imp 24697 89
* 24694 5
= 24606 24699
imp 24700 89
all 24701
imp 24702 89
imp 24698 24703
= 24635 17
imp 24705 89
all 24706
imp 24707 89
= 24635 69
imp 24709 89
all 24710
imp 24711 89
imp 24708 24712
all 24713
spec 279 1913 3384
spec 24714 24384 24715
spec 24704 24621 24716
* 13847 1
= 24718 24694
imp 24719 89
all 24720
imp 24721 89
imp 8482 24722
spec 24723 5 3384
mp 541 24724 3384
mp 24690 24717 24725
mp 24605 24686 24726
intro 24727
intro 24728
gen 24729
gen 24730
mp 24460 24601 24731
intro 24732
mp 24463 24469 24733
intro 24734
mp 24431 3384 24735
intro 24736
gen 24737
mp 24392 24413 24738
intro 24739
dne 24740
intro 24741
intro 24742
intro 24743
gen 24744
gen 24745
gen 24746
gen 24747
mp 582 24381 24748
intro 24749
mp 490 3384 3384
intro 24751
intro 24752
mp 498 3384 24753
intro 24754
dne 24755
mp 490 3384 24756
mp 496 3384 3384
intro 24758
intro 24759
mp 498 3384 24760
intro 24761
dne 24762
+ 542 17
= 24764 24414
imp 24765 89
all 24766
imp 24767 89
= 23691 17
imp 24769 89
all 24770
+ 549 127
+ 21324 142
= 24772 24773
imp 24774 89
all 24775
imp 24776 89
* 8 21287
+ 24778 127
= 24764 24779
spec 24775 8 3384
* 18 21319
+ 24782 142
= 3984 24783
* 5 21287
+ 24785 127
subst 5863 542 24786 3384 5878
* 17 21319
+ 24788 142
+ 24789 1
= 24790 24783
* 21319 5
= 1 24792
refl 23691
law 24794
subst 24793 23691 17 3384 24795
subst 1501 17 23691 24796 3453
+ 24789 24792
= 24798 1
* 1 7522
+ 1971 127
+ 9079 24801
+ 5 24802
+ 3810 24803
+ 24800 24804
+ 1 24805
= 1 24783
= 24783 1
+ 9079 1971
+ 5 24809
+ 3810 24810
+ 24800 24811
+ 1 24812
+ 24813 127
* 17 6952
+ 24815 5508
+ 17 24816
+ 2126 24817
+ 6953 24818
+ 5 24819
+ 24820 142
= 24821 1
+ 24812 127
+ 1 24823
+ 24819 142
+ 5 24825
= 24826 8
= 24825 1
+ 24811 127
+ 24800 24829
+ 24818 142
+ 6953 24831
+ 6953 1
= 24832 24833
= 24831 1
+ 24810 127
+ 3810 24836
+ 24817 142
+ 2126 24838
+ 2126 1
= 24839 24840
= 24838 1
+ 24809 127
+ 5 24843
+ 24816 142
+ 17 24845
= 24846 25
+ 24816 1
+ 5508 1
+ 24815 24849
= 24848 24850
* 127 6987
+ 24852 5
+ 24853 1
+ 24852 8
= 24854 24855
all 24856
spec 23 9079 3384
spec 24857 1971 24858
spec 24851 127 24859
refl 24844
law 24861
subst 24847 24843 24802 24860 24862
+ 24817 1
+ 17 24848
= 24864 24865
spec 20329 24809 20330
spec 24866 127 24867
subst 24842 24844 24803 24863 24868
refl 24837
law 24870
subst 24841 24836 24803 24869 24871
+ 24818 1
+ 2126 24864
= 24873 24874
+ 5923 5
+ 24876 1
+ 5923 8
= 24877 24878
all 24879
spec 23 3810 3384
spec 24880 24810 24881
spec 24875 127 24882
subst 24835 24837 24804 24872 24883
refl 24830
law 24885
subst 24834 24829 24804 24884 24886
+ 24819 1
+ 6953 24873
= 24888 24889
* 17 6987
+ 24891 5
+ 24892 1
+ 24891 8
= 24893 24894
all 24895
spec 23 24800 3384
spec 24896 24811 24897
spec 24890 127 24898
subst 24828 24830 24805 24887 24899
refl 24824
law 24901
subst 24827 24823 24805 24900 24902
+ 24820 1
+ 5 24888
= 24904 24905
spec 23 1 3384
spec 22 24812 24907
spec 24906 127 24908
subst 24822 24824 24806 24903 24909
= 24783 16789
= 24782 1
+ 7522 394
+ 51 24913
* 13 24914
+ 6952 542
+ 51 24916
* 17551 24917
= 24918 1
+ 24800 3810
+ 1 24920
+ 24921 24810
+ 6953 2126
+ 5 24923
+ 24924 24817
= 24925 1
+ 24920 24810
+ 1 24927
+ 24923 24817
+ 5 24929
= 24930 8
+ 24923 1
+ 6953 24840
= 24932 24933
spec 24896 3810 24897
spec 24934 24810 24935
refl 24928
law 24937
subst 24931 24927 24812 24936 24938
+ 24924 1
+ 5 24932
= 24940 24941
spec 22 24920 24907
spec 24942 24810 24943
subst 24926 24928 24813 24939 24944
* 1 24914
* 5 24914
+ 24946 24947
* 5 24917
* 17 24917
+ 24949 24950
= 24951 1
+ 24921 24947
+ 24924 24950
= 24954 24940
= 24950 1
* 5 24913
+ 3066 24957
* 17 24916
+ 14914 24959
= 24960 1
+ 5 24957
+ 17 24959
= 24963 25
+ 6952 1
* 17 24965
+ 24815 70
= 24966 24967
* 127 8
+ 163 268
= 24969 24970
all 24971
spec 74 5 3384
spec 24972 7522 24973
spec 24968 394 24974
refl 24962
law 24976
subst 24964 24957 24809 24975 24977
+ 1 24959
= 24960 24979
refl 24958
law 24981
subst 24980 3066 5 11341 24982
subst 24961 24962 24810 24978 24983
* 17 246
+ 14914 70
= 24985 24986
spec 24972 51 24973
spec 24987 24913 24988
subst 24956 24958 24810 24984 24989
refl 24953
law 24991
subst 24955 24947 24810 24990 24992
+ 1 24950
= 24951 24994
= 24949 1
* 1 24913
+ 52 24997
* 5 24916
+ 3066 24999
= 25000 1
+ 1 24997
+ 5 24999
= 25003 8
* 5 24965
+ 6953 59
= 25005 25006
spec 73 7522 20029
spec 25007 394 25008
refl 25002
law 25010
subst 25004 24997 24920 25009 25011
+ 1 24999
= 25000 25013
refl 24998
law 25015
subst 25014 52 1 20022 25016
subst 25001 25002 24921 25012 25017
spec 20028 24913 20030
subst 24996 24998 24921 25018 25019
refl 24948
law 25021
subst 24995 24946 24921 25020 25022
subst 24952 24953 24922 24993 25023
* 17551 1
+ 59 70
= 25025 25026
spec 80 1 3384
spec 79 5 25028
spec 25027 24914 25029
subst 24919 24948 24922 25024 25030
subst 24919 24922 24813 24945 25031
* 13 21287
* 17551 21319
= 25034 25025
= 21319 1
+ 24913 51
+ 24916 51
= 25038 1
+ 51 394
+ 7522 25040
+ 6952 246
+ 51 24965
= 25042 25043
+ 6987 8
+ 6987 1
+ 5 25046
= 25045 25047
all 25048
spec 34 7522 3384
spec 25049 51 25050
spec 25044 394 25051
+ 7522 11581
+ 542 51
+ 6952 25054
= 25055 24965
spec 17219 51 17220
refl 25053
law 25058
subst 25056 11581 25040 25057 25059
+ 24916 1
+ 6952 2669
= 25061 25062
+ 6987 5
+ 25064 1
= 25065 25045
all 25066
spec 23 7522 3384
spec 25067 394 25068
spec 25063 51 25069
subst 25039 25053 25041 25060 25070
subst 25039 25041 24914 25052 25071
s 24913
= 1 25038
+ 24913 0
s 25075
+ 24916 0
s 25077
= 25078 208
add0 24913
law 25080
refl 25076
law 25082
subst 25079 25075 24913 25081 25083
addS 24913 0
law 25085
subst 25039 25076 25073 25084 25086
refl 25037
law 25088
subst 25074 25037 25073 25087 25089
= 21319 208
= 21318 1
* 11567 394
* 25040 542
= 25094 1
+ 394 7522
spec 17219 7522 17220
+ 1014 7522
+ 847 6952
+ 1 6952
= 25099 25100
spec 56 394 3384
refl 25098
law 25103
subst 25101 1014 394 25102 25104
* 25040 1
+ 55 1588
= 25106 25107
spec 19740 142 19741
spec 25108 394 25109
subst 25095 25098 25096 25105 25110
subst 25095 25096 24913 25097 25111
= 21318 5354
= 593 1
= 1 11581
= 11581 1
= 11270 208
add0 142
law 25118
refl 19751
law 25120
subst 25117 19750 142 25119 25121
addS 142 0
law 25123
subst 25116 19751 591 25122 25124
refl 11579
law 25126
subst 25115 11579 591 25125 25127
subst 25114 11579 11567 11584 25128
refl 21286
law 25130
subst 25113 591 11567 25129 25131
subst 25092 25093 24913 25112 25132
refl 21287
law 25134
subst 25091 21286 24913 25133 25135
subst 25036 25073 25037 25090 25136
subst 25036 25037 24914 25072 25137
refl 25033
law 25139
subst 25035 21287 24914 25138 25140
= 24782 21324
refl 24778
law 25143
subst 25142 8 13 17573 25144
subst 24912 25033 24915 25141 25145
subst 24912 24915 24813 25032 25146
refl 24779
law 25148
subst 24911 24778 24813 25147 25149
subst 24808 24814 24806 24910 25150
subst 24807 24779 24806 25151 25149
+ 24803 24921
+ 5508 142
+ 24815 25154
+ 17 25155
+ 25156 24924
= 25157 1
+ 3810 24802
+ 24800 25159
+ 1 25160
+ 5 25161
+ 2126 25155
+ 6953 25163
+ 5 25164
+ 17 25165
= 25166 1
+ 5 25160
+ 1 25168
+ 17 25164
+ 5 25170
= 25171 8
= 25170 1
+ 5 25159
+ 24800 25174
+ 17 25163
+ 6953 25176
= 25177 24833
+ 17 24840
+ 2126 25
= 25179 25180
spec 20315 3810 20316
spec 25181 24802 25182
refl 25175
law 25184
subst 25178 25174 24804 25183 25185
+ 17 24833
+ 6953 25
= 25187 25188
spec 20315 24800 20316
spec 25189 25159 25190
subst 25173 25175 24805 25186 25191
refl 25169
law 25193
subst 25172 25168 24805 25192 25194
spec 20315 1 20316
spec 32 25160 25196
subst 25167 25169 24806 25195 25197
+ 24802 24921
+ 5 25199
+ 25155 24924
+ 17 25201
= 25202 25
= 25201 1
+ 3810 24801
+ 24800 25205
+ 1 25206
+ 9079 25207
+ 2126 25154
+ 6953 25209
+ 5 25210
+ 24815 25211
= 25212 1
+ 9079 25206
+ 1 25214
+ 24815 25210
+ 5 25216
= 25217 8
= 25216 1
+ 9079 25205
+ 24800 25220
+ 24815 25209
+ 6953 25222
= 25223 24833
+ 24815 24840
+ 24815 1
+ 2126 25226
= 25225 25227
+ 24852 1
+ 5 25229
= 24855 25230
all 25231
spec 34 9079 3384
spec 25232 3810 25233
spec 25228 24801 25234
refl 25221
law 25236
subst 25224 25220 25159 25235 25237
+ 24815 24833
+ 6953 25226
= 25239 25240
spec 25232 24800 25233
spec 25241 25205 25242
subst 25219 25221 25160 25238 25243
refl 25215
law 25245
subst 25218 25214 25160 25244 25246
+ 24815 8
+ 5 25226
= 25248 25249
spec 25232 1 25233
spec 25250 25206 25251
subst 25213 25215 25161 25247 25252
+ 24801 24921
+ 9079 25254
+ 25154 24924
+ 24815 25256
= 25257 25226
= 25256 1
+ 3810 127
+ 24800 25260
+ 1 25261
+ 1971 25262
+ 2126 142
+ 6953 25264
+ 5 25265
+ 5508 25266
= 25267 1
+ 1971 25261
+ 1 25269
+ 5508 25265
+ 5 25271
= 25272 8
= 25271 1
+ 1971 25260
+ 24800 25275
+ 5508 25264
+ 6953 25277
= 25278 24833
+ 5508 24840
+ 2126 24849
= 25280 25281
+ 5905 8
+ 5905 1
+ 5 25284
= 25283 25285
all 25286
spec 34 1971 3384
spec 25287 3810 25288
spec 25282 127 25289
refl 25276
law 25291
subst 25279 25275 25205 25290 25292
+ 5508 24833
+ 6953 24849
= 25294 25295
spec 25287 24800 25288
spec 25296 25260 25297
subst 25274 25276 25206 25293 25298
refl 25270
law 25300
subst 25273 25269 25206 25299 25301
+ 5508 8
+ 5 24849
= 25303 25304
spec 25287 1 25288
spec 25305 25261 25306
subst 25268 25270 25207 25302 25307
+ 127 24921
+ 1971 25309
+ 142 24924
+ 5508 25311
= 25312 24849
= 25311 1
+ 127 24920
+ 1 25315
+ 142 24923
+ 5 25317
= 25318 8
= 25317 1
+ 127 3810
+ 24800 25321
+ 142 2126
+ 6953 25323
= 25324 24833
spec 16790 3810 16791
refl 25322
law 25327
subst 25325 25321 25260 25326 25328
+ 142 24833
+ 6953 143
= 25330 25331
+ 394 8
+ 5 2518
= 25333 25334
all 25335
spec 34 127 3384
spec 25336 24800 25337
spec 25332 3810 25338
subst 25320 25322 25261 25329 25339
refl 25316
law 25341
subst 25319 25315 25261 25340 25342
spec 25336 1 25337
spec 11574 24920 25344
subst 25314 25316 25262 25343 25345
refl 25310
law 25347
subst 25313 25309 25262 25346 25348
+ 25154 1
+ 5508 143
= 25350 25351
+ 5905 5
+ 25353 1
= 25354 25283
all 25355
spec 23 1971 3384
spec 25356 127 25357
spec 25352 24921 25358
subst 25259 25310 25263 25349 25359
subst 25259 25263 25207 25308 25360
refl 25255
law 25362
subst 25258 25254 25207 25361 25363
+ 25155 1
+ 24815 25350
= 25365 25366
spec 24857 24801 24858
spec 25367 24921 25368
subst 25204 25255 25208 25364 25369
subst 25204 25208 25161 25253 25370
refl 25200
law 25372
subst 25203 25199 25161 25371 25373
+ 25156 1
+ 17 25365
= 25375 25376
spec 20329 24802 20330
spec 25377 24921 25378
subst 25158 25200 25162 25374 25379
subst 25158 25162 24806 25198 25380
+ 24803 23691
+ 25156 24792
= 25383 25375
= 24792 1
* 24914 1
* 24917 5
= 25387 1
* 24913 1
+ 55 25389
* 24916 5
+ 1952 25391
= 25392 1
+ 1 25389
+ 5 25391
= 25395 8
= 25391 1
+ 15309 1588
* 6952 5
+ 25399 3972
= 25400 1
+ 24800 1588
+ 6953 3972
= 25403 24833
refl 25402
law 25405
subst 25404 1588 3810 8812 25406
= 25400 17852
= 25399 1
* 142 3810
* 394 2126
= 25411 1
* 3787 394
* 1971 1
* 5 1588
= 25414 25415
spec 85 142 6961
spec 25416 394 25417
* 1620 394
* 1586 542
= 25420 5354
refl 25419
law 25422
subst 25421 1620 3787 8821 25423
= 1 25420
spec 9100 1 9101
spec 11487 394 25426
subst 25425 25419 25410 25427 25423
subst 25412 25419 25413 25424 25428
subst 25412 25413 24800 25418 25429
* 394 3972
= 25431 1588
refl 15310
law 25433
subst 25432 1588 3810 8812 25434
spec 9115 1 9116
subst 25409 15310 25410 25435 25436
subst 25409 25410 24800 25430 25437
refl 25398
law 25439
subst 25408 15309 24800 25438 25440
subst 25401 25402 24920 25407 25441
* 24916 1
+ 9113 2719
= 25443 25444
* 25064 1
* 6987 1
+ 25447 59
= 25446 25448
all 25449
spec 80 7522 3384
spec 25450 394 25451
spec 25445 1 25452
subst 25397 25398 24920 25442 25453
refl 25394
law 25455
subst 25396 25389 24920 25454 25456
+ 1 25391
= 25392 25458
refl 25390
law 25460
subst 25459 55 1 6380 25461
subst 25393 25394 24921 25457 25462
* 24917 1
+ 55 25443
= 25464 25465
spec 19740 24913 19741
spec 25466 1 25467
subst 25388 25390 24921 25463 25468
= 24792 64
subst 25470 21287 24914 25138 24795
subst 25385 25386 24921 25469 25471
refl 25382
law 25473
subst 25384 23691 24921 25472 25474
+ 1 24792
= 24798 25476
= 24789 1
= 24789 16789
= 24788 1
= 24788 70
refl 24785
law 25482
subst 25481 21287 24914 25138 25483
subst 25480 24947 24810 24990 25484
refl 24786
law 25486
subst 25479 24785 24810 25485 25487
subst 25478 24836 24803 24869 25488
+ 24786 23691
refl 25490
law 25491
subst 25477 24786 24803 25489 25492
subst 24799 25382 25153 25475 25493
subst 24799 25153 24806 25381 25494
subst 24799 24806 24779 25152 25495
subst 24791 23691 17 24797 25496
subst 24784 24786 542 24787 25497
mp 24780 24781 25498
intro 25499
mp 24777 3384 25500
intro 25501
gen 25502
mp 24771 3384 25503
intro 25504
dne 25505
mp 24768 3384 25506
intro 25507
gen 25508
mp 495 24763 25509
intro 25510
dne 25511
mp 509 24757 25512
intro 25513
intro 25514
intro 25515
gen 25516
gen 25517
gen 25518
gen 25519
gen 25520
mp 519 24750 25521
intro 25522
* 696 752
+ 127 25524
= 25525 1
* 1 7872
* 17 18782
* 1 25528
+ 17 929
+ 5 25530
+ 25529 25531
+ 7868 25532
+ 25527 25533
+ 64 25534
* 5 752
+ 25536 127
* 25537 591
+ 25538 17
= 1 25539
= 25539 1
+ 25529 25530
+ 7868 25542
+ 25527 25543
+ 64 25544
+ 25545 5
* 5 945
* 127 18830
* 5 25548
+ 127 6381
+ 25549 25550
+ 8666 25551
+ 25547 25552
+ 1069 25553
+ 25554 17
= 25555 1
+ 25544 5
+ 64 25557
+ 25553 17
+ 1069 25559
= 25560 9192
= 25559 1
+ 25543 5
+ 25527 25563
+ 25552 17
+ 25547 25565
+ 25547 1
= 25566 25567
= 25565 1
+ 25542 5
+ 7868 25570
+ 25551 17
+ 8666 25572
+ 8666 1
= 25573 25574
= 25572 1
+ 25530 5
+ 25529 25577
+ 25550 17
+ 25549 25579
+ 25549 1
= 25580 25581
= 25579 1
+ 5 929
+ 17 25584
+ 127 25
+ 17 128
= 25586 25587
spec 11575 5 11576
spec 25588 929 25589
+ 929 5
+ 17 25591
+ 6381 17
+ 127 25593
= 25594 128
+ 6381 1
+ 1 6381
= 25596 25597
spec 15 929 3384
spec 25598 5 25599
refl 25592
law 25601
subst 25595 25591 25584 25600 25602
+ 25550 1
+ 127 25596
= 25604 25605
spec 11594 929 11595
spec 25606 5 25607
subst 25583 25592 25585 25603 25608
subst 25583 25585 25531 25590 25609
refl 25578
law 25611
subst 25582 25577 25531 25610 25612
+ 25551 1
+ 25549 25604
= 25614 25615
* 142 18926
* 17 25617
+ 25618 5
+ 25619 1
+ 25618 8
= 25620 25621
all 25622
spec 23 25529 3384
spec 25623 25530 25624
spec 25616 5 25625
subst 25576 25578 25532 25613 25626
refl 25571
law 25628
subst 25575 25570 25532 25627 25629
+ 25552 1
+ 8666 25614
= 25631 25632
* 17 7522
+ 25634 5
+ 25635 1
+ 25634 8
= 25636 25637
all 25638
spec 23 7868 3384
spec 25639 25542 25640
spec 25633 5 25641
subst 25569 25571 25533 25630 25642
refl 25564
law 25644
subst 25568 25563 25533 25643 25645
+ 25553 1
+ 25547 25631
= 25647 25648
* 17 2086
+ 25650 5
+ 25651 1
+ 25650 8
= 25652 25653
all 25654
spec 23 25527 3384
spec 25655 25543 25656
spec 25649 5 25657
subst 25562 25564 25534 25646 25658
refl 25558
law 25660
subst 25561 25557 25534 25659 25661
+ 25554 1
+ 1069 25647
= 25663 25664
+ 25591 1
+ 929 8
= 25666 25667
all 25668
spec 23 64 3384
spec 25669 25544 25670
spec 25665 5 25671
subst 25556 25558 25535 25662 25672
= 25539 42
= 25538 1
+ 7868 17
+ 64 25676
* 25677 3939
+ 8666 127
+ 1069 25679
* 25680 11567
= 25681 1
+ 64 25527
+ 25683 25543
+ 1069 25547
+ 25685 1
+ 1069 25567
= 25686 25687
spec 25669 25527 25670
spec 25688 25543 25689
* 64 3939
* 25676 3939
+ 25691 25692
* 1069 11567
* 25679 11567
+ 25694 25695
= 25696 1
+ 25683 25692
+ 25685 25695
= 25699 25686
= 25695 1
+ 7868 25529
+ 25702 25530
+ 8666 25549
+ 25704 1
+ 8666 25581
= 25705 25706
spec 25639 25529 25640
spec 25707 25530 25708
* 7868 3939
* 17 3939
+ 25710 25711
* 8666 11567
* 127 11567
+ 25713 25714
= 25715 1
+ 25702 25711
+ 25704 25714
= 25718 25705
= 25714 1
+ 14914 929
+ 6493 6381
= 25722 25597
refl 25721
law 25724
subst 25723 14914 17 14915 25725
* 127 246
+ 6493 268
= 25727 25728
* 142 8
+ 761 1620
= 25730 25731
all 25732
spec 74 17 3384
spec 25733 51 25734
spec 25729 127 25735
subst 25720 25721 25530 25726 25736
refl 25717
law 25738
subst 25719 25711 25530 25737 25739
+ 1 25714
= 25715 25741
= 25713 1
* 7868 51
* 7868 127
+ 25744 25745
* 8666 51
* 8666 142
+ 25747 25748
= 25749 1
+ 7868 25745
+ 8666 25748
= 25752 25574
= 25748 1
* 929 127
* 1 25755
* 6381 142
* 5 25757
= 25758 59
spec 7897 127 7898
refl 25756
law 25761
subst 25759 25755 25528 25760 25762
* 8666 1
* 5 7803
= 25764 25765
spec 85 929 6961
spec 25766 127 25767
subst 25754 25756 25529 25763 25768
refl 25751
law 25770
subst 25753 25745 25529 25769 25771
+ 1 25748
= 25749 25773
spec 53 7868 3384
refl 25746
law 25776
subst 25774 25744 7868 25775 25777
subst 25750 25751 25702 25772 25778
* 8666 246
+ 25747 25764
= 25780 25781
* 25634 8
* 25634 5
* 25634 1
+ 25784 25785
= 25783 25786
all 25787
spec 74 7868 3384
spec 25788 51 25789
spec 25782 127 25790
subst 25743 25746 25702 25779 25791
refl 25712
law 25793
subst 25742 25710 25702 25792 25794
subst 25716 25717 25703 25740 25795
* 25679 1
+ 25764 268
= 25797 25798
* 25635 1
+ 25785 59
= 25800 25801
all 25802
spec 80 7868 3384
spec 25803 17 25804
spec 25799 3939 25805
subst 25701 25712 25703 25796 25806
subst 25701 25703 25543 25709 25807
refl 25698
law 25809
subst 25700 25692 25543 25808 25810
+ 1 25695
= 25696 25812
= 25694 1
* 64 51
* 64 127
+ 25815 25816
* 1069 51
* 1069 142
+ 25818 25819
= 25820 1
+ 64 25816
+ 1069 25819
= 25823 9192
spec 6960 127 6962
refl 25822
law 25826
subst 25824 25816 25527 25825 25827
+ 1 25819
= 25820 25829
spec 53 64 3384
refl 25817
law 25832
subst 25830 25815 64 25831 25833
subst 25821 25822 25683 25828 25834
* 1069 246
+ 25818 6958
= 25836 25837
* 929 8
* 929 5
+ 25840 5934
= 25839 25841
all 25842
spec 74 64 3384
spec 25843 51 25844
spec 25838 127 25845
subst 25814 25817 25683 25835 25846
refl 25693
law 25848
subst 25813 25691 25683 25847 25849
subst 25697 25698 25684 25811 25850
* 25680 1
+ 6958 25797
= 25852 25853
* 25591 1
+ 5934 59
= 25855 25856
all 25857
spec 80 64 3384
spec 25858 25676 25859
spec 25854 3939 25860
subst 25682 25693 25684 25851 25861
subst 25682 25684 25545 25690 25862
* 25677 313
* 25680 591
= 25865 25852
refl 25864
law 25867
subst 25866 313 3939 19762 25868
* 1 591
= 25538 25870
= 25537 1
+ 64 7868
+ 25873 17
+ 1069 8666
+ 25875 1
+ 1069 25574
= 25876 25877
spec 25669 7868 25670
spec 25878 17 25879
= 25537 3984
= 25536 1
* 1 25584
* 5 25
+ 1069 59
= 25884 25885
spec 73 5 20029
spec 25886 929 25887
= 25536 59
= 752 1
= 752 42
refl 475
law 25892
subst 25891 378 929 7516 25893
subst 25890 25591 25584 25600 25894
refl 478
law 25896
subst 25889 475 25584 25895 25897
subst 25882 25883 25873 25888 25898
refl 479
law 25900
subst 25881 478 25873 25899 25901
subst 25872 25874 25677 25880 25902
refl 480
law 25904
subst 25871 479 25677 25903 25905
subst 25675 25864 25678 25869 25906
subst 25675 25678 25545 25863 25907
refl 481
law 25909
subst 25674 480 25545 25908 25910
subst 25541 25546 25535 25673 25911
subst 25540 481 25535 25912 25910
+ 25529 25584
+ 7868 25914
+ 25527 25915
+ 64 25916
+ 17 25917
+ 17 6381
+ 25549 25919
+ 8666 25920
+ 25547 25921
+ 1069 25922
+ 127 25923
= 25924 1
+ 17 25916
+ 64 25926
+ 127 25922
+ 1069 25928
= 25929 9192
= 25928 1
+ 17 25915
+ 25527 25932
+ 127 25921
+ 25547 25934
= 25935 25567
= 25934 1
+ 17 25914
+ 7868 25938
+ 127 25920
+ 8666 25940
= 25941 25574
= 25940 1
+ 25529 25585
+ 127 25919
+ 25549 25945
= 25946 25581
refl 25944
law 25948
subst 25947 25585 25531 25590 25949
+ 127 25581
+ 25549 128
= 25951 25952
spec 11575 25529 11576
spec 25953 25584 25954
subst 25943 25944 25532 25950 25955
refl 25939
law 25957
subst 25942 25938 25532 25956 25958
+ 127 25574
+ 8666 128
= 25960 25961
spec 11575 7868 11576
spec 25962 25914 25963
subst 25937 25939 25533 25959 25964
refl 25933
law 25966
subst 25936 25932 25533 25965 25967
+ 127 25567
+ 25547 128
= 25969 25970
spec 11575 25527 11576
spec 25971 25915 25972
subst 25931 25933 25534 25968 25973
refl 25927
law 25975
subst 25930 25926 25534 25974 25976
+ 127 9192
+ 1069 128
= 25978 25979
spec 11575 64 11576
spec 25980 25916 25981
subst 25925 25927 25535 25977 25982
= 25525 128
= 25524 1
+ 1 2246
+ 51 25986
* 25987 25584
+ 5 4464
+ 51 25989
* 25990 25919
= 25991 1
+ 25527 25702
+ 64 25993
+ 25584 25994
+ 25547 25704
+ 1069 25996
+ 25919 25997
= 25998 1
+ 25529 929
+ 7868 26000
+ 25527 26001
+ 64 26002
+ 5 26003
+ 25549 6381
+ 8666 26005
+ 25547 26006
+ 1069 26007
+ 17 26008
= 26009 1
+ 5 26002
+ 64 26011
+ 17 26007
+ 1069 26013
= 26014 9192
= 26013 1
+ 5 26001
+ 25527 26017
+ 17 26006
+ 25547 26019
= 26020 25567
= 26019 1
+ 5 26000
+ 7868 26023
+ 17 26005
+ 8666 26025
= 26026 25574
+ 17 25581
+ 25549 25
= 26028 26029
spec 20315 25529 20316
spec 26030 929 26031
refl 26024
law 26033
subst 26027 26023 25914 26032 26034
+ 17 25574
+ 8666 25
= 26036 26037
spec 20315 7868 20316
spec 26038 26000 26039
subst 26022 26024 25915 26035 26040
refl 26018
law 26042
subst 26021 26017 25915 26041 26043
+ 17 25567
+ 25547 25
= 26045 26046
spec 20315 25527 20316
spec 26047 26001 26048
subst 26016 26018 25916 26044 26049
refl 26012
law 26051
subst 26015 26011 25916 26050 26052
+ 17 9192
+ 1069 25
= 26054 26055
spec 20315 64 20316
spec 26056 26002 26057
subst 26010 26012 25917 26053 26058
+ 929 25994
+ 5 26060
+ 6381 25997
+ 17 26062
= 26063 25
= 26062 1
+ 929 25993
+ 64 26066
+ 6381 25996
+ 1069 26068
= 26069 9192
= 26068 1
+ 929 25702
+ 25527 26072
+ 6381 25704
+ 25547 26074
= 26075 25567
= 26074 1
+ 929 25529
+ 7868 26078
+ 6381 25549
+ 8666 26080
= 26081 25574
spec 25598 25529 25599
refl 26079
law 26084
subst 26082 26078 26000 26083 26085
+ 6381 25574
+ 8666 25596
= 26087 26088
+ 7522 8
+ 7522 1
+ 5 26091
= 26090 26092
all 26093
spec 34 929 3384
spec 26094 7868 26095
spec 26089 25529 26096
subst 26077 26079 26001 26086 26097
refl 26073
law 26099
subst 26076 26072 26001 26098 26100
+ 6381 25567
+ 25547 25596
= 26102 26103
spec 26094 25527 26095
spec 26104 25702 26105
subst 26071 26073 26002 26101 26106
refl 26067
law 26108
subst 26070 26066 26002 26107 26109
+ 6381 9192
+ 1069 25596
= 26111 26112
spec 26094 64 26095
spec 26113 25993 26114
subst 26065 26067 26003 26110 26115
refl 26061
law 26117
subst 26064 26060 26003 26116 26118
+ 25919 1
+ 17 25596
= 26120 26121
spec 20329 929 20330
spec 26122 25994 26123
subst 25999 26061 26004 26119 26124
subst 25999 26004 25917 26059 26125
* 51 25584
* 25986 25584
+ 26127 26128
* 51 25919
* 25989 25919
+ 26130 26131
= 26132 1
+ 25584 26128
+ 25919 26131
= 26135 26120
= 26131 1
+ 25527 25529
+ 25873 26138
+ 25547 25549
+ 25875 26140
= 26141 1
+ 7868 26138
+ 64 26143
+ 8666 26140
+ 1069 26145
= 26146 9192
+ 8666 25567
+ 25547 25574
= 26148 26149
+ 25634 1
+ 5 26151
= 25637 26152
all 26153
spec 34 7868 3384
spec 26154 25527 26155
spec 26150 25529 26156
refl 26144
law 26158
subst 26147 26143 25993 26157 26159
spec 25878 26138 25879
subst 26142 26144 25994 26160 26161
* 2246 25584
+ 25883 26163
* 5 25919
* 4464 25919
+ 26165 26166
= 26167 1
+ 25873 26163
+ 25875 26166
= 26170 25876
= 26166 1
* 2246 5
* 2246 929
+ 26173 26174
* 4464 17
* 4464 6381
+ 26176 26177
= 26178 1
+ 25527 26174
+ 25547 26177
= 26181 25567
= 26177 1
* 127 929
* 1 26184
* 142 6381
* 5 26186
= 26187 59
= 26186 1
* 378 127
* 751 142
= 26191 3787
refl 26190
law 26193
subst 26192 378 929 7516 26194
= 1 26191
* 142 268
= 7810 26197
spec 11488 17 11489
spec 26198 127 26199
subst 26196 26190 26184 26200 26194
subst 26189 26190 25755 26195 26201
subst 26189 25755 25528 25760 26202
refl 26185
law 26204
subst 26188 26184 25528 26203 26205
spec 11477 929 11478
subst 26183 26185 25529 26206 26207
refl 26180
law 26209
subst 26182 26174 25529 26208 26210
+ 1 26177
= 26178 26212
= 26176 1
* 1 163
* 5 161
= 26216 59
refl 26215
law 26218
subst 26217 163 7872 8608 26219
spec 11477 5 11478
subst 26214 26215 25527 26220 26221
refl 26175
law 26223
subst 26213 26173 25527 26222 26224
subst 26179 26180 26138 26211 26225
* 4464 25
+ 26176 11475
= 26227 26228
* 1787 8
* 1787 5
+ 26231 8686
= 26230 26232
all 26233
spec 74 2246 3384
spec 26234 5 26235
spec 26229 929 26236
subst 26172 26175 26138 26226 26237
refl 26169
law 26239
subst 26171 26163 26138 26238 26240
+ 1 26166
= 26167 26242
refl 26164
law 26244
subst 26243 25883 25873 25888 26245
subst 26168 26169 26139 26241 26246
* 25989 1
+ 59 11475
= 26248 26249
spec 79 2246 25028
spec 26250 25584 26251
subst 26137 26164 26139 26247 26252
subst 26137 26139 25994 26162 26253
refl 26134
law 26255
subst 26136 26128 25994 26254 26256
+ 1 26131
= 26132 26258
= 26130 1
* 51 929
+ 1952 26261
* 51 6381
+ 4468 26263
= 26264 1
+ 5 26261
+ 17 26263
= 26267 25
spec 56 929 3384
refl 26266
law 26270
subst 26268 26261 929 26269 26271
+ 1 26263
= 26264 26273
refl 26262
law 26275
subst 26274 1952 5 4523 26276
subst 26265 26266 25584 26272 26277
* 51 25
+ 4468 55
= 26279 26280
spec 20058 5 20059
spec 26281 929 26282
subst 26260 26262 25584 26278 26283
refl 26129
law 26285
subst 26259 26127 25584 26284 26286
subst 26133 26134 25995 26257 26287
* 25990 1
+ 55 26248
= 26289 26290
spec 19740 25986 19741
spec 26291 25584 26292
subst 25992 26129 25995 26288 26293
subst 25992 25995 25917 26126 26294
* 25987 475
* 25990 752
= 26297 26289
refl 26296
law 26299
subst 26298 475 25584 25895 26300
* 1 752
= 25524 26302
= 696 1
+ 25986 51
+ 25989 51
= 26306 1
+ 51 2246
+ 1 26308
+ 5 246
= 26310 20001
spec 34 1 3384
spec 33 51 26312
spec 26311 2246 26313
+ 2246 51
+ 1 26315
+ 4464 51
+ 5 26317
= 26318 8
+ 4464 1
+ 1 4464
= 26320 26321
spec 15 2246 3384
spec 26322 51 26323
refl 26316
law 26325
subst 26319 26315 26308 26324 26326
+ 25989 1
+ 5 26320
= 26328 26329
spec 22 2246 24907
spec 26330 51 26331
subst 26307 26316 26309 26327 26332
subst 26307 26309 25987 26314 26333
s 25986
= 1 26306
+ 25986 0
s 26337
+ 25989 0
s 26339
= 26340 208
add0 25986
law 26342
refl 26338
law 26344
subst 26341 26337 25986 26343 26345
addS 25986 0
law 26347
subst 26307 26338 26335 26346 26348
refl 26305
law 26350
subst 26336 26305 26335 26349 26351
= 696 208
= 598 1
* 3939 1
* 11567 5
= 26356 1
+ 55 268
+ 1952 761
= 26359 1
+ 1 268
+ 5 761
= 26362 8
refl 26361
law 26364
subst 26363 268 2246 7892 26365
+ 1 761
= 26359 26367
refl 26358
law 26369
subst 26368 55 1 6380 26370
subst 26360 26361 25986 26366 26371
spec 19736 1 19742
subst 26357 26358 25986 26372 26373
= 598 64
refl 318
law 26376
subst 26375 313 3939 19762 26377
subst 26354 26355 25986 26374 26378
refl 474
law 26380
subst 26353 318 25986 26379 26381
subst 26304 26335 26305 26352 26382
subst 26304 26305 25987 26334 26383
refl 476
law 26385
subst 26303 474 25987 26384 26386
subst 25985 26296 25988 26301 26387
subst 25985 25988 25917 26295 26388
refl 477
law 26390
subst 25984 476 25917 26389 26391
subst 25526 25918 25535 25983 26392
subst 25526 25535 481 25913 26393
gen 26394
gen 26395
gen 26396
gen 26397
mp 486 25523 26398
intro 26399
imp 453 24388
all 26401
imp 26402 89
all 26403
imp 26404 89
imp 219 26405
all 26406
spec 26406 1 3384
mp 107 26408 19490
intro 26409
imp 317 24388
all 26411
imp 26412 89
all 26413
imp 26414 89
imp 409 26415
imp 26406 26416
all 26417
imp 2824 464
all 26419
imp 26420 89
all 26421
imp 26422 89
imp 112 26423
ind 26406
s 22572
* 26426 1
* 333 0
s 26428
= 26427 26429
imp 26430 89
all 26431
imp 26432 89
imp 2824 26433
all 26434
spec 26421 0 3384
imp 112 201
imp 1970 26437
spec 14662 0 14663
spec 26438 1 26439
mp 2824 26440 3384
mp 112 26441 6287
mp 195 20560 26442
intro 26443
dne 26444
intro 26445
gen 26446
mp 26435 26436 26447
intro 26448
intro 26449
mp 26424 26425 26450
spec 23650 5 23651
mp 117 26452 23653
mp 409 26453 3384
mp 219 3384 26454
* 21319 17
s 26456
= 24396 26457
imp 26458 89
all 26459
imp 26460 89
imp 14153 26461
all 26462
imp 26463 89
all 26464
imp 26465 89
* 414 5
= 26467 24570
imp 26468 89
all 26469
imp 26470 89
imp 26471 89
all 26472
* 544 5
= 26474 24581
imp 26475 89
all 26476
imp 26477 89
imp 26478 89
all 26479
imp 26480 89
imp 786 26481
imp 18945 26482
imp 23317 26483
imp 3260 26484
imp 5440 5504
imp 259 26486
all 26487
* 715 5
s 24606
= 26489 26490
imp 26491 89
all 26492
imp 26493 89
imp 26494 89
all 26495
imp 26496 89
imp 409 26497
imp 15495 26498
imp 26488 26499
imp 4698 26500
all 26501
imp 393 5862
imp 259 26503
all 26504
* 2008 5
* 1043 1
s 26507
= 26506 26508
imp 26509 89
all 26510
imp 26511 89
imp 26512 89
all 26513
imp 26514 89
imp 409 26515
imp 405 26516
imp 26505 26517
imp 4750 26518
all 26519
all 26520
spec 430 127 3384
spec 26521 17 26522
spec 26502 17 26523
spec 26485 5 26524
mp 389 26525 3384
mp 401 26526 3384
mp 13913 26527 13915
mp 2029 26528 3384
* 24692 17
s 26530
= 24718 26531
imp 26532 89
all 26533
imp 26534 89
imp 14197 26535
all 26536
imp 26537 89
all 26538
imp 26539 89
* 14155 1
* 23539 17
s 26542
= 26541 26543
imp 26544 89
all 26545
imp 26546 89
imp 14647 26547
all 26548
imp 26549 89
all 26550
imp 26551 89
* 142 26531
+ 26553 17
* 24692 26554
s 26555
= 24718 26556
imp 26557 89
all 26558
imp 26559 89
imp 14197 26560
all 26561
* 17 24570
+ 26563 1
spec 26550 26564 3384
* 2008 1
= 26566 5
imp 26567 89
all 26568
imp 26569 89
s 24792
* 24445 26571
* 127 26571
+ 26573 5
* 21319 26574
s 26575
= 1 26556
* 24692 1
s 26578
* 142 26579
+ 26580 1
* 24692 26581
s 26582
* 24694 26579
= 26583 26584
* 23539 1
s 26586
* 5 26587
+ 26588 1
* 23539 26589
s 26590
* 23539 5
s 26592
* 26593 26587
= 26591 26594
all 26595
spec 441 21319 3384
spec 26596 127 26597
spec 26585 5 26598
refl 26576
law 26600
subst 26577 26576 26572 26599 26601
imp 3506 89
* 24694 26531
= 24718 26604
imp 26605 89
all 26606
imp 26607 89
* 23539 394
s 26609
= 26566 26610
imp 26611 89
all 26612
imp 26613 89
* 26610 5
= 26566 26615
imp 26616 89
all 26617
imp 26618 89
imp 26614 26619
= 24651 17
imp 26621 89
all 26622
imp 26623 89
= 24651 69
imp 26625 89
all 26626
imp 26627 89
imp 26624 26628
all 26629
* 208 542
s 26631
spec 279 26632 3384
spec 26630 24445 26633
spec 26620 26571 26634
= 26541 26610
imp 26636 89
all 26637
imp 26638 89
imp 8482 26639
spec 26640 1 3384
spec 224 142 19168
spec 281 142 15501
mp 14197 26643 3384
mp 5408 26642 26644
mp 26603 26645 3384
mp 760 26641 26646
mp 24722 26635 26647
mp 26608 3384 26648
intro 26649
* 23539 127
s 26651
* 26610 26652
= 26541 26653
imp 26654 89
all 26655
imp 26656 89
subst 1205 1 142 3384 3715
* 2078 720
s 26659
* 26660 1
= 26661 5
imp 26662 89
all 26663
imp 26664 89
* 26571 24445
= 1 26604
* 24694 1
* 1 24694
= 26668 26669
spec 66 24445 3384
spec 26670 26571 26671
refl 26572
law 26673
subst 26667 26572 26666 26672 26674
* 13497 1
= 26676 26531
imp 26677 89
all 26678
imp 26679 89
= 26661 26652
imp 26681 89
all 26682
imp 26683 89
* 26652 5
= 26661 26685
imp 26686 89
all 26687
imp 26688 89
imp 26684 26689
* 2470 896
s 26691
* 26692 1
= 26693 17
imp 26694 89
all 26695
imp 26696 89
= 26693 69
imp 26698 89
all 26699
imp 26700 89
imp 26697 26701
all 26702
spec 279 13468 3384
spec 26703 26571 26704
spec 26690 24445 26705
* 13468 17
= 26707 26571
spec 26678 17 3384
mp 26708 26709 3384
intro 26710
mp 26680 26706 26711
subst 26665 26666 26572 26675 26712
subst 26657 142 1 26658 26713
mp 26608 3384 26714
intro 26715
mp 26603 26650 26716
intro 26717
dne 26718
subst 26570 26572 26576 26602 26719
intro 26720
gen 26721
mp 26562 26565 26722
intro 26723
mp 26552 3384 26724
intro 26725
gen 26726
mp 26470 3384 26727
intro 26728
dne 26729
mp 26540 3384 26730
intro 26731
gen 26732
mp 26473 26529 26733
intro 26734
dne 26735
mp 26466 3384 26736
intro 26737
gen 26738
mp 26404 26455 26739
intro 26740
dne 26741
intro 26742
intro 26743
gen 26744
mp 26418 26451 26745
mp 26407 26410 26746
intro 26747
intro 26748
gen 26749
gen 26750
mp 473 26400 26751
intro 26752
* 17 19538
+ 26754 5
* 127 26755
s 26756
= 26757 1
* 5 1361
* 1 26759
+ 2552 1069
+ 26760 26761
+ 51 26762
s 378
* 26764 19538
= 1 26765
= 26765 1
+ 51 1069
+ 51 2552
* 26768 26769
+ 51 929
* 26771 19572
= 26772 1
+ 26760 1069
+ 26769 26774
* 5 25528
+ 26776 929
+ 19572 26777
= 26778 1
+ 2552 26774
+ 51 26780
+ 7872 26777
+ 51 26782
= 26783 246
+ 26776 1
+ 7872 26785
+ 7872 1
+ 26776 26787
= 26786 26788
+ 945 8
+ 5 19576
= 26790 26791
all 26792
spec 34 2552 3384
spec 26793 26760 26794
spec 26789 1069 26795
refl 26781
law 26797
subst 26784 26780 26762 26796 26798
+ 19572 1
+ 51 26787
= 26800 26801
spec 20003 2552 20004
spec 26802 26774 26803
subst 26779 26781 26763 26799 26804
* 51 26769
* 1069 26769
+ 26806 26807
* 51 19572
* 929 19572
+ 26809 26810
= 26811 1
+ 26769 26807
+ 19572 26810
= 26814 26800
= 26810 1
+ 1069 26760
+ 1 929
= 930 26818
spec 15 1069 3384
spec 26819 26760 26820
* 1069 2552
+ 25818 26822
* 929 51
* 929 7872
+ 26824 26825
= 26826 1
+ 1069 26822
+ 929 26825
= 26829 930
= 26825 1
* 1 1361
* 5 26832
* 5 18782
* 17 26834
= 26835 1
* 64 1361
spec 6960 1361 6962
* 59 1361
* 69 18782
* 1 18782
= 26840 26841
refl 26839
law 26843
subst 26842 59 64 6978 26844
= 1 26840
spec 84 1361 6999
subst 26846 26839 26833 26847 26844
subst 26836 26839 26837 26845 26848
subst 26836 26837 26760 26838 26849
* 17 2552
* 5 26851
* 127 7872
* 17 26853
= 26854 70
= 26853 1
* 2552 17
spec 7875 17 7876
* 70 17
* 163 127
= 26860 2246
refl 26859
law 26862
subst 26861 70 2552 7878 26863
= 1 26860
spec 5939 17 7885
subst 26865 26859 26851 26866 26863
subst 26856 26859 26857 26864 26867
subst 26856 26857 26832 26858 26868
refl 26852
law 26870
subst 26855 26851 26832 26869 26871
spec 5936 2552 5942
subst 26831 26852 26833 26872 26873
subst 26831 26833 26760 26850 26874
refl 26828
law 26876
subst 26830 26822 26760 26875 26877
+ 1 26825
= 26826 26879
spec 53 1069 3384
refl 26823
law 26882
subst 26880 25818 1069 26881 26883
subst 26827 26828 26817 26878 26884
* 929 246
+ 26824 5934
= 26886 26887
* 6381 8
+ 7860 7803
= 26889 26890
all 26891
spec 74 1069 3384
spec 26892 51 26893
spec 26888 2552 26894
subst 26816 26823 26817 26885 26895
subst 26816 26817 26774 26821 26896
refl 26813
law 26898
subst 26815 26807 26774 26897 26899
+ 1 26810
= 26811 26901
= 26809 1
* 51 2552
+ 1233 26904
* 51 7872
+ 1233 26906
= 26907 1
+ 51 26904
+ 51 26906
= 26910 246
spec 56 2552 3384
refl 26909
law 26913
subst 26911 26904 2552 26912 26914
+ 1 26906
= 26907 26916
refl 26905
law 26918
subst 26917 1233 51 6478 26919
subst 26908 26909 26769 26915 26920
spec 20054 2552 20060
subst 26903 26905 26769 26921 26922
refl 26808
law 26924
subst 26902 26806 26769 26923 26925
subst 26812 26813 26775 26900 26926
* 26771 1
+ 55 5934
= 26928 26929
spec 19740 1069 19741
spec 26930 26769 26931
subst 26773 26808 26775 26927 26932
subst 26773 26775 26763 26805 26933
* 26768 432
* 26771 19538
= 26936 26928
= 19538 1
+ 2552 51
+ 1 7872
= 26787 26940
spec 15 2552 3384
spec 26941 51 26942
s 2552
= 1 19575
= 19575 1
+ 2552 0
s 26947
= 19591 208
add0 2552
law 26950
refl 26948
law 26952
subst 26949 26947 2552 26951 26953
addS 2552 0
law 26955
subst 26946 26948 26944 26954 26956
refl 26939
law 26958
subst 26945 26939 26944 26957 26959
= 19538 208
refl 432
law 26962
subst 26961 70 2552 7878 26963
subst 26938 26944 26939 26960 26964
subst 26938 26939 26769 26943 26965
refl 26935
law 26967
subst 26937 432 26769 26966 26968
* 1 19538
= 26765 26970
= 26764 1
+ 1069 51
spec 26819 51 26820
+ 929 51
= 1 26975
= 26975 1
+ 1069 0
s 26978
+ 929 0
s 26980
= 26981 208
add0 1069
law 26983
refl 26979
law 26985
subst 26982 26978 1069 26984 26986
addS 1069 0
law 26988
subst 26977 26979 1070 26987 26989
refl 26973
law 26991
subst 26976 26973 1070 26990 26992
= 26764 208
refl 437
law 26995
subst 26994 69 1069 5949 26996
subst 26972 1070 26973 26993 26997
subst 26972 26973 26768 26974 26998
refl 438
law 27000
subst 26971 437 26768 26999 27001
subst 26767 26935 26770 26969 27002
subst 26767 26770 26763 26934 27003
subst 26766 438 26763 27004 27001
+ 26762 51
+ 7872 929
+ 26776 27007
+ 27008 51
= 27009 1
+ 51 26761
+ 26760 27011
+ 26776 246
+ 51 26785
= 27013 27014
* 17 25548
+ 27016 8
+ 27016 1
+ 5 27018
= 27017 27019
all 27020
spec 34 26760 3384
spec 27021 51 27022
spec 27015 26761 27023
+ 26761 51
+ 26760 27025
+ 27007 51
+ 26776 27027
= 27028 26785
= 27027 1
+ 2552 26768
+ 7872 246
= 27032 26801
spec 26793 51 26794
spec 27033 1069 27034
+ 2552 26973
+ 7872 26975
= 27037 26787
refl 27036
law 27039
subst 27038 26973 26768 26974 27040
+ 27007 1
+ 7872 930
= 27042 27043
+ 945 5
+ 27045 1
= 27046 26790
all 27047
spec 23 2552 3384
spec 27048 1069 27049
spec 27044 51 27050
subst 27030 27036 27031 27041 27051
subst 27030 27031 27011 27035 27052
refl 27026
law 27054
subst 27029 27025 27011 27053 27055
+ 27008 1
+ 26776 27042
= 27057 27058
+ 27016 5
+ 27060 1
= 27061 27017
all 27062
spec 23 26760 3384
spec 27063 26761 27064
spec 27059 51 27065
subst 27010 27026 27012 27056 27066
subst 27010 27012 26763 27024 27067
s 26762
= 1 27009
+ 26762 0
s 27071
+ 27008 0
s 27073
= 27074 208
add0 26762
law 27076
refl 27072
law 27078
subst 27075 27071 26762 27077 27079
addS 26762 0
law 27081
subst 27010 27072 27069 27080 27082
refl 27006
law 27084
subst 27070 27006 27069 27083 27085
= 26757 208
= 26756 1
* 1 1069
+ 27089 5
+ 1 27090
* 17 27091
* 5 929
+ 27093 17
+ 5 27094
* 127 27095
= 27096 1
* 17 27090
+ 70 27098
* 127 27094
+ 163 27100
= 27101 1
+ 2552 27098
+ 7872 27100
= 27104 26787
= 27100 1
* 17 27089
+ 27107 69
* 127 27093
+ 27109 378
= 27110 1
+ 26760 69
+ 26776 378
= 27113 26785
refl 27112
law 27115
subst 27114 69 1069 5949 27116
+ 1 378
= 27110 27118
= 27109 1
* 17 1069
* 1 27121
* 5 26184
= 27123 59
= 26184 1
* 1069 17
spec 5936 17 5942
* 69 17
= 26190 2246
refl 27128
law 27130
subst 27129 69 1069 5949 27131
= 1 26190
spec 5955 17 5961
subst 27133 27128 27121 27134 27131
subst 27125 27128 27126 27132 27135
subst 27125 27126 26759 27127 27136
refl 27122
law 27138
subst 27124 27121 26759 27137 27139
* 2552 1069
spec 7875 1069 7876
* 70 1069
* 163 929
= 27144 7868
refl 27143
law 27146
subst 27145 70 2552 7878 27147
= 1 27144
spec 5939 1069 7885
subst 27149 27143 27107 27150 27147
subst 27120 27143 27141 27148 27151
subst 27120 27141 27122 27142 27152
subst 27120 27122 26760 27140 27153
refl 27108
law 27155
subst 27119 27107 26760 27154 27156
subst 27111 27112 26774 27117 27157
+ 27093 1
* 127 27159
+ 27109 268
= 27160 27161
spec 25733 27089 25734
spec 27162 5 27163
subst 27106 27108 26774 27158 27164
refl 27103
law 27166
subst 27105 27098 26774 27165 27167
+ 1 27100
= 27101 27169
refl 27099
law 27171
subst 27170 70 2552 7878 27172
subst 27102 27103 26780 27168 27173
spec 25733 1 25734
spec 24971 27090 27175
subst 27097 27099 26780 27174 27176
subst 27097 26780 26762 26796 27177
= 26756 268
= 26755 1
+ 27090 1
+ 27094 5
= 27182 1
+ 27089 13
+ 27093 8
+ 5 27159
= 27185 27186
* 17 6381
+ 27188 8
+ 27188 1
+ 5 27190
= 27189 27191
all 27192
spec 34 27089 3384
spec 27193 1 27194
spec 27187 5 27195
+ 27089 8
+ 27093 18
= 27198 27159
refl 27197
law 27200
subst 27199 8 13 17573 27201
+ 27094 1
+ 27093 25
= 27203 27204
+ 27188 5
+ 27206 1
= 27207 27189
all 27208
spec 23 27089 3384
spec 27209 5 27210
spec 27205 1 27211
subst 27183 27197 27184 27202 27212
subst 27183 27184 27091 27196 27213
= 26755 13
= 26754 1
* 5 26769
* 17 19572
= 27218 1
+ 5 27089
spec 4503 27089 4504
* 5 2552
+ 3066 27222
* 17 7872
+ 14914 27224
= 27225 1
+ 5 27222
+ 17 27224
= 27228 25
= 27224 1
* 64 17
spec 6960 17 6962
* 59 17
* 69 127
= 27234 2246
refl 27233
law 27236
subst 27235 59 64 6978 27237
= 1 27234
spec 84 17 6999
subst 27239 27233 27222 27240 27237
subst 27230 27233 27231 27238 27241
subst 27230 27231 27089 27232 27242
refl 27227
law 27244
subst 27229 27222 27089 27243 27245
+ 1 27224
= 27225 27247
refl 27223
law 27249
subst 27248 3066 5 11341 27250
subst 27226 27227 27220 27246 27251
spec 24987 2552 24988
subst 27219 27223 27220 27252 27253
subst 27219 27220 27090 27221 27254
= 26754 70
refl 433
law 27257
subst 27256 432 26769 26966 27258
subst 27216 27217 27090 27255 27259
refl 434
law 27261
subst 27215 433 27090 27260 27262
subst 27180 27181 27091 27214 27263
refl 435
law 27265
subst 27179 434 27091 27264 27266
subst 27088 27092 26762 27178 27267
refl 436
law 27269
subst 27087 435 26762 27268 27270
subst 26758 27069 27006 27086 27271
subst 26758 27006 26763 27068 27272
subst 26758 26763 438 27005 27273
gen 27274
gen 27275
gen 27276
mp 442 26753 27277
intro 27278
* 878 5
* 13468 1
s 27281
= 27280 27282
imp 27283 89
all 27284
imp 27285 89
imp 27286 89
all 27287
imp 27288 89
= 58 394
imp 27290 89
all 27291
spec 23316 208 3384
spec 250 1 3384
mp 250 27293 27294
spec 15508 127 15509
+ 208 5
= 27297 17
spec 451 5 3384
+ 6 17
= 27300 1
+ 51 13
+ 183 5
= 1 27303
= 27303 1
+ 3937 5
= 27306 1
+ 51 18
= 27308 246
refl 20001
law 27310
subst 27309 8 13 17573 27311
spec 20416 1 20417
subst 27307 20001 27302 27312 27313
= 27303 13
refl 7
law 27316
subst 27315 6 4499 4530 27317
subst 27305 20000 27302 27314 27318
subst 27304 7 27302 27319 27317
+ 246 5
spec 20002 5 20005
= 27300 42
refl 27297
law 27324
subst 27323 208 246 19458 27325
subst 27301 27321 27302 27322 27326
subst 27301 27302 7 27320 27327
subst 27301 7 17 3384 27328
mp 27298 27299 27329
intro 27330
mp 453 27296 27331
mp 18849 27332 3384
mp 786 27295 27333
* 13873 5
s 26676
= 27335 27336
imp 27337 89
all 27338
imp 27339 89
imp 27340 89
all 27341
imp 27342 89
* 878 1
* 877 877
* 877 27345
s 27346
= 27344 27347
imp 27348 89
all 27349
= 246 877
imp 27351 89
all 27352
imp 27353 89
spec 376 410 3384
= 246 598
imp 27356 89
all 27357
imp 27358 89
imp 259 27359
imp 22533 27360
spec 266 183 3384
spec 27361 394 27362
mp 22529 27363 24548
mp 4698 27364 3384
mp 27354 27355 27365
* 21304 5
s 26661
= 27367 27368
imp 27369 89
all 27370
imp 27371 89
imp 27372 89
all 27373
imp 27374 89
* 591 13872
* 19107 27376
+ 27377 5
* 13873 27378
= 27379 27336
imp 27380 89
all 27381
imp 27382 89
* 313 877
* 3085 27384
+ 27385 1
spec 27373 27386 3384
* 878 27386
* 13468 27385
s 27389
= 27388 27390
spec 27381 27385 3384
= 27379 1
* 878 27385
+ 27394 27344
* 13873 27377
+ 27396 27335
= 27397 1
+ 27394 27347
* 13872 13872
* 13872 27400
s 27401
+ 27396 27402
= 27403 1
* 543 27385
s 27405
+ 27394 27406
* 913 27377
s 27408
+ 27396 27409
= 27410 1
+ 878 543
* 27412 27385
s 27413
+ 13873 913
* 27415 27377
s 27416
* 1 27377
s 27418
= 27417 27419
= 1 13497
= 13497 1
+ 313 183
* 27423 542
s 27424
+ 591 313
* 27426 549
s 27427
= 27428 1
+ 877 543
s 27430
= 1 27415
+ 13873 1
+ 13872 1
s 27434
= 27433 27435
spec 11 877 3384
spec 27436 543 27437
refl 27412
law 27439
subst 27432 27412 27431 27438 27440
= 27428 208
* 27426 1
+ 601 318
= 27443 27444
+ 593 5
* 27446 1
+ 23852 59
= 27447 27448
all 27449
spec 80 313 3384
spec 27450 183 27451
spec 27445 542 27452
refl 27425
law 27454
subst 27442 27424 27430 27453 27455
subst 27429 27431 27412 27441 27456
s 6727
= 13497 27458
+ 313 17
s 27460
= 1 27426
addS 313 17
law 27463
refl 27423
law 27465
subst 27462 27423 27461 27464 27466
= 593 208
+ 591 127
= 1 27469
refl 27460
law 27471
subst 27470 27460 142 3384 27472
refl 591
law 27474
subst 27468 142 27460 27473 27475
subst 25114 27461 27423 27467 27476
refl 13468
law 27478
subst 27459 591 27423 27477 27479
subst 27422 27425 27412 27457 27480
subst 27421 13468 27412 27481 27479
refl 27414
law 27483
subst 27420 27412 13468 27482 27484
+ 27394 27405
s 27486
+ 27396 27408
s 27488
= 27489 208
= 1 27416
* 27415 1
* 13873 1
* 913 1
+ 27493 27494
= 27492 27495
+ 21304 5
* 27497 1
* 21304 1
+ 27499 59
= 27498 27500
all 27501
spec 80 878 3384
spec 27502 543 27503
spec 27496 27385 27504
refl 27413
law 27506
subst 27491 27413 27486 27505 27507
refl 27487
law 27509
subst 27490 27486 27413 27508 27510
addS 27394 27405
law 27512
subst 27411 27487 27414 27511 27513
subst 27411 27414 27390 27485 27514
+ 27396 208
= 27403 27516
= 1 27408
= 27408 1
* 183 3085
* 542 27384
* 27520 27521
* 549 27376
* 1 27523
= 27524 27401
* 313 19107
= 1 27526
= 27526 1
* 313 22584
* 591 19098
= 27530 601
refl 27529
law 27532
subst 27531 22584 542 3384 27533
+ 27093 7872
+ 1069 27535
+ 5 27536
= 1 27530
= 27530 1
+ 5 1069
* 3939 27540
* 11567 25530
= 27542 1
+ 27540 27535
+ 25530 1
+ 17 930
= 27545 27546
spec 20329 1069 20330
spec 27547 27535 27548
* 51 27540
* 127 27540
+ 27550 27551
* 51 25530
* 142 25530
+ 27553 27554
= 27555 1
+ 27540 27551
+ 25530 27554
= 27558 27545
= 27554 1
+ 7872 27093
spec 19578 27093 19579
* 127 1069
+ 163 27563
* 142 929
+ 161 27565
= 27566 1
+ 7872 27563
+ 945 27565
= 27569 19576
= 27565 1
* 5 378
* 17 751
= 27573 70
refl 27572
law 27575
subst 27574 378 929 7516 27576
* 7872 17
spec 8671 17 8672
* 163 17
* 161 127
= 27581 2246
refl 27580
law 27583
subst 27582 163 7872 8608 27584
= 1 27581
spec 15298 17 15299
subst 27586 27580 27563 27587 27584
subst 27571 27580 27578 27585 27588
subst 27571 27578 27572 27579 27589
subst 27571 27572 27093 27577 27590
refl 27568
law 27592
subst 27570 27563 27093 27591 27593
+ 1 27565
= 27566 27595
refl 27564
law 27597
subst 27596 163 7872 8608 27598
subst 27567 27568 27561 27594 27599
* 142 25
+ 161 1620
= 27601 27602
* 394 8
+ 1586 1588
= 27604 27605
all 27606
spec 74 127 3384
spec 27607 5 27608
spec 27603 1069 27609
subst 27560 27564 27561 27600 27610
subst 27560 27561 27535 27562 27611
refl 27557
law 27613
subst 27559 27551 27535 27612 27614
+ 1 27554
= 27555 27616
= 27553 1
* 51 1069
+ 1952 27619
+ 4468 26261
= 27621 1
+ 5 27619
+ 17 26261
= 27624 25
spec 56 1069 3384
refl 27623
law 27627
subst 27625 27619 1069 27626 27628
+ 1 26261
= 27621 27630
refl 27620
law 27632
subst 27631 1952 5 4523 27633
subst 27622 27623 27540 27629 27634
spec 26281 1069 26282
subst 27618 27620 27540 27635 27636
refl 27552
law 27638
subst 27617 27550 27540 27637 27639
subst 27556 27557 27544 27615 27640
spec 19736 27540 19742
subst 27543 27552 27544 27641 27642
subst 27543 27544 27537 27549 27643
* 3939 22584
* 11567 19098
= 27646 19734
= 19098 1
* 3937 5
* 3939 17
= 27650 1
+ 1952 69
+ 4468 378
= 27653 1
+ 5 69
+ 17 378
= 27656 25
refl 27655
law 27658
subst 27657 69 1069 5949 27659
= 27653 27118
refl 27652
law 27662
subst 27661 1952 5 4523 27663
subst 27654 27655 27540 27660 27664
= 26355 26358
spec 19740 17 19741
spec 27666 5 27667
subst 27651 27652 27540 27665 27668
= 19098 2552
refl 22584
law 27671
subst 27670 183 3937 4007 27672
subst 27648 27649 27540 27669 27673
refl 27645
law 27675
subst 27647 22584 27540 27674 27676
* 1 19098
= 27530 27678
subst 27679 313 3939 19762 27533
subst 27539 27645 27541 27677 27680
subst 27539 27541 27537 27644 27681
subst 27538 27529 27537 27682 27533
* 3937 19713
+ 17 945
* 3939 27685
= 27686 1
+ 1069 27093
+ 19713 27688
+ 929 27188
+ 27685 27690
= 27691 1
+ 7872 27688
+ 5 27693
+ 945 27690
+ 17 27695
= 27696 25
= 27695 1
+ 1069 27561
+ 945 27188
+ 929 27700
= 27701 930
refl 27699
law 27703
subst 27702 27561 27535 27562 27704
+ 945 930
+ 929 19576
= 27706 27707
+ 2086 8
+ 2086 1
+ 5 27710
= 27709 27711
all 27712
spec 34 7872 3384
spec 27713 1069 27714
spec 27708 27093 27715
subst 27698 27699 27536 27705 27716
refl 27694
law 27718
subst 27697 27693 27536 27717 27719
+ 27685 1
+ 17 19576
= 27721 27722
spec 20329 7872 20330
spec 27723 27688 27724
subst 27692 27694 27537 27720 27725
* 51 19713
* 17 19713
+ 27727 27728
* 51 27685
* 127 27685
+ 27730 27731
= 27732 1
+ 19713 27728
+ 27685 27731
= 27735 27721
= 27731 1
+ 69 27224
* 127 945
+ 378 27739
= 27740 1
+ 1069 27224
+ 929 27739
= 27743 930
= 27739 1
* 1069 127
spec 5936 127 5942
* 378 142
= 27748 3787
refl 27234
law 27750
subst 27749 69 1069 5949 27751
= 1 27748
spec 5955 127 5961
subst 27753 27234 27224 27754 27751
subst 27745 27234 27746 27752 27755
subst 27745 27746 27093 27747 27756
refl 27742
law 27758
subst 27744 27224 27093 27757 27759
+ 1 27739
= 27740 27761
refl 27738
law 27763
subst 27762 69 1069 5949 27764
subst 27741 27742 27688 27760 27765
* 127 25
+ 378 268
= 27767 27768
spec 25733 5 25734
spec 27769 7872 27770
subst 27737 27738 27688 27766 27771
refl 27734
law 27773
subst 27736 27728 27688 27772 27774
+ 1 27731
= 27732 27776
= 27730 1
+ 1952 26906
* 51 945
+ 4468 27780
= 27781 1
+ 5 26906
+ 17 27780
= 27784 25
spec 56 7872 3384
refl 27783
law 27787
subst 27785 26906 7872 27786 27788
+ 1 27780
= 27781 27790
refl 27779
law 27792
subst 27791 1952 5 4523 27793
subst 27782 27783 19713 27789 27794
spec 26281 7872 26282
subst 27778 27779 19713 27795 27796
refl 27729
law 27798
subst 27777 27727 19713 27797 27799
subst 27733 27734 27689 27775 27800
spec 27666 19713 27667
subst 27687 27729 27689 27801 27802
subst 27687 27689 27537 27726 27803
* 3937 3085
* 3939 19107
= 27806 26355
refl 27805
law 27808
subst 27807 3085 19713 19766 27809
* 1 19107
= 27526 27811
refl 27520
law 27813
subst 27812 183 3937 4007 27814
subst 27528 27805 27684 27810 27815
subst 27528 27684 27537 27804 27816
subst 27528 27537 27529 27683 27817
subst 27528 27529 877 27534 27818
subst 27527 27520 877 27819 27814
* 13872 1
= 27821 27401
= 1 27523
= 27523 1
* 542 313
* 27825 877
* 549 591
* 27827 13872
* 1 13872
= 27828 27829
spec 6968 313 6969
refl 27826
law 27832
subst 27830 27825 877 27831 27833
= 1 27828
* 27827 1
* 549 601
= 27836 27837
spec 7037 313 7038
spec 27838 877 27839
subst 27835 27826 27521 27840 27833
subst 27824 27826 27345 27834 27841
refl 27521
law 27843
subst 27823 27521 27345 27842 27844
refl 27346
law 27846
subst 27822 27345 27521 27845 27847
subst 27525 877 27520 27820 27848
* 19107 1
* 913 27850
* 27526 6967
= 27851 27852
* 13452 59
* 598 5970
= 27854 27855
all 27856
* 11912 59
* 2219 70
= 27858 27859
all 27860
all 27861
spec 384 183 3384
spec 27862 542 27863
spec 27857 3085 27864
spec 27853 27384 27865
subst 27519 27522 27346 27849 27866
refl 27405
law 27868
subst 27518 27405 27346 27867 27869
refl 27399
law 27871
subst 27517 27346 27405 27870 27872
subst 27404 27407 27390 27515 27873
+ 27396 1
= 27397 27875
refl 27395
law 27877
subst 27876 27344 27347 3384 27878
subst 27398 27399 27390 27874 27879
+ 27377 1
* 13873 27881
+ 27396 27493
= 27882 27883
* 21304 8
+ 27367 27499
= 27885 27886
all 27887
spec 74 878 3384
spec 27888 27385 27889
spec 27884 1 27890
subst 27393 27395 27390 27880 27891
mp 27391 27392 27892
intro 27893
mp 27383 27387 27894
intro 27895
mp 27375 3384 27896
intro 27897
gen 27898
mp 27350 27366 27899
intro 27900
dne 27901
mp 27343 3384 27902
intro 27903
gen 27904
mp 27292 27334 27905
intro 27906
dne 27907
mp 27289 3384 27908
intro 27909
gen 27910
mp 408 3384 27911
intro 27912
dne 27913
intro 27914
intro 27915
intro 27916
intro 27917
gen 27918
gen 27919
gen 27920
gen 27921
mp 431 27279 27922
intro 27923
* 751 69
= 27925 1
* 127 83
* 127 69
* 142 27928
= 27929 1
* 127 6959
* 161 163
= 1 27932
spec 15298 70 15299
refl 380
law 27935
subst 27933 380 27931 27934 27936
= 27929 1620
= 27928 1
* 17 163
= 1 27940
= 27940 1
= 27940 70
refl 6959
law 27944
subst 27943 70 2552 7878 27945
subst 27942 27222 27089 27243 27946
subst 27941 6959 27089 27947 27945
* 17 64
= 27563 1
* 1 69
= 27572 59
refl 27951
law 27953
subst 27952 69 1069 5949 27954
* 2552 5
spec 7875 5 7876
* 70 5
= 27580 2552
refl 27958
law 27960
subst 27959 70 2552 7878 27961
= 1 27580
spec 5939 5 7885
subst 27963 27958 27949 27964 27961
subst 27950 27958 27956 27962 27965
subst 27950 27956 27951 27957 27966
subst 27950 27951 27089 27955 27967
= 27928 268
refl 83
law 27970
subst 27969 59 64 6978 27971
subst 27939 27949 27089 27968 27972
subst 27939 27089 6959 27948 27973
refl 27927
law 27975
subst 27938 83 6959 27974 27976
subst 27930 27931 380 27937 27977
spec 26198 59 26199
subst 27926 27927 380 27978 27979
gen 27980
gen 27981
gen 27982
gen 27983
mp 385 27924 27984
intro 27985
* 17 1361
s 27987
= 18070 27988
imp 27989 89
all 27990
imp 27991 89
s 59
* 6 27993
= 27994 371
spec 27990 27993 3384
s 64
* 208 27997
* 1 18582
s 27999
= 27998 28000
* 6 5
s 28002
* 13113 28003
= 28004 1
+ 18582 27999
+ 18582 28006
+ 18582 28007
+ 1 28008
+ 1 28009
+ 1 28010
+ 51 28011
+ 51 28012
* 208 19058
s 28014
* 6 1243
s 28016
= 1 28017
= 28017 1
+ 28012 51
+ 369 370
+ 369 28021
+ 369 28022
+ 5 28023
+ 5 28024
+ 5 28025
+ 51 28026
+ 28027 51
= 28028 1
+ 28011 51
+ 51 28030
+ 28026 51
+ 51 28032
= 28033 246
= 28032 1
+ 51 28010
+ 1 28036
spec 26311 28010 26313
+ 28010 51
+ 1 28039
+ 28025 51
+ 5 28041
= 28042 8
= 28041 1
+ 51 28009
+ 1 28045
spec 26311 28009 26313
+ 28009 51
+ 1 28048
+ 28024 51
+ 5 28050
= 28051 8
= 28050 1
+ 51 28008
+ 1 28054
spec 26311 28008 26313
+ 28008 51
+ 1 28057
+ 28023 51
+ 5 28059
= 28060 8
= 28059 1
+ 51 28007
+ 18582 28063
+ 369 246
= 28065 20122
spec 20113 51 20114
spec 28066 28007 28067
+ 28007 51
+ 18582 28069
+ 28022 51
+ 369 28071
= 28072 1249
= 28071 1
+ 51 28006
+ 18582 28075
spec 28066 28006 28067
+ 28006 51
+ 18582 28078
+ 28021 51
+ 369 28080
= 28081 1249
= 28080 1
+ 51 27999
+ 18582 28084
spec 28066 27999 28067
+ 27999 51
+ 18582 28087
+ 370 51
+ 369 28089
= 28090 1249
+ 370 1
+ 1 370
= 28092 28093
spec 15 27999 3384
spec 28094 51 28095
refl 28088
law 28097
subst 28091 28087 28084 28096 28098
+ 28021 1
+ 369 28092
= 28100 28101
+ 1361 5
+ 28103 1
= 28104 20110
all 28105
spec 23 18582 3384
spec 28106 27999 28107
spec 28102 51 28108
subst 28083 28088 28085 28099 28109
subst 28083 28085 28075 28086 28110
refl 28079
law 28112
subst 28082 28078 28075 28111 28113
+ 28022 1
+ 369 28100
= 28115 28116
spec 28106 28006 28107
spec 28117 51 28118
subst 28074 28079 28076 28114 28119
subst 28074 28076 28063 28077 28120
refl 28070
law 28122
subst 28073 28069 28063 28121 28123
+ 28023 1
+ 369 28115
= 28125 28126
spec 28106 28007 28107
spec 28127 51 28128
subst 28062 28070 28064 28124 28129
subst 28062 28064 28054 28068 28130
refl 28058
law 28132
subst 28061 28057 28054 28131 28133
+ 28024 1
+ 5 28125
= 28135 28136
spec 22 28008 24907
spec 28137 51 28138
subst 28053 28058 28055 28134 28139
subst 28053 28055 28045 28056 28140
refl 28049
law 28142
subst 28052 28048 28045 28141 28143
+ 28025 1
+ 5 28135
= 28145 28146
spec 22 28009 24907
spec 28147 51 28148
subst 28044 28049 28046 28144 28149
subst 28044 28046 28036 28047 28150
refl 28040
law 28152
subst 28043 28039 28036 28151 28153
+ 28026 1
+ 5 28145
= 28155 28156
spec 22 28010 24907
spec 28157 51 28158
subst 28035 28040 28037 28154 28159
subst 28035 28037 28012 28038 28160
refl 28031
law 28162
subst 28034 28030 28012 28161 28163
+ 28027 1
+ 51 28155
= 28165 28166
spec 20003 28011 20004
spec 28167 51 28168
subst 28029 28031 28013 28164 28169
s 28012
= 1 28028
+ 28012 0
s 28173
+ 28027 0
s 28175
= 28176 208
add0 28012
law 28178
refl 28174
law 28180
subst 28177 28173 28012 28179 28181
addS 28012 0
law 28183
subst 28029 28174 28171 28182 28184
refl 28020
law 28186
subst 28172 28020 28171 28185 28187
= 28017 208
= 28016 1
* 246 19994
+ 5 369
+ 5 28192
+ 51 28193
* 4499 28194
= 28195 1
+ 1 28007
+ 19994 28197
+ 5 28022
+ 28194 28199
= 28200 1
+ 19993 28197
+ 51 28202
+ 28193 28199
+ 51 28204
= 28205 246
= 28204 1
+ 19992 28197
+ 1 28208
+ 28192 28199
+ 5 28210
= 28211 8
= 28210 1
+ 18582 28197
+ 1 28214
+ 369 28199
+ 5 28216
= 28217 8
spec 20109 28007 20115
refl 28215
law 28220
subst 28218 28214 28009 28219 28221
+ 28192 1
= 28223 20108
spec 22 18582 24907
spec 28224 28197 28225
subst 28213 28215 28010 28222 28226
refl 28209
law 28228
subst 28212 28208 28010 28227 28229
+ 28193 1
+ 5 28223
= 28231 28232
spec 22 19992 24907
spec 28233 28197 28234
subst 28207 28209 28011 28230 28235
refl 28203
law 28237
subst 28206 28202 28011 28236 28238
+ 28194 1
+ 51 28231
= 28240 28241
spec 20003 19993 20004
spec 28242 28197 28243
subst 28201 28203 28012 28239 28244
* 51 19994
* 1 19994
+ 28246 28247
* 51 28194
* 5 28194
+ 28249 28250
= 28251 1
+ 19994 28247
+ 28194 28250
= 28254 28240
= 28250 1
* 1 19993
+ 52 28257
* 5 28193
+ 3066 28259
= 28260 1
+ 1 28257
+ 5 28259
= 28263 8
= 28259 1
* 1 19992
+ 18582 28266
* 5 28192
+ 369 28268
= 28269 1249
* 5 8
+ 369 59
= 28271 28272
spec 73 1 20029
spec 28273 18582 28274
refl 28267
law 28276
subst 28270 28266 28006 28275 28277
spec 28273 19992 28274
subst 28265 28267 28007 28278 28279
refl 28262
law 28281
subst 28264 28257 28007 28280 28282
+ 1 28259
= 28260 28284
refl 28258
law 28286
subst 28285 52 1 20022 28287
subst 28261 28262 28197 28283 28288
spec 20028 19993 20030
subst 28256 28258 28197 28289 28290
refl 28253
law 28292
subst 28255 28247 28197 28291 28293
+ 1 28250
= 28251 28295
= 28249 1
* 51 19993
+ 1233 28298
* 51 28193
+ 1233 28300
= 28301 1
+ 51 28298
+ 51 28300
= 28304 246
= 28300 1
* 51 19992
+ 55 28307
* 51 28192
+ 1952 28309
= 28310 1
+ 1 28307
+ 5 28309
= 28313 8
= 28309 1
* 51 18582
+ 55 28316
* 51 369
+ 1952 28318
= 28319 1
+ 1 28316
+ 5 28318
= 28322 8
spec 56 18582 3384
refl 28321
law 28325
subst 28323 28316 18582 28324 28326
+ 1 28318
= 28319 28328
refl 28317
law 28330
subst 28329 55 1 6380 28331
subst 28320 28321 19992 28327 28332
spec 20058 1 20059
spec 20057 18582 28334
subst 28315 28317 19992 28333 28335
refl 28312
law 28337
subst 28314 28307 19992 28336 28338
+ 1 28309
= 28310 28340
refl 28308
law 28342
subst 28341 55 1 6380 28343
subst 28311 28312 19993 28339 28344
spec 20057 19992 28334
subst 28306 28308 19993 28345 28346
refl 28303
law 28348
subst 28305 28298 19993 28347 28349
+ 1 28300
= 28301 28351
refl 28299
law 28353
subst 28352 1233 51 6478 28354
subst 28302 28303 19994 28350 28355
spec 20054 19993 20060
subst 28297 28299 19994 28356 28357
refl 28248
law 28359
subst 28296 28246 19994 28358 28360
subst 28252 28253 28198 28294 28361
spec 19739 19994 20067
subst 28196 28248 28198 28362 28363
subst 28196 28198 28012 28245 28364
* 246 19058
* 4499 1243
= 28367 19737
refl 28366
law 28369
subst 28368 19058 19994 20083 28370
* 1 1243
= 28016 28372
refl 28014
law 28374
subst 28373 208 246 19458 28375
subst 28190 28366 28191 28371 28376
subst 28190 28191 28012 28365 28377
refl 28015
law 28379
subst 28189 28014 28012 28378 28380
subst 28019 28171 28020 28188 28381
subst 28019 28020 28013 28170 28382
subst 28018 28015 28013 28383 28380
+ 51 246
+ 51 19992
* 28385 28386
+ 51 4499
+ 51 28192
* 28388 28389
= 28390 1
+ 1 28197
+ 51 28392
+ 28386 28393
+ 5 28199
+ 51 28395
+ 28389 28396
= 28397 1
+ 19992 28393
+ 51 28399
+ 28192 28396
+ 51 28401
= 28402 246
= 28401 1
+ 18582 28393
+ 1 28405
+ 369 28396
+ 5 28407
= 28408 8
= 28407 1
+ 18582 28392
+ 51 28411
+ 369 28395
+ 51 28413
= 28414 246
= 28413 1
spec 20109 28197 20115
subst 28416 28215 28010 28222 28417
refl 28412
law 28419
subst 28415 28411 28010 28418 28420
spec 28066 28392 28067
subst 28410 28412 28036 28421 28422
refl 28406
law 28424
subst 28409 28405 28036 28423 28425
spec 28224 28393 28225
subst 28404 28406 28037 28426 28427
subst 28404 28037 28012 28038 28428
refl 28400
law 28430
subst 28403 28399 28012 28429 28431
+ 28389 1
+ 51 28223
= 28433 28434
spec 20003 19992 20004
spec 28435 28393 28436
subst 28398 28400 28013 28432 28437
* 51 28386
* 246 28386
+ 28439 28440
* 51 28389
* 4499 28389
+ 28442 28443
= 28444 1
+ 28386 28440
+ 28389 28443
= 28447 28433
= 28443 1
+ 1 28006
+ 28386 28450
+ 5 28021
+ 28389 28452
= 28453 1
+ 19992 28450
+ 51 28455
+ 28192 28452
+ 51 28457
= 28458 246
= 28457 1
+ 18582 28450
+ 1 28461
+ 369 28452
+ 5 28463
= 28464 8
spec 20109 28006 20115
refl 28462
law 28467
subst 28465 28461 28197 28466 28468
spec 28224 28450 28225
subst 28460 28462 28392 28469 28470
refl 28456
law 28472
subst 28459 28455 28392 28471 28473
spec 28435 28450 28436
subst 28454 28456 28393 28474 28475
* 1 28386
+ 28439 28477
* 5 28389
+ 28442 28479
= 28480 1
+ 28386 28477
+ 28389 28479
= 28483 28433
= 28479 1
+ 52 28266
+ 3066 28268
= 28487 1
+ 1 28266
+ 5 28268
= 28490 8
refl 28489
law 28492
subst 28491 28266 28006 28275 28493
+ 1 28268
= 28487 28495
refl 28486
law 28497
subst 28496 52 1 20022 28498
subst 28488 28489 28450 28494 28499
spec 20028 19992 20030
subst 28485 28486 28450 28500 28501
refl 28482
law 28503
subst 28484 28477 28450 28502 28504
+ 1 28479
= 28480 28506
= 28442 1
+ 1233 28307
+ 1233 28309
= 28510 1
+ 51 28307
+ 51 28309
= 28513 246
refl 28512
law 28515
subst 28514 28307 19992 28336 28516
= 28510 28340
refl 28509
law 28519
subst 28518 1233 51 6478 28520
subst 28511 28512 28386 28517 28521
spec 20054 19992 20060
subst 28508 28509 28386 28522 28523
refl 28478
law 28525
subst 28507 28439 28386 28524 28526
subst 28481 28482 28451 28505 28527
spec 19739 28386 20067
subst 28449 28478 28451 28528 28529
subst 28449 28451 28393 28476 28530
refl 28446
law 28532
subst 28448 28440 28393 28531 28533
+ 1 28443
= 28444 28535
refl 28441
law 28537
subst 28536 28439 28386 28524 28538
subst 28445 28446 28394 28534 28539
* 28388 1
+ 55 19737
= 28541 28542
spec 19740 246 19741
spec 28543 28386 28544
subst 28391 28441 28394 28540 28545
subst 28391 28394 28013 28438 28546
* 208 1
s 28548
* 28385 28549
* 28388 28003
= 28551 28541
= 28003 1
+ 19992 51
+ 28192 51
= 28555 1
+ 1 20085
spec 26311 18582 26313
+ 1 20130
+ 5 20132
= 28560 8
refl 28559
law 28562
subst 28561 20130 20085 20131 28563
spec 28224 51 28225
subst 28556 28559 28557 28564 28565
subst 28556 28557 28386 28558 28566
s 19992
= 1 28555
+ 19992 0
s 28570
+ 28192 0
s 28572
= 28573 208
add0 19992
law 28575
refl 28571
law 28577
subst 28574 28570 19992 28576 28578
addS 19992 0
law 28580
subst 28556 28571 28568 28579 28581
refl 28554
law 28583
subst 28569 28554 28568 28582 28584
= 28003 208
= 28002 1
* 246 1
* 4499 5
= 28589 1
+ 55 18582
+ 1952 369
= 28592 20020
refl 28591
law 28594
subst 28593 55 1 6380 28595
spec 19739 1 20067
subst 28590 28591 19992 28596 28597
= 28002 64
refl 28548
law 28600
subst 28599 208 246 19458 28601
subst 28587 28588 19992 28598 28602
refl 28549
law 28604
subst 28586 28548 19992 28603 28605
subst 28553 28568 28554 28585 28606
subst 28553 28554 28386 28567 28607
refl 28550
law 28609
subst 28552 28549 28386 28608 28610
* 1 28003
= 28004 28612
s 208
= 13113 1
+ 246 51
+ 4499 51
= 28617 1
+ 51 13751
+ 51 4502
= 28620 246
refl 28619
law 28622
subst 28621 13751 246 19435 28623
spec 20002 51 20005
subst 28618 28619 28385 28624 28625
s 246
= 1 28617
+ 246 0
s 28629
+ 4499 0
s 28631
= 28632 208
add0 246
law 28634
refl 28630
law 28636
subst 28633 28629 246 28635 28637
addS 246 0
law 28639
subst 28618 28630 28627 28638 28640
refl 28616
law 28642
subst 28628 28616 28627 28641 28643
= 13113 208
refl 28614
law 28646
subst 28645 208 246 19458 28647
subst 28615 28627 28616 28644 28648
subst 28615 28616 28385 28626 28649
* 28614 28549
refl 28651
law 28652
subst 28613 28614 28385 28650 28653
subst 28005 28550 28387 28611 28654
subst 28005 28387 28013 28547 28655
subst 28005 28013 28015 28384 28656
subst 28001 208 5 18065 28657
mp 27995 27996 28658
intro 28659
mp 27992 3384 28660
intro 28661
gen 28662
mp 211 18058 28663
intro 28664
dne 28665
intro 28666
gen 28667
mp 377 27986 28668
intro 28669
spec 213 1 3384
mp 207 28671 16345
intro 28672
gen 28673
mp 368 28670 28674
intro 28675
imp 346 89
all 28677
= 23671 17
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
imp 646 28683
imp 28684 89
imp 28685 89
all 28686
imp 28687 89
* 208 5
spec 330 28689 3384
spec 28688 17 28690
imp 654 89
all 28692
imp 28693 89
spec 28692 1 3384
imp 23678 654
* 411 1
+ 28697 5
= 28698 542
imp 28699 89
all 28700
imp 28701 89
imp 28702 89
imp 1032 28703
imp 28704 89
imp 28705 1041
all 28706
= 339 549
imp 28708 89
all 28709
imp 28710 89
imp 28711 89
imp 337 28712
imp 28713 89
= 549 348
imp 28715 89
all 28716
imp 28717 89
imp 28718 89
imp 337 28719
imp 28720 89
imp 28714 28721
all 28722
all 28723
spec 359 127 3384
spec 28724 17 28725
spec 28707 5 28726
spec 28696 1 28727
mp 346 28728 3384
mp 355 28695 28729
intro 28730
mp 28694 3384 28731
intro 28732
gen 28733
mp 28678 28691 28734
intro 28735
dne 28736
gen 28737
gen 28738
gen 28739
mp 366 28676 28740
intro 28741
mp 345 3384 23801
intro 28743
dne 28744
mp 337 3384 28745
mp 343 3384 3384
intro 28747
intro 28748
mp 345 3384 28749
intro 28750
dne 28751
spec 494 1 3384
= 1 23814
subst 28754 339 142 3384 23822
subst 10444 339 348 23823 28755
mp 349 28753 28756
intro 28757
mp 496 3384 28758
intro 28759
gen 28760
mp 342 28752 28761
intro 28762
dne 28763
mp 352 28746 28764
intro 28765
intro 28766
gen 28767
gen 28768
gen 28769
gen 28770
mp 360 28742 28771
intro 28772
= 319 183
imp 28774 89
all 28775
imp 28776 89
imp 28777 89
imp 317 28778
imp 28779 89
imp 28780 89
all 28781
imp 28782 89
imp 329 28783
all 28784
= 18071 0
imp 28786 89
all 28787
imp 28788 89
imp 28789 89
imp 18069 28790
imp 28791 89
imp 28792 89
all 28793
imp 28794 89
ind 329
+ 58 0
= 28797 0
imp 28798 89
all 28799
imp 28800 89
imp 28801 89
imp 250 28802
imp 28803 89
spec 28793 0 3384
mp 250 3384 27294
* 208 0
+ 28807 0
= 28808 0
spec 28799 0 3384
* 6 0
+ 28811 0
= 28812 1
mul0 208
law 28814
add0 28807
law 28816
subst 28813 28807 0 28815 28817
mp 28809 28810 28818
intro 28819
mp 28801 28806 28820
intro 28821
mp 28804 28805 28822
intro 28823
mp 28795 28796 28824
+ 601 5
= 28826 313
imp 28827 89
all 28828
imp 28829 89
imp 28830 89
imp 14153 28831
imp 28832 89
imp 28833 89
all 28834
imp 28835 89
mp 323 3384 3384
intro 28837
intro 28838
mp 325 3384 28839
intro 28840
dne 28841
+ 23852 5
= 28843 591
imp 28844 89
all 28845
imp 28846 89
imp 28847 89
imp 14197 28848
imp 28849 89
imp 28850 89
all 28851
imp 28852 89
= 6 313
imp 28854 89
= 12829 591
imp 28856 89
all 28857
imp 28858 89
+ 601 183
= 28860 313
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
imp 28859 28865
imp 28866 89
spec 28851 6 3384
imp 4495 89
imp 28869 19917
imp 4450 28870
spec 225 6 3384
spec 28871 313 28872
mp 20636 28873 3384
mp 28855 28874 3384
mp 28859 3384 28875
+ 318 6
= 28877 183
spec 28862 1 3384
+ 598 183
= 28880 1
s 319
s 23844
= 28883 208
refl 28882
law 28885
subst 28884 319 17 3384 28886
addS 318 5
law 28888
subst 28881 28882 183 28887 28889
mp 28878 28879 28890
intro 28891
mp 28864 28876 28892
intro 28893
mp 28867 28868 28894
intro 28895
mp 28853 3384 28896
intro 28897
+ 601 0
= 28899 313
imp 28900 89
all 28901
imp 28902 89
imp 28903 89
imp 22533 28904
imp 28905 89
spec 28851 0 3384
spec 250 127 3384
mp 22533 3384 28908
* 313 208
+ 28910 0
= 28911 183
spec 28901 208 3384
+ 24255 0
= 28914 1
+ 318 313
= 24102 1
+ 64 1
+ 64 183
= 28918 28919
= 1 591
= 1 183
refl 6
law 28923
subst 28922 6 313 3384 28924
refl 313
law 28926
subst 28921 313 6 28925 28927
+ 58 6
refl 28929
law 28930
subst 28920 6 313 28928 28931
subst 28917 28877 183 28890 28932
mulS 313 1
law 28934
add0 28910
law 28936
subst 28915 28910 28916 28935 28937
subst 28915 28916 183 28933 28938
mp 28912 28913 28939
intro 28940
mp 28903 28909 28941
intro 28942
mp 28906 28907 28943
intro 28944
mp 28853 3384 28945
intro 28946
mp 28855 28898 28947
intro 28948
dne 28949
mp 28853 3384 28950
intro 28951
gen 28952
mp 322 28842 28953
intro 28954
dne 28955
intro 28956
mp 325 3384 23994
intro 28958
dne 28959
mp 317 28957 28960
mp 28836 3384 28961
intro 28962
gen 28963
mp 328 3384 28964
intro 28965
dne 28966
intro 28967
gen 28968
mp 28785 28825 28969
gen 28970
mp 331 28773 28971
intro 28972
imp 19922 298
imp 259 28974
all 28975
imp 28976 302
imp 28977 89
imp 28978 89
imp 259 28979
imp 28980 89
imp 28981 89
all 28982
imp 28983 89
imp 310 28984
all 28985
imp 1479 298
imp 259 28987
all 28988
imp 28989 215
imp 28990 89
imp 28991 89
imp 259 28992
imp 28993 89
imp 28994 89
all 28995
imp 28996 89
ind 310
= 59 183
imp 28999 89
all 29000
imp 29001 89
imp 1479 29002
imp 259 29003
all 29004
imp 117 89
imp 29005 29006
imp 29007 89
imp 29008 89
imp 250 29009
imp 29010 89
spec 28995 208 3384
mp 1479 6272 3384
mp 2820 6269 29013
intro 29014
dne 29015
intro 29016
intro 29017
gen 29018
mp 29005 3384 29019
mp 117 29020 23653
intro 29021
mp 29008 28806 29022
intro 29023
mp 29011 29012 29024
intro 29025
mp 28997 28998 29026
imp 5200 298
imp 259 29028
all 29029
imp 29030 18880
imp 29031 89
imp 29032 89
imp 259 29033
imp 29034 89
imp 29035 89
all 29036
imp 29037 89
* 5 183
= 246 29039
imp 29040 89
all 29041
imp 29042 89
* 17 313
= 59 29044
imp 29045 89
all 29046
imp 29047 89
imp 19922 29048
imp 259 29049
all 29050
= 128 29039
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
imp 29051 29056
imp 29057 89
imp 29058 89
imp 29043 29059
imp 29060 89
spec 29036 20077 3384
spec 265 6 5150
mp 259 29063 3384
spec 250 5 3384
mp 18018 29064 29065
mp 29043 3384 29066
imp 28922 89
spec 14899 183 14901
imp 393 446
imp 259 29070
spec 29071 1 3384
mp 259 29072 3384
spec 281 17 15501
spec 224 183 19168
mp 19922 29075 3384
mp 29068 29076 3384
mp 317 29074 29077
mp 294 29073 29078
mp 298 29069 29079
mp 29048 3384 29080
intro 29081
= 64 29039
spec 29046 5 3384
= 2552 29044
subst 1205 1 183 3384 3715
* 1 313
= 318 29087
spec 66 183 3384
spec 29088 5 29089
subst 29085 183 1 29086 29090
mp 29083 29084 29091
intro 29092
mp 29048 3384 29093
intro 29094
mp 29068 29082 29095
intro 29096
dne 29097
intro 29098
intro 29099
gen 29100
mp 29051 3384 29101
= 8 29039
imp 29103 89
all 29104
imp 29105 89
spec 19239 1 19240
spec 24482 20077 29107
mp 136 29108 3384
spec 289 1 3384
spec 288 6 29110
mp 18018 29111 29065
mp 29106 29109 29112
mp 29055 29102 29113
intro 29114
mp 29058 29067 29115
intro 29116
mp 29061 29062 29117
intro 29118
intro 29119
mp 136 3384 3384
intro 29121
intro 29122
mp 303 3384 29123
intro 29124
dne 29125
mp 136 29120 29126
intro 29127
mp 301 3384 3384
intro 29129
intro 29130
mp 303 3384 29131
intro 29132
dne 29133
mp 301 29128 29134
intro 29135
mp 304 3384 3384
intro 29137
intro 29138
mp 306 3384 29139
intro 29140
dne 29141
mp 304 29136 29142
intro 29143
mp 306 3384 23196
intro 29145
dne 29146
mp 259 29144 29147
intro 29148
mp 307 29149 3384
mp 29038 3384 29150
intro 29151
gen 29152
mp 309 3384 29153
intro 29154
dne 29155
intro 29156
gen 29157
mp 28986 29027 29158
gen 29159
mp 312 28973 29160
intro 29161
+ 14914 1
= 29163 69
imp 29164 89
all 29165
imp 29166 89
= 25 14914
imp 29168 89
all 29169
imp 29170 89
= 128 6493
imp 29172 89
all 29173
imp 29174 89
+ 6493 1
= 29176 5
imp 29177 89
all 29178
imp 29179 89
imp 29180 136
imp 29175 29181
spec 24483 3066 24484
spec 29182 59 29183
= 5 3066
spec 24346 3066 24347
= 1 14914
refl 3066
law 29188
subst 29187 3066 5 11341 29189
mp 29185 29186 29190
mp 29171 29184 29191
= 29176 163
imp 29193 89
all 29194
imp 29195 89
imp 259 29196
imp 13913 29197
= 162 761
imp 29199 89
all 29200
imp 29201 89
imp 123 29202
imp 18945 29203
all 29204
spec 18874 5 18875
spec 29205 51 29206
spec 29198 1 29207
mp 4574 29208 4647
mp 259 29209 3384
mp 29167 29192 29210
intro 29211
gen 29212
gen 29213
mp 290 29162 29214
intro 29215
+ 3983 1
= 29217 4502
imp 29218 89
all 29219
imp 29220 89
= 11592 18
imp 29222 89
all 29223
imp 29224 89
imp 29225 2503
all 29226
spec 181 5 3384
spec 29227 1 29228
spec 179 51 29229
= 184 4502
imp 29231 89
all 29232
imp 29233 89
= 29217 183
imp 29235 89
all 29236
imp 29237 89
+ 3988 1
= 29239 313
imp 29240 89
all 29241
imp 29242 89
= 29239 5
imp 29244 89
all 29245
imp 29246 89
imp 4450 29247
imp 29243 29248
+ 11579 1
= 29250 17
imp 29251 89
all 29252
imp 29253 89
= 29250 5
imp 29255 89
all 29256
imp 29257 89
imp 123 29258
imp 29254 29259
all 29260
spec 140 4502 3384
spec 29261 6 29262
spec 29249 13751 29263
= 4502 6
imp 4507 29247
spec 125 4502 3384
spec 29266 6 29267
subst 28922 6 4499 4530 28924
subst 4507 4499 6 29269 4505
mp 29265 29268 29270
mp 29238 29264 29271
= 7 4502
imp 29273 89
all 29274
imp 29275 89
spec 18701 13751 18702
mp 188 29277 3384
= 208 13751
spec 19429 13751 19430
subst 19436 13751 246 19435 19449
subst 19428 246 13751 29281 19458
mp 29279 29280 29282
mp 29276 29278 29283
mp 29234 29272 29284
mp 29221 29230 29285
intro 29286
gen 29287
gen 29288
mp 283 29216 29289
intro 29290
* 127 64
= 29292 69
spec 7713 64 3384
* 142 1069
= 29295 1
* 268 5
* 761 17
= 29298 2552
refl 29297
law 29300
subst 29299 268 17 3384 29301
= 1 29298
spec 5958 5 11490
subst 29303 29297 29292 29304 29301
subst 29296 29297 69 29302 29305
mp 29293 29294 29306
intro 29307
mp 7715 3384 29308
intro 29309
gen 29310
mp 271 3384 29311
intro 29312
dne 29313
intro 29314
gen 29315
gen 29316
gen 29317
mp 280 29291 29318
intro 29319
+ 1233 1
= 29321 69
imp 29322 89
all 29323
imp 29324 89
= 29321 5
imp 29326 89
all 29327
imp 29328 89
imp 29329 259
imp 1237 29330
spec 4635 1233 4636
spec 29331 59 29332
= 51 1233
imp 3405 259
spec 125 51 3384
spec 29335 1233 29336
mp 29334 29337 20185
mp 1237 29333 29338
= 29321 163
imp 29340 89
all 29341
imp 29342 89
imp 259 29343
imp 523 29344
= 8364 761
imp 29346 89
all 29347
imp 29348 89
imp 123 29349
imp 389 29350
all 29351
spec 24543 5 24544
spec 29352 51 29353
spec 29345 1 29354
mp 255 29355 3384
mp 259 29356 3384
mp 29325 29339 29357
intro 29358
intro 29359
gen 29360
gen 29361
mp 267 29320 29362
intro 29363
gen 18026
mp 251 29364 29365
intro 29366
= 236 235
= 235 5885
imp 29369 15548
imp 18849 29370
= 5885 236
imp 29372 767
imp 2503 29373
all 29374
spec 241 5 3384
spec 29375 17 29376
spec 29371 1 29377
mp 405 29378 18884
* 127 6
= 1 29380
refl 235
law 29382
subst 29381 235 236 3384 29383
mp 29368 29379 29384
subst 1399 5 17 29385 3418
mp 37 3384 29386
intro 29387
imp 147 13818
imp 9777 13821
all 29390
spec 241 17 3384
spec 29391 5 29392
spec 29389 1 29393
mp 132 29394 3384
mp 237 29395 3384
mp 37 3384 29396
intro 29397
mp 18879 29388 29398
intro 29399
dne 29400
intro 29401
gen 29402
gen 29403
gen 29404
mp 245 29367 29405
intro 29406
= 20077 0
= 142 143
= 1 19750
refl 3993
law 29411
subst 29410 3993 127 15861 29412
subst 29409 0 1 5122 29413
subst 9318 128 17 3384 29414
intro 29415
= 28918 0
= 9192 0
imp 29418 206
spec 233 64 3384
spec 29419 1 29420
+ 1069 5
= 29422 1
= 1 29039
mulS 1 5
law 29425
refl 20077
law 29427
subst 29424 20077 28918 29426 29428
subst 29423 20077 0 3384 29429
mp 29417 29421 29430
mp 206 29416 29431
intro 29432
+ 29380 20077
+ 29380 0
= 29434 29435
+ 1 29039
= 29437 8404
= 29039 0
imp 29438 29439
+ 1 29044
= 29441 13
= 29044 5
imp 29442 29443
all 29444
spec 46 20077 3384
spec 29445 0 29446
spec 29440 29380 29447
+ 3930 29039
= 29449 1
* 128 6
* 11591 183
= 29452 1
* 17 6
* 127 183
= 29455 1
+ 3930 0
= 1 29457
add0 29380
law 29459
refl 29435
law 29461
subst 29458 29435 29380 29460 29462
= 1 3930
refl 29380
law 29465
subst 29464 29380 29454 3384 29466
subst 29456 29380 29435 29463 29467
= 29452 20460
refl 29451
law 29470
subst 29469 128 17 3384 29471
subst 29453 29454 29435 29468 29472
+ 7872 127
+ 64 29474
+ 1 29475
= 1 29452
* 3984 4499
+ 5 142
* 29479 3937
= 29480 1
+ 1 64
+ 29482 29474
+ 27540 1
+ 5 9192
= 29484 29485
spec 22 64 24907
spec 29486 29474 29487
* 1 4499
* 127 4499
+ 29489 29490
* 5 3937
+ 29492 3938
= 29493 1
+ 29482 29490
+ 27540 3938
= 29496 29484
= 3938 1
+ 127 7872
spec 16790 7872 16791
+ 6493 163
= 3948 1
+ 127 163
= 3952 143
refl 29503
law 29505
subst 29504 163 7872 8608 29506
= 3948 19728
spec 53 127 3384
refl 29501
law 29510
subst 29508 6493 127 29509 29511
subst 29502 29503 29499 29507 29512
* 142 246
+ 3947 1620
= 29514 29515
spec 27607 51 27608
spec 29516 5 29517
subst 29498 29501 29499 29513 29518
subst 29498 29499 29474 29500 29519
refl 29495
law 29521
subst 29497 29490 29474 29520 29522
+ 1 3938
= 29493 29524
= 29492 1
+ 52 64
+ 3066 1069
+ 1 1069
= 29528 29529
refl 29527
law 29531
subst 29530 52 1 20022 29532
spec 20028 5 20030
subst 29526 29527 29482 29533 29534
refl 29491
law 29536
subst 29525 29489 29482 29535 29537
subst 29494 29495 29483 29523 29538
* 29479 1
+ 59 1620
= 29540 29541
spec 79 127 25028
spec 29542 4499 29543
subst 29481 29491 29483 29539 29544
subst 29481 29483 29476 29488 29545
* 3984 6
* 29479 183
= 29548 29540
refl 29547
law 29550
subst 29549 6 4499 4530 29551
spec 16790 1 16791
subst 29469 128 3984 29553 29471
subst 29453 29547 29478 29552 29554
subst 29453 29478 29476 29546 29555
subst 29477 29451 29476 29556 29471
+ 29474 29482
+ 3933 27540
= 29559 1
+ 64 127
+ 1 29561
+ 7872 29562
+ 1069 142
+ 5 29564
+ 945 29565
= 29566 1
+ 7872 29561
+ 1 29568
+ 945 29564
+ 5 29570
= 29571 8
+ 945 9192
+ 1069 19576
= 29573 29574
spec 27713 64 27714
spec 29575 127 29576
refl 29569
law 29578
subst 29572 29568 29475 29577 29579
spec 27713 1 27714
spec 26792 29561 29581
subst 29567 29569 29476 29580 29582
+ 127 29482
+ 7872 29584
+ 142 27540
+ 945 29586
= 29587 19576
= 29586 1
+ 127 64
+ 1 29590
+ 142 1069
+ 5 29592
= 29593 8
spec 16790 64 16791
refl 29591
law 29596
subst 29594 29590 29561 29595 29597
spec 11574 64 25344
subst 29589 29591 29562 29598 29599
refl 29585
law 29601
subst 29588 29584 29562 29600 29602
+ 3933 1
+ 945 143
= 29604 29605
+ 2086 5
+ 29607 1
= 29608 27709
all 29609
spec 23 7872 3384
spec 29610 127 29611
spec 29606 29482 29612
subst 29560 29585 29563 29603 29613
subst 29560 29563 29476 29583 29614
+ 29474 20077
+ 3933 29039
= 29617 29604
= 29039 1
= 29039 59
subst 29620 6 4499 4530 29428
subst 29619 29489 29482 29535 29621
refl 29616
law 29623
subst 29618 20077 29482 29622 29624
= 29449 29437
= 3930 1
= 3930 1620
subst 29628 6 4499 4530 29466
subst 29627 29490 29474 29520 29629
refl 29434
law 29631
subst 29626 29380 29474 29630 29632
subst 29450 29616 29558 29625 29633
subst 29450 29558 29476 29615 29634
subst 29450 29476 29451 29557 29635
subst 29450 29451 29435 29473 29636
mp 29436 29448 29637
mp 29408 29433 29638
mp 11849 3384 29639
intro 29640
gen 29641
mp 131 3384 29642
intro 29643
dne 29644
intro 29645
intro 29646
gen 29647
gen 29648
gen 29649
mp 242 29407 29650
intro 29651
+ 5 208
= 29653 0
= 208 0
imp 29654 29655
imp 232 29656
all 29657
= 8404 0
imp 29659 2638
ind 232
mp 29660 29661 16341
= 9 0
nz 8
law 29664
s 18
= 29666 1
+ 17 6
= 1 29668
addS 5 1
law 29670
refl 29653
law 29672
subst 29669 29653 9 29671 29673
subst 29667 29653 0 3384 29674
mp 29663 29665 29675
intro 29676
dne 29677
intro 29678
intro 29679
gen 29680
mp 29658 29662 29681
gen 29682
mp 234 29652 29683
intro 29684
spec 4463 1 4465
spec 14661 5 29686
spec 13095 1 13096
mp 123 29688 3384
mp 202 29689 3384
mp 201 29687 29690
mp 219 29691 3384
mp 13774 13775 29692
intro 29693
dne 29694
intro 29695
intro 29696
gen 29697
gen 29698
mp 230 29685 29699
intro 29700
mp 207 28671 3384
spec 1292 1 3384
+ 591 5
= 29704 1
= 1 148
refl 150
law 29707
subst 29706 150 17 3384 29708
subst 1501 17 150 29709 3453
= 29704 143
+ 51 3984
+ 127 208
+ 142 6
= 1 29714
= 29714 1
+ 142 4499
= 29717 1
+ 51 11591
= 29719 246
refl 11570
law 29721
subst 29720 128 3984 29553 29722
+ 142 246
+ 51 143
= 29724 29725
spec 25336 51 25337
spec 29726 1 29727
subst 29718 11570 29712 29723 29728
= 29714 143
refl 29713
law 29731
subst 29730 208 246 19458 29732
subst 29716 11569 29712 29729 29733
subst 29715 29713 29712 29734 29732
+ 3939 1
+ 11567 5
= 29737 1
+ 11567 1
= 29739 29725
spec 20003 127 20004
spec 29740 1 29741
subst 29738 11570 29712 29723 29742
= 29704 13
refl 695
law 29745
subst 29744 313 3939 19762 29746
subst 29705 29736 29712 29743 29747
subst 29705 29712 29713 29735 29748
subst 29711 208 5 18065 29749
subst 29705 150 17 29710 29750
mp 14656 29703 29751
intro 29752
mp 1294 3384 29753
intro 29754
gen 29755
mp 211 29702 29756
intro 29757
dne 29758
mp 14659 3384 29759
intro 29760
= 127 128
subst 29762 0 1 5122 11358
subst 12384 25 5 3384 29763
mp 37 3384 29764
intro 29765
dne 29766
mp 14659 3384 29767
intro 29768
mp 207 29761 29769
intro 29770
dne 29771
mp 14659 3384 29772
intro 29773
gen 29774
mp 122 3384 29775
intro 29776
dne 29777
intro 29778
intro 29779
gen 29780
gen 29781
mp 226 29701 29782
intro 29783
= 8 183
imp 29785 89
all 29786
imp 29787 89
imp 1160 29788
all 29789
imp 221 29790
all 29791
imp 112 89
imp 29793 1479
all 29794
ind 221
mp 112 3384 6287
intro 29797
dne 29798
intro 29799
gen 29800
mp 29795 29796 29801
spec 189 17 6082
spec 18881 1 3384
imp 665 22555
spec 190 17 3384
spec 29805 1 29806
mp 136 29807 3384
subst 4460 208 5 18065 29808
mp 14659 3384 29809
intro 29810
mp 302 29804 29811
mp 294 29803 29812
subst 5200 208 5 18065 29813
mp 15430 3384 29814
intro 29815
gen 29816
mp 211 29702 29817
intro 29818
dne 29819
mp 29788 3384 29820
intro 29821
spec 112 6 3384
subst 19922 0 1 5122 29823
mp 29788 3384 29824
intro 29825
mp 207 29822 29826
intro 29827
dne 29828
intro 29829
gen 29830
intro 29831
gen 29832
mp 29792 29802 29833
mp 222 29784 29834
intro 29835
imp 29655 89
= 6 208
imp 29838 89
all 29839
imp 29840 89
imp 29837 29841
imp 213 29842
all 29843
= 0 208
imp 29845 89
all 29846
imp 29847 89
imp 2647 29848
ind 213
dne 10067
intro 29851
mp 29849 29850 29852
= 208 208
spec 29839 1 3384
refl 208
law 29856
mp 29854 29855 29857
intro 29858
intro 29859
intro 29860
gen 29861
mp 29844 29853 29862
mp 214 29836 29863
intro 29864
mp 201 29687 3384
spec 125 1 3384
spec 124 5 29867
subst 1399 5 1 3384 3418
mp 1205 29868 29869
mp 219 29866 29870
mp 13774 13775 29871
intro 29872
intro 29873
gen 29874
gen 29875
mp 205 29865 29876
intro 29877
nz 1
law 29879
= 29653 4508
+ 1 6
= 29882 8404
= 6 0
imp 29883 29884
+ 1 183
= 29886 13
= 183 5
imp 29887 29888
all 29889
spec 46 208 3384
spec 29890 0 29891
spec 29885 5 29892
= 29668 1
= 1 3991
refl 4508
law 29896
subst 29895 4508 5 4512 29897
subst 27305 5 4508 29898 3384
+ 17 4499
= 29900 1
spec 20311 1 20317
subst 29901 20001 27302 27312 29902
= 29668 25
subst 29904 208 246 19458 29673
subst 29894 26310 27302 29903 29905
subst 29894 27302 7 27320 29906
subst 29894 7 4508 29899 29907
mp 29881 29893 29908
mp 29655 29880 29909
mp 89 3384 29910
intro 29911
gen 29912
mp 194 3384 29913
intro 29914
dne 29915
intro 29916
gen 29917
mp 197 29878 29918
intro 29919
spec 18697 1 3384
+ 313 5
= 29922 208
= 1 150
refl 25
law 29925
subst 29924 25 5 3384 29926
subst 1399 5 25 29927 3418
= 29922 1
+ 51 42
s 25
s 150
= 1 29932
= 29932 1
+ 42 51
+ 17121 51
= 29936 1
+ 1 3937
spec 26311 17 26313
+ 1 3983
+ 5 3988
= 29941 8
refl 29940
law 29943
subst 29942 3983 3937 3987 29944
+ 17121 1
= 29946 20313
spec 22 17 24907
spec 29947 51 29948
subst 29937 29940 29938 29945 29949
subst 29937 29938 29930 29939 29950
s 42
= 1 29936
+ 42 0
s 29954
+ 17121 0
s 29956
= 29957 208
add0 42
law 29959
refl 29955
law 29961
subst 29958 29954 42 29960 29962
addS 42 0
law 29964
subst 29937 29955 29952 29963 29965
refl 29935
law 29967
subst 29953 29935 29952 29966 29968
= 29932 208
refl 29931
law 29971
subst 29970 25 42 17152 29972
subst 29934 29952 29935 29969 29973
subst 29934 29935 29930 29951 29974
subst 29933 29931 29930 29975 29972
+ 3939 5
= 29977 1
+ 51 150
= 29979 246
refl 20310
law 29981
subst 29980 25 42 17152 29982
= 29736 11570
spec 20003 17 20004
spec 29984 1 29985
subst 29978 20310 29930 29983 29986
= 29922 13
refl 184
law 29989
subst 29988 183 3937 4007 29990
subst 29929 20415 29930 29987 29991
subst 29929 29930 29931 29976 29992
subst 29923 25 5 29928 29993
mp 185 29921 29994
intro 29995
mp 18699 3384 29996
intro 29997
gen 29998
mp 122 3384 29999
intro 30000
dne 30001
intro 30002
gen 30003
gen 30004
mp 191 29920 30005
intro 30006
spec 145 1 3384
+ 128 5
= 30009 18
= 11592 128
= 11591 127
imp 30011 30012
= 22767 8
= 22766 5
imp 30014 30015
all 30016
spec 40 128 3384
spec 30017 17 30018
spec 30013 5 30019
+ 11591 17
= 30021 1
+ 1 17121
+ 148 5
= 1 30024
= 30024 1
+ 11531 5
= 30027 1
+ 5 3984
spec 32 127 25196
+ 17 11591
= 30031 25
refl 20313
law 30033
subst 30032 128 3984 29553 30034
+ 11531 1
+ 17 143
= 30036 30037
spec 20329 127 20330
spec 30038 1 30039
subst 30028 20313 30029 30035 30040
subst 30028 30029 30023 30030 30041
= 30024 13
refl 174
law 30044
subst 30043 150 17121 17433 30045
subst 30026 29946 30023 30042 30046
subst 30025 174 30023 30047 30045
+ 3984 5
+ 29479 17
= 30050 1
+ 1 150
+ 5 148
= 30053 8
refl 30052
law 30055
subst 30054 150 17121 17433 30056
+ 29479 1
= 30058 11573
spec 22 127 24907
spec 30059 5 30060
subst 30051 30052 30023 30057 30061
= 30021 42
refl 30009
law 30064
subst 30063 128 3984 29553 30065
subst 30022 30049 30023 30062 30066
subst 30022 30023 174 30048 30067
subst 30022 174 18 3384 30068
mp 30010 30020 30069
mp 129 30008 30070
intro 30071
mp 147 3384 30072
intro 30073
gen 30074
mp 177 3384 30075
intro 30076
dne 30077
intro 30078
gen 30079
gen 30080
gen 30081
mp 182 30007 30082
intro 30083
= 19658 161
imp 30085 89
all 30086
imp 30087 89
= 19670 2326
imp 30089 89
all 30090
imp 30091 89
+ 7872 1620
+ 2326 30093
= 30094 161
spec 30090 30093 3384
+ 945 64
+ 3287 30097
= 30098 2246
= 1 24764
refl 505
law 30101
subst 30100 505 142 3384 30102
subst 5533 142 505 30103 22687
* 24764 5
+ 945 30105
+ 3287 30106
* 24764 1
= 30107 30108
= 1 11591
refl 128
law 30111
subst 30110 128 17 3384 30112
subst 1501 17 128 30113 3453
= 30107 1
+ 7872 2086
+ 3810 30116
+ 64 30117
* 505 128
* 24764 11591
= 1 30120
= 30120 1
+ 5 394
* 30123 3984
+ 17 542
* 30125 29479
= 30126 1
+ 64 7872
+ 3810 2086
+ 30128 30129
+ 1069 945
+ 2126 8142
+ 30131 30132
= 30133 1
+ 7872 30129
+ 64 30135
+ 945 30132
+ 1069 30137
= 30138 9192
+ 945 24840
+ 2126 19576
= 30140 30141
spec 27713 3810 27714
spec 30142 2086 30143
refl 30136
law 30145
subst 30139 30135 30117 30144 30146
+ 30131 1
= 30148 29574
spec 25669 7872 25670
spec 30149 30129 30150
subst 30134 30136 30118 30147 30151
* 5 3984
* 394 3984
+ 30153 30154
* 17 29479
* 542 29479
+ 30156 30157
= 30158 1
+ 30128 30154
+ 30131 30157
= 30161 30148
= 30157 1
+ 1588 2326
+ 3972 3287
= 30165 1
+ 3810 2326
+ 2126 3287
= 30168 24840
refl 30167
law 30170
subst 30169 2326 2086 8581 30171
+ 1 3287
= 30165 30173
refl 30164
law 30175
subst 30174 1588 3810 8812 30176
subst 30166 30167 30129 30172 30177
spec 17883 1 17884
spec 3974 127 30179
subst 30163 30164 30129 30178 30180
refl 30160
law 30182
subst 30162 30154 30129 30181 30183
+ 1 30157
= 30158 30185
= 30156 1
+ 59 7872
+ 69 945
= 30189 19577
refl 30188
law 30191
subst 30190 59 64 6978 30192
spec 24972 1 24973
spec 72 127 30194
subst 30187 30188 30128 30193 30195
refl 30155
law 30197
subst 30186 30153 30128 30196 30198
subst 30159 30160 30130 30184 30199
* 30125 1
+ 70 2719
= 30201 30202
* 150 1
+ 268 59
= 30204 30205
all 30206
spec 80 5 3384
spec 30207 394 30208
spec 30203 3984 30209
subst 30127 30155 30130 30200 30210
subst 30127 30130 30118 30152 30211
* 30123 128
* 30125 11591
= 30214 30201
refl 30213
law 30216
subst 30215 128 3984 29553 30217
* 1 11591
= 30120 30219
spec 17219 5 17220
refl 30119
law 30222
subst 30220 505 30123 30221 30223
subst 30122 30213 30124 30218 30224
subst 30122 30124 30118 30212 30225
subst 30121 30119 30118 30226 30223
+ 3810 7872
+ 64 30228
+ 2086 30229
+ 2126 945
+ 1069 30231
+ 8142 30232
= 30233 1
+ 2086 30228
+ 64 30235
+ 8142 30231
+ 1069 30237
= 30238 9192
= 30237 1
+ 2086 7872
+ 3810 30241
+ 8142 945
+ 2126 30243
= 30244 24840
+ 8142 1
+ 1 8142
= 30246 30247
spec 15 2086 3384
spec 30248 7872 30249
refl 30242
law 30251
subst 30245 30241 30116 30250 30252
+ 8142 24840
+ 2126 30246
= 30254 30255
+ 8859 8
+ 8859 1
+ 5 30258
= 30257 30259
all 30260
spec 34 2086 3384
spec 30261 3810 30262
spec 30256 7872 30263
subst 30240 30242 30117 30253 30264
refl 30236
law 30266
subst 30239 30235 30117 30265 30267
+ 8142 9192
+ 1069 30246
= 30269 30270
spec 30261 64 30262
spec 30271 30228 30272
subst 30234 30236 30118 30268 30273
* 505 1
+ 7872 30275
+ 2086 30276
+ 8142 30106
= 30278 30246
= 30106 1
+ 64 3810
+ 7872 30281
+ 1069 2126
+ 945 30283
= 30284 1
+ 7872 3810
+ 64 30286
+ 945 2126
+ 1069 30288
= 30289 9192
spec 19578 3810 19579
refl 30287
law 30292
subst 30290 30286 30228 30291 30293
spec 29575 3810 29576
subst 30285 30287 30229 30294 30295
= 30106 19576
= 30105 1
* 30123 1
* 30125 5
= 30300 1
+ 59 1588
+ 69 3972
= 30303 1
+ 64 1588
+ 1069 3972
= 30306 9192
refl 30305
law 30308
subst 30307 1588 3810 8812 30309
= 30303 17852
refl 30302
law 30312
subst 30311 59 64 6978 30313
subst 30304 30305 30281 30310 30314
spec 30203 1 30209
subst 30301 30302 30281 30315 30316
= 30105 64
refl 30275
law 30319
subst 30318 505 30123 30221 30320
subst 30298 30299 30281 30317 30321
refl 30276
law 30323
subst 30297 30275 30281 30322 30324
subst 30280 30282 30229 30296 30325
refl 30277
law 30327
subst 30279 30276 30229 30326 30328
+ 1 30106
= 30107 30330
+ 2326 30276
refl 30332
law 30333
subst 30331 2326 2086 8581 30334
subst 30115 30277 30230 30329 30335
subst 30115 30230 30118 30274 30336
subst 30115 30118 30119 30227 30337
subst 30109 128 17 30114 30338
subst 30099 505 142 30104 30339
mp 30095 30096 30340
intro 30341
mp 30092 3384 30342
intro 30343
gen 30344
mp 131 3384 30345
intro 30346
dne 30347
mp 30088 3384 30348
intro 30349
gen 30350
mp 146 3384 30351
intro 30352
dne 30353
intro 30354
intro 30355
gen 30356
gen 30357
gen 30358
gen 30359
mp 173 30084 30360
intro 30361
+ 11528 1
= 30363 148
imp 30364 89
all 30365
imp 30366 89
+ 2329 1
= 30368 11528
imp 30369 89
all 30370
imp 30371 89
+ 11528 8
= 30373 148
spec 30370 8 3384
+ 2329 18
= 30376 3984
+ 24764 1
= 30376 30378
= 30376 1
+ 5 11564
+ 1 30381
+ 505 128
+ 24764 11591
= 1 30384
= 30384 1
+ 30123 3984
+ 30125 29479
= 30388 1
+ 1 11564
+ 5 30390
spec 32 11564 25196
+ 394 3984
+ 5 30393
+ 542 29479
+ 17 30395
= 30396 25
= 30395 1
+ 1 11528
+ 5 2329
= 30400 8
spec 17219 127 17220
refl 30399
law 30403
subst 30401 11528 11564 30402 30404
+ 549 8
+ 5 5052
= 30406 30407
all 30408
spec 34 394 3384
spec 30409 1 30410
spec 11551 127 30411
subst 30398 30399 30390 30405 30412
refl 30394
law 30414
subst 30397 30393 30390 30413 30415
+ 30125 1
+ 17 2669
= 30417 30418
spec 20329 394 20330
spec 30419 3984 30420
subst 30389 30394 30391 30416 30421
subst 30389 30391 30382 30392 30422
+ 30123 128
+ 30125 11591
= 30425 30417
refl 30424
law 30427
subst 30426 128 3984 29553 30428
+ 1 11591
= 30384 30430
refl 30383
law 30432
subst 30431 505 30123 30221 30433
subst 30386 30424 30387 30429 30434
subst 30386 30387 30382 30423 30435
subst 30385 30383 30382 30436 30433
+ 11564 13
+ 142 542
+ 30439 17551
= 30440 1
+ 1 30123
+ 127 30442
+ 5 30125
+ 142 30444
= 30445 1
+ 127 30123
+ 1 30447
+ 142 30125
+ 5 30449
= 30450 8
+ 142 25
= 30452 30037
spec 25336 5 25337
spec 30453 394 30454
refl 30448
law 30456
subst 30451 30447 30381 30455 30457
spec 11574 30123 25344
subst 30446 30448 30382 30458 30459
+ 394 13
+ 127 30461
+ 542 17551
+ 142 30463
= 30464 143
= 30463 1
+ 1 505
+ 5 24764
= 30468 8
refl 30467
law 30470
subst 30469 505 30123 30221 30471
spec 11551 5 30411
subst 30466 30467 30442 30472 30473
refl 30462
law 30475
subst 30465 30461 30442 30474 30476
+ 30439 1
+ 142 2669
= 30478 30479
= 17618 25333
all 30481
spec 23 127 3384
spec 30482 394 30483
spec 30480 13 30484
subst 30441 30462 30443 30477 30485
subst 30441 30443 30382 30460 30486
+ 11564 8
+ 30439 18
= 30489 30478
refl 30488
law 30491
subst 30490 8 13 17573 30492
+ 1 18
= 30376 30494
refl 30373
law 30496
subst 30495 11528 11564 30402 30497
subst 30380 30488 30438 30493 30498
subst 30380 30438 30382 30487 30499
subst 30380 30382 30383 30437 30500
subst 30379 128 17 30114 30501
subst 30377 505 142 30104 30502
mp 30374 30375 30503
intro 30504
mp 30372 3384 30505
intro 30506
gen 30507
mp 131 3384 30508
intro 30509
dne 30510
mp 30367 3384 30511
intro 30512
gen 30513
mp 146 3384 30514
intro 30515
dne 30516
intro 30517
intro 30518
gen 30519
gen 30520
gen 30521
gen 30522
mp 160 30362 30523
intro 30524
= 11572 17
spec 9367 8 3384
+ 394 18
= 30528 1
= 30528 13
= 1 22766
subst 30531 11591 127 3384 22884
subst 3506 127 11591 30532 6945
+ 1 29479
+ 22766 5
= 1 30535
= 30535 1
+ 23059 5
= 30538 1
+ 5 16789
spec 32 142 25196
+ 17 505
= 30542 25
spec 3944 1 3945
refl 11573
law 30545
subst 30543 143 16789 30544 30546
+ 23059 1
+ 17 2518
= 30548 30549
spec 20329 142 20330
spec 30550 1 30551
subst 30539 11573 30540 30547 30552
subst 30539 30540 30534 30541 30553
= 30535 13
spec 3944 5 3945
refl 11592
law 30557
subst 30555 11591 29479 30556 30558
subst 30537 30058 30534 30554 30559
subst 30536 11592 30534 30560 30558
+ 142 13
+ 394 17551
= 30563 1
+ 5 22766
= 30565 8
refl 30430
law 30567
subst 30566 11591 29479 30556 30568
spec 11552 1 11553
spec 25335 5 30570
subst 30564 30430 30534 30569 30571
= 30528 2518
refl 11572
law 30574
subst 30573 8 13 17573 30575
subst 30529 30562 30534 30572 30576
subst 30529 30534 11592 30561 30577
subst 30530 11591 127 30533 30578
subst 30529 128 17 30114 30579
mp 30526 30527 30580
intro 30581
mp 9369 3384 30582
intro 30583
gen 30584
mp 131 3384 30585
intro 30586
dne 30587
mp 2503 3384 30588
intro 30589
gen 30590
mp 131 3384 30591
intro 30592
dne 30593
intro 30594
intro 30595
gen 30596
gen 30597
gen 30598
mp 141 30525 30599
intro 30600
= 4508 1
spec 121 0 3384
= 3991 1
subst 30604 5 1 3384 4512
mp 30602 30603 30605
intro 30606
intro 30607
gen 30608
gen 30609
mp 126 30601 30610
intro 30611
= 13751 208
spec 115 51 3384
= 1 6
subst 30615 208 246 19458 29857
subst 19437 246 208 30616 19435
mp 30613 30614 30617
intro 30618
gen 30619
mp 118 30612 30620
intro 30621
spec 110 1 3384
mp 3 30623 16051
intro 30624
gen 30625
mp 113 30622 30626
intro 30627
= 8404 1
spec 105 0 3384
mp 30629 30630 19441
intro 30631
gen 30632
mp 108 30628 30633
intro 30634
* 1 0
= 30636 0
spec 100 0 3384
mul0 1
law 30639
mp 30637 30638 30640
intro 30641
gen 30642
mp 103 30635 30643
intro 30644
spec 95 1 3384
mp 56 30646 6380
intro 30647
gen 30648
mp 98 30645 30649
intro 30650
spec 90 51 3384
mp 53 30652 20022
intro 30653
gen 30654
mp 93 30651 30655
intro 30656
* 17 236
= 5884 30658
imp 84 30659
all 30660
* 59 0
* 5 30636
= 30662 30663
ind 84
* 69 0
= 30666 1
= 3728 70
= 1 16327
refl 30636
law 30670
subst 30669 30636 0 30640 30671
refl 16327
law 30673
subst 30668 0 30636 30672 30674
= 1 3728
mul0 5
law 30677
subst 30676 16327 0 30678 30674
subst 5111 16327 30663 30675 30679
mul0 59
law 30681
subst 30667 0 30663 30680 30682
mp 30664 30665 30683
* 378 6
= 30685 1
+ 82 69
* 378 5
+ 30688 378
= 30689 1
+ 83 69
+ 27928 378
= 30692 1
+ 59 5
* 17 30694
+ 69 17
* 127 30696
= 30697 268
= 1 29454
mulS 5 1
law 30700
refl 236
law 30702
subst 30699 236 30694 30701 30703
refl 30695
law 30705
subst 30698 30694 236 30704 30706
= 1 30697
* 127 818
+ 27928 268
= 30709 30710
spec 25733 59 25734
spec 30711 5 30712
subst 30708 30695 30691 30713 30706
subst 30693 30695 30658 30707 30714
= 30689 27118
refl 30687
law 30717
subst 30716 82 83 3384 30718
subst 30690 30691 30658 30715 30719
mulS 69 1
law 30721
subst 30686 30687 30658 30720 30722
intro 30723
gen 30724
mp 30661 30684 30725
gen 30726
gen 30727
mp 87 30657 30728
intro 30729
* 17583 5
= 30731 1
* 1 18
* 5 17583
= 30734 1
+ 2552 64
+ 7872 1069
= 30737 1
+ 70 64
+ 163 1069
= 30740 800
spec 66 1 3384
spec 65 5 30742
refl 30739
law 30744
subst 30741 64 59 30743 30745
= 30737 29529
spec 65 17 30742
refl 30736
law 30749
subst 30747 2552 70 30748 30750
subst 30738 30739 77 30746 30751
* 5 128
+ 7872 59
= 30753 30754
spec 73 17 20029
spec 30755 5 30756
subst 30735 30736 77 30752 30757
* 17583 1
* 1 17583
= 30759 30760
spec 66 18 3384
spec 30761 1 30762
subst 30732 30733 77 30758 30763
gen 30764
gen 30765
gen 30766
mp 81 30730 30767
intro 30768
* 17 29653
+ 69 235
= 30770 30771
imp 72 30772
all 30773
* 5 8404
+ 59 16327
= 30775 30776
ind 72
* 17 4508
= 30779 1
+ 59 0
+ 69 0
= 30782 818
refl 30781
law 30784
subst 30783 0 16327 30679 30785
= 1 30782
add0 59
law 30788
subst 30787 30781 59 30789 30785
subst 7936 30781 30776 30786 30790
= 30779 70
refl 30775
law 30793
subst 30792 8404 1 19441 30794
subst 30780 59 30776 30791 30795
mp 30777 30778 30796
* 127 29668
= 30798 1
* 17 9
* 127 29666
= 30801 1
+ 68 17
* 127 18
+ 30804 127
= 30805 1
+ 71 17
+ 378 163
+ 30808 127
= 30809 1
+ 70 17
+ 69 30811
+ 163 127
+ 378 30813
= 30814 787
mulS 17 1
law 30816
subst 29381 235 30811 30817 29383
refl 30812
law 30819
subst 30815 30811 235 30818 30820
+ 30808 1
+ 378 800
= 30822 30823
+ 16103 1
+ 751 8
= 30825 30826
all 30827
spec 23 69 3384
spec 30828 70 30829
spec 30824 17 30830
subst 30810 30812 30771 30821 30831
= 30805 3984
refl 30803
law 30834
subst 30833 68 71 3384 30835
subst 30806 30807 30771 30832 30836
mulS 17 8
law 30838
subst 30802 30803 30771 30837 30839
= 30798 268
refl 30770
law 30842
subst 30841 29653 9 29671 30843
subst 30799 30800 30771 30840 30844
intro 30845
gen 30846
mp 30774 30797 30847
gen 30848
gen 30849
mp 75 30769 30850
intro 30851
= 236 28689
imp 65 30853
all 30854
= 30636 48
ind 65
= 16327 1
subst 30858 0 48 22399 30640
mp 30856 30857 30859
= 29454 1
= 30696 1
+ 64 5
* 6 17
= 1 30864
spec 62 1 3384
spec 61 5 30866
refl 28689
law 30868
subst 30865 28689 30863 30867 30869
= 30696 42
refl 30694
law 30872
subst 30871 59 64 3384 30873
subst 30862 30863 28689 30870 30874
subst 30861 30694 28689 30875 30701
intro 30876
gen 30877
mp 30855 30860 30878
gen 30879
mp 67 30852 30880
intro 30881
* 6 208
+ 236 208
= 30883 30884
imp 61 30885
all 30886
+ 30636 0
= 28807 30888
ind 61
= 28811 1
+ 16327 0
= 1 30892
add0 30636
law 30894
refl 30888
law 30896
subst 30893 30888 30636 30895 30897
subst 5111 30636 30888 30898 30672
subst 30891 0 30888 30899 28815
mp 30889 30890 30900
* 183 6
= 30902 1
+ 22584 183
= 30904 1
+ 60 6
+ 69 5
+ 30907 183
= 30908 1
+ 60 5
s 30910
+ 30907 17
s 30912
= 30913 1
+ 30694 1
s 30915
+ 30696 5
s 30917
= 30918 1
+ 30694 208
+ 30696 6
= 30921 29882
refl 30920
law 30923
subst 30922 30694 236 30704 30924
= 1 30921
addS 30694 1
law 30927
subst 30926 30920 30916 30928 30924
subst 30919 30920 30884 30925 30929
= 30913 208
+ 30907 1
+ 818 5
= 30932 30933
+ 475 1
+ 787 5
= 30935 30936
all 30937
spec 29 59 3384
spec 30938 1 30939
spec 30934 5 30940
refl 30911
law 30942
subst 30931 30910 30915 30941 30943
subst 30914 30916 30884 30930 30944
addS 60 5
law 30946
subst 30909 30911 30884 30945 30947
= 30904 29886
subst 30949 58 60 3384 28931
subst 30905 30906 30884 30948 30950
mulS 6 1
law 30952
subst 30903 28929 30884 30951 30953
intro 30954
gen 30955
mp 30887 30901 30956
gen 30957
mp 63 30882 30958
intro 30959
* 51 208
= 30961 208
imp 56 30962
all 30963
* 51 0
= 30965 0
ind 56
mul0 51
law 30968
mp 30966 30967 30969
* 51 6
= 30971 1
+ 55 51
+ 1952 51
= 30974 1
+ 55 0
s 30976
+ 1952 0
s 30978
= 30979 1
subst 19451 55 1 3384 19453
= 30979 208
add0 55
law 30983
refl 30977
law 30985
subst 30982 30976 55 30984 30986
subst 30980 19424 208 30981 30987
addS 55 0
law 30989
subst 30975 30977 208 30988 30990
mulS 51 1
law 30992
subst 30972 30973 208 30991 30993
intro 30994
gen 30995
mp 30964 30970 30996
mp 57 30960 30997
intro 30998
= 3066 1
+ 30636 1
+ 16327 5
= 31002 1
= 31002 13
refl 31001
law 31005
subst 31004 30636 0 30640 31006
subst 31003 2 1 16051 31007
mulS 1 0
law 31009
subst 31000 31001 1 31008 31010
gen 31011
mp 54 30999 31012
intro 31013
* 0 208
= 31015 0
imp 49 31016
all 31017
= 1227 0
ind 49
mp 31019 31020 20171
* 0 6
= 31022 1
+ 48 0
+ 2825 0
= 31025 1
add0 48
law 31027
subst 31026 48 0 3384 31028
mulS 0 1
law 31030
subst 31023 31024 0 31029 31031
intro 31032
gen 31033
mp 31018 31021 31034
mp 50 31014 31035
intro 31036
= 128 25
imp 31038 11849
= 143 8
imp 31040 13820
all 31041
spec 40 17 3384
spec 31042 5 31043
spec 31039 1 31044
= 150 1
= 17121 1
spec 14 5 19434
subst 31047 13 8 31048 3384
subst 31046 42 8 31049 17152
mp 36 31045 31050
intro 31051
gen 31052
gen 31053
gen 31054
mp 47 31037 31055
intro 31056
+ 17 208
= 31058 29653
imp 31059 37
imp 38 31060
all 31061
= 4508 8404
imp 31063 119
ind 38
subst 30604 8404 1 19441 3384
subst 768 4508 1 31066 29898
intro 31067
mp 31064 31065 31068
= 29931 9
inj 25 8
law 31071
+ 127 6
= 31073 1
subst 31074 29653 9 29671 3384
= 1 31073
addS 17 1
law 31077
refl 31058
law 31079
subst 31076 31058 29931 31078 31080
subst 29934 31058 9 31075 31081
mp 31070 31072 31082
mp 36 3384 31083
intro 31084
intro 31085
gen 31086
mp 31062 31069 31087
gen 31088
gen 31089
mp 41 31057 31090
intro 31091
+ 127 18
= 31093 1
+ 17583 5
= 31095 1
+ 17551 1
+ 17668 1
= 31098 25587
spec 20329 17 20330
spec 31099 1 31100
= 31095 13
spec 3985 5 3986
refl 19
law 31104
subst 31102 18 17551 31103 31105
subst 31096 31097 31 31101 31106
= 1 31095
+ 17583 1
= 31109 25586
spec 11594 5 11595
spec 31110 1 31111
subst 31108 19 20 31112 31105
subst 31094 19 31 31107 31113
gen 31114
gen 31115
gen 31116
mp 35 31092 31117
intro 31118
+ 17 13
+ 150 17
= 1 31121
spec 11594 1 11595
spec 20328 5 31123
refl 26
law 31125
subst 31122 26 31120 31124 31126
= 31093 128
refl 20
law 31129
subst 31128 8 13 17573 31130
subst 31094 31120 26 31127 31131
subst 31096 20 26 31132 31112
gen 31133
gen 31134
gen 31135
mp 30 31119 31136
intro 31137
+ 18 208
+ 17 29653
= 31139 31140
imp 21 31141
all 31142
+ 8 0
+ 5 8404
= 31144 31145
ind 21
+ 18 0
= 31148 1
= 18 25
= 1 4508
refl 8404
law 31152
subst 31151 8404 1 19441 31153
refl 8
law 31155
subst 31150 1 8404 31154 31156
add0 8
law 31158
subst 31149 8 31145 31157 31159
mp 31146 31147 31160
+ 17583 6
= 31162 1
s 19
s 31095
= 31165 1
s 20
s 31093
= 31168 1
+ 17 9
+ 127 29666
= 31171 128
refl 31170
law 31173
subst 31172 9 29653 29674 31174
= 1 31171
addS 17 8
law 31177
subst 31176 31170 31167 31178 31174
subst 31169 31170 31140 31175 31179
= 31165 208
refl 31164
law 31182
subst 31181 19 20 3384 31183
subst 31166 31167 31140 31180 31184
addS 18 1
law 31186
subst 31163 31164 31140 31185 31187
intro 31188
gen 31189
mp 31143 31161 31190
gen 31191
gen 31192
mp 24 31138 31193
intro 31194
= 29653 27297
imp 14 31196
all 31197
= 8404 2
ind 14
= 1 17608
refl 2
law 31202
subst 31201 2 1 16051 31203
subst 30602 1 2 31204 19441
mp 31199 31200 31205
s 13
= 1 27300
spec 11 1 3384
spec 10 5 31209
subst 31208 27297 31207 31210 27325
= 29666 208
refl 9
law 31213
subst 31212 8 13 3384 31214
subst 29667 31207 27297 31211 31215
subst 29894 9 27297 31216 29671
intro 31217
gen 31218
mp 31198 31206 31219
gen 31220
mp 16 31195 31221
intro 31222
+ 6 208
s 29653
= 31224 31225
imp 10 31226
all 31227
+ 208 0
= 31229 19438
ind 10
+ 6 0
= 31232 1
subst 29838 1 8404 31154 29857
add0 208
law 31235
subst 31233 208 19438 31234 31236
mp 31230 31231 31237
+ 183 6
= 31239 1
s 7
s 27303
= 31242 1
s 9
s 29666
= 31245 208
refl 31244
law 31247
subst 31246 9 29653 29674 31248
= 31242 208
refl 31241
law 31251
subst 31250 7 9 3384 31252
subst 31243 31244 31225 31249 31253
addS 6 1
law 31255
subst 31240 31241 31225 31254 31256
intro 31257
gen 31258
mp 31228 31238 31259
gen 31260
mp 12 31223 31261
intro 31262
+ 0 208
= 31264 208
imp 3 31265
all 31266
= 20166 0
ind 3
mp 31268 31269 20168
+ 0 6
= 31271 1
s 2
s 17608
= 31274 208
refl 31273
law 31276
subst 31275 2 1 3384 31277
addS 0 1
law 31279
subst 31272 31273 208 31278 31280
intro 31281
gen 31282
mp 31267 31270 31283
mp 4 31263 31284"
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
noncomputable def part18 := take Peanis.Theory.pa part17.rest 10
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 13
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 5
theorem result20 : part20.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part20.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 10 result18
    (link Peanis.Theory.pa target part18.rest 13 result19
    (link Peanis.Theory.pa target part19.rest 5 result20 bodyOk)))))))))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n3) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n3) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n1 = 0) → (n4 = 0)) → (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n5) = n1) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n6 : Nat, (((n0 * n6) = n5) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = n0))))) → ((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((n3 * n4) = n0)))))) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 * n4) = (n0 * n1)) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (n0 * n1)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) * n1) = n0) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((n0 = 0) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 * n3)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → (((∀ n3 : Nat, (((n0 * n3) = (n1 * n2)) → False)) → False) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False)) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((n0 = n1) → False)) → ((((n0 = n1) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) ∧ ((n6 * n3) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n3)) → False)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n1 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) ∧ ((n6 * n5) = n1))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → (((n1 = 0) → False) → ((∃ n6 : Nat, ((n0 * n6) = n5)) → False)))))) → (n2 = n4)))))))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((n3 * n4) = n0))))) → (∃ n3 : Nat, ((n0 * n3) = (n1 * n2)))) ∧ ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((n3 * n4) = n0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∀ n3 : Nat, (((∃ n4 : Nat, ((n3 * n4) = (n0 * n1))) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (n0 * n1))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (n3 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (∃ n3 : Nat, ((n2 * n3) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (n0 * n1))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (n0 * n1)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 * n4)) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + (n3 * n4)))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * (Nat.succ 0))) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) * n1) = n0))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))))))))))))))))) ∧ (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((n0 = 0) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n4) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n4) * n6))) + n3))))))))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 * n5) = n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 * n3))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (n1 * n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 * n3)) * n6))) + n4))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * n0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n0))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((∃ n5 : Nat, (((Nat.succ (n4 * n0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (n4 * n0))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → ((∃ n3 : Nat, ((n0 * n3) = (n1 * n2))) → False))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → False)) ∧ (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((n0 = n1) → False)) ∧ (((n0 = n1) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))))))))))))) :=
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
