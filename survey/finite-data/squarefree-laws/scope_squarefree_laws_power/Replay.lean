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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
s 5
+ 17 3
= 18 12
imp 19 7
all 20
imp 21 7
v n3
= 11 23
imp 24 7
all 25
imp 26 7
imp 27 7
imp 22 28
imp 10 29
all 30
= 3 1
imp 32 7
= 3 5
imp 33 34
imp 16 35
all 36
imp 37 7
imp 10 38
imp 39 7
imp 31 40
imp 16 41
imp 10 42
all 43
all 44
* 2 3
= 46 5
imp 47 7
all 48
imp 49 7
imp 50 7
s 2
= 18 52
imp 53 7
all 54
imp 55 7
imp 16 7
imp 56 57
imp 10 58
all 59
imp 51 60
all 61
v n4
= 18 63
imp 64 7
all 65
imp 66 7
imp 67 28
imp 10 68
all 69
imp 67 57
imp 10 71
all 72
imp 70 73
imp 16 74
all 75
all 76
all 77
+ 52 3
= 79 5
imp 80 7
all 81
imp 82 7
+ 46 1
= 5 84
imp 85 7
all 86
imp 87 7
+ 12 2
= 18 89
imp 90 7
all 91
imp 92 7
imp 93 28
imp 10 94
all 95
imp 57 96
imp 31 97
imp 88 98
imp 83 99
all 100
all 101
= 4 23
imp 103 7
all 104
imp 105 7
= 11 63
imp 107 7
all 108
imp 109 7
= 3 23
imp 33 111
imp 110 112
all 113
imp 114 7
imp 106 115
imp 116 7
* 12 5
= 118 23
* 23 3
= 120 12
imp 121 7
all 122
imp 123 7
imp 124 7
* 5 5
* 126 3
= 127 63
imp 128 7
all 129
imp 130 7
= 127 12
imp 132 7
all 133
imp 134 7
imp 131 135
imp 125 136
imp 119 137
imp 40 138
imp 117 139
all 140
all 141
all 142
all 143
= 5 0
imp 145 7
s 12
+ 147 3
= 148 126
imp 149 7
all 150
imp 151 7
= 127 23
imp 153 7
all 154
imp 155 7
imp 156 7
imp 40 157
all 158
imp 31 159
imp 152 160
imp 146 161
all 162
all 163
imp 158 7
imp 165 7
all 166
imp 167 7
imp 135 168
imp 33 169
all 170
all 171
= 12 0
= 3 0
imp 173 174
+ 1 3
= 176 23
imp 177 7
all 178
imp 179 7
* 23 5
+ 181 3
= 182 12
imp 183 7
imp 67 184
imp 185 7
imp 186 7
all 187
imp 188 7
imp 180 189
imp 190 7
imp 175 191
imp 192 7
* 12 3
= 194 5
imp 193 195
imp 124 196
all 197
all 198
all 199
= 4 2
imp 201 7
all 202
imp 203 7
= 11 2
imp 205 7
all 206
imp 207 7
= 3 2
imp 33 209
imp 208 210
all 211
imp 212 7
imp 204 213
imp 214 7
= 4 12
imp 216 7
all 217
imp 218 7
= 3 12
imp 33 220
imp 27 221
all 222
imp 223 7
imp 219 224
imp 225 7
imp 195 7
all 227
imp 228 7
= 5 3
imp 229 230
imp 230 229
imp 232 7
imp 231 233
imp 234 7
imp 40 235
imp 226 236
all 237
all 238
imp 239 7
imp 215 240
imp 241 7
imp 242 7
imp 200 243
imp 244 7
imp 245 7
imp 172 246
imp 247 7
imp 248 7
imp 164 249
imp 250 7
imp 251 7
imp 144 252
imp 253 7
imp 254 7
imp 102 255
imp 256 7
imp 257 7
imp 78 258
imp 259 7
imp 260 7
imp 62 261
imp 262 7
imp 263 7
imp 45 264
imp 265 7
imp 135 7
imp 40 267
all 268
imp 40 269
all 270
* 23 12
= 127 272
imp 273 7
all 274
imp 275 7
imp 276 7
imp 40 277
all 278
imp 16 32
imp 27 280
all 281
imp 269 7
imp 159 283
imp 284 7
imp 285 7
imp 282 286
imp 287 7
imp 279 288
imp 288 279
imp 290 7
imp 289 291
imp 292 7
all 293
all 294
= 12 1
imp 296 7
* 1 5
s 298
= 4 299
imp 300 7
all 301
imp 302 7
* 3 299
+ 304 1
= 12 305
imp 306 7
all 307
imp 308 7
imp 309 7
imp 303 310
imp 311 7
v n6
= 148 313
imp 314 7
all 315
imp 316 7
* 147 23
s 318
= 18 319
imp 320 7
all 321
imp 322 7
* 3 319
+ 324 5
= 63 325
imp 326 7
all 327
imp 328 7
imp 329 7
imp 323 330
imp 331 7
v n7
* 5 333
s 334
+ 335 3
s 147
* 337 23
s 338
= 336 339
imp 340 7
all 341
imp 342 7
* 3 339
+ 344 334
= 63 345
imp 346 7
all 347
imp 348 7
imp 349 7
imp 343 350
imp 351 7
imp 332 352
imp 317 353
all 354
all 355
s 23
+ 357 3
s 63
* 359 5
s 360
= 358 361
imp 362 7
all 363
imp 364 7
* 3 361
+ 366 23
= 12 367
imp 368 7
all 369
imp 370 7
imp 371 7
imp 365 372
imp 373 7
imp 374 7
imp 356 375
imp 376 7
imp 377 7
imp 312 378
imp 379 7
imp 380 7
all 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 131 7
imp 40 387
all 388
= 5 1
imp 390 7
imp 389 391
imp 392 7
imp 269 393
imp 393 269
imp 395 7
imp 394 396
imp 397 7
imp 386 398
imp 146 399
imp 297 400
all 401
all 402
all 403
+ 5 3
= 405 12
imp 406 7
all 407
imp 408 7
imp 409 7
imp 156 410
imp 411 7
imp 412 7
imp 40 413
imp 414 7
imp 415 7
all 416
imp 417 7
imp 135 418
imp 10 419
all 420
all 421
imp 386 7
all 423
imp 424 7
all 425
all 426
imp 427 7
imp 422 428
imp 429 7
imp 430 7
imp 404 431
imp 432 7
imp 433 7
imp 295 434
imp 435 7
imp 436 7
imp 271 437
imp 438 7
imp 439 7
imp 266 440
imp 441 7"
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
= 48 5
imp 246 89
all 247
imp 248 89
imp 249 206
all 250
+ 51 1
= 252 5
imp 253 89
all 254
imp 255 89
= 25 69
imp 257 89
all 258
imp 259 89
imp 256 260
all 261
all 262
= 70 5
imp 264 89
all 265
imp 266 89
imp 207 123
imp 267 268
all 269
all 270
* 127 1
= 272 17
imp 273 89
all 274
imp 275 89
= 272 5
imp 277 89
all 278
imp 279 89
imp 267 280
imp 276 281
all 282
all 283
all 284
s 51
+ 286 1
= 287 5
imp 288 89
all 289
imp 290 89
= 59 17
imp 292 89
all 293
imp 294 89
= 7 17
imp 296 89
all 297
imp 298 89
= 59 127
imp 300 89
all 301
imp 302 89
imp 303 89
imp 299 304
imp 291 305
all 306
= 1 51
imp 308 89
= 1 5
imp 309 310
imp 295 311
all 312
imp 313 89
imp 291 314
imp 315 89
imp 307 316
imp 295 317
imp 291 318
all 319
all 320
imp 188 123
all 322
all 323
* 286 1
= 325 5
imp 326 89
all 327
imp 328 89
imp 329 89
s 286
= 7 331
imp 332 89
all 333
imp 334 89
imp 295 89
imp 335 336
imp 291 337
all 338
imp 330 339
all 340
= 7 142
imp 342 89
all 343
imp 344 89
imp 345 304
imp 291 346
all 347
imp 345 336
imp 291 349
all 350
imp 348 351
imp 295 352
all 353
all 354
all 355
imp 215 299
all 357
all 358
imp 201 89
imp 360 219
all 361
all 362
+ 331 1
= 364 5
imp 365 89
all 366
imp 367 89
+ 325 51
= 5 369
imp 370 89
all 371
imp 372 89
+ 17 286
= 7 374
imp 375 89
all 376
imp 377 89
imp 378 304
imp 291 379
all 380
imp 336 381
imp 307 382
imp 373 383
imp 368 384
all 385
all 386
imp 231 89
all 388
imp 389 89
imp 390 206
all 391
imp 295 295
imp 102 393
all 394
imp 395 89
imp 92 396
imp 397 89
imp 398 89
imp 102 399
imp 400 89
all 401
imp 256 212
all 403
= 252 6
imp 405 89
all 406
imp 407 89
all 408
s 127
= 7 410
imp 411 89
all 412
imp 413 89
* 410 1
+ 415 5
= 416 17
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 423 89
all 424
imp 425 89
all 426
all 427
= 7 127
imp 429 89
all 430
imp 431 89
+ 69 1
= 433 127
imp 434 89
imp 432 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 256 443
all 444
all 445
= 17 0
= 1 127
imp 447 448
= 252 127
imp 450 89
all 451
imp 452 89
+ 272 5
= 454 142
imp 455 89
all 456
imp 457 89
imp 458 89
imp 432 459
imp 460 89
imp 453 461
imp 462 89
imp 449 463
imp 464 89
imp 437 465
all 466
all 467
all 468
all 469
= 5 0
= 1 17
imp 471 472
= 252 17
imp 474 89
all 475
imp 476 89
+ 70 5
= 478 127
imp 479 89
all 480
imp 481 89
imp 482 89
imp 299 483
imp 484 89
imp 477 485
imp 486 89
imp 473 487
imp 488 89
imp 489 89
all 490
imp 491 89
all 492
all 493
= 59 142
imp 495 89
all 496
imp 497 89
imp 303 295
imp 498 499
all 500
imp 501 89
imp 295 502
imp 503 89
imp 504 89
imp 303 505
imp 506 89
imp 498 295
imp 303 508
all 509
imp 510 89
imp 303 511
imp 512 89
imp 513 89
imp 295 514
imp 515 89
imp 507 516
all 517
all 518
all 519
= 272 18
imp 521 89
all 522
imp 523 89
imp 524 280
imp 276 525
all 526
all 527
all 528
imp 524 276
imp 280 530
all 531
all 532
all 533
+ 17 163
+ 0 272
= 535 536
imp 537 89
all 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 267
all 544
all 545
v n5
* 547 5
+ 142 548
* 547 1
+ 127 550
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
all 556
imp 557 89
+ 127 548
+ 17 550
= 559 560
imp 561 89
all 562
imp 563 89
imp 564 89
all 565
imp 566 89
= 549 560
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 567 574
imp 558 575
all 576
all 577
all 578
all 579
* 142 5
+ 127 581
* 142 1
+ 17 583
= 582 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
+ 17 581
+ 127 583
= 592 593
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 591 600
all 601
all 602
all 603
= 583 127
imp 605 89
all 606
imp 607 89
imp 591 567
imp 608 609
all 610
all 611
all 612
all 613
imp 267 543
all 615
all 616
= 59 547
imp 618 89
all 619
imp 620 89
imp 621 295
imp 498 622
all 623
imp 624 89
imp 498 625
imp 626 89
imp 627 89
imp 303 628
imp 629 89
imp 303 622
all 631
imp 632 89
imp 498 633
imp 634 89
imp 635 89
imp 295 636
imp 637 89
imp 630 638
imp 558 639
all 640
all 641
all 642
all 643
imp 447 471
* 127 17
+ 646 1
= 647 142
imp 648 89
imp 345 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 453 654
imp 655 89
imp 645 656
imp 657 89
imp 437 658
all 659
all 660
all 661
all 662
imp 471 206
imp 477 440
imp 665 89
imp 664 666
imp 667 89
imp 668 89
all 669
imp 670 89
all 671
all 672
s 142
+ 674 1
s 547
= 675 676
imp 677 89
all 678
imp 679 89
* 674 5
+ 681 127
= 682 547
* 674 1
+ 684 17
= 685 547
imp 686 219
imp 683 687
imp 680 688
all 689
all 690
all 691
all 692
all 693
all 694
+ 410 1
= 696 547
imp 697 89
all 698
imp 699 89
* 142 127
+ 701 17
= 702 547
imp 703 89
imp 700 704
imp 705 89
= 7 547
imp 707 89
all 708
imp 709 89
+ 581 1
= 711 547
imp 712 89
imp 710 713
imp 714 89
= 127 5
= 17 1
imp 717 89
imp 716 718
imp 719 89
imp 715 720
imp 706 721
all 722
all 723
all 724
all 725
all 726
all 727
imp 465 437
imp 658 729
imp 453 730
all 731
all 732
all 733
all 734
imp 465 434
imp 658 736
all 737
all 738
all 739
all 740
+ 142 272
= 535 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 489 749
all 750
all 751
all 752
= 127 0
= 5 17
imp 754 755
= 252 142
imp 757 89
all 758
imp 759 89
= 184 142
imp 761 89
all 762
imp 763 89
+ 583 17
= 765 127
imp 766 89
all 767
imp 768 89
imp 769 89
imp 764 770
imp 771 89
imp 760 772
imp 773 89
imp 756 774
imp 775 89
imp 621 508
all 777
imp 778 89
imp 303 779
imp 780 89
imp 781 89
imp 498 782
imp 783 89
imp 638 784
imp 776 785
all 786
all 787
all 788
all 789
= 25 127
imp 791 89
all 792
imp 793 89
imp 507 89
all 795
imp 796 89
imp 794 797
all 798
all 799
all 800
all 797
all 802
* 646 1
= 804 163
imp 805 89
all 806
imp 807 89
imp 267 808
all 809
all 810
all 811
imp 447 89
imp 808 267
imp 813 814
all 815
all 816
all 817
= 272 547
imp 819 89
all 820
imp 821 89
= 272 142
imp 823 89
all 824
imp 825 89
v n6
= 59 827
imp 828 89
all 829
imp 830 89
imp 621 498
imp 831 832
all 833
imp 834 89
imp 826 835
imp 836 89
imp 837 89
imp 822 838
imp 839 89
* 17 547
= 59 841
imp 842 89
all 843
imp 844 89
* 17 142
= 59 846
imp 847 89
all 848
imp 849 89
* 17 127
= 59 851
imp 852 89
all 853
imp 854 89
imp 850 855
imp 845 856
imp 840 857
all 858
all 859
all 860
all 861
all 862
imp 119 267
all 864
all 865
imp 295 308
imp 303 867
all 868
= 55 17
imp 870 89
all 871
imp 872 89
= 59 51
imp 874 89
all 875
imp 876 89
imp 295 877
imp 303 878
all 879
imp 880 89
imp 97 881
imp 882 89
imp 883 89
imp 873 884
imp 885 89
imp 869 886
all 887
all 888
= 272 69
imp 890 89
all 891
imp 892 89
imp 276 893
all 894
all 895
all 896
imp 303 308
imp 295 898
all 899
= 59 646
imp 901 89
all 902
imp 903 89
imp 904 303
imp 303 904
imp 906 89
imp 905 907
imp 908 89
imp 900 909
all 910
all 911
all 912
imp 498 867
all 914
imp 869 915
imp 276 916
all 917
all 918
all 919
imp 498 308
imp 295 921
all 922
imp 904 295
imp 295 904
imp 925 89
imp 924 926
imp 927 89
imp 923 928
all 929
all 930
all 931
imp 869 900
all 933
all 934
= 59 701
imp 936 89
all 937
imp 938 89
imp 939 867
all 940
imp 869 89
imp 915 942
imp 943 89
imp 941 944
imp 944 941
imp 946 89
imp 945 947
imp 948 89
all 949
all 950
all 951
= 287 17
imp 953 89
all 954
imp 955 89
imp 309 472
imp 303 957
all 958
imp 959 89
imp 956 960
imp 961 89
imp 267 89
imp 869 963
imp 963 869
imp 965 89
imp 964 966
imp 967 89
imp 962 968
all 969
all 970
imp 267 119
imp 864 89
imp 972 973
imp 974 89
imp 316 975
imp 962 976
all 977
all 978
= 287 127
imp 980 89
all 981
imp 982 89
imp 309 448
imp 498 984
all 985
imp 986 89
imp 983 987
imp 988 89
= 69 127
imp 276 89
* 5 5
* 992 1
= 993 142
imp 994 89
all 995
imp 996 89
= 993 17
imp 998 89
all 999
imp 1000 89
imp 997 1001
imp 991 1002
imp 990 1003
imp 316 1004
imp 989 1005
all 1006
all 1007
all 1008
all 1009
imp 316 291
all 1011
imp 471 89
= 184 992
imp 1014 89
all 1015
imp 1016 89
= 993 127
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 316 1022
all 1023
imp 307 1024
imp 1017 1025
imp 1013 1026
all 1027
all 1028
imp 316 89
imp 310 89
imp 1031 89
imp 309 1032
imp 1033 89
imp 1034 89
imp 295 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1030 1040
imp 291 1041
all 1042
imp 207 1013
imp 267 1044
all 1045
all 1046
imp 299 89
imp 291 1048
imp 1049 89
imp 1050 89
imp 295 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1030 1056
imp 291 1057
all 1058
* 0 0
+ 1060 1
= 1061 0
imp 1062 89
all 1063
imp 1064 89
* 51 51
= 252 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1065 1071
imp 1072 89
s 992
+ 1074 1
* 6 6
= 1075 1076
imp 1077 89
all 1078
imp 1079 89
all 1080
+ 992 1
= 1082 992
imp 1083 89
all 1084
imp 1085 89
imp 1080 89
imp 1086 1087
imp 1088 89
all 1089
= 1082 17
imp 1091 89
all 1092
imp 1093 89
= 184 1076
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1094 1099
imp 1100 89
= 1082 410
imp 1102 89
all 1103
imp 1104 89
s 410
+ 1106 1
= 1107 1076
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1101 1117
all 1118
all 1119
imp 1101 89
all 1121
imp 1122 89
all 1123
= 5 51
imp 1125 89
imp 202 1030
imp 1126 1127
imp 267 1128
all 1129
all 1130
imp 201 1030
imp 956 1132
imp 267 1133
all 1134
all 1135
= 675 127
imp 1137 89
all 1138
imp 1139 89
s 161
+ 1141 1
= 1142 163
imp 1143 89
all 1144
imp 1145 89
imp 123 1146
imp 477 1147
imp 1140 1148
all 1149
all 1150
all 1151
all 1152
= 7 992
imp 1154 89
all 1155
imp 1156 89
imp 291 1157
all 1158
imp 1101 299
imp 956 1160
all 1161
all 1162
all 1160
imp 291 1164
all 1165
* 17 17
+ 1167 1
= 1168 127
imp 1169 89
all 1170
imp 1171 89
= 1082 127
imp 1173 89
all 1174
imp 1175 89
= 696 1076
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1176 1181
imp 1182 89
imp 1183 123
imp 1172 1184
all 1185
all 1186
all 1187
all 1184
imp 1189 336
imp 291 1190
all 1191
imp 1192 89
imp 291 1193
imp 1194 89
imp 316 1195
imp 1195 316
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
imp 219 304
imp 291 1202
all 1203
imp 1204 962
imp 1098 1205
imp 956 1206
all 1207
all 1208
= 287 286
imp 1210 89
all 1211
imp 1212 89
= 59 286
imp 1214 89
all 1215
imp 1216 89
= 1 286
imp 309 1218
imp 1217 1219
all 1220
imp 1221 89
imp 1213 1222
imp 1223 89
imp 316 336
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 309 1229
all 1230
imp 295 119
imp 267 1232
all 1233
all 1234
imp 877 308
all 1236
imp 877 89
imp 316 1238
all 1239
imp 1229 309
imp 1241 89
imp 1230 1242
imp 1243 89
all 1244
imp 1023 89
imp 1246 89
all 1247
imp 1248 89
imp 1001 1249
imp 309 1250
all 1251
all 1252
imp 447 206
+ 163 1
= 1255 142
imp 1256 89
imp 345 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 453 1262
imp 1263 89
imp 1254 1264
imp 1265 89
imp 1266 119
imp 658 1267
all 1268
all 1269
all 1270
all 1271
= 1255 17
imp 1273 89
imp 345 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 453 1279
imp 1280 89
imp 1254 1281
imp 1282 89
imp 1283 264
imp 276 1284
all 1285
all 1286
all 1287
imp 316 256
all 1289
imp 1001 89
imp 316 1291
all 1292
imp 316 1293
all 1294
imp 280 89
imp 893 89
imp 1296 1297
imp 991 1298
imp 989 1299
all 1300
all 1301
all 1302
imp 498 898
all 1304
imp 1305 868
all 1306
all 1307
all 1308
= 993 646
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 316 1314
all 1315
imp 1293 89
imp 1024 1317
imp 1318 89
imp 1319 89
imp 869 1320
imp 1321 89
imp 1316 1322
imp 1322 1316
imp 1324 89
imp 1323 1325
imp 1326 89
all 1327
all 1328
* 51 5
s 1330
= 287 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 51
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
= 184 0
imp 1345 89
all 1346
imp 1347 89
* 183 127
s 1349
= 7 1350
imp 1351 89
all 1352
imp 1353 89
* 1 1350
+ 1355 5
= 142 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1354 1361
imp 1362 89
* 5 547
s 1364
+ 1365 1
s 183
* 1367 127
s 1368
= 1366 1369
imp 1370 89
all 1371
imp 1372 89
* 1 1369
+ 1374 1364
= 142 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1373 1380
imp 1381 89
imp 1363 1382
imp 1348 1383
all 1384
all 1385
imp 1344 89
imp 1386 1387
imp 1388 89
imp 1389 89
imp 1344 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
all 1398
= 252 69
imp 1400 89
all 1401
imp 1402 89
imp 256 1403
imp 477 1404
all 1405
all 1406
= 8 127
imp 1408 89
all 1409
imp 1410 89
imp 1411 295
imp 256 1412
all 1413
imp 136 89
imp 1414 1415
imp 1416 89
imp 1417 89
imp 256 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
all 1423
all 1424
* 1350 1
+ 1426 5
= 1427 142
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1354 1432
imp 1433 89
imp 1434 1363
all 1435
all 1436
all 1437
all 1438
imp 1363 89
all 1440
imp 1441 89
all 1442
all 1443
all 1444
* 5 992
s 1446
= 58 1447
imp 1448 89
all 1449
imp 1450 89
imp 256 1451
all 1452
* 646 59
* 163 70
= 1454 1455
all 1456
all 1457
all 1458
all 1459
= 8 142
imp 1461 89
all 1462
imp 1463 89
imp 1464 621
imp 256 1465
all 1466
* 183 547
s 1468
* 1469 5
* 410 547
s 1471
* 1472 1
s 1473
= 1470 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 299 1481
imp 794 1482
imp 1467 1483
imp 760 1484
all 1485
all 1486
all 1487
all 1488
s 70
* 5 1490
+ 1491 1
* 17 1492
s 1493
s 69
* 1495 1490
= 1494 1496
all 1497
all 1498
all 1499
imp 219 303
imp 256 1501
all 1502
* 6 142
s 1504
* 1505 1
* 410 142
s 1507
* 1508 17
s 1509
= 1506 1510
imp 1511 89
all 1512
imp 1513 89
imp 432 1514
all 1515
imp 1516 89
all 1517
imp 1518 89
imp 1503 1519
imp 477 1520
all 1521
all 1522
s 415
+ 646 5
* 1524 1525
+ 17 1526
* 1 1525
+ 1528 17
* 1529 410
+ 1530 5
= 1527 1531
all 1532
all 1533
all 1534
all 1535
= 184 1508
imp 1537 89
all 1538
imp 1539 89
* 1 1508
+ 1541 17
= 547 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
* 1508 1
= 1550 5
imp 1551 89
all 1552
imp 1553 89
+ 547 5
= 1555 1542
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1540 1560
imp 1561 89
imp 1554 1562
imp 1549 1563
all 1564
all 1565
all 1566
all 1567
all 1568
imp 1411 498
imp 256 1570
all 1571
= 5 1542
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1540 1577
imp 1578 89
= 184 547
imp 1580 89
all 1581
imp 1582 89
* 183 827
s 1584
= 7 1585
imp 1586 89
all 1587
imp 1588 89
v n7
* 1 1585
+ 1591 5
= 1590 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1589 1597
imp 1598 89
= 127 1592
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1589 1604
imp 1605 89
imp 1599 1606
imp 1583 1607
all 1608
all 1609
imp 1610 89
imp 1579 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1411 1616
imp 1572 1617
imp 453 1618
all 1619
all 1620
all 1621
all 1622
imp 1363 1464
all 1624
all 1625
all 1626
all 1627
= 184 410
imp 1629 89
all 1630
imp 1631 89
+ 415 17
= 1633 142
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1632 1638
imp 1639 89
= 416 142
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 414 1645
imp 1646 89
imp 1647 119
imp 1640 1648
all 1649
all 1650
all 1651
all 1652
imp 1363 1434
all 1654
all 1655
all 1656
all 1657
= 7 1508
imp 1659 89
all 1660
imp 1661 89
+ 1541 5
= 547 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 119
imp 1549 1671
all 1672
all 1673
all 1674
all 1675
all 1676
= 143 5
imp 1678 89
all 1679
imp 1680 89
* 183 142
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 127 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1599 1696
imp 1583 1697
all 1698
all 1699
imp 1700 89
all 1701
imp 1702 89
imp 1681 1703
imp 1414 1704
imp 256 1705
all 1706
all 1707
all 1708
all 1709
s 681
= 696 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 127
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
= 184 827
imp 1725 89
all 1726
imp 1727 89
* 183 1590
s 1729
= 7 1730
imp 1731 89
all 1732
imp 1733 89
v n8
* 1 1730
+ 1736 5
= 1735 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1734 1742
imp 1743 89
imp 1744 1363
imp 1728 1745
all 1746
all 1747
imp 1748 89
imp 1724 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
all 1757
all 1758
all 1759
all 1760
* 183 1735
s 1762
= 7 1763
imp 1764 89
all 1765
imp 1766 89
v n9
* 1 1763
+ 1769 5
= 1768 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1767 1775
imp 1776 89
imp 1777 1599
imp 1583 1778
all 1779
all 1780
= 184 127
imp 1782 89
all 1783
imp 1784 89
= 547 1689
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1687 1790
imp 1791 89
imp 1792 1599
imp 1785 1793
imp 1781 1794
all 1795
all 1796
all 1797
all 1798
all 1799
all 1800
all 1801
* 5 1590
s 1803
+ 1804 1
= 1805 1369
imp 1806 89
all 1807
imp 1808 89
+ 1374 1803
= 142 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1363 1817
imp 1728 1818
all 1819
all 1820
imp 1724 89
imp 1821 1822
imp 1823 89
imp 1824 89
imp 1344 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
s 827
= 184 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 1818
all 1839
all 1840
* 127 547
s 1842
+ 1843 1
s 674
* 1845 5
s 1846
= 1844 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 1842
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1841 1861
imp 1862 89
imp 1863 89
imp 1344 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1833 1872
all 1873
all 1874
all 1875
imp 1833 89
all 1877
imp 1878 89
all 1879
all 1880
* 5 827
s 1882
+ 1883 1
= 1884 1369
imp 1885 89
all 1886
imp 1887 89
+ 1374 1882
= 142 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1363 1896
imp 1348 1897
all 1898
all 1899
= 696 1331
imp 1901 89
all 1902
imp 1903 89
+ 1336 127
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1900 1913
imp 1914 89
imp 1915 89
imp 1344 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 308
all 1925
all 1926
= 696 1847
imp 1928 89
all 1929
imp 1930 89
+ 1852 127
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1841 1940
imp 1941 89
imp 1942 89
imp 1344 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 184 1590
imp 1952 89
all 1953
imp 1954 89
* 5 1735
s 1956
+ 1957 1
= 1958 1369
imp 1959 89
all 1960
imp 1961 89
+ 1374 1956
= 142 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1363 1970
imp 1955 1971
all 1972
all 1973
* 676 5
s 1975
= 696 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 127
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1974 1990
imp 1991 89
imp 1992 89
imp 1344 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
* 1 127
= 5 2002
imp 2003 89
imp 2001 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1951 2009
all 2010
all 2011
all 2012
= 675 1976
imp 2014 89
all 2015
imp 2016 89
+ 1981 142
= 17 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2017 2023
imp 2024 89
imp 2025 89
imp 1974 2026
imp 2027 89
imp 2028 89
imp 1344 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2001 119
imp 2037 2038
all 2039
all 2040
all 2041
all 2042
* 5 1768
s 2044
+ 2045 1
= 2046 1369
imp 2047 89
all 2048
imp 2049 89
+ 1374 2044
= 142 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2050 2056
imp 2057 89
imp 1363 2058
imp 1728 2059
all 2060
all 2061
imp 2062 1822
imp 2063 89
imp 2064 89
imp 1344 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
+ 1735 827
= 184 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 2059
all 2079
all 2080
* 547 127
s 2082
+ 2083 1
+ 827 142
s 2085
* 2086 5
s 2087
= 2084 2088
imp 2089 89
all 2090
imp 2091 89
* 1 2088
+ 2093 2082
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2092 2099
imp 2100 89
imp 2101 89
imp 2081 2102
imp 2103 89
imp 2104 89
imp 1344 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2073 2113
all 2114
all 2115
imp 1833 2116
all 2117
all 2118
all 2119
= 184 1735
imp 2121 89
all 2122
imp 2123 89
imp 2124 2059
all 2125
all 2126
* 1834 5
s 2128
= 675 2129
imp 2130 89
all 2131
imp 2132 89
* 1 2129
+ 2134 142
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2133 2140
imp 2141 89
imp 2142 89
imp 2127 2143
imp 2144 89
imp 2145 89
imp 1344 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 1955 2059
all 2155
all 2156
imp 2157 1990
imp 2158 89
imp 2159 89
imp 1344 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 267
imp 2154 2169
imp 147 2170
all 2171
all 2172
all 2173
all 2174
all 2175
= 184 51
imp 2177 89
all 2178
imp 2179 89
imp 2180 1383
all 2181
all 2182
* 286 5
s 2184
= 696 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 127
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2183 2199
imp 2200 89
imp 2201 89
imp 1344 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
all 2210
= 17 51
imp 2212 89
imp 997 89
imp 316 2214
all 2215
imp 2216 1126
imp 2217 89
imp 1293 2218
imp 2218 1293
imp 2220 89
imp 2219 2221
imp 2222 89
imp 1833 2223
imp 1013 2224
imp 2213 2225
all 2226
all 2227
all 2228
imp 219 89
imp 1021 2230
imp 2231 89
imp 2232 89
imp 316 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 1001 2238
imp 291 2239
all 2240
all 2241
imp 1881 89
imp 2242 2243
imp 2244 89
imp 2245 89
imp 2229 2246
imp 2247 89
imp 2248 89
imp 1329 2249
imp 2250 89
imp 2251 89
imp 1295 2252
imp 2253 89
imp 979 89
imp 1224 2255
imp 2256 89
imp 2257 89
imp 1288 2258
imp 2259 89
imp 2260 89
imp 1253 2261
imp 2262 89
imp 2263 89
imp 1029 2264
imp 2265 89
imp 2266 89
imp 1010 2267
imp 2268 89
imp 2269 89
imp 387 2270
imp 2271 89
imp 2272 89
imp 356 2273
imp 2274 89
imp 2275 89
imp 341 2276
imp 2277 89
imp 2278 89
imp 321 2279
imp 2280 89
hyp
mp 321 2282 2282
mp 341 2282 2282
mp 356 2282 2282
mp 387 2282 2282
mp 1010 2282 2282
mp 1029 2282 2282
mp 1253 2282 2282
mp 1288 2282 2282
mp 1224 2282 2282
mp 979 2291 2282
intro 2292
mp 2257 2290 2293
intro 2294
mp 2260 2289 2295
intro 2296
mp 2263 2288 2297
intro 2298
mp 2266 2287 2299
intro 2300
mp 2269 2286 2301
intro 2302
mp 2272 2285 2303
intro 2304
mp 2275 2284 2305
intro 2306
mp 2278 2283 2307
intro 2308
mp 2281 2282 2309
mp 1295 2282 2282
mp 1329 2282 2282
mp 2229 2282 2282
mp 2242 2282 2282
mp 1881 2314 2282
intro 2315
mp 2245 2313 2316
intro 2317
mp 2248 2312 2318
intro 2319
mp 2251 2311 2320
intro 2321
mp 2254 2310 2322
intro 2323
intro 2324
spec 1244 1 2282
mp 1230 2282 2282
intro 2327
intro 2328
mp 1243 2326 2329
intro 2330
dne 2331
= 51 1
imp 2333 89
imp 291 2334
spec 204 51 2282
spec 2335 1 2336
mp 291 2337 2282
refl 1
law 2339
subst 310 1 51 2282 2340
mp 2333 2338 2341
intro 2342
mp 309 2332 2343
imp 1411 89
imp 997 2345
imp 2346 89
imp 2347 89
imp 316 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
spec 2351 1 2282
mp 316 2282 2282
* 1167 1
= 2356 142
imp 2357 89
all 2358
imp 2359 89
* 127 127
* 2361 1
= 2362 142
imp 2363 89
all 2364
imp 2365 89
= 2356 2361
imp 2367 89
all 2368
imp 2369 89
* 142 142
= 2362 2371
imp 2372 89
all 2373
imp 2374 89
* 2371 1
= 2376 5
imp 2377 89
all 2378
imp 2379 89
= 2362 5
imp 2381 89
all 2382
imp 2383 89
imp 2380 2384
imp 2375 2385
= 2376 17
imp 2387 89
all 2388
imp 2389 89
imp 267 2380
imp 2390 2391
all 2392
spec 284 992 2282
spec 2393 1167 2394
spec 2386 127 2395
* 1 1
* 992 2397
= 2398 1167
spec 2368 2397 2282
* 1167 992
= 2401 2397
= 1 69
refl 59
law 2404
subst 2403 59 17 2282 2405
refl 17
law 2407
subst 448 17 59 2406 2408
= 2401 1
* 1 992
* 1 2411
* 59 59
* 69 69
= 1 2414
= 2414 1
* 64 64
* 5 17
* 2418 2418
= 2419 1
* 5 64
* 1 2421
* 17 2418
* 5 2423
= 2424 59
= 2423 1
* 64 5
* 2418 1
* 5 70
= 2428 2429
spec 86 1 2282
spec 85 5 2431
spec 2430 5 2432
* 59 5
* 69 17
* 1 17
= 2435 2436
= 70 2436
spec 66 5 2282
spec 2438 1 2439
refl 2434
law 2441
subst 2437 59 64 2440 2442
= 1 2435
* 163 1
* 127 59
= 2445 2446
all 2447
spec 86 5 2282
spec 2448 1 2449
spec 84 5 2450
subst 2444 2434 2421 2451 2442
subst 2426 2434 2427 2443 2452
subst 2426 2427 2411 2433 2453
refl 2422
law 2455
subst 2425 2421 2411 2454 2456
spec 2430 64 2432
subst 2420 2422 2412 2457 2458
* 64 59
* 2418 69
= 2461 2428
refl 2460
law 2463
subst 2462 59 64 2440 2464
* 1 69
= 2414 2466
refl 2413
law 2468
subst 2467 59 64 2440 2469
subst 2416 2460 2417 2465 2470
subst 2416 2417 2412 2459 2471
subst 2415 2413 2412 2472 2469
* 1 64
* 5 2474
* 5 2418
* 17 2476
= 2477 1
* 59 64
* 69 2418
* 1 2418
= 2480 2481
refl 2479
law 2483
subst 2482 59 64 2440 2484
= 1 2480
spec 84 64 2450
subst 2486 2479 2475 2487 2484
subst 2478 2479 2417 2485 2488
subst 2478 2417 2422 2458 2489
subst 2478 2422 2412 2457 2490
* 5 2397
* 5 2492
* 17 992
* 17 2494
= 2495 70
= 2494 1
* 1 59
* 5 69
= 2499 59
refl 2498
law 2501
subst 2500 59 64 2440 2502
* 64 1
spec 2430 1 2432
* 59 1
* 69 5
= 2507 64
refl 2506
law 2509
subst 2508 59 64 2440 2510
= 1 2507
spec 84 1 2450
subst 2512 2506 2492 2513 2510
subst 2497 2506 2504 2511 2514
subst 2497 2504 2498 2505 2515
subst 2497 2498 2474 2503 2516
refl 2493
law 2518
subst 2496 2492 2474 2517 2519
* 17 70
= 2356 2521
spec 2448 5 2449
spec 2522 2397 2523
subst 2410 2493 2475 2520 2524
subst 2410 2475 2412 2491 2525
subst 2410 2412 2413 2473 2526
subst 2402 59 17 2409 2527
mp 2399 2400 2528
intro 2529
mp 2370 2396 2530
mp 2366 2531 2282
mp 2360 2282 2532
intro 2533
gen 2534
mp 294 2282 2535
intro 2536
dne 2537
mp 1021 2282 2538
spec 270 1 2282
spec 269 5 2540
mp 295 2541 2282
= 0 5
= 0 1
imp 2544 89
imp 256 2545
spec 204 0 2282
spec 2546 5 2547
= 252 286
imp 2549 89
all 2550
imp 2551 89
imp 291 256
imp 2552 2553
imp 123 256
imp 477 2555
all 2556
spec 140 51 2282
spec 2557 286 2558
spec 2554 5 2559
spec 117 51 2282
mp 2552 2560 2561
mp 956 2562 2282
mp 477 2548 2563
refl 5
law 2565
subst 472 5 0 2282 2566
mp 2543 2564 2567
intro 2568
mp 1013 2542 2569
mp 219 2539 2570
intro 2571
mp 2232 2355 2572
intro 2573
mp 2235 2354 2574
intro 2575
intro 2576
mp 295 2282 2282
intro 2578
intro 2579
mp 1225 2282 2580
intro 2581
dne 2582
mp 295 2577 2583
intro 2584
intro 2355
intro 2586
mp 1225 2282 2587
intro 2588
dne 2589
mp 316 2585 2590
intro 2591
mp 1226 2592 2282
mp 2353 2282 2593
intro 2594
gen 2595
mp 1228 2344 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
mp 2242 2325 2603
intro 2604
imp 2180 1818
all 2606
all 2607
+ 676 1
= 2609 2185
imp 2610 89
all 2611
imp 2612 89
+ 2190 547
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
imp 2608 2622
imp 2623 89
imp 2624 89
imp 1344 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2608 2199
imp 2634 89
imp 2635 89
imp 1344 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2180 1971
all 2645
all 2646
= 675 2185
imp 2648 89
all 2649
imp 2650 89
+ 2190 142
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 89
imp 2647 2660
imp 2661 89
imp 2662 89
imp 1344 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2647 2199
imp 2672 89
imp 2673 89
imp 1344 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 119
imp 2671 2683
imp 2180 2059
all 2685
all 2686
imp 2687 2660
imp 2688 89
imp 2689 89
imp 1344 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2687 2199
imp 2699 89
imp 2700 89
imp 1344 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 119
imp 2698 2710
all 2711
v n10
* 5 2713
s 2714
+ 2715 1
= 2716 1369
imp 2717 89
all 2718
imp 2719 89
+ 1374 2714
= 142 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2720 2726
imp 2727 89
imp 1363 2728
imp 1955 2729
all 2730
all 2731
imp 2732 2026
imp 2733 89
imp 2734 89
imp 1344 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2732 1990
imp 2744 89
imp 2745 89
imp 1344 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 119
imp 2743 2755
all 2756
all 2757
spec 2042 17 2282
spec 2758 51 2759
spec 2712 1 2760
spec 2684 17 2761
imp 1583 1971
all 2763
all 2764
* 410 5
s 2766
= 675 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 142
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2780 89
imp 2765 2781
imp 2782 89
imp 2783 89
imp 1344 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
subst 2792 5 51 2282 2282
mp 2644 2762 2793
spec 2210 17 2282
mp 2633 2794 2795
subst 1293 1 17 2796 2282
mp 2216 2282 2797
mp 1125 2798 2282
intro 2799
intro 2800
imp 1292 89
imp 2802 89
all 2803
spec 1252 1 2282
spec 1251 17 2805
mp 2213 2806 2282
= 184 286
imp 2808 89
all 2809
imp 2810 89
imp 2811 1818
all 2812
all 2813
* 547 547
s 2815
+ 2816 1
* 331 5
s 2818
= 2817 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 2815
= 17 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2814 2833
imp 2834 89
imp 2835 89
imp 1344 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2811 1971
all 2845
all 2846
* 827 827
s 2848
+ 2849 1
= 2850 2819
imp 2851 89
all 2852
imp 2853 89
+ 2824 2848
= 17 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
imp 2862 89
imp 2847 2863
imp 2864 89
imp 2865 89
imp 1344 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2001 2380
imp 2874 2875
imp 983 2876
= 287 142
imp 2878 89
all 2879
imp 2880 89
imp 2811 2059
all 2882
all 2883
= 675 2819
imp 2885 89
all 2886
imp 2887 89
+ 2824 142
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2888 2894
imp 2895 89
imp 2896 89
imp 2884 2897
imp 2898 89
imp 2899 89
imp 1344 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
= 696 2129
imp 2909 89
all 2910
imp 2911 89
+ 2134 127
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
imp 2920 89
imp 2127 2921
imp 2922 89
imp 2923 89
imp 1344 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 267
imp 2908 2933
imp 2881 2934
all 2935
imp 2811 2729
all 2937
all 2938
imp 2939 2897
imp 2940 89
imp 2941 89
imp 1344 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2754 267
imp 2950 2951
imp 983 2952
all 2953
all 2954
v n11
* 5 2956
s 2957
+ 2958 1
= 2959 1369
imp 2960 89
all 2961
imp 2962 89
+ 1374 2957
= 142 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 1363 2971
imp 2124 2972
all 2973
all 2974
imp 2975 2143
imp 2976 89
imp 2977 89
imp 1344 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 1955 2972
all 2987
all 2988
imp 2989 1990
imp 2990 89
imp 2991 89
imp 1344 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 267
imp 2986 3001
imp 147 3002
all 3003
all 3004
all 3005
spec 2175 17 2282
spec 3006 286 3007
spec 2955 5 3008
spec 2936 1167 3009
spec 2877 1 3010
= 17 208
imp 3012 89
all 3013
spec 213 5 2282
mp 1013 3015 2282
subst 448 17 208 2282 2408
= 287 6
imp 3018 89
all 3019
imp 3020 89
imp 256 3021
spec 190 51 2282
spec 3022 1 3023
imp 2545 256
imp 112 3025
spec 225 0 2282
spec 3026 1 3027
spec 112 1 2282
mp 112 3028 3029
= 127 1
= 208 51
subst 310 1 0 2282 2340
refl 51
law 3034
subst 3032 0 1 3033 3035
subst 3031 208 51 3036 2282
mp 2212 2282 3037
intro 3038
refl 0
law 3040
subst 206 0 1 2282 3041
mp 206 3039 3042
intro 3043
mp 2545 3030 3044
mp 256 3024 3045
subst 291 208 17 3017 3046
mp 983 2282 3047
intro 3048
gen 3049
mp 3014 3016 3050
intro 3051
dne 3052
mp 956 3011 3053
* 127 827
s 3055
+ 3056 1
= 3057 2819
imp 3058 89
all 3059
imp 3060 89
+ 2824 3055
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 2847 3070
imp 3071 89
imp 3072 89
imp 1344 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2682 3081
imp 1838 2059
all 3083
all 3084
* 127 1590
s 3086
+ 3087 1
= 3088 1847
imp 3089 89
all 3090
imp 3091 89
+ 1852 3086
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 3085 3101
imp 3102 89
imp 3103 89
imp 1344 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2073 3112
all 3113
spec 1875 17 2282
spec 3114 51 3115
spec 3082 17 3116
mp 2633 3117 2795
mp 2844 3054 3118
mp 1833 3119 2282
mp 2384 2807 3120
spec 1023 1 2282
mp 316 3122 2282
mp 1001 3123 2282
intro 3124
mp 1001 2282 2282
intro 3126
intro 3127
mp 1292 2282 3128
intro 3129
dne 3130
mp 1001 3125 3131
intro 3132
mp 1292 2282 2587
intro 3134
dne 3135
mp 316 3133 3136
intro 3137
mp 2802 3138 2282
mp 89 2282 3139
intro 3140
gen 3141
mp 2804 3121 3142
intro 3143
dne 3144
intro 3145
dne 3146
mp 1125 2801 3147
intro 3148
mp 2219 2282 3149
subst 310 1 17 2796 2340
subst 1293 17 1 3151 2282
intro 3152
mp 1125 2282 2282
intro 3154
intro 3155
mp 2217 2282 3156
intro 3157
dne 3158
mp 1125 3153 3159
intro 3160
mp 2216 2282 2282
intro 3162
intro 3163
mp 2217 2282 3164
intro 3165
dne 3166
mp 2216 3161 3167
intro 3168
mp 2218 3169 2282
intro 3170
mp 2220 3150 3171
intro 3172
intro 3173
intro 3174
intro 3175
gen 3176
gen 3177
gen 3178
mp 2229 2605 3179
intro 3180
imp 2180 1897
all 3182
all 3183
imp 3184 2199
imp 3185 89
imp 3186 89
imp 1344 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
spec 56 1 2282
* 127 142
s 3197
+ 3198 1
= 3199 2185
imp 3200 89
all 3201
imp 3202 89
+ 2190 3197
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
imp 3184 3212
imp 3213 89
imp 3214 89
imp 1344 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 1924 3223
spec 1875 1 2282
spec 1874 0 3225
spec 3224 51 3226
spec 1398 1 2282
mp 1398 3227 3228
subst 3195 55 1 3196 3229
gen 3230
mp 2211 3181 3231
intro 3232
imp 1728 2972
all 3234
all 3235
imp 3236 1822
imp 3237 89
imp 3238 89
imp 1344 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
v n12
* 5 3250
s 3251
+ 3252 1
= 3253 1369
imp 3254 89
all 3255
imp 3256 89
+ 1374 3251
= 142 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
imp 1363 3265
imp 1728 3266
all 3267
all 3268
imp 3269 1822
imp 3270 89
imp 3271 89
imp 1344 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
spec 1880 547 2282
spec 3283 1 3284
= 550 5
imp 3286 89
all 3287
imp 3288 89
= 184 1768
imp 3290 89
all 3291
imp 3292 89
imp 3293 2972
all 3294
all 3295
s 1590
* 3297 5
s 3298
= 2609 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 547
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
imp 3312 89
imp 3296 3313
imp 3314 89
imp 3315 89
imp 1344 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
* 827 127
s 3325
+ 3326 1
= 3327 3299
imp 3328 89
all 3329
imp 3330 89
+ 3304 3325
= 17 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3331 3337
imp 3338 89
imp 3339 89
imp 3296 3340
imp 3341 89
imp 3342 89
imp 1344 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
= 184 2713
imp 3352 89
all 3353
imp 3354 89
imp 3355 3266
all 3356
all 3357
* 1590 142
s 3359
+ 3360 1
s 1735
* 3362 5
s 3363
= 3361 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 3359
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
imp 3377 89
imp 3358 3378
imp 3379 89
imp 3380 89
imp 1344 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
= 696 3364
imp 3390 89
all 3391
imp 3392 89
+ 3369 127
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3393 3399
imp 3400 89
imp 3401 89
imp 3358 3402
imp 3403 89
imp 3404 89
imp 1344 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
= 581 1
imp 3413 3414
imp 3389 3415
= 184 2956
imp 3417 89
all 3418
imp 3419 89
v n13
* 5 3421
s 3422
+ 3423 1
= 3424 1369
imp 3425 89
all 3426
imp 3427 89
+ 1374 3422
= 142 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 1363 3436
imp 3420 3437
all 3438
all 3439
s 1768
* 3441 5
s 3442
= 675 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 142
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
imp 3456 89
imp 3440 3457
imp 3458 89
imp 3459 89
imp 1344 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 696 3443
imp 3469 89
all 3470
imp 3471 89
+ 3448 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3472 3478
imp 3479 89
imp 3480 89
imp 3440 3481
imp 3482 89
imp 3483 89
imp 1344 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 119
imp 3468 3493
all 3494
v n14
* 5 3496
s 3497
+ 3498 1
= 3499 1369
imp 3500 89
all 3501
imp 3502 89
+ 1374 3497
= 142 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
imp 1363 3511
imp 1955 3512
all 3513
all 3514
imp 3515 2026
imp 3516 89
imp 3517 89
imp 1344 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3515 1990
imp 3527 89
imp 3528 89
imp 1344 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 119
imp 3526 3538
all 3539
all 3540
spec 2042 827 2282
spec 3541 142 3542
spec 3495 272 3543
spec 3416 17 3544
imp 1583 3266
all 3546
all 3547
= 3361 2767
imp 3549 89
all 3550
imp 3551 89
+ 2772 3359
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 3548 3561
imp 3562 89
imp 3563 89
imp 1344 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 1955 3266
all 3573
all 3574
imp 3575 1990
imp 3576 89
imp 3577 89
imp 1344 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
+ 2956 1590
= 184 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 3266
all 3592
all 3593
* 1590 127
s 3595
+ 3596 1
+ 1768 547
s 3598
* 3599 5
s 3600
= 3597 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 3595
= 17 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
imp 3614 89
imp 3594 3615
imp 3616 89
imp 3617 89
imp 1344 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3586 3626
imp 1728 3437
all 3628
all 3629
imp 3630 1822
imp 3631 89
imp 3632 89
imp 1344 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
+ 3250 827
= 184 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 3437
all 3647
all 3648
* 1735 127
s 3650
+ 3651 1
+ 2713 142
s 3653
* 3654 5
s 3655
= 3652 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 3650
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
imp 3669 89
imp 3649 3670
imp 3671 89
imp 3672 89
imp 1344 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3641 3681
all 3682
imp 3355 2972
all 3684
all 3685
+ 1834 1
= 3687 3364
imp 3688 89
all 3689
imp 3690 89
+ 3369 827
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 89
imp 3686 3700
imp 3701 89
imp 3702 89
imp 1344 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3420 3266
all 3712
all 3713
imp 3714 3481
imp 3715 89
imp 3716 89
imp 1344 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 1728 3512
all 3726
all 3727
imp 3728 1822
imp 3729 89
imp 3730 89
imp 1344 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
+ 3421 827
= 184 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 3512
all 3745
all 3746
+ 2956 142
s 3748
* 3749 5
s 3750
= 2084 3751
imp 3752 89
all 3753
imp 3754 89
* 1 3751
+ 3756 2082
= 17 3757
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
imp 3755 3762
imp 3763 89
imp 3764 89
imp 3747 3765
imp 3766 89
imp 3767 89
imp 1344 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3739 3776
all 3777
all 3778
imp 3725 3779
v n15
* 5 3781
s 3782
+ 3783 1
= 3784 1369
imp 3785 89
all 3786
imp 3787 89
+ 1374 3782
= 142 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 1363 3796
imp 1728 3797
all 3798
all 3799
imp 3800 1822
imp 3801 89
imp 3802 89
imp 1344 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 2078 3797
all 3812
all 3813
imp 3814 2102
imp 3815 89
imp 3816 89
imp 1344 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3811 3825
all 3826
all 3827
imp 3641 3828
all 3829
spec 2119 827 2282
spec 3830 547 3831
spec 3780 127 3832
mp 3711 3833 2282
spec 3683 5 3834
spec 3627 1 3835
mp 3247 3836 2282
subst 3572 1555 142 2282 3837
mp 3351 3545 3838
mp 3324 3839 2282
= 272 272
= 583 581
imp 3842 89
spec 3843 1 2282
refl 272
law 3845
mp 3841 3844 3846
intro 3847
subst 3289 272 17 3840 3848
mp 608 2282 3849
intro 3850
gen 3851
mp 3249 3285 3852
intro 3853
dne 3854
mp 276 2282 3855
intro 3856
gen 3857
mp 146 2282 3858
intro 3859
dne 3860
intro 3861
intro 3862
intro 3863
gen 3864
gen 3865
gen 3866
gen 3867
gen 3868
mp 2176 3233 3869
intro 3870
imp 3085 1940
imp 3872 89
imp 3873 89
imp 1344 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
+ 1735 1834
= 184 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 2059
all 3888
all 3889
+ 827 674
s 3891
* 3892 5
s 3893
= 2084 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 2082
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 89
imp 3890 3908
imp 3909 89
imp 3910 89
imp 1344 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3882 3919
all 3920
imp 2115 3921
all 3922
imp 1348 1971
all 3924
all 3925
imp 3926 1913
imp 3927 89
imp 3928 89
imp 1344 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
+ 1590 0
= 184 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 1971
all 3943
all 3944
s 701
+ 3946 1
+ 547 0
s 3948
* 3949 5
s 3950
= 3947 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 701
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 89
imp 3945 3965
imp 3966 89
imp 3967 89
imp 1344 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3937 3976
all 3977
ind 2115
+ 1735 0
= 184 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 2059
all 3985
all 3986
+ 827 0
s 3988
* 3989 5
s 3990
= 696 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 127
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
imp 4004 89
imp 3987 4005
imp 4006 89
imp 4007 89
imp 1344 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
= 70 17
imp 1348 2059
all 4018
all 4019
imp 4020 1913
imp 4021 89
imp 4022 89
imp 1344 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 308
spec 1926 127 2282
spec 4032 1 4033
mp 3937 4034 2282
subst 310 1 51 4035 2340
spec 53 5 2282
subst 4017 51 1 4036 4037
subst 2403 59 5 4038 2405
imp 1583 2059
all 4040
all 4041
= 2609 2767
imp 4043 89
all 4044
imp 4045 89
+ 2772 547
= 17 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 4046 4052
imp 4053 89
imp 4054 89
imp 4042 4055
imp 4056 89
imp 4057 89
imp 1344 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
+ 17 0
+ 127 0
= 1 4068
add0 17
law 4070
refl 4067
law 4072
subst 4069 4067 17 4071 4073
subst 4066 17 4067 4074 2282
subst 4016 5 59 4039 4075
intro 4076
gen 4077
mp 3978 3979 4078
* 1 547
= 5 4080
imp 4081 89
imp 2754 4082
imp 4083 89
imp 4084 89
all 4085
= 184 3297
imp 4087 89
all 4088
imp 4089 89
imp 4090 2729
all 4091
all 4092
s 676
* 4094 5
s 4095
= 696 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 127
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
imp 4109 89
imp 4093 4110
imp 4111 89
imp 4112 89
imp 1344 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 2975 2921
imp 4122 89
imp 4123 89
imp 1344 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
* 1 827
= 5 4133
imp 4134 89
imp 4132 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4121 4140
imp 1838 2972
all 4142
all 4143
imp 4144 1940
imp 4145 89
imp 4146 89
imp 1344 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
* 1 1590
= 5 4156
imp 4157 89
imp 3586 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4155 4163
all 4164
spec 2012 142 2282
spec 4165 5 4166
spec 4141 1 4167
mp 3882 4168 2282
+ 1768 3297
= 184 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 2729
all 4175
all 4176
* 827 142
s 4178
+ 4179 1
+ 1590 676
s 4181
* 4182 5
s 4183
= 4180 4184
imp 4185 89
all 4186
imp 4187 89
* 1 4184
+ 4189 4178
= 17 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4188 4195
imp 4196 89
imp 4197 89
imp 4177 4198
imp 4199 89
imp 4200 89
imp 1344 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
+ 2713 3362
= 184 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 2972
all 4215
all 4216
s 3883
* 4218 5
s 4219
= 696 4220
imp 4221 89
all 4222
imp 4223 89
* 1 4220
+ 4225 127
= 17 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 4224 4231
imp 4232 89
imp 4233 89
imp 4217 4234
imp 4235 89
imp 4236 89
imp 1344 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
* 272 547
* 581 827
= 4247 1
* 127 4080
* 142 1882
= 4250 583
subst 472 5 4080 2282 2566
refl 4249
law 4253
subst 4251 4080 5 4252 4254
* 1 1842
= 1 4250
= 4250 1
* 2002 547
* 5 142
* 4260 1
* 5 583
= 4261 4262
spec 85 127 2431
spec 4263 547 4264
= 4247 4133
* 1 142
= 583 4267
spec 66 127 2282
spec 4268 1 4269
refl 4246
law 4271
subst 4266 272 2002 4270 4272
= 1 4247
* 581 1
* 142 59
= 4275 4276
* 548 1
* 547 59
= 4278 4279
all 4280
spec 86 127 2282
spec 4281 1 4282
spec 4277 547 4283
subst 4274 4246 4249 4284 4272
subst 4258 4246 4259 4273 4285
subst 4258 4259 4256 4265 4286
subst 4257 4249 4256 4287 4254
subst 4248 4259 4256 4265 4273
subst 4248 4256 4249 4288 4289
subst 4248 4249 163 4255 4290
imp 1583 2972
all 4292
all 4293
* 3359 1768
s 4295
+ 4296 1
= 4297 2767
imp 4298 89
all 4299
imp 4300 89
+ 2772 4295
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 4294 4310
imp 4311 89
imp 4312 89
imp 1344 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
s 148
+ 142 183
+ 547 127
s 4324
= 4325 1
+ 17 142
+ 51 4327
+ 547 410
= 1 4329
= 4329 1
+ 51 17
+ 142 4332
+ 51 127
+ 547 4334
= 4335 1
+ 51 148
+ 51 4324
= 4338 252
+ 547 1
+ 1 547
= 4340 4341
spec 15 142 2282
spec 4342 17 4343
refl 4337
law 4345
subst 4339 148 4327 4344 4346
+ 547 252
+ 51 4340
= 4348 4349
+ 827 8
+ 827 1
+ 5 4352
= 4351 4353
all 4354
spec 34 142 2282
spec 4355 51 4356
spec 4350 17 4357
subst 4336 4337 4328 4347 4358
= 4329 4340
= 410 1
+ 17 51
+ 1 127
= 128 4363
spec 15 17 2282
spec 4364 51 4365
+ 127 51
= 1 4367
= 4367 1
s 4067
s 4068
= 4371 208
refl 4370
law 4373
subst 4372 4067 17 4071 4374
addS 17 0
law 4376
subst 4369 4370 183 4375 4377
refl 4362
law 4379
subst 4368 4362 183 4378 4380
subst 4361 4362 4332 4366 4381
refl 4323
law 4383
subst 4360 183 4332 4382 4384
subst 4331 4333 4328 4359 4385
subst 4330 4323 4328 4386 4384
+ 4327 51
+ 127 547
+ 4389 51
= 4390 1
+ 51 142
+ 17 4392
+ 127 252
+ 51 128
= 4394 4395
+ 142 8
+ 5 143
= 4397 4398
all 4399
spec 34 17 2282
spec 4400 51 4401
spec 4396 142 4402
+ 142 51
+ 17 4404
+ 547 51
+ 127 4406
= 4407 128
spec 4342 51 4343
refl 4405
law 4410
subst 4408 4404 4392 4409 4411
+ 4389 1
+ 127 4340
= 4413 4414
+ 142 5
+ 4416 1
= 4417 4397
all 4418
spec 23 17 2282
spec 4419 142 4420
spec 4415 51 4421
subst 4391 4405 4393 4412 4422
subst 4391 4393 4328 4403 4423
s 4327
= 1 4390
+ 4327 0
s 4427
+ 4389 0
s 4429
= 4430 208
add0 4327
law 4432
refl 4428
law 4434
subst 4431 4427 4327 4433 4435
addS 4327 0
law 4437
subst 4391 4428 4425 4436 4438
refl 4388
law 4440
subst 4426 4388 4425 4439 4441
= 4325 208
refl 4322
law 4444
subst 4443 148 4327 4344 4445
subst 4326 4425 4388 4442 4446
subst 4326 4388 4328 4424 4447
subst 4326 4328 4323 4387 4448
+ 1768 1590
= 184 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 2729
all 4455
all 4456
+ 1590 547
s 4458
* 4459 5
s 4460
= 3327 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 3325
= 17 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
imp 4474 89
imp 4457 4475
imp 4476 89
imp 4477 89
imp 1344 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
+ 2713 1735
= 184 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 2972
all 4492
all 4493
s 2074
* 4495 5
s 4496
= 696 4497
imp 4498 89
all 4499
imp 4500 89
* 1 4497
+ 4502 127
= 17 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4501 4508
imp 4509 89
imp 4510 89
imp 4494 4511
imp 4512 89
imp 4513 89
imp 1344 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
s 4487
= 184 4523
imp 4524 89
all 4525
imp 4526 89
imp 4527 2972
all 4528
all 4529
* 127 1768
s 4531
+ 4532 1
s 4495
* 4534 5
s 4535
= 4533 4536
imp 4537 89
all 4538
imp 4539 89
* 1 4536
+ 4541 4531
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
imp 4530 4550
imp 4551 89
imp 4552 89
imp 1344 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4522 4561
imp 1838 3266
all 4563
all 4564
* 127 2713
s 4566
+ 4567 1
= 4568 1847
imp 4569 89
all 4570
imp 4571 89
+ 1852 4566
= 17 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 89
imp 4565 4581
imp 4582 89
imp 4583 89
imp 1344 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 3280 4592
all 4593
spec 1875 547 2282
spec 4594 148 4595
spec 4562 272 4596
= 3597 4497
imp 4598 89
all 4599
imp 4600 89
+ 4502 3595
= 17 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
imp 4601 4607
imp 4608 89
imp 4609 89
imp 4494 4610
imp 4611 89
imp 4612 89
imp 1344 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4132 4621
spec 4622 1 2282
mp 2754 4623 2282
mp 4486 4597 4624
subst 4321 4322 4323 4449 4625
subst 4245 4246 163 4291 4626
intro 4627
mp 4081 2282 2282
intro 4629
intro 4630
mp 4083 2282 4631
intro 4632
dne 4633
mp 4081 4628 4634
intro 4635
mp 2754 2282 2282
intro 4637
intro 4638
mp 4083 2282 4639
intro 4640
dne 4641
mp 2754 4636 4642
intro 4643
mp 4084 4644 2282
mp 4209 2282 4645
intro 4646
gen 4647
mp 4086 4169 4648
intro 4649
dne 4650
intro 4651
gen 4652
intro 4653
gen 4654
mp 3923 4079 4655
intro 4656
gen 4657
gen 4658
gen 4659
mp 2120 3871 4660
intro 4661
imp 4090 1971
all 4663
all 4664
= 675 4096
imp 4666 89
all 4667
imp 4668 89
+ 4101 142
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
imp 4677 89
imp 4665 4678
imp 4679 89
imp 4680 89
imp 1344 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4665 4110
imp 4690 89
imp 4691 89
imp 1344 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 119
imp 4689 4701
all 4702
all 4703
imp 2041 4704
all 4705
imp 1348 1818
all 4707
all 4708
= 675 1331
imp 4710 89
all 4711
imp 4712 89
+ 1336 142
= 17 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 4709 4722
imp 4723 89
imp 4724 89
imp 1344 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4709 1913
imp 4734 89
imp 4735 89
imp 1344 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 119
imp 4733 4745
all 4746
all 4747
ind 2041
imp 3937 308
spec 1926 17 2282
spec 4750 1 4751
mp 4744 4752 2282
subst 310 1 51 4753 2340
spec 4750 5 4751
mp 4733 4755 2282
subst 717 51 1 4754 4756
intro 4757
intro 4758
gen 4759
gen 4760
mp 4748 4749 4761
= 17 4267
imp 4763 89
imp 2932 4764
imp 4765 89
imp 4766 89
all 4767
= 184 3362
imp 4769 89
all 4770
imp 4771 89
imp 4772 2059
all 4773
all 4774
s 1834
* 4776 5
s 4777
= 696 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 127
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 89
imp 4775 4792
imp 4793 89
imp 4794 89
imp 1344 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 3293 2729
all 4804
all 4805
= 696 3299
imp 4807 89
all 4808
imp 4809 89
+ 3304 127
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4810 4816
imp 4817 89
imp 4818 89
imp 4806 4819
imp 4820 89
imp 4821 89
imp 1344 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 4082
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4803 4835
imp 1838 2729
all 4837
all 4838
imp 4839 1940
imp 4840 89
imp 4841 89
imp 1344 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 3000 4135
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4850 4855
all 4856
spec 2012 127 2282
spec 4857 17 4858
spec 4836 5 4859
mp 4689 4860 2282
= 17 4080
imp 4862 89
imp 4830 4863
imp 4864 89
imp 4865 89
all 4866
= 675 4778
imp 4868 89
all 4869
imp 4870 89
+ 4783 142
= 17 4872
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 4871 4877
imp 4878 89
imp 4879 89
imp 4775 4880
imp 4881 89
imp 4882 89
imp 1344 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
= 184 3441
imp 4892 89
all 4893
imp 4894 89
imp 4895 2729
all 4896
all 4897
s 3297
* 4899 5
s 4900
= 696 4901
imp 4902 89
all 4903
imp 4904 89
* 1 4901
+ 4906 127
= 17 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4905 4912
imp 4913 89
imp 4914 89
imp 4898 4915
imp 4916 89
imp 4917 89
imp 1344 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 3686 3402
imp 4927 89
imp 4928 89
imp 1344 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 4135
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4926 4942
spec 4165 127 4166
spec 4943 5 4944
mp 4891 4945 2282
= 127 17
= 142 1
* 17 827
= 4949 1
mp 4862 2282 2282
intro 4951
intro 4952
mp 4864 2282 4953
intro 4954
dne 4955
subst 448 17 4080 4956 2408
= 4949 4133
= 675 3299
imp 4959 89
all 4960
imp 4961 89
+ 3304 142
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4962 4968
imp 4969 89
imp 4970 89
imp 4806 4971
imp 4972 89
imp 4973 89
imp 1344 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
= 2609 3364
imp 4983 89
all 4984
imp 4985 89
+ 3369 547
= 17 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
imp 4994 89
imp 3686 4995
imp 4996 89
imp 4997 89
imp 1344 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 4937 717
imp 5006 5007
imp 3714 3457
imp 5009 89
imp 5010 89
imp 1344 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 3725 119
imp 5019 5020
all 5021
spec 5022 5 2282
spec 5008 1 5023
= 127 1364
imp 5025 89
imp 4982 5026
mp 4982 2282 2282
intro 5028
intro 5029
mp 5027 2282 5030
intro 5031
dne 5032
mp 4982 5024 5033
mp 4830 2282 2282
intro 5035
intro 5036
mp 4864 2282 5037
intro 5038
dne 5039
mp 4830 5034 5040
refl 1364
law 5042
subst 4958 5 1 5041 5043
subst 4950 4080 17 4957 5044
mp 5025 2282 2282
intro 5046
intro 5047
mp 5027 2282 5048
intro 5049
dne 5050
subst 4948 1364 17 5045 5051
mp 4947 2282 5052
intro 5053
gen 5054
mp 4867 4946 5055
intro 5056
dne 5057
mp 37 2282 5058
intro 5059
gen 5060
mp 4768 4861 5061
intro 5062
dne 5063
intro 5064
intro 5065
gen 5066
gen 5067
intro 5068
gen 5069
mp 4706 4762 5070
gen 5071
mp 2043 4662 5072
intro 5073
imp 4768 89
= 127 4080
imp 5076 89
imp 4830 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
* 676 17
s 5083
= 7 5084
imp 5085 89
all 5086
imp 5087 89
* 1 5084
+ 5089 5
= 127 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
imp 5097 89
all 5098
= 547 1356
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 1354 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
all 5109
spec 1444 5 2282
spec 5110 1 5111
spec 1442 127 5112
= 142 4133
imp 5114 89
imp 4937 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
spec 5118 1 2282
= 142 1337
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 1335 5126
imp 5127 89
= 827 1356
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 1354 5133
imp 5134 89
= 827 2051
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 2050 5140
imp 5141 89
imp 5135 5142
imp 2124 5143
all 5144
all 5145
= 184 2129
imp 5147 89
all 5148
imp 5149 89
+ 2134 17
= 142 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5150 5156
imp 5157 89
imp 5158 89
imp 5146 5159
imp 5160 89
imp 5161 89
imp 5128 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
spec 4828 17 2282
* 51 17
s 5169
= 287 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 51
= 127 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
* 1367 142
s 5184
= 1958 5185
imp 5186 89
all 5187
imp 5188 89
* 1 5185
+ 5190 1956
= 547 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5189 5196
imp 5197 89
imp 1792 5198
imp 1955 5199
all 5200
all 5201
imp 5202 5098
imp 5203 89
imp 5204 89
imp 5183 5205
imp 5206 89
spec 5165 5 2282
mp 5183 2282 2282
= 696 3362
imp 5210 89
all 5211
imp 5212 89
= 7 1472
imp 5214 89
all 5215
imp 5216 89
* 1 1472
+ 5218 5
= 827 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
* 1106 547
s 5227
= 2046 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 2044
= 827 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5226 5241
imp 5213 5242
* 1367 827
s 5244
= 2716 5245
imp 5246 89
all 5247
imp 5248 89
* 1 5245
+ 5250 2714
= 1590 5251
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
imp 5249 5256
imp 5257 89
imp 1599 5258
imp 4895 5259
all 5260
spec 5261 5 2282
spec 5243 1 5262
+ 1590 1
= 5264 3297
imp 5265 89
all 5266
imp 5267 89
= 696 1735
imp 5269 89
all 5270
imp 5271 89
+ 1735 1
= 5273 5
imp 5274 89
all 5275
imp 5276 89
= 696 5
imp 5278 89
all 5279
imp 5280 89
imp 5277 5281
imp 5272 5282
= 675 17
imp 5284 89
all 5285
imp 5286 89
= 675 5
imp 5288 89
all 5289
imp 5290 89
imp 123 5291
imp 5287 5292
all 5293
spec 140 6 2282
spec 5294 827 5295
spec 5283 1834 5296
mp 1955 5297 2282
spec 117 827 2282
mp 5268 5298 5299
mp 4090 5263 5300
mp 1792 5301 2282
intro 5302
intro 5303
gen 5304
gen 5305
mp 5202 2282 5306
mp 5097 5307 2282
intro 5308
mp 5204 5209 5309
intro 5310
mp 5207 5208 5311
intro 5312
mp 5167 5168 5313
intro 5314
mp 4830 2282 5315
* 4094 17
s 5317
= 1884 5318
imp 5319 89
all 5320
imp 5321 89
* 1 5318
+ 5323 1882
= 127 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5322 5329
imp 5330 89
= 675 5318
imp 5332 89
all 5333
imp 5334 89
+ 5323 142
= 127 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
imp 5335 5341
imp 5342 89
* 4776 127
s 5344
= 2609 5345
imp 5346 89
all 5347
imp 5348 89
* 1 5345
+ 5350 547
= 142 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 5349 5356
imp 5357 89
= 7 5345
imp 5359 89
all 5360
imp 5361 89
+ 5350 5
= 142 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 4948
imp 5358 5371
* 4899 142
s 5373
= 184 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 17
= 547 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
= 7 5374
imp 5388 89
all 5389
imp 5390 89
+ 5379 5
= 547 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 119
imp 5387 5400
all 5401
= 184 1472
imp 5403 89
all 5404
imp 5405 89
+ 5218 17
= 827 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5406 5412
imp 5413 89
imp 5226 119
imp 5414 5415
all 5416
all 5417
= 1590 1542
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 1540 5423
imp 5424 89
= 1590 1663
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
imp 1662 5430
imp 5431 89
imp 5432 119
imp 5425 5433
all 5434
all 5435
all 5436
spec 1676 17 2282
spec 5437 5 5438
spec 5418 674 5439
spec 5402 127 5440
spec 5372 4080 5441
mp 5343 5442 2282
= 2609 676
imp 5444 89
all 5445
imp 5446 89
= 3687 1834
imp 5448 89
all 5449
imp 5450 89
* 1834 127
s 5452
= 7 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 5
= 142 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
= 1805 5345
imp 5467 89
all 5468
imp 5469 89
+ 5350 1803
= 142 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5466 5478
imp 5451 5479
imp 4090 5199
all 5481
spec 5482 142 2282
spec 5480 1 5483
spec 107 674 2282
mp 5447 5484 5485
mp 5097 5486 2282
mp 5331 5443 5487
mp 5076 5316 5488
intro 5489
mp 5079 5121 5490
intro 5491
mp 5120 2282 5492
intro 5493
gen 5494
mp 5099 5113 5495
intro 5496
dne 5497
intro 5498
mp 1939 2282 2282
intro 5500
intro 5501
mp 1941 2282 5502
intro 5503
dne 5504
mp 1939 5499 5505
intro 5506
mp 1841 2282 2282
intro 5508
intro 5509
mp 1941 2282 5510
intro 5511
dne 5512
mp 1841 5507 5513
intro 5514
mp 1942 2282 2282
intro 5516
intro 5517
mp 1944 2282 5518
intro 5519
dne 5520
mp 1942 5515 5521
intro 5522
mp 1344 2282 2282
intro 5524
intro 5525
mp 1944 2282 5526
intro 5527
dne 5528
mp 1344 5523 5529
intro 5530
mp 1945 5531 2282
mp 5082 2282 5532
intro 5533
gen 5534
mp 1947 2282 5535
intro 5536
dne 5537
mp 5075 2282 5538
intro 5539
gen 5540
mp 1950 2282 5541
intro 5542
dne 5543
intro 5544
gen 5545
gen 5546
gen 5547
mp 2013 5074 5548
intro 5549
= 675 5170
imp 5551 89
all 5552
imp 5553 89
+ 5175 142
= 127 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5554 5560
imp 5561 89
= 7 5170
imp 5563 89
all 5564
imp 5565 89
+ 5175 5
= 127 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5566 5572
imp 5573 89
imp 5574 3031
imp 5562 5575
* 51 127
s 5577
= 184 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 17
= 142 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
= 7 5578
imp 5592 89
all 5593
imp 5594 89
+ 5583 5
= 142 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 119
imp 5591 5604
all 5605
= 827 1542
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 1540 5611
imp 5612 89
= 827 1663
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 1662 5618
imp 5619 89
imp 5620 119
imp 5613 5621
all 5622
all 5623
all 5624
spec 1676 5 2282
spec 5625 1 5626
spec 1674 0 5627
spec 5606 17 5628
spec 5576 51 5629
mp 1912 5630 2282
mp 1344 5631 2282
intro 5632
mp 1912 2282 2282
intro 5634
intro 5635
mp 1914 2282 5636
intro 5637
dne 5638
mp 1912 5633 5639
intro 5640
mp 1900 2282 2282
intro 5642
intro 5643
mp 1914 2282 5644
intro 5645
dne 5646
mp 1900 5641 5647
intro 5648
mp 1915 2282 2282
intro 5650
intro 5651
mp 1917 2282 5652
intro 5653
dne 5654
mp 1915 5649 5655
intro 5656
mp 1917 2282 5526
intro 5658
dne 5659
mp 1344 5657 5660
intro 5661
mp 1918 5662 2282
mp 2212 2282 5663
intro 5664
gen 5665
mp 1920 2282 5666
intro 5667
dne 5668
mp 1125 2282 5669
intro 5670
gen 5671
mp 1923 2282 5672
intro 5673
dne 5674
intro 5675
gen 5676
gen 5677
mp 1927 5550 5678
intro 5679
imp 1951 89
all 5681
imp 5682 89
imp 1879 5683
all 5684
imp 1924 89
all 5686
imp 5687 89
ind 1879
spec 5686 51 2282
mp 1398 5690 3228
intro 5691
mp 5688 5689 5692
imp 4700 89
all 5694
imp 5695 89
spec 5694 2436 2282
= 3057 4096
imp 5698 89
all 5699
imp 5700 89
+ 4101 3055
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 4665 5710
imp 5711 89
imp 5712 89
imp 1344 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 2001 5721
spec 3114 5 3115
spec 5722 1 5723
mp 1833 5724 2282
mp 1872 5697 5725
intro 5726
mp 5696 2282 5727
intro 5728
gen 5729
mp 1878 2282 5730
intro 5731
dne 5732
intro 5733
gen 5734
mp 5685 5693 5735
gen 5736
mp 1881 5680 5737
intro 5738
* 142 827
s 5740
+ 5741 1
= 5742 4096
imp 5743 89
all 5744
imp 5745 89
+ 4101 5740
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 4665 5755
imp 5756 89
imp 5757 89
imp 1344 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
* 547 1590
s 5767
+ 5768 1
= 5769 4778
imp 5770 89
all 5771
imp 5772 89
+ 4783 5767
= 17 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5773 5779
imp 5780 89
imp 5781 89
imp 4775 5782
imp 5783 89
imp 5784 89
imp 1344 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
= 7 1469
imp 5794 89
all 5795
imp 5796 89
* 1 1469
+ 5798 5
= 827 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
imp 5806 1363
imp 4772 5807
all 5808
all 5809
imp 5810 89
imp 5781 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 1599 1363
imp 4895 5819
all 5820
all 5821
imp 5822 89
imp 4914 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
= 1768 1737
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 1734 5836
imp 5837 89
imp 5838 1363
imp 1728 5839
all 5840
all 5841
imp 5842 89
imp 1724 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
all 5851
all 5852
spec 1760 5 2282
spec 5853 1 5854
spec 1758 410 5855
spec 5831 846 5856
* 827 1735
s 5858
+ 5859 1
= 5860 4901
imp 5861 89
all 5862
imp 5863 89
+ 4906 5858
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
imp 5872 89
imp 4898 5873
imp 5874 89
imp 5875 89
imp 1344 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
s 2713
= 184 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 2972
all 5890
all 5891
* 1590 1768
s 5893
+ 5894 1
s 3362
* 5896 5
s 5897
= 5895 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 5893
= 17 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
imp 5911 89
imp 5892 5912
imp 5913 89
imp 5914 89
imp 1344 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
= 127 1337
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 1335 5928
imp 5929 89
= 547 2721
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 2720 5935
imp 5936 89
imp 5106 5937
imp 4895 5938
all 5939
all 5940
= 127 5865
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5864 5946
imp 5947 89
imp 5948 89
imp 5941 5949
imp 5950 89
imp 5951 89
imp 5930 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
spec 5921 5 2282
spec 5955 1 2282
= 287 5578
imp 5960 89
all 5961
imp 5962 89
+ 5583 51
= 142 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5963 5969
imp 5970 89
= 252 1834
imp 5972 89
all 5973
imp 5974 89
= 252 3297
imp 5976 89
all 5977
imp 5978 89
* 51 142
s 5980
= 7 5981
imp 5982 89
all 5983
imp 5984 89
* 1 5981
+ 5986 5
= 547 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5985 5992
imp 5993 89
imp 5994 5574
imp 5979 5995
spec 5809 0 2282
spec 5996 51 5997
spec 408 547 2282
mp 5975 5998 5999
mp 5971 6000 2282
mp 1344 2282 6001
= 5 1590
imp 6003 89
* 1367 547
s 6005
= 2046 6006
imp 6007 89
all 6008
imp 6009 89
* 1 6006
+ 6011 2044
= 827 6012
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
imp 6010 6017
imp 6018 89
+ 1367 1
= 6020 3362
imp 6021 89
all 6022
imp 6023 89
= 1107 3441
imp 6025 89
all 6026
imp 6027 89
* 1106 827
s 6029
= 7 6030
imp 6031 89
all 6032
imp 6033 89
* 1 6030
+ 6035 5
= 1590 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6034 6041
imp 6042 89
* 1106 142
s 6044
= 7 6045
imp 6046 89
all 6047
imp 6048 89
* 1 6045
+ 6050 5
= 547 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6049 6056
imp 6057 89
imp 6043 6058
imp 6028 6059
* 1 1735
imp 1744 5806
imp 5889 6062
all 6063
spec 6064 6 2282
spec 6060 6061 6065
= 1107 6
imp 6067 89
all 6068
imp 6069 89
imp 5281 6070
spec 190 6 2282
spec 6071 1590 6072
mp 2124 6073 2282
mp 6024 6066 6074
= 696 1768
imp 6076 89
all 6077
imp 6078 89
* 410 827
s 6080
= 7 6081
imp 6082 89
all 6083
imp 6084 89
* 1 6081
+ 6086 5
= 1590 6087
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
imp 6085 6092
imp 6093 89
= 2716 6030
imp 6095 89
all 6096
imp 6097 89
+ 6035 2714
= 1590 6099
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 6098 6104
imp 6105 89
imp 6094 6106
imp 6079 6107
* 1367 1590
s 6109
= 2959 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 2957
= 1735 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
imp 1744 6123
imp 3355 6124
all 6125
spec 6126 5 2282
spec 6108 1 6127
mp 2124 6128 2282
all 6064
s 2956
= 184 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 1778
all 6136
all 6137
= 696 3441
imp 6139 89
all 6140
imp 6141 89
imp 1670 6094
imp 6142 6143
imp 6138 6144
s 3250
= 184 6146
imp 6147 89
all 6148
imp 6149 89
* 183 1768
s 6151
= 7 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 5
= 2713 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 6165 1744
imp 6150 6166
all 6167
all 6168
imp 5806 1744
imp 5889 6170
imp 6169 6171
all 6172
* 183 2713
s 6174
= 7 6175
imp 6176 89
all 6177
imp 6178 89
* 1 6175
+ 6180 5
= 2956 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6179 6186
imp 6187 89
imp 6188 1777
imp 1583 6189
all 6190
all 6191
imp 1599 1777
imp 1785 6193
imp 6192 6194
all 6195
all 6196
* 183 2956
s 6198
= 7 6199
imp 6200 89
all 6201
imp 6202 89
* 1 6199
+ 6204 5
= 3250 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6203 6210
imp 6211 89
= 2713 1592
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 1589 6217
imp 6218 89
imp 6212 6219
imp 1583 6220
all 6221
all 6222
= 1735 1689
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 1687 6228
imp 6229 89
imp 6230 6165
imp 1785 6231
imp 6223 6232
all 6233
all 6234
all 6235
* 183 3250
s 6237
= 7 6238
imp 6239 89
all 6240
imp 6241 89
* 1 6238
+ 6243 5
= 3421 6244
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 6242 6249
imp 6250 89
imp 6251 1599
imp 1583 6252
all 6253
all 6254
imp 1792 6188
imp 1785 6256
imp 6255 6257
all 6258
all 6259
all 6260
all 6261
= 3496 1770
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 1767 6267
imp 6268 89
imp 6269 1599
imp 1583 6270
all 6271
all 6272
= 3250 1592
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 1589 6278
imp 6279 89
imp 1792 6280
imp 1785 6281
imp 6273 6282
all 6283
all 6284
all 6285
all 6286
all 6287
spec 1801 547 2282
spec 6288 142 6289
spec 6262 127 6290
spec 6236 17 6291
spec 6197 3297 6292
spec 6173 5 6293
spec 6145 1 6294
mp 6130 6295 2282
mp 4772 6296 2282
mp 1363 6297 2282
mp 5806 6129 6298
mp 6019 6075 6299
intro 6300
= 25 1735
imp 6302 89
all 6303
imp 6304 89
imp 718 5281
imp 136 6306
spec 225 5 2282
spec 6307 1590 6308
= 696 6
imp 6310 89
all 6311
imp 6312 89
imp 6313 136
spec 323 5 2282
spec 6314 1590 6315
mp 4772 6316 2282
mp 6305 6309 6317
mp 6004 6318 2282
mp 2124 6301 6319
mp 2058 2282 6320
intro 6321
* 17 2713
s 6323
+ 6324 1
s 6
* 6326 142
s 6327
= 6325 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 6323
= 547 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
subst 472 5 1590 2282 2566
s 3441
* 6343 142
s 6344
= 2716 6345
imp 6346 89
all 6347
imp 6348 89
* 1 6345
+ 6350 2714
= 547 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6349 6356
imp 6357 89
* 3362 127
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 142 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
+ 3297 1
= 6374 6360
imp 6375 89
all 6376
imp 6377 89
+ 6365 1590
= 142 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6378 6384
imp 6385 89
+ 3362 1
* 3441 142
s 6388
= 6387 6389
imp 6390 89
all 6391
imp 6392 89
* 1 6389
+ 6394 1735
= 547 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6393 6400
imp 6401 89
= 7 6389
imp 6403 89
all 6404
imp 6405 89
+ 6394 5
= 547 6407
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6406 6412
imp 6413 89
= 1590 1
imp 6414 6415
imp 6402 6416
* 5885 547
s 6418
= 184 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 17
= 827 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
= 7 6419
imp 6433 89
all 6434
imp 6435 89
+ 6424 5
= 827 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6436 6442
imp 6443 89
imp 6444 119
imp 6432 6445
all 6446
= 184 6081
imp 6448 89
all 6449
imp 6450 89
+ 6086 17
= 1590 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6451 6457
imp 6458 89
imp 6094 119
imp 6459 6460
all 6461
all 6462
= 1735 1542
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 1540 6468
imp 6469 89
= 1735 1663
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 1662 6475
imp 6476 89
imp 6477 119
imp 6470 6478
all 6479
all 6480
all 6481
spec 1676 127 2282
spec 6482 17 6483
spec 6463 1590 6484
spec 6447 827 6485
spec 6417 1 6486
* 3362 547
s 6488
= 6374 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 1590
= 827 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
= 6387 3362
imp 6503 89
all 6504
imp 6505 89
+ 3441 1
= 6507 3441
imp 6508 89
all 6509
imp 6510 89
* 3441 827
s 6512
= 7 6513
imp 6514 89
all 6515
imp 6516 89
* 1 6513
+ 6518 5
= 1590 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6517 6524
imp 6525 89
imp 6526 6414
imp 6511 6527
spec 6064 1590 2282
spec 6528 827 6529
spec 107 3297 2282
mp 6506 6530 6531
mp 6502 6532 2282
mp 6386 6487 6533
= 184 1505
imp 6535 89
all 6536
imp 6537 89
* 1 1505
+ 6539 17
= 547 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
subst 6547 5 1590 2282 2282
mp 6373 6534 6548
subst 6358 827 1 6549 2282
subst 6341 1590 5 6342 6550
mp 2058 2282 6551
intro 6552
mp 6004 6322 6553
intro 6554
dne 6555
intro 6556
intro 6557
gen 6558
gen 6559
mp 4775 2282 6560
mp 5781 6561 2282
intro 6562
mp 5784 6002 6563
intro 6564
mp 5787 5959 6565
intro 6566
mp 5957 5958 6567
intro 6568
intro 6569
mp 5810 2282 2282
intro 6571
intro 6572
mp 5812 2282 6573
intro 6574
dne 6575
mp 5810 6570 6576
intro 6577
mp 5781 2282 2282
intro 6579
intro 6580
mp 5812 2282 6581
intro 6582
dne 6583
mp 5781 6578 6584
intro 6585
mp 5813 6586 2282
mp 5923 2282 6587
intro 6588
gen 6589
mp 5815 2282 6590
intro 6591
dne 6592
mp 5884 2282 6593
intro 6594
gen 6595
mp 5818 5857 6596
intro 6597
dne 6598
intro 6599
mp 1724 2282 2282
intro 6601
intro 6602
mp 1823 2282 6603
intro 6604
dne 6605
mp 1724 6600 6606
intro 6607
mp 1821 2282 2282
intro 6609
intro 6610
mp 1823 2282 6611
intro 6612
dne 6613
mp 1821 6608 6614
intro 6615
mp 1824 2282 2282
intro 6617
intro 6618
mp 1826 2282 6619
intro 6620
dne 6621
mp 1824 6616 6622
intro 6623
mp 1826 2282 5526
intro 6625
dne 6626
mp 1344 6624 6627
intro 6628
mp 1827 6629 2282
mp 5793 2282 6630
intro 6631
gen 6632
mp 1829 2282 6633
intro 6634
dne 6635
mp 5766 2282 6636
intro 6637
gen 6638
mp 1832 2282 6639
intro 6640
dne 6641
intro 6642
gen 6643
gen 6644
gen 6645
mp 1876 5739 6646
intro 6647
* 410 1590
s 6649
= 7 6650
imp 6651 89
all 6652
imp 6653 89
* 1 6650
+ 6655 5
= 1735 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6654 6661
imp 6662 89
imp 6663 89
all 6664
imp 1777 89
all 6666
imp 6667 89
= 2713 1356
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 1354 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
all 6678
spec 1444 827 2282
spec 6679 547 6680
spec 6668 5 6681
= 184 6650
imp 6683 89
all 6684
imp 6685 89
+ 6655 17
= 1735 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
* 674 1735
s 6695
= 7 6696
imp 6697 89
all 6698
imp 6699 89
* 1 6696
+ 6701 5
= 1768 6702
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 6700 6707
imp 6708 89
* 674 827
s 6710
= 184 6711
imp 6712 89
all 6713
imp 6714 89
* 1 6711
+ 6716 17
= 1590 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6715 6722
imp 6723 89
= 7 6711
imp 6725 89
all 6726
imp 6727 89
+ 6716 5
= 1590 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6728 6734
imp 6735 89
imp 6736 119
imp 6724 6737
* 676 1590
s 6739
= 184 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 17
= 1735 6746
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
= 1735 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
imp 6765 119
imp 6753 6766
all 6767
* 410 1735
s 6769
= 184 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 17
= 1768 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
= 7 6770
imp 6784 89
all 6785
imp 6786 89
+ 6775 5
= 1768 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6787 6793
imp 6794 89
imp 6795 119
imp 6783 6796
all 6797
all 6798
= 2713 1542
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 1540 6804
imp 6805 89
= 2713 1663
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 1662 6811
imp 6812 89
imp 6813 119
imp 6806 6814
all 6815
all 6816
all 6817
spec 1676 547 2282
spec 6818 142 6819
spec 6799 17 6820
spec 6768 1 6821
spec 6738 5 6822
= 696 142
imp 6824 89
all 6825
imp 6826 89
= 675 547
imp 6828 89
all 6829
imp 6830 89
imp 6709 6736
imp 6831 6832
imp 1728 6166
all 6834
spec 6835 17 2282
spec 6833 1 6836
mp 6827 6837 2282
mp 6663 6838 2282
mp 5226 6823 6839
mp 5414 6840 2282
subst 6709 1 5 6841 2282
mp 6694 2282 6842
intro 6843
gen 6844
mp 6665 6682 6845
intro 6846
dne 6847
intro 6848
intro 6849
intro 6850
gen 6851
gen 6852
gen 6853
gen 6854
gen 6855
gen 6856
gen 6857
mp 1802 6648 6858
intro 6859
imp 1464 295
imp 256 6861
all 6862
+ 547 17
+ 6864 1
= 6865 5
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
imp 6872 89
imp 256 6873
imp 6874 89
imp 6875 89
all 6876
+ 827 127
+ 6878 1
= 6879 5
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 1414 6884
imp 6885 89
imp 6886 89
imp 256 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
spec 1424 128 2282
spec 6892 5 6893
imp 1777 1363
imp 1955 6895
all 6896
all 6897
imp 6898 89
imp 2025 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 1744 1696
imp 1728 6908
all 6909
all 6910
imp 6911 89
all 6912
= 4340 5
imp 6914 89
all 6915
imp 6916 89
= 8 547
imp 6918 89
all 6919
imp 6920 89
imp 6921 295
imp 256 6922
all 6923
= 4352 5
imp 6925 89
all 6926
imp 6927 89
imp 1777 1696
imp 1955 6929
all 6930
all 6931
imp 6932 89
all 6933
imp 6934 89
imp 6928 6935
imp 6924 6936
imp 256 6937
= 5264 5
imp 6939 89
all 6940
imp 6941 89
imp 6165 1696
imp 1583 6943
all 6944
all 6945
imp 6946 89
all 6947
imp 6948 89
imp 6942 6949
imp 1414 6950
imp 256 6951
all 6952
= 2956 1592
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 1589 6958
imp 6959 89
imp 6960 1696
imp 1583 6961
all 6962
all 6963
imp 6964 89
all 6965
imp 6966 89
imp 5277 6967
imp 1414 6968
imp 256 6969
all 6970
all 6971
spec 1709 142 2282
spec 6972 127 6973
spec 6953 17 6974
spec 6938 1 6975
mp 256 6976 2282
mp 6863 6977 2282
= 4340 6864
imp 6979 89
all 6980
imp 6981 89
= 4352 6878
imp 6983 89
all 6984
imp 6985 89
imp 6883 6928
imp 6986 6987
= 5264 17
imp 6989 89
all 6990
imp 6991 89
imp 123 6942
imp 6992 6993
all 6994
spec 140 142 2282
spec 6995 4416 6996
spec 6988 1 6997
= 4416 4416
spec 6980 5 2282
refl 4416
law 7001
mp 6999 7000 7002
intro 7003
mp 6982 6998 7004
mp 6869 7005 2282
mp 6917 6978 7006
= 2609 2129
imp 7008 89
all 7009
imp 7010 89
+ 2134 547
= 17 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
imp 6165 1363
imp 2124 7020
all 7021
all 7022
imp 7023 89
imp 7019 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
* 676 127
s 7033
= 675 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 142
= 5 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
= 142 5799
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 5797 7052
imp 7053 89
= 127 5799
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 5797 7059
imp 7060 89
imp 7054 7061
imp 1955 7062
all 7063
all 7064
imp 7065 89
imp 7047 7066
imp 7067 89
imp 7068 89
all 7069
imp 6921 303
imp 256 7071
all 7072
= 8 827
imp 7074 89
all 7075
imp 7076 89
imp 7077 498
imp 256 7078
all 7079
* 1834 142
s 7081
= 184 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 17
= 5 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
= 547 1592
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 1589 7100
imp 7101 89
imp 7102 1606
imp 2124 7103
all 7104
all 7105
imp 7106 89
imp 7095 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 1411 7112
imp 7080 7113
imp 453 7114
imp 1411 621
imp 256 7116
all 7117
= 5 5407
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 5406 7123
imp 7124 89
= 827 1737
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
imp 1734 7130
imp 7131 89
= 127 1737
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 1734 7137
imp 7138 89
imp 7132 7139
imp 1583 7140
all 7141
all 7142
imp 7143 89
imp 7125 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 1464 7149
imp 7118 7150
imp 760 7151
all 7152
spec 1622 1 2282
spec 1621 5 7154
spec 7153 127 7155
spec 7115 17 7156
mp 477 7157 2282
mp 7073 7158 2282
= 6879 17
imp 7160 89
all 7161
imp 7162 89
= 128 6878
imp 7164 89
all 7165
imp 7166 89
+ 1590 142
= 143 7168
imp 7169 89
all 7170
imp 7171 89
+ 7168 1
= 7173 5
imp 7174 89
all 7175
imp 7176 89
imp 7177 1681
imp 7172 7178
= 4340 17
imp 7180 89
all 7181
imp 7182 89
imp 123 6917
imp 7183 7184
all 7185
spec 140 17 2282
spec 7186 6864 7187
spec 7179 5 7188
+ 17 547
= 7190 6864
spec 7165 547 2282
spec 4364 547 4365
mp 7191 7192 7193
intro 7194
mp 7167 7189 7195
mp 7163 7196 2282
mp 132 7159 7197
= 3687 3299
imp 7199 89
all 7200
imp 7201 89
+ 3304 827
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 6188 1363
imp 3293 7211
all 7212
all 7213
imp 7214 89
imp 7210 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
spec 7221 1 2282
imp 1777 7061
imp 1955 7225
all 7226
all 7227
imp 7228 89
imp 7047 7229
imp 7230 89
spec 7027 17 2282
mp 7047 2282 2282
= 547 6087
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 6085 7238
imp 7239 89
= 142 6087
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 6085 7245
imp 7246 89
imp 7240 7247
imp 5272 7248
= 547 1737
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 1734 7254
imp 7255 89
imp 7132 7256
imp 3293 7257
all 7258
spec 7259 5 2282
spec 7249 1 7260
mp 1955 7261 2282
* 410 1768
s 7263
= 7 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 5
= 2713 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
imp 7277 7240
imp 5272 7278
imp 6188 7132
imp 3293 7280
all 7281
spec 7282 5 2282
spec 7279 1 7283
mp 1955 7284 2282
mp 1777 7285 2282
mp 7054 7262 7286
intro 7287
intro 7288
gen 7289
gen 7290
mp 7228 7233 7291
intro 7292
mp 7231 7232 7293
intro 7294
mp 7029 7224 7295
intro 7296
intro 7297
mp 7065 2282 2282
intro 7299
intro 7300
mp 7067 2282 7301
intro 7302
dne 7303
mp 7065 7298 7304
intro 7305
intro 7233
intro 7307
mp 7067 2282 7308
intro 7309
dne 7310
mp 7047 7306 7311
intro 7312
mp 7068 7313 2282
mp 7223 2282 7314
intro 7315
gen 7316
mp 7070 7198 7317
intro 7318
dne 7319
mp 7032 2282 7320
intro 7321
gen 7322
mp 6913 7007 7323
intro 7324
dne 7325
intro 7326
mp 6869 2282 2282
intro 7328
intro 7329
mp 6871 2282 7330
intro 7331
dne 7332
mp 6869 7327 7333
intro 7334
mp 6863 2282 2282
intro 7336
intro 7337
mp 6871 2282 7338
intro 7339
dne 7340
mp 6863 7335 7341
intro 7342
mp 6872 2282 2282
intro 7344
intro 7345
mp 6874 2282 7346
intro 7347
dne 7348
mp 6872 7343 7349
intro 7350
mp 256 2282 2282
intro 7352
intro 7353
mp 6874 2282 7354
intro 7355
dne 7356
mp 256 7351 7357
intro 7358
mp 6875 7359 2282
mp 6907 2282 7360
intro 7361
gen 7362
mp 6877 6894 7363
intro 7364
dne 7365
gen 7366
gen 7367
gen 7368
gen 7369
mp 1761 6860 7370
intro 7371
imp 1744 7061
imp 764 7373
all 7374
all 7375
imp 7376 89
all 7377
imp 7378 89
imp 1411 7379
all 7380
= 25 17
imp 7382 89
all 7383
imp 7384 89
spec 7380 5 2282
spec 107 5 2282
mp 7385 7386 7387
intro 7388
= 184 674
imp 7390 89
all 7391
imp 7392 89
imp 7393 7373
all 7394
all 7395
imp 7396 89
all 7397
imp 7398 89
imp 432 7399
imp 7380 7400
all 7401
= 2 17
imp 7403 89
all 7404
imp 7405 89
imp 1348 1697
all 7407
all 7408
imp 7409 89
all 7410
imp 7411 89
imp 7406 7412
ind 7380
= 0 1356
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 1354 7419
imp 7420 89
imp 5806 7421
imp 1348 7422
all 7423
all 7424
spec 7410 0 2282
= 184 17
imp 7427 89
all 7428
imp 7429 89
spec 196 5 2282
= 696 0
imp 7432 89
all 7433
imp 7434 89
imp 112 5281
imp 7435 7436
spec 5294 0 5295
spec 7437 5 7438
mp 1348 7439 2282
spec 112 5 2282
mp 7406 7440 7441
mp 7430 7431 7442
intro 7443
dne 7444
intro 7445
intro 7446
gen 7447
gen 7448
mp 7425 7426 7449
intro 7450
intro 7451
mp 7413 7414 7452
mp 1411 2282 2282
= 184 676
imp 7455 89
all 7456
imp 7457 89
imp 1777 1606
imp 7458 7459
all 7460
all 7461
imp 7462 89
all 7463
imp 7464 89
imp 6094 89
all 7466
imp 1744 89
all 7468
imp 7469 89
= 1768 1356
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 1354 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
all 7480
spec 1444 547 2282
spec 7481 142 7482
spec 7470 5 7483
imp 6165 7139
imp 1838 7485
all 7486
all 7487
imp 7488 89
all 7489
imp 7490 89
* 674 547
s 7492
= 184 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 17
= 5 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
imp 7256 7139
imp 1728 7507
all 7508
all 7509
imp 7510 89
imp 7506 7511
imp 7512 89
imp 7513 89
all 7514
= 252 547
imp 7516 89
all 7517
imp 7518 89
imp 6921 831
imp 256 7520
all 7521
* 676 827
s 7523
= 184 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 17
= 5 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 827 1770
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
imp 1767 7542
imp 7543 89
= 127 1770
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 1767 7549
imp 7550 89
imp 7544 7551
imp 1955 7552
all 7553
all 7554
imp 7555 89
imp 7537 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 6921 7561
imp 7522 7562
imp 7519 7563
= 252 827
imp 7565 89
all 7566
imp 7567 89
= 59 1590
imp 7569 89
all 7570
imp 7571 89
imp 1411 7572
imp 256 7573
all 7574
= 5 6687
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 6686 7580
imp 7581 89
= 1590 6158
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 6156 7587
imp 7588 89
= 127 6158
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 6156 7594
imp 7595 89
imp 7589 7596
imp 1583 7597
all 7598
all 7599
imp 7600 89
imp 7582 7601
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7077 7606
imp 7575 7607
imp 7568 7608
all 7609
= 1735 1592
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 1589 7615
imp 7616 89
imp 7617 1606
imp 1583 7618
all 7619
all 7620
imp 7621 89
imp 1579 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 1411 7627
imp 1572 7628
imp 453 7629
all 7630
all 7631
spec 1622 5 2282
spec 7632 127 7633
spec 7610 17 7634
spec 7564 1 7635
mp 760 7636 2282
= 8 1590
imp 7638 89
all 7639
imp 7640 89
imp 7641 831
imp 256 7642
spec 7643 1 2282
mp 256 7644 2282
= 143 827
imp 7646 89
all 7647
imp 7648 89
= 25 547
imp 7650 89
all 7651
imp 7652 89
imp 6917 123
imp 7653 7654
spec 140 1 2282
spec 139 127 7656
spec 7655 547 7657
mp 1464 7658 2282
mp 7649 7659 2282
mp 7077 7645 7660
intro 7661
intro 7662
gen 7663
mp 1467 7637 7664
= 5264 142
imp 7666 89
all 7667
imp 7668 89
imp 5277 123
imp 6305 7670
spec 139 827 7656
spec 7671 127 7672
* 674 1590
s 7674
= 7 7675
imp 7676 89
all 7677
imp 7678 89
* 1 7675
+ 7680 5
= 1735 7681
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
imp 7679 7686
imp 7687 89
= 8 1735
imp 7689 89
all 7690
imp 7691 89
imp 7688 7692
= 8 1768
imp 7694 89
all 7695
imp 7696 89
imp 1777 7697
all 7698
= 8 2713
imp 7700 89
all 7701
imp 7702 89
imp 6675 7703
all 7704
all 7705
spec 1627 827 2282
spec 7706 547 7707
spec 7699 17 7708
spec 7693 1 7709
mp 6094 7710 2282
mp 7641 7673 7711
mp 7669 7712 2282
mp 1464 7665 7713
imp 6188 7551
imp 4090 7715
all 7716
all 7717
imp 7718 89
all 7719
imp 7720 89
spec 7719 1 2282
= 5 547
imp 7723 89
= 696 1590
imp 7725 89
all 7726
imp 7727 89
= 827 6788
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 6787 7733
imp 7734 89
= 142 6788
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 6787 7740
imp 7741 89
imp 7735 7742
imp 7728 7743
= 547 6158
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 6156 7749
imp 7750 89
imp 7589 7751
imp 2124 7752
all 7753
spec 7754 5 2282
spec 7744 1 7755
mp 1728 7756 2282
* 410 2713
s 7758
= 7 7759
imp 7760 89
all 7761
imp 7762 89
* 1 7759
+ 7764 5
= 2956 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7763 7770
imp 7771 89
imp 7772 7735
imp 7728 7773
imp 6212 7589
imp 2124 7775
all 7776
spec 7777 5 2282
spec 7774 1 7778
mp 1728 7779 2282
mp 6165 7780 2282
mp 7256 7757 7781
intro 7782
= 25 827
imp 7784 89
all 7785
imp 7786 89
spec 6307 547 6308
spec 6314 547 6315
mp 1838 7789 2282
mp 7787 7788 7790
mp 7724 7791 2282
mp 1728 7783 7792
mp 7139 2282 7793
intro 7794
* 6 1735
s 7796
= 184 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 17
= 142 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
subst 472 5 547 2282 2566
* 1834 1768
s 7812
= 7 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 5
= 2713 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
* 3297 1735
s 7827
= 7 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 5
= 142 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
= 675 7813
imp 7842 89
all 7843
imp 7844 89
+ 7818 142
= 2713 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
* 3297 2713
s 7854
= 2609 7855
imp 7856 89
all 7857
imp 7858 89
* 1 7855
+ 7860 547
= 2956 7861
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 7859 7866
imp 7867 89
= 7 7855
imp 7869 89
all 7870
imp 7871 89
+ 7860 5
= 2956 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7872 7878
imp 7879 89
imp 7880 4948
imp 7868 7881
* 3362 2956
s 7883
= 184 7884
imp 7885 89
all 7886
imp 7887 89
* 1 7884
+ 7889 17
= 3250 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
= 7 7884
imp 7898 89
all 7899
imp 7900 89
+ 7889 5
= 3250 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 7909 119
imp 7897 7910
all 7911
* 410 3250
s 7913
= 184 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 17
= 3421 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
= 7 7914
imp 7928 89
all 7929
imp 7930 89
+ 7919 5
= 3421 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7939 119
imp 7927 7940
all 7941
all 7942
= 3496 1542
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 1540 7948
imp 7949 89
= 3496 1663
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 1662 7955
imp 7956 89
imp 7957 119
imp 7950 7958
all 7959
all 7960
all 7961
spec 1676 1768 2282
spec 7962 1735 7963
spec 7943 547 7964
spec 7912 127 7965
spec 7882 1 7966
mp 7853 7967 2282
mp 7826 7968 2282
subst 7841 127 1 7969 2282
intro 7970
* 6 2713
s 7972
= 184 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 17
= 2956 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
= 1 827
refl 547
law 7988
subst 7987 547 5 7811 7989
subst 7986 5 547 7990 2282
mp 7826 7971 7991
subst 7810 547 5 7811 7992
mp 7139 2282 7993
intro 7994
mp 7724 7795 7995
intro 7996
dne 7997
intro 7998
intro 7999
gen 8000
gen 8001
mp 7488 7722 8002
intro 8003
intro 8004
mp 7510 2282 2282
intro 8006
intro 8007
mp 7512 2282 8008
intro 8009
dne 8010
mp 7510 8005 8011
intro 8012
mp 7506 2282 2282
intro 8014
intro 8015
mp 7512 2282 8016
intro 8017
dne 8018
mp 7506 8013 8019
intro 8020
mp 7513 8021 2282
mp 7721 2282 8022
intro 8023
gen 8024
mp 7515 7714 8025
intro 8026
dne 8027
mp 7491 2282 8028
intro 8029
gen 8030
mp 7467 7484 8031
intro 8032
dne 8033
mp 7465 2282 8034
intro 8035
gen 8036
mp 7378 7454 8037
intro 8038
dne 8039
intro 8040
= 25 183
imp 8042 89
all 8043
imp 8044 89
imp 201 123
imp 8045 8046
spec 139 208 7656
spec 8047 17 8048
spec 117 1 2282
mp 117 8049 8050
mp 432 8051 2282
mp 1411 8041 8052
intro 8053
intro 8054
gen 8055
mp 7402 7453 8056
mp 7381 7389 8057
intro 8058
intro 8059
intro 8060
gen 8061
gen 8062
gen 8063
gen 8064
mp 1710 7372 8065
intro 8066
+ 1550 5
= 8068 547
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 1662 8073
imp 8074 89
+ 1550 17
= 8076 547
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 1540 8081
imp 8082 89
= 696 7493
imp 8084 89
all 8085
imp 8086 89
* 7493 1
+ 8088 127
= 8089 827
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8087 8094
imp 8095 89
= 7 7493
imp 8097 89
all 8098
imp 8099 89
+ 8088 5
= 8101 827
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 717
imp 8096 8109
* 7524 1
+ 8111 17
= 8112 1590
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 7528 8117
imp 8118 89
= 7 7524
imp 8120 89
all 8121
imp 8122 89
+ 8111 5
= 8124 1590
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8123 8129
imp 8130 89
imp 8131 119
imp 8119 8132
all 8133
= 1633 1735
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 1632 8139
imp 8140 89
= 416 1735
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 414 8146
imp 8147 89
imp 8148 119
imp 8141 8149
all 8150
all 8151
spec 1652 142 2282
spec 8152 1349 8153
spec 8134 5 8154
spec 8110 1 8155
+ 7498 5
= 827 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8100 8162
imp 8163 89
imp 8164 8108
* 1585 1
+ 8166 5
= 8167 1590
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 1589 8172
imp 8173 89
imp 1599 8174
all 8175
= 1735 1356
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 1354 8181
imp 8182 89
= 1427 1735
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 1354 8188
imp 8189 89
imp 8183 8190
all 8191
all 8192
spec 1657 142 2282
spec 8193 127 8194
spec 8176 17 8195
spec 8165 5 8196
mp 1549 8197 2282
mp 8083 8156 8198
spec 8165 1 8196
mp 1670 8200 2282
mp 8075 8199 8201
intro 8202
intro 8203
gen 8204
gen 8205
gen 8206
gen 8207
gen 8208
mp 1677 8067 8209
intro 8210
mp 1354 2282 2282
intro 8212
intro 8213
mp 1362 2282 8214
intro 8215
dne 8216
mp 1354 2282 8217
mp 1360 2282 2282
intro 8219
intro 8220
mp 1362 2282 8221
intro 8222
dne 8223
spec 8078 1 2282
* 1508 5
+ 8226 17
= 8227 1
= 1 547
refl 142
law 8230
subst 8229 142 1356 2282 8231
= 8227 42
= 1550 1541
spec 66 1350 2282
spec 8234 1 8235
refl 1427
law 8237
subst 8233 1426 1355 8236 8238
subst 8228 1356 142 8232 8239
mp 1428 8225 8240
intro 8241
mp 8080 2282 8242
intro 8243
gen 8244
mp 1359 8224 8245
intro 8246
dne 8247
mp 1431 8218 8248
intro 8249
intro 8250
gen 8251
gen 8252
gen 8253
gen 8254
mp 1658 8211 8255
intro 8256
imp 686 89
all 8258
+ 681 17
= 682 8260
+ 1 142
= 8262 4363
= 142 127
imp 8263 8264
= 4341 13
= 547 5
imp 8266 8267
all 8268
spec 46 127 2282
spec 8269 17 8270
spec 8265 681 8271
+ 5083 142
= 8273 1
= 827 1
* 676 1
+ 8276 127
+ 5083 127
= 8277 8278
imp 1411 717
imp 136 8280
spec 229 5 2282
spec 8281 1 8282
= 696 676
imp 8284 89
all 8285
imp 8286 89
= 675 1834
imp 8288 89
all 8289
imp 8290 89
+ 1975 127
= 8292 827
+ 8276 142
= 8294 827
imp 8295 219
imp 8293 8296
imp 8291 8297
= 2609 3297
imp 8299 89
all 8300
imp 8301 89
+ 2128 142
= 8303 1590
* 1834 1
+ 8305 547
= 8306 1590
imp 8307 219
imp 8304 8308
imp 8302 8309
all 8310
= 3687 3362
imp 8312 89
all 8313
imp 8314 89
+ 3298 547
= 8316 1735
* 3297 1
+ 8318 17
= 8319 1735
imp 8320 219
imp 8317 8321
imp 8315 8322
all 8323
all 8324
= 675 3441
imp 8326 89
all 8327
imp 8328 89
+ 3363 127
= 8330 1768
* 3362 1
+ 8332 17
= 8333 1768
imp 8334 219
imp 8331 8335
imp 8329 8336
all 8337
all 8338
all 8339
= 682 2713
= 685 2713
imp 8342 219
imp 8341 8343
imp 680 8344
all 8345
all 8346
all 8347
all 8348
spec 694 547 2282
spec 8349 142 8350
spec 8340 17 8351
spec 8325 127 8352
spec 8311 1 8353
spec 8298 5 8354
mp 8287 8355 2282
mp 686 8356 2282
mp 683 8357 2282
mp 123 8283 8358
= 2609 1834
imp 8360 89
all 8361
imp 8362 89
= 8273 827
= 8277 827
imp 8365 1411
imp 8364 8366
imp 8363 8367
= 3687 3297
imp 8369 89
all 8370
imp 8371 89
+ 2128 547
= 8373 1590
+ 8305 142
= 8375 1590
imp 8376 219
imp 8374 8377
imp 8372 8378
all 8379
= 6374 3362
imp 8381 89
all 8382
imp 8383 89
+ 3298 827
= 8385 1735
imp 8386 8321
imp 8384 8387
all 8388
all 8389
spec 8340 127 8351
spec 8390 17 8391
spec 8380 5 8392
spec 8368 1 8393
mp 680 8394 2282
mp 683 8395 2282
mp 686 8396 2282
mp 219 8359 8397
subst 472 5 1 8398 2566
subst 310 1 5 8399 2340
refl 8260
law 8401
subst 8279 5 1 8400 8402
= 1 8292
refl 685
law 8405
subst 8404 685 547 2282 8406
subst 8275 685 8260 8403 8407
subst 8274 547 8260 8408 2282
mp 8261 8272 8409
mp 4947 2282 8410
intro 8411
gen 8412
mp 8259 2282 8413
intro 8414
dne 8415
mp 37 2282 8416
intro 8417
gen 8418
mp 1636 2282 8419
intro 8420
dne 8421
intro 8422
mp 1644 2282 2282
intro 8424
intro 8425
mp 1646 2282 8426
intro 8427
dne 8428
mp 1644 8423 8429
intro 8430
mp 414 2282 2282
intro 8432
intro 8433
mp 1646 2282 8434
intro 8435
dne 8436
mp 414 8431 8437
intro 8438
mp 1647 8439 2282
intro 8440
mp 1637 2282 2282
intro 8442
intro 8443
mp 1639 2282 8444
intro 8445
dne 8446
mp 1637 8441 8447
intro 8448
mp 1632 2282 2282
intro 8450
intro 8451
mp 1639 2282 8452
intro 8453
dne 8454
mp 1632 8449 8455
intro 8456
mp 1640 8457 2282
intro 8458
intro 8459
gen 8460
gen 8461
gen 8462
gen 8463
mp 1653 8257 8464
intro 8465
+ 5 1355
= 8467 142
spec 7651 1355 2282
* 5 1508
+ 17 8470
= 8471 1
= 25 42
spec 15 5 2282
spec 8473 1355 8474
subst 8472 1356 142 8232 8475
mp 8468 8469 8476
intro 8477
mp 7653 2282 8478
intro 8479
gen 8480
mp 1359 8224 8481
intro 8482
dne 8483
intro 8484
gen 8485
gen 8486
gen 8487
gen 8488
mp 1628 8466 8489
intro 8490
* 6 547
s 8492
* 8493 1
* 7493 17
s 8495
= 8494 8496
imp 8497 89
all 8498
imp 8499 89
imp 345 8500
all 8501
imp 8502 89
all 8503
imp 219 621
imp 256 8505
all 8506
* 6 827
s 8508
* 8509 1
* 6081 17
s 8511
= 8510 8512
imp 8513 89
all 8514
imp 8515 89
imp 432 8516
all 8517
imp 8518 89
all 8519
imp 8520 89
imp 8507 8521
imp 760 8522
spec 1522 17 2282
spec 8523 5 8524
mp 453 8525 2282
mp 1572 8526 2282
+ 7498 127
= 5 8528
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8087 8533
imp 8534 89
imp 1744 7139
imp 1728 8536
all 8537
all 8538
imp 8539 89
imp 8535 8540
imp 8541 89
imp 8542 89
all 8543
imp 8544 89
s 8226
* 1507 547
+ 8547 17
* 8546 8548
+ 547 8549
= 8550 1542
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 1540 8555
imp 8556 89
* 7524 127
s 8558
* 7523 1590
+ 8560 142
* 8559 8561
+ 1590 8562
= 8563 1592
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 1589 8568
imp 8569 89
imp 1599 8570
imp 1583 8571
all 8572
all 8573
imp 8574 89
imp 8557 8575
imp 8576 89
s 1426
* 1349 142
+ 8579 5
* 8578 8580
+ 142 8581
spec 8543 8582 2282
= 25 1507
imp 8584 89
all 8585
imp 8586 89
imp 136 6313
spec 190 5 2282
spec 8588 1349 8589
= 143 1507
imp 8591 89
all 8592
imp 8593 89
= 25 142
imp 8595 89
all 8596
imp 8597 89
= 128 547
imp 8599 89
all 8600
imp 8601 89
imp 6917 136
imp 8602 8603
= 143 17
imp 8605 89
all 8606
imp 8607 89
imp 123 1681
imp 8608 8609
all 8610
spec 140 5 2282
spec 8611 127 8612
spec 8604 1349 8613
mp 8598 8614 2282
+ 5980 1
= 8616 1507
imp 8617 89
all 8618
imp 8619 89
= 143 5980
imp 8621 89
all 8622
imp 8623 89
* 51 547
= 4340 8625
imp 8626 89
all 8627
imp 8628 89
+ 8625 1
= 8630 5
imp 8631 89
all 8632
imp 8633 89
imp 8634 6917
imp 8629 8635
= 4352 17
imp 8637 89
all 8638
imp 8639 89
imp 123 6928
imp 8640 8641
all 8642
spec 140 127 2282
spec 8643 5577 8644
spec 8636 1349 8645
= 127 5577
imp 4948 6917
spec 125 127 2282
spec 8648 5577 8649
= 1 5980
spec 56 127 2282
refl 5577
law 8653
subst 8651 5577 127 8652 8654
mp 8647 8650 8655
mp 8624 8646 8656
= 143 142
imp 8658 89
all 8659
imp 8660 89
= 252 410
imp 8662 89
all 8663
imp 8664 89
= 252 674
imp 8666 89
all 8667
imp 8668 89
= 8630 681
imp 8670 89
all 8671
imp 8672 89
imp 6917 8673
imp 8669 8674
= 252 676
imp 8676 89
all 8677
imp 8678 89
+ 5169 1
= 8680 1975
imp 8681 89
all 8682
imp 8683 89
imp 123 8684
imp 8679 8685
all 8686
= 8680 163
imp 8688 89
all 8689
imp 8690 89
imp 123 8691
imp 453 8692
all 8693
all 8694
spec 172 51 2282
spec 8695 183 8696
spec 8687 127 8697
spec 8675 127 8698
spec 408 17 2282
mp 8665 8699 8700
spec 107 127 2282
mp 8661 8701 8702
mp 8620 8657 8703
mp 8594 8615 8704
mp 8587 8590 8705
mp 1540 2282 8706
* 1 8580
+ 8708 142
* 8709 1350
+ 8710 5
= 8582 8711
spec 8552 8709 2282
s 1550
* 8714 8548
+ 547 8715
* 1 8548
+ 8717 547
* 8718 1508
+ 8719 17
= 8716 8720
s 8088
* 7492 827
+ 8723 5
* 8722 8724
+ 827 8725
* 1 8724
+ 8727 827
* 8728 7493
+ 8729 5
= 8726 8730
all 8731
s 8111
* 7523 17
+ 8734 5
* 8733 8735
+ 17 8736
* 1 8735
+ 8738 17
* 8739 7524
+ 8740 5
= 8737 8741
all 8742
all 8743
spec 1535 1349 2282
spec 8744 142 8745
spec 8732 5 8746
spec 8721 1 8747
mp 8712 8713 8748
intro 8749
mp 8554 8707 8750
intro 8751
mp 8557 2282 8752
= 8166 8562
imp 8754 89
all 8755
imp 8756 89
* 6650 1
= 8758 5
imp 8759 89
all 8760
imp 8761 89
+ 1735 5
= 8763 6687
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 6686 8768
imp 8769 89
imp 8762 8770
imp 6694 8771
+ 8723 127
* 8496 8773
= 184 6696
imp 8775 89
all 8776
imp 8777 89
+ 6701 17
= 1768 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
* 6696 1
= 8787 5
imp 8788 89
all 8789
imp 8790 89
+ 1768 5
= 8792 8779
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8778 8797
imp 8798 89
imp 8791 8799
imp 8786 8800
all 8801
= 184 7264
imp 8803 89
all 8804
imp 8805 89
+ 7269 17
= 2713 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8806 8812
imp 8813 89
* 7264 1
= 8815 5
imp 8816 89
all 8817
imp 8818 89
+ 2713 5
= 8820 8807
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8806 8825
imp 8826 89
imp 8819 8827
imp 8814 8828
all 8829
all 8830
= 2956 1542
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 1540 8836
imp 8837 89
+ 2956 5
= 8839 1542
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 1540 8844
imp 8845 89
imp 1554 8846
imp 8838 8847
all 8848
all 8849
all 8850
spec 1568 827 2282
spec 8851 547 8852
spec 8831 5 8853
spec 8802 1 8854
spec 8772 8774 8855
mp 1599 8856 2282
= 8166 8559
imp 8858 89
all 8859
imp 8860 89
* 1834 1590
s 8862
* 8863 142
s 8864
= 8758 8865
imp 8866 89
all 8867
imp 8868 89
* 8865 5
= 8758 8870
imp 8871 89
all 8872
imp 8873 89
imp 8869 8874
= 8787 17
imp 8876 89
all 8877
imp 8878 89
= 8787 69
imp 8880 89
all 8881
imp 8882 89
imp 8879 8883
all 8884
spec 896 8493 2282
spec 8885 8496 8886
spec 8875 8773 8887
= 7 827
imp 8889 89
all 8890
imp 8891 89
* 6 1590
s 8893
* 8894 1
= 8895 8865
imp 8896 89
all 8897
imp 8898 89
imp 8892 8899
spec 8900 5 2282
mp 1583 8901 2282
mp 8861 8888 8902
mp 8757 8857 8903
intro 8904
intro 8905
gen 8906
gen 8907
mp 8574 8753 8908
intro 8909
mp 8577 8583 8910
intro 8911
mp 8545 2282 8912
intro 8913
gen 8914
mp 8504 8527 8915
intro 8916
dne 8917
intro 8918
intro 8919
intro 8920
gen 8921
gen 8922
gen 8923
gen 8924
mp 1623 8491 8925
intro 8926
mp 1540 2282 2282
intro 8928
intro 8929
mp 1548 2282 8930
intro 8931
dne 8932
mp 1540 2282 8933
mp 1546 2282 2282
intro 8935
intro 8936
mp 1548 2282 8937
intro 8938
dne 8939
+ 827 17
= 8941 8528
imp 8942 89
all 8943
imp 8944 89
= 8088 17
imp 8946 89
all 8947
+ 1590 127
+ 7529 142
= 8949 8950
imp 8951 89
all 8952
imp 8953 89
* 8 7493
+ 8955 127
= 8941 8956
spec 8952 8 2282
* 18 7524
+ 8959 142
= 4363 8960
* 5 7493
+ 8962 127
= 1 1590
refl 827
law 8965
subst 8964 827 8963 2282 8966
* 17 7524
+ 8968 142
+ 8969 1
= 8970 8960
* 7524 5
= 1 8972
refl 8088
law 8974
subst 8973 8088 17 2282 8975
subst 448 17 8088 8976 2408
+ 8969 8972
= 8978 1
* 142 547
* 1 8980
* 5 8980
+ 1364 127
+ 8982 8983
+ 5 8984
+ 4080 8985
+ 8981 8986
+ 1 8987
= 1 8960
= 8960 1
+ 8982 1364
+ 5 8991
+ 4080 8992
+ 8981 8993
+ 1 8994
+ 8995 127
* 547 827
* 5 8997
* 17 8997
+ 8999 4949
+ 17 9000
+ 1882 9001
+ 8998 9002
+ 5 9003
+ 9004 142
= 9005 1
+ 8994 127
+ 1 9007
+ 9003 142
+ 5 9009
= 9010 8
= 9009 1
+ 8993 127
+ 8981 9013
+ 9002 142
+ 8998 9015
+ 8998 1
= 9016 9017
= 9015 1
+ 8992 127
+ 4080 9020
+ 9001 142
+ 1882 9022
+ 1882 1
= 9023 9024
= 9022 1
+ 8991 127
+ 5 9027
+ 9000 142
+ 17 9029
= 9030 25
+ 9000 1
+ 4949 1
+ 8999 9033
= 9032 9034
* 827 1590
* 127 9036
+ 9037 5
+ 9038 1
+ 9037 8
= 9039 9040
all 9041
spec 23 8982 2282
spec 9042 1364 9043
spec 9035 127 9044
refl 9028
law 9046
subst 9031 9027 8984 9045 9047
+ 9001 1
+ 17 9032
= 9049 9050
+ 127 8
= 174 9052
all 9053
spec 23 5 2282
spec 9054 8991 9055
spec 9051 127 9056
subst 9026 9028 8985 9048 9057
refl 9021
law 9059
subst 9025 9020 8985 9058 9060
+ 9002 1
+ 1882 9049
= 9062 9063
* 17 1590
+ 9065 5
+ 9066 1
+ 9065 8
= 9067 9068
all 9069
spec 23 4080 2282
spec 9070 8992 9071
spec 9064 127 9072
subst 9019 9021 8986 9061 9073
refl 9014
law 9075
subst 9018 9013 8986 9074 9076
+ 9003 1
+ 8998 9062
= 9078 9079
* 17 9036
+ 9081 5
+ 9082 1
+ 9081 8
= 9083 9084
all 9085
spec 23 8981 2282
spec 9086 8993 9087
spec 9080 127 9088
subst 9012 9014 8987 9077 9089
refl 9008
law 9091
subst 9011 9007 8987 9090 9092
+ 9004 1
+ 5 9078
= 9094 9095
spec 23 1 2282
spec 22 8994 9097
spec 9096 127 9098
subst 9006 9008 8988 9093 9099
= 8960 8262
= 8959 1
+ 8980 547
+ 51 9103
* 13 9104
+ 5 17
+ 8997 827
+ 51 9107
* 9106 9108
= 9109 1
+ 8981 4080
+ 1 9111
+ 9112 8992
+ 8998 1882
+ 5 9114
+ 9115 9001
= 9116 1
+ 9111 8992
+ 1 9118
+ 9114 9001
+ 5 9120
= 9121 8
+ 9114 1
+ 8998 9024
= 9123 9124
spec 9086 4080 9087
spec 9125 8992 9126
refl 9119
law 9128
subst 9122 9118 8994 9127 9129
+ 9115 1
+ 5 9123
= 9131 9132
spec 22 9111 9097
spec 9133 8992 9134
subst 9117 9119 8995 9130 9135
* 1 9104
* 5 9104
+ 9137 9138
* 5 9108
* 17 9108
+ 9140 9141
= 9142 1
+ 9112 9138
+ 9115 9141
= 9145 9131
= 9141 1
* 5 51
* 5 9103
+ 9148 9149
* 17 51
* 17 9107
+ 9151 9152
= 9153 1
+ 5 9149
+ 17 9152
= 9156 25
+ 8997 1
* 17 9158
+ 8999 70
= 9159 9160
* 127 8
+ 163 272
= 9162 9163
all 9164
spec 74 5 2282
spec 9165 8980 9166
spec 9161 547 9167
refl 9155
law 9169
subst 9157 9149 8991 9168 9170
+ 1 9152
= 9153 9172
refl 9150
law 9174
subst 9173 9148 5 4037 9175
subst 9154 9155 8992 9171 9176
* 17 252
+ 9151 70
= 9178 9179
spec 9165 51 9166
spec 9180 9103 9181
subst 9147 9150 8992 9177 9182
refl 9144
law 9184
subst 9146 9138 8992 9183 9185
+ 1 9141
= 9142 9187
= 9140 1
* 1 9103
+ 52 9190
* 5 9107
+ 9148 9192
= 9193 1
+ 1 9190
+ 5 9192
= 9196 8
* 5 9158
+ 8998 59
= 9198 9199
spec 74 1 2282
spec 73 8980 9201
spec 9200 547 9202
refl 9195
law 9204
subst 9197 9190 9111 9203 9205
+ 1 9192
= 9193 9207
spec 53 1 2282
refl 9191
law 9210
subst 9208 52 1 9209 9211
subst 9194 9195 9112 9206 9212
* 5 252
+ 9148 59
= 9214 9215
spec 73 51 9201
spec 9216 9103 9217
subst 9189 9191 9112 9213 9218
refl 9139
law 9220
subst 9188 9137 9112 9219 9221
subst 9143 9144 9113 9186 9222
* 9106 1
+ 59 70
= 9224 9225
spec 80 1 2282
spec 79 5 9227
spec 9226 9104 9228
subst 9110 9139 9113 9223 9229
subst 9110 9113 8995 9136 9230
* 13 7493
* 9106 7524
= 9233 9224
= 7524 1
+ 9103 51
+ 9107 51
= 9237 1
+ 51 547
+ 8980 9239
+ 8997 252
+ 51 9158
= 9241 9242
+ 9036 8
+ 9036 1
+ 5 9245
= 9244 9246
all 9247
spec 34 8980 2282
spec 9248 51 9249
spec 9243 547 9250
+ 8980 4406
+ 827 51
+ 8997 9253
= 9254 9158
+ 1 827
= 4352 9256
spec 15 547 2282
spec 9257 51 9258
refl 9252
law 9260
subst 9255 4406 9239 9259 9261
+ 9107 1
+ 8997 4352
= 9263 9264
+ 9036 5
+ 9266 1
= 9267 9244
all 9268
spec 23 8980 2282
spec 9269 547 9270
spec 9265 51 9271
subst 9238 9252 9240 9262 9272
subst 9238 9240 9104 9251 9273
s 9103
= 1 9237
+ 9103 0
s 9277
+ 9107 0
s 9279
= 9280 208
add0 9103
law 9282
refl 9278
law 9284
subst 9281 9277 9103 9283 9285
addS 9103 0
law 9287
subst 9238 9278 9275 9286 9288
refl 9236
law 9290
subst 9276 9236 9275 9289 9291
= 7524 208
= 7523 1
* 4392 547
* 9239 827
= 9296 1
+ 547 8980
spec 9257 8980 9258
+ 8625 8980
* 51 827
+ 9301 8997
+ 1 8997
= 9302 9303
spec 56 547 2282
refl 9300
law 9306
subst 9304 8625 547 9305 9307
* 9239 1
+ 55 550
= 9309 9310
+ 51 5
* 9312 1
+ 55 59
= 9313 9314
all 9315
spec 80 51 2282
spec 9316 142 9317
spec 9311 547 9318
subst 9297 9300 9298 9308 9319
subst 9297 9298 9103 9299 9320
= 7523 4133
= 676 1
= 1 4406
= 4406 1
+ 142 0
s 9326
= 3949 208
add0 142
law 9329
refl 9327
law 9331
subst 9328 9326 142 9330 9332
addS 142 0
law 9334
subst 9325 9327 674 9333 9335
refl 4404
law 9337
subst 9324 4404 674 9336 9338
subst 9323 4404 4392 4409 9339
refl 7492
law 9341
subst 9322 674 4392 9340 9342
subst 9294 9295 9103 9321 9343
refl 7493
law 9345
subst 9293 7492 9103 9344 9346
subst 9235 9275 9236 9292 9347
subst 9235 9236 9104 9274 9348
refl 9232
law 9350
subst 9234 7493 9104 9349 9351
= 8959 7529
spec 8473 1 8474
refl 8955
law 9355
subst 9353 8 13 9354 9356
subst 9102 9232 9105 9352 9357
subst 9102 9105 8995 9231 9358
refl 8956
law 9360
subst 9101 8955 8995 9359 9361
subst 8990 8996 8988 9100 9362
subst 8989 8956 8988 9363 9361
+ 8985 9112
+ 4949 142
+ 8999 9366
+ 17 9367
+ 9368 9115
= 9369 1
+ 4080 8984
+ 8981 9371
+ 1 9372
+ 5 9373
+ 1882 9367
+ 8998 9375
+ 5 9376
+ 17 9377
= 9378 1
+ 5 9372
+ 1 9380
+ 17 9376
+ 5 9382
= 9383 8
= 9382 1
+ 5 9371
+ 8981 9386
+ 17 9375
+ 8998 9388
= 9389 9017
+ 17 9024
+ 1882 25
= 9391 9392
+ 5 128
= 9052 9394
all 9395
spec 34 5 2282
spec 9396 4080 9397
spec 9393 8984 9398
refl 9387
law 9400
subst 9390 9386 8986 9399 9401
+ 17 9017
+ 8998 25
= 9403 9404
spec 9396 8981 9397
spec 9405 9371 9406
subst 9385 9387 8987 9402 9407
refl 9381
law 9409
subst 9384 9380 8987 9408 9410
spec 9396 1 9397
spec 32 9372 9412
subst 9379 9381 8988 9411 9413
+ 8984 9112
+ 5 9415
+ 9367 9115
+ 17 9417
= 9418 25
= 9417 1
+ 4080 8983
+ 8981 9421
+ 1 9422
+ 8982 9423
+ 1882 9366
+ 8998 9425
+ 5 9426
+ 8999 9427
= 9428 1
+ 8982 9422
+ 1 9430
+ 8999 9426
+ 5 9432
= 9433 8
= 9432 1
+ 8982 9421
+ 8981 9436
+ 8999 9425
+ 8998 9438
= 9439 9017
+ 8999 9024
+ 8999 1
+ 1882 9442
= 9441 9443
+ 9037 1
+ 5 9445
= 9040 9446
all 9447
spec 34 8982 2282
spec 9448 4080 9449
spec 9444 8983 9450
refl 9437
law 9452
subst 9440 9436 9371 9451 9453
+ 8999 9017
+ 8998 9442
= 9455 9456
spec 9448 8981 9449
spec 9457 9421 9458
subst 9435 9437 9372 9454 9459
refl 9431
law 9461
subst 9434 9430 9372 9460 9462
+ 8999 8
+ 5 9442
= 9464 9465
spec 9448 1 9449
spec 9466 9422 9467
subst 9429 9431 9373 9463 9468
+ 8983 9112
+ 8982 9470
+ 9366 9115
+ 8999 9472
= 9473 9442
= 9472 1
+ 4080 127
+ 8981 9476
+ 1 9477
+ 1364 9478
+ 1882 142
+ 8998 9480
+ 5 9481
+ 4949 9482
= 9483 1
+ 1364 9477
+ 1 9485
+ 4949 9481
+ 5 9487
= 9488 8
= 9487 1
+ 1364 9476
+ 8981 9491
+ 4949 9480
+ 8998 9493
= 9494 9017
+ 4949 9024
+ 1882 9033
= 9496 9497
+ 3086 8
+ 3086 1
+ 5 9500
= 9499 9501
all 9502
spec 34 1364 2282
spec 9503 4080 9504
spec 9498 127 9505
refl 9492
law 9507
subst 9495 9491 9421 9506 9508
+ 4949 9017
+ 8998 9033
= 9510 9511
spec 9503 8981 9504
spec 9512 9476 9513
subst 9490 9492 9422 9509 9514
refl 9486
law 9516
subst 9489 9485 9422 9515 9517
+ 4949 8
+ 5 9033
= 9519 9520
spec 9503 1 9504
spec 9521 9477 9522
subst 9484 9486 9423 9518 9523
+ 127 9112
+ 1364 9525
+ 142 9115
+ 4949 9527
= 9528 9033
= 9527 1
+ 127 9111
+ 1 9531
+ 142 9114
+ 5 9533
= 9534 8
= 9533 1
+ 127 4080
+ 8981 9537
+ 142 1882
+ 8998 9539
= 9540 9017
= 143 8262
spec 15 127 2282
spec 9542 4080 9543
refl 9538
law 9545
subst 9541 9537 9476 9544 9546
+ 142 9017
+ 8998 143
= 9548 9549
+ 547 8
+ 5 4340
= 9551 9552
all 9553
spec 34 127 2282
spec 9554 8981 9555
spec 9550 4080 9556
subst 9536 9538 9477 9547 9557
refl 9532
law 9559
subst 9535 9531 9477 9558 9560
spec 9554 1 9555
spec 4399 9111 9562
subst 9530 9532 9478 9561 9563
refl 9526
law 9565
subst 9529 9525 9478 9564 9566
+ 9366 1
+ 4949 143
= 9568 9569
+ 3086 5
+ 9571 1
= 9572 9499
all 9573
spec 23 1364 2282
spec 9574 127 9575
spec 9570 9112 9576
subst 9475 9526 9479 9567 9577
subst 9475 9479 9423 9524 9578
refl 9471
law 9580
subst 9474 9470 9423 9579 9581
+ 9367 1
+ 8999 9568
= 9583 9584
spec 9042 8983 9043
spec 9585 9112 9586
subst 9420 9471 9424 9582 9587
subst 9420 9424 9373 9469 9588
refl 9416
law 9590
subst 9419 9415 9373 9589 9591
+ 9368 1
+ 17 9583
= 9593 9594
spec 9054 8984 9055
spec 9595 9112 9596
subst 9370 9416 9374 9592 9597
subst 9370 9374 8988 9414 9598
+ 8985 8088
+ 9368 8972
= 9601 9593
= 8972 1
* 9104 1
* 9108 5
= 9605 1
* 9103 1
+ 55 9607
* 9107 5
+ 1330 9609
= 9610 1
+ 1 9607
+ 5 9609
= 9613 8
= 9609 1
* 8980 1
+ 9616 550
* 8997 5
* 827 5
+ 9618 9619
= 9620 1
+ 8981 550
+ 8998 9619
= 9623 9017
* 827 1
= 9625 4133
spec 66 547 2282
spec 9626 1 9627
refl 9622
law 9629
subst 9624 550 4080 9628 9630
+ 1 9619
= 9620 9632
= 9618 1
* 142 4080
* 547 1882
= 9636 1
* 4267 547
* 1364 1
* 5 550
= 9639 9640
spec 85 142 2431
spec 9641 547 9642
* 583 547
* 548 827
= 9645 4133
= 550 4080
spec 66 142 2282
spec 9647 1 9648
refl 9644
law 9650
subst 9646 583 4267 9649 9651
= 1 9645
* 9619 1
* 827 59
= 9654 9655
all 9656
spec 86 142 2282
spec 9657 1 9658
spec 4280 547 9659
subst 9653 9644 9635 9660 9651
subst 9637 9644 9638 9652 9661
subst 9637 9638 8981 9643 9662
* 142 550
* 547 9619
= 9665 550
refl 9664
law 9667
subst 9666 550 4080 9628 9668
* 8997 1
* 547 9625
= 9670 9671
spec 9657 547 9658
spec 9672 1 9673
subst 9634 9664 9635 9669 9674
subst 9634 9635 8981 9663 9675
refl 9617
law 9677
subst 9633 9616 8981 9676 9678
subst 9621 9622 9111 9631 9679
* 9107 1
+ 9670 9625
= 9681 9682
* 9266 1
* 9036 1
+ 9685 59
= 9684 9686
all 9687
spec 80 8980 2282
spec 9688 547 9689
spec 9683 1 9690
subst 9615 9617 9111 9680 9691
refl 9612
law 9693
subst 9614 9607 9111 9692 9694
+ 1 9609
= 9610 9696
refl 9608
law 9698
subst 9697 55 1 3196 9699
subst 9611 9612 9112 9695 9700
* 9108 1
+ 55 9681
= 9702 9703
spec 9316 9103 9317
spec 9704 1 9705
subst 9606 9608 9112 9701 9706
= 8972 64
subst 9708 7493 9104 9349 8975
subst 9603 9604 9112 9707 9709
refl 9600
law 9711
subst 9602 8088 9112 9710 9712
+ 1 8972
= 8978 9714
= 8969 1
= 8969 8262
= 8968 1
= 8968 70
refl 8962
law 9720
subst 9719 7493 9104 9349 9721
subst 9718 9138 8992 9183 9722
refl 8963
law 9724
subst 9717 8962 8992 9723 9725
subst 9716 9020 8985 9058 9726
+ 8963 8088
refl 9728
law 9729
subst 9715 8963 8985 9727 9730
subst 8979 9600 9365 9713 9731
subst 8979 9365 8988 9599 9732
subst 8979 8988 8956 9364 9733
subst 8971 8088 17 8977 9734
subst 8961 8963 827 8967 9735
mp 8957 8958 9736
intro 9737
mp 8954 2282 9738
intro 9739
gen 9740
mp 8948 2282 9741
intro 9742
dne 9743
mp 8945 2282 9744
intro 9745
gen 9746
mp 1545 8940 9747
intro 9748
dne 9749
mp 1559 8934 9750
intro 9751
intro 9752
intro 9753
gen 9754
gen 9755
gen 9756
gen 9757
gen 9758
mp 1569 8927 9759
intro 9760
* 1711 702
+ 127 9762
= 9763 1
* 5 127
* 1 9765
* 1 851
* 17 2361
* 1 9768
+ 17 851
+ 5 9770
+ 9769 9771
+ 9767 9772
+ 9766 9773
+ 64 9774
* 5 702
+ 9776 127
* 9777 674
+ 9778 17
= 1 9779
= 9779 1
+ 9769 9770
+ 9767 9782
+ 9766 9783
+ 64 9784
+ 9785 5
* 5 846
* 5 3197
* 127 2371
* 5 9789
+ 127 3197
+ 9790 9791
+ 9788 9792
+ 9787 9793
+ 2418 9794
+ 9795 17
= 9796 1
+ 9784 5
+ 64 9798
+ 9794 17
+ 2418 9800
+ 2418 1
= 9801 9802
= 9800 1
+ 9783 5
+ 9766 9805
+ 9793 17
+ 9787 9807
+ 9787 1
= 9808 9809
= 9807 1
+ 9782 5
+ 9767 9812
+ 9792 17
+ 9788 9814
+ 9788 1
= 9815 9816
= 9814 1
+ 9770 5
+ 9769 9819
+ 9791 17
+ 9790 9821
+ 9790 1
= 9822 9823
= 9821 1
+ 5 851
+ 17 9826
+ 127 25
+ 17 128
= 9828 9829
spec 4400 5 4401
spec 9830 851 9831
+ 851 5
+ 17 9833
+ 3197 17
+ 127 9835
= 9836 128
+ 3197 1
+ 1 3197
= 9838 9839
spec 15 851 2282
spec 9840 5 9841
refl 9834
law 9843
subst 9837 9833 9826 9842 9844
+ 9791 1
+ 127 9838
= 9846 9847
spec 4419 851 4420
spec 9848 5 9849
subst 9825 9834 9827 9845 9850
subst 9825 9827 9771 9832 9851
refl 9820
law 9853
subst 9824 9819 9771 9852 9854
+ 9792 1
+ 9790 9846
= 9856 9857
* 142 2815
* 17 9859
+ 9860 5
+ 9861 1
+ 9860 8
= 9862 9863
all 9864
spec 23 9769 2282
spec 9865 9770 9866
spec 9858 5 9867
subst 9818 9820 9772 9855 9868
refl 9813
law 9870
subst 9817 9812 9772 9869 9871
+ 9793 1
+ 9788 9856
= 9873 9874
* 17 8980
+ 9876 5
+ 9877 1
+ 9876 8
= 9878 9879
all 9880
spec 23 9767 2282
spec 9881 9782 9882
spec 9875 5 9883
subst 9811 9813 9773 9872 9884
refl 9806
law 9886
subst 9810 9805 9773 9885 9887
+ 9794 1
+ 9787 9873
= 9889 9890
* 17 1842
+ 9892 5
+ 9893 1
+ 9892 8
= 9894 9895
all 9896
spec 23 9766 2282
spec 9897 9783 9898
spec 9891 5 9899
subst 9804 9806 9774 9888 9900
refl 9799
law 9902
subst 9803 9798 9774 9901 9903
+ 9795 1
+ 2418 9889
= 9905 9906
+ 9833 1
+ 851 8
= 9908 9909
all 9910
spec 23 64 2282
spec 9911 9784 9912
spec 9907 5 9913
subst 9797 9799 9775 9904 9914
= 9779 42
= 9778 1
+ 9767 17
+ 64 9918
* 9919 4334
+ 9788 127
+ 2418 9921
* 9922 4392
= 9923 1
+ 64 9766
+ 9925 9783
+ 2418 9787
+ 9927 1
+ 2418 9809
= 9928 9929
spec 9911 9766 9912
spec 9930 9783 9931
* 64 4334
* 9918 4334
+ 9933 9934
* 2418 4392
* 9921 4392
+ 9936 9937
= 9938 1
+ 9925 9934
+ 9927 9937
= 9941 9928
= 9937 1
+ 9767 9769
+ 9944 9770
+ 9788 9790
+ 9946 1
+ 9788 9823
= 9947 9948
spec 9881 9769 9882
spec 9949 9770 9950
* 9767 4334
* 17 4334
+ 9952 9953
* 9788 4392
* 127 4392
+ 9955 9956
= 9957 1
+ 9944 9953
+ 9946 9956
= 9960 9947
= 9956 1
+ 9151 851
* 127 51
+ 9964 3197
= 9965 9839
spec 53 17 2282
refl 9963
law 9968
subst 9966 9151 17 9967 9969
* 127 252
+ 9964 272
= 9971 9972
* 142 8
+ 581 583
= 9974 9975
all 9976
spec 74 17 2282
spec 9977 51 9978
spec 9973 127 9979
subst 9962 9963 9770 9970 9980
refl 9959
law 9982
subst 9961 9953 9770 9981 9983
+ 1 9956
= 9957 9985
= 9955 1
* 9767 51
* 9767 127
+ 9988 9989
* 9788 51
* 9788 142
+ 9991 9992
= 9993 1
+ 9767 9989
+ 9788 9992
= 9996 9816
= 9992 1
* 851 127
* 1 9999
* 3197 142
* 5 10001
= 10002 59
* 3197 1
* 127 583
= 10004 10005
all 4277
spec 86 17 2282
spec 10007 127 10008
spec 10006 127 10009
refl 10000
law 10011
subst 10003 9999 9768 10010 10012
* 9788 1
* 5 10004
= 10014 10015
spec 85 851 2431
spec 10016 127 10017
subst 9998 10000 9769 10013 10018
refl 9995
law 10020
subst 9997 9989 9769 10019 10021
+ 1 9992
= 9993 10023
spec 53 9767 2282
refl 9990
law 10026
subst 10024 9988 9767 10025 10027
subst 9994 9995 9944 10022 10028
* 9788 252
+ 9991 10014
= 10030 10031
* 9876 8
* 9876 5
* 9876 1
+ 10034 10035
= 10033 10036
all 10037
spec 74 9767 2282
spec 10038 51 10039
spec 10032 127 10040
subst 9987 9990 9944 10029 10041
refl 9954
law 10043
subst 9986 9952 9944 10042 10044
subst 9958 9959 9945 9984 10045
* 9921 1
+ 10014 272
= 10047 10048
* 9877 1
+ 10035 59
= 10050 10051
all 10052
spec 80 9767 2282
spec 10053 17 10054
spec 10049 4334 10055
subst 9943 9954 9945 10046 10056
subst 9943 9945 9783 9951 10057
refl 9940
law 10059
subst 9942 9934 9783 10058 10060
+ 1 9937
= 9938 10062
= 9936 1
* 64 51
* 64 127
+ 10065 10066
* 2418 51
* 2418 142
+ 10068 10069
= 10070 1
+ 64 10066
+ 2418 10069
= 10073 9802
spec 2430 127 2432
refl 10072
law 10076
subst 10074 10066 9766 10075 10077
+ 1 10069
= 10070 10079
spec 53 64 2282
refl 10067
law 10082
subst 10080 10065 64 10081 10083
subst 10071 10072 9925 10078 10084
* 2418 252
+ 10068 2428
= 10086 10087
* 851 8
* 851 5
* 851 1
+ 10090 10091
= 10089 10092
all 10093
spec 74 64 2282
spec 10094 51 10095
spec 10088 127 10096
subst 10064 10067 9925 10085 10097
refl 9935
law 10099
subst 10063 9933 9925 10098 10100
subst 9939 9940 9926 10061 10101
* 9922 1
+ 2428 10047
= 10103 10104
* 9833 1
+ 10091 59
= 10106 10107
all 10108
spec 80 64 2282
spec 10109 9918 10110
spec 10105 4334 10111
subst 9924 9935 9926 10102 10112
subst 9924 9926 9785 9932 10113
* 9919 410
* 9922 674
= 10116 10103
= 674 1
spec 9542 51 9543
= 1 4404
= 4404 1
= 9327 208
add0 127
law 10123
refl 4371
law 10125
subst 10122 4068 127 10124 10126
addS 127 0
law 10128
subst 10121 4371 410 10127 10129
refl 4367
law 10131
subst 10120 4367 410 10130 10132
subst 10118 4367 4334 10119 10133
refl 10115
law 10135
subst 10117 410 4334 10134 10136
* 1 674
= 9778 10138
= 9777 1
+ 64 9767
+ 10141 17
+ 2418 9788
+ 10143 1
+ 2418 9816
= 10144 10145
spec 9911 9767 9912
spec 10146 17 10147
= 9777 4363
= 9776 1
* 1 9826
* 5 25
+ 2418 59
= 10152 10153
spec 73 5 9201
spec 10154 851 10155
= 9776 59
= 702 1
= 702 42
spec 4268 17 4269
refl 1525
law 10161
subst 10159 646 851 10160 10162
subst 10158 9833 9826 9842 10163
refl 1528
law 10165
subst 10157 1525 9826 10164 10166
subst 10150 10151 10141 10156 10167
refl 1529
law 10169
subst 10149 1528 10141 10168 10170
subst 10140 10142 9919 10148 10171
refl 1530
law 10173
subst 10139 1529 9919 10172 10174
subst 9917 10115 9920 10137 10175
subst 9917 9920 9785 10114 10176
refl 1531
law 10178
subst 9916 1530 9785 10177 10179
subst 9781 9786 9775 9915 10180
subst 9780 1531 9775 10181 10179
+ 9769 9826
+ 9767 10183
+ 9766 10184
+ 64 10185
+ 17 10186
+ 17 3197
+ 9790 10188
+ 9788 10189
+ 9787 10190
+ 2418 10191
+ 127 10192
= 10193 1
+ 17 10185
+ 64 10195
+ 127 10191
+ 2418 10197
= 10198 9802
= 10197 1
+ 17 10184
+ 9766 10201
+ 127 10190
+ 9787 10203
= 10204 9809
= 10203 1
+ 17 10183
+ 9767 10207
+ 127 10189
+ 9788 10209
= 10210 9816
= 10209 1
+ 9769 9827
+ 127 10188
+ 9790 10214
= 10215 9823
refl 10213
law 10217
subst 10216 9827 9771 9832 10218
+ 127 9823
+ 9790 128
= 10220 10221
spec 4400 9769 4401
spec 10222 9826 10223
subst 10212 10213 9772 10219 10224
refl 10208
law 10226
subst 10211 10207 9772 10225 10227
+ 127 9816
+ 9788 128
= 10229 10230
spec 4400 9767 4401
spec 10231 10183 10232
subst 10206 10208 9773 10228 10233
refl 10202
law 10235
subst 10205 10201 9773 10234 10236
+ 127 9809
+ 9787 128
= 10238 10239
spec 4400 9766 4401
spec 10240 10184 10241
subst 10200 10202 9774 10237 10242
refl 10196
law 10244
subst 10199 10195 9774 10243 10245
+ 127 9802
+ 2418 128
= 10247 10248
spec 4400 64 4401
spec 10249 10185 10250
subst 10194 10196 9775 10246 10251
= 9763 128
= 9762 1
+ 1 2002
+ 51 10255
* 10256 9826
+ 5 4260
+ 51 10258
* 10259 10188
= 10260 1
+ 9766 9944
+ 64 10262
+ 9826 10263
+ 9787 9946
+ 2418 10265
+ 10188 10266
= 10267 1
+ 9769 851
+ 9767 10269
+ 9766 10270
+ 64 10271
+ 5 10272
+ 9790 3197
+ 9788 10274
+ 9787 10275
+ 2418 10276
+ 17 10277
= 10278 1
+ 5 10271
+ 64 10280
+ 17 10276
+ 2418 10282
= 10283 9802
= 10282 1
+ 5 10270
+ 9766 10286
+ 17 10275
+ 9787 10288
= 10289 9809
= 10288 1
+ 5 10269
+ 9767 10292
+ 17 10274
+ 9788 10294
= 10295 9816
+ 17 9823
+ 9790 25
= 10297 10298
spec 9396 9769 9397
spec 10299 851 10300
refl 10293
law 10302
subst 10296 10292 10183 10301 10303
+ 17 9816
+ 9788 25
= 10305 10306
spec 9396 9767 9397
spec 10307 10269 10308
subst 10291 10293 10184 10304 10309
refl 10287
law 10311
subst 10290 10286 10184 10310 10312
+ 17 9809
+ 9787 25
= 10314 10315
spec 9396 9766 9397
spec 10316 10270 10317
subst 10285 10287 10185 10313 10318
refl 10281
law 10320
subst 10284 10280 10185 10319 10321
+ 17 9802
+ 2418 25
= 10323 10324
spec 9396 64 9397
spec 10325 10271 10326
subst 10279 10281 10186 10322 10327
+ 851 10263
+ 5 10329
+ 3197 10266
+ 17 10331
= 10332 25
= 10331 1
+ 851 10262
+ 64 10335
+ 3197 10265
+ 2418 10337
= 10338 9802
= 10337 1
+ 851 9944
+ 9766 10341
+ 3197 9946
+ 9787 10343
= 10344 9809
= 10343 1
+ 851 9769
+ 9767 10347
+ 3197 9790
+ 9788 10349
= 10350 9816
spec 9840 9769 9841
refl 10348
law 10353
subst 10351 10347 10269 10352 10354
+ 3197 9816
+ 9788 9838
= 10356 10357
+ 8980 8
+ 8980 1
+ 5 10360
= 10359 10361
all 10362
spec 34 851 2282
spec 10363 9767 10364
spec 10358 9769 10365
subst 10346 10348 10270 10355 10366
refl 10342
law 10368
subst 10345 10341 10270 10367 10369
+ 3197 9809
+ 9787 9838
= 10371 10372
spec 10363 9766 10364
spec 10373 9944 10374
subst 10340 10342 10271 10370 10375
refl 10336
law 10377
subst 10339 10335 10271 10376 10378
+ 3197 9802
+ 2418 9838
= 10380 10381
spec 10363 64 10364
spec 10382 10262 10383
subst 10334 10336 10272 10379 10384
refl 10330
law 10386
subst 10333 10329 10272 10385 10387
+ 10188 1
+ 17 9838
= 10389 10390
spec 9054 851 9055
spec 10391 10263 10392
subst 10268 10330 10273 10388 10393
subst 10268 10273 10186 10328 10394
* 51 9826
* 10255 9826
+ 10396 10397
* 51 10188
* 10258 10188
+ 10399 10400
= 10401 1
+ 9826 10397
+ 10188 10400
= 10404 10389
= 10400 1
+ 9766 9769
+ 10141 10407
+ 9787 9790
+ 10143 10409
= 10410 1
+ 9767 10407
+ 64 10412
+ 9788 10409
+ 2418 10414
= 10415 9802
+ 9788 9809
+ 9787 9816
= 10417 10418
+ 9876 1
+ 5 10420
= 9879 10421
all 10422
spec 34 9767 2282
spec 10423 9766 10424
spec 10419 9769 10425
refl 10413
law 10427
subst 10416 10412 10262 10426 10428
spec 10146 10407 10147
subst 10411 10413 10263 10429 10430
* 2002 9826
+ 10151 10432
* 5 10188
* 4260 10188
+ 10434 10435
= 10436 1
+ 10141 10432
+ 10143 10435
= 10439 10144
= 10435 1
* 2002 5
* 2002 851
+ 10442 10443
* 4260 17
* 4260 3197
+ 10445 10446
= 10447 1
+ 9766 10443
+ 9787 10446
= 10450 9809
= 10446 1
* 127 851
* 1 10453
* 142 3197
* 5 10455
= 10456 59
= 10455 1
* 646 127
* 701 142
= 10460 4267
refl 10459
law 10462
subst 10461 646 851 10160 10463
= 1 10460
* 701 1
* 142 272
= 10466 10467
spec 4281 17 4282
spec 10468 127 10469
subst 10465 10459 10453 10470 10463
subst 10458 10459 9999 10464 10471
subst 10458 9999 9768 10010 10472
refl 10454
law 10474
subst 10457 10453 9768 10473 10475
spec 4263 851 4264
subst 10452 10454 9769 10476 10477
refl 10449
law 10479
subst 10451 10443 9769 10478 10480
+ 1 10446
= 10447 10482
= 10445 1
* 1 163
* 5 161
= 10486 59
spec 4268 5 4269
refl 10485
law 10489
subst 10487 163 9765 10488 10490
spec 4263 5 4264
subst 10484 10485 9766 10491 10492
refl 10444
law 10494
subst 10483 10442 9766 10493 10495
subst 10448 10449 10407 10481 10496
* 4260 25
+ 10445 4261
= 10498 10499
* 841 8
* 841 5
* 841 1
+ 10502 10503
= 10501 10504
all 10505
spec 74 2002 2282
spec 10506 5 10507
spec 10500 851 10508
subst 10441 10444 10407 10497 10509
refl 10438
law 10511
subst 10440 10432 10407 10510 10512
+ 1 10435
= 10436 10514
refl 10433
law 10516
subst 10515 10151 10141 10156 10517
subst 10437 10438 10408 10513 10518
* 10258 1
+ 59 4261
= 10520 10521
spec 79 2002 9227
spec 10522 9826 10523
subst 10406 10433 10408 10519 10524
subst 10406 10408 10263 10431 10525
refl 10403
law 10527
subst 10405 10397 10263 10526 10528
+ 1 10400
= 10401 10530
= 10399 1
* 51 851
+ 1330 10533
* 51 3197
+ 5169 10535
= 10536 1
+ 5 10533
+ 17 10535
= 10539 25
spec 56 851 2282
refl 10538
law 10542
subst 10540 10533 851 10541 10543
+ 1 10535
= 10536 10545
spec 56 5 2282
refl 10534
law 10548
subst 10546 1330 5 10547 10549
subst 10537 10538 9826 10544 10550
* 51 25
+ 5169 55
= 10552 10553
* 51 8
+ 1330 55
= 10555 10556
all 10557
spec 74 51 2282
spec 10558 5 10559
spec 10554 851 10560
subst 10532 10534 9826 10551 10561
refl 10398
law 10563
subst 10531 10396 9826 10562 10564
subst 10402 10403 10264 10529 10565
* 10259 1
+ 55 10520
= 10567 10568
spec 9316 10255 9317
spec 10569 9826 10570
subst 10261 10398 10264 10566 10571
subst 10261 10264 10186 10395 10572
* 10256 1525
* 10259 702
= 10575 10567
refl 10574
law 10577
subst 10576 1525 9826 10164 10578
* 1 702
= 9762 10580
= 1711 1
+ 10255 51
+ 10258 51
= 10584 1
+ 51 2002
+ 1 10586
+ 5 252
+ 51 8
= 10588 10589
spec 34 1 2282
spec 33 51 10591
spec 10590 2002 10592
+ 2002 51
+ 1 10594
+ 4260 51
+ 5 10596
= 10597 8
+ 4260 1
+ 1 4260
= 10599 10600
spec 15 2002 2282
spec 10601 51 10602
refl 10595
law 10604
subst 10598 10594 10586 10603 10605
+ 10258 1
+ 5 10599
= 10607 10608
spec 22 2002 9097
spec 10609 51 10610
subst 10585 10595 10587 10606 10611
subst 10585 10587 10256 10593 10612
s 10255
= 1 10584
+ 10255 0
s 10616
+ 10258 0
s 10618
= 10619 208
add0 10255
law 10621
refl 10617
law 10623
subst 10620 10616 10255 10622 10624
addS 10255 0
law 10626
subst 10585 10617 10614 10625 10627
refl 10583
law 10629
subst 10615 10583 10614 10628 10630
= 1711 208
= 681 1
* 4334 1
* 4392 5
= 10635 1
+ 55 272
+ 1330 581
= 10638 1
+ 1 272
+ 5 581
= 10641 8
refl 10640
law 10643
subst 10642 272 2002 4270 10644
+ 1 581
= 10638 10646
refl 10637
law 10648
subst 10647 55 1 3196 10649
subst 10639 10640 10255 10645 10650
* 4392 1
+ 55 583
= 10652 10653
spec 9316 127 9317
spec 10654 1 10655
subst 10636 10637 10255 10651 10656
= 681 64
refl 415
law 10659
subst 10658 410 4334 10134 10660
subst 10633 10634 10255 10657 10661
refl 1524
law 10663
subst 10632 415 10255 10662 10664
subst 10582 10614 10583 10631 10665
subst 10582 10583 10256 10613 10666
refl 1526
law 10668
subst 10581 1524 10256 10667 10669
subst 10254 10574 10257 10579 10670
subst 10254 10257 10186 10573 10671
refl 1527
law 10673
subst 10253 1526 10186 10672 10674
subst 9764 10187 9775 10252 10675
subst 9764 9775 1531 10182 10676
gen 10677
gen 10678
gen 10679
gen 10680
mp 1536 9761 10681
intro 10682
imp 432 8500
all 10684
imp 10685 89
all 10686
imp 10687 89
imp 219 10688
all 10689
spec 10689 1 2282
spec 107 1 2282
mp 107 10691 10692
intro 10693
imp 414 8500
all 10695
imp 10696 89
all 10697
imp 10698 89
imp 299 10699
imp 10689 10700
all 10701
= 7 0
imp 10703 89
all 10704
imp 10705 89
imp 10706 1514
all 10707
imp 10708 89
all 10709
imp 10710 89
imp 112 10711
ind 10689
* 6 127
s 10714
* 10715 1
* 1350 0
s 10717
= 10716 10718
imp 10719 89
all 10720
imp 10721 89
imp 10706 10722
all 10723
spec 10709 0 2282
spec 196 1 2282
imp 112 201
imp 1348 10727
= 696 17
imp 10729 89
all 10730
imp 10731 89
imp 123 5281
imp 10732 10733
all 10734
spec 140 208 2282
spec 10735 0 10736
spec 10728 1 10737
mp 10706 10738 2282
mp 112 10739 3029
mp 195 10726 10740
intro 10741
dne 10742
intro 10743
gen 10744
mp 10724 10725 10745
intro 10746
intro 10747
mp 10712 10713 10748
spec 8047 5 8048
mp 117 10750 8050
mp 299 10751 2282
mp 219 2282 10752
= 7 674
imp 10754 89
all 10755
imp 10756 89
* 7524 17
s 10758
= 8510 10759
imp 10760 89
all 10761
imp 10762 89
imp 10757 10763
all 10764
imp 10765 89
all 10766
imp 10767 89
* 1472 5
= 10769 8722
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
all 10774
= 128 127
imp 10776 89
all 10777
imp 10778 89
* 1585 5
= 10780 8733
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
imp 345 10787
imp 8661 10788
imp 7522 10789
imp 7519 10790
imp 7077 7572
imp 256 10792
all 10793
* 1730 5
s 8758
= 10795 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
imp 10802 89
imp 299 10803
imp 7653 10804
imp 10794 10805
imp 7568 10806
all 10807
= 252 1590
imp 10809 89
all 10810
imp 10811 89
= 59 1735
imp 10813 89
all 10814
imp 10815 89
imp 1464 10816
imp 256 10817
all 10818
* 1763 5
* 6770 1
s 10821
= 10820 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 299 10829
imp 794 10830
imp 10819 10831
imp 10812 10832
all 10833
all 10834
spec 1488 127 2282
spec 10835 17 10836
spec 10808 17 10837
spec 10791 5 10838
mp 760 10839 2282
mp 1467 10840 2282
spec 107 17 2282
mp 10779 10841 10842
mp 1785 10843 2282
= 7 676
imp 10845 89
all 10846
imp 10847 89
* 8863 17
s 10849
= 8895 10850
imp 10851 89
all 10852
imp 10853 89
imp 10848 10854
all 10855
imp 10856 89
all 10857
imp 10858 89
= 7 1834
imp 10860 89
all 10861
imp 10862 89
* 7797 1
* 7828 17
s 10865
= 10864 10866
imp 10867 89
all 10868
imp 10869 89
imp 10863 10870
all 10871
imp 10872 89
all 10873
imp 10874 89
* 142 10850
+ 10876 17
* 8863 10877
s 10878
= 8895 10879
imp 10880 89
all 10881
imp 10882 89
imp 10848 10883
all 10884
* 17 8722
+ 10886 1
spec 10873 10887 2282
* 1763 1
= 10889 5
imp 10890 89
all 10891
imp 10892 89
s 8972
* 8559 10894
* 127 10894
+ 10896 5
* 7524 10897
s 10898
= 1 10879
* 8863 1
s 10901
* 142 10902
+ 10903 1
* 8863 10904
s 10905
* 8865 10902
= 10906 10907
* 7828 1
s 10909
* 5 10910
+ 10911 1
* 7828 10912
s 10913
* 7828 5
s 10915
* 10916 10910
= 10914 10917
all 10918
spec 1499 7524 2282
spec 10919 127 10920
spec 10908 5 10921
refl 10899
law 10923
subst 10900 10899 10895 10922 10924
= 1 142
imp 10926 89
* 8865 10850
= 8895 10928
imp 10929 89
all 10930
imp 10931 89
* 7828 547
s 10933
= 10889 10934
imp 10935 89
all 10936
imp 10937 89
* 10934 5
= 10889 10939
imp 10940 89
all 10941
imp 10942 89
imp 10938 10943
= 8815 17
imp 10945 89
all 10946
imp 10947 89
= 8815 69
imp 10949 89
all 10950
imp 10951 89
imp 10948 10952
all 10953
* 208 827
s 10955
spec 896 10956 2282
spec 10954 8559 10957
spec 10944 10894 10958
= 10864 10934
imp 10960 89
all 10961
imp 10962 89
imp 8892 10963
spec 10964 1 2282
spec 225 1 2282
spec 224 142 10966
spec 323 1 2282
spec 322 142 10968
mp 10848 10969 2282
mp 6921 10967 10970
mp 10927 10971 2282
mp 710 10965 10972
mp 8899 10959 10973
mp 10932 2282 10974
intro 10975
* 7828 127
s 10977
* 10934 10978
= 10864 10979
imp 10980 89
all 10981
imp 10982 89
subst 310 1 142 2282 2340
* 1834 1735
s 10985
* 10986 1
= 10987 5
imp 10988 89
all 10989
imp 10990 89
* 10894 8559
= 1 10928
* 8865 1
* 1 8865
= 10994 10995
spec 66 8559 2282
spec 10996 10894 10997
refl 10895
law 10999
subst 10993 10895 10992 10998 11000
* 6740 1
= 11002 10850
imp 11003 89
all 11004
imp 11005 89
= 10987 10978
imp 11007 89
all 11008
imp 11009 89
* 10978 5
= 10987 11011
imp 11012 89
all 11013
imp 11014 89
imp 11010 11015
* 3297 1768
s 11017
* 11018 1
= 11019 17
imp 11020 89
all 11021
imp 11022 89
= 11019 69
imp 11024 89
all 11025
imp 11026 89
imp 11023 11027
all 11028
spec 896 6711 2282
spec 11029 10894 11030
spec 11016 8559 11031
* 6711 17
= 11033 10894
spec 11004 17 2282
mp 11034 11035 2282
intro 11036
mp 11006 11032 11037
subst 10991 10992 10895 11001 11038
subst 10983 142 1 10984 11039
mp 10932 2282 11040
intro 11041
mp 10927 10976 11042
intro 11043
dne 11044
subst 10893 10895 10899 10925 11045
intro 11046
gen 11047
mp 10885 10888 11048
intro 11049
mp 10875 2282 11050
intro 11051
gen 11052
mp 10772 2282 11053
intro 11054
dne 11055
mp 10859 2282 11056
intro 11057
gen 11058
mp 10775 10844 11059
intro 11060
dne 11061
mp 10768 2282 11062
intro 11063
gen 11064
mp 10687 10753 11065
intro 11066
dne 11067
intro 11068
intro 11069
gen 11070
mp 10702 10749 11071
mp 10690 10694 11072
intro 11073
intro 11074
gen 11075
gen 11076
mp 1523 10683 11077
intro 11078
s 163
* 17 11080
+ 11081 5
* 127 11082
s 11083
= 11084 1
* 5 1167
* 1 11086
+ 2436 2418
+ 11087 11088
+ 51 11089
s 646
* 11091 11080
= 1 11092
= 11092 1
+ 51 2418
+ 51 2436
* 11095 11096
+ 51 851
+ 51 9765
* 11098 11099
= 11100 1
+ 11087 2418
+ 11096 11102
* 5 9768
+ 11104 851
+ 11099 11105
= 11106 1
+ 2436 11102
+ 51 11108
+ 9765 11105
+ 51 11110
= 11111 252
+ 11104 1
+ 9765 11113
+ 9765 1
+ 11104 11115
= 11114 11116
+ 846 8
+ 846 1
+ 5 11119
= 11118 11120
all 11121
spec 34 2436 2282
spec 11122 11087 11123
spec 11117 2418 11124
refl 11109
law 11126
subst 11112 11108 11089 11125 11127
+ 11099 1
+ 51 11115
= 11129 11130
+ 9312 1
= 11132 10589
all 11133
spec 23 51 2282
spec 11134 2436 11135
spec 11131 11102 11136
subst 11107 11109 11090 11128 11137
* 51 11096
* 2418 11096
+ 11139 11140
* 51 11099
* 851 11099
+ 11142 11143
= 11144 1
+ 11096 11140
+ 11099 11143
= 11147 11129
= 11143 1
+ 2418 11087
+ 851 1
+ 1 851
= 11151 11152
spec 15 2418 2282
spec 11153 11087 11154
* 2418 2436
+ 10068 11156
* 851 51
* 851 9765
+ 11158 11159
= 11160 1
+ 2418 11156
+ 851 11159
= 11163 11151
= 11159 1
* 1 1167
* 5 11166
* 5 2361
* 17 11168
= 11169 1
* 64 1167
spec 2430 1167 2432
* 59 1167
* 69 2361
* 1 2361
= 11174 11175
refl 11173
law 11177
subst 11176 59 64 2440 11178
= 1 11174
spec 84 1167 2450
subst 11180 11173 11167 11181 11178
subst 11170 11173 11171 11179 11182
subst 11170 11171 11087 11172 11183
* 17 2436
* 5 11185
* 127 9765
* 17 11187
= 11188 70
= 11187 1
* 2436 17
* 9765 1
* 5 272
= 11192 11193
spec 85 17 2431
spec 11194 17 11195
* 70 17
* 163 127
= 11198 2002
= 272 2002
spec 66 17 2282
spec 11200 1 11201
refl 11197
law 11203
subst 11199 70 2436 11202 11204
= 1 11198
spec 10007 1 10008
spec 2447 17 11207
subst 11206 11197 11185 11208 11204
subst 11190 11197 11191 11205 11209
subst 11190 11191 11166 11196 11210
refl 11186
law 11212
subst 11189 11185 11166 11211 11213
* 17 272
= 10091 11215
spec 2448 17 2449
spec 11216 2436 11217
subst 11165 11186 11167 11214 11218
subst 11165 11167 11087 11184 11219
refl 11162
law 11221
subst 11164 11156 11087 11220 11222
+ 1 11159
= 11160 11224
spec 53 2418 2282
refl 11157
law 11227
subst 11225 10068 2418 11226 11228
subst 11161 11162 11150 11223 11229
* 851 252
+ 11158 10091
= 11231 11232
* 3197 8
* 3197 5
+ 11235 10004
= 11234 11236
all 11237
spec 74 2418 2282
spec 11238 51 11239
spec 11233 2436 11240
subst 11149 11157 11150 11230 11241
subst 11149 11150 11102 11155 11242
refl 11146
law 11244
subst 11148 11140 11102 11243 11245
+ 1 11143
= 11144 11247
= 11142 1
* 51 2436
+ 1066 11250
* 51 9765
+ 1066 11252
= 11253 1
+ 51 11250
+ 51 11252
= 11256 252
spec 56 2436 2282
refl 11255
law 11259
subst 11257 11250 2436 11258 11260
+ 1 11252
= 11253 11262
spec 56 51 2282
refl 11251
law 11265
subst 11263 1066 51 11264 11266
subst 11254 11255 11096 11261 11267
* 51 252
+ 1066 55
= 11269 11270
spec 10558 51 10559
spec 11271 2436 11272
subst 11249 11251 11096 11268 11273
refl 11141
law 11275
subst 11248 11139 11096 11274 11276
subst 11145 11146 11103 11246 11277
* 11098 1
+ 55 10091
= 11279 11280
spec 9316 2418 9317
spec 11281 11096 11282
subst 11101 11141 11103 11278 11283
subst 11101 11103 11090 11138 11284
* 11095 1490
* 11098 11080
= 11287 11279
= 11080 1
+ 2436 51
+ 1 9765
= 11115 11291
spec 15 2436 2282
spec 11292 51 11293
s 2436
+ 9765 51
= 1 11296
= 11296 1
+ 2436 0
s 11299
+ 9765 0
s 11301
= 11302 208
add0 2436
law 11304
refl 11300
law 11306
subst 11303 11299 2436 11305 11307
addS 2436 0
law 11309
subst 11298 11300 11295 11308 11310
refl 11290
law 11312
subst 11297 11290 11295 11311 11313
= 11080 208
refl 1490
law 11316
subst 11315 70 2436 11202 11317
subst 11289 11295 11290 11314 11318
subst 11289 11290 11096 11294 11319
refl 11286
law 11321
subst 11288 1490 11096 11320 11322
* 1 11080
= 11092 11324
= 11091 1
+ 2418 51
spec 11153 51 11154
s 2418
+ 851 51
= 1 11330
= 11330 1
+ 2418 0
s 11333
+ 851 0
s 11335
= 11336 208
add0 2418
law 11338
refl 11334
law 11340
subst 11337 11333 2418 11339 11341
addS 2418 0
law 11343
subst 11332 11334 11329 11342 11344
refl 11327
law 11346
subst 11331 11327 11329 11345 11347
= 11091 208
spec 11200 5 11201
refl 1495
law 11351
subst 11349 69 2418 11350 11352
subst 11326 11329 11327 11348 11353
subst 11326 11327 11095 11328 11354
refl 1496
law 11356
subst 11325 1495 11095 11355 11357
subst 11094 11286 11097 11323 11358
subst 11094 11097 11090 11285 11359
subst 11093 1496 11090 11360 11357
+ 11089 51
+ 9765 851
+ 11104 11363
+ 11364 51
= 11365 1
+ 51 11088
+ 11087 11367
+ 11104 252
+ 51 11113
= 11369 11370
* 17 9789
+ 11372 8
+ 11372 1
+ 5 11374
= 11373 11375
all 11376
spec 34 11087 2282
spec 11377 51 11378
spec 11371 11088 11379
+ 11088 51
+ 11087 11381
+ 11363 51
+ 11104 11383
= 11384 11113
= 11383 1
+ 2436 11095
+ 9765 252
= 11388 11130
spec 11122 51 11123
spec 11389 2418 11390
+ 2436 11327
+ 9765 11330
= 11393 11115
refl 11392
law 11395
subst 11394 11327 11095 11328 11396
+ 11363 1
+ 9765 11151
= 11398 11399
+ 846 5
+ 11401 1
= 11402 11118
all 11403
spec 23 2436 2282
spec 11404 2418 11405
spec 11400 51 11406
subst 11386 11392 11387 11397 11407
subst 11386 11387 11367 11391 11408
refl 11382
law 11410
subst 11385 11381 11367 11409 11411
+ 11364 1
+ 11104 11398
= 11413 11414
+ 11372 5
+ 11416 1
= 11417 11373
all 11418
spec 23 11087 2282
spec 11419 11088 11420
spec 11415 51 11421
subst 11366 11382 11368 11412 11422
subst 11366 11368 11090 11380 11423
s 11089
= 1 11365
+ 11089 0
s 11427
+ 11364 0
s 11429
= 11430 208
add0 11089
law 11432
refl 11428
law 11434
subst 11431 11427 11089 11433 11435
addS 11089 0
law 11437
subst 11366 11428 11425 11436 11438
refl 11362
law 11440
subst 11426 11362 11425 11439 11441
= 11084 208
= 11083 1
+ 2481 5
+ 1 11445
* 17 11446
* 5 851
+ 11448 17
+ 5 11449
* 127 11450
= 11451 1
* 17 11445
+ 70 11453
* 127 11449
+ 163 11455
= 11456 1
+ 2436 11453
+ 9765 11455
= 11459 11115
= 11455 1
* 17 2481
+ 11462 69
* 127 11448
+ 11464 646
= 11465 1
+ 11087 69
+ 11104 646
= 11468 11113
refl 11467
law 11470
subst 11469 69 2418 11350 11471
+ 1 646
= 11465 11473
= 11464 1
* 1 2423
* 5 10453
= 11477 59
= 10453 1
* 2418 17
spec 11216 17 11217
= 10459 2002
refl 2435
law 11483
subst 11482 69 2418 11350 11484
= 1 10459
* 127 70
= 804 11487
spec 10007 5 10008
spec 11488 17 11489
subst 11486 2435 2423 11490 11484
subst 11479 2435 11480 11485 11491
subst 11479 11480 11086 11481 11492
refl 11476
law 11494
subst 11478 2423 11086 11493 11495
* 2436 2418
spec 11194 2418 11195
* 70 2418
* 163 851
= 11500 9767
refl 11499
law 11502
subst 11501 70 2436 11202 11503
= 1 11500
spec 2447 2418 11207
subst 11505 11499 11462 11506 11503
subst 11475 11499 11497 11504 11507
subst 11475 11497 11476 11498 11508
subst 11475 11476 11087 11496 11509
refl 11463
law 11511
subst 11474 11462 11087 11510 11512
subst 11466 11467 11102 11472 11513
+ 11448 1
* 127 11515
+ 11464 272
= 11516 11517
spec 9977 2481 9978
spec 11518 5 11519
subst 11461 11463 11102 11514 11520
refl 11458
law 11522
subst 11460 11453 11102 11521 11523
+ 1 11455
= 11456 11525
refl 11454
law 11527
subst 11526 70 2436 11202 11528
subst 11457 11458 11108 11524 11529
spec 9977 1 9978
spec 9164 11445 11531
subst 11452 11454 11108 11530 11532
subst 11452 11108 11089 11125 11533
= 11083 272
= 11082 1
+ 11445 1
+ 11449 5
= 11538 1
+ 2481 13
+ 11448 8
+ 5 11515
= 11541 11542
* 17 3197
+ 11544 8
+ 11544 1
+ 5 11546
= 11545 11547
all 11548
spec 34 2481 2282
spec 11549 1 11550
spec 11543 5 11551
+ 2481 8
+ 11448 18
= 11554 11515
refl 11553
law 11556
subst 11555 8 13 9354 11557
+ 11449 1
+ 11448 25
= 11559 11560
+ 11544 5
+ 11562 1
= 11563 11545
all 11564
spec 23 2481 2282
spec 11565 5 11566
spec 11561 1 11567
subst 11539 11553 11540 11558 11568
subst 11539 11540 11446 11552 11569
= 11082 13
= 11081 1
* 5 11096
* 17 11099
= 11574 1
+ 5 2481
spec 8473 2481 8474
* 5 2436
+ 9148 11578
* 17 9765
+ 9151 11580
= 11581 1
+ 5 11578
+ 17 11580
= 11584 25
= 11580 1
* 64 17
spec 2430 17 2432
* 59 17
* 69 127
= 11590 2002
refl 11589
law 11592
subst 11591 59 64 2440 11593
= 1 11590
spec 84 17 2450
subst 11595 11589 11578 11596 11593
subst 11586 11589 11587 11594 11597
subst 11586 11587 2481 11588 11598
refl 11583
law 11600
subst 11585 11578 2481 11599 11601
+ 1 11580
= 11581 11603
refl 11579
law 11605
subst 11604 9148 5 4037 11606
subst 11582 11583 11576 11602 11607
spec 9180 2436 9181
subst 11575 11579 11576 11608 11609
subst 11575 11576 11445 11577 11610
= 11081 70
refl 1491
law 11613
subst 11612 1490 11096 11320 11614
subst 11572 11573 11445 11611 11615
refl 1492
law 11617
subst 11571 1491 11445 11616 11618
subst 11536 11537 11446 11570 11619
refl 1493
law 11621
subst 11535 1492 11446 11620 11622
subst 11444 11447 11089 11534 11623
refl 1494
law 11625
subst 11443 1493 11089 11624 11626
subst 11085 11425 11362 11442 11627
subst 11085 11362 11090 11424 11628
subst 11085 11090 1496 11361 11629
gen 11630
gen 11631
gen 11632
mp 1500 11079 11633
intro 11634
* 6081 5
* 6711 1
s 11637
= 11636 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
= 58 547
imp 11646 89
all 11647
spec 7521 208 2282
spec 408 1 2282
mp 408 11649 11650
= 128 142
imp 11652 89
all 11653
imp 11654 89
imp 1681 201
imp 764 11656
spec 10735 17 10736
spec 11657 127 11658
+ 208 5
= 11660 17
spec 430 5 2282
+ 6 17
= 11663 1
+ 51 13
+ 183 5
= 1 11666
= 11666 1
+ 4332 5
= 11669 1
+ 51 18
= 11671 252
refl 10589
law 11673
subst 11672 8 13 9354 11674
+ 4332 1
+ 51 25
= 11676 11677
spec 11134 5 11135
spec 11678 1 11679
subst 11670 10589 11665 11675 11680
= 11666 13
= 183 1
+ 5 51
spec 8473 51 8474
= 1 4362
= 4362 1
+ 5 0
s 11688
= 4370 208
add0 5
law 11691
refl 11689
law 11693
subst 11690 11688 5 11692 11694
addS 5 0
law 11696
subst 11687 11689 6 11695 11697
refl 11684
law 11699
subst 11686 11684 6 11698 11700
subst 11683 11684 9312 11685 11701
refl 7
law 11703
subst 11682 6 9312 11702 11704
subst 11668 11132 11665 11681 11705
subst 11667 7 11665 11706 11704
+ 252 5
spec 11134 1 11135
spec 11133 5 11709
= 11663 42
= 6 1
+ 1 51
spec 15 1 2282
spec 14 51 11714
= 1 11684
= 11684 1
+ 1 0
s 11718
= 11689 208
add0 1
law 11721
refl 11719
law 11723
subst 11720 11718 1 11722 11724
addS 1 0
law 11726
subst 11717 11719 208 11725 11727
refl 11713
law 11729
subst 11716 11713 208 11728 11730
subst 11712 11713 252 11715 11731
refl 11660
law 11733
subst 11711 208 252 11732 11734
subst 11664 11708 11665 11710 11735
subst 11664 11665 7 11707 11736
subst 11664 7 17 2282 11737
mp 11661 11662 11738
intro 11739
mp 432 11659 11740
mp 11655 11741 2282
mp 345 11651 11742
* 7675 5
s 11002
= 11744 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
* 6081 1
* 6080 6080
* 6080 11754
s 11755
= 11753 11756
imp 11757 89
all 11758
= 252 6080
imp 11760 89
all 11761
imp 11762 89
spec 1452 1468 2282
= 252 681
imp 11765 89
all 11766
imp 11767 89
imp 256 11768
imp 8669 11769
spec 1406 183 2282
spec 11770 547 11771
mp 8665 11772 8700
mp 7568 11773 2282
mp 11763 11764 11774
* 676 1735
s 11776
* 11777 5
s 10987
= 11778 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
* 674 17
* 674 7674
* 11787 11788
+ 11789 5
* 7675 11790
= 11791 11745
imp 11792 89
all 11793
imp 11794 89
* 410 6080
* 2766 11796
+ 11797 1
spec 11784 11798 2282
* 6081 11798
* 6711 11797
s 11801
= 11800 11802
spec 11793 11797 2282
= 11791 1
* 6081 11797
+ 11806 11753
* 7675 11789
+ 11808 11744
= 11809 1
+ 11806 11756
* 7674 7674
* 7674 11812
s 11813
+ 11808 11814
= 11815 1
* 1584 11797
s 11817
+ 11806 11818
* 6649 11789
s 11820
+ 11808 11821
= 11822 1
+ 6081 1584
* 11824 11797
s 11825
+ 7675 6649
* 11827 11789
s 11828
* 1 11789
s 11830
= 11829 11831
= 1 6740
= 6740 1
+ 410 183
* 11835 827
s 11836
+ 674 410
* 11838 1590
s 11839
= 11840 1
+ 6080 1584
s 11842
= 1 11827
+ 7675 1
+ 7674 1
s 11846
= 11845 11847
spec 11 6080 2282
spec 11848 1584 11849
refl 11824
law 11851
subst 11844 11824 11843 11850 11852
= 11840 208
* 11838 1
+ 684 415
= 11855 11856
+ 676 5
* 11858 1
+ 8276 59
= 11859 11860
all 11861
spec 80 410 2282
spec 11862 183 11863
spec 11857 827 11864
refl 11837
law 11866
subst 11854 11836 11842 11865 11867
subst 11841 11843 11824 11853 11868
s 4156
= 6740 11870
+ 410 17
s 11872
= 1 11838
addS 410 17
law 11875
refl 11835
law 11877
subst 11874 11835 11873 11876 11878
= 676 208
+ 674 127
= 1 11881
refl 11872
law 11883
subst 11882 11872 142 2282 11884
refl 674
law 11886
subst 11880 142 11872 11885 11887
subst 9323 11873 11835 11879 11888
refl 6711
law 11890
subst 11871 674 11835 11889 11891
subst 11834 11837 11824 11869 11892
subst 11833 6711 11824 11893 11891
refl 11826
law 11895
subst 11832 11824 6711 11894 11896
+ 11806 11817
s 11898
+ 11808 11820
s 11900
= 11901 208
= 1 11828
* 11827 1
* 7675 1
* 6649 1
+ 11905 11906
= 11904 11907
+ 11777 5
* 11909 1
* 11777 1
+ 11911 59
= 11910 11912
all 11913
spec 80 6081 2282
spec 11914 1584 11915
spec 11908 11797 11916
refl 11825
law 11918
subst 11903 11825 11898 11917 11919
refl 11899
law 11921
subst 11902 11898 11825 11920 11922
addS 11806 11817
law 11924
subst 11823 11899 11826 11923 11925
subst 11823 11826 11802 11897 11926
+ 11808 208
= 11815 11928
= 1 11820
= 11820 1
* 183 2766
* 827 11796
* 11932 11933
* 1590 11788
* 1 11935
= 11936 11813
* 410 11787
= 1 11938
= 11938 1
* 183 5
* 410 11941
* 410 17
* 674 11943
= 11944 684
refl 11942
law 11946
subst 11945 11941 827 2282 11947
+ 11448 9765
+ 2418 11949
+ 5 11950
= 1 11944
= 11944 1
+ 5 2418
* 4334 11954
* 4392 9770
= 11956 1
+ 11954 11949
+ 9770 1
+ 17 11151
= 11959 11960
spec 9054 2418 9055
spec 11961 11949 11962
* 51 11954
* 127 11954
+ 11964 11965
* 51 9770
* 142 9770
+ 11967 11968
= 11969 1
+ 11954 11965
+ 9770 11968
= 11972 11959
= 11968 1
+ 9765 11448
+ 1 846
= 11119 11976
spec 15 9765 2282
spec 11977 11448 11978
* 127 2418
+ 163 11980
* 142 851
+ 161 11982
= 11983 1
+ 9765 11980
+ 846 11982
= 11986 11119
= 11982 1
* 5 646
* 17 701
= 11990 70
refl 11989
law 11992
subst 11991 646 851 10160 11993
* 9765 17
* 846 1
* 17 583
= 11996 11997
spec 2448 127 2449
spec 11998 17 11999
* 163 17
* 161 127
= 12002 2002
refl 12001
law 12004
subst 12003 163 9765 10488 12005
= 1 12002
* 161 1
* 142 70
= 12008 12009
spec 4281 5 4282
spec 12010 17 12011
subst 12007 12001 11980 12012 12005
subst 11988 12001 11995 12006 12013
subst 11988 11995 11989 12000 12014
subst 11988 11989 11448 11994 12015
refl 11985
law 12017
subst 11987 11980 11448 12016 12018
+ 1 11982
= 11983 12020
refl 11981
law 12022
subst 12021 163 9765 10488 12023
subst 11984 11985 11975 12019 12024
* 142 25
+ 161 583
= 12026 12027
* 547 8
+ 548 550
= 12029 12030
all 12031
spec 74 127 2282
spec 12032 5 12033
spec 12028 2418 12034
subst 11974 11981 11975 12025 12035
subst 11974 11975 11949 11979 12036
refl 11971
law 12038
subst 11973 11965 11949 12037 12039
+ 1 11968
= 11969 12041
= 11967 1
* 51 2418
+ 1330 12044
+ 5169 10533
= 12046 1
+ 5 12044
+ 17 10533
= 12049 25
spec 56 2418 2282
refl 12048
law 12052
subst 12050 12044 2418 12051 12053
+ 1 10533
= 12046 12055
refl 12045
law 12057
subst 12056 1330 5 10547 12058
subst 12047 12048 11954 12054 12059
spec 10554 2418 10560
subst 12043 12045 11954 12060 12061
refl 11966
law 12063
subst 12042 11964 11954 12062 12064
subst 11970 11971 11958 12040 12065
spec 10654 11954 10655
subst 11957 11966 11958 12066 12067
subst 11957 11958 11951 11963 12068
* 4334 11941
* 4392 11943
= 12071 10652
= 11943 1
* 4332 5
* 4334 17
= 12075 1
+ 1330 69
+ 5169 646
= 12078 1
+ 5 69
+ 17 646
= 12081 25
refl 12080
law 12083
subst 12082 69 2418 11350 12084
= 12078 11473
refl 12077
law 12087
subst 12086 1330 5 10547 12088
subst 12079 12080 11954 12085 12089
= 10634 10637
spec 9316 17 9317
spec 12091 5 12092
subst 12076 12077 11954 12090 12093
= 11943 2436
refl 11941
law 12096
subst 12095 183 4332 4382 12097
subst 12073 12074 11954 12094 12098
refl 12070
law 12100
subst 12072 11941 11954 12099 12101
* 1 11943
= 11944 12103
subst 12104 410 4334 10134 11947
subst 11953 12070 11955 12102 12105
subst 11953 11955 11951 12069 12106
subst 11952 11942 11951 12107 11947
+ 5 9765
* 4332 12109
+ 17 846
* 4334 12111
= 12112 1
+ 2418 11448
+ 12109 12114
+ 851 11544
+ 12111 12116
= 12117 1
+ 9765 12114
+ 5 12119
+ 846 12116
+ 17 12121
= 12122 25
= 12121 1
+ 2418 11975
+ 846 11544
+ 851 12126
= 12127 11151
refl 12125
law 12129
subst 12128 11975 11949 11979 12130
+ 846 11151
+ 851 11119
= 12132 12133
+ 1842 8
+ 1842 1
+ 5 12136
= 12135 12137
all 12138
spec 34 9765 2282
spec 12139 2418 12140
spec 12134 11448 12141
subst 12124 12125 11950 12131 12142
refl 12120
law 12144
subst 12123 12119 11950 12143 12145
+ 12111 1
+ 17 11119
= 12147 12148
spec 9054 9765 9055
spec 12149 12114 12150
subst 12118 12120 11951 12146 12151
* 51 12109
* 17 12109
+ 12153 12154
* 51 12111
* 127 12111
+ 12156 12157
= 12158 1
+ 12109 12154
+ 12111 12157
= 12161 12147
= 12157 1
+ 69 11580
* 127 846
+ 646 12165
= 12166 1
+ 2418 11580
+ 851 12165
= 12169 11151
= 12165 1
* 2418 127
spec 11216 127 11217
* 646 142
= 12174 4267
refl 11590
law 12176
subst 12175 69 2418 11350 12177
= 1 12174
spec 11488 127 11489
subst 12179 11590 11580 12180 12177
subst 12171 11590 12172 12178 12181
subst 12171 12172 11448 12173 12182
refl 12168
law 12184
subst 12170 11580 11448 12183 12185
+ 1 12165
= 12166 12187
refl 12164
law 12189
subst 12188 69 2418 11350 12190
subst 12167 12168 12114 12186 12191
* 127 25
+ 646 272
= 12193 12194
spec 9977 5 9978
spec 12195 9765 12196
subst 12163 12164 12114 12192 12197
refl 12160
law 12199
subst 12162 12154 12114 12198 12200
+ 1 12157
= 12158 12202
= 12156 1
+ 1330 11252
* 51 846
+ 5169 12206
= 12207 1
+ 5 11252
+ 17 12206
= 12210 25
spec 56 9765 2282
refl 12209
law 12213
subst 12211 11252 9765 12212 12214
+ 1 12206
= 12207 12216
refl 12205
law 12218
subst 12217 1330 5 10547 12219
subst 12208 12209 12109 12215 12220
spec 10554 9765 10560
subst 12204 12205 12109 12221 12222
refl 12155
law 12224
subst 12203 12153 12109 12223 12225
subst 12159 12160 12115 12201 12226
spec 12091 12109 12092
subst 12113 12155 12115 12227 12228
subst 12113 12115 11951 12152 12229
* 4332 2766
* 4334 11787
= 12232 10634
= 11787 1
* 4334 5
* 4392 17
= 12236 1
+ 1330 163
+ 5169 161
= 12239 1
+ 5 163
+ 17 161
= 12242 25
refl 12241
law 12244
subst 12243 163 9765 10488 12245
+ 1 161
= 12239 12247
refl 12238
law 12249
subst 12248 1330 5 10547 12250
subst 12240 12241 12109 12246 12251
spec 10654 5 10655
subst 12237 12238 12109 12252 12253
= 11787 2436
refl 2766
law 12256
subst 12255 410 4334 10134 12257
subst 12234 12235 12109 12254 12258
refl 12231
law 12260
subst 12233 2766 12109 12259 12261
* 1 11787
= 11938 12263
refl 11932
law 12265
subst 12264 183 4332 4382 12266
subst 11940 12231 12110 12262 12267
subst 11940 12110 11951 12230 12268
subst 11940 11951 11942 12108 12269
subst 11940 11942 6080 11948 12270
subst 11939 11932 6080 12271 12266
* 7674 1
= 12273 11813
= 1 11935
= 11935 1
* 827 410
* 12277 6080
* 1590 674
* 12279 7674
* 1 7674
= 12280 12281
* 1590 1
= 12283 4156
spec 66 827 2282
spec 12284 410 12285
refl 12278
law 12287
subst 12282 12277 6080 12286 12288
= 1 12280
* 12279 1
* 1590 684
= 12291 12292
* 1735 5
* 12294 1
* 1735 59
= 12295 12296
all 12297
spec 86 827 2282
spec 12298 410 12299
spec 12293 6080 12300
subst 12290 12278 11933 12301 12288
subst 12276 12278 11754 12289 12302
refl 11933
law 12304
subst 12275 11933 11754 12303 12305
refl 11755
law 12307
subst 12274 11754 11933 12306 12308
subst 11937 6080 11932 12272 12309
* 11787 1
* 6649 12311
* 11938 12283
= 12312 12313
* 6695 59
* 1735 1
* 681 12316
= 12315 12317
all 12318
* 5083 59
* 1975 70
= 12320 12321
all 12322
all 12323
spec 1459 183 2282
spec 12324 827 12325
spec 12319 2766 12326
spec 12314 11796 12327
subst 11931 11934 11755 12310 12328
refl 11817
law 12330
subst 11930 11817 11755 12329 12331
refl 11811
law 12333
subst 11929 11755 11817 12332 12334
subst 11816 11819 11802 11927 12335
+ 11808 1
= 11809 12337
refl 11807
law 12339
subst 12338 11753 11756 2282 12340
subst 11810 11811 11802 12336 12341
+ 11789 1
* 7675 12343
+ 11808 11905
= 12344 12345
* 11777 8
+ 11778 11911
= 12347 12348
all 12349
spec 74 6081 2282
spec 12350 11797 12351
spec 12346 1 12352
subst 11805 11807 11802 12342 12353
mp 11803 11804 12354
intro 12355
mp 11795 11799 12356
intro 12357
mp 11786 2282 12358
intro 12359
gen 12360
mp 11759 11775 12361
intro 12362
dne 12363
mp 11752 2282 12364
intro 12365
gen 12366
mp 11648 11743 12367
intro 12368
dne 12369
mp 11645 2282 12370
intro 12371
gen 12372
mp 298 2282 12373
intro 12374
dne 12375
intro 12376
intro 12377
intro 12378
intro 12379
gen 12380
gen 12381
gen 12382
gen 12383
mp 1489 11635 12384
intro 12385
* 701 69
= 12387 1
* 127 83
* 127 69
* 142 12390
= 12391 1
* 127 2429
* 161 163
= 1 12394
spec 12010 70 12011
refl 1455
law 12397
subst 12395 1455 12393 12396 12398
= 12391 583
= 12390 1
* 17 163
= 1 12402
= 12402 1
= 12402 70
refl 2429
law 12406
subst 12405 70 2436 11202 12407
subst 12404 11578 2481 11599 12408
subst 12403 2429 2481 12409 12407
* 17 64
= 11980 1
= 11989 59
refl 2466
law 12414
subst 12413 69 2418 11350 12415
* 2436 5
spec 11194 5 11195
* 70 5
= 12001 2436
refl 12419
law 12421
subst 12420 70 2436 11202 12422
= 1 12001
spec 2447 5 11207
subst 12424 12419 12411 12425 12422
subst 12412 12419 12417 12423 12426
subst 12412 12417 2466 12418 12427
subst 12412 2466 2481 12416 12428
= 12390 272
refl 83
law 12431
subst 12430 59 64 2440 12432
subst 12401 12411 2481 12429 12433
subst 12401 2481 2429 12410 12434
refl 12389
law 12436
subst 12400 83 2429 12435 12437
subst 12392 12393 1455 12399 12438
spec 10468 59 10469
subst 12388 12389 1455 12439 12440
gen 12441
gen 12442
gen 12443
gen 12444
mp 1460 12386 12445
intro 12446
spec 403 1 2282
mp 256 12448 2282
* 183 1
* 17 1167
s 12451
= 12450 12452
imp 12453 89
all 12454
imp 12455 89
s 59
* 6 12457
= 12458 1447
spec 12454 12457 2282
s 64
* 208 12461
* 1 2397
s 12463
= 12462 12464
subst 472 5 208 2282 2566
* 6 5
s 12467
* 6326 12468
= 12469 1
+ 2397 12463
+ 2397 12471
+ 2397 12472
+ 1 12473
+ 1 12474
+ 1 12475
+ 51 12476
+ 51 12477
* 208 208
* 208 12479
s 12480
* 6 1076
s 12482
= 1 12483
= 12483 1
+ 12477 51
+ 992 1446
+ 992 12487
+ 992 12488
+ 5 12489
+ 5 12490
+ 5 12491
+ 51 12492
+ 12493 51
= 12494 1
+ 12476 51
+ 51 12496
+ 12492 51
+ 51 12498
= 12499 252
= 12498 1
+ 51 12475
+ 1 12502
spec 10590 12475 10592
+ 12475 51
+ 1 12505
+ 12491 51
+ 5 12507
= 12508 8
= 12507 1
+ 51 12474
+ 1 12511
spec 10590 12474 10592
+ 12474 51
+ 1 12514
+ 12490 51
+ 5 12516
= 12517 8
= 12516 1
+ 51 12473
+ 1 12520
spec 10590 12473 10592
+ 12473 51
+ 1 12523
+ 12489 51
+ 5 12525
= 12526 8
= 12525 1
+ 51 12472
+ 2397 12529
+ 992 252
+ 51 1082
= 12531 12532
+ 1167 8
+ 5 1168
= 12534 12535
all 12536
spec 34 2397 2282
spec 12537 51 12538
spec 12533 12472 12539
+ 12472 51
+ 2397 12541
+ 12488 51
+ 992 12543
= 12544 1082
= 12543 1
+ 51 12471
+ 2397 12547
spec 12533 12471 12539
+ 12471 51
+ 2397 12550
+ 12487 51
+ 992 12552
= 12553 1082
= 12552 1
+ 51 12463
+ 2397 12556
spec 12533 12463 12539
+ 12463 51
+ 2397 12559
+ 1446 51
+ 992 12561
= 12562 1082
+ 1446 1
+ 1 1446
= 12564 12565
spec 15 12463 2282
spec 12566 51 12567
refl 12560
law 12569
subst 12563 12559 12556 12568 12570
+ 12487 1
+ 992 12564
= 12572 12573
+ 1167 5
+ 12575 1
= 12576 12534
all 12577
spec 23 2397 2282
spec 12578 12463 12579
spec 12574 51 12580
subst 12555 12560 12557 12571 12581
subst 12555 12557 12547 12558 12582
refl 12551
law 12584
subst 12554 12550 12547 12583 12585
+ 12488 1
+ 992 12572
= 12587 12588
spec 12578 12471 12579
spec 12589 51 12590
subst 12546 12551 12548 12586 12591
subst 12546 12548 12529 12549 12592
refl 12542
law 12594
subst 12545 12541 12529 12593 12595
+ 12489 1
+ 992 12587
= 12597 12598
spec 12578 12472 12579
spec 12599 51 12600
subst 12528 12542 12530 12596 12601
subst 12528 12530 12520 12540 12602
refl 12524
law 12604
subst 12527 12523 12520 12603 12605
+ 12490 1
+ 5 12597
= 12607 12608
spec 22 12473 9097
spec 12609 51 12610
subst 12519 12524 12521 12606 12611
subst 12519 12521 12511 12522 12612
refl 12515
law 12614
subst 12518 12514 12511 12613 12615
+ 12491 1
+ 5 12607
= 12617 12618
spec 22 12474 9097
spec 12619 51 12620
subst 12510 12515 12512 12616 12621
subst 12510 12512 12502 12513 12622
refl 12506
law 12624
subst 12509 12505 12502 12623 12625
+ 12492 1
+ 5 12617
= 12627 12628
spec 22 12475 9097
spec 12629 51 12630
subst 12501 12506 12503 12626 12631
subst 12501 12503 12477 12504 12632
refl 12497
law 12634
subst 12500 12496 12477 12633 12635
+ 12493 1
+ 51 12627
= 12637 12638
spec 11134 12476 11135
spec 12639 51 12640
subst 12495 12497 12478 12636 12641
s 12477
= 1 12494
+ 12477 0
s 12645
+ 12493 0
s 12647
= 12648 208
add0 12477
law 12650
refl 12646
law 12652
subst 12649 12645 12477 12651 12653
addS 12477 0
law 12655
subst 12495 12646 12643 12654 12656
refl 12486
law 12658
subst 12644 12486 12643 12657 12659
= 12483 208
= 12482 1
+ 1 2397
+ 1 12663
+ 51 12664
* 252 12665
+ 5 992
+ 5 12667
+ 51 12668
* 9312 12669
= 12670 1
+ 1 12472
+ 12665 12672
+ 5 12488
+ 12669 12674
= 12675 1
+ 12664 12672
+ 51 12677
+ 12668 12674
+ 51 12679
= 12680 252
= 12679 1
+ 12663 12672
+ 1 12683
+ 12667 12674
+ 5 12685
= 12686 8
= 12685 1
+ 2397 12672
+ 1 12689
+ 992 12674
+ 5 12691
= 12692 8
+ 992 8
+ 5 1082
= 12694 12695
spec 12537 1 12538
spec 12696 12472 12697
refl 12690
law 12699
subst 12693 12689 12474 12698 12700
+ 12667 1
= 12702 12695
spec 22 2397 9097
spec 12703 12672 12704
subst 12688 12690 12475 12701 12705
refl 12684
law 12707
subst 12687 12683 12475 12706 12708
+ 12668 1
+ 5 12702
= 12710 12711
spec 22 12663 9097
spec 12712 12672 12713
subst 12682 12684 12476 12709 12714
refl 12678
law 12716
subst 12681 12677 12476 12715 12717
+ 12669 1
+ 51 12710
= 12719 12720
spec 11134 12664 11135
spec 12721 12672 12722
subst 12676 12678 12477 12718 12723
* 51 12665
* 1 12665
+ 12725 12726
* 51 12669
* 5 12669
+ 12728 12729
= 12730 1
+ 12665 12726
+ 12669 12729
= 12733 12719
= 12729 1
* 1 12664
+ 52 12736
* 5 12668
+ 9148 12738
= 12739 1
+ 1 12736
+ 5 12738
= 12742 8
= 12738 1
* 1 12663
+ 2397 12745
* 5 12667
+ 992 12747
= 12748 1082
* 5 8
+ 992 59
= 12750 12751
spec 73 1 9201
spec 12752 2397 12753
refl 12746
law 12755
subst 12749 12745 12471 12754 12756
spec 12752 12663 12753
subst 12744 12746 12472 12757 12758
refl 12741
law 12760
subst 12743 12736 12472 12759 12761
+ 1 12738
= 12739 12763
refl 12737
law 12765
subst 12764 52 1 9209 12766
subst 12740 12741 12672 12762 12767
spec 9216 12664 9217
subst 12735 12737 12672 12768 12769
refl 12732
law 12771
subst 12734 12726 12672 12770 12772
+ 1 12729
= 12730 12774
= 12728 1
* 51 12664
+ 1066 12777
* 51 12668
+ 1066 12779
= 12780 1
+ 51 12777
+ 51 12779
= 12783 252
= 12779 1
* 51 12663
+ 55 12786
* 51 12667
+ 1330 12788
= 12789 1
+ 1 12786
+ 5 12788
= 12792 8
= 12788 1
* 51 2397
+ 55 12795
* 51 992
+ 1330 12797
= 12798 1
+ 1 12795
+ 5 12797
= 12801 8
spec 56 2397 2282
refl 12800
law 12804
subst 12802 12795 2397 12803 12805
+ 1 12797
= 12798 12807
refl 12796
law 12809
subst 12808 55 1 3196 12810
subst 12799 12800 12663 12806 12811
spec 10558 1 10559
spec 10557 2397 12813
subst 12794 12796 12663 12812 12814
refl 12791
law 12816
subst 12793 12786 12663 12815 12817
+ 1 12788
= 12789 12819
refl 12787
law 12821
subst 12820 55 1 3196 12822
subst 12790 12791 12664 12818 12823
spec 10557 12663 12813
subst 12785 12787 12664 12824 12825
refl 12782
law 12827
subst 12784 12777 12664 12826 12828
+ 1 12779
= 12780 12830
refl 12778
law 12832
subst 12831 1066 51 11264 12833
subst 12781 12782 12665 12829 12834
spec 11271 12664 11272
subst 12776 12778 12665 12835 12836
refl 12727
law 12838
subst 12775 12725 12665 12837 12839
subst 12731 12732 12673 12773 12840
spec 9316 1 9317
spec 9315 12665 12842
subst 12671 12727 12673 12841 12843
subst 12671 12673 12477 12724 12844
* 252 12479
* 9312 1076
= 12847 9313
= 1076 1
* 252 252
* 9312 9312
= 12851 1
+ 252 12663
spec 11133 12663 11709
* 1 252
+ 11269 12855
* 51 9312
* 5 9312
+ 12857 12858
= 12859 1
+ 252 12855
+ 9312 12858
= 12862 11132
= 12858 1
+ 52 2397
+ 9148 992
+ 1 992
= 12866 12867
refl 12865
law 12869
subst 12868 52 1 9209 12870
spec 9216 1 9217
subst 12864 12865 12663 12871 12872
refl 12861
law 12874
subst 12863 12855 12663 12873 12875
+ 1 12858
= 12859 12877
= 12857 1
+ 1066 1330
= 12880 1
+ 51 55
+ 51 1330
= 12883 252
refl 12882
law 12885
subst 12884 55 1 3196 12886
+ 1 1330
= 12880 12888
refl 11270
law 12890
subst 12889 1066 51 11264 12891
subst 12881 12882 252 12887 12892
spec 11271 1 11272
subst 12879 11270 252 12893 12894
refl 12856
law 12896
subst 12878 11269 252 12895 12897
subst 12860 12861 12853 12876 12898
spec 9315 252 12842
subst 12852 12856 12853 12899 12900
subst 12852 12853 12665 12854 12901
* 252 208
* 9312 6
= 12904 9313
refl 12903
law 12906
subst 12905 208 252 11732 12907
* 1 6
= 1076 12909
refl 12479
law 12911
subst 12910 208 252 11732 12912
subst 12849 12903 12850 12908 12913
subst 12849 12850 12665 12902 12914
refl 12846
law 12916
subst 12848 12479 12665 12915 12917
* 1 1076
= 12482 12919
refl 12480
law 12921
subst 12920 208 252 11732 12922
subst 12662 12846 12666 12918 12923
subst 12662 12666 12477 12845 12924
refl 12481
law 12926
subst 12661 12480 12477 12925 12927
subst 12485 12643 12486 12660 12928
subst 12485 12486 12478 12642 12929
subst 12484 12481 12478 12930 12927
+ 51 252
+ 51 12663
* 12932 12933
+ 51 9312
+ 51 12667
* 12935 12936
= 12937 1
+ 1 12672
+ 51 12939
+ 12933 12940
+ 5 12674
+ 51 12942
+ 12936 12943
= 12944 1
+ 12663 12940
+ 51 12946
+ 12667 12943
+ 51 12948
= 12949 252
= 12948 1
+ 2397 12940
+ 1 12952
+ 992 12943
+ 5 12954
= 12955 8
= 12954 1
+ 2397 12939
+ 51 12958
+ 992 12942
+ 51 12960
= 12961 252
= 12960 1
spec 12696 12672 12697
subst 12963 12690 12475 12701 12964
refl 12959
law 12966
subst 12962 12958 12475 12965 12967
spec 12533 12939 12539
subst 12957 12959 12502 12968 12969
refl 12953
law 12971
subst 12956 12952 12502 12970 12972
spec 12703 12940 12704
subst 12951 12953 12503 12973 12974
subst 12951 12503 12477 12504 12975
refl 12947
law 12977
subst 12950 12946 12477 12976 12978
+ 12936 1
+ 51 12702
= 12980 12981
spec 11134 12663 11135
spec 12982 12940 12983
subst 12945 12947 12478 12979 12984
* 51 12933
* 252 12933
+ 12986 12987
* 51 12936
* 9312 12936
+ 12989 12990
= 12991 1
+ 12933 12987
+ 12936 12990
= 12994 12980
= 12990 1
+ 1 12471
+ 12933 12997
+ 5 12487
+ 12936 12999
= 13000 1
+ 12663 12997
+ 51 13002
+ 12667 12999
+ 51 13004
= 13005 252
= 13004 1
+ 2397 12997
+ 1 13008
+ 992 12999
+ 5 13010
= 13011 8
spec 12696 12471 12697
refl 13009
law 13014
subst 13012 13008 12672 13013 13015
spec 12703 12997 12704
subst 13007 13009 12939 13016 13017
refl 13003
law 13019
subst 13006 13002 12939 13018 13020
spec 12982 12997 12983
subst 13001 13003 12940 13021 13022
* 1 12933
+ 12986 13024
* 5 12936
+ 12989 13026
= 13027 1
+ 12933 13024
+ 12936 13026
= 13030 12980
= 13026 1
+ 52 12745
+ 9148 12747
= 13034 1
+ 1 12745
+ 5 12747
= 13037 8
refl 13036
law 13039
subst 13038 12745 12471 12754 13040
+ 1 12747
= 13034 13042
refl 13033
law 13044
subst 13043 52 1 9209 13045
subst 13035 13036 12997 13041 13046
spec 9216 12663 9217
subst 13032 13033 12997 13047 13048
refl 13029
law 13050
subst 13031 13024 12997 13049 13051
+ 1 13026
= 13027 13053
= 12989 1
+ 1066 12786
+ 1066 12788
= 13057 1
+ 51 12786
+ 51 12788
= 13060 252
refl 13059
law 13062
subst 13061 12786 12663 12815 13063
= 13057 12819
refl 13056
law 13066
subst 13065 1066 51 11264 13067
subst 13058 13059 12933 13064 13068
spec 11271 12663 11272
subst 13055 13056 12933 13069 13070
refl 13025
law 13072
subst 13054 12986 12933 13071 13073
subst 13028 13029 12998 13052 13074
spec 9315 12933 12842
subst 12996 13025 12998 13075 13076
subst 12996 12998 12940 13023 13077
refl 12993
law 13079
subst 12995 12987 12940 13078 13080
+ 1 12990
= 12991 13082
refl 12988
law 13084
subst 13083 12986 12933 13071 13085
subst 12992 12993 12941 13081 13086
* 12935 1
+ 55 9313
= 13088 13089
spec 9316 252 9317
spec 13090 12933 13091
subst 12938 12988 12941 13087 13092
subst 12938 12941 12478 12985 13093
* 208 1
s 13095
* 12932 13096
* 12935 12468
= 13098 13088
= 12468 1
+ 12663 51
+ 12667 51
= 13102 1
+ 51 2397
+ 1 13104
spec 10590 2397 10592
+ 2397 51
+ 1 13107
+ 992 51
+ 5 13109
= 13110 8
= 1082 12867
spec 15 2397 2282
spec 13112 51 13113
refl 13108
law 13115
subst 13111 13107 13104 13114 13116
spec 12703 51 12704
subst 13103 13108 13105 13117 13118
subst 13103 13105 12933 13106 13119
s 12663
= 1 13102
+ 12663 0
s 13123
+ 12667 0
s 13125
= 13126 208
add0 12663
law 13128
refl 13124
law 13130
subst 13127 13123 12663 13129 13131
addS 12663 0
law 13133
subst 13103 13124 13121 13132 13134
refl 13101
law 13136
subst 13122 13101 13121 13135 13137
= 12468 208
= 12467 1
* 252 1
* 9312 5
= 13142 1
+ 55 2397
+ 1330 992
= 13145 12867
refl 13144
law 13147
subst 13146 55 1 3196 13148
spec 9315 1 12842
subst 13143 13144 12663 13149 13150
= 12467 64
refl 13095
law 13153
subst 13152 208 252 11732 13154
subst 13140 13141 12663 13151 13155
refl 13096
law 13157
subst 13139 13095 12663 13156 13158
subst 13100 13121 13101 13138 13159
subst 13100 13101 12933 13120 13160
refl 13097
law 13162
subst 13099 13096 12933 13161 13163
* 1 12468
= 12469 13165
s 208
= 6326 1
+ 252 51
+ 9312 51
= 13170 1
+ 51 11713
+ 51 11684
= 13173 252
refl 13172
law 13175
subst 13174 11713 252 11715 13176
spec 11133 51 11709
subst 13171 13172 12932 13177 13178
s 252
= 1 13170
+ 252 0
s 13182
+ 9312 0
s 13184
= 13185 208
add0 252
law 13187
refl 13183
law 13189
subst 13186 13182 252 13188 13190
addS 252 0
law 13192
subst 13171 13183 13180 13191 13193
refl 13169
law 13195
subst 13181 13169 13180 13194 13196
= 6326 208
refl 13167
law 13199
subst 13198 208 252 11732 13200
subst 13168 13180 13169 13197 13201
subst 13168 13169 12932 13179 13202
* 13167 13096
refl 13204
law 13205
subst 13166 13167 12932 13203 13206
subst 12470 13097 12934 13164 13207
subst 12470 12934 12478 13094 13208
subst 12470 12478 12481 12931 13209
subst 12465 208 5 12466 13210
mp 12459 12460 13211
intro 13212
mp 12456 2282 13213
intro 13214
gen 13215
mp 211 12449 13216
intro 13217
dne 13218
intro 13219
gen 13220
mp 1453 12447 13221
intro 13222
imp 1434 89
all 13224
= 8068 17
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 1662 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
* 208 5
spec 427 13236 2282
spec 13235 17 13237
imp 1670 89
all 13239
imp 13240 89
spec 13239 1 2282
imp 8075 1670
* 1469 1
+ 13244 5
= 13245 827
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 5797 13250
imp 13251 89
imp 13252 5806
all 13253
= 1427 1590
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 1354 13259
imp 13260 89
= 1590 1356
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 1354 13266
imp 13267 89
imp 13261 13268
all 13269
all 13270
spec 1438 127 2282
spec 13271 17 13272
spec 13254 5 13273
spec 13243 1 13274
mp 1434 13275 2282
mp 1363 13242 13276
intro 13277
mp 13241 2282 13278
intro 13279
gen 13280
mp 13225 13238 13281
intro 13282
dne 13283
gen 13284
gen 13285
gen 13286
mp 1445 13223 13287
intro 13288
mp 1433 2282 8214
intro 13290
dne 13291
mp 1354 2282 13292
mp 1431 2282 2282
intro 13294
intro 13295
mp 1433 2282 13296
intro 13297
dne 13298
spec 1544 1 2282
= 547 1
= 1 8227
subst 13302 1427 142 2282 8238
subst 13301 1427 1356 8239 13303
mp 1357 13300 13304
intro 13305
mp 1546 2282 13306
intro 13307
gen 13308
mp 1430 13299 13309
intro 13310
dne 13311
mp 1360 13293 13312
intro 13313
intro 13314
gen 13315
gen 13316
gen 13317
gen 13318
mp 1439 13289 13319
intro 13320
= 8 410
imp 13322 89
all 13323
imp 13324 89
imp 13325 295
imp 256 13326
all 13327
imp 13328 1415
imp 13329 89
imp 13330 89
imp 256 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 1423 13336
all 13337
imp 390 295
imp 256 13339
all 13340
imp 13341 215
imp 13342 89
imp 13343 89
imp 256 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
ind 1423
= 59 183
imp 13351 89
all 13352
imp 13353 89
imp 390 13354
imp 256 13355
all 13356
imp 117 89
imp 13357 13358
imp 13359 89
imp 13360 89
imp 408 13361
imp 13362 89
spec 13347 208 2282
mp 408 2282 11650
= 252 0
imp 13366 89
all 13367
imp 13368 89
spec 196 0 2282
spec 2557 1 2558
spec 2556 0 13371
mp 256 13372 2282
mp 390 13373 2282
mp 13369 13370 13374
intro 13375
dne 13376
intro 13377
intro 13378
gen 13379
mp 13357 2282 13380
mp 117 13381 8050
intro 13382
mp 13360 13365 13383
intro 13384
mp 13363 13364 13385
intro 13386
mp 13349 13350 13387
= 8 674
imp 13389 89
all 13390
imp 13391 89
imp 13392 295
imp 256 13393
all 13394
imp 1681 89
imp 13395 13396
imp 13397 89
imp 13398 89
imp 256 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
* 5 183
= 252 13405
imp 13406 89
all 13407
imp 13408 89
* 17 410
= 59 13410
imp 13411 89
all 13412
imp 13413 89
imp 13325 13414
imp 256 13415
all 13416
= 128 13405
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 13417 13422
imp 13423 89
imp 13424 89
imp 13409 13425
imp 13426 89
spec 13402 12909 2282
= 252 183
imp 13429 89
all 13430
imp 13431 89
spec 1406 1 2282
spec 1405 6 13433
mp 256 13434 2282
spec 408 5 2282
mp 13432 13435 13436
mp 13409 2282 13437
= 1 183
imp 13439 89
= 70 127
imp 13441 89
all 13442
imp 13443 89
= 70 163
imp 13445 89
all 13446
imp 13447 89
imp 13444 13448
spec 896 1 2282
spec 895 5 13450
spec 13449 183 13451
imp 1464 303
imp 256 13453
spec 13454 1 2282
mp 256 13455 2282
spec 322 17 10968
spec 224 183 10966
mp 13325 13458 2282
mp 13440 13459 2282
mp 414 13457 13460
mp 1411 13456 13461
mp 295 13452 13462
mp 13414 2282 13463
intro 13464
= 64 13405
spec 13412 5 2282
= 2436 13410
subst 310 1 183 2282 2340
* 1 410
= 415 13470
spec 66 183 2282
spec 13471 5 13472
subst 13468 183 1 13469 13473
mp 13466 13467 13474
intro 13475
mp 13414 2282 13476
intro 13477
mp 13440 13465 13478
intro 13479
dne 13480
intro 13481
intro 13482
gen 13483
mp 13417 2282 13484
= 8 13405
imp 13486 89
all 13487
imp 13488 89
spec 7186 1 7187
spec 8610 12909 13490
mp 136 13491 2282
spec 262 1 2282
spec 261 6 13493
mp 13432 13494 13436
mp 13489 13492 13495
mp 13421 13485 13496
intro 13497
mp 13424 13438 13498
intro 13499
mp 13427 13428 13500
intro 13501
intro 13502
mp 136 2282 2282
intro 13504
intro 13505
mp 1416 2282 13506
intro 13507
dne 13508
mp 136 13503 13509
intro 13510
mp 1414 2282 2282
intro 13512
intro 13513
mp 1416 2282 13514
intro 13515
dne 13516
mp 1414 13511 13517
intro 13518
mp 1417 2282 2282
intro 13520
intro 13521
mp 1419 2282 13522
intro 13523
dne 13524
mp 1417 13519 13525
intro 13526
mp 1419 2282 7354
intro 13528
dne 13529
mp 256 13527 13530
intro 13531
mp 1420 13532 2282
mp 13404 2282 13533
intro 13534
gen 13535
mp 1422 2282 13536
intro 13537
dne 13538
intro 13539
gen 13540
mp 13338 13388 13541
gen 13542
mp 1425 13321 13543
intro 13544
+ 1066 1
= 13546 69
imp 13547 89
all 13548
imp 13549 89
= 13546 5
imp 13551 89
all 13552
imp 13553 89
imp 13554 256
imp 1070 13555
spec 2557 1066 2558
spec 13556 59 13557
= 51 1066
imp 2333 256
spec 125 51 2282
spec 13560 1066 13561
= 1 1066
refl 1066
law 13564
subst 13563 1066 51 11264 13565
mp 13559 13562 13566
mp 1070 13558 13567
= 13546 163
imp 13569 89
all 13570
imp 13571 89
imp 256 13572
imp 453 13573
= 8680 581
imp 13575 89
all 13576
imp 13577 89
imp 123 13578
imp 760 13579
all 13580
spec 8695 5 8696
spec 13581 51 13582
spec 13574 1 13583
mp 477 13584 2282
mp 256 13585 2282
mp 13550 13568 13586
intro 13587
intro 13588
gen 13589
gen 13590
mp 1407 13545 13591
intro 13592
= 51 1337
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 1335 13598
imp 13599 89
= 51 1356
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
imp 1354 13605
imp 13606 89
s 4260
+ 13608 1
= 13609 1369
imp 13610 89
all 13611
imp 13612 89
+ 1374 4260
= 51 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13613 13619
imp 13620 89
imp 13607 13621
imp 1348 13622
all 13623
all 13624
imp 13600 89
imp 13625 13626
imp 13627 89
imp 13628 89
imp 13600 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
spec 1396 51 2282
s 1066
= 287 13636
imp 13637 89
all 13638
imp 13639 89
* 1 13636
+ 13641 51
= 51 13642
imp 13643 89
all 13644
imp 13645 89
imp 13646 89
imp 13640 13647
imp 13648 89
* 183 51
s 13650
= 7 13651
imp 13652 89
all 13653
imp 13654 89
* 1 13651
+ 13656 5
= 51 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13655 13662
imp 13663 89
s 9765
+ 13665 1
* 1367 51
s 13667
= 13666 13668
imp 13669 89
all 13670
imp 13671 89
* 1 13668
+ 13673 9765
= 51 13674
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 13672 13679
imp 13680 89
imp 13664 13681
imp 1348 13682
all 13683
all 13684
imp 13649 89
imp 13685 13686
imp 13687 89
imp 13688 89
imp 13649 13689
imp 13690 89
spec 13632 51 2282
+ 286 0
= 13693 13636
spec 13638 0 2282
= 13693 1
+ 51 51
= 1 13636
= 13636 1
= 1 13697
= 13697 1
+ 51 0
s 13702
= 13703 208
add0 51
law 13705
refl 13703
law 13707
subst 13704 13702 51 13706 13708
addS 51 0
law 13710
subst 13701 13703 286 13709 13711
refl 13697
law 13713
subst 13700 13697 286 13712 13714
= 13636 208
refl 13636
law 13717
subst 13716 1066 51 11264 13718
subst 13699 286 13697 13715 13719
subst 13698 13636 13697 13720 13718
+ 13697 0
add0 13697
law 13723
= 13693 11718
refl 13693
law 13726
subst 13725 286 13697 13715 13727
subst 13696 13722 13697 13724 13728
subst 13696 13697 13636 13721 13729
mp 13694 13695 13730
intro 13731
mp 13640 2282 13732
* 0 13636
+ 13734 51
= 51 13735
spec 13644 0 2282
= 1 13735
= 13735 1
+ 0 51
spec 3 51 2282
= 13735 11713
= 13734 1
* 0 13697
spec 49 13697 2282
= 13734 48
refl 13734
law 13747
subst 13746 13636 13697 13720 13748
subst 13743 13744 0 13745 13749
refl 13735
law 13751
subst 13742 13734 0 13750 13752
subst 13739 13740 51 13741 13753
subst 13738 13735 51 13754 13752
mp 13736 13737 13755
intro 13756
mp 13646 13733 13757
intro 13758
mp 13649 2282 13759
mp 13685 2282 7449
mp 13649 13761 13759
intro 13762
mp 13688 13760 13763
intro 13764
mp 13691 13692 13765
intro 13766
mp 13634 13635 13767
intro 13768
gen 13769
mp 1399 13593 13770
intro 13771
mp 309 2332 2282
= 993 701
imp 13774 89
all 13775
imp 13776 89
* 547 142
= 993 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 316 13783
spec 13784 1 2282
mp 316 13785 2282
= 70 142
imp 13787 89
all 13788
imp 13789 89
imp 280 267
imp 13444 13791
spec 284 1 2282
spec 283 5 13793
spec 13792 127 13794
mp 295 13795 2282
mp 13790 13796 2282
= 2356 13778
imp 13798 89
all 13799
imp 13800 89
= 583 5
imp 13802 89
all 13803
imp 13804 89
imp 13805 280
imp 826 13806
= 583 17
imp 13808 89
all 13809
imp 13810 89
imp 267 13805
imp 13811 13812
all 13813
spec 284 5 2282
spec 13814 17 13815
spec 13807 127 13816
mp 13444 13817 2282
mp 826 13818 2282
* 827 547
= 2362 13820
imp 13821 89
all 13822
imp 13823 89
* 1167 59
= 13825 13778
spec 13822 59 2282
* 2361 69
= 13828 4080
= 1 646
refl 69
law 13831
subst 13830 69 547 2282 13832
subst 7987 547 69 13833 7989
= 13828 804
= 1 163
refl 70
law 13837
subst 13836 70 142 2282 13838
subst 8229 142 70 13839 8231
= 13828 1
* 69 70
* 646 163
= 1 13843
= 13843 1
* 2418 70
* 851 163
= 13847 10091
refl 13846
law 13849
subst 13848 70 2436 11202 13850
= 13843 10485
refl 13842
law 13853
subst 13852 69 2418 11350 13854
subst 13845 13846 11156 13851 13855
subst 13845 11156 11087 11220 13856
subst 13844 13842 11087 13857 13854
* 1167 64
* 2361 2418
= 13860 1
* 17 12411
* 127 11980
= 13863 272
refl 13862
law 13865
subst 13864 12411 2481 12429 13866
* 127 272
= 2362 13868
spec 10007 17 10008
spec 13869 64 13870
subst 13861 13862 11462 13867 13871
subst 13861 11462 11087 11510 13872
= 13828 2362
refl 13825
law 13875
subst 13874 59 64 2440 13876
subst 13841 13859 11087 13873 13877
subst 13841 11087 13842 13858 13878
subst 13835 70 142 13840 13879
subst 13829 69 547 13834 13880
mp 13826 13827 13881
intro 13882
mp 13824 2282 13883
intro 13884
gen 13885
mp 13789 13819 13886
intro 13887
dne 13888
mp 13801 2282 13889
intro 13890
gen 13891
mp 497 13797 13892
intro 13893
dne 13894
mp 13777 13786 13895
intro 13896
mp 295 13897 2583
intro 13898
mp 316 13899 2590
intro 13900
mp 1226 13901 2282
mp 89 2282 13902
intro 13903
gen 13904
mp 1228 13773 13905
intro 13906
dne 13907
intro 13908
dne 13909
intro 13910
intro 13911
gen 13912
mp 869 2282 13913
imp 13777 89
imp 316 13915
spec 13916 1 2282
mp 316 13917 2282
= 272 646
imp 13919 89
all 13920
imp 13921 89
= 2356 5
imp 13923 89
all 13924
imp 13925 89
imp 13805 13926
imp 2360 13927
= 2362 17
imp 13929 89
all 13930
imp 13931 89
imp 267 2384
imp 13932 13933
all 13934
spec 284 2397 2282
spec 13935 17 13936
spec 13928 69 13937
mp 1021 13938 2282
= 69 69
spec 13920 5 2282
mp 13940 13941 13832
intro 13942
mp 13922 13939 13943
mp 1313 13918 13944
intro 13945
intro 13946
gen 13947
mp 1024 2282 13948
= 70 646
imp 13950 89
all 13951
imp 13952 89
= 2356 127
imp 13954 89
all 13955
imp 13956 89
imp 280 13926
imp 13957 13958
spec 13935 5 13936
spec 13959 69 13960
mp 1001 13961 2282
= 2418 69
spec 13951 17 2282
subst 13830 69 2418 11350 13832
mp 13963 13964 13965
intro 13966
mp 13953 13962 13967
mp 1313 13918 13968
intro 13969
intro 13970
gen 13971
mp 1293 13949 13972
intro 13973
mp 1319 13914 13974
intro 13975
intro 13976
mp 1323 2282 13977
imp 13790 89
= 70 581
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
imp 963 13984
imp 13979 13985
imp 962 13986
spec 1302 1 2282
spec 1301 17 13988
spec 13987 5 13989
mp 316 13990 2282
mp 304 13991 2282
mp 336 13992 2282
= 59 992
imp 13994 89
all 13995
imp 13996 89
= 70 1167
imp 13998 89
all 13999
imp 14000 89
imp 13926 267
imp 14001 14002
spec 283 2397 13793
spec 14003 69 14004
= 2397 2397
spec 13995 1 2282
refl 2397
law 14008
mp 14006 14007 14009
intro 14010
mp 13997 14005 14011
mp 1313 14012 2282
mp 904 13993 14013
mp 89 2282 14014
intro 14015
= 993 851
imp 14017 89
all 14018
imp 14019 89
imp 14020 1001
imp 1001 14020
imp 14022 89
imp 14021 14023
= 59 1167
imp 14025 89
all 14026
imp 14027 89
imp 14028 921
all 14029
imp 621 308
imp 295 14031
all 14032
= 59 3197
imp 14034 89
all 14035
imp 14036 89
imp 14037 303
imp 303 14037
imp 14039 89
imp 14038 14040
imp 14041 89
imp 14033 14042
= 59 161
imp 14044 89
all 14045
imp 14046 89
imp 14047 498
imp 498 14047
imp 14049 89
imp 14048 14050
imp 14051 89
imp 900 14052
all 14053
spec 912 5 2282
spec 14054 17 14055
spec 14043 2397 14056
imp 923 89
imp 923 14058
imp 14059 89
imp 14030 14060
imp 14060 14030
imp 14062 89
imp 14061 14063
= 59 2361
imp 14065 89
all 14066
imp 14067 89
imp 14068 867
all 14069
imp 869 942
imp 14071 89
imp 14070 14072
imp 14072 14070
imp 14074 89
imp 14073 14075
imp 14076 89
spec 951 1 2282
spec 950 1 14078
spec 14077 17 14079
mp 14062 2282 2282
intro 14081
intro 14082
mp 14064 14080 14083
intro 14084
dne 14085
imp 923 304
imp 304 923
imp 14088 89
imp 14087 14089
spec 970 1 2282
spec 969 17 14091
mp 316 14092 2282
mp 14088 2282 2282
intro 14094
intro 14095
mp 14090 14093 14096
intro 14097
dne 14098
mp 291 2282 2282
intro 14100
intro 14101
mp 315 2282 14102
intro 14103
dne 14104
mp 291 2337 14105
mp 2333 14106 2341
intro 14107
imp 621 921
all 14109
imp 14110 1304
imp 831 898
all 14112
imp 621 867
imp 14113 14114
all 14115
spec 1308 17 2282
spec 14116 5 14117
spec 14111 1 14118
mp 1305 14119 2282
mp 303 14120 2282
mp 295 14121 2282
mp 308 14108 14122
intro 14123
mp 304 14099 14124
mp 923 2282 14125
mp 923 14126 14125
intro 14127
mp 14060 14086 14128
mp 14030 14057 14129
mp 14021 2282 2282
intro 14131
intro 14132
mp 14024 14130 14133
intro 14134
dne 14135
subst 13926 69 2418 11350 2282
mp 14020 14136 14137
mp 1001 3123 14138
mp 89 2282 14139
intro 14140
mp 336 14016 14141
intro 14142
dne 14143
mp 89 2282 14144
intro 14145
spec 2215 1 2282
mp 316 14147 2282
imp 1313 1021
imp 1021 1313
imp 14150 89
imp 14149 14151
imp 14028 898
all 14153
imp 939 498
imp 498 939
imp 14156 89
imp 14155 14157
imp 14158 89
imp 923 14159
* 547 17
= 59 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 621
imp 621 14165
imp 14167 89
imp 14166 14168
imp 14169 89
imp 900 14170
all 14171
spec 912 17 2282
spec 14172 5 14173
spec 14160 2397 14174
imp 900 89
imp 900 14176
imp 14177 89
imp 14154 14178
imp 14178 14154
imp 14180 89
imp 14179 14181
spec 14077 5 14079
mp 14180 2282 2282
intro 14184
intro 14185
mp 14182 14183 14186
intro 14187
dne 14188
imp 900 336
imp 336 900
imp 14191 89
imp 14190 14192
spec 969 5 14091
mp 316 14194 2282
mp 14191 2282 2282
intro 14196
intro 14197
mp 14193 14195 14198
intro 14199
dne 14200
mp 336 14201 14124
mp 900 2282 14202
mp 900 14203 14202
intro 14204
mp 14178 14189 14205
mp 14154 14175 14206
mp 14149 2282 2282
intro 14208
intro 14209
mp 14152 14207 14210
intro 14211
dne 14212
mp 1313 14213 2282
mp 1021 14148 14214
mp 89 2282 14215
intro 14216
mp 304 14146 14217
intro 14218
dne 14219
intro 14220
intro 14221
gen 14222
intro 14223
mp 1293 2282 2282
intro 14225
intro 14226
mp 1318 2282 14227
intro 14228
dne 14229
mp 1293 14224 14230
intro 14231
mp 1024 2282 2282
intro 14233
intro 14234
mp 1318 2282 14235
intro 14236
dne 14237
mp 1024 14232 14238
intro 14239
mp 1319 2282 2282
intro 14241
intro 14242
mp 1321 2282 14243
intro 14244
dne 14245
mp 1319 14240 14246
intro 14247
mp 869 2282 2282
intro 14249
intro 14250
mp 1321 2282 14251
intro 14252
dne 14253
mp 869 14248 14254
intro 14255
mp 1322 14256 2282
intro 14257
mp 1324 13978 14258
intro 14259
gen 14260
gen 14261
mp 1329 13772 14262
intro 14263
spec 1304 1 2282
mp 303 14265 2282
mp 295 14266 2282
intro 14267
intro 14268
intro 14269
gen 14270
gen 14271
gen 14272
mp 1309 14264 14273
intro 14274
imp 893 280
imp 280 893
imp 14277 89
imp 14276 14278
imp 14047 295
imp 295 14047
imp 14281 89
imp 14280 14282
imp 14283 89
imp 14033 14284
all 14285
spec 931 5 2282
spec 14286 1 14287
spec 929 17 14288
imp 309 10926
imp 621 14290
all 14291
imp 14292 89
imp 2881 14293
mp 14292 2282 2282
intro 14295
intro 14296
mp 14294 2282 14297
intro 14298
dne 14299
spec 14291 1 14300
mp 498 14301 2282
mp 309 14302 2282
subst 498 1 127 14303 2282
mp 608 2282 14304
intro 14305
dne 14306
intro 14307
intro 14308
gen 14309
mp 1305 14289 14310
mp 14276 2282 2282
intro 14312
intro 14313
mp 14279 14311 14314
intro 14315
dne 14316
mp 893 14317 2282
mp 280 2282 14318
intro 14319
intro 14320
intro 14321
intro 14322
gen 14323
gen 14324
gen 14325
mp 1303 14275 14326
intro 14327
= 1168 17
imp 14329 89
all 14330
imp 14331 89
= 184 1167
imp 14333 89
all 14334
imp 14335 89
= 696 2361
imp 14337 89
all 14338
imp 14339 89
+ 2361 1
= 14341 5
imp 14342 89
all 14343
imp 14344 89
imp 14345 5281
imp 14340 14346
spec 5294 992 5295
spec 14347 5 14348
= 7 2361
imp 14350 89
all 14351
imp 14352 89
+ 5578 1
= 14354 163
imp 14355 89
all 14356
imp 14357 89
imp 136 14358
imp 453 14359
imp 983 14360
+ 5170 1
= 14362 581
imp 14363 89
all 14364
imp 14365 89
imp 123 14366
imp 477 14367
imp 2881 14368
all 14369
= 14362 163
imp 14371 89
all 14372
imp 14373 89
imp 123 14374
imp 477 14375
imp 983 14376
all 14377
all 14378
spec 1152 51 2282
spec 14379 5 14380
spec 14370 5 14381
spec 14361 5 14382
spec 1011 5 2282
mp 962 14384 2282
mp 956 14383 14385
spec 1289 5 2282
mp 962 14387 2282
mp 477 14386 14388
mp 7385 14389 7387
subst 14353 1330 5 10547 14390
mp 14336 14349 14391
= 2356 17
imp 14393 89
all 14394
imp 14395 89
imp 207 14345
imp 2384 14397
spec 270 992 2282
spec 14398 5 14399
imp 295 310
imp 310 295
imp 14402 89
imp 14401 14403
spec 978 1 2282
spec 977 5 14405
mp 316 14406 2282
mp 962 14407 2282
mp 14401 2282 2282
intro 14409
intro 14410
mp 14404 14408 14411
intro 14412
dne 14413
spec 14003 5 14004
mp 13997 14415 14011
mp 1001 14416 2282
mp 295 14414 14417
subst 1021 1 5 14418 2282
mp 14396 14400 14419
mp 956 2282 2282
intro 14421
intro 14422
mp 961 2282 14423
intro 14424
dne 14425
mp 956 2562 14426
mp 477 2548 14427
mp 2543 14428 2567
intro 14429
mp 1013 14420 14430
mp 14332 14392 14431
mp 7430 7431 14432
intro 14433
intro 14434
gen 14435
intro 14436
gen 14437
mp 1295 14328 14438
intro 14439
spec 2554 1 2559
mp 2552 14441 2561
mp 291 14442 14105
intro 14443
gen 14444
mp 1290 14440 14445
intro 14446
= 163 17
imp 754 89
= 161 1
= 161 583
imp 754 206
= 711 127
imp 14453 89
imp 710 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 760 14459
imp 14460 89
imp 14452 14461
imp 14462 89
imp 754 471
= 162 127
imp 14465 89
imp 710 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 760 14471
imp 14472 89
imp 14464 14473
imp 14474 89
= 142 0
imp 14476 447
+ 2082 1
= 14478 142
imp 14479 89
imp 8892 14480
imp 14481 89
imp 14482 89
all 14483
imp 14484 89
imp 7519 14485
imp 14486 89
imp 14477 14487
imp 14488 89
imp 14476 206
+ 548 1
= 14491 142
imp 14492 89
imp 8892 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 7519 14498
imp 14499 89
imp 14490 14500
imp 14501 89
imp 14502 717
imp 14489 14503
= 547 0
imp 14505 471
= 7 1590
imp 14507 89
all 14508
imp 14509 89
* 827 17
+ 14511 1
= 14512 547
imp 14513 89
imp 14510 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 7568 14519
imp 14520 89
imp 14506 14521
imp 14522 89
imp 14505 206
+ 9619 1
= 14525 547
imp 14526 89
imp 14510 14527
imp 14528 89
imp 14529 89
all 14530
imp 14531 89
imp 7568 14532
imp 14533 89
imp 14524 14534
imp 14535 89
imp 14536 119
imp 14523 14537
all 14538
= 647 827
imp 14540 89
imp 345 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 453 14546
imp 14547 89
imp 645 14548
imp 14549 89
= 1255 827
imp 14551 89
imp 345 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 453 14557
imp 14558 89
imp 1254 14559
imp 14560 89
imp 14561 119
imp 14550 14562
all 14563
all 14564
spec 1271 17 2282
spec 14565 127 14566
spec 14539 5 14567
spec 14504 1 14568
mp 14475 14569 2282
+ 272 0
= 14571 17
imp 14572 89
imp 760 14573
imp 14574 89
imp 14476 471
+ 14161 1
= 14577 142
imp 14578 89
imp 8892 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 7519 14584
imp 14585 89
imp 14576 14586
imp 14587 89
imp 14456 14588
imp 14495 14523
all 14590
= 433 547
imp 14592 89
imp 432 14593
imp 14594 89
imp 14595 14550
all 14596
all 14597
spec 662 17 2282
spec 14598 127 14599
spec 14591 1 14600
spec 14589 0 14601
= 0 127
imp 14603 89
= 2 142
imp 14605 89
all 14606
imp 14607 89
spec 3026 127 3027
spec 112 127 2282
mp 14608 14609 14610
subst 206 0 127 2282 3041
mp 754 2282 14612
intro 14613
mp 14604 14611 14614
mp 760 2282 14615
+ 581 0
= 14617 1
= 1 581
subst 14619 272 2002 4270 3846
+ 2002 0
add0 2002
law 14622
= 14617 11718
refl 14571
law 14625
subst 14624 272 2002 4270 14626
subst 14618 14621 2002 14623 14627
subst 14618 2002 272 14620 14628
subst 14618 272 17 2282 14629
mp 14572 14616 14630
intro 14631
mp 14575 14602 14632
mp 14463 14570 14633
refl 163
law 14635
subst 14451 5 1 14634 14636
subst 14450 272 17 2282 14637
mp 14448 2282 14638
intro 14639
* 0 5
* 0 17
= 14642 1
= 14641 1
= 14641 64
refl 127
law 14646
subst 10926 127 0 2282 14647
refl 48
law 14649
subst 14645 0 127 14648 14650
subst 14644 272 17 2282 14651
= 1 14641
spec 49 1 2282
subst 14653 48 0 14654 14650
spec 49 5 2282
subst 14643 0 48 14655 14656
subst 14643 48 17 14652 14657
= 161 2436
subst 14659 127 0 2282 14636
subst 14450 14641 17 14658 14660
mp 14448 2282 14661
intro 14662
mp 14449 14640 14663
intro 14664
dne 14665
mp 14448 2282 14666
intro 14667
gen 14668
mp 275 2282 14669
intro 14670
dne 14671
intro 14672
intro 14673
gen 14674
gen 14675
gen 14676
mp 1288 14447 14677
intro 14678
mp 655 2282 2282
intro 14680
intro 14681
mp 657 2282 14682
intro 14683
dne 14684
= 0 17
imp 14686 89
= 2 127
imp 14688 89
all 14689
imp 14690 89
spec 3026 17 3027
spec 112 17 2282
mp 14691 14692 14693
subst 206 0 17 2282 3041
mp 447 2282 14695
intro 14696
mp 14687 14694 14697
mp 453 14685 14698
= 162 547
imp 14700 89
imp 710 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
imp 760 14706
imp 14707 89
imp 14464 14708
mp 14707 2282 2282
intro 14710
intro 14711
mp 14709 2282 14712
intro 14713
dne 14714
mp 760 14715 14615
imp 4947 202
+ 701 5
= 14718 547
imp 14719 89
imp 1583 14720
imp 14721 89
= 696 827
imp 14723 89
all 14724
imp 14725 89
+ 13778 17
= 14727 827
imp 14728 89
imp 14726 14729
imp 14730 89
= 14478 827
imp 14732 89
imp 8892 14733
imp 14734 89
imp 8264 718
imp 14736 89
imp 14735 14737
imp 14731 14738
= 675 1590
imp 14740 89
all 14741
imp 14742 89
+ 13820 127
= 14744 1590
imp 14745 89
imp 14743 14746
imp 14747 89
= 14525 1590
imp 14749 89
imp 14510 14750
imp 14751 89
imp 3031 89
imp 8267 14753
imp 14754 89
imp 14752 14755
imp 14748 14756
all 14757
* 1590 827
+ 14759 17
= 14760 1735
imp 14761 89
imp 5272 14762
imp 14763 89
= 7 1735
imp 14765 89
all 14766
imp 14767 89
* 1590 5
+ 14769 1
= 14770 1735
imp 14771 89
imp 14768 14772
imp 14773 89
= 827 5
imp 14775 718
imp 14776 89
imp 14774 14777
imp 14764 14778
all 14779
all 14780
+ 3650 17
= 14782 1768
imp 14783 89
imp 6079 14784
imp 14785 89
= 7 1768
imp 14787 89
all 14788
imp 14789 89
+ 12294 1
= 14791 1768
imp 14792 89
imp 14790 14793
imp 14794 89
imp 14795 720
imp 14786 14796
all 14797
all 14798
all 14799
= 702 2713
imp 14801 89
imp 700 14802
imp 14803 89
= 711 2713
imp 14805 89
imp 710 14806
imp 14807 89
imp 14808 720
imp 14804 14809
all 14810
all 14811
all 14812
all 14813
spec 727 547 2282
spec 14814 142 14815
spec 14800 127 14816
spec 14781 5 14817
spec 14758 17 14818
spec 14739 1 14819
mp 14722 14820 2282
mp 14703 14821 2282
mp 4947 2282 2282
intro 14823
intro 14824
mp 14717 14822 14825
intro 14826
dne 14827
intro 14828
mp 14700 2282 2282
intro 14830
intro 14831
mp 14702 2282 14832
intro 14833
dne 14834
mp 14700 14829 14835
intro 14836
mp 710 2282 2282
intro 14838
intro 14839
mp 14702 2282 14840
intro 14841
dne 14842
mp 710 14837 14843
intro 14844
mp 14703 14845 2282
mp 4947 2282 14846
intro 14847
gen 14848
mp 14705 14716 14849
intro 14850
dne 14851
intro 14852
mp 648 2282 2282
intro 14854
intro 14855
mp 650 2282 14856
intro 14857
dne 14858
mp 648 14853 14859
intro 14860
mp 345 2282 2282
intro 14862
intro 14863
mp 650 2282 14864
intro 14865
dne 14866
mp 345 14861 14867
intro 14868
mp 651 14869 2282
mp 37 2282 14870
intro 14871
gen 14872
mp 653 14699 14873
intro 14874
dne 14875
mp 119 2282 14876
intro 14877
mp 1254 2282 2282
intro 14879
intro 14880
mp 1265 2282 14881
intro 14882
dne 14883
mp 447 14884 2282
subst 310 1 0 14885 2340
mp 645 2282 2282
intro 14887
intro 14888
mp 657 2282 14889
intro 14890
dne 14891
mp 447 14892 2282
subst 717 0 1 14886 14893
mp 119 2282 14894
intro 14895
mp 813 14878 14896
intro 14897
dne 14898
intro 14899
intro 14900
gen 14901
gen 14902
gen 14903
gen 14904
mp 1272 14679 14905
intro 14906
imp 2215 89
imp 14908 89
all 14909
imp 14910 89
= 993 547
imp 14912 89
all 14913
imp 14914 89
imp 14915 89
imp 316 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 2360 89
imp 962 14922
imp 14923 89
spec 14919 5 2282
mp 962 2282 2282
mp 2360 14926 2532
intro 14927
mp 14924 14925 14928
intro 14929
mp 14921 2282 14930
intro 14931
gen 14932
mp 294 2282 14933
intro 14934
dne 14935
intro 14936
mp 295 14937 2583
intro 14938
mp 316 14939 2590
intro 14940
mp 1226 14941 2282
mp 14911 2282 14942
intro 14943
gen 14944
mp 1228 13773 14945
intro 14946
dne 14947
intro 14948
intro 14949
gen 14950
gen 14951
mp 1253 14907 14952
intro 14953
spec 1230 1 2282
mp 309 14955 2282
intro 14956
mp 1230 2282 14957
all 1225
imp 316 304
spec 14960 1 2282
mp 316 14961 2282
mp 295 14962 2282
intro 14963
mp 295 14964 2583
intro 14965
mp 316 14966 2590
intro 14967
mp 1226 14968 2282
mp 89 2282 14969
intro 14970
gen 14971
mp 1228 2282 14972
intro 14973
dne 14974
intro 14975
spec 1239 1 2282
mp 316 14977 2282
subst 267 5 51 2282 2282
mp 877 14978 14979
intro 14980
intro 14981
gen 14982
mp 14959 14976 14983
intro 14984
intro 14985
mp 1241 14958 14986
intro 14987
gen 14988
mp 1245 14954 14989
intro 14990
spec 1236 1 2282
mp 877 14992 2282
mp 308 14108 14993
intro 14994
intro 14995
gen 14996
mp 1240 14991 14997
intro 14998
spec 1234 1 2282
spec 1233 51 15000
mp 877 15001 2282
spec 97 1 2282
mp 97 15002 15003
intro 15004
gen 15005
mp 1237 14999 15006
intro 15007
imp 207 136
imp 280 15009
spec 270 5 2282
spec 15010 1 15011
mp 267 15012 2282
mp 207 15013 2282
mp 123 8283 15014
mp 1013 2542 2282
mp 219 15015 15016
mp 119 2282 15017
intro 15018
subst 119 0 5 2567 2282
intro 15020
= 48 17
imp 15022 89
all 15023
imp 15024 89
spec 250 5 2282
subst 303 1 0 2282 2282
mp 15025 15026 15027
mp 471 15021 15028
subst 310 1 5 15029 2340
mp 119 2282 15030
intro 15031
mp 207 15019 15032
intro 15033
dne 15034
mp 119 2282 15035
intro 15036
subst 717 0 1 3033 2282
intro 15038
spec 250 1 2282
subst 295 5 0 2282 2282
mp 249 15040 15041
mp 206 15039 15042
mp 119 2282 15043
intro 15044
mp 1013 15037 15045
intro 15046
dne 15047
intro 15048
intro 15049
gen 15050
gen 15051
mp 1235 15008 15052
intro 15053
imp 299 1230
all 15055
all 15056
= 7 6
imp 15058 89
all 15059
imp 15060 89
= 7 183
imp 15062 89
all 15063
imp 15064 89
imp 15065 1230
spec 15056 208 2282
spec 15066 1 15067
spec 107 208 2282
mp 15061 15068 15069
gen 15070
intro 15071
all 15066
imp 15056 15073
all 15074
imp 10706 1230
all 15076
ind 15056
mp 15077 15078 10745
spec 1058 1 2282
imp 2334 291
imp 256 15081
spec 225 51 2282
spec 15082 1 15083
mp 206 2282 3042
intro 15085
mp 2545 3030 15086
mp 256 15084 15087
subst 308 51 1 2282 3035
mp 308 2282 15089
intro 15090
mp 2334 15088 15091
mp 291 15080 15092
mp 1030 15093 2282
imp 14960 89
imp 15095 89
all 15096
imp 15097 89
imp 432 1230
spec 15099 1 2282
mp 299 15100 2282
mp 309 15101 2343
imp 498 89
imp 316 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
spec 15106 1 2282
spec 13792 17 13794
mp 295 15110 2282
mp 13444 15111 2282
mp 303 2355 15112
intro 15113
mp 15095 15109 15114
intro 15115
intro 15116
mp 295 15117 2583
intro 15118
mp 316 15119 2590
intro 15120
mp 1226 15121 2282
mp 15108 2282 15122
intro 15123
gen 15124
mp 1228 15102 15125
intro 15126
dne 15127
intro 15128
mp 299 2282 2282
intro 15130
intro 15131
mp 1049 2282 15132
intro 15133
dne 15134
mp 299 15129 15135
intro 15136
mp 1049 2282 14102
intro 15138
dne 15139
mp 291 15137 15140
intro 15141
mp 1050 2282 2282
intro 15143
intro 15144
mp 1052 2282 15145
intro 15146
dne 15147
mp 1050 15142 15148
intro 15149
mp 1052 2282 2580
intro 15151
dne 15152
mp 295 15150 15153
intro 15154
mp 1053 15155 2282
mp 15098 2282 15156
intro 15157
gen 15158
mp 1055 15094 15159
intro 15160
dne 15161
mp 1229 2282 15162
intro 15163
imp 92 89
imp 316 15165
imp 15166 89
spec 1227 1 2282
spec 92 1 2282
mp 92 2355 15169
intro 15170
mp 15167 15168 15171
intro 15172
mp 1229 2282 15173
intro 15174
mp 1030 15164 15175
intro 15176
dne 15177
mp 1229 2282 15178
intro 15179
imp 1224 330
imp 15181 89
spec 1227 286 2282
spec 102 286 2282
subst 329 0 1 3033 15184
mp 329 2291 15185
intro 15186
mp 15182 15183 15187
intro 15188
mp 1229 2282 15189
intro 15190
mp 207 15180 15191
intro 15192
dne 15193
intro 15194
intro 15195
imp 345 1230
spec 15197 1 2282
imp 136 201
imp 1785 15199
spec 10735 5 10736
spec 15200 17 15201
mp 299 15202 2282
spec 6314 17 6315
mp 1632 15204 2282
mp 794 15203 15205
mp 432 15198 15206
intro 15207
gen 15208
mp 15056 15196 15209
intro 15210
gen 15211
intro 15212
gen 15213
mp 15075 15079 15214
mp 15057 15072 15215
mp 1231 15054 15216
intro 15217
= 8 51
imp 15219 89
all 15220
imp 15221 89
imp 1217 89
imp 15222 15223
imp 291 15224
all 15225
* 286 286
= 364 15227
imp 15228 89
all 15229
imp 15230 89
= 364 1076
imp 15232 89
all 15233
imp 15234 89
imp 219 15223
imp 291 15236
all 15237
imp 15238 1224
imp 15235 15239
imp 1213 15240
spec 1208 286 2282
spec 15241 51 15242
= 13693 286
spec 1211 0 2282
refl 286
law 15246
subst 1218 286 13697 13715 15247
subst 13696 13697 286 15248 13729
mp 15244 15245 15249
intro 15250
mp 1213 15243 15251
+ 331 51
= 15253 15227
spec 15229 51 2282
= 15253 1
+ 51 13697
+ 51 15257
= 1 15227
= 15227 1
* 13697 13697
= 15261 1
+ 13697 13697
+ 13697 1
= 15264 12932
spec 11134 51 11135
spec 15265 13697 15266
* 51 13697
+ 15268 15268
= 15269 1
+ 13697 15268
= 15271 15264
= 15268 1
+ 1066 1066
= 15274 1
+ 51 1066
= 15276 252
refl 15276
law 15278
subst 15277 1066 51 11264 15279
+ 1 1066
= 15274 15281
refl 15274
law 15283
subst 15282 1066 51 11264 15284
subst 15275 15276 13697 15280 15285
spec 11271 51 11272
subst 15273 15274 13697 15286 15287
refl 15271
law 15289
subst 15272 15268 13697 15288 15290
+ 1 15268
= 15269 15292
refl 15269
law 15294
subst 15293 15268 13697 15288 15295
subst 15270 15271 15263 15291 15296
* 13697 1
+ 55 55
= 15298 15299
spec 9316 51 9317
spec 15300 13697 15301
subst 15262 15269 15263 15297 15302
subst 15262 15263 15258 15267 15303
* 13697 286
= 15305 15298
refl 15305
law 15307
subst 15306 286 13697 13715 15308
* 1 286
= 15227 15310
refl 15227
law 15312
subst 15311 286 13697 13715 15313
subst 15260 15305 15261 15309 15314
subst 15260 15261 15258 15304 15315
subst 15259 15227 15258 15316 15313
+ 15257 51
= 15318 1
+ 13697 51
+ 51 15320
= 15321 252
spec 15265 51 15266
refl 15321
law 15324
subst 15322 15320 15257 15323 15325
+ 15257 1
+ 51 15264
= 15327 15328
spec 11134 13697 11135
spec 15329 51 15330
subst 15319 15321 15258 15326 15331
= 15253 11713
= 331 1
s 13697
= 1 15320
= 15320 1
s 13722
= 15338 208
refl 15338
law 15340
subst 15339 13722 13697 13724 15341
addS 13697 0
law 15343
subst 15337 15338 15335 15342 15344
refl 15320
law 15346
subst 15336 15320 15335 15345 15347
= 331 208
refl 331
law 15350
subst 15349 286 13697 13715 15351
subst 15334 15335 15320 15348 15352
subst 15334 15320 15257 15323 15353
refl 15253
law 15355
subst 15333 331 15257 15354 15356
subst 15256 15318 15258 15332 15357
subst 15256 15258 15227 15317 15358
mp 15254 15255 15359
intro 15360
mp 15231 15252 15361
= 287 51
imp 15363 89
all 15364
imp 15365 89
spec 196 51 2282
imp 123 291
imp 956 15368
all 15369
spec 140 286 2282
spec 15370 1 15371
spec 15369 51 15372
mp 291 15373 2282
mp 15222 15374 2282
mp 15366 15367 15375
intro 15376
intro 15377
intro 15378
gen 15379
mp 15226 15362 15380
mp 1224 15218 15381
intro 15382
= 1082 142
imp 15384 89
all 15385
imp 15386 89
= 675 1076
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 15387 15392
imp 15393 89
imp 15394 123
all 15395
imp 15396 304
imp 291 15397
all 15398
imp 15399 89
imp 956 15400
imp 15401 89
imp 962 15402
imp 15402 962
imp 15404 89
imp 15403 15405
spec 1200 5 2282
mp 15404 2282 2282
intro 15408
intro 15409
mp 15406 15407 15410
intro 15411
dne 15412
imp 1411 15103
imp 291 15414
spec 15415 1 2282
mp 291 15416 2282
imp 5281 89
imp 15418 1411
spec 362 5 2282
spec 15419 1 15420
imp 15394 89
all 15422
spec 1123 17 2282
= 675 142
imp 15425 89
all 15426
imp 15427 89
spec 196 127 2282
* 410 410
+ 15430 1
= 15431 142
imp 15432 89
all 15433
imp 15434 89
= 675 15430
imp 15436 89
all 15437
imp 15438 89
* 674 674
= 2609 15440
imp 15441 89
all 15442
imp 15443 89
+ 15440 1
= 15445 5
imp 15446 89
all 15447
imp 15448 89
= 2609 5
imp 15450 89
all 15451
imp 15452 89
imp 15449 15453
imp 15444 15454
= 3687 17
imp 15456 89
all 15457
imp 15458 89
= 3687 5
imp 15460 89
all 15461
imp 15462 89
imp 123 15463
imp 15459 15464
all 15465
* 183 183
spec 140 410 2282
spec 15466 15467 15468
spec 15455 127 15469
mp 15439 15470 2282
= 15431 992
imp 15472 89
all 15473
imp 15474 89
= 15445 1167
imp 15476 89
all 15477
imp 15478 89
= 1168 5
imp 15480 89
all 15481
imp 15482 89
imp 15483 15449
imp 15479 15484
* 676 676
+ 15486 1
= 15487 17
imp 15488 89
all 15489
imp 15490 89
= 15487 5
imp 15492 89
all 15493
imp 15494 89
imp 123 15495
imp 15491 15496
all 15497
spec 140 15467 2282
spec 15498 2397 15499
spec 15485 127 15500
= 15445 69
imp 15502 89
all 15503
imp 15504 89
imp 5291 15505
imp 5287 15506
= 2609 127
imp 15508 89
all 15509
imp 15510 89
+ 5083 1
= 15512 163
imp 15513 89
all 15514
imp 15515 89
imp 123 15516
imp 15511 15517
all 15518
= 3687 127
imp 15520 89
all 15521
imp 15522 89
* 1834 17
+ 15524 1
= 15525 163
imp 15526 89
all 15527
imp 15528 89
imp 123 15529
imp 15523 15530
all 15531
all 15532
spec 172 183 2282
spec 15533 1 15534
spec 15519 183 15535
spec 15507 1 15536
imp 136 5291
imp 1140 15538
= 2609 17
imp 15540 89
all 15541
imp 15542 89
imp 123 15453
imp 15543 15544
all 15545
spec 140 183 2282
spec 15546 5 15547
spec 15539 1 15548
mp 10732 15549 2282
= 1082 547
imp 15551 89
all 15552
imp 15553 89
= 2609 1076
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15554 15559
imp 15560 89
imp 15561 136
spec 15562 1 2282
mp 15394 15563 2282
mp 123 15550 15564
mp 5281 15537 15565
mp 5281 15566 15565
mp 15475 15501 15567
mp 15387 2282 2282
intro 15569
intro 15570
mp 15393 2282 15571
intro 15572
dne 15573
mp 15387 15568 15574
mp 15435 15471 15575
mp 15428 15429 15576
mp 89 2282 15577
intro 15578
gen 15579
mp 15423 15424 15580
intro 15581
dne 15582
intro 15583
mp 360 15421 15584
mp 219 15417 15585
mp 303 15586 2282
intro 15587
intro 15588
intro 15589
gen 15590
mp 15399 14421 15591
intro 15592
mp 15402 15413 15593
intro 15594
intro 15595
intro 15596
gen 15597
gen 15598
mp 1209 15383 15599
intro 15600
mp 291 2282 14105
imp 1183 89
all 15603
spec 1123 5 2282
imp 5281 1030
imp 983 15606
imp 280 15607
spec 1135 5 2282
spec 15608 17 15609
mp 13444 15610 2282
mp 956 15611 2282
= 696 183
imp 15613 89
all 15614
imp 15615 89
imp 201 5281
imp 15616 15617
spec 5294 208 5295
spec 15618 17 15619
spec 8588 1 8589
imp 15394 136
spec 15622 1 2282
mp 1183 15623 2282
mp 123 15621 15624
mp 188 15620 15625
imp 15394 345
spec 1165 17 2282
mp 983 2282 2282
intro 15629
intro 15630
mp 988 2282 15631
intro 15632
dne 15633
mp 983 15628 15634
spec 15627 1 15635
mp 1183 15636 2282
mp 432 15626 15637
mp 1785 15612 15638
mp 989 15639 2282
mp 89 2282 15640
intro 15641
gen 15642
mp 15604 15605 15643
intro 15644
dne 15645
intro 15646
intro 15647
intro 15648
gen 15649
mp 1192 15602 15650
intro 15651
intro 15652
mp 1196 2282 15653
mp 291 15080 2282
mp 1030 15655 2282
imp 15561 123
all 15657
imp 15658 15103
imp 291 15659
spec 15660 1 2282
spec 1046 1 2282
spec 1045 17 15662
= 64 17
spec 301 5 2282
= 2418 1
subst 2403 59 64 2440 2405
subst 15666 59 17 2282 15667
mp 15664 15665 15668
intro 15669
mp 303 15663 15670
spec 2546 17 2547
spec 2554 17 2559
mp 2552 15673 2561
mp 983 15674 2282
mp 453 15672 15675
subst 448 17 0 2282 2408
mp 14686 15676 15677
intro 15678
mp 813 15671 15679
mp 206 15680 3042
intro 15681
mp 2545 3030 15682
mp 256 15084 15683
imp 5281 718
spec 204 5 2282
spec 15685 17 15686
mp 1785 15687 2282
subst 4017 51 1 2341 4037
subst 2403 59 5 15689 2405
subst 717 59 17 2282 15690
mp 755 15688 15691
intro 15692
mp 308 15693 15089
intro 15694
mp 2334 15684 15695
mp 291 15661 15696
= 1168 142
imp 15698 89
all 15699
imp 15700 89
= 14341 547
imp 15702 89
all 15703
imp 15704 89
imp 15705 15562
= 1168 827
imp 15707 89
all 15708
imp 15709 89
= 1082 827
imp 15711 89
all 15712
imp 15713 89
= 3687 1076
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 15714 15719
imp 15720 89
imp 15721 123
imp 15710 15722
all 15723
spec 1187 127 2282
spec 15724 5 15725
spec 15706 1 15726
all 649
imp 15728 89
= 1168 646
imp 15730 89
all 15731
imp 15732 89
= 14341 701
imp 15734 89
all 15735
imp 15736 89
+ 701 1
= 15738 5
imp 15739 89
all 15740
imp 15741 89
imp 15742 14345
imp 15737 15743
+ 2371 1
= 15745 17
imp 15746 89
all 15747
imp 15748 89
= 15745 5
imp 15750 89
all 15751
imp 15752 89
imp 123 15753
imp 15749 15754
all 15755
spec 140 992 2282
spec 15756 69 15757
spec 15744 127 15758
= 14341 581
imp 15760 89
all 15761
imp 15762 89
imp 136 15763
imp 11655 15764
= 143 547
imp 15766 89
all 15767
imp 15768 89
= 162 548
imp 15770 89
all 15771
imp 15772 89
imp 123 15773
imp 15769 15774
all 15775
= 4340 127
imp 15777 89
all 15778
imp 15779 89
= 14577 163
imp 15781 89
all 15782
imp 15783 89
imp 123 15784
imp 15780 15785
all 15786
all 15787
spec 172 5 2282
spec 15788 17 15789
spec 15776 5 15790
spec 15765 5 15791
imp 132 89
imp 13396 1464
spec 221 17 2282
spec 15794 5 15795
mp 15793 15796 2282
mp 794 15792 15797
mp 7385 15798 7387
mp 15733 15759 15799
= 646 1
imp 15801 15742
spec 125 69 2282
spec 15802 127 15803
mp 990 15804 2282
mp 15729 15800 15805
mp 15701 15727 15806
mp 15394 15807 2282
intro 15808
gen 15809
mp 15396 15697 15810
mp 303 15811 15670
mp 89 2282 15812
intro 15813
all 15622
spec 15660 5 2282
mp 956 15816 2282
= 14341 142
imp 15818 89
all 15819
imp 15820 89
= 15745 547
imp 15822 89
all 15823
imp 15824 89
imp 15561 1681
imp 15825 15826
spec 15724 17 15725
spec 15827 1 15828
= 14341 646
imp 15830 89
all 15831
imp 15832 89
= 15745 701
imp 15834 89
all 15835
imp 15836 89
imp 15742 15753
imp 15837 15838
+ 2815 1
= 15840 17
imp 15841 89
all 15842
imp 15843 89
= 15840 5
imp 15845 89
all 15846
imp 15847 89
imp 123 15848
imp 15844 15849
all 15850
spec 140 1167 2282
spec 15851 69 15852
spec 15839 127 15853
= 15745 581
imp 15855 89
all 15856
imp 15857 89
imp 1681 15858
imp 8661 15859
= 4340 547
imp 15861 89
all 15862
imp 15863 89
= 14577 548
imp 15865 89
all 15866
imp 15867 89
imp 123 15868
imp 15864 15869
all 15870
= 4352 127
imp 15872 89
all 15873
imp 15874 89
= 14512 163
imp 15876 89
all 15877
imp 15878 89
imp 123 15879
imp 15875 15880
all 15881
all 15882
spec 172 17 2282
spec 15883 17 15884
spec 15871 17 15885
spec 15860 5 15886
mp 10779 15887 10842
mp 132 15888 2282
mp 15833 15854 15889
mp 15729 15890 15805
mp 15821 15829 15891
mp 15394 15892 2282
intro 15893
gen 15894
mp 15815 15817 15895
mp 13444 15896 2282
mp 89 2282 15897
intro 15898
mp 215 15814 15899
intro 15900
dne 15901
mp 89 2282 15902
intro 15903
gen 15904
mp 294 2282 15905
intro 15906
dne 15907
intro 15908
mp 299 15909 15135
intro 15910
mp 291 15911 15140
intro 15912
mp 1050 15913 15148
intro 15914
mp 295 15915 15153
intro 15916
mp 1053 15917 2282
mp 89 2282 15918
intro 15919
gen 15920
mp 1055 15656 15921
intro 15922
dne 15923
intro 15924
dne 15925
intro 15926
mp 1192 2282 2282
intro 15928
intro 15929
mp 1194 2282 15930
intro 15931
dne 15932
mp 1192 15927 15933
intro 15934
mp 1194 2282 14102
intro 15936
dne 15937
mp 291 15935 15938
intro 15939
mp 1195 15940 2282
intro 15941
mp 1197 15654 15942
intro 15943
gen 15944
mp 1201 15601 15945
intro 15946
spec 362 1 2282
spec 361 5 15948
= 696 127
imp 15950 89
all 15951
imp 15952 89
spec 196 17 2282
+ 1076 1
= 15955 127
imp 15956 89
all 15957
imp 15958 89
= 675 15467
imp 15960 89
all 15961
imp 15962 89
+ 15467 1
= 15964 5
imp 15965 89
all 15966
imp 15967 89
imp 15968 5291
imp 15963 15969
spec 15546 12479 15547
spec 15970 17 15971
mp 1180 2282 2282
intro 15973
intro 15974
mp 1182 2282 15975
intro 15976
dne 15977
mp 1180 15972 15978
= 15955 1167
imp 15980 89
all 15981
imp 15982 89
= 15964 2361
imp 15984 89
all 15985
imp 15986 89
imp 14345 15968
imp 15987 15988
= 15431 17
imp 15990 89
all 15991
imp 15992 89
= 15431 5
imp 15994 89
all 15995
imp 15996 89
imp 123 15997
imp 15993 15998
all 15999
spec 140 12479 2282
spec 16000 992 16001
spec 15989 17 16002
= 15964 163
imp 16004 89
all 16005
imp 16006 89
imp 201 16007
imp 1785 16008
+ 11943 1
= 16010 581
imp 16011 89
all 16012
imp 16013 89
imp 123 16014
imp 6827 16015
all 16016
+ 11787 1
= 16018 163
imp 16019 89
all 16020
imp 16021 89
imp 123 16022
imp 1140 16023
all 16024
all 16025
spec 172 208 2282
spec 16026 5 16027
spec 16017 208 16028
spec 16009 5 16029
mp 299 16030 2282
mp 299 16031 2282
mp 15983 16003 16032
mp 1172 16033 2282
mp 15959 15979 16034
mp 15953 15954 16035
intro 16036
mp 1048 15949 16037
intro 16038
intro 16039
gen 16040
gen 16041
gen 16042
mp 1188 15947 16043
intro 16044
imp 1183 432
imp 983 16046
spec 1162 5 2282
spec 16047 1 16048
mp 956 16049 2282
mp 1101 16050 2282
intro 16051
gen 16052
intro 16053
gen 16054
mp 1166 16045 16055
intro 16056
imp 1415 432
spec 358 5 2282
spec 16058 1 16059
spec 1158 5 2282
mp 956 16061 2282
mp 14336 14349 16062
= 1168 992
imp 16064 89
all 16065
imp 16066 89
= 14341 1167
imp 16068 89
all 16069
imp 16070 89
imp 15483 14345
imp 16071 16072
spec 15756 2397 15757
spec 16073 5 16074
= 14341 69
imp 16076 89
all 16077
imp 16078 89
imp 136 16079
imp 132 16080
spec 15788 1 15789
spec 170 5 16082
spec 16081 1 16083
mp 123 16084 2282
mp 123 16085 2282
mp 16067 16075 16086
mp 1094 2282 2282
intro 16088
intro 16089
mp 1100 2282 16090
intro 16091
dne 16092
mp 1094 16087 16093
mp 14332 16063 16094
mp 7430 7431 16095
intro 16096
mp 215 16060 16097
intro 16098
intro 16099
gen 16100
gen 16101
mp 1163 16057 16102
intro 16103
+ 1331 1
= 16105 992
imp 16106 89
all 16107
imp 16108 89
= 7 1331
imp 16110 89
all 16111
imp 16112 89
= 184 5170
imp 16114 89
all 16115
imp 16116 89
= 14362 5
imp 16118 89
all 16119
imp 16120 89
imp 16121 201
imp 16117 16122
s 55
spec 10735 16124 10736
spec 16123 2397 16125
= 208 16124
imp 11712 201
spec 125 208 2282
spec 16128 16124 16129
= 1 1331
= 1331 1
= 1331 208
refl 16124
law 16134
subst 16133 55 1 3196 16135
subst 16132 208 11713 11731 16136
subst 16132 11713 252 11715 16137
subst 16131 16124 252 16138 16135
subst 11712 252 16124 16139 11732
mp 16127 16130 16140
mp 16113 16126 16141
= 14362 1167
imp 16143 89
all 16144
imp 16145 89
imp 15483 16121
imp 16146 16147
= 14354 17
imp 16149 89
all 16150
imp 16151 89
= 14354 5
imp 16153 89
all 16154
imp 16155 89
imp 123 16156
imp 16152 16157
all 16158
spec 140 16124 2282
spec 16159 2397 16160
spec 16148 2397 16161
= 14362 69
imp 16163 89
all 16164
imp 16165 89
imp 123 16166
imp 477 16167
imp 956 16168
spec 14379 1 14380
spec 14378 1 16170
spec 16169 1 16171
mp 291 16172 2282
mp 291 14442 2282
mp 256 16173 16174
mp 107 16175 10692
mp 16109 16162 16176
= 992 1
imp 16178 15483
spec 125 2397 2282
spec 16179 2397 16180
mp 14006 16181 14009
mp 1086 16177 16182
mp 16109 16142 16183
intro 16184
gen 16185
mp 1159 16104 16186
intro 16187
= 1142 11787
imp 16189 89
all 16190
imp 16191 89
= 2084 7033
imp 16193 89
all 16194
imp 16195 89
+ 7033 1
= 16197 5
imp 16198 89
all 16199
imp 16200 89
= 2084 5
imp 16202 89
all 16203
imp 16204 89
imp 16201 16205
imp 16196 16206
= 4180 17
imp 16208 89
all 16209
imp 16210 89
= 4180 5
imp 16212 89
all 16213
imp 16214 89
imp 123 16215
imp 16211 16216
all 16217
spec 140 11080 2282
spec 16218 2766 16219
spec 16207 70 16220
+ 161 51
+ 16222 1
= 16223 11787
imp 16224 89
all 16225
imp 16226 89
= 1142 16222
imp 16228 89
all 16229
imp 16230 89
+ 2082 51
= 2084 16232
imp 16233 89
all 16234
imp 16235 89
+ 16232 1
= 16237 5
imp 16238 89
all 16239
imp 16240 89
imp 16241 16205
imp 16236 16242
+ 163 51
spec 16218 16244 16219
spec 16243 2766 16245
= 11080 16244
= 1141 1
imp 16248 16205
spec 125 11080 2282
spec 16249 16244 16250
= 1 16222
= 16222 1
spec 11977 51 11978
= 16222 11713
refl 16244
law 16256
subst 16255 163 9765 10488 16257
subst 16253 11296 11099 16254 16258
subst 16252 16244 11099 16259 16257
+ 846 51
= 1 16261
= 16261 1
+ 846 0
s 16264
= 16265 208
add0 9765
law 16267
refl 11302
law 16269
subst 16266 11301 9765 16268 16270
addS 9765 0
law 16272
subst 16263 11302 13665 16271 16273
refl 11296
law 16275
subst 16262 11296 13665 16274 16276
= 1141 208
refl 11080
law 16279
subst 16278 163 9765 10488 16280
subst 16248 13665 11296 16277 16281
subst 16248 11296 11099 16254 16282
subst 16248 11099 16244 16260 16283
mp 16247 16251 16284
mp 16231 16246 16285
+ 161 17
+ 16287 1
= 16288 11787
imp 16289 89
all 16290
imp 16291 89
= 16223 16287
imp 16293 89
all 16294
imp 16295 89
+ 2082 127
= 16237 16297
imp 16298 89
all 16299
imp 16300 89
+ 16297 1
= 16302 5
imp 16303 89
all 16304
imp 16305 89
imp 16306 16241
imp 16301 16307
+ 4178 51
+ 16309 1
= 16310 17
imp 16311 89
all 16312
imp 16313 89
= 16310 5
imp 16315 89
all 16316
imp 16317 89
imp 123 16318
imp 16314 16319
all 16320
+ 163 5
spec 140 16244 2282
spec 16321 16322 16323
spec 16308 2766 16324
= 162 161
imp 16326 89
all 16327
imp 16328 89
= 14478 2082
imp 16330 89
all 16331
imp 16332 89
+ 2082 5
= 16237 16334
imp 16335 89
all 16336
imp 16337 89
imp 256 16338
imp 16333 16339
+ 4178 1
= 16341 4178
imp 16342 89
all 16343
imp 16344 89
+ 4178 17
+ 16346 1
+ 4178 5
= 16347 16348
imp 16349 89
all 16350
imp 16351 89
imp 123 16352
imp 16345 16353
all 16354
* 1590 547
+ 16356 1
= 16357 127
imp 16358 89
all 16359
imp 16360 89
+ 16356 17
+ 16362 1
= 16363 150
imp 16364 89
all 16365
imp 16366 89
imp 123 16367
imp 16361 16368
all 16369
all 16370
spec 159 163 2282
spec 16371 163 16372
spec 16355 51 16373
spec 16340 5 16374
spec 107 163 2282
mp 16329 16375 16376
mp 477 16377 2282
mp 16296 16325 16378
= 16322 2766
= 16287 1
imp 16381 16306
spec 125 16322 2282
spec 16382 2766 16383
= 1 11787
subst 16385 2766 12109 12259 12257
+ 9765 5
spec 11977 5 11978
= 16287 42
refl 16322
law 16390
subst 16389 163 9765 10488 16391
subst 16381 16387 12109 16388 16392
subst 16381 12109 2766 16386 16393
mp 16380 16384 16394
mp 16292 16379 16395
mp 16227 16286 16396
mp 16192 16221 16397
= 2609 142
imp 16399 89
all 16400
imp 16401 89
= 16197 581
imp 16403 89
all 16404
imp 16405 89
imp 136 16406
imp 16402 16407
= 3687 547
imp 16409 89
all 16410
imp 16411 89
= 15525 548
imp 16413 89
all 16414
imp 16415 89
imp 123 16416
imp 16412 16417
all 16418
= 6374 127
imp 16420 89
all 16421
imp 16422 89
* 3297 17
+ 16424 1
= 16425 163
imp 16426 89
all 16427
imp 16428 89
imp 123 16429
imp 16423 16430
all 16431
all 16432
spec 172 410 2282
spec 16433 17 16434
spec 16419 5 16435
spec 16408 1 16436
mp 1140 16437 2282
mp 123 16438 2282
mp 16022 16398 16439
intro 16440
intro 16441
intro 16442
gen 16443
gen 16444
gen 16445
gen 16446
mp 1153 16188 16447
intro 16448
imp 718 1030
imp 2213 16450
imp 280 16451
spec 1130 5 2282
spec 16452 1 16453
mp 267 16454 2282
= 51 5
spec 2335 5 2336
mp 956 16457 2282
subst 472 5 51 2282 2566
mp 16456 16458 16459
intro 16460
mp 1126 16455 16461
spec 15685 1 15686
mp 201 16463 2282
mp 202 16462 16464
intro 16465
intro 16466
intro 16467
gen 16468
gen 16469
mp 1136 16449 16470
intro 16471
mp 313 2282 2282
intro 16473
intro 16474
mp 315 2282 16475
intro 16476
dne 16477
spec 312 5 16478
mp 267 16479 2282
mp 1126 16480 2282
mp 119 2282 16481
intro 16482
intro 16483
intro 16484
intro 16485
gen 16486
gen 16487
mp 1131 16472 16488
intro 16489
= 1082 183
imp 16491 89
all 16492
imp 16493 89
= 6020 1076
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16494 16499
imp 16500 89
imp 16501 89
all 16502
imp 16503 89
imp 1123 16504
all 16505
= 1082 0
imp 16507 89
all 16508
imp 16509 89
= 252 1076
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
imp 16510 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
ind 1123
spec 16518 0 2282
mp 1073 16522 2282
intro 16523
mp 16520 16521 16524
= 1082 674
imp 16526 89
all 16527
imp 16528 89
+ 1845 1
= 16530 1076
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 16529 16535
imp 16536 89
imp 16537 89
all 16538
imp 16539 89
imp 1183 16540
spec 1119 5 2282
spec 16541 1 16542
mp 1101 16543 2282
mp 1117 2282 16544
intro 16545
gen 16546
mp 1122 2282 16547
intro 16548
dne 16549
intro 16550
gen 16551
mp 16506 16525 16552
mp 1124 16490 16553
intro 16554
= 15955 183
imp 16556 89
all 16557
imp 16558 89
* 6326 6326
= 6020 16560
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
imp 16559 16565
imp 16566 89
spec 1115 208 2282
* 1367 1367
= 7 16569
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 15968 16574
imp 16575 89
= 8 15467
imp 16577 89
all 16578
imp 16579 89
imp 16580 12849
imp 15968 16581
spec 229 12479 2282
spec 16582 6 16583
= 1107 5
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
imp 16589 13325
spec 362 6 2282
spec 16590 12479 16591
mp 16499 16592 2282
mp 16559 16584 16593
mp 1098 2282 2282
intro 16595
intro 16596
mp 1100 2282 16597
intro 16598
dne 16599
mp 1098 16594 16600
spec 1089 208 2282
subst 16576 12479 6 16601 16602
mp 16567 16568 16603
intro 16604
mp 1117 2282 16605
intro 16606
spec 1115 1 2282
imp 136 15483
imp 1172 16609
= 14341 17
imp 16611 89
all 16612
imp 16613 89
imp 123 14345
imp 16614 16615
all 16616
spec 140 2397 2282
spec 16617 5 16618
spec 16610 6 16619
mp 1094 16620 16093
spec 117 5 2282
mp 8045 16621 16622
mp 16494 2282 16623
mp 16498 16624 2282
intro 16625
mp 16501 16608 16626
intro 16627
mp 1117 2282 16628
intro 16629
mp 16499 16607 16630
intro 16631
dne 16632
intro 16633
gen 16634
gen 16635
mp 1120 16555 16636
intro 16637
spec 107 2397 2282
mp 1086 2282 16639
spec 1080 1 2282
mp 1080 16640 16641
intro 16642
gen 16643
mp 1090 16638 16644
intro 16645
s 2397
+ 1 1
+ 16647 16648
= 16649 12479
spec 1078 16648 2282
+ 5 5
+ 1074 16652
= 16653 1
= 1 1076
subst 16655 12479 12665 12915 12912
+ 13104 16648
+ 51 992
+ 16658 16652
= 16659 1
+ 2397 16648
+ 51 16661
+ 992 16652
+ 51 16663
= 16664 252
= 16663 1
+ 2397 1
+ 1 16667
+ 992 5
+ 5 16669
= 16670 8
spec 13112 1 13113
refl 16668
law 16673
subst 16671 16667 12663 16672 16674
spec 12696 1 12697
subst 16666 16668 12664 16675 16676
refl 16662
law 16678
subst 16665 16661 12664 16677 16679
+ 16658 1
= 16681 12532
spec 11134 2397 11135
spec 16682 16648 16683
subst 16660 16662 12665 16680 16684
+ 1 16652
= 16653 16686
= 1074 1
= 1 13109
= 13109 1
+ 2397 0
s 16691
+ 992 0
s 16693
= 16694 208
add0 2397
law 16696
refl 16692
law 16698
subst 16695 16691 2397 16697 16699
addS 2397 0
law 16701
subst 16690 16692 16647 16700 16702
refl 13107
law 16704
subst 16689 13107 16647 16703 16705
subst 16688 13107 13104 13114 16706
refl 16649
law 16708
subst 16687 16647 13104 16707 16709
subst 16654 16657 12665 16685 16710
subst 16654 12665 12479 16656 16711
mp 16650 16651 16712
intro 16713
gen 16714
mp 1081 16646 16715
intro 16716
+ 1060 0
= 16718 0
spec 1063 0 2282
= 16718 1
+ 0 0
add0 0
law 16723
= 16718 11718
mul0 0
law 16726
refl 16718
law 16728
subst 16725 1060 0 16727 16729
subst 16721 16722 0 16724 16730
mp 16719 16720 16731
intro 16732
mp 1065 2282 16733
= 13702 1066
spec 1068 0 2282
= 13702 1
subst 16737 51 1066 13566 13706
mp 16735 16736 16738
intro 16739
mp 1070 16734 16740
intro 16741
mp 1073 16717 16742
intro 16743
spec 1042 1 2282
mp 291 16745 2282
mp 1030 16746 2282
imp 432 89
imp 291 16748
imp 16749 89
imp 16750 89
imp 303 16751
imp 16752 89
imp 16753 89
all 16754
imp 16755 89
spec 16754 1 2282
spec 1045 5 15662
mp 295 16758 2282
mp 1013 16759 2569
mp 206 16760 3042
intro 16761
mp 2545 3030 16762
mp 256 15084 16763
mp 2334 16764 15091
mp 291 2282 16765
spec 224 5 10966
mp 219 16767 2570
mp 1031 16768 2282
mp 299 16766 16769
intro 16770
mp 1050 2578 16771
intro 16772
mp 1053 16757 16773
intro 16774
intro 16775
mp 1031 2282 2282
intro 16777
intro 16778
mp 1033 2282 16779
intro 16780
dne 16781
mp 1031 16776 16782
intro 16783
mp 309 2282 2282
intro 16785
intro 16786
mp 1033 2282 16787
intro 16788
dne 16789
mp 309 16784 16790
intro 16791
mp 1034 2282 2282
intro 16793
intro 16794
mp 1036 2282 16795
intro 16796
dne 16797
mp 1034 16792 16798
intro 16799
mp 1036 2282 2580
intro 16801
dne 16802
mp 295 16800 16803
intro 16804
mp 1037 16805 2282
mp 16756 2282 16806
intro 16807
gen 16808
mp 1039 16747 16809
intro 16810
dne 16811
intro 16812
intro 16813
gen 16814
mp 1059 16744 16815
intro 16816
mp 206 2282 15042
intro 16818
intro 16819
intro 16820
gen 16821
gen 16822
mp 1047 16817 16823
intro 16824
imp 472 89
imp 16826 89
imp 309 16827
imp 16828 89
imp 16829 89
imp 303 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
spec 16833 1 2282
mp 1031 16785 2282
intro 16837
mp 1034 2578 16838
intro 16839
mp 1037 16836 16840
intro 16841
mp 16835 2282 16842
intro 16843
dne 16844
intro 16845
intro 16846
gen 16847
mp 313 14100 16848
intro 16849
mp 316 2282 16850
intro 16851
dne 16852
intro 16853
intro 16854
gen 16855
mp 1043 16825 16856
intro 16857
= 696 1167
imp 16859 89
all 16860
imp 16861 89
= 675 2361
imp 16863 89
all 16864
imp 16865 89
imp 14345 5291
imp 16866 16867
spec 15546 992 15547
spec 16868 17 16869
mp 16862 16870 2282
spec 16073 17 16074
imp 432 15103
imp 291 16873
spec 16874 1 2282
spec 1011 1 2282
mp 316 16876 2282
mp 291 16875 16877
mp 299 16878 2282
spec 14003 17 14004
mp 13997 16880 14011
mp 1021 16881 2282
mp 303 16879 16882
intro 16883
mp 1048 15949 16884
mp 123 16084 16885
mp 123 16886 16885
mp 16067 16872 16887
imp 207 15483
imp 13926 16889
spec 270 2397 2282
spec 16890 17 16891
mp 1021 16892 2282
mp 813 16893 2282
mp 1176 16888 16894
mp 1172 16871 16895
mp 15953 15954 16896
intro 16897
intro 16898
gen 16899
intro 16900
intro 16901
intro 16902
gen 16903
gen 16904
mp 1029 16858 16905
intro 16906
intro 14105
gen 16908
mp 1012 16907 16909
intro 16910
imp 303 472
imp 472 303
imp 16913 89
imp 16912 16914
spec 977 17 14405
mp 316 16916 2282
mp 989 16917 2282
mp 16912 2282 2282
intro 16919
intro 16920
mp 16915 16918 16921
intro 16922
dne 16923
mp 303 16924 2282
mp 472 2282 16925
intro 16926
mp 304 14099 16927
mp 923 2282 16928
mp 923 16929 16928
intro 16930
mp 14060 14086 16931
mp 14030 14057 16932
mp 14024 16933 14133
intro 16934
dne 16935
subst 13830 69 127 2282 13832
subst 4948 69 2418 11350 16937
subst 13926 127 2418 16938 2282
mp 14020 16936 16939
mp 1001 2282 16940
intro 16941
subst 14915 1 17 2282 2282
spec 606 1 2282
= 142 208
imp 16945 89
all 16946
spec 213 127 2282
spec 2546 127 2547
spec 2554 127 2559
mp 2552 16950 2561
mp 2881 2282 2282
intro 16952
intro 16953
mp 14294 2282 16954
intro 16955
dne 16956
mp 2881 16951 16957
mp 760 16949 16958
mp 14603 16959 14648
intro 16960
mp 14449 16948 16961
= 581 127
* 581 208
* 127 208
= 16964 16965
* 14161 208
* 142 208
= 16967 16968
= 14161 142
imp 16969 16970
* 3325 208
= 16972 236
= 3325 5
imp 16973 16974
all 16975
spec 244 581 2282
spec 16976 127 16977
spec 16971 1 16978
* 14161 1
= 16980 583
* 14161 547
= 16982 1
* 2371 5
* 2815 17
= 16985 1
spec 9647 127 9648
= 1 13778
refl 701
law 16989
subst 16988 701 547 2282 16990
subst 8275 701 3197 16987 16991
subst 16986 547 3197 16992 2282
* 5 2371
= 1 16985
* 142 4260
* 547 841
= 16997 1
* 4260 142
* 17 550
= 10503 17000
spec 2448 142 2449
spec 17001 142 17002
* 581 142
= 16982 4080
spec 9647 5 9648
refl 17004
law 17007
subst 17005 581 4260 17006 17008
= 1 16982
* 547 70
= 16980 17011
spec 9657 5 9658
spec 17012 142 17013
subst 17010 17004 16996 17014 17008
subst 16998 17004 16999 17009 17015
subst 16998 16999 16994 17003 17016
* 142 581
* 547 14161
= 17019 550
refl 17018
law 17021
subst 17020 581 4260 17006 17022
* 2815 1
* 547 550
= 17024 17025
spec 9657 142 9658
spec 17026 5 17027
subst 16986 17018 16996 17023 17028
subst 16986 16996 16994 17017 17029
refl 16984
law 17031
subst 16995 16984 16994 17030 17032
subst 16983 16999 16994 17003 17009
subst 16983 16994 16984 17033 17034
subst 16983 16984 3197 16993 17035
subst 16981 142 208 2282 17036
mp 16966 16979 17037
mp 16963 2282 17038
intro 17039
gen 17040
mp 16947 16962 17041
intro 17042
dne 17043
mp 273 16944 17044
intro 17045
mp 608 2282 17046
mp 89 2282 17047
intro 17048
gen 17049
mp 2365 16943 17050
intro 17051
dne 17052
intro 17053
dne 17054
mp 1001 2282 17055
intro 17056
mp 16826 16942 17057
intro 17058
dne 17059
intro 17060
intro 17061
intro 17062
intro 17063
intro 17064
gen 17065
gen 17066
gen 17067
gen 17068
mp 1010 16911 17069
intro 17070
mp 956 16457 14426
mp 16456 17072 16459
intro 17073
mp 1126 16480 17074
intro 17075
mp 972 2282 17076
spec 92 5 2282
subst 280 5 1 2282 17078
intro 17079
mp 864 17077 17080
intro 17081
intro 17082
intro 17083
gen 17084
gen 17085
mp 979 17071 17086
intro 17087
imp 4017 89
all 17089
imp 17090 89
spec 868 5 2282
mp 17091 17092 17078
mp 267 17093 2282
mp 1125 17074 17094
intro 17095
intro 17096
mp 964 2282 17097
mp 986 2282 2282
intro 17099
intro 17100
mp 988 2282 17101
intro 17102
dne 17103
spec 985 1 17104
mp 303 17105 2282
mp 309 17106 2282
subst 303 1 17 17107 2282
mp 276 2282 17108
intro 17109
dne 17110
intro 17111
intro 17112
gen 17113
intro 17114
mp 965 17098 17115
intro 17116
intro 17117
gen 17118
gen 17119
mp 971 17088 17120
intro 17121
= 583 701
imp 17123 89
all 17124
imp 17125 89
= 59 13778
imp 17127 89
all 17128
imp 17129 89
imp 17130 867
all 17131
all 14114
imp 17132 17133
imp 17126 17134
= 550 17
imp 17136 89
all 17137
imp 17138 89
imp 831 867
all 17140
imp 869 17141
imp 17139 17142
all 17143
spec 919 17 2282
spec 17144 69 17145
spec 17135 1 17146
mp 13922 17147 13943
mp 941 17148 2282
mp 915 2282 17149
= 272 701
imp 17151 89
all 17152
imp 17153 89
imp 17132 915
imp 17154 17155
imp 869 17133
imp 13811 17157
all 17158
spec 919 5 2282
spec 17159 69 17160
spec 17156 1 17161
mp 13953 17162 13967
mp 941 17163 2282
mp 869 17150 17164
intro 17165
intro 17166
mp 945 2282 17167
imp 939 303
imp 303 939
imp 17170 89
imp 17169 17171
imp 831 308
imp 295 17173
all 17174
imp 17130 498
imp 498 17130
imp 17177 89
imp 17176 17178
imp 17179 89
imp 17175 17180
imp 7572 308
imp 295 17182
all 17183
= 59 14511
imp 17185 89
all 17186
imp 17187 89
imp 17188 295
imp 295 17188
imp 17190 89
imp 17189 17191
imp 17192 89
imp 17184 17193
all 17194
spec 931 127 2282
spec 17195 17 17196
spec 17181 1 17197
imp 303 14031
all 17199
imp 915 869
imp 13444 17201
spec 919 1 2282
spec 918 5 17203
spec 17202 127 17204
mp 295 17205 2282
imp 621 898
all 17207
imp 17141 17175
spec 934 127 2282
spec 17209 5 17210
mp 17208 17211 2282
mp 17200 17206 17212
mp 14033 17198 17213
mp 17169 2282 2282
intro 17215
intro 17216
mp 17172 17214 17217
intro 17218
dne 17219
mp 939 17220 2282
mp 303 14265 17221
mp 295 17222 2282
intro 17223
intro 17224
gen 17225
intro 17226
mp 943 2282 14251
intro 17228
dne 17229
mp 869 17227 17230
intro 17231
mp 915 2282 2282
intro 17233
intro 17234
mp 943 2282 17235
intro 17236
dne 17237
mp 915 17232 17238
intro 17239
mp 944 17240 2282
intro 17241
mp 946 17168 17242
intro 17243
gen 17244
gen 17245
gen 17246
mp 952 17122 17247
intro 17248
gen 14269
intro 17250
gen 17251
gen 17252
mp 935 17249 17253
intro 17254
imp 855 295
imp 295 855
imp 17257 89
imp 17256 17258
spec 14043 1 14056
mp 923 17260 2282
mp 17256 2282 2282
intro 17262
intro 17263
mp 17259 17261 17264
intro 17265
dne 17266
subst 267 69 2418 11350 2282
mp 855 17267 17268
intro 17269
mp 924 2282 17270
spec 13449 17 13451
mp 295 17272 2282
subst 267 2418 69 13965 17273
intro 17274
mp 925 17271 17275
intro 17276
intro 17277
gen 17278
gen 17279
gen 17280
mp 932 17255 17281
intro 17282
= 70 547
imp 17284 89
all 17285
imp 17286 89
imp 3289 267
imp 17287 17288
spec 283 127 13793
spec 17289 17 17290
mp 498 17291 2282
mp 608 17292 2282
mp 303 14265 17293
mp 295 17294 2282
intro 17295
intro 17296
gen 17297
intro 17298
intro 17299
gen 17300
gen 17301
gen 17302
mp 920 17283 17303
intro 17304
= 59 163
imp 17306 89
all 17307
imp 17308 89
imp 303 877
imp 295 17310
all 17311
imp 17312 89
imp 873 17313
imp 17314 89
imp 17315 89
imp 97 17316
imp 17317 89
= 55 127
imp 17319 89
all 17320
imp 17321 89
imp 498 877
imp 303 17323
all 17324
imp 17325 89
imp 17322 17326
imp 17327 89
imp 17328 89
imp 873 17329
imp 17330 89
* 142 51
= 59 17332
imp 17333 89
all 17334
imp 17335 89
imp 939 17336
imp 14047 17337
imp 17331 17338
= 55 142
imp 17340 89
all 17341
imp 17342 89
imp 621 877
imp 498 17344
all 17345
imp 17346 89
imp 17343 17347
imp 17348 89
imp 17349 89
imp 17322 17350
imp 17351 89
= 59 9151
imp 17353 89
all 17354
imp 17355 89
imp 850 17356
imp 855 17357
imp 17352 17358
all 17359
imp 831 498
imp 621 17361
all 17362
imp 17363 89
imp 822 17364
imp 17365 89
imp 17366 89
imp 826 17367
imp 17368 89
imp 845 855
imp 850 17370
imp 17369 17371
all 17372
all 17373
spec 862 1 2282
spec 861 5 17375
spec 17374 51 17376
spec 17360 17 17377
spec 17339 1 17378
spec 888 1 2282
spec 887 5 17380
mp 900 17381 2282
mp 17318 17379 17382
= 2436 70
spec 17307 17 2282
subst 13836 70 2436 11202 13838
mp 17384 17385 17386
intro 17387
mp 17309 17383 17388
mp 904 17389 2282
subst 267 9151 17 9967 17390
intro 17391
mp 905 2282 17392
imp 13790 13983
spec 895 17 13450
spec 17394 5 17395
mp 303 17396 2282
intro 17397
mp 906 17393 17398
intro 17399
intro 17400
gen 17401
gen 17402
gen 17403
mp 913 17305 17404
intro 17405
= 583 646
imp 17407 89
all 17408
imp 17409 89
* 127 64
= 17411 69
spec 17408 64 2282
* 142 2418
= 17414 1
* 272 5
* 581 17
= 17417 2436
refl 17416
law 17419
subst 17418 272 17 2282 17420
= 1 17417
spec 4277 5 4283
subst 17422 17416 17411 17423 17420
subst 17415 17416 69 17421 17424
mp 17412 17413 17425
intro 17426
mp 17410 2282 17427
intro 17428
gen 17429
mp 275 2282 17430
intro 17431
dne 17432
intro 17433
gen 17434
gen 17435
gen 17436
mp 897 17406 17437
intro 17438
spec 97 5 2282
mp 873 2282 17440
mp 97 2282 15003
spec 865 1 2282
spec 864 51 17443
mp 308 17444 14267
intro 17445
intro 17446
gen 17447
mp 880 17442 17448
intro 17449
mp 883 17441 17450
intro 17451
intro 17452
gen 17453
gen 17454
mp 889 17439 17455
intro 17456
gen 17080
gen 17458
mp 866 17457 17459
intro 17460
= 59 3055
imp 17462 89
all 17463
imp 17464 89
= 59 1842
imp 17466 89
all 17467
imp 17468 89
* 142 1590
= 59 17470
imp 17471 89
all 17472
imp 17473 89
= 59 5740
imp 17475 89
all 17476
imp 17477 89
imp 17478 295
imp 17474 17479
all 17480
imp 17481 89
imp 17469 17482
imp 17483 89
imp 17484 89
imp 17465 17485
imp 17486 89
imp 17487 89
all 17488
* 547 1735
= 59 17490
imp 17491 89
all 17492
imp 17493 89
imp 17494 499
all 17495
imp 17496 89
imp 295 17497
imp 17498 89
imp 17499 89
imp 17474 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
spec 802 4260 2282
spec 17505 9765 17506
= 70 3197
imp 17508 89
all 17509
imp 17510 89
= 272 1842
imp 17512 89
all 17513
imp 17514 89
= 272 3055
imp 17516 89
all 17517
imp 17518 89
mp 17484 2282 2282
intro 17520
intro 17521
mp 17486 2282 17522
intro 17523
dne 17524
mp 17481 2282 2282
intro 17526
intro 17527
mp 17483 17525 17528
intro 17529
dne 17530
spec 17480 17 17531
= 841 841
spec 17517 547 2282
refl 841
law 17535
mp 17533 17534 17536
intro 17537
mp 17519 17532 17538
= 846 846
spec 17513 142 2282
refl 846
law 17542
mp 17540 17541 17543
intro 17544
mp 17515 17539 17545
= 272 8980
imp 17547 89
all 17548
imp 17549 89
= 70 8980
imp 17551 89
all 17552
imp 17553 89
imp 280 13805
imp 608 17555
imp 267 3289
imp 17139 17557
all 17558
spec 284 17 2282
spec 17559 5 17560
spec 17556 3197 17561
= 272 5740
imp 17563 89
all 17564
imp 17565 89
= 272 17470
imp 17567 89
all 17568
imp 17569 89
= 59 5767
imp 17571 89
all 17572
imp 17573 89
imp 17574 303
imp 17494 17575
= 70 5740
imp 17577 89
all 17578
imp 17579 89
all 17576
imp 17581 89
imp 17580 17582
= 70 17470
imp 17584 89
all 17585
imp 17586 89
imp 17583 89
imp 17588 89
imp 17587 17589
mp 17588 2282 2282
intro 17591
intro 17592
mp 17590 2282 17593
intro 17594
dne 17595
mp 17581 2282 2282
intro 17597
intro 17598
mp 17583 17596 17599
intro 17600
dne 17601
spec 17576 17 17602
mp 17570 17603 2282
mp 17566 17604 2282
mp 276 17562 17605
= 59 8997
imp 17607 89
all 17608
imp 17609 89
= 16980 548
imp 17611 89
all 17612
imp 17613 89
imp 267 17614
* 14511 1
= 17616 9619
imp 17617 89
all 17618
imp 17619 89
imp 267 17620
all 17621
spec 811 127 2282
spec 17622 1 17623
spec 17615 142 17624
imp 7572 831
imp 10816 17626
= 550 827
imp 17628 89
all 17629
imp 17630 89
all 17627
imp 17632 89
imp 17631 17633
= 550 1590
imp 17635 89
all 17636
imp 17637 89
imp 17634 89
imp 17639 89
imp 17638 17640
mp 17639 2282 2282
intro 17642
intro 17643
mp 17641 2282 17644
intro 17645
dne 17646
mp 17632 2282 2282
intro 17648
intro 17649
mp 17634 17647 17650
intro 17651
dne 17652
spec 17627 1 17653
= 4275 17470
imp 17655 89
all 17656
imp 17657 89
imp 14476 89
imp 17614 267
imp 17659 17660
imp 14505 89
imp 17620 267
imp 17662 17663
all 17664
spec 817 127 2282
spec 17665 1 17666
spec 17661 827 17667
mp 14449 17668 2282
subst 14619 272 5 2282 3846
mp 17587 2282 2282
intro 17671
intro 17672
mp 17590 2282 17673
intro 17674
dne 17675
subst 17494 5 272 17670 17676
mp 17658 17669 17677
mp 7572 17654 17678
= 4275 5740
imp 17680 89
all 17681
imp 17682 89
spec 17661 547 17667
mp 14449 17684 2282
mp 17580 2282 2282
intro 17686
intro 17687
mp 17583 17596 17688
intro 17689
dne 17690
subst 17574 5 272 17670 17691
mp 17683 17685 17692
mp 831 17679 17693
mp 621 17625 17694
subst 17610 272 5 2282 17695
mp 17554 17606 17696
mp 17550 2282 17697
intro 17698
gen 17699
mp 279 17546 17700
intro 17701
dne 17702
mp 17511 2282 17703
intro 17704
gen 17705
mp 17489 17507 17706
intro 17707
dne 17708
mp 855 2282 17709
intro 17710
= 1 851
= 2002 0
spec 49 17 2282
subst 17713 0 5 2567 17714
refl 2418
law 17716
subst 17712 2418 0 17715 17717
spec 102 1 2282
subst 267 0 2418 17718 17719
mp 855 2282 17720
intro 17721
mp 1013 17711 17722
intro 17723
dne 17724
intro 17725
intro 17726
intro 17727
gen 17728
gen 17729
gen 17730
gen 17731
gen 17732
mp 863 17461 17733
intro 17734
spec 274 1 2282
mp 14449 16948 2282
* 163 208
= 17738 235
* 161 208
= 17740 16965
= 161 127
imp 17741 17742
* 2082 208
= 17744 236
= 2082 5
imp 17745 17746
all 17747
spec 244 163 2282
spec 17748 17 17749
spec 17743 1 17750
= 12008 272
* 161 547
= 17753 1
* 701 5
* 13778 17
= 17756 1
spec 9647 17 9648
subst 17757 161 846 17758 2282
= 1 17756
* 8980 17
= 17761 1
* 127 4260
* 142 841
= 17764 1
* 9765 142
spec 11998 142 11999
* 163 142
= 17753 4080
refl 17768
law 17770
subst 17769 163 9765 10488 17771
= 1 17753
spec 12010 142 12011
subst 17773 17768 17763 17774 17771
subst 17765 17768 17766 17772 17775
subst 17765 17766 9788 17767 17776
* 127 581
* 142 14161
= 17779 583
refl 17778
law 17781
subst 17780 581 4260 17006 17782
= 9616 9664
spec 4281 142 4282
spec 17784 5 17785
subst 17762 17778 17763 17783 17786
subst 17762 17763 9788 17777 17787
= 17756 2436
refl 17755
law 17790
subst 17789 701 3197 16987 17791
subst 17757 11235 9788 17788 17792
subst 17760 17755 9788 17793 17791
subst 17754 17766 9788 17767 17772
subst 17754 9788 17755 17794 17795
subst 17754 17755 846 17759 17796
subst 17752 142 208 2282 17797
mp 17739 17751 17798
mp 14448 2282 17799
intro 17800
gen 17801
mp 16947 17737 17802
intro 17803
dne 17804
mp 264 17736 17805
intro 17806
mp 276 2282 17807
intro 17808
gen 17809
mp 807 2282 17810
intro 17811
dne 17812
intro 17813
intro 17814
gen 17815
gen 17816
gen 17817
mp 818 17735 17818
intro 17819
= 10466 161
imp 17821 89
all 17822
imp 17823 89
spec 17822 1 2282
= 17755 1
* 142 163
= 17827 583
refl 11487
law 17829
subst 17828 70 5 2282 17830
= 1 17827
= 17827 1
* 127 2436
* 142 9765
= 17835 1
* 1 646
* 5 701
= 17838 59
refl 17837
law 17840
subst 17839 646 851 10160 17841
* 2002 17
spec 4263 17 4264
* 272 17
* 581 127
= 17846 2002
refl 17845
law 17848
subst 17847 272 2002 4270 17849
= 1 17846
spec 4277 17 4283
subst 17851 17845 17834 17852 17849
subst 17836 17845 17843 17850 17853
subst 17836 17843 17837 17844 17854
subst 17836 17837 9767 17842 17855
subst 17828 70 2436 11202 17830
subst 17833 17834 9767 17856 17857
subst 17832 11487 9767 17858 17830
= 11235 1
* 17 2002
= 17763 1
* 2436 127
spec 11194 127 11195
* 70 127
= 17768 4267
refl 17865
law 17867
subst 17866 70 2436 11202 17868
= 1 17768
spec 2447 127 11207
subst 17870 17865 17861 17871 17868
subst 17862 17865 17863 17869 17872
subst 17862 17863 9767 17864 17873
= 17778 272
refl 11215
law 17876
subst 17875 272 2002 4270 17877
spec 10006 1 10009
subst 17860 11215 17861 17878 17879
subst 17860 17861 9767 17874 17880
= 17755 64
refl 804
law 17883
subst 17882 646 851 10160 17884
subst 17826 10091 9767 17881 17885
subst 17826 9767 11487 17859 17886
subst 17826 11487 163 17831 17887
mp 805 17825 17888
intro 17889
mp 17824 2282 17890
intro 17891
gen 17892
mp 266 2282 17893
intro 17894
dne 17895
intro 17896
gen 17897
gen 17898
gen 17899
mp 812 17820 17900
intro 17901
imp 621 499
all 17903
imp 17904 89
imp 295 17905
imp 17906 89
imp 17907 89
imp 498 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
imp 10779 17913
imp 8598 797
all 17915
spec 800 5 2282
spec 17916 5 17917
spec 17914 1 17918
mp 7385 17919 7387
gen 17920
gen 17921
mp 803 17902 17922
intro 17923
= 25 410
imp 17925 89
all 17926
imp 17927 89
imp 17928 797
all 17929
all 17930
imp 800 17931
all 17932
= 25 0
imp 17934 89
all 17935
imp 17936 89
imp 17937 797
all 17938
all 17939
ind 800
imp 303 393
all 17942
imp 17943 89
imp 92 17944
imp 17945 89
imp 17946 89
imp 295 17947
imp 17948 89
spec 795 1 2282
imp 303 303
imp 295 17951
all 17952
imp 17953 89
imp 17091 17954
imp 17955 89
imp 17956 89
imp 267 17957
imp 17958 89
spec 391 5 2282
mp 17937 17960 2282
subst 472 5 0 17961 2566
spec 401 1 2282
subst 17959 0 5 17962 17963
mp 17949 17950 17964
intro 17965
intro 17966
gen 17967
gen 17968
mp 17940 17941 17969
imp 447 310
= 454 17
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 432 17976
imp 17977 89
imp 453 17978
imp 17979 89
imp 17971 17980
imp 17981 89
imp 17982 89
all 17983
spec 493 1 2282
spec 492 5 17985
imp 784 89
all 17987
imp 17988 89
imp 638 89
all 17990
imp 7653 797
imp 7787 797
all 17993
spec 17994 1 2282
spec 17992 17 17995
spec 322 127 10968
= 128 674
imp 17998 89
all 17999
imp 18000 89
spec 11657 410 11658
mp 17979 2282 2282
intro 18003
intro 18004
mp 17981 2282 18005
intro 18006
dne 18007
mp 453 18008 14698
mp 432 2282 2282
intro 18010
intro 18011
mp 17977 18009 18012
intro 18013
dne 18014
mp 432 18002 18015
mp 18001 18016 2282
mp 10757 17997 18017
mp 1464 17996 18018
imp 831 622
all 18020
imp 18021 89
imp 498 18022
imp 18023 89
imp 18024 89
imp 621 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
spec 18028 1 2282
= 17 127
imp 14476 18032
+ 550 127
= 18034 142
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 700 18039
imp 18040 89
imp 7519 18041
imp 18042 89
imp 18033 18043
imp 18044 89
imp 831 295
imp 498 18046
all 18047
imp 18048 89
imp 621 18049
imp 18050 89
imp 18051 89
imp 303 18052
imp 18053 89
imp 18054 18027
imp 18045 18055
= 5 142
imp 14505 18057
+ 9625 17
= 18059 547
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 1728 18064
imp 18065 89
imp 7568 18066
imp 18067 89
imp 18058 18068
imp 18069 89
imp 7572 295
imp 303 18071
all 18072
imp 18073 89
imp 831 18074
imp 18075 89
imp 18076 89
imp 295 18077
imp 18078 89
imp 7572 18046
all 18080
imp 18081 89
imp 621 18082
imp 18083 89
imp 18084 89
imp 831 18085
imp 18086 89
imp 18079 18087
imp 18070 18088
all 18089
= 827 0
imp 18091 755
+ 12283 17
= 18093 127
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 1955 18098
imp 18099 89
imp 10812 18100
imp 18101 89
imp 18092 18102
imp 18103 89
imp 10816 295
imp 303 18105
all 18106
imp 18107 89
imp 7572 18108
imp 18109 89
imp 18110 89
imp 295 18111
imp 18112 89
imp 10816 508
all 18114
imp 18115 89
imp 303 18116
imp 18117 89
imp 18118 89
imp 7572 18119
imp 18120 89
imp 18113 18121
imp 18104 18122
all 18123
all 18124
spec 789 127 2282
spec 18125 17 18126
spec 18090 5 18127
spec 18056 1 18128
mp 776 18129 2282
mp 638 18130 2282
mp 784 18031 18131
intro 18132
mp 18030 2282 18133
intro 18134
gen 18135
mp 17991 18019 18136
intro 18137
dne 18138
mp 17989 2282 18139
intro 18140
gen 18141
mp 17984 17986 18142
intro 18143
dne 18144
mp 797 2282 18145
intro 18146
subst 17959 0 5 2567 17963
mp 17949 17950 18148
intro 18149
mp 797 2282 18150
intro 18151
mp 1013 18147 18152
intro 18153
dne 18154
intro 18155
gen 18156
gen 18157
intro 18158
gen 18159
mp 17933 17970 18160
mp 801 17924 18161
intro 18162
imp 621 18046
all 18164
imp 18165 89
imp 621 18166
imp 18167 89
imp 18168 89
imp 498 18169
imp 18170 89
imp 18171 18027
imp 831 499
all 18173
imp 18174 89
imp 295 18175
imp 18176 89
imp 18177 89
imp 621 18178
imp 18179 89
imp 303 18046
all 18181
imp 18182 89
imp 621 18183
imp 18184 89
imp 18185 89
imp 295 18186
imp 18187 89
imp 18180 18188
all 18189
spec 519 17 2282
spec 18190 127 18191
spec 18172 1 18192
+ 142 550
= 559 18194
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
+ 142 9619
+ 547 9625
= 18202 18203
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 18054 18171
imp 18210 18211
+ 547 14769
+ 127 12283
= 18213 18214
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
all 18219
imp 18220 89
imp 621 18071
all 18222
imp 18223 89
imp 831 18224
imp 18225 89
imp 18226 89
imp 498 18227
imp 18228 89
imp 18229 18079
imp 18221 18230
all 18231
+ 142 12294
+ 127 12316
= 18233 18234
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
all 18239
imp 18240 89
imp 498 18105
all 18242
imp 18243 89
imp 7572 18244
imp 18245 89
imp 18246 89
imp 303 18247
imp 18248 89
imp 18249 18113
imp 18241 18250
all 18251
all 18252
spec 643 127 2282
spec 18253 5 18254
spec 18232 17 18255
spec 18212 1 18256
imp 14476 448
+ 550 5
= 18259 142
imp 18260 89
all 18261
imp 18262 89
imp 18263 89
imp 710 18264
imp 18265 89
imp 7519 18266
imp 18267 89
imp 18258 18268
imp 18269 89
+ 17 9619
= 18271 18203
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
imp 18270 18278
imp 471 10926
= 478 547
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
imp 299 18285
imp 18286 89
imp 477 18287
imp 18288 89
imp 18280 18289
imp 18290 89
+ 827 272
= 535 18292
imp 18293 89
all 18294
imp 18295 89
imp 18296 89
all 18297
imp 18298 89
imp 18291 18299
all 18300
spec 752 17 2282
spec 18301 127 18302
spec 18279 5 18303
mp 776 18304 2282
mp 18201 18257 18305
mp 638 18306 2282
mp 630 18193 18307
intro 18308
intro 18309
gen 18310
gen 18311
gen 18312
gen 18313
mp 790 18163 18314
intro 18315
imp 1266 89
all 18317
imp 14595 89
all 18319
imp 18320 89
imp 477 18321
imp 18322 89
imp 664 18323
imp 18324 89
imp 18325 89
all 18326
imp 18327 89
spec 672 17 2282
spec 18328 5 18329
+ 547 583
= 582 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
spec 18336 1 2282
+ 5 70
* 17 0
+ 127 18341
= 18340 18342
spec 744 0 2282
= 535 1
+ 163 17
= 18346 1
* 127 0
+ 142 18348
= 1 18349
= 18349 1
= 18349 143
mul0 17
law 18353
refl 18342
law 18355
subst 18352 18341 0 18354 18356
subst 18351 4068 127 10124 18357
subst 18350 18342 127 18358 18356
= 5 127
imp 447 18360
+ 272 17
= 18362 142
imp 18363 89
all 18364
imp 18365 89
imp 18366 89
imp 1785 18367
imp 18368 89
imp 453 18369
imp 18370 89
imp 18361 18371
imp 18372 89
imp 14709 89
imp 754 10926
+ 583 5
= 18376 547
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 345 18381
imp 18382 89
imp 760 18383
imp 18384 89
imp 18375 18385
imp 18386 89
imp 18387 1256
imp 18374 18388
= 14577 827
imp 18390 89
imp 8892 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 7519 18396
imp 18397 89
imp 14576 18398
imp 18399 89
imp 14476 8229
= 18259 827
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
imp 710 18406
imp 18407 89
imp 7519 18408
imp 18409 89
imp 18401 18410
imp 18411 89
imp 18412 712
imp 18400 18413
all 18414
= 647 1590
imp 18416 89
imp 345 18417
imp 18418 89
imp 18419 89
all 18420
imp 18421 89
imp 453 18422
imp 18423 89
imp 645 18424
imp 18425 89
imp 447 7987
= 454 1590
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 432 18432
imp 18433 89
imp 453 18434
imp 18435 89
imp 18427 18436
imp 18437 89
= 433 827
imp 18438 18439
imp 18426 18440
all 18441
all 18442
spec 740 127 2282
spec 18443 17 18444
spec 18415 1 18445
spec 18389 5 18446
mp 1266 18447 2282
mp 18373 18448 2282
subst 18347 127 18342 18359 18449
+ 2436 5
= 1 18346
= 18346 42
refl 478
law 18454
subst 18453 70 2436 11202 18455
subst 18452 478 18451 18456 18455
+ 5 2436
spec 8473 2436 8474
= 535 25
refl 18340
law 18461
subst 18460 70 2436 11202 18462
subst 18345 18458 18451 18459 18463
subst 18345 18451 478 18457 18464
subst 18345 478 18342 18450 18465
mp 18343 18344 18466
intro 18467
mp 746 18339 18468
intro 18469
mp 18338 2282 18470
intro 18471
gen 18472
mp 18318 18330 18473
intro 18474
dne 18475
intro 18476
gen 18477
gen 18478
gen 18479
mp 753 18316 18480
intro 18481
imp 754 447
= 15738 547
imp 18484 89
imp 710 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
imp 760 18490
imp 18491 89
imp 18483 18492
imp 18493 89
imp 18387 651
imp 18494 18495
imp 760 18496
imp 18412 715
imp 18400 18498
imp 7519 18499
all 18500
imp 18439 89
imp 432 18502
imp 18503 89
imp 18438 18504
imp 18426 18505
imp 453 18506
all 18507
all 18508
spec 734 127 2282
spec 18509 17 18510
spec 18501 5 18511
spec 18497 1 18512
mp 453 18513 14698
mp 658 18514 2282
mp 465 18515 2282
mp 434 2282 2282
intro 18517
intro 18518
mp 436 18516 18519
intro 18520
dne 18521
mp 434 2282 18522
intro 18523
= 1525 1
mp 449 2282 2282
intro 18526
intro 18527
mp 464 2282 18528
intro 18529
dne 18530
mp 447 18531 2282
spec 3 1 2282
= 1525 13
= 646 2436
subst 18535 17 0 2282 13832
subst 15801 14641 0 14656 18536
refl 433
law 18538
subst 18534 69 0 18537 18539
subst 18525 2 1 18533 18540
subst 18525 1 127 18532 18541
mp 434 2282 18542
intro 18543
mp 813 18524 18544
intro 18545
dne 18546
intro 18547
intro 18548
gen 18549
gen 18550
gen 18551
gen 18552
mp 741 18482 18553
intro 18554
mp 453 14685 2282
= 1525 142
imp 18557 89
imp 764 18558
imp 18559 89
= 765 547
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
imp 764 18565
imp 18566 89
imp 700 18562
imp 18568 89
+ 13778 1
= 18570 827
imp 18571 89
imp 8892 18572
imp 18573 89
imp 755 89
imp 3031 18575
= 14491 827
imp 18577 89
imp 8892 18578
imp 18579 89
= 142 5
imp 18581 718
imp 18582 89
imp 18580 18583
imp 14731 18584
spec 14758 1 14818
spec 18585 17 18586
mp 14722 18587 2282
mp 18569 18588 2282
mp 755 2282 2282
intro 18590
intro 18591
mp 18576 18589 18592
intro 18593
dne 18594
subst 18574 5 17 18595 2282
intro 18596
mp 700 2282 2282
mp 18561 18598 2282
intro 18599
mp 18569 18597 18600
mp 706 2282 18601
intro 18602
gen 18603
mp 18563 2282 18604
intro 18605
dne 18606
intro 18607
mp 18564 2282 2282
intro 18609
intro 18610
mp 18566 2282 18611
intro 18612
dne 18613
mp 18564 18608 18614
intro 18615
mp 764 2282 2282
intro 18617
intro 18618
mp 18566 2282 18619
intro 18620
dne 18621
mp 764 18616 18622
intro 18623
imp 754 18057
imp 760 18567
imp 18626 89
imp 18625 18627
mp 18626 2282 2282
intro 18629
intro 18630
mp 18628 2282 18631
intro 18632
dne 18633
mp 760 18634 2282
mp 18567 18624 18635
intro 18636
mp 648 18637 14859
intro 18638
mp 345 18639 14867
intro 18640
mp 651 18641 2282
mp 18560 2282 18642
intro 18643
gen 18644
mp 653 18556 18645
intro 18646
dne 18647
intro 18648
intro 18649
intro 18650
gen 18651
gen 18652
gen 18653
gen 18654
mp 735 18555 18655
intro 18656
= 547 208
imp 18658 89
all 18659
spec 403 142 2282
imp 5291 256
imp 8669 18662
spec 2557 183 2558
spec 18663 142 18664
imp 112 408
spec 190 0 2282
spec 18666 17 18667
mp 14691 18668 14693
mp 8665 18665 18669
intro 18598
intro 18671
mp 705 2282 18672
intro 18673
dne 18674
mp 700 18670 18675
mp 7519 18661 18676
= 142 17
imp 716 89
imp 18678 18679
imp 18680 89
= 675 6
imp 18682 89
all 18683
imp 18684 89
* 208 142
+ 18686 127
= 18687 827
imp 18688 89
imp 18685 18689
imp 18690 89
* 208 17
+ 18692 5
= 18693 827
imp 18694 89
imp 188 18695
imp 18696 89
imp 7077 13301
imp 6928 18698
spec 229 142 2282
spec 18699 17 18700
+ 10714 17
= 18702 1590
+ 58 142
= 18704 1590
imp 18705 1464
imp 18703 18706
imp 15616 18707
= 675 410
imp 18709 89
all 18710
imp 18711 89
+ 11941 127
= 18713 1735
+ 12450 547
= 18715 1735
imp 18716 219
imp 18714 18717
imp 18712 18718
all 18719
= 2609 674
imp 18721 89
all 18722
imp 18723 89
+ 2766 142
= 18725 1768
= 1633 1768
imp 18727 219
imp 18726 18728
imp 18724 18729
all 18730
all 18731
= 682 2956
= 685 2956
imp 18734 219
imp 18733 18735
imp 680 18736
all 18737
all 18738
all 18739
all 18740
spec 694 827 2282
spec 18741 1 18742
spec 8348 5 18743
spec 18732 127 18744
spec 18720 17 18745
spec 18708 142 18746
mp 188 18747 2282
mp 18694 18748 2282
mp 18688 18749 2282
mp 15780 18701 18750
= 2609 183
imp 18752 89
all 18753
imp 18754 89
+ 8492 142
= 18756 1590
+ 58 17
= 18758 1590
imp 18759 7077
imp 18757 18760
imp 18755 18761
= 3687 410
imp 18763 89
all 18764
imp 18765 89
+ 11941 547
= 18767 1735
+ 12450 127
= 18769 1735
imp 18770 219
imp 18768 18771
imp 18766 18772
all 18773
= 6374 674
imp 18775 89
all 18776
imp 18777 89
+ 2766 827
= 18779 1768
imp 18780 18728
imp 18778 18781
all 18782
all 18783
spec 8348 127 18743
spec 18784 5 18785
spec 18774 142 18786
spec 18762 17 18787
mp 18685 18788 2282
mp 18688 18789 2282
mp 18694 18790 2282
mp 8602 18751 18791
mp 18678 2282 18792
+ 18686 5
= 18687 18794
= 8262 42
imp 18796 18678
spec 8269 5 8270
spec 18797 18686 18798
= 18756 1
= 18702 18758
subst 8229 142 17 18792 8231
refl 18693
law 18803
subst 18801 17 142 18802 18804
= 1 18702
subst 18806 18693 827 2282 18804
subst 6415 18693 18794 18805 18807
subst 18800 827 18794 18808 2282
mp 18795 18799 18809
mp 716 18793 18810
intro 18811
intro 18812
mp 18694 2282 2282
intro 18814
intro 18815
mp 18696 2282 18816
intro 18817
dne 18818
mp 18694 18813 18819
intro 18820
mp 188 2282 2282
intro 18822
intro 18823
mp 18696 2282 18824
intro 18825
dne 18826
mp 188 18821 18827
intro 18828
+ 2002 17
= 18830 1590
imp 18831 89
imp 5281 18832
imp 18833 89
subst 18834 547 208 2282 2282
mp 18697 18829 18835
intro 18836
mp 18688 2282 2282
intro 18838
intro 18839
mp 18690 2282 18840
intro 18841
dne 18842
mp 18688 18837 18843
intro 18844
mp 18685 2282 2282
intro 18846
intro 18847
mp 18690 2282 18848
intro 18849
dne 18850
mp 18685 18845 18851
intro 18852
+ 4080 142
= 18854 1590
imp 18855 89
imp 15453 18856
imp 18857 89
subst 18858 547 208 2282 2282
mp 18691 18853 18859
mp 18681 2282 18860
intro 18861
gen 18862
mp 18660 18677 18863
intro 18864
dne 18865
intro 18866
intro 18867
gen 18868
gen 18869
gen 18870
gen 18871
gen 18872
gen 18873
mp 728 18657 18874
intro 18875
s 8273
+ 18877 1
= 18878 8273
imp 18879 89
all 18880
imp 18881 89
spec 196 682 2282
+ 8292 1
= 18884 8273
imp 18885 89
all 18886
imp 18887 89
= 18878 8292
imp 18889 89
all 18890
imp 18891 89
+ 5452 547
s 18893
+ 18894 1
+ 15524 142
= 18895 18896
imp 18897 89
all 18898
imp 18899 89
+ 18896 1
= 18901 5
imp 18902 89
all 18903
imp 18904 89
= 18895 5
imp 18906 89
all 18907
imp 18908 89
imp 18905 18909
imp 18900 18910
* 3297 142
+ 18912 827
s 18913
+ 18914 1
= 18915 17
imp 18916 89
all 18917
imp 18918 89
= 18915 5
imp 18920 89
all 18921
imp 18922 89
imp 123 18923
imp 18919 18924
all 18925
s 682
spec 140 18927 2282
spec 18926 685 18928
spec 18911 682 18929
+ 5083 676
+ 18931 1
= 18932 8292
imp 18933 89
all 18934
imp 18935 89
= 18878 18931
imp 18937 89
all 18938
imp 18939 89
+ 5452 1834
= 18895 18941
imp 18942 89
all 18943
imp 18944 89
+ 18941 1
= 18946 5
imp 18947 89
all 18948
imp 18949 89
imp 18950 18909
imp 18945 18951
+ 681 674
spec 18926 18953 18928
spec 18952 685 18954
+ 5083 674
+ 18956 1
= 18957 18931
imp 18958 89
all 18959
imp 18960 89
= 18878 18956
imp 18962 89
all 18963
imp 18964 89
+ 5452 676
= 18895 18966
imp 18967 89
all 18968
imp 18969 89
+ 18966 1
= 18971 5
imp 18972 89
all 18973
imp 18974 89
imp 18975 18909
imp 18970 18976
+ 681 410
spec 18926 18978 18928
spec 18977 18953 18979
= 18927 18978
= 18877 1
imp 18982 18909
spec 125 18927 2282
spec 18983 18978 18984
= 1 18956
addS 681 127
law 18987
refl 18978
law 18989
subst 18986 18978 18927 18988 18990
mp 18981 18985 18991
mp 18965 18980 18992
= 15512 5083
imp 18994 89
all 18995
imp 18996 89
+ 5452 1
= 18998 5452
imp 18999 89
all 19000
imp 19001 89
+ 5452 5
= 18971 19003
imp 19004 89
all 19005
imp 19006 89
imp 15453 19007
imp 19002 19008
+ 18912 1
= 19010 18912
imp 19011 89
all 19012
imp 19013 89
+ 18912 17
+ 19015 1
+ 18912 5
= 19016 19017
imp 19018 89
all 19019
imp 19020 89
imp 123 19021
imp 19014 19022
all 19023
+ 6488 1
= 19025 127
imp 19026 89
all 19027
imp 19028 89
+ 6488 17
+ 19030 1
= 19031 150
imp 19032 89
all 19033
imp 19034 89
imp 123 19035
imp 19029 19036
all 19037
all 19038
spec 159 681 2282
spec 19039 681 19040
spec 19024 410 19041
spec 19009 674 19042
spec 107 681 2282
mp 18997 19043 19044
mp 680 19045 2282
mp 18961 18993 19046
mp 18940 18955 19047
+ 1975 1
= 19049 8292
imp 19050 89
all 19051
imp 19052 89
= 18932 1975
imp 19054 89
all 19055
imp 19056 89
= 18946 15524
imp 19058 89
all 19059
imp 19060 89
= 15525 5
imp 19062 89
all 19063
imp 19064 89
imp 19065 18950
imp 19061 19066
+ 18912 3297
+ 19068 1
= 19069 17
imp 19070 89
all 19071
imp 19072 89
= 19069 5
imp 19074 89
all 19075
imp 19076 89
imp 123 19077
imp 19073 19078
all 19079
spec 140 18953 2282
spec 19080 684 19081
spec 19067 685 19082
* 676 183
+ 19084 1
= 19085 1975
imp 19086 89
all 19087
imp 19088 89
= 18932 19084
imp 19090 89
all 19091
imp 19092 89
* 1834 410
= 18946 19094
imp 19095 89
all 19096
imp 19097 89
+ 19094 1
= 19099 5
imp 19100 89
all 19101
imp 19102 89
imp 19103 18950
imp 19098 19104
* 674 6
spec 19080 19106 19081
spec 19105 684 19107
= 18953 19106
= 18931 1
imp 19110 18950
spec 125 18953 2282
spec 19111 19106 19112
= 1 19084
mulS 674 5
law 19115
refl 19106
law 19117
subst 19114 19106 18953 19116 19118
mp 19109 19113 19119
mp 19093 19108 19120
= 19099 2128
imp 19122 89
all 19123
imp 19124 89
imp 5281 19125
imp 5451 19126
= 6374 3297
imp 19128 89
all 19129
imp 19130 89
= 16425 3298
imp 19132 89
all 19133
imp 19134 89
imp 123 19135
imp 19131 19136
all 19137
= 6387 127
imp 19139 89
all 19140
imp 19141 89
* 3362 17
+ 19143 1
= 19144 163
imp 19145 89
all 19146
imp 19147 89
imp 123 19148
imp 19142 19149
all 19150
all 19151
spec 172 674 2282
spec 19152 674 19153
spec 19138 6 19154
spec 19127 1 19155
mp 5447 19156 5485
mp 201 19157 2282
mp 19089 19121 19158
mp 19057 19083 19159
= 685 685
spec 19051 17 2282
mp 19161 19162 8406
intro 19163
mp 19053 19160 19164
mp 18936 19048 19165
mp 18892 18930 19166
= 685 682
= 8292 1
imp 19169 18905
spec 125 685 2282
spec 19170 682 19171
= 1 8273
refl 682
law 19174
subst 19173 682 547 2282 19175
subst 19169 547 682 19176 2282
mp 19168 19172 19177
mp 18888 19167 19178
mp 18882 18883 19179
intro 19180
spec 358 1 2282
spec 357 5 19182
mp 2230 19183 2282
mp 201 19181 19184
intro 19185
dne 19186
intro 19187
intro 19188
intro 19189
gen 19190
gen 19191
gen 19192
gen 19193
gen 19194
gen 19195
mp 695 18876 19196
intro 19197
= 433 142
imp 19199 89
imp 432 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 256 19208
spec 445 5 2282
spec 19209 1 19210
mp 256 19211 15087
imp 18318 89
imp 715 89
all 19214
imp 19215 89
imp 760 19216
imp 19217 89
imp 14452 19218
imp 19219 89
imp 19220 89
all 19221
imp 19222 89
spec 19221 5 2282
imp 651 18494
imp 715 18400
all 19226
imp 18504 18426
all 19228
all 19229
spec 662 127 2282
spec 19230 17 19231
spec 19227 5 19232
spec 19225 1 19233
mp 437 19234 2282
mp 658 19224 19235
intro 19236
mp 19223 2282 19237
intro 19238
gen 19239
mp 439 2282 19240
intro 19241
dne 19242
mp 19213 2282 19243
intro 19244
gen 19245
mp 442 19212 19246
intro 19247
dne 19248
mp 671 2282 19249
intro 19250
= 0 0
imp 206 19252
* 5 0
+ 19254 1
= 19255 17
imp 19256 89
imp 299 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 256 19262
imp 19263 89
imp 19253 19264
imp 19265 89
spec 669 0 2282
intro 3041
mp 19253 2282 19268
spec 2546 1 2547
mp 256 19270 2282
mp 2544 19271 3033
intro 19272
dne 19273
intro 19274
mp 19263 19269 19275
intro 19276
mp 19266 19267 19277
intro 19278
mp 671 2282 19279
intro 19280
mp 207 19251 19281
intro 19282
dne 19283
gen 19284
gen 19285
mp 673 19198 19286
intro 19287
imp 201 256
imp 13432 19289
spec 2557 208 2558
spec 19290 17 19291
spec 18666 1 18667
mp 112 19293 3029
mp 408 19292 19294
mp 436 2282 18012
intro 19296
dne 19297
mp 432 19295 19298
mp 453 15672 19299
mp 14686 19300 15677
intro 19301
dne 19302
intro 19303
mp 645 2282 19304
spec 652 1 2282
mp 437 19306 2282
intro 19307
intro 19308
mp 655 19305 19309
intro 19310
intro 19311
gen 19312
gen 19313
gen 19314
gen 19315
mp 663 19288 19316
intro 19317
+ 127 69
+ 0 70
= 19319 19320
imp 19321 89
all 19322
imp 19323 89
imp 19324 89
all 19325
imp 19326 89
spec 545 1 2282
spec 544 5 19328
+ 142 69
= 19330 19320
imp 19331 89
all 19332
imp 19333 89
imp 19334 89
all 19335
imp 19336 89
+ 142 70
= 19319 19338
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
all 19343
imp 19344 89
+ 142 163
+ 547 272
= 19346 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
+ 547 163
+ 17 272
= 19355 19356
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
= 19346 19356
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
all 19368
imp 19369 89
imp 19363 19370
imp 19354 19371
+ 547 581
= 19373 593
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
= 19373 584
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 591 19387
imp 19380 19388
all 19389
spec 579 1 2282
spec 578 5 19391
spec 19390 17 19392
spec 19372 0 19393
+ 127 70
= 19330 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
all 19400
imp 19401 89
= 535 19347
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
imp 19363 19409
spec 603 1 2282
spec 602 17 19411
spec 19410 5 19412
+ 547 9619
+ 17 9625
= 19414 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
all 19420
imp 19421 89
imp 19422 19363
imp 17287 19423
= 272 827
imp 19425 89
all 19426
imp 19427 89
+ 127 14769
+ 17 12283
= 19429 19430
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 591
imp 19428 19438
all 19439
spec 613 1 2282
spec 612 127 19441
spec 19440 17 19442
spec 19424 5 19443
mp 627 2282 2282
intro 19445
intro 19446
mp 629 2282 19447
intro 19448
dne 19449
mp 498 2282 2282
intro 19451
intro 19452
mp 626 19450 19453
intro 19454
dne 19455
mp 498 19444 19456
mp 558 19457 2282
mp 19402 19413 19458
mp 19345 19394 19459
spec 616 1 2282
spec 615 17 19461
mp 303 2282 2282
intro 19463
intro 19464
mp 629 2282 19465
intro 19466
dne 19467
mp 303 19462 19468
mp 19337 19460 19469
mp 19327 19329 19470
mp 295 2282 19471
mp 498 2282 19456
imp 831 303
imp 621 19474
all 19475
imp 19476 89
imp 17287 19477
imp 19478 89
imp 19479 89
imp 13790 19480
mp 19479 2282 2282
intro 19482
intro 19483
mp 19481 2282 19484
intro 19485
dne 19486
mp 19476 2282 2282
intro 19488
intro 19489
mp 19478 19487 19490
intro 19491
dne 19492
spec 19475 1 19493
+ 547 69
= 19495 19320
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
all 19500
imp 19501 89
spec 544 127 19328
= 19495 19338
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
+ 827 163
= 19511 19347
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
= 19511 19356
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 19363 19525
imp 19518 19526
+ 1590 581
= 19528 593
imp 19529 89
all 19530
imp 19531 89
imp 19532 89
all 19533
imp 19534 89
= 19528 584
imp 19536 89
all 19537
imp 19538 89
imp 19539 89
all 19540
imp 19541 89
imp 591 19542
imp 19535 19543
all 19544
spec 578 127 19391
spec 19545 17 19546
spec 19527 0 19547
+ 547 70
= 19330 19549
imp 19550 89
all 19551
imp 19552 89
imp 19553 89
all 19554
imp 19555 89
spec 19410 127 19412
= 70 827
imp 19558 89
all 19559
imp 19560 89
= 18213 19430
imp 19562 89
all 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 19363
imp 19561 19569
= 272 1590
imp 19571 89
all 19572
imp 19573 89
+ 127 12294
+ 17 12316
= 19575 19576
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
imp 19583 591
imp 19574 19584
all 19585
spec 612 142 19441
spec 19586 17 19587
spec 19570 127 19588
mp 621 19589 2282
+ 142 9625
= 19414 19591
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
+ 827 14769
= 19599 19430
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
+ 17 14769
+ 827 12283
= 19607 19608
imp 19609 89
all 19610
imp 19611 89
imp 19612 89
all 19613
imp 19614 89
imp 19606 19615
+ 17 12294
= 19617 18234
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19583 19624
all 19625
spec 603 142 2282
spec 19626 127 19627
spec 19616 17 19628
mp 19598 19629 2282
mp 18210 19590 19630
mp 19556 19557 19631
mp 19510 19548 19632
mp 303 19462 2282
mp 19337 19633 19634
mp 19502 19503 19635
mp 498 19494 19636
mp 621 19637 2282
intro 19638
intro 19639
gen 19640
mp 632 19473 19641
intro 19642
mp 635 19472 19643
intro 19644
intro 19645
intro 19646
gen 19647
gen 19648
gen 19649
gen 19650
mp 644 19318 19651
intro 19652
+ 0 583
= 582 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
+ 17 18348
= 19662 536
imp 19663 89
all 19664
imp 19665 89
spec 19659 0 2282
+ 5 18341
= 19668 19320
spec 19664 1 2282
= 19662 1
= 163 1
+ 0 163
= 1 19673
= 19673 1
+ 0 2436
spec 3 2436 2282
= 19673 2
refl 19320
law 19679
subst 19678 70 2436 11202 19680
subst 19675 19676 2436 19677 19681
subst 19674 19320 2436 19682 19680
subst 19672 2436 19320 19683 11202
subst 13836 70 5 2282 13838
subst 717 70 19320 19684 19685
= 19662 25
refl 19668
law 19688
subst 19687 18341 0 18354 19689
subst 19671 11688 5 11692 19690
subst 19671 5 19320 19686 19691
mp 19669 19670 19692
intro 19693
mp 19666 19667 19694
intro 19695
mp 19661 2282 19696
intro 19697
gen 19698
mp 266 2282 19699
intro 19700
dne 19701
intro 19702
gen 19703
gen 19704
mp 617 19653 19705
intro 19706
+ 127 9625
= 18202 19708
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
+ 142 12283
= 18213 19716
imp 19717 89
all 19718
imp 19719 89
imp 19720 89
all 19721
imp 19722 89
+ 827 12294
+ 547 12316
= 19724 19725
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
all 19730
imp 19731 89
* 1590 646
+ 547 19733
= 19734 19716
imp 19735 89
all 19736
imp 19737 89
spec 19730 69 2282
* 827 69
+ 142 19740
* 827 70
+ 127 19742
= 19741 19743
spec 19736 70 2282
= 19734 1
* 14511 5
+ 142 19747
* 3595 17
+ 547 19749
= 19750 1
+ 547 14511
= 19752 1
= 18202 1
+ 127 17616
* 3595 5
+ 142 19756
= 19757 1
* 1 4949
+ 19759 127
* 1590 163
+ 142 19761
= 1 19762
= 19762 1
+ 127 19759
spec 9542 19759 9543
= 19762 143
= 19761 1
* 827 2436
* 1590 9765
= 19770 1
* 1 14511
* 5 3595
= 19773 59
spec 12284 17 12285
refl 19772
law 19776
subst 19774 14511 4949 19775 19777
* 4133 17
* 1803 1
* 5 12283
= 19780 19781
spec 85 827 2431
spec 19782 17 19783
* 9625 17
* 14769 127
= 19786 2002
spec 12284 1 12285
refl 19785
law 19789
subst 19787 9625 4133 19788 19790
= 1 19786
* 14769 1
* 1590 59
= 19793 19794
spec 12298 1 12299
spec 19795 17 19796
subst 19792 19785 19769 19797 19790
subst 19771 19785 19779 19791 19798
subst 19771 19779 19772 19784 19799
subst 19771 19772 19759 19778 19800
= 19761 12283
refl 19742
law 19803
subst 19802 70 2436 11202 19804
subst 19768 19769 19759 19801 19805
refl 19743
law 19807
subst 19767 19742 19759 19806 19808
subst 19764 19765 19760 19766 19809
subst 19763 19743 19760 19810 19808
= 19757 143
= 19756 1
* 4949 1
* 3086 5
= 19815 1
* 17 4133
* 127 1803
= 19818 1
* 2436 827
spec 11194 827 11195
* 70 827
* 163 1590
= 19823 4156
refl 19822
law 19825
subst 19824 70 2436 11202 19826
= 1 19823
spec 2447 827 11207
subst 19828 19822 19817 19829 19826
subst 19819 19822 19820 19827 19830
subst 19819 19820 19759 19821 19831
* 17 9625
* 127 14769
= 19834 272
refl 19833
law 19836
subst 19835 9625 4133 19788 19837
* 3086 1
* 127 12283
= 19839 19840
spec 10007 827 10008
spec 19841 1 19842
subst 19816 19833 19817 19838 19843
subst 19816 19817 19759 19832 19844
= 19756 64
refl 17616
law 19847
subst 19846 14511 4949 19775 19848
subst 19813 19814 19759 19845 19849
refl 19755
law 19851
subst 19812 17616 19759 19850 19852
subst 19758 19765 19760 19766 19853
subst 19758 19760 19743 19811 19854
+ 142 64
= 18202 19856
= 1 3595
refl 14511
law 19859
subst 19858 14511 547 2282 19860
refl 551
law 19862
subst 19857 547 14511 19861 19863
subst 19754 19755 19743 19855 19864
subst 19753 551 19743 19865 2282
+ 547 2436
= 19750 19867
refl 19748
law 19869
subst 19868 14511 547 2282 19870
subst 19751 549 19743 19866 19871
* 5 4949
+ 19873 142
= 1 19750
+ 142 19873
spec 4342 19873 4343
= 19750 4340
= 19749 1
* 4949 5
* 3086 17
= 19881 1
* 17 1882
* 127 9065
= 19884 1
* 2418 827
spec 11216 827 11217
* 69 827
* 646 1590
= 19889 4156
refl 19888
law 19891
subst 19890 69 2418 11350 19892
= 1 19889
spec 11488 827 11489
subst 19894 19888 19883 19895 19892
subst 19885 19888 19886 19893 19896
subst 19885 19886 19873 19887 19897
* 17 9619
* 1590 17
* 127 19900
= 19901 272
spec 12284 5 12285
refl 19899
law 19904
subst 19902 9619 1882 19903 19905
spec 19841 5 19842
subst 19882 19899 19883 19906 19907
subst 19882 19883 19873 19898 19908
= 19749 2436
refl 19747
law 19911
subst 19910 14511 4949 19775 19912
subst 19879 19880 19873 19909 19913
subst 19878 19747 19873 19914 19870
subst 19751 19876 19874 19877 19915
subst 19875 19748 19874 19916 19870
= 19734 4340
= 19733 1
* 827 2418
* 1590 851
= 19921 1
* 5 14511
* 17 3595
= 19924 70
refl 19923
law 19926
subst 19925 14511 4949 19775 19927
* 1882 17
* 9065 1
* 17 12283
= 19930 19931
spec 2448 827 2449
spec 19932 17 19933
* 9619 17
* 19900 127
= 19936 2002
refl 19935
law 19938
subst 19937 9619 1882 19903 19939
= 1 19936
* 19900 1
* 1590 70
= 19942 19943
spec 12298 5 12299
spec 19944 17 19945
subst 19941 19935 19920 19946 19939
subst 19922 19935 19929 19940 19947
subst 19922 19929 19923 19934 19948
subst 19922 19923 19873 19928 19949
= 19733 12283
refl 19740
law 19952
subst 19951 69 2418 11350 19953
subst 19919 19920 19873 19950 19954
refl 19741
law 19956
subst 19918 19740 19873 19955 19957
subst 19746 19876 19874 19877 19958
subst 19746 19874 19748 19917 19959
subst 19746 19748 19743 19872 19960
mp 19744 19745 19961
intro 19962
mp 19738 19739 19963
intro 19964
mp 19732 2282 19965
intro 19966
gen 19967
mp 554 2282 19968
intro 19969
dne 19970
mp 19723 2282 19971
intro 19972
gen 19973
mp 557 2282 19974
intro 19975
dne 19976
mp 19715 2282 19977
intro 19978
gen 19979
mp 607 2282 19980
intro 19981
dne 19982
intro 19983
intro 19984
gen 19985
gen 19986
gen 19987
gen 19988
mp 614 19707 19989
intro 19990
spec 18208 1 2282
= 584 582
spec 18196 5 2282
+ 142 14161
= 1 19995
refl 582
law 19997
subst 19996 582 584 2282 19998
mp 19993 19994 19999
intro 20000
mp 18198 19992 20001
intro 20002
mp 18210 2282 20003
intro 20004
gen 20005
mp 587 2282 20006
intro 20007
dne 20008
mp 18201 2282 20009
intro 20010
gen 20011
mp 590 2282 20012
intro 20013
dne 20014
intro 20015
gen 20016
gen 20017
gen 20018
mp 604 19991 20019
intro 20020
= 19414 19708
imp 20022 89
all 20023
imp 20024 89
imp 20025 89
all 20026
imp 20027 89
= 19599 19716
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
+ 1590 12294
= 20036 19725
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
all 20041
imp 20042 89
* 1768 5
+ 1735 20044
* 1768 1
+ 827 20046
= 20045 20047
imp 20048 89
all 20049
imp 20050 89
imp 20051 89
all 20052
imp 20053 89
* 1735 148
+ 1590 20055
= 20056 19725
imp 20057 89
all 20058
imp 20059 89
spec 20052 150 2282
* 1590 150
+ 827 20062
* 1590 25
+ 142 20064
= 20063 20065
spec 20058 25 2282
= 20056 1
+ 827 3595
+ 20069 14769
* 1735 142
+ 1590 20071
* 1735 17
+ 20072 20073
= 20074 1
+ 547 19900
+ 20076 14769
+ 827 3650
+ 20078 20073
= 20079 1
+ 18213 19900
+ 827 20073
+ 20082 3650
= 20083 1
+ 19716 19900
+ 547 12294
+ 20086 3650
= 20087 1
+ 9065 142
+ 4156 20089
* 1735 150
+ 547 20091
= 1 20092
= 20092 1
+ 4156 9065
+ 142 20095
* 127 1735
+ 1956 20097
+ 547 20098
= 20099 1
+ 142 9065
+ 4156 20101
+ 547 20097
+ 1956 20103
+ 1956 1
= 20104 20105
spec 4342 9065 4343
refl 20102
law 20108
subst 20106 20101 20089 20107 20109
+ 547 20105
+ 1956 4340
= 20111 20112
spec 4355 4156 4356
spec 20113 9065 20114
subst 20100 20102 20090 20110 20115
= 20092 4340
= 20091 1
* 1590 42
+ 5 127
* 1735 20120
= 20121 1
+ 12283 19900
+ 12294 3650
= 20124 1
+ 4156 19900
+ 1956 3650
= 20127 20105
= 12316 6061
spec 66 1590 2282
spec 20129 17 20130
refl 20126
law 20132
subst 20128 19900 9065 20131 20133
+ 1 3650
= 20124 20135
spec 20129 1 20130
refl 20123
law 20138
subst 20136 12283 4156 20137 20139
subst 20125 20126 20095 20134 20140
* 1735 8
+ 12294 12316
= 20142 20143
* 1768 8
+ 20044 20046
= 20145 20146
all 20147
spec 74 1590 2282
spec 20148 1 20149
spec 20144 17 20150
subst 20122 20123 20095 20141 20151
= 20091 12316
spec 4364 1 4365
refl 20064
law 20155
subst 20153 25 42 20154 20156
subst 20118 20119 20095 20152 20157
refl 20065
law 20159
subst 20117 20064 20095 20158 20160
subst 20094 20096 20090 20116 20161
subst 20093 20065 20090 20162 20160
+ 4156 142
+ 20164 9065
+ 1956 547
+ 20166 20097
= 20167 1
+ 20166 1
= 20169 20112
* 17 1768
+ 20171 5
+ 20172 1
+ 20171 8
= 20173 20174
all 20175
spec 23 4156 2282
spec 20176 142 20177
spec 20170 9065 20178
subst 20168 20102 20090 20110 20179
+ 20164 19900
+ 20166 3650
= 20182 20169
refl 20181
law 20184
subst 20183 19900 9065 20131 20185
= 20087 20135
= 20086 1
+ 142 4156
spec 4342 4156 4343
= 20086 4340
refl 19716
law 20192
subst 20191 12283 4156 20137 20193
subst 20188 20189 20164 20190 20194
refl 20085
law 20196
subst 20187 19716 20164 20195 20197
subst 20088 20181 20165 20186 20198
subst 20088 20165 20090 20180 20199
subst 20088 20090 20065 20163 20200
= 20083 20135
refl 20081
law 20203
subst 20202 18213 19716 2282 20204
subst 20084 20085 20065 20201 20205
+ 9065 547
+ 1803 20207
= 1 20083
+ 1803 547
+ 20210 9065
* 17 1735
+ 20212 827
+ 20213 20097
= 20214 1
+ 547 9065
+ 1803 20216
+ 827 20097
+ 20212 20218
+ 20212 1
= 20219 20220
spec 9257 9065 9258
refl 20217
law 20223
subst 20221 20216 20207 20222 20224
+ 20213 1
+ 20212 4352
= 20226 20227
+ 4531 5
+ 20229 1
+ 4531 8
= 20230 20231
all 20232
spec 23 1803 2282
spec 20233 547 20234
spec 20228 9065 20235
subst 20215 20217 20208 20225 20236
+ 20210 19900
+ 20213 3650
= 20239 20226
refl 20238
law 20241
subst 20240 19900 9065 20131 20242
= 20082 1
+ 547 1803
spec 9257 1803 9258
= 20082 4352
spec 20129 5 20130
refl 18213
law 20249
subst 20247 14769 1803 20248 20250
subst 20244 20245 20210 20246 20251
subst 20202 18213 20210 20252 20204
subst 20084 20238 20211 20243 20253
subst 20084 20211 20208 20237 20254
subst 20209 20081 20208 20255 20204
+ 20207 1803
+ 20097 827
+ 20258 20212
= 20259 1
+ 9065 20210
+ 20097 20220
+ 20097 1
+ 20212 20263
= 20262 20264
* 142 1768
+ 20266 8
+ 20266 1
+ 5 20268
= 20267 20269
all 20270
spec 34 9065 2282
spec 20271 1803 20272
spec 20265 547 20273
+ 9065 20245
+ 827 20212
+ 20097 20276
= 20277 20263
refl 20275
law 20279
subst 20278 20245 20210 20246 20280
+ 20258 1
+ 20097 4352
= 20282 20283
+ 20266 5
+ 20285 1
= 20286 20267
all 20287
spec 23 9065 2282
spec 20288 547 20289
spec 20284 1803 20290
subst 20260 20275 20261 20281 20291
subst 20260 20261 20208 20274 20292
+ 20207 14769
+ 20258 20073
= 20295 20282
refl 20294
law 20297
subst 20296 14769 1803 20248 20298
+ 1 20073
= 20079 20300
= 20078 1
= 20078 4352
refl 20076
law 20304
subst 20303 19900 9065 20131 20305
subst 20302 20216 20207 20222 20306
refl 20077
law 20308
subst 20301 20076 20207 20307 20309
subst 20080 20294 20257 20299 20310
subst 20080 20257 20208 20293 20311
subst 20080 20208 20081 20256 20312
subst 20080 20081 20065 20206 20313
= 20074 20300
refl 20070
law 20316
subst 20315 20069 20076 2282 20317
subst 20075 20077 20065 20314 20318
+ 3086 827
+ 1803 20320
= 1 20074
+ 20320 1803
* 142 1735
+ 20324 1590
+ 20325 20212
= 20326 1
+ 1803 827
+ 3086 20328
+ 20324 20220
+ 20324 1
+ 20212 20331
= 20330 20332
* 547 1768
+ 20334 8
+ 20334 1
+ 5 20336
= 20335 20337
all 20338
spec 34 3086 2282
spec 20339 1803 20340
spec 20333 827 20341
+ 827 1803
+ 3086 20343
+ 1590 20212
+ 20324 20345
= 20346 20331
+ 1 1590
= 5264 20348
spec 15 827 2282
spec 20349 1803 20350
refl 20344
law 20352
subst 20347 20343 20328 20351 20353
+ 20325 1
+ 20324 5264
= 20355 20356
+ 20334 5
+ 20358 1
= 20359 20335
all 20360
spec 23 3086 2282
spec 20361 827 20362
spec 20357 1803 20363
subst 20327 20344 20329 20354 20364
subst 20327 20329 20321 20342 20365
+ 20320 14769
+ 20325 20073
= 20368 20355
refl 20367
law 20370
subst 20369 14769 1803 20248 20371
= 20072 1
+ 827 3086
spec 20349 3086 20350
= 20072 5264
spec 20129 127 20130
refl 20069
law 20378
subst 20376 3595 3086 20377 20379
subst 20373 20374 20320 20375 20380
subst 20315 20069 20320 20381 20317
subst 20075 20367 20323 20372 20382
subst 20075 20323 20321 20366 20383
subst 20322 20070 20321 20384 20317
+ 1803 3086
+ 827 20386
+ 20212 20324
+ 1590 20388
= 20389 1
+ 1803 20374
+ 1590 20324
+ 20212 20392
= 20393 20220
refl 20391
law 20395
subst 20394 20374 20320 20375 20396
+ 1590 20220
+ 20212 5264
= 20398 20399
+ 1735 8
+ 5 5273
= 20401 20402
all 20403
spec 34 827 2282
spec 20404 1803 20405
spec 20400 3086 20406
subst 20390 20391 20321 20397 20407
= 20056 5264
= 20055 1
* 1590 20120
* 1735 4327
= 20412 1
+ 14769 3595
+ 20073 20071
= 20415 1
+ 1803 3595
+ 20212 20071
= 20418 20220
refl 20417
law 20420
subst 20419 3595 3086 20377 20421
+ 1 20071
= 20415 20423
refl 20414
law 20425
subst 20424 14769 1803 20248 20426
subst 20416 20417 20386 20422 20427
* 1735 25
+ 20073 12316
= 20429 20430
spec 20148 5 20149
spec 20431 127 20432
subst 20413 20414 20386 20428 20433
= 20055 12316
spec 9542 5 9543
refl 20062
law 20437
subst 20435 150 20120 20436 20438
subst 20410 20411 20386 20434 20439
refl 20063
law 20441
subst 20409 20062 20386 20440 20442
subst 20068 20387 20321 20408 20443
subst 20068 20321 20070 20385 20444
subst 20068 20070 20065 20319 20445
mp 20066 20067 20446
intro 20447
mp 20060 20061 20448
intro 20449
mp 20054 2282 20450
intro 20451
gen 20452
mp 19719 2282 20453
intro 20454
dne 20455
mp 20043 2282 20456
intro 20457
gen 20458
mp 19722 2282 20459
intro 20460
dne 20461
mp 20035 2282 20462
intro 20463
gen 20464
mp 554 2282 20465
intro 20466
dne 20467
mp 20028 2282 20468
intro 20469
gen 20470
mp 557 2282 20471
intro 20472
dne 20473
intro 20474
intro 20475
gen 20476
gen 20477
gen 20478
gen 20479
mp 580 20021 20480
intro 20481
+ 127 161
= 583 20483
imp 20484 89
all 20485
imp 20486 89
= 583 161
imp 20488 89
all 20489
imp 20490 89
= 550 4416
imp 20492 89
all 20493
imp 20494 89
= 550 142
imp 20496 89
all 20497
imp 20498 89
imp 20495 20499
imp 3289 20500
= 9625 5
imp 20502 89
all 20503
imp 20504 89
= 9625 18
imp 20506 89
all 20507
imp 20508 89
= 9625 17
imp 20510 89
all 20511
imp 20512 89
imp 20509 20513
imp 20505 20514
all 20515
spec 533 127 2282
spec 20516 17 20517
spec 20501 163 20518
= 163 163
spec 20489 5 2282
mp 20520 20521 14636
intro 20522
mp 20491 20519 20523
= 272 535
spec 20485 1 2282
= 1 20483
refl 535
law 20528
subst 20527 535 536 2282 20529
+ 0 581
= 1 20531
= 20531 1
+ 0 2002
spec 3 2002 2282
= 20531 2
refl 536
law 20537
subst 20536 272 2002 4270 20538
subst 20533 20534 2002 20535 20539
subst 20532 536 2002 20540 20538
subst 3414 2002 536 20541 4270
subst 3414 536 535 20530 20542
mp 20525 20526 20543
intro 20544
mp 20487 20524 20545
mp 608 2282 20546
intro 20547
gen 20548
mp 539 2282 20549
intro 20550
dne 20551
mp 276 2282 20552
intro 20553
gen 20554
mp 542 2282 20555
intro 20556
dne 20557
intro 20558
gen 20559
gen 20560
mp 546 20482 20561
intro 20562
= 272 9106
imp 20564 89
all 20565
imp 20566 89
= 583 18
imp 20568 89
all 20569
imp 20570 89
imp 20571 13805
imp 13811 20572
= 550 18
imp 20574 89
all 20575
imp 20576 89
imp 20577 3289
imp 17139 20578
all 20579
spec 528 17 2282
spec 20580 1 20581
spec 20573 5 20582
mp 280 20583 2282
subst 13805 8 13 9354 2282
mp 20567 20584 20585
intro 20586
intro 20587
gen 20588
gen 20589
gen 20590
mp 534 20563 20591
intro 20592
+ 127 17
= 583 20594
imp 20595 89
all 20596
= 550 127
imp 20598 89
all 20599
imp 20600 89
+ 142 127
+ 20602 1
= 20603 142
imp 20604 89
all 20605
imp 20606 89
spec 102 142 2282
subst 20505 0 17 15677 20608
intro 20609
= 128 0
imp 20611 89
all 20612
imp 20613 89
spec 391 17 2282
+ 127 142
+ 20616 1
+ 0 142
= 20617 20618
imp 20619 89
all 20620
imp 20621 89
+ 0 5
= 4417 20623
imp 20624 89
all 20625
imp 20626 89
= 143 0
imp 20628 89
all 20629
imp 20630 89
imp 20627 20631
+ 1555 1
= 20633 18
imp 20634 89
all 20635
imp 20636 89
imp 20637 7183
all 20638
spec 181 17 2282
spec 20639 0 20640
spec 20632 127 20641
= 20603 20618
imp 20643 89
all 20644
imp 20645 89
= 20617 20602
imp 20647 89
all 20648
imp 20649 89
+ 142 547
+ 20651 1
+ 547 142
= 20652 20653
imp 20654 89
all 20655
imp 20656 89
+ 20653 1
= 20658 5
imp 20659 89
all 20660
imp 20661 89
= 20652 5
imp 20663 89
all 20664
imp 20665 89
imp 20662 20666
imp 20657 20667
+ 0 127
+ 547 827
+ 20670 1
= 20671 17
imp 20672 89
all 20673
imp 20674 89
= 20671 5
imp 20676 89
all 20677
imp 20678 89
imp 123 20679
imp 20675 20680
all 20681
+ 17 127
spec 140 20683 2282
spec 20682 20594 20684
spec 20668 20669 20685
= 20683 20594
= 20616 1
imp 20688 20666
spec 125 20683 2282
spec 20689 20594 20690
= 1 20602
spec 9542 17 9543
refl 20594
law 20694
subst 20692 20594 20683 20693 20695
mp 20687 20691 20696
mp 20650 20686 20697
= 143 20618
imp 20699 89
all 20700
imp 20701 89
= 20658 547
imp 20703 89
all 20704
imp 20705 89
imp 6917 20662
imp 20706 20707
+ 827 547
+ 20709 1
= 20710 17
imp 20711 89
all 20712
imp 20713 89
= 20710 5
imp 20715 89
all 20716
imp 20717 89
imp 123 20718
imp 20714 20719
all 20720
spec 140 20594 2282
spec 20721 127 20722
spec 20708 20669 20723
mp 20607 20724 2282
= 127 20669
spec 8648 20669 8649
= 1 20618
spec 3 127 2282
refl 20669
law 20730
subst 20728 20669 127 20729 20731
mp 20726 20727 20732
mp 20702 20725 20733
mp 20646 20698 20734
mp 20622 20642 20735
mp 20614 20615 20736
mp 447 20610 20737
intro 20738
all 14493
imp 20740 89
= 20603 548
imp 20742 89
all 20743
imp 20744 89
= 20658 14511
imp 20746 89
all 20747
imp 20748 89
= 14512 5
imp 20750 89
all 20751
imp 20752 89
imp 20753 20662
imp 20749 20754
spec 20721 583 20722
spec 20755 127 20756
= 20594 583
= 20602 1
imp 20759 20662
spec 125 20594 2282
spec 20760 583 20761
= 1 548
refl 583
law 20764
subst 20763 583 20594 2282 20765
mp 20758 20762 20766
mp 20745 20757 20767
all 14579
imp 20769 89
= 14491 14161
imp 20771 89
all 20772
imp 20773 89
= 14512 3325
imp 20775 89
all 20776
imp 20777 89
+ 3325 1
= 20779 5
imp 20780 89
all 20781
imp 20782 89
imp 20783 20753
imp 20778 20784
+ 3595 1
= 20786 17
imp 20787 89
all 20788
imp 20789 89
= 20786 5
imp 20791 89
all 20792
imp 20793 89
imp 123 20794
imp 20790 20795
all 20796
spec 140 583 2282
spec 20797 581 20798
spec 20785 127 20799
= 4352 827
imp 20801 89
all 20802
imp 20803 89
= 14512 9619
imp 20805 89
all 20806
imp 20807 89
imp 123 20808
imp 20804 20809
= 5264 1590
imp 20811 89
all 20812
imp 20813 89
+ 19900 1
= 20815 14769
imp 20816 89
all 20817
imp 20818 89
imp 123 20819
imp 20814 20820
all 20821
= 5273 127
imp 20823 89
all 20824
imp 20825 89
+ 20073 1
= 20827 163
imp 20828 89
all 20829
imp 20830 89
imp 123 20831
imp 20826 20832
all 20833
all 20834
spec 172 142 2282
spec 20835 142 20836
spec 20822 1 20837
spec 20810 5 20838
spec 107 142 2282
mp 15864 20839 20840
imp 1415 1411
spec 221 5 2282
spec 20842 1 20843
mp 215 20844 2282
mp 219 20841 20845
mp 20774 20800 20846
= 14161 1
imp 20848 20783
spec 125 581 2282
spec 20849 127 20850
mp 16963 20851 2282
mp 20770 20847 20852
mp 20741 20768 20853
mp 20607 20739 20854
mp 20601 2282 20855
intro 20856
= 9625 142
imp 20858 89
all 20859
imp 20860 89
spec 20859 1 2282
= 18194 20602
= 9632 8262
= 9619 142
imp 20864 20865
+ 1 19900
= 20867 13
= 19900 5
imp 20868 20869
all 20870
spec 46 550 2282
spec 20871 127 20872
spec 20866 142 20873
= 19414 1
+ 14161 550
+ 3325 9619
= 20877 1
* 547 25
* 827 150
= 20880 1
= 20880 9625
refl 20879
law 20883
subst 20882 25 5 2282 20884
subst 20881 548 20602 2282 20885
= 1 20880
* 827 128
+ 3325 9625
= 20888 20889
* 1590 8
+ 14769 12283
= 20891 20892
all 20893
spec 74 547 2282
spec 20894 17 20895
spec 20890 1 20896
subst 20887 20879 20876 20897 20884
subst 20878 20879 20602 20886 20898
= 19414 9632
= 1 3325
refl 14161
law 20902
subst 20901 14161 142 2282 20903
refl 18194
law 20905
subst 20900 142 14161 20904 20906
subst 20875 20876 20602 20899 20907
mp 20863 20874 20908
mp 20598 20862 20909
intro 20910
mp 20861 2282 20911
intro 20912
gen 20913
mp 122 2282 20914
intro 20915
dne 20916
mp 20601 2282 20917
intro 20918
mp 215 20857 20919
intro 20920
dne 20921
mp 20601 2282 20922
intro 20923
gen 20924
mp 20597 2282 20925
intro 20926
dne 20927
mp 13811 2282 20928
intro 20929
gen 20930
mp 275 2282 20931
intro 20932
dne 20933
intro 20934
intro 20935
gen 20936
gen 20937
gen 20938
mp 529 20593 20939
intro 20940
mp 504 2282 2282
intro 20942
intro 20943
mp 506 2282 20944
intro 20945
dne 20946
mp 503 20947 2580
intro 20948
dne 20949
mp 295 2282 20950
mp 506 2282 19465
intro 20952
dne 20953
mp 303 2282 20954
imp 498 303
imp 621 20956
all 20957
imp 20958 89
imp 13444 20959
imp 20960 89
imp 20961 89
imp 13790 20962
mp 20961 2282 2282
intro 20964
intro 20965
mp 20963 2282 20966
intro 20967
dne 20968
mp 20958 2282 2282
intro 20970
intro 20971
mp 20960 20969 20972
intro 20973
dne 20974
spec 20957 1 20975
mp 498 20976 2282
mp 303 20977 2282
intro 20978
intro 20979
gen 20980
mp 510 20955 20981
intro 20982
mp 513 20951 20983
intro 20984
intro 20985
gen 20986
gen 20987
gen 20988
mp 520 20941 20989
intro 20990
imp 465 89
all 20992
imp 20993 89
imp 18387 89
all 20995
imp 20996 89
spec 20995 1 2282
imp 651 18387
imp 715 18412
all 21000
imp 18504 18438
all 21002
all 21003
spec 469 127 2282
spec 21004 17 21005
spec 21001 5 21006
spec 20999 1 21007
mp 437 21008 2282
mp 465 20998 21009
intro 21010
mp 20997 2282 21011
intro 21012
gen 21013
mp 439 2282 21014
intro 21015
dne 21016
mp 20994 2282 21017
intro 21018
gen 21019
mp 442 19212 21020
intro 21021
dne 21022
mp 492 2282 21023
intro 21024
= 5 5
imp 206 21026
+ 59 17
= 21028 17
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
imp 201 21033
imp 21034 89
imp 256 21035
imp 21036 89
imp 21027 21037
imp 21038 89
spec 490 5 2282
intro 2566
mp 21027 2282 21041
mp 21036 21042 19275
intro 21043
mp 21039 21040 21044
intro 21045
mp 492 2282 21046
intro 21047
mp 207 21025 21048
intro 21049
dne 21050
gen 21051
gen 21052
mp 494 20991 21053
intro 21054
mp 449 2282 19304
mp 432 2282 19298
spec 456 5 2282
mp 436 2282 18519
intro 21059
dne 21060
mp 434 21058 21061
intro 21062
mp 458 21057 21063
intro 21064
intro 21065
mp 462 21056 21066
intro 21067
intro 21068
gen 21069
gen 21070
gen 21071
gen 21072
mp 470 21055 21073
intro 21074
imp 1262 89
all 21076
imp 21077 89
imp 18321 89
all 21079
imp 21080 89
+ 12450 5
= 21082 142
imp 21083 89
all 21084
imp 21085 89
imp 21086 89
imp 15065 21087
imp 21088 89
imp 21089 89
all 21090
spec 427 1 2282
spec 426 17 21092
+ 2766 1
= 21094 547
imp 21095 89
imp 10757 21096
imp 21097 89
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
+ 681 1
= 21105 827
imp 21106 89
imp 10848 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
spec 21113 1 2282
imp 1632 21084
imp 21117 89
spec 21099 5 2282
mp 21083 8450 2282
intro 21120
mp 21118 21119 21121
intro 21122
mp 21101 21116 21123
intro 21124
mp 21115 2282 21125
intro 21126
gen 21127
mp 21085 2282 21128
intro 21129
dne 21130
intro 21131
mp 21086 2282 2282
intro 21133
intro 21134
mp 21088 2282 21135
intro 21136
dne 21137
mp 21086 21132 21138
intro 21139
mp 15065 2282 2282
intro 21141
intro 21142
mp 21088 2282 21143
intro 21144
dne 21145
mp 15065 21140 21146
intro 21147
mp 21089 21148 2282
mp 21104 2282 21149
intro 21150
gen 21151
mp 21091 21093 21152
intro 21153
dne 21154
subst 21081 208 5 12466 21155
mp 21078 2282 21156
intro 21157
gen 21158
mp 211 12449 21159
intro 21160
dne 21161
intro 21162
gen 21163
gen 21164
mp 446 21075 21165
intro 21166
= 416 183
imp 21168 89
all 21169
imp 21170 89
imp 21171 89
imp 414 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 426 21177
all 21178
= 21082 0
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 15065 21184
imp 21185 89
imp 21186 89
all 21187
imp 21188 89
ind 426
+ 58 0
= 21191 0
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
imp 408 21196
imp 21197 89
spec 21187 0 2282
* 208 0
+ 21200 0
= 21201 0
spec 21193 0 2282
* 6 0
+ 21204 0
= 21205 1
mul0 208
law 21207
add0 21200
law 21209
subst 21206 21200 0 21208 21210
mp 21202 21203 21211
intro 21212
mp 21195 13365 21213
intro 21214
mp 21198 21199 21215
intro 21216
mp 21189 21190 21217
+ 684 5
= 21219 410
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 10757 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
mp 420 2282 2282
intro 21230
intro 21231
mp 422 2282 21232
intro 21233
dne 21234
+ 8276 5
= 21236 674
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
imp 10848 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
= 6 410
imp 21247 89
= 6020 674
imp 21249 89
all 21250
imp 21251 89
+ 684 183
= 21253 410
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
imp 21252 21258
imp 21259 89
spec 21244 6 2282
imp 11683 89
imp 21262 16588
imp 5281 21263
spec 225 6 2282
spec 21264 410 21265
mp 7393 21266 2282
mp 21248 21267 2282
mp 21252 2282 21268
+ 415 6
= 21270 183
spec 21255 1 2282
+ 681 183
= 21273 1
s 416
s 8260
= 21276 208
refl 21275
law 21278
subst 21277 416 17 2282 21279
addS 415 5
law 21281
subst 21274 21275 183 21280 21282
mp 21271 21272 21283
intro 21284
mp 21257 21269 21285
intro 21286
mp 21260 21261 21287
intro 21288
mp 21246 2282 21289
intro 21290
+ 684 0
= 21292 410
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
imp 8669 21297
imp 21298 89
spec 21244 0 2282
spec 408 127 2282
mp 8669 2282 21301
* 410 208
+ 21303 0
= 21304 183
spec 21294 208 2282
+ 19106 0
= 21307 1
+ 415 410
= 18953 1
+ 64 1
+ 64 183
= 21311 21312
= 1 674
refl 6
law 21315
subst 13439 6 410 2282 21316
refl 410
law 21318
subst 21314 410 6 21317 21319
+ 58 6
refl 21321
law 21322
subst 21313 6 410 21320 21323
subst 21310 21270 183 21283 21324
mulS 410 1
law 21326
add0 21303
law 21328
subst 21308 21303 21309 21327 21329
subst 21308 21309 183 21325 21330
mp 21305 21306 21331
intro 21332
mp 21296 21302 21333
intro 21334
mp 21299 21300 21335
intro 21336
mp 21246 2282 21337
intro 21338
mp 21248 21291 21339
intro 21340
dne 21341
mp 21246 2282 21342
intro 21343
gen 21344
mp 419 21235 21345
intro 21346
dne 21347
intro 21348
mp 422 2282 8434
intro 21350
dne 21351
mp 414 21349 21352
mp 21229 2282 21353
intro 21354
gen 21355
mp 425 2282 21356
intro 21357
dne 21358
intro 21359
gen 21360
mp 21179 21218 21361
gen 21362
mp 428 21167 21363
intro 21364
gen 19294
mp 409 21365 21366
intro 21367
spec 213 1 2282
mp 207 21369 19273
intro 21370
gen 21371
mp 404 21368 21372
intro 21373
mp 102 2282 17719
mp 92 2282 15169
intro 2282
intro 21377
gen 21378
mp 395 21376 21379
intro 21380
mp 398 21375 21381
intro 21382
gen 21383
mp 402 21374 21384
intro 21385
spec 229 1 2282
spec 228 0 21387
mp 390 21388 2282
mp 112 21389 3029
intro 21390
gen 21391
mp 392 21386 21392
intro 21393
= 325 127
imp 21395 89
all 21396
imp 21397 89
= 364 17
imp 21399 89
all 21400
imp 21401 89
spec 16874 286 2282
spec 107 286 2282
mp 1213 21403 21404
mp 21402 21405 2282
= 325 17
imp 21407 89
all 21408
imp 21409 89
imp 267 329
imp 21410 21411
all 21412
spec 284 286 2282
spec 21413 1 21414
spec 21412 17 21415
= 17 369
imp 21417 89
all 21418
* 286 208
= 21420 5
spec 21408 208 2282
* 286 6
= 21423 1
spec 8281 183 8282
= 184 1106
imp 21426 89
all 21427
imp 21428 89
spec 6314 183 6315
+ 127 286
= 21431 1
+ 51 4332
= 1 1106
= 1106 1
+ 4332 51
+ 4334 51
= 21437 1
+ 51 4362
+ 51 4367
= 21440 252
refl 21439
law 21442
subst 21441 4362 4332 4366 21443
+ 4334 1
= 21445 4395
spec 11134 17 11135
spec 21446 51 21447
subst 21438 21439 21433 21444 21448
s 4332
= 1 21437
+ 4332 0
s 21452
+ 4334 0
s 21454
= 21455 208
add0 4332
law 21457
refl 21453
law 21459
subst 21456 21452 4332 21458 21460
addS 4332 0
law 21462
subst 21438 21453 21450 21461 21463
refl 21436
law 21465
subst 21451 21436 21450 21464 21466
= 1106 208
refl 1367
law 21469
subst 21468 183 4332 4382 21470
subst 21435 21450 21436 21467 21471
subst 21435 21436 21433 21449 21472
subst 21434 1367 21433 21473 21470
+ 17 13697
+ 127 13697
= 21476 1
spec 4396 51 4402
subst 21477 21439 21433 21444 21478
= 21431 128
refl 374
law 21481
subst 21480 286 13697 13715 21482
subst 21432 21475 21433 21479 21483
subst 21432 21433 1367 21474 21484
subst 5281 374 1367 21485 2282
mp 21429 21430 21486
mp 17928 21425 21487
imp 37 89
imp 14753 5291
imp 1681 21490
spec 225 17 2282
spec 21491 5 21492
imp 1785 89
spec 15419 17 15420
mp 21494 21495 2282
mp 132 21493 21496
subst 448 17 5 2282 2408
mp 755 2282 21498
intro 21499
mp 21489 21497 21500
mp 10732 21488 21501
subst 472 5 183 21502 2566
= 1 410
refl 183
law 21505
subst 21504 183 4332 4382 21506
subst 4369 4332 183 21507 4366
subst 4369 183 5 21503 21508
= 21423 11713
subst 448 17 369 2282 2408
+ 51 16648
+ 51 21512
+ 369 51
+ 2184 51
+ 21515 51
= 1 21516
= 21516 1
+ 21512 51
+ 51 16652
+ 21520 51
= 21521 1
+ 16648 51
+ 51 21523
+ 16652 51
+ 51 21525
= 21526 252
= 21525 1
+ 1 252
spec 10590 1 10592
+ 1 11713
+ 5 11684
= 21532 8
refl 21531
law 21534
subst 21533 11713 252 11715 21535
+ 16652 1
+ 5 8
= 21537 21538
spec 22 1 9097
spec 21539 51 21540
subst 21528 21531 21529 21536 21541
subst 21528 21529 21512 21530 21542
refl 21524
law 21544
subst 21527 21523 21512 21543 21545
+ 21520 1
+ 51 21537
= 21547 21548
spec 11134 16648 11135
spec 21549 51 21550
subst 21522 21524 21513 21546 21551
= 21516 11713
= 21515 1
= 21515 11713
= 2184 1
* 13697 5
= 21557 1
+ 1330 1330
= 21559 1
+ 1 55
+ 5 1330
= 21562 8
refl 21561
law 21564
subst 21563 55 1 3196 21565
= 21559 12888
refl 15299
law 21568
subst 21567 55 1 3196 21569
subst 21560 21561 16648 21566 21570
spec 15300 1 15301
subst 21558 15299 16648 21571 21572
= 2184 64
refl 325
law 21575
subst 21574 286 13697 13715 21576
subst 21556 15298 16648 21573 21577
refl 369
law 21579
subst 21555 325 16648 21578 21580
subst 21554 21523 21512 21543 21581
refl 21514
law 21583
subst 21553 369 21512 21582 21584
subst 21518 21519 21513 21552 21585
subst 21517 21514 21513 21586 21584
* 13697 252
* 13697 9312
= 21589 1
+ 252 252
+ 9312 9312
= 21592 1
+ 51 21529
+ 5 9312
+ 51 21595
= 21596 252
refl 21594
law 21598
subst 21597 21529 21512 21530 21599
spec 11133 252 11709
subst 21593 21594 21513 21600 21601
+ 11269 11269
+ 12857 12857
= 21604 1
+ 252 11269
+ 9312 12857
= 21607 11132
refl 21606
law 21609
subst 21608 11269 252 12895 21610
+ 1 12857
= 21604 21612
refl 21603
law 21614
subst 21613 11269 252 12895 21615
subst 21605 21606 21591 21611 21616
spec 15300 252 15301
subst 21590 21603 21591 21617 21618
subst 21590 21591 21513 21602 21619
* 13697 208
* 13697 6
= 21622 15298
refl 21621
law 21624
subst 21623 208 252 11732 21625
= 21423 12909
refl 21420
law 21628
subst 21627 286 13697 13715 21629
subst 21424 21621 21588 21626 21630
subst 21424 21588 21513 21620 21631
subst 21424 21513 21514 21587 21632
subst 21510 369 17 21511 21633
subst 21424 4362 5 21509 21634
mp 21421 21422 21635
intro 21636
mp 21410 2282 21637
intro 21638
gen 21639
mp 21419 2282 21640
intro 21641
dne 21642
mp 329 21416 21643
mp 303 21644 2282
mp 21398 21406 21645
mp 89 2282 21646
intro 21647
subst 498 1 5 2282 2282
mp 13444 2282 21649
mp 89 2282 21650
intro 21651
mp 1031 21648 21652
intro 21653
dne 21654
mp 89 2282 21655
intro 21656
mp 291 16875 2282
mp 299 21658 2282
mp 303 21659 2282
mp 89 2282 21660
intro 21661
mp 1048 21657 21662
intro 21663
dne 21664
intro 21665
intro 21666
intro 21667
gen 21668
intro 21669
intro 21670
intro 21671
intro 21672
gen 21673
gen 21674
mp 387 21394 21675
intro 21676
mp 201 2282 19184
intro 21678
dne 21679
intro 21680
gen 21681
gen 21682
mp 363 21677 21683
intro 21684
mp 219 16767 20845
imp 717 136
spec 125 5 2282
spec 21687 1 21688
subst 310 1 5 2282 2340
mp 119 21689 21690
mp 123 2282 21691
intro 21692
mp 1031 21686 21693
intro 21694
gen 21695
gen 21696
mp 359 21685 21697
intro 21698
imp 710 15103
imp 291 21700
spec 21701 1 2282
mp 291 21702 2282
mp 345 21703 2282
mp 303 21704 15112
intro 21705
intro 21706
intro 21707
gen 21708
intro 21709
intro 21710
gen 21711
gen 21712
gen 21713
mp 356 21699 21714
intro 21715
= 8 286
imp 21717 89
all 21718
imp 21719 89
spec 228 286 21387
spec 322 286 10968
mp 335 21722 2282
mp 21720 21721 21723
mp 291 21724 2282
subst 303 1 286 21725 2282
mp 21410 2282 21726
intro 21727
intro 21728
intro 21729
gen 21730
intro 21731
gen 21732
mp 341 21716 21733
intro 21734
+ 4362 1
= 21736 11684
imp 21737 89
all 21738
imp 21739 89
= 4417 18
imp 21741 89
all 21742
imp 21743 89
imp 21744 8608
all 21745
spec 181 5 2282
spec 21746 1 21747
spec 179 51 21748
= 184 11684
imp 21750 89
all 21751
imp 21752 89
= 21736 183
imp 21754 89
all 21755
imp 21756 89
+ 4367 1
= 21758 410
imp 21759 89
all 21760
imp 21761 89
= 21758 5
imp 21763 89
all 21764
imp 21765 89
imp 5281 21766
imp 21762 21767
+ 4404 1
= 21769 17
imp 21770 89
all 21771
imp 21772 89
= 21769 5
imp 21774 89
all 21775
imp 21776 89
imp 123 21777
imp 21773 21778
all 21779
spec 140 11684 2282
spec 21780 6 21781
spec 21768 11713 21782
= 11684 6
imp 11687 21766
spec 125 11684 2282
spec 21785 6 21786
subst 13439 6 9312 11702 21316
subst 11687 9312 6 21788 11685
mp 21784 21787 21789
mp 21757 21783 21790
= 7 11684
imp 21792 89
all 21793
imp 21794 89
spec 15618 11713 15619
mp 188 21796 2282
= 208 11713
spec 16128 11713 16129
subst 11716 11713 252 11715 11730
subst 11712 252 11713 21800 11732
mp 21798 21799 21801
mp 21795 21797 21802
mp 21753 21791 21803
mp 21740 21749 21804
intro 21805
gen 21806
gen 21807
mp 324 21735 21808
intro 21809
mp 471 2569 15028
intro 21811
mp 206 21812 3042
intro 21813
mp 2545 3030 21814
mp 256 15084 21815
mp 2334 21816 15091
mp 291 16875 21817
mp 299 21818 16769
mp 303 21819 15112
intro 21820
dne 21821
intro 21822
intro 21823
gen 21824
mp 313 14100 21825
intro 21826
intro 21827
intro 21828
intro 21829
gen 21830
gen 21831
mp 321 21810 21832
intro 21833
= 4276 17
spec 20599 59 2282
* 547 69
= 21837 1
* 14161 5
= 21839 1
= 21839 64
refl 4275
law 21842
subst 21841 581 127 2282 21843
subst 21840 272 17 2282 21844
= 1 21839
spec 17012 1 17013
subst 21846 4275 4276 21847 21843
subst 21838 4275 17 21845 21848
mp 21835 21836 21849
intro 21850
mp 20601 2282 21851
intro 21852
gen 21853
mp 275 2282 21854
intro 21855
dne 21856
mp 13811 2282 21857
intro 21858
gen 21859
mp 275 2282 21860
intro 21861
dne 21862
intro 21863
intro 21864
gen 21865
gen 21866
gen 21867
mp 285 21834 21868
intro 21869
all 1274
imp 21871 89
= 128 163
imp 21873 89
all 21874
imp 21875 89
= 143 161
imp 21877 89
all 21878
imp 21879 89
= 162 5
imp 21881 89
all 21882
imp 21883 89
imp 21884 1681
imp 21880 21885
spec 7186 70 7187
spec 21886 5 21887
= 143 581
imp 21889 89
all 21890
imp 21891 89
imp 256 21892
spec 262 17 2282
spec 21893 1 21894
mp 256 21895 15087
mp 21876 21888 21896
imp 19672 21884
spec 125 70 2282
spec 21898 5 21899
mp 264 21900 2282
mp 21872 21897 21901
intro 21902
= 163 272
subst 21904 1 0 2282 13838
subst 19672 18341 0 18354 21905
subst 717 70 0 21906 19685
mp 471 2282 21907
intro 21908
mp 207 21903 21909
mp 132 2282 21910
intro 21911
gen 21912
mp 266 2282 21913
intro 21914
dne 21915
intro 21916
intro 21917
gen 21918
gen 21919
mp 271 21870 21920
intro 21921
+ 9151 1
= 21923 69
imp 21924 89
all 21925
imp 21926 89
= 25 9151
imp 21928 89
all 21929
imp 21930 89
= 128 9964
imp 21932 89
all 21933
imp 21934 89
+ 9964 1
= 21936 5
imp 21937 89
all 21938
imp 21939 89
imp 21940 136
imp 21935 21941
spec 8611 9148 8612
spec 21942 59 21943
= 5 9148
spec 21687 9148 21688
= 1 9151
refl 9148
law 21948
subst 21947 9148 5 4037 21949
mp 21945 21946 21950
mp 21931 21944 21951
= 21936 163
imp 21953 89
all 21954
imp 21955 89
imp 256 21956
imp 10779 21957
= 162 581
imp 21959 89
all 21960
imp 21961 89
imp 123 21962
imp 8661 21963
all 21964
spec 15788 5 15789
spec 21965 51 21966
spec 21958 1 21967
mp 7385 21968 7387
mp 256 21969 2282
mp 21927 21952 21970
intro 21971
gen 21972
gen 21973
mp 263 21922 21974
intro 21975
subst 14653 48 5 2282 14650
subst 717 48 0 14654 21977
mp 471 2282 21978
intro 21979
gen 21980
mp 248 2282 21981
intro 21982
dne 21983
intro 21984
gen 21985
mp 251 21976 21986
intro 21987
= 236 235
= 235 16965
imp 21990 18032
imp 11655 21991
= 16965 236
imp 21993 716
imp 8608 21994
all 21995
spec 241 5 2282
spec 21996 17 21997
spec 21992 1 21998
mp 794 21999 15797
* 127 6
= 1 22001
refl 235
law 22003
subst 22002 235 236 2282 22004
mp 21989 22000 22005
subst 472 5 17 22006 2566
mp 37 2282 22007
intro 22008
= 16965 235
imp 22010 4947
imp 147 22011
= 16968 236
imp 22013 18581
imp 7183 22014
all 22015
spec 241 17 2282
spec 22016 5 22017
spec 22012 1 22018
mp 132 22019 2282
mp 237 22020 2282
mp 37 2282 22021
intro 22022
mp 15793 22009 22023
intro 22024
dne 22025
intro 22026
gen 22027
gen 22028
gen 22029
mp 245 21988 22030
intro 22031
= 12909 0
= 142 143
= 1 9326
refl 4068
law 22036
subst 22035 4068 127 10124 22037
subst 22034 0 1 3033 22038
subst 4948 128 17 2282 22039
intro 22040
= 21311 0
= 9802 0
imp 22043 206
spec 233 64 2282
spec 22044 1 22045
+ 2418 5
= 22047 1
= 1 13405
mulS 1 5
law 22050
refl 12909
law 22052
subst 22049 12909 21311 22051 22053
subst 22048 12909 0 2282 22054
mp 22042 22046 22055
mp 206 22041 22056
intro 22057
+ 22001 12909
+ 22001 0
= 22059 22060
+ 1 13405
= 22062 11718
= 13405 0
imp 22063 22064
+ 1 13410
= 22066 13
= 13410 5
imp 22067 22068
all 22069
spec 46 12909 2282
spec 22070 0 22071
spec 22065 22001 22072
* 142 183
+ 22074 13405
= 22075 1
* 128 6
* 4416 183
= 22078 1
* 17 6
* 127 183
= 22081 1
+ 22074 0
= 1 22083
add0 22001
law 22085
refl 22060
law 22087
subst 22084 22060 22001 22086 22088
= 1 22074
refl 22001
law 22091
subst 22090 22001 22080 2282 22092
subst 22082 22001 22060 22089 22093
* 1 183
= 22078 22095
refl 22077
law 22097
subst 22096 128 17 2282 22098
subst 22079 22080 22060 22094 22099
+ 9765 127
+ 64 22101
+ 1 22102
= 1 22078
* 4363 9312
+ 5 142
* 22106 4332
= 22107 1
+ 1 64
+ 22109 22101
+ 11954 1
+ 5 9802
= 22111 22112
spec 22 64 9097
spec 22113 22101 22114
* 1 9312
* 127 9312
+ 22116 22117
* 5 4332
* 142 4332
+ 22119 22120
= 22121 1
+ 22109 22117
+ 11954 22120
= 22124 22111
= 22120 1
+ 127 9765
spec 9542 9765 9543
+ 9964 163
+ 17332 161
= 22130 1
+ 127 163
+ 142 161
= 22133 143
refl 22132
law 22135
subst 22134 163 9765 10488 22136
= 22130 12247
spec 53 127 2282
refl 22129
law 22140
subst 22138 9964 127 22139 22141
subst 22131 22132 22127 22137 22142
* 142 252
+ 17332 583
= 22144 22145
spec 12032 51 12033
spec 22146 5 22147
subst 22126 22129 22127 22143 22148
subst 22126 22127 22101 22128 22149
refl 22123
law 22151
subst 22125 22117 22101 22150 22152
+ 1 22120
= 22121 22154
= 22119 1
+ 52 64
+ 9148 2418
+ 1 2418
= 22158 22159
refl 22157
law 22161
subst 22160 52 1 9209 22162
spec 9216 5 9217
subst 22156 22157 22109 22163 22164
refl 22118
law 22166
subst 22155 22116 22109 22165 22167
subst 22122 22123 22110 22153 22168
* 22106 1
+ 59 583
= 22170 22171
spec 79 127 9227
spec 22172 9312 22173
subst 22108 22118 22110 22169 22174
subst 22108 22110 22103 22115 22175
* 4363 6
* 22106 183
= 22178 22170
refl 22177
law 22180
subst 22179 6 9312 11702 22181
spec 9542 1 9543
subst 22096 128 4363 22183 22098
subst 22079 22177 22105 22182 22184
subst 22079 22105 22103 22176 22185
subst 22104 22077 22103 22186 22098
+ 22101 22109
+ 846 142
+ 22189 11954
= 22190 1
+ 64 127
+ 1 22192
+ 9765 22193
+ 2418 142
+ 5 22195
+ 846 22196
= 22197 1
+ 9765 22192
+ 1 22199
+ 846 22195
+ 5 22201
= 22202 8
+ 846 9802
+ 2418 11119
= 22204 22205
spec 12139 64 12140
spec 22206 127 22207
refl 22200
law 22209
subst 22203 22199 22102 22208 22210
spec 12139 1 12140
spec 11121 22192 22212
subst 22198 22200 22103 22211 22213
+ 127 22109
+ 9765 22215
+ 142 11954
+ 846 22217
= 22218 11119
= 22217 1
+ 127 64
+ 1 22221
+ 142 2418
+ 5 22223
= 22224 8
spec 9542 64 9543
refl 22222
law 22227
subst 22225 22221 22192 22226 22228
spec 4399 64 9562
subst 22220 22222 22193 22229 22230
refl 22216
law 22232
subst 22219 22215 22193 22231 22233
+ 22189 1
+ 846 143
= 22235 22236
+ 1842 5
+ 22238 1
= 22239 12135
all 22240
spec 23 9765 2282
spec 22241 127 22242
spec 22237 22109 22243
subst 22191 22216 22194 22234 22244
subst 22191 22194 22103 22214 22245
+ 22101 12909
+ 22189 13405
= 22248 22235
= 13405 1
= 13405 59
subst 22251 6 9312 11702 22053
subst 22250 22116 22109 22165 22252
refl 22247
law 22254
subst 22249 12909 22109 22253 22255
= 22075 22062
= 22074 1
= 22074 583
subst 22259 6 9312 11702 22092
subst 22258 22117 22101 22150 22260
refl 22059
law 22262
subst 22257 22001 22101 22261 22263
subst 22076 22247 22188 22256 22264
subst 22076 22188 22103 22246 22265
subst 22076 22103 22077 22187 22266
subst 22076 22077 22060 22100 22267
mp 22061 22073 22268
mp 22033 22058 22269
mp 4947 2282 22270
intro 22271
gen 22272
mp 131 2282 22273
intro 22274
dne 22275
intro 22276
intro 22277
gen 22278
gen 22279
gen 22280
mp 242 22032 22281
intro 22282
+ 5 208
= 22284 0
= 208 0
imp 22285 22286
imp 232 22287
all 22288
= 11718 0
imp 22290 19252
ind 232
mp 22291 22292 19268
= 9 0
nz 8
law 22295
s 18
= 22297 1
+ 17 6
= 1 22299
addS 5 1
law 22301
refl 22284
law 22303
subst 22300 22284 9 22302 22304
subst 22298 22284 0 2282 22305
mp 22294 22296 22306
intro 22307
dne 22308
intro 22309
intro 22310
gen 22311
mp 22289 22293 22312
gen 22313
mp 234 22283 22314
intro 22315
spec 5294 1 5295
spec 10734 5 22317
spec 6307 1 6308
mp 123 22319 2282
mp 202 22320 2282
mp 201 22318 22321
mp 219 22322 2282
mp 7430 7431 22323
intro 22324
dne 22325
intro 22326
intro 22327
gen 22328
gen 22329
mp 230 22316 22330
intro 22331
mp 207 21369 2282
spec 1138 1 2282
+ 674 5
= 22335 1
= 1 148
refl 150
law 22338
subst 22337 150 17 2282 22339
subst 448 17 150 22340 2408
= 22335 143
+ 51 4363
+ 127 208
+ 142 6
= 1 22345
= 22345 1
+ 142 9312
= 22348 1
+ 51 4416
= 22350 252
refl 4395
law 22352
subst 22351 128 4363 22183 22353
+ 142 252
+ 51 143
= 22355 22356
spec 9554 51 9555
spec 22357 1 22358
subst 22349 4395 22343 22354 22359
= 22345 143
refl 22344
law 22362
subst 22361 208 252 11732 22363
subst 22347 4394 22343 22360 22364
subst 22346 22344 22343 22365 22363
+ 4392 5
= 22367 1
+ 4392 1
= 22369 22356
spec 11134 127 11135
spec 22370 1 22371
subst 22368 4395 22343 22354 22372
= 22335 13
refl 696
law 22375
subst 22374 410 4334 10134 22376
subst 22336 21445 22343 22373 22377
subst 22336 22343 22344 22366 22378
subst 22342 208 5 12466 22379
subst 22336 150 17 22341 22380
mp 10729 22334 22381
intro 22382
mp 1140 2282 22383
intro 22384
gen 22385
mp 211 22333 22386
intro 22387
dne 22388
mp 10732 2282 22389
intro 22390
= 127 128
subst 22392 0 1 3033 4074
subst 3031 25 5 2282 22393
mp 37 2282 22394
intro 22395
dne 22396
mp 10732 2282 22397
intro 22398
mp 207 22391 22399
intro 22400
dne 22401
mp 10732 2282 22402
intro 22403
gen 22404
mp 122 2282 22405
intro 22406
dne 22407
intro 22408
intro 22409
gen 22410
gen 22411
mp 226 22332 22412
intro 22413
= 8 183
imp 22415 89
all 22416
imp 22417 89
imp 360 22418
all 22419
imp 221 22420
all 22421
imp 112 89
imp 22423 390
all 22424
ind 221
mp 112 2282 3029
intro 22427
dne 22428
intro 22429
gen 22430
mp 22425 22426 22431
spec 190 1 2282
spec 189 17 22433
spec 15794 1 2282
imp 1681 18685
spec 190 17 2282
spec 22436 1 22437
mp 136 22438 2282
subst 5291 208 5 12466 22439
mp 10732 2282 22440
intro 22441
mp 1415 22435 22442
mp 1411 22434 22443
subst 13392 208 5 12466 22444
mp 17928 2282 22445
intro 22446
gen 22447
mp 211 22333 22448
intro 22449
dne 22450
mp 22418 2282 22451
intro 22452
spec 112 6 2282
subst 13325 0 1 3033 22454
mp 22418 2282 22455
intro 22456
mp 207 22453 22457
intro 22458
dne 22459
intro 22460
gen 22461
intro 22462
gen 22463
mp 22422 22432 22464
mp 222 22414 22465
intro 22466
imp 22286 89
= 6 208
imp 22469 89
all 22470
imp 22471 89
imp 22468 22472
imp 213 22473
all 22474
imp 19252 89
= 0 208
imp 22477 89
all 22478
imp 22479 89
imp 22476 22480
ind 213
mp 19252 2282 3041
intro 22483
dne 22484
intro 22485
mp 22481 22482 22486
= 208 208
spec 22470 1 2282
refl 208
law 22490
mp 22488 22489 22491
intro 22492
intro 22493
intro 22494
gen 22495
mp 22475 22487 22496
mp 214 22467 22497
intro 22498
mp 201 22318 2282
spec 125 1 2282
spec 124 5 22501
subst 472 5 1 2282 2566
mp 310 22502 22503
mp 219 22500 22504
mp 7430 7431 22505
intro 22506
intro 22507
gen 22508
gen 22509
mp 205 22499 22510
intro 22511
nz 1
law 22513
= 22284 11688
+ 1 6
= 22516 11718
= 6 0
imp 22517 22518
+ 1 183
= 22520 13
= 183 5
imp 22521 22522
all 22523
spec 46 208 2282
spec 22524 0 22525
spec 22519 5 22526
= 22299 1
= 1 4067
refl 11688
law 22530
subst 22529 11688 5 11692 22531
subst 11668 5 11688 22532 2282
+ 17 9312
= 22534 1
+ 17 252
= 22536 11677
spec 9396 51 9397
spec 22537 1 22538
subst 22535 10589 11665 11675 22539
= 22299 25
subst 22541 208 252 11732 22304
subst 22528 10588 11665 22540 22542
subst 22528 11665 7 11707 22543
subst 22528 7 11688 22533 22544
mp 22515 22527 22545
mp 22286 22514 22546
mp 89 2282 22547
intro 22548
gen 22549
mp 194 2282 22550
intro 22551
dne 22552
intro 22553
gen 22554
mp 197 22512 22555
intro 22556
spec 15614 1 2282
+ 410 5
= 22559 208
= 1 150
refl 25
law 22562
subst 22561 25 5 2282 22563
subst 472 5 25 22564 2566
= 22559 1
+ 51 42
s 25
s 150
= 1 22569
= 22569 1
+ 42 51
+ 20120 51
= 22573 1
+ 1 4332
spec 10590 17 10592
+ 1 4362
+ 5 4367
= 22578 8
refl 22577
law 22580
subst 22579 4362 4332 4366 22581
+ 20120 1
= 22583 9394
spec 22 17 9097
spec 22584 51 22585
subst 22574 22577 22575 22582 22586
subst 22574 22575 22567 22576 22587
s 42
= 1 22573
+ 42 0
s 22591
+ 20120 0
s 22593
= 22594 208
add0 42
law 22596
refl 22592
law 22598
subst 22595 22591 42 22597 22599
addS 42 0
law 22601
subst 22574 22592 22589 22600 22602
refl 22572
law 22604
subst 22590 22572 22589 22603 22605
= 22569 208
refl 22568
law 22608
subst 22607 25 42 20154 22609
subst 22571 22589 22572 22606 22610
subst 22571 22572 22567 22588 22611
subst 22570 22568 22567 22612 22609
+ 4334 5
= 22614 1
+ 51 150
= 22616 252
refl 11677
law 22618
subst 22617 25 42 20154 22619
spec 21446 1 21447
subst 22615 11677 22567 22620 22621
= 22559 13
refl 184
law 22624
subst 22623 183 4332 4382 22625
subst 22566 11676 22567 22622 22626
subst 22566 22567 22568 22613 22627
subst 22560 25 5 22565 22628
mp 185 22558 22629
intro 22630
mp 15616 2282 22631
intro 22632
gen 22633
mp 122 2282 22634
intro 22635
dne 22636
intro 22637
gen 22638
gen 22639
mp 191 22557 22640
intro 22641
spec 145 1 2282
+ 128 5
= 22644 18
= 4417 128
= 4416 127
imp 22646 22647
= 6865 8
= 6864 5
imp 22649 22650
all 22651
spec 40 128 2282
spec 22652 17 22653
spec 22648 5 22654
+ 4416 17
= 22656 1
+ 1 20120
+ 148 5
= 1 22659
= 22659 1
+ 4327 5
= 22662 1
+ 5 4363
spec 32 127 9412
+ 17 4416
= 22666 25
refl 9394
law 22668
subst 22667 128 4363 22183 22669
+ 4327 1
+ 17 143
= 22671 22672
spec 9054 127 9055
spec 22673 1 22674
subst 22663 9394 22664 22670 22675
subst 22663 22664 22658 22665 22676
= 22659 13
refl 174
law 22679
subst 22678 150 20120 20436 22680
subst 22661 22583 22658 22677 22681
subst 22660 174 22658 22682 22680
+ 4363 5
+ 22106 17
= 22685 1
+ 1 150
+ 5 148
= 22688 8
refl 22687
law 22690
subst 22689 150 20120 20436 22691
+ 22106 1
= 22693 4398
spec 22 127 9097
spec 22694 5 22695
subst 22686 22687 22658 22692 22696
= 22656 42
refl 22644
law 22699
subst 22698 128 4363 22183 22700
subst 22657 22684 22658 22697 22701
subst 22657 22658 174 22683 22702
subst 22657 174 18 2282 22703
mp 22645 22655 22704
mp 129 22643 22705
intro 22706
mp 147 2282 22707
intro 22708
gen 22709
mp 177 2282 22710
intro 22711
dne 22712
intro 22713
gen 22714
gen 22715
gen 22716
mp 182 22642 22717
intro 22718
= 14478 161
imp 22720 89
all 22721
imp 22722 89
= 16341 2082
imp 22724 89
all 22725
imp 22726 89
+ 9765 583
+ 2082 22728
= 22729 161
spec 22725 22728 2282
+ 846 64
+ 4178 22732
= 22733 2002
= 1 8941
refl 1555
law 22736
subst 22735 1555 142 2282 22737
subst 8229 142 1555 22738 8231
* 8941 5
+ 846 22740
+ 4178 22741
* 8941 1
= 22742 22743
= 1 4416
refl 128
law 22746
subst 22745 128 17 2282 22747
subst 448 17 128 22748 2408
= 22742 1
+ 9765 1842
+ 4080 22751
+ 64 22752
* 1555 128
* 8941 4416
= 1 22755
= 22755 1
+ 5 547
* 22758 4363
+ 17 827
* 22760 22106
= 22761 1
+ 64 9765
+ 4080 1842
+ 22763 22764
+ 2418 846
+ 1882 5740
+ 22766 22767
= 22768 1
+ 9765 22764
+ 64 22770
+ 846 22767
+ 2418 22772
= 22773 9802
+ 846 9024
+ 1882 11119
= 22775 22776
spec 12139 4080 12140
spec 22777 1842 22778
refl 22771
law 22780
subst 22774 22770 22752 22779 22781
+ 22766 1
= 22783 22205
spec 9911 9765 9912
spec 22784 22764 22785
subst 22769 22771 22753 22782 22786
* 5 4363
* 547 4363
+ 22788 22789
* 17 22106
* 827 22106
+ 22791 22792
= 22793 1
+ 22763 22789
+ 22766 22792
= 22796 22783
= 22792 1
+ 550 2082
+ 9619 4178
= 22800 1
+ 4080 2082
+ 1882 4178
= 22803 9024
spec 9626 127 9627
refl 22802
law 22806
subst 22804 2082 1842 22805 22807
+ 1 4178
= 22800 22809
refl 22799
law 22811
subst 22810 550 4080 9628 22812
subst 22801 22802 22764 22808 22813
* 827 8
+ 9619 9625
= 22815 22816
spec 20894 1 20895
spec 22817 127 22818
subst 22798 22799 22764 22814 22819
refl 22795
law 22821
subst 22797 22789 22764 22820 22822
+ 1 22792
= 22793 22824
= 22791 1
+ 59 9765
+ 69 846
= 22828 11976
refl 22827
law 22830
subst 22829 59 64 2440 22831
spec 9165 1 9166
spec 72 127 22833
subst 22826 22827 22763 22832 22834
refl 22790
law 22836
subst 22825 22788 22763 22835 22837
subst 22794 22795 22765 22823 22838
* 22760 1
+ 70 9625
= 22840 22841
* 150 1
+ 272 59
= 22843 22844
all 22845
spec 80 5 2282
spec 22846 547 22847
spec 22842 4363 22848
subst 22762 22790 22765 22839 22849
subst 22762 22765 22753 22787 22850
* 22758 128
* 22760 4416
= 22853 22840
refl 22852
law 22855
subst 22854 128 4363 22183 22856
* 1 4416
= 22755 22858
spec 9257 5 9258
refl 22754
law 22861
subst 22859 1555 22758 22860 22862
subst 22757 22852 22759 22857 22863
subst 22757 22759 22753 22851 22864
subst 22756 22754 22753 22865 22862
+ 4080 9765
+ 64 22867
+ 1842 22868
+ 1882 846
+ 2418 22870
+ 5740 22871
= 22872 1
+ 1842 22867
+ 64 22874
+ 5740 22870
+ 2418 22876
= 22877 9802
= 22876 1
+ 1842 9765
+ 4080 22880
+ 5740 846
+ 1882 22882
= 22883 9024
+ 5740 1
+ 1 5740
= 22885 22886
spec 15 1842 2282
spec 22887 9765 22888
refl 22881
law 22890
subst 22884 22880 22751 22889 22891
+ 5740 9024
+ 1882 22885
= 22893 22894
+ 5767 8
+ 5767 1
+ 5 22897
= 22896 22898
all 22899
spec 34 1842 2282
spec 22900 4080 22901
spec 22895 9765 22902
subst 22879 22881 22752 22892 22903
refl 22875
law 22905
subst 22878 22874 22752 22904 22906
+ 5740 9802
+ 2418 22885
= 22908 22909
spec 22900 64 22901
spec 22910 22867 22911
subst 22873 22875 22753 22907 22912
* 1555 1
+ 9765 22914
+ 1842 22915
+ 5740 22741
= 22917 22885
= 22741 1
+ 64 4080
+ 9765 22920
+ 2418 1882
+ 846 22922
= 22923 1
+ 9765 4080
+ 64 22925
+ 846 1882
+ 2418 22927
= 22928 9802
spec 11977 4080 11978
refl 22926
law 22931
subst 22929 22925 22867 22930 22932
spec 22206 4080 22207
subst 22924 22926 22868 22933 22934
= 22741 11119
= 22740 1
* 22758 1
* 22760 5
= 22939 1
+ 59 550
+ 69 9619
= 22942 1
+ 64 550
+ 2418 9619
= 22945 9802
refl 22944
law 22947
subst 22946 550 4080 9628 22948
= 22942 9632
refl 22941
law 22951
subst 22950 59 64 2440 22952
subst 22943 22944 22920 22949 22953
spec 22842 1 22848
subst 22940 22941 22920 22954 22955
= 22740 64
refl 22914
law 22958
subst 22957 1555 22758 22860 22959
subst 22937 22938 22920 22956 22960
refl 22915
law 22962
subst 22936 22914 22920 22961 22963
subst 22919 22921 22868 22935 22964
refl 22916
law 22966
subst 22918 22915 22868 22965 22967
+ 1 22741
= 22742 22969
+ 2082 22915
refl 22971
law 22972
subst 22970 2082 1842 22805 22973
subst 22750 22916 22869 22968 22974
subst 22750 22869 22753 22913 22975
subst 22750 22753 22754 22866 22976
subst 22744 128 17 22749 22977
subst 22734 1555 142 22739 22978
mp 22730 22731 22979
intro 22980
mp 22727 2282 22981
intro 22982
gen 22983
mp 131 2282 22984
intro 22985
dne 22986
mp 22723 2282 22987
intro 22988
gen 22989
mp 146 2282 22990
intro 22991
dne 22992
intro 22993
intro 22994
gen 22995
gen 22996
gen 22997
gen 22998
mp 173 22719 22999
intro 23000
+ 4324 1
= 23002 148
imp 23003 89
all 23004
imp 23005 89
+ 2085 1
= 23007 4324
imp 23008 89
all 23009
imp 23010 89
+ 4324 8
= 23012 148
spec 23009 8 2282
+ 2085 18
= 23015 4363
+ 8941 1
= 23015 23017
= 23015 1
+ 5 4389
+ 1 23020
+ 1555 128
+ 8941 4416
= 1 23023
= 23023 1
+ 22758 4363
+ 22760 22106
= 23027 1
+ 1 4389
+ 5 23029
spec 32 4389 9412
+ 547 4363
+ 5 23032
+ 827 22106
+ 17 23034
= 23035 25
= 23034 1
+ 1 4324
+ 5 2085
= 23039 8
spec 9257 127 9258
refl 23038
law 23042
subst 23040 4324 4389 23041 23043
+ 1590 8
+ 5 5264
= 23045 23046
all 23047
spec 34 547 2282
spec 23048 1 23049
spec 4354 127 23050
subst 23037 23038 23029 23044 23051
refl 23033
law 23053
subst 23036 23032 23029 23052 23054
+ 22760 1
+ 17 4352
= 23056 23057
spec 9054 547 9055
spec 23058 4363 23059
subst 23028 23033 23030 23055 23060
subst 23028 23030 23021 23031 23061
+ 22758 128
+ 22760 4416
= 23064 23056
refl 23063
law 23066
subst 23065 128 4363 22183 23067
+ 1 4416
= 23023 23069
refl 23022
law 23071
subst 23070 1555 22758 22860 23072
subst 23025 23063 23026 23068 23073
subst 23025 23026 23021 23062 23074
subst 23024 23022 23021 23075 23072
+ 4389 13
+ 142 827
+ 23078 9106
= 23079 1
+ 1 22758
+ 127 23081
+ 5 22760
+ 142 23083
= 23084 1
+ 127 22758
+ 1 23086
+ 142 22760
+ 5 23088
= 23089 8
+ 142 25
= 23091 22672
spec 9554 5 9555
spec 23092 547 23093
refl 23087
law 23095
subst 23090 23086 23020 23094 23096
spec 4399 22758 9562
subst 23085 23087 23021 23097 23098
+ 547 13
+ 127 23100
+ 827 9106
+ 142 23102
= 23103 143
= 23102 1
+ 1 1555
+ 5 8941
= 23107 8
refl 23106
law 23109
subst 23108 1555 22758 22860 23110
spec 4354 5 23050
subst 23105 23106 23081 23111 23112
refl 23101
law 23114
subst 23104 23100 23081 23113 23115
+ 23078 1
+ 142 4352
= 23117 23118
= 20633 9551
all 23120
spec 23 127 2282
spec 23121 547 23122
spec 23119 13 23123
subst 23080 23101 23082 23116 23124
subst 23080 23082 23021 23099 23125
+ 4389 8
+ 23078 18
= 23128 23117
refl 23127
law 23130
subst 23129 8 13 9354 23131
+ 1 18
= 23015 23133
refl 23012
law 23135
subst 23134 4324 4389 23041 23136
subst 23019 23127 23077 23132 23137
subst 23019 23077 23021 23126 23138
subst 23019 23021 23022 23076 23139
subst 23018 128 17 22749 23140
subst 23016 1555 142 22739 23141
mp 23013 23014 23142
intro 23143
mp 23011 2282 23144
intro 23145
gen 23146
mp 131 2282 23147
intro 23148
dne 23149
mp 23006 2282 23150
intro 23151
gen 23152
mp 146 2282 23153
intro 23154
dne 23155
intro 23156
intro 23157
gen 23158
gen 23159
gen 23160
gen 23161
mp 160 23001 23162
intro 23163
= 4397 17
spec 15778 8 2282
+ 547 18
= 23167 1
= 23167 13
= 1 6864
subst 23170 4416 127 2282 7002
subst 10926 127 4416 23171 14647
+ 1 22106
+ 6864 5
= 1 23174
= 23174 1
+ 7190 5
= 23177 1
+ 5 8262
spec 32 142 9412
+ 17 1555
= 23181 25
spec 4342 1 4343
refl 4398
law 23184
subst 23182 143 8262 23183 23185
+ 7190 1
+ 17 4340
= 23187 23188
spec 9054 142 9055
spec 23189 1 23190
subst 23178 4398 23179 23186 23191
subst 23178 23179 23173 23180 23192
= 23174 13
spec 4342 5 4343
refl 4417
law 23196
subst 23194 4416 22106 23195 23197
subst 23176 22693 23173 23193 23198
subst 23175 4417 23173 23199 23197
+ 142 13
+ 547 9106
= 23202 1
+ 5 6864
= 23204 8
refl 23069
law 23206
subst 23205 4416 22106 23195 23207
spec 4355 1 4356
spec 9553 5 23209
subst 23203 23069 23173 23208 23210
= 23167 4340
refl 4397
law 23213
subst 23212 8 13 9354 23214
subst 23168 23201 23173 23211 23215
subst 23168 23173 4417 23200 23216
subst 23169 4416 127 23172 23217
subst 23168 128 17 22749 23218
mp 23165 23166 23219
intro 23220
mp 15780 2282 23221
intro 23222
gen 23223
mp 131 2282 23224
intro 23225
dne 23226
mp 8608 2282 23227
intro 23228
gen 23229
mp 131 2282 23230
intro 23231
dne 23232
intro 23233
intro 23234
gen 23235
gen 23236
gen 23237
mp 141 23164 23238
intro 23239
= 11688 1
spec 121 0 2282
= 4067 1
subst 23243 5 1 2282 11692
mp 23241 23242 23244
intro 23245
intro 23246
gen 23247
gen 23248
mp 126 23240 23249
intro 23250
= 11713 208
spec 115 51 2282
= 1 6
subst 23254 208 252 11732 22491
subst 11717 252 208 23255 11715
mp 23252 23253 23256
intro 23257
gen 23258
mp 118 23251 23259
intro 23260
spec 110 1 2282
mp 3 23262 18533
intro 23263
gen 23264
mp 113 23261 23265
intro 23266
= 11718 1
spec 105 0 2282
mp 23268 23269 11722
intro 23270
gen 23271
mp 108 23267 23272
intro 23273
* 1 0
= 23275 0
spec 100 0 2282
mul0 1
law 23278
mp 23276 23277 23279
intro 23280
gen 23281
mp 103 23274 23282
intro 23283
spec 95 1 2282
mp 56 23285 3196
intro 23286
gen 23287
mp 98 23284 23288
intro 23289
spec 90 51 2282
mp 53 23291 9209
intro 23292
gen 23293
mp 93 23290 23294
intro 23295
* 69 208
* 17 236
= 23297 23298
imp 84 23299
all 23300
* 59 0
* 5 23275
= 23302 23303
ind 84
* 69 0
= 23306 1
= 18341 70
= 1 19254
refl 23275
law 23310
subst 23309 23275 0 23279 23311
refl 19254
law 23313
subst 23308 0 23275 23312 23314
= 1 18341
mul0 5
law 23317
subst 23316 19254 0 23318 23314
subst 2544 19254 23303 23315 23319
mul0 59
law 23321
subst 23307 0 23303 23320 23322
mp 23304 23305 23323
* 646 6
= 23325 1
+ 82 69
* 646 5
+ 23328 646
= 23329 1
+ 83 69
+ 12390 646
= 23332 1
+ 59 5
* 17 23334
+ 69 17
* 127 23336
= 23337 272
= 1 22080
mulS 5 1
law 23340
refl 236
law 23342
subst 23339 236 23334 23341 23343
refl 23335
law 23345
subst 23338 23334 236 23344 23346
= 1 23337
* 127 433
+ 12390 272
= 23349 23350
spec 9977 59 9978
spec 23351 5 23352
subst 23348 23335 23331 23353 23346
subst 23333 23335 23298 23347 23354
= 23329 11473
refl 23327
law 23357
subst 23356 82 83 2282 23358
subst 23330 23331 23298 23355 23359
mulS 69 1
law 23361
subst 23326 23327 23298 23360 23362
intro 23363
gen 23364
mp 23301 23324 23365
gen 23366
gen 23367
mp 87 23296 23368
intro 23369
* 20594 5
= 23371 1
* 1 18
* 5 20594
= 23374 1
+ 2436 64
+ 9765 2418
= 23377 1
+ 70 64
+ 163 2418
= 23380 1255
spec 66 1 2282
spec 65 5 23382
refl 23379
law 23384
subst 23381 64 59 23383 23385
= 23377 22159
spec 65 17 23382
refl 23376
law 23389
subst 23387 2436 70 23388 23390
subst 23378 23379 77 23386 23391
* 5 128
+ 9765 59
= 23393 23394
spec 73 17 9201
spec 23395 5 23396
subst 23375 23376 77 23392 23397
* 20594 1
* 1 20594
= 23399 23400
spec 66 18 2282
spec 23401 1 23402
subst 23372 23373 77 23398 23403
gen 23404
gen 23405
gen 23406
mp 81 23370 23407
intro 23408
* 17 22284
+ 69 235
= 23410 23411
imp 72 23412
all 23413
* 5 11718
+ 59 19254
= 23415 23416
ind 72
* 17 11688
= 23419 1
= 69 1
+ 59 0
+ 69 0
= 23423 433
refl 23422
law 23425
subst 23424 0 19254 23319 23426
= 1 23423
add0 59
law 23429
subst 23428 23422 59 23430 23426
subst 23421 23422 23416 23427 23431
= 23419 70
refl 23415
law 23434
subst 23433 11718 1 11722 23435
subst 23420 59 23416 23432 23436
mp 23417 23418 23437
* 127 22299
= 23439 1
* 17 9
* 127 22297
= 23442 1
+ 68 17
* 127 18
+ 23445 127
= 23446 1
+ 71 17
+ 646 163
+ 23449 127
= 23450 1
+ 70 17
+ 69 23452
+ 163 127
+ 646 23454
= 23455 647
mulS 17 1
law 23457
subst 22002 235 23452 23458 22004
refl 23453
law 23460
subst 23456 23452 235 23459 23461
+ 23449 1
+ 646 1255
= 23463 23464
+ 14718 1
+ 701 8
= 23466 23467
all 23468
spec 23 69 2282
spec 23469 70 23470
spec 23465 17 23471
subst 23451 23453 23411 23462 23472
= 23446 4363
refl 23444
law 23475
subst 23474 68 71 2282 23476
subst 23447 23448 23411 23473 23477
mulS 17 8
law 23479
subst 23443 23444 23411 23478 23480
= 23439 272
refl 23410
law 23483
subst 23482 22284 9 22302 23484
subst 23440 23441 23411 23481 23485
intro 23486
gen 23487
mp 23414 23438 23488
gen 23489
gen 23490
mp 75 23409 23491
intro 23492
= 236 13236
imp 65 23494
all 23495
= 23275 48
ind 65
= 19254 1
subst 23499 0 48 14655 23279
mp 23497 23498 23500
= 22080 1
= 23336 1
+ 64 5
* 6 17
= 1 23505
spec 62 1 2282
spec 61 5 23507
refl 13236
law 23509
subst 23506 13236 23504 23508 23510
= 23336 42
refl 23334
law 23513
subst 23512 59 64 2282 23514
subst 23503 23504 13236 23511 23515
subst 23502 23334 13236 23516 23341
intro 23517
gen 23518
mp 23496 23501 23519
gen 23520
mp 67 23493 23521
intro 23522
* 6 208
+ 236 208
= 23524 23525
imp 61 23526
all 23527
+ 23275 0
= 21200 23529
ind 61
= 21204 1
+ 19254 0
= 1 23533
add0 23275
law 23535
refl 23529
law 23537
subst 23534 23529 23275 23536 23538
subst 2544 23275 23529 23539 23312
subst 23532 0 23529 23540 21208
mp 23530 23531 23541
* 183 6
= 23543 1
+ 11941 183
= 23545 1
+ 60 6
+ 69 5
+ 23548 183
= 23549 1
+ 60 5
s 23551
+ 23548 17
s 23553
= 23554 1
+ 23334 1
s 23556
+ 23336 5
s 23558
= 23559 1
+ 23334 208
+ 23336 6
= 23562 22516
refl 23561
law 23564
subst 23563 23334 236 23344 23565
= 1 23562
addS 23334 1
law 23568
subst 23567 23561 23557 23569 23565
subst 23560 23561 23525 23566 23570
= 23554 208
+ 23548 1
+ 433 5
= 23573 23574
+ 1525 1
+ 647 5
= 23576 23577
all 23578
spec 29 59 2282
spec 23579 1 23580
spec 23575 5 23581
refl 23552
law 23583
subst 23572 23551 23556 23582 23584
subst 23555 23557 23525 23571 23585
addS 60 5
law 23587
subst 23550 23552 23525 23586 23588
= 23545 22520
subst 23590 58 60 2282 21323
subst 23546 23547 23525 23589 23591
mulS 6 1
law 23593
subst 23544 21321 23525 23592 23594
intro 23595
gen 23596
mp 23528 23542 23597
gen 23598
mp 63 23523 23599
intro 23600
* 51 208
= 23602 208
imp 56 23603
all 23604
* 51 0
= 23606 0
ind 56
mul0 51
law 23609
mp 23607 23608 23610
* 51 6
= 23612 1
+ 55 51
+ 1330 51
= 23615 1
+ 55 0
s 23617
+ 1330 0
s 23619
= 23620 1
subst 16133 55 1 2282 16135
= 23620 208
add0 55
law 23624
refl 23618
law 23626
subst 23623 23617 55 23625 23627
subst 23621 16124 208 23622 23628
addS 55 0
law 23630
subst 23616 23618 208 23629 23631
mulS 51 1
law 23633
subst 23613 23614 208 23632 23634
intro 23635
gen 23636
mp 23605 23611 23637
mp 57 23601 23638
intro 23639
= 9148 1
+ 23275 1
+ 19254 5
= 23643 1
= 23643 13
refl 23642
law 23646
subst 23645 23275 0 23279 23647
subst 23644 2 1 18533 23648
mulS 1 0
law 23650
subst 23641 23642 1 23649 23651
gen 23652
mp 54 23640 23653
intro 23654
* 0 208
= 23656 0
imp 49 23657
all 23658
= 1060 0
ind 49
mp 23660 23661 16727
* 0 6
= 23663 1
+ 48 0
+ 14641 0
= 23666 1
add0 48
law 23668
subst 23667 48 0 2282 23669
mulS 0 1
law 23671
subst 23664 23665 0 23670 23672
intro 23673
gen 23674
mp 23659 23662 23675
mp 50 23655 23676
intro 23677
= 128 25
imp 23679 4947
= 143 8
imp 23681 18581
all 23682
spec 40 17 2282
spec 23683 5 23684
spec 23680 1 23685
= 150 1
= 20120 1
spec 14 5 11714
subst 23688 13 8 23689 2282
subst 23687 42 8 23690 20154
mp 36 23686 23691
intro 23692
gen 23693
gen 23694
gen 23695
mp 47 23678 23696
intro 23697
+ 17 208
= 23699 22284
imp 23700 37
imp 38 23701
all 23702
= 11688 11718
imp 23704 119
ind 38
subst 23243 11718 1 11722 2282
subst 717 11688 1 23707 22532
intro 23708
mp 23705 23706 23709
= 22568 9
inj 25 8
law 23712
+ 127 6
= 23714 1
subst 23715 22284 9 22302 2282
= 1 23714
addS 17 1
law 23718
refl 23699
law 23720
subst 23717 23699 22568 23719 23721
subst 22571 23699 9 23716 23722
mp 23711 23713 23723
mp 36 2282 23724
intro 23725
intro 23726
gen 23727
mp 23703 23710 23728
gen 23729
gen 23730
mp 41 23698 23731
intro 23732
+ 127 18
= 23734 1
+ 20594 5
= 23736 1
+ 9106 1
+ 20683 1
= 23739 9829
spec 9054 17 9055
spec 23740 1 23741
= 23736 13
spec 4364 5 4365
refl 19
law 23745
subst 23743 18 9106 23744 23746
subst 23737 23738 31 23742 23747
= 1 23736
+ 20594 1
= 23750 9828
spec 4419 5 4420
spec 23751 1 23752
subst 23749 19 20 23753 23746
subst 23735 19 31 23748 23754
gen 23755
gen 23756
gen 23757
mp 35 23733 23758
intro 23759
+ 17 13
+ 150 17
= 1 23762
spec 4419 1 4420
spec 9053 5 23764
refl 26
law 23766
subst 23763 26 23761 23765 23767
= 23734 128
refl 20
law 23770
subst 23769 8 13 9354 23771
subst 23735 23761 26 23768 23772
subst 23737 20 26 23773 23753
gen 23774
gen 23775
gen 23776
mp 30 23760 23777
intro 23778
+ 18 208
+ 17 22284
= 23780 23781
imp 21 23782
all 23783
+ 8 0
+ 5 11718
= 23785 23786
ind 21
+ 18 0
= 23789 1
= 18 25
= 1 11688
refl 11718
law 23793
subst 23792 11718 1 11722 23794
refl 8
law 23796
subst 23791 1 11718 23795 23797
add0 8
law 23799
subst 23790 8 23786 23798 23800
mp 23787 23788 23801
+ 20594 6
= 23803 1
s 19
s 23736
= 23806 1
s 20
s 23734
= 23809 1
+ 17 9
+ 127 22297
= 23812 128
refl 23811
law 23814
subst 23813 9 22284 22305 23815
= 1 23812
addS 17 8
law 23818
subst 23817 23811 23808 23819 23815
subst 23810 23811 23781 23816 23820
= 23806 208
refl 23805
law 23823
subst 23822 19 20 2282 23824
subst 23807 23808 23781 23821 23825
addS 18 1
law 23827
subst 23804 23805 23781 23826 23828
intro 23829
gen 23830
mp 23784 23802 23831
gen 23832
gen 23833
mp 24 23779 23834
intro 23835
= 22284 11660
imp 14 23837
all 23838
= 11718 2
ind 14
= 1 20623
refl 2
law 23843
subst 23842 2 1 18533 23844
subst 23241 1 2 23845 11722
mp 23840 23841 23846
s 13
= 1 11663
spec 11 1 2282
spec 10 5 23850
subst 23849 11660 23848 23851 11734
= 22297 208
refl 9
law 23854
subst 23853 8 13 2282 23855
subst 22298 23848 11660 23852 23856
subst 22528 9 11660 23857 22302
intro 23858
gen 23859
mp 23839 23847 23860
gen 23861
mp 16 23836 23862
intro 23863
+ 6 208
s 22284
= 23865 23866
imp 10 23867
all 23868
+ 208 0
= 23870 11719
ind 10
+ 6 0
= 23873 1
subst 22469 1 11718 23795 22491
add0 208
law 23876
subst 23874 208 11719 23875 23877
mp 23871 23872 23878
+ 183 6
= 23880 1
s 7
s 11666
= 23883 1
s 9
s 22297
= 23886 208
refl 23885
law 23888
subst 23887 9 22284 22305 23889
= 23883 208
refl 23882
law 23892
subst 23891 7 9 2282 23893
subst 23884 23885 23866 23890 23894
addS 6 1
law 23896
subst 23881 23882 23866 23895 23897
intro 23898
gen 23899
mp 23869 23879 23900
gen 23901
mp 12 23864 23902
intro 23903
+ 0 208
= 23905 208
imp 3 23906
all 23907
= 16722 0
ind 3
mp 23909 23910 16724
+ 0 6
= 23912 1
s 2
s 20623
= 23915 208
refl 23914
law 23917
subst 23916 2 1 2282 23918
addS 0 1
law 23920
subst 23913 23914 208 23919 23921
intro 23922
gen 23923
mp 23908 23911 23924
mp 4 23904 23925"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 14
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 11
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 10
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 7
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 7
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 14 result6
    (link Peanis.Theory.pa target part6.rest 11 result7
    (link Peanis.Theory.pa target part7.rest 10 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 2 result11
    (link Peanis.Theory.pa target part11.rest 5 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 2 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 7 result17
    (link Peanis.Theory.pa target part17.rest 7 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((n1 * n2) = n0) → ((((∀ n4 : Nat, (((n1 * n4) = n2) → False)) → False) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → ((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → ((((n0 * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n2) = n1)))))) → (((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (n0 = n1)) → (((n0 = n1) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False)) → (((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → False))) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = n1) → False)) → False) → False))) → False)) → False) → False)) → False) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, ((((n2 * n2) * n3) = (n0 * n1)) → False)) → False) → False)))) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False))) → (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False)) → (((((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n0) → False)) → False) → False))) → ((n1 = (Nat.succ 0)) → False)) → False) → (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3)))) → False)) → False) → (((∀ n4 : Nat, ((((n3 * n3) * n4) = n2) → False)) → False) → False)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((n1 * n1) * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n2) = n1)) → ((∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → (((n1 * n2) = n0) → (((∃ n4 : Nat, ((n1 * n4) = n2)) → False) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → (∃ n4 : Nat, (((n3 * n3) * n4) = n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n1 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ (∃ n3 : Nat, (((n2 * n2) * n3) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) ∧ (((n0 * n2) + n3) = n1))))) → ((n0 * n2) = n1)))))) ∧ (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → (n0 = n1)) ∧ ((n0 = n1) → (∃ n2 : Nat, ((n0 * n2) = n1))))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → False))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))) → ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False)))))) ∧ (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) → False))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = n1)) → False))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, (((n2 * n2) * n3) = (n0 * n1))) → False))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = 0) → False) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))) → ((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0)))) ∧ (((∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n0)) → False))) ∧ (n1 = (Nat.succ 0))) → (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n3)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n3))))) → ((∃ n4 : Nat, (((n3 * n3) * n4) = n2)) → False))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((n1 * n1) * n2) = n0)) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) ∧ ((∃ n3 : Nat, (((n2 * n2) * n3) = n0)) ∧ (∃ n3 : Nat, ((n2 + n3) = n1))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))))))))))) :=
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
