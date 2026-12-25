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
* 82 1
+ 86 82
s 87
v n5
* 88 89
s 90
= 85 91
imp 92 10
all 93
imp 94 10
* 2 91
+ 96 83
= 26 97
imp 98 10
all 99
imp 100 10
imp 101 10
imp 95 102
imp 103 10
+ 83 2
= 105 6
imp 106 10
all 107
imp 108 10
+ 6 2
= 110 4
imp 111 10
all 112
imp 113 10
* 82 5
+ 115 6
s 116
* 117 26
s 118
= 105 119
imp 120 10
all 121
imp 122 10
* 2 119
+ 124 82
= 33 125
imp 126 10
all 127
imp 128 10
imp 129 10
imp 123 130
imp 131 10
imp 114 132
imp 109 133
all 134
= 32 89
imp 136 10
all 137
imp 138 10
* 31 5
+ 140 82
s 141
* 142 26
s 143
= 105 144
imp 145 10
all 146
imp 147 10
* 2 144
+ 149 82
= 33 150
imp 151 10
all 152
imp 153 10
imp 154 10
imp 148 155
imp 156 10
imp 139 157
all 158
s 89
+ 160 2
v n9
= 161 162
imp 163 10
all 164
imp 165 10
+ 4 2
= 167 40
imp 168 10
all 169
imp 170 10
= 0 24
s 40
* 89 173
+ 174 4
s 175
v n10
* 176 177
s 178
= 25 179
imp 180 10
all 181
imp 182 10
v n11
* 2 179
+ 185 14
= 184 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 183 191
imp 192 10
+ 174 0
s 194
* 195 177
s 196
= 32 197
imp 198 10
all 199
imp 200 10
* 2 197
+ 202 6
= 184 203
imp 204 10
all 205
imp 206 10
imp 207 10
imp 201 208
imp 209 10
* 33 89
* 26 4
+ 211 212
* 213 14
+ 214 6
s 215
+ 216 2
* 160 173
+ 218 4
s 219
* 220 177
s 221
= 217 222
imp 223 10
all 224
imp 225 10
* 2 222
+ 227 215
= 184 228
imp 229 10
all 230
imp 231 10
imp 232 10
imp 226 233
imp 234 10
imp 210 235
imp 193 236
imp 172 237
imp 171 238
imp 166 239
all 240
all 241
all 242
all 243
all 244
= 6 83
= 2 82
= 105 4
imp 248 10
all 249
imp 250 10
* 83 6
s 252
= 85 253
imp 254 10
all 255
imp 256 10
* 2 253
+ 258 83
= 14 259
imp 260 10
all 261
imp 262 10
imp 263 10
imp 257 264
imp 265 10
= 25 33
imp 267 10
all 268
imp 269 10
* 24 6
s 271
+ 272 2
s 24
* 274 0
s 275
= 273 276
imp 277 10
all 278
imp 279 10
* 2 276
+ 281 271
= 4 282
imp 283 10
all 284
imp 285 10
imp 286 10
imp 280 287
imp 288 10
imp 64 289
imp 270 290
all 291
all 292
+ 5 2
* 160 6
s 295
= 294 296
imp 297 10
all 298
imp 299 10
* 2 296
+ 301 4
= 14 302
imp 303 10
all 304
imp 305 10
imp 306 10
imp 300 307
imp 308 10
imp 309 10
imp 293 310
imp 311 10
imp 312 10
imp 266 313
imp 314 10
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
s 26
* 1 322
+ 323 83
s 324
* 325 40
s 326
= 32 327
imp 328 10
all 329
imp 330 10
* 2 327
+ 332 6
= 162 333
imp 334 10
all 335
imp 336 10
imp 337 10
imp 331 338
imp 339 10
= 2 6
imp 340 341
imp 321 342
all 343
all 344
imp 251 345
imp 139 346
all 347
imp 247 348
imp 246 349
imp 245 350
imp 159 351
imp 135 352
imp 104 353
all 354
all 355
all 356
all 357
all 358
all 359
= 6 82
= 2 83
* 24 160
+ 363 83
s 364
* 365 33
s 366
= 32 367
imp 368 10
all 369
imp 370 10
* 2 367
+ 372 6
= 40 373
imp 374 10
all 375
imp 376 10
imp 377 10
imp 371 378
imp 379 10
imp 380 362
all 381
imp 251 382
imp 139 383
all 384
imp 362 385
imp 361 386
imp 245 387
imp 159 388
imp 135 389
imp 104 390
all 391
all 392
all 393
all 394
all 395
all 396
= 110 83
s 1
+ 399 2
= 400 84
imp 401 10
all 402
imp 403 10
imp 404 361
= 85 1
imp 406 10
all 407
imp 408 10
+ 84 0
= 410 322
s 184
= 25 412
imp 413 10
all 414
imp 415 10
imp 416 290
all 417
all 418
s 162
s 420
* 421 6
s 422
= 161 423
imp 424 10
all 425
imp 426 10
* 2 423
+ 428 89
= 14 429
imp 430 10
all 431
imp 432 10
imp 433 10
imp 427 434
imp 435 10
imp 436 10
imp 419 437
imp 438 10
imp 439 10
imp 266 440
imp 441 10
imp 442 10
all 443
imp 444 10
imp 445 10
all 446
imp 447 10
= 25 84
imp 449 10
all 450
imp 451 10
imp 452 290
all 453
all 454
s 84
* 456 6
s 457
= 294 458
imp 459 10
all 460
imp 461 10
* 2 458
+ 463 4
= 14 464
imp 465 10
all 466
imp 467 10
imp 468 10
imp 462 469
imp 470 10
imp 471 10
imp 455 472
imp 473 10
imp 474 10
imp 266 475
imp 476 10
imp 477 10
all 478
imp 479 10
imp 480 10
all 481
imp 482 10
= 25 40
imp 484 10
all 485
imp 486 10
imp 487 290
all 488
all 489
* 322 6
s 491
= 3 492
imp 493 10
all 494
imp 495 10
* 2 492
+ 497 0
= 14 498
imp 499 10
all 500
imp 501 10
imp 502 10
imp 496 503
imp 504 10
imp 505 10
imp 490 506
imp 507 10
imp 508 10
imp 266 509
imp 510 10
imp 511 10
all 512
imp 513 10
imp 514 10
all 515
imp 516 10
* 6 2
* 518 89
= 519 14
imp 520 10
imp 517 521
imp 522 10
imp 523 10
imp 483 524
imp 525 10
imp 526 10
imp 448 527
imp 528 10
imp 529 10
imp 411 530
imp 531 10
imp 532 10
all 533
imp 534 10
imp 535 10
all 536
imp 537 10
imp 538 10
all 539
imp 540 10
imp 541 10
all 542
imp 543 10
imp 409 544
imp 545 10
imp 405 546
imp 547 10
+ 323 0
s 549
* 550 40
s 551
= 32 552
imp 553 10
all 554
imp 555 10
* 2 552
+ 557 6
= 162 558
imp 559 10
all 560
imp 561 10
imp 562 10
imp 556 563
imp 564 10
imp 565 341
imp 548 566
all 567
all 568
imp 114 569
imp 139 570
all 571
imp 398 572
imp 245 573
imp 159 574
imp 135 575
imp 104 576
all 577
all 578
all 579
all 580
all 581
all 582
imp 30 290
all 584
all 585
imp 23 10
imp 586 587
imp 588 10
imp 589 10
imp 266 590
imp 591 10
imp 592 10
all 593
imp 594 10
imp 595 10
all 596
imp 597 10
imp 598 10
all 599
imp 600 10
all 601
imp 602 10
imp 583 603
imp 604 10
imp 605 10
imp 397 606
imp 607 10
imp 608 10
imp 360 609
imp 610 10
imp 611 10
imp 81 612
imp 613 10"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 112 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 173 108
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 112
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 121 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 112
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 168 112
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 127
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 127 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 197
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 112 17
* 363 59
* 148 70
= 364 365
all 366
all 367
all 368
all 369
= 231 127
imp 371 89
all 372
imp 373 89
= 8 127
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 112
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 168 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 112
imp 428 89
all 429
imp 430 89
imp 204 431
imp 244 432
all 433
= 7 112
imp 435 89
all 436
imp 437 89
* 6 127
s 439
* 440 1
* 298 127
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 169 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 112
imp 505 89
all 506
imp 507 89
= 59 127
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 169 379
imp 523 89
all 524
imp 525 89
v n6
* 168 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 112 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 200 394
all 573
all 574
s 127
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 112
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 204
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 169 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 127
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 127
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 104
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 104
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 128 5
imp 647 89
all 648
imp 649 89
* 168 127
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 112 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 112
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 169 527
imp 695 89
all 696
imp 697 89
* 168 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 0 298
+ 734 0
s 735
* 736 379
s 737
= 733 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 51
= 527 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
* 0 576
+ 752 5
s 753
* 754 527
s 755
= 231 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 0
= 534 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
imp 378 769
imp 244 770
all 771
= 7 379
imp 773 89
all 774
imp 775 89
* 6 576
+ 777 0
s 778
* 779 527
s 780
= 231 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 0
= 534 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 776 794
all 795
+ 578 1
v n9
= 797 798
imp 799 89
all 800
imp 801 89
= 128 705
imp 803 89
all 804
imp 805 89
= 112 168
s 705
* 379 808
+ 809 127
s 810
v n10
* 811 812
s 813
= 169 814
imp 815 89
all 816
imp 817 89
v n11
* 1 814
+ 820 17
= 819 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 818 826
imp 827 89
+ 809 112
s 829
* 830 812
s 831
= 7 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 5
= 819 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
* 534 379
* 527 127
+ 846 847
* 848 17
+ 849 5
s 850
+ 851 1
* 578 808
+ 853 127
s 854
* 855 812
s 856
= 852 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 850
= 819 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 845 870
imp 828 871
imp 807 872
imp 806 873
imp 802 874
all 875
all 876
all 877
all 878
all 879
= 8 379
imp 881 89
all 882
imp 883 89
= 25 527
imp 885 89
all 886
imp 887 89
= 680 17
imp 889 89
all 890
imp 891 89
s 527
* 112 893
+ 894 17
s 895
* 896 705
s 897
= 7 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 5
= 798 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
imp 911 191
imp 892 912
imp 888 913
all 914
all 915
imp 884 916
all 917
imp 880 918
imp 796 919
imp 772 920
imp 751 921
all 922
all 923
all 924
all 925
all 926
all 927
* 17 578
+ 929 17
s 930
* 931 534
s 932
= 7 933
imp 934 89
all 935
imp 936 89
* 1 933
+ 938 5
= 705 939
imp 940 89
all 941
imp 942 89
imp 943 89
imp 937 944
imp 945 89
= 1 51
imp 946 947
all 948
imp 378 949
imp 884 950
all 951
imp 880 952
imp 796 953
imp 772 954
imp 751 955
all 956
all 957
all 958
all 959
all 960
all 961
* 51 5
s 963
= 733 964
imp 965 89
all 966
imp 967 89
* 1 964
+ 969 51
= 17 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 968 975
imp 976 89
= 169 0
imp 978 89
all 979
imp 980 89
* 168 5
s 982
+ 983 1
s 168
* 985 112
s 986
= 984 987
imp 988 89
all 989
imp 990 89
* 1 987
+ 992 982
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 991 998
imp 999 89
imp 340 1000
imp 981 1001
all 1002
all 1003
= 680 964
imp 1005 89
all 1006
imp 1007 89
+ 969 112
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 1016 89
imp 1004 1017
imp 1018 89
imp 1019 89
imp 977 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 947
all 1029
imp 977 89
imp 1004 1031
imp 1032 89
imp 1033 89
imp 977 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 168 705
s 1043
= 7 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 5
= 798 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
imp 1057 543
imp 526 1058
all 1059
all 1060
= 169 112
imp 1062 89
all 1063
imp 1064 89
= 379 658
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 656 1070
imp 1071 89
imp 1072 543
imp 1065 1073
imp 1061 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
imp 698 1001
all 1083
all 1084
imp 694 89
imp 1085 1086
imp 1087 89
imp 1088 89
imp 977 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
= 169 893
imp 1098 89
all 1099
imp 1100 89
imp 1101 1001
all 1102
all 1103
* 576 112
s 1105
+ 1106 1
s 576
* 1108 5
s 1109
= 1107 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 1105
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1104 1124
imp 1125 89
imp 1126 89
imp 977 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1097 1135
all 1136
all 1137
imp 1097 89
all 1139
imp 1140 89
all 1141
= 680 1110
imp 1143 89
all 1144
imp 1145 89
+ 1115 112
= 17 1147
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
imp 1146 1152
imp 1153 89
imp 1154 89
imp 1104 1155
imp 1156 89
imp 1157 89
imp 977 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 169 534
imp 1167 89
all 1168
imp 1169 89
imp 1170 1001
all 1171
all 1172
* 578 5
s 1174
= 680 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 112
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 977 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
* 168 1
= 5 1201
imp 1202 89
imp 1200 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1166 1208
all 1209
all 1210
= 577 1175
imp 1212 89
all 1213
imp 1214 89
+ 1180 127
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1215 1221
imp 1222 89
imp 1223 89
imp 1173 1224
imp 1225 89
imp 1226 89
imp 977 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1200 104
imp 1235 1236
all 1237
all 1238
all 1239
s 534
= 169 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 1001
all 1246
all 1247
s 578
* 1249 5
s 1250
= 680 1251
imp 1252 89
all 1253
imp 1254 89
* 1 1251
+ 1256 112
= 17 1257
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
imp 1255 1262
imp 1263 89
imp 1264 89
imp 1248 1265
imp 1266 89
imp 1267 89
imp 977 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
= 1 982
imp 1276 1277
imp 1235 1278
all 1279
all 1280
all 1281
= 5 51
* 298 893
+ 1284 51
s 1285
* 1286 705
s 1287
= 7 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 5
= 798 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
= 1 5
imp 1301 1302
imp 1235 1303
all 1304
all 1305
imp 374 1306
imp 776 1307
all 1308
imp 191 1309
imp 1283 1310
imp 880 1311
imp 796 1312
imp 772 1313
imp 751 1314
all 1315
all 1316
all 1317
all 1318
all 1319
all 1320
= 5 0
* 168 578
+ 1323 51
s 1324
* 1325 534
s 1326
= 7 1327
imp 1328 89
all 1329
imp 1330 89
* 1 1327
+ 1332 5
= 705 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1331 1338
imp 1339 89
imp 1340 947
all 1341
imp 374 1342
imp 776 1343
all 1344
imp 947 1345
imp 1322 1346
imp 880 1347
imp 796 1348
imp 772 1349
imp 751 1350
all 1351
all 1352
all 1353
all 1354
all 1355
all 1356
imp 892 191
+ 379 112
= 1359 527
= 169 819
imp 1361 89
all 1362
imp 1363 89
imp 1364 1001
all 1365
all 1366
s 798
* 1368 5
s 1369
= 797 1370
imp 1371 89
all 1372
imp 1373 89
* 1 1370
+ 1375 379
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1374 1381
imp 1382 89
imp 1383 89
imp 1367 1384
imp 1385 89
imp 1386 89
imp 977 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
= 169 812
imp 1396 89
all 1397
imp 1398 89
imp 1399 1001
all 1400
all 1401
* 808 5
s 1403
= 577 1404
imp 1405 89
all 1406
imp 1407 89
* 1 1404
+ 1409 127
= 17 1410
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
imp 1408 1415
imp 1416 89
imp 1417 89
imp 1402 1418
imp 1419 89
imp 1420 89
imp 977 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
= 169 705
imp 1430 89
all 1431
imp 1432 89
imp 1433 1001
all 1434
all 1435
* 893 5
s 1437
= 680 1438
imp 1439 89
all 1440
imp 1441 89
* 1 1438
+ 1443 112
= 17 1444
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
imp 1442 1449
imp 1450 89
imp 1451 89
imp 1436 1452
imp 1453 89
imp 1454 89
imp 977 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 59 127
= 1464 17
imp 1465 89
imp 1463 1466
imp 1467 89
imp 1468 89
imp 1429 1469
imp 1470 89
imp 1471 89
imp 1395 1472
imp 1473 89
imp 1474 89
imp 1360 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 390 1489
imp 1490 89
imp 1358 1491
imp 1492 89
imp 1493 191
imp 892 1494
all 1495
all 1496
all 1497
= 169 168
imp 1499 89
all 1500
imp 1501 89
imp 1502 191
= 169 17
imp 1504 89
all 1505
imp 1506 89
+ 578 112
= 1508 379
= 797 1404
imp 1510 89
all 1511
imp 1512 89
+ 1409 379
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1402 1522
imp 1523 89
imp 1524 89
imp 977 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
s 812
= 169 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 1001
all 1539
all 1540
s 808
* 1542 5
s 1543
= 577 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 127
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1541 1558
imp 1559 89
imp 1560 89
imp 977 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 1469
imp 1570 89
imp 1571 89
imp 1533 1572
imp 1573 89
imp 1574 89
imp 1509 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1507 1589
imp 1590 89
imp 1503 1591
imp 1592 89
imp 1593 191
all 1594
all 1595
= 0 0
imp 186 1597
+ 127 112
= 1599 379
= 169 798
imp 1601 89
all 1602
imp 1603 89
imp 1604 1001
all 1605
all 1606
* 1241 5
s 1608
= 577 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 127
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1607 1623
imp 1624 89
imp 1625 89
imp 977 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
* 59 0
= 1635 17
imp 1636 89
imp 1463 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 1642 89
imp 1533 1643
imp 1644 89
imp 1645 89
imp 1600 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 204 1660
imp 1661 89
imp 1598 1662
imp 1663 89
imp 186 1664
all 1665
all 1666
+ 1241 1
= 1668 527
imp 1669 89
all 1670
imp 1671 89
= 127 0
imp 1672 1673
+ 527 1
= 1675 534
imp 1676 89
all 1677
imp 1678 89
+ 798 112
= 1680 812
v n15
= 169 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 1001
all 1687
all 1688
v n13
s 1690
* 1691 5
s 1692
= 797 1693
imp 1694 89
all 1695
imp 1696 89
* 1 1693
+ 1698 379
= 17 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1697 1704
imp 1705 89
imp 1706 89
imp 1689 1707
imp 1708 89
imp 1709 89
imp 977 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
v n14
= 169 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 1001
all 1724
all 1725
v n12
s 1727
* 1728 5
s 1729
= 577 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 89
imp 1726 1744
imp 1745 89
imp 1746 89
imp 977 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
* 59 705
= 1756 17
imp 1757 89
imp 1463 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 1718 1764
imp 1765 89
imp 1766 89
imp 1681 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1679 1781
imp 1782 89
imp 1674 1783
imp 1784 89
imp 1465 1785
imp 1463 1786
imp 1429 1787
imp 1395 1788
imp 1360 1789
all 1790
all 1791
all 1792
all 1793
all 1794
all 1795
all 1796
= 7 0
imp 1798 89
all 1799
imp 1800 89
= 51 0
imp 1801 1802
+ 0 112
= 1804 127
= 797 1609
imp 1806 89
all 1807
imp 1808 89
+ 1614 379
= 17 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1817 89
imp 1607 1818
imp 1819 89
imp 1820 89
imp 977 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 577 964
imp 1830 89
all 1831
imp 1832 89
+ 969 127
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1004 1842
imp 1843 89
imp 1844 89
imp 977 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
* 59 51
= 1854 17
imp 1855 89
imp 1463 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 1861 89
imp 1829 1862
imp 1863 89
imp 1864 89
imp 1805 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 97 1879
imp 1880 89
imp 1803 1881
imp 1882 89
all 1883
imp 186 89
imp 1885 204
all 1886
all 1887
imp 1463 1465
imp 1429 1889
imp 1395 1890
imp 1360 1891
imp 1785 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
all 1899
+ 298 17
= 1901 127
= 797 127
imp 1903 89
all 1904
imp 1905 89
imp 1906 1322
= 128 379
imp 1908 89
all 1909
imp 1910 89
+ 534 112
= 1912 705
= 169 1690
imp 1914 89
all 1915
imp 1916 89
imp 1917 1001
all 1918
all 1919
s 819
* 1921 5
s 1922
= 797 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 379
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 977 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
= 169 1727
imp 1949 89
all 1950
imp 1951 89
imp 1952 1001
all 1953
all 1954
* 1534 5
s 1956
= 577 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 127
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
imp 1970 89
imp 1955 1971
imp 1972 89
imp 1973 89
imp 977 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
* 59 379
= 1983 17
imp 1984 89
imp 1463 1985
imp 1986 89
imp 1987 89
imp 1982 1988
imp 1989 89
imp 1990 89
imp 1948 1991
imp 1992 89
imp 1993 89
imp 1913 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 1911 2008
imp 2009 89
imp 1907 2010
imp 2011 89
= 797 576
imp 2013 89
all 2014
imp 2015 89
imp 2016 191
= 577 379
imp 2018 89
all 2019
imp 2020 89
+ 1241 112
= 2022 705
= 169 1728
imp 2024 89
all 2025
imp 2026 89
imp 2027 1001
all 2028
all 2029
s 1534
* 2031 5
s 2032
= 577 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 977 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1469
imp 2059 89
imp 2060 89
imp 1948 2061
imp 2062 89
imp 2063 89
imp 2023 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2021 2078
imp 2079 89
imp 2017 2080
imp 2081 89
+ 1249 1
= 2083 576
imp 2084 89
all 2085
imp 2086 89
imp 2087 216
= 2022 808
= 169 1691
imp 2090 89
all 2091
imp 2092 89
imp 2093 1001
all 2094
all 2095
s 1921
* 2097 5
s 2098
= 797 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 379
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2096 2113
imp 2114 89
imp 2115 89
imp 977 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
+ 379 127
* 59 2125
= 2126 17
imp 2127 89
imp 1463 2128
imp 2129 89
imp 2130 89
imp 2058 2131
imp 2132 89
imp 2133 89
imp 2124 2134
imp 2135 89
imp 2136 89
imp 2089 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 582 2151
imp 2152 89
imp 2088 2153
imp 2154 89
imp 2082 2155
imp 2012 2156
imp 1902 2157
all 2158
all 2159
all 2160
all 2161
all 2162
imp 1097 244
all 2164
all 2165
= 577 112
imp 2167 89
all 2168
imp 2169 89
imp 2170 1322
= 113 127
imp 2172 89
all 2173
imp 2174 89
+ 527 112
= 2176 534
= 797 1957
imp 2178 89
all 2179
imp 2180 89
+ 1962 379
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 2189 89
imp 1955 2190
imp 2191 89
imp 2192 89
imp 977 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
= 577 1370
imp 2202 89
all 2203
imp 2204 89
+ 1375 127
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2213 89
imp 1367 2214
imp 2215 89
imp 2216 89
imp 977 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 1988
imp 2226 89
imp 2227 89
imp 2201 2228
imp 2229 89
imp 2230 89
imp 2177 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2175 2245
imp 2246 89
imp 2171 2247
imp 2248 89
imp 2170 191
imp 2225 1469
imp 2251 89
imp 2252 89
imp 2201 2253
imp 2254 89
imp 2255 89
imp 2177 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2175 2270
imp 2271 89
imp 2250 2272
imp 2273 89
imp 2274 104
imp 2249 2275
all 2276
all 2277
all 2278
all 2279
imp 180 1802
= 1599 127
imp 1634 1859
imp 2283 89
imp 2284 89
imp 1829 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 92 2302
imp 2303 89
imp 2281 2304
imp 2305 89
all 2306
= 577 298
imp 2308 89
all 2309
imp 2310 89
imp 2311 191
= 680 127
imp 2313 89
all 2314
imp 2315 89
+ 893 112
= 2317 534
= 169 1921
imp 2319 89
all 2320
imp 2321 89
imp 2322 1001
all 2323
all 2324
s 1368
* 2326 5
s 2327
= 577 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 127
= 17 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
imp 2341 89
imp 2325 2342
imp 2343 89
imp 2344 89
imp 977 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 1469
imp 2354 89
imp 2355 89
imp 2201 2356
imp 2357 89
imp 2358 89
imp 2318 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2316 2373
imp 2374 89
imp 2312 2375
imp 2376 89
+ 1108 1
= 2378 298
imp 2379 89
all 2380
imp 2381 89
imp 2382 216
= 680 576
imp 2384 89
all 2385
imp 2386 89
= 2317 1241
= 797 2033
imp 2389 89
all 2390
imp 2391 89
+ 2038 379
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 2030 2401
imp 2402 89
imp 2403 89
imp 977 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2353 2131
imp 2413 89
imp 2414 89
imp 2412 2415
imp 2416 89
imp 2417 89
imp 2388 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2387 2432
imp 2433 89
imp 2383 2434
imp 2435 89
imp 2377 2436
imp 2249 2437
all 2438
all 2439
all 2440
all 2441
imp 1493 89
all 2443
imp 2444 89
all 2445
all 2446
= 7 51
imp 2448 89
all 2449
imp 2450 89
imp 2451 191
+ 51 112
= 2453 127
= 169 51
imp 2455 89
all 2456
imp 2457 89
imp 2458 1001
all 2459
all 2460
* 732 5
s 2462
= 577 2463
imp 2464 89
all 2465
imp 2466 89
* 1 2463
+ 2468 127
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2467 2474
imp 2475 89
imp 2476 89
imp 2461 2477
imp 2478 89
imp 2479 89
imp 977 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 1469
imp 2489 89
imp 2490 89
imp 1829 2491
imp 2492 89
imp 2493 89
imp 2454 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 244 2508
imp 2509 89
imp 2452 2510
imp 2511 89
all 2512
imp 2458 191
= 2453 379
imp 1533 2491
imp 2516 89
imp 2517 89
imp 2515 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 240 2532
imp 2533 89
imp 2514 2534
imp 2535 89
imp 2536 1302
all 2537
all 2538
= 17 0
imp 2087 2540
* 59 527
= 2542 17
imp 2543 89
imp 1463 2544
imp 2545 89
imp 2546 89
imp 2058 2547
imp 2548 89
imp 2549 89
imp 2124 2550
imp 2551 89
imp 2552 89
imp 2089 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 582 2567
imp 2568 89
imp 2541 2569
imp 2570 89
= 17 8
imp 2082 2572
imp 2012 2573
imp 2571 2574
all 2575
all 2576
all 2577
all 2578
all 2579
= 8 51
s 298
+ 2582 1
= 2583 732
imp 2584 89
all 2585
imp 2586 89
imp 2587 1322
= 733 298
imp 2589 89
all 2590
imp 2591 89
+ 732 112
= 2593 893
= 797 2328
imp 2595 89
all 2596
imp 2597 89
+ 2333 379
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 2606 89
imp 2325 2607
imp 2608 89
imp 2609 89
imp 977 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 169 732
imp 2619 89
all 2620
imp 2621 89
imp 2622 1001
all 2623
all 2624
s 732
* 2626 5
s 2627
= 577 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 127
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
imp 2641 89
imp 2625 2642
imp 2643 89
imp 2644 89
imp 977 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 1988
imp 2654 89
imp 2655 89
imp 2618 2656
imp 2657 89
imp 2658 89
imp 2594 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2592 2673
imp 2674 89
imp 2588 2675
imp 2676 89
+ 1284 112
s 2678
* 2679 705
s 2680
= 7 2681
imp 2682 89
all 2683
imp 2684 89
* 1 2681
+ 2686 5
= 798 2687
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2685 2692
imp 2693 89
imp 2694 1302
imp 2677 2695
all 2696
all 2697
imp 378 2698
imp 776 2699
all 2700
imp 2581 2701
imp 880 2702
imp 796 2703
imp 772 2704
imp 751 2705
all 2706
all 2707
all 2708
all 2709
all 2710
all 2711
imp 1142 89
imp 2712 2713
imp 2714 89
imp 2715 89
imp 1357 2716
imp 2717 89
imp 2718 89
imp 1321 2719
imp 2720 89
hyp
mp 731 2722 2722
mp 1321 2722 2722
mp 1357 2722 2722
mp 2712 2722 2722
mp 1142 2726 2722
intro 2727
mp 2715 2725 2728
intro 2729
mp 2718 2724 2730
intro 2731
mp 2721 2723 2732
intro 2733
intro 2734
s 6
+ 2736 1
= 2737 379
imp 2738 89
all 2739
imp 2740 89
= 7 127
imp 2742 89
all 2743
imp 2744 89
s 2582
+ 2746 1
= 2747 732
imp 2748 89
all 2749
imp 2750 89
imp 2751 1322
= 733 2582
imp 2753 89
all 2754
imp 2755 89
s 893
= 2593 2757
= 169 2097
imp 2759 89
all 2760
imp 2761 89
imp 2762 1001
all 2763
all 2764
s 2326
* 2766 5
s 2767
= 797 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 379
= 17 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
imp 2781 89
imp 2765 2782
imp 2783 89
imp 2784 89
imp 977 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 2656
imp 2794 89
imp 2795 89
imp 2758 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2756 2810
imp 2811 89
imp 2752 2812
imp 2813 89
* 2582 893
+ 2815 298
s 2816
* 2817 705
s 2818
= 7 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 5
= 798 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 1302
imp 2814 2833
all 2834
all 2835
imp 2745 2836
imp 2741 2837
imp 2700 2838
all 2839
= 2 112
imp 2841 89
all 2842
imp 2843 89
= 733 732
imp 2845 89
all 2846
imp 2847 89
imp 2848 1322
= 733 51
imp 2850 89
all 2851
imp 2852 89
= 2593 51
= 797 2463
imp 2855 89
all 2856
imp 2857 89
+ 2468 379
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
imp 2461 2867
imp 2868 89
imp 2869 89
imp 977 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 2656
imp 2879 89
imp 2880 89
imp 2854 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2853 2895
imp 2896 89
imp 2849 2897
imp 2898 89
* 51 578
+ 2900 0
s 2901
* 2902 534
s 2903
= 7 2904
imp 2905 89
all 2906
imp 2907 89
* 1 2904
+ 2909 5
= 705 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
imp 2908 2915
imp 2916 89
imp 2917 1302
imp 2899 2918
all 2919
all 2920
imp 2844 2921
imp 374 2922
ind 2700
= 1 17
imp 2848 191
imp 2653 1469
imp 2927 89
imp 2928 89
imp 2878 2929
imp 2930 89
imp 2931 89
imp 2854 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2853 2946
imp 2947 89
imp 2926 2948
imp 2949 89
imp 2950 191
spec 1595 51 2722
spec 2951 5 2952
mp 2899 2953 2722
refl 5
law 2955
subst 2925 5 0 2954 2956
= 231 2904
imp 2958 89
all 2959
imp 2960 89
+ 2909 0
= 705 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
* 51 893
+ 2970 0
s 2971
* 2972 705
s 2973
= 169 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 17
= 798 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
= 7 2974
imp 2988 89
all 2989
imp 2990 89
+ 2979 5
= 798 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 104
imp 2987 3000
* 51 1241
+ 3002 0
s 3003
* 3004 798
s 3005
= 169 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 17
= 812 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
= 7 3006
imp 3020 89
all 3021
imp 3022 89
+ 3011 5
= 812 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3023 3029
imp 3030 89
imp 3031 104
imp 3019 3032
all 3033
* 298 812
s 3035
= 169 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 17
= 819 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
= 7 3036
imp 3050 89
all 3051
imp 3052 89
+ 3041 5
= 819 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 3061 104
imp 3049 3062
all 3063
all 3064
* 51 576
+ 3066 0
= 1727 477
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 475 3072
imp 3073 89
= 1727 632
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 631 3079
imp 3080 89
imp 3081 104
imp 3074 3082
all 3083
all 3084
all 3085
spec 645 534 2722
spec 3086 527 3087
spec 3065 3067 3088
spec 3034 1 3089
spec 3001 0 3090
mp 2917 3091 2722
= 231 527
imp 3093 89
all 3094
imp 3095 89
= 7 534
imp 3097 89
all 3098
imp 3099 89
* 6 893
+ 3101 0
s 3102
* 3103 705
s 3104
= 231 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 0
= 798 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
imp 3100 3118
spec 3119 0 2722
mp 3096 3120 2722
mp 2969 3092 3121
subst 104 0 5 2957 3122
intro 3123
intro 3124
gen 3125
gen 3126
intro 3127
intro 3128
mp 2923 2924 3129
= 2378 732
imp 3131 89
all 3132
imp 3133 89
imp 3134 191
= 733 576
imp 3136 89
all 3137
imp 3138 89
= 2593 1241
imp 2412 2929
imp 3141 89
imp 3142 89
imp 3140 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3139 3157
imp 3158 89
imp 3135 3159
imp 3160 89
imp 3161 89
all 3162
= 2083 17
imp 3164 89
all 3165
imp 3166 89
imp 3167 191
= 25 578
imp 3169 89
all 3170
imp 3171 89
= 1359 808
imp 2124 1472
imp 3174 89
imp 3175 89
imp 3173 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3172 3190
imp 3191 89
imp 3168 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
spec 2446 168 2722
spec 3197 732 3198
= 5 17
= 2083 51
imp 3201 89
all 3202
imp 3203 89
imp 3204 191
= 231 578
imp 3206 89
all 3207
imp 3208 89
= 2453 808
imp 2124 2491
imp 3211 89
imp 3212 89
imp 3210 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3209 3227
imp 3228 89
imp 3205 3229
imp 3230 89
imp 3231 89
all 3232
+ 2757 1
= 3234 17
imp 3235 89
all 3236
imp 3237 89
imp 3238 191
= 25 893
imp 3240 89
all 3241
imp 3242 89
= 1359 1368
s 1719
= 169 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 1001
all 3250
all 3251
s 1728
* 3253 5
s 3254
= 797 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 379
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
imp 3268 89
imp 3252 3269
imp 3270 89
imp 3271 89
imp 977 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 1472
imp 3281 89
imp 3282 89
imp 3244 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3243 3297
imp 3298 89
imp 3239 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
spec 2446 298 2722
spec 3304 51 3305
= 17 112
* 893 1368
+ 3308 527
s 3309
* 3310 819
s 3311
= 7 3312
imp 3313 89
all 3314
imp 3315 89
* 1 3312
+ 3317 5
= 1727 3318
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 3316 3323
imp 3324 89
imp 3325 89
all 3326
* 168 1727
s 3328
= 7 3329
imp 3330 89
all 3331
imp 3332 89
* 1 3329
+ 3334 5
= 1690 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3333 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
* 576 1241
+ 3346 127
= 1719 333
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 322 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
all 3357
spec 350 812 2722
spec 3358 798 3359
spec 3345 3347 3360
= 112 127
* 1241 1534
+ 3363 1241
s 3364
* 3365 1727
s 3366
= 7 3367
imp 3368 89
all 3369
imp 3370 89
* 1 3367
+ 3372 5
= 1690 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3371 3378
imp 3379 89
imp 3380 89
all 3381
* 168 1690
s 3383
= 7 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 5
= 1719 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
+ 853 578
= 1682 333
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 322 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
all 3411
spec 350 819 2722
spec 3412 812 3413
spec 3400 3401 3414
= 127 379
= 379 1
* 705 893
* 534 893
+ 3418 3419
* 3420 1
+ 3421 5
* 798 1241
* 705 1241
+ 3423 3424
* 3425 5
+ 3426 17
= 3427 1
+ 1241 127
= 3429 1
+ 17 112
= 1 527
s 1241
+ 3433 1
= 3434 732
imp 3435 89
all 3436
imp 3437 89
= 112 0
imp 3438 3439
= 733 1241
imp 3441 89
all 3442
imp 3443 89
= 2593 1534
s 1682
= 169 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 1001
all 3451
all 3452
s 1691
* 3454 5
s 3455
= 797 3456
imp 3457 89
all 3458
imp 3459 89
* 1 3456
+ 3461 379
= 17 3462
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
imp 3460 3467
imp 3468 89
imp 3469 89
imp 3453 3470
imp 3471 89
imp 3472 89
imp 977 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
* 59 534
= 3482 17
imp 3483 89
imp 1463 3484
imp 3485 89
imp 3486 89
imp 2653 3487
imp 3488 89
imp 3489 89
imp 3481 3490
imp 3491 89
imp 3492 89
imp 3445 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3444 3507
imp 3508 89
imp 3440 3509
imp 3510 89
= 3434 51
imp 3512 89
all 3513
imp 3514 89
imp 3515 2540
= 231 1241
imp 3517 89
all 3518
imp 3519 89
= 2453 1534
imp 2488 2547
imp 3522 89
imp 3523 89
imp 3481 3524
imp 3525 89
imp 3526 89
imp 3521 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3520 3541
imp 3542 89
imp 3516 3543
imp 3544 89
s 3433
+ 3546 1
= 3547 732
imp 3548 89
all 3549
imp 3550 89
= 379 0
imp 3551 3552
= 733 3433
imp 3554 89
all 3555
imp 3556 89
= 2593 2031
s 3446
= 169 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 1001
all 3564
all 3565
s 3454
* 3567 5
s 3568
= 797 3569
imp 3570 89
all 3571
imp 3572 89
* 1 3569
+ 3574 379
= 17 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3573 3580
imp 3581 89
imp 3582 89
imp 3566 3583
imp 3584 89
imp 3585 89
imp 977 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
* 59 798
= 3595 17
imp 3596 89
imp 1463 3597
imp 3598 89
imp 3599 89
imp 2653 3600
imp 3601 89
imp 3602 89
imp 3594 3603
imp 3604 89
imp 3605 89
imp 3558 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3557 3620
imp 3621 89
imp 3553 3622
imp 3623 89
s 1542
+ 3625 1
= 3626 732
imp 3627 89
all 3628
imp 3629 89
= 527 0
imp 3630 3631
= 733 1542
imp 3633 89
all 3634
imp 3635 89
= 2593 2097
v n16
s 3638
s 3639
= 169 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 1001
all 3645
all 3646
s 3245
s 3648
* 3649 5
s 3650
= 797 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 379
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3647 3665
imp 3666 89
imp 3667 89
imp 977 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
* 59 812
= 3677 17
imp 3678 89
imp 1463 3679
imp 3680 89
imp 3681 89
imp 2653 3682
imp 3683 89
imp 3684 89
imp 3676 3685
imp 3686 89
imp 3687 89
imp 3637 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3636 3702
imp 3703 89
imp 3632 3704
imp 3705 89
+ 1542 1
= 3707 51
imp 3708 89
all 3709
imp 3710 89
imp 3711 3439
= 231 808
imp 3713 89
all 3714
imp 3715 89
= 2453 1921
= 169 3639
imp 3718 89
all 3719
imp 3720 89
imp 3721 1001
all 3722
all 3723
* 3648 5
s 3725
= 797 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 379
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3724 3740
imp 3741 89
imp 3742 89
imp 977 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 2488 3487
imp 3752 89
imp 3753 89
imp 3751 3754
imp 3755 89
imp 3756 89
imp 3717 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3716 3771
imp 3772 89
imp 3712 3773
imp 3774 89
= 3707 732
imp 3776 89
all 3777
imp 3778 89
imp 3779 191
= 733 808
imp 3781 89
all 3782
imp 3783 89
= 2593 1921
imp 3751 2929
imp 3786 89
imp 3787 89
imp 3785 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3784 3802
imp 3803 89
imp 3780 3804
imp 3805 89
= 527 113
imp 3806 3807
imp 3775 3808
imp 3706 3809
+ 2766 1
= 3811 732
imp 3812 89
all 3813
imp 3814 89
= 534 0
imp 3815 3816
= 733 2326
imp 3818 89
all 3819
imp 3820 89
= 2593 3253
v n17
s 3823
s 3824
= 169 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 1001
all 3830
all 3831
s 3559
* 3833 5
s 3834
= 797 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 379
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3832 3849
imp 3850 89
imp 3851 89
imp 977 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
* 59 819
= 3861 17
imp 3862 89
imp 1463 3863
imp 3864 89
imp 3865 89
imp 2653 3866
imp 3867 89
imp 3868 89
imp 3860 3869
imp 3870 89
imp 3871 89
imp 3822 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3821 3886
imp 3887 89
imp 3817 3888
imp 3889 89
+ 2326 1
= 3891 51
imp 3892 89
all 3893
imp 3894 89
imp 3895 1322
= 231 1368
imp 3897 89
all 3898
imp 3899 89
= 2453 1728
= 169 3824
imp 3902 89
all 3903
imp 3904 89
imp 3905 1001
all 3906
all 3907
* 3559 5
s 3909
= 797 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 379
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
imp 3923 89
imp 3908 3924
imp 3925 89
imp 3926 89
imp 977 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 2488 1988
imp 3936 89
imp 3937 89
imp 3935 3938
imp 3939 89
imp 3940 89
imp 3901 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3900 3955
imp 3956 89
imp 3896 3957
imp 3958 89
= 3891 732
imp 3960 89
all 3961
imp 3962 89
imp 3963 191
= 733 1368
imp 3965 89
all 3966
imp 3967 89
= 2593 1728
imp 3935 2929
imp 3970 89
imp 3971 89
imp 3969 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3968 3986
imp 3987 89
imp 3964 3988
imp 3989 89
= 534 8
imp 3990 3991
imp 3959 3992
imp 3890 3993
all 3994
s 2031
+ 3996 1
= 3997 732
imp 3998 89
all 3999
imp 4000 89
imp 4001 2540
= 733 2031
imp 4003 89
all 4004
imp 4005 89
= 2593 3454
v n18
s 4008
s 4009
= 169 4010
imp 4011 89
all 4012
imp 4013 89
imp 4014 1001
all 4015
all 4016
s 3640
* 4018 5
s 4019
= 797 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 379
= 17 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
imp 4033 89
imp 4017 4034
imp 4035 89
imp 4036 89
imp 977 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 2653 2547
imp 4046 89
imp 4047 89
imp 4045 4048
imp 4049 89
imp 4050 89
imp 4007 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4006 4065
imp 4066 89
imp 4002 4067
imp 4068 89
+ 2031 1
= 4070 51
imp 4071 89
all 4072
imp 4073 89
imp 4074 1322
= 231 1534
imp 4076 89
all 4077
imp 4078 89
= 2453 1691
= 169 4009
imp 4081 89
all 4082
imp 4083 89
imp 4084 1001
all 4085
all 4086
* 3640 5
s 4088
= 797 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 379
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 89
imp 4087 4103
imp 4104 89
imp 4105 89
imp 977 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 3938
imp 4115 89
imp 4116 89
imp 4080 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4079 4131
imp 4132 89
imp 4075 4133
imp 4134 89
= 4070 732
imp 4136 89
all 4137
imp 4138 89
imp 4139 191
= 733 1534
imp 4141 89
all 4142
imp 4143 89
= 2593 1691
imp 4114 2929
imp 4146 89
imp 4147 89
imp 4145 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4144 4162
imp 4163 89
imp 4140 4164
imp 4165 89
imp 4166 2572
imp 4135 4167
imp 4069 4168
all 4169
all 4170
s 2097
+ 4172 1
= 4173 576
imp 4174 89
all 4175
imp 4176 89
imp 4177 2540
= 577 2097
imp 4179 89
all 4180
imp 4181 89
= 2022 3648
v n19
s 4184
s 4185
= 169 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 1001
all 4191
all 4192
s 3825
* 4194 5
s 4195
= 797 4196
imp 4197 89
all 4198
imp 4199 89
* 1 4196
+ 4201 379
= 17 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
imp 4200 4207
imp 4208 89
imp 4209 89
imp 4193 4210
imp 4211 89
imp 4212 89
imp 977 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 2550
imp 4222 89
imp 4223 89
imp 4183 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4182 4238
imp 4239 89
imp 4178 4240
imp 4241 89
+ 2097 1
= 4243 127
imp 4244 89
all 4245
imp 4246 89
imp 4247 1322
= 128 1921
imp 4249 89
all 4250
imp 4251 89
= 1912 3245
= 169 4185
imp 4254 89
all 4255
imp 4256 89
imp 4257 1001
all 4258
all 4259
* 3825 5
s 4261
= 797 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 379
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 89
imp 4260 4276
imp 4277 89
imp 4278 89
imp 977 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 1991
imp 4288 89
imp 4289 89
imp 4253 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4252 4304
imp 4305 89
imp 4248 4306
imp 4307 89
= 4243 576
imp 4309 89
all 4310
imp 4311 89
imp 4312 191
= 577 1921
imp 4314 89
all 4315
imp 4316 89
= 2022 3245
imp 4287 2061
imp 4319 89
imp 4320 89
imp 4318 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4317 4335
imp 4336 89
imp 4313 4337
imp 4338 89
imp 4339 2572
imp 4308 4340
imp 4242 4341
all 4342
all 4343
all 4344
spec 2579 893 2722
spec 4345 51 4346
spec 4171 379 4347
spec 3995 17 4348
spec 3810 112 4349
mp 3624 4350 2722
mp 3545 4351 2722
mp 3511 4352 2722
refl 379
law 4354
subst 3432 379 3431 4353 4355
+ 1 127
= 3429 4357
= 1 112
imp 3711 191
imp 3751 2491
imp 4361 89
imp 4362 89
imp 3717 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 3716 4377
imp 4378 89
imp 4360 4379
imp 4380 89
= 1 1241
imp 4381 4382
spec 2538 893 2722
spec 4383 17 4384
mp 3545 4385 2722
refl 17
law 4387
subst 4359 17 893 4386 4388
refl 2317
law 4390
subst 4358 893 17 4389 4391
subst 3430 3431 379 4356 4392
* 3425 1
+ 4394 17
= 4395 3429
* 808 1921
+ 4397 808
s 4398
* 4399 1690
s 4400
= 7 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 5
= 1719 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 947
= 1668 812
imp 4416 89
all 4417
imp 4418 89
= 1668 819
imp 4420 89
all 4421
imp 4422 89
= 8 1727
imp 4424 89
all 4425
imp 4426 89
= 8 819
imp 4428 89
all 4429
imp 4430 89
* 17 1728
+ 4432 17
s 4433
* 4434 1719
s 4435
= 7 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 5
= 1682 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
imp 4449 947
all 4450
imp 4431 4451
imp 4427 4452
= 797 3638
imp 4454 89
all 4455
imp 4456 89
= 128 1682
imp 4458 89
all 4459
imp 4460 89
* 379 3446
+ 4462 127
s 4463
* 4464 3823
s 4465
= 169 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 17
= 4008 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
+ 4462 112
s 4480
* 4481 3823
s 4482
= 7 4483
imp 4484 89
all 4485
imp 4486 89
* 1 4483
+ 4488 5
= 4008 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4487 4494
imp 4495 89
* 1719 379
* 1690 127
+ 4497 4498
* 4499 17
+ 4500 5
s 4501
+ 4502 1
* 578 3446
+ 4504 127
s 4505
* 4506 3823
s 4507
= 4503 4508
imp 4509 89
all 4510
imp 4511 89
* 1 4508
+ 4513 4501
= 4008 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4512 4519
imp 4520 89
imp 4496 4521
imp 4479 4522
imp 807 4523
imp 4461 4524
imp 4457 4525
all 4526
all 4527
all 4528
all 4529
all 4530
= 7 1727
imp 4532 89
all 4533
imp 4534 89
* 6 1921
+ 4536 0
s 4537
* 4538 1690
s 4539
= 231 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 0
= 1719 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
imp 4535 4553
all 4554
* 0 1921
+ 4556 5
s 4557
* 4558 1690
s 4559
= 231 4560
imp 4561 89
all 4562
imp 4563 89
* 1 4560
+ 4565 0
= 1719 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4564 4571
imp 4572 89
imp 4431 4573
imp 244 4574
all 4575
* 0 1534
+ 4577 0
s 4578
* 4579 1727
s 4580
= 733 4581
imp 4582 89
all 4583
imp 4584 89
* 1 4581
+ 4586 51
= 1690 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4585 4592
imp 4593 89
+ 4556 0
s 4595
* 4596 1690
s 4597
= 733 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 51
= 1719 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
* 0 1728
+ 4612 5
s 4613
* 4614 1719
s 4615
= 231 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 0
= 1682 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
imp 4427 4629
imp 244 4630
all 4631
= 7 1690
imp 4633 89
all 4634
imp 4635 89
* 6 1728
+ 4637 0
s 4638
* 4639 1719
s 4640
= 231 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 0
= 1682 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4636 4654
all 4655
= 797 3823
imp 4657 89
all 4658
imp 4659 89
= 128 3638
imp 4661 89
all 4662
imp 4663 89
* 379 3639
+ 4665 127
s 4666
* 4667 4008
s 4668
= 169 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 17
= 4184 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
+ 4665 112
s 4683
* 4684 4008
s 4685
= 7 4686
imp 4687 89
all 4688
imp 4689 89
* 1 4686
+ 4691 5
= 4184 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
imp 4690 4697
imp 4698 89
* 1682 379
+ 4700 847
* 4701 17
+ 4702 5
s 4703
+ 4704 1
* 578 3639
+ 4706 127
s 4707
* 4708 4008
s 4709
= 4705 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 4703
= 4184 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 4699 4723
imp 4682 4724
imp 807 4725
imp 4664 4726
imp 4660 4727
all 4728
all 4729
all 4730
all 4731
all 4732
= 8 1690
imp 4734 89
all 4735
imp 4736 89
* 17 1691
+ 4738 17
s 4739
* 4740 1682
s 4741
= 7 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 5
= 3638 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
imp 4755 947
all 4756
imp 4427 4757
imp 4737 4758
all 4759
imp 4733 4760
imp 4656 4761
imp 4632 4762
imp 4611 4763
+ 4612 0
s 4765
* 4766 1719
s 4767
= 733 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 51
= 1682 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
* 0 1691
+ 4782 5
s 4783
* 4784 1682
s 4785
= 231 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 0
= 3638 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4737 4799
imp 244 4800
all 4801
= 7 1719
imp 4803 89
all 4804
imp 4805 89
* 6 1691
+ 4807 0
s 4808
* 4809 1682
s 4810
= 231 4811
imp 4812 89
all 4813
imp 4814 89
* 1 4811
+ 4816 0
= 3638 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4815 4822
imp 4823 89
imp 4806 4824
all 4825
= 797 4008
imp 4827 89
all 4828
imp 4829 89
= 128 3823
imp 4831 89
all 4832
imp 4833 89
* 379 3824
+ 4835 127
s 4836
* 4837 4184
s 4838
= 169 4839
imp 4840 89
all 4841
imp 4842 89
v n20
* 1 4839
+ 4845 17
= 4844 4846
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 4843 4851
imp 4852 89
+ 4835 112
s 4854
* 4855 4184
s 4856
= 7 4857
imp 4858 89
all 4859
imp 4860 89
* 1 4857
+ 4862 5
= 4844 4863
imp 4864 89
all 4865
imp 4866 89
imp 4867 89
imp 4861 4868
imp 4869 89
* 578 3824
+ 4871 127
s 4872
* 4873 4184
s 4874
= 852 4875
imp 4876 89
all 4877
imp 4878 89
* 1 4875
+ 4880 850
= 4844 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4879 4886
imp 4887 89
imp 4870 4888
imp 4853 4889
imp 807 4890
imp 4834 4891
imp 4830 4892
all 4893
all 4894
all 4895
all 4896
all 4897
= 8 1719
imp 4899 89
all 4900
imp 4901 89
* 17 3245
+ 4903 17
s 4904
* 4905 3638
s 4906
= 7 4907
imp 4908 89
all 4909
imp 4910 89
* 1 4907
+ 4912 5
= 3823 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4911 4918
imp 4919 89
imp 4920 947
all 4921
imp 4737 4922
imp 4902 4923
all 4924
imp 4898 4925
imp 4826 4926
imp 4802 4927
imp 4781 4928
all 4929
* 736 1682
s 4931
= 733 4932
imp 4933 89
all 4934
imp 4935 89
* 1 4932
+ 4937 51
= 3638 4938
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
imp 4936 4943
imp 4944 89
* 754 3638
s 4946
= 231 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 0
= 3823 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
imp 378 4960
imp 244 4961
all 4962
= 7 1682
imp 4964 89
all 4965
imp 4966 89
* 779 3638
s 4968
= 231 4969
imp 4970 89
all 4971
imp 4972 89
* 1 4969
+ 4974 0
= 3823 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4973 4980
imp 4981 89
imp 4967 4982
all 4983
= 797 4184
imp 4985 89
all 4986
imp 4987 89
* 811 4844
s 4989
= 169 4990
imp 4991 89
all 4992
imp 4993 89
v n21
* 1 4990
+ 4996 17
= 4995 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4994 5002
imp 5003 89
* 830 4844
s 5005
= 7 5006
imp 5007 89
all 5008
imp 5009 89
* 1 5006
+ 5011 5
= 4995 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
* 855 4844
s 5020
= 852 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 850
= 4995 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
imp 5019 5034
imp 5004 5035
imp 807 5036
imp 806 5037
imp 4988 5038
all 5039
all 5040
all 5041
all 5042
all 5043
= 8 1682
imp 5045 89
all 5046
imp 5047 89
* 931 3823
s 5049
= 7 5050
imp 5051 89
all 5052
imp 5053 89
* 1 5050
+ 5055 5
= 4008 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5054 5061
imp 5062 89
imp 5063 947
all 5064
imp 378 5065
imp 5048 5066
all 5067
imp 5044 5068
imp 4984 5069
imp 4963 5070
imp 4945 5071
all 5072
all 5073
* 736 3638
s 5075
= 733 5076
imp 5077 89
all 5078
imp 5079 89
* 1 5076
+ 5081 51
= 3823 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5080 5087
imp 5088 89
* 754 3823
s 5090
= 231 5091
imp 5092 89
all 5093
imp 5094 89
* 1 5091
+ 5096 0
= 4008 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5095 5102
imp 5103 89
imp 378 5104
imp 244 5105
all 5106
* 779 3823
s 5108
= 231 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 0
= 4008 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
imp 776 5122
all 5123
* 811 4995
s 5125
= 169 5126
imp 5127 89
all 5128
imp 5129 89
v n22
* 1 5126
+ 5132 17
= 5131 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5130 5138
imp 5139 89
* 830 4995
s 5141
= 7 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 5
= 5131 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
* 855 4995
s 5156
= 852 5157
imp 5158 89
all 5159
imp 5160 89
* 1 5157
+ 5162 850
= 5131 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
imp 5155 5170
imp 5140 5171
imp 807 5172
imp 806 5173
imp 802 5174
all 5175
all 5176
all 5177
all 5178
all 5179
* 931 4008
s 5181
= 7 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 5
= 4184 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
imp 5195 947
all 5196
imp 378 5197
imp 884 5198
all 5199
imp 5180 5200
imp 5124 5201
imp 5107 5202
imp 5089 5203
all 5204
all 5205
all 5206
= 4008 744
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 742 5212
imp 5213 89
= 4184 762
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 760 5219
imp 5220 89
imp 378 5221
imp 244 5222
all 5223
= 4184 787
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 785 5229
imp 5230 89
imp 776 5231
all 5232
v n23
= 5234 821
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 818 5239
imp 5240 89
= 5234 838
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 836 5246
imp 5247 89
= 5234 863
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 861 5253
imp 5254 89
imp 5248 5255
imp 5241 5256
imp 807 5257
imp 806 5258
imp 802 5259
all 5260
all 5261
all 5262
all 5263
all 5264
= 4844 939
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 937 5270
imp 5271 89
imp 5272 947
all 5273
imp 378 5274
imp 884 5275
all 5276
imp 5265 5277
imp 5233 5278
imp 5224 5279
imp 5214 5280
all 5281
all 5282
all 5283
all 5284
spec 961 1727 2722
spec 5285 819 5286
spec 5207 812 5287
spec 5074 798 5288
spec 4930 705 5289
spec 4764 534 5290
mp 4594 5291 2722
mp 4576 5292 2722
mp 4555 5293 2722
mp 4531 5294 2722
spec 4453 893 5295
= 3434 819
imp 5297 89
all 5298
imp 5299 89
= 1668 3433
imp 5301 89
all 5302
imp 5303 89
+ 808 1
= 5305 1542
imp 5306 89
all 5307
imp 5308 89
= 3707 5
imp 5310 89
all 5311
imp 5312 89
= 5305 5
imp 5314 89
all 5315
imp 5316 89
imp 5313 5317
imp 5309 5318
+ 1368 1
= 5320 17
imp 5321 89
all 5322
imp 5323 89
= 5320 5
imp 5325 89
all 5326
imp 5327 89
imp 108 5328
imp 5324 5329
all 5330
spec 125 893 2722
spec 5331 2757 5332
spec 5319 812 5333
spec 102 893 2722
mp 5304 5334 5335
mp 5300 5336 2722
mp 4423 5296 5337
mp 4419 5338 2722
spec 4415 1 5339
mp 3380 5340 2722
refl 1
law 5342
subst 1302 1 51 5341 5343
* 3425 51
+ 5345 1
= 5346 3429
+ 3363 534
s 5348
* 5349 1727
s 5350
= 169 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 17
= 1690 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
imp 3779 1673
imp 2653 1761
imp 5366 89
imp 5367 89
imp 3751 5368
imp 5369 89
imp 5370 89
imp 3785 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 3784 5385
imp 5386 89
imp 5365 5387
imp 5388 89
+ 4397 705
s 5390
* 5391 1690
s 5392
= 7 5393
imp 5394 89
all 5395
imp 5396 89
* 1 5393
+ 5398 5
= 1719 5399
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 5397 5404
imp 5405 89
= 1 127
imp 5406 5407
imp 5389 5408
imp 3963 1322
imp 3935 2656
imp 5411 89
imp 5412 89
imp 3969 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 3968 5427
imp 5428 89
imp 5410 5429
imp 5430 89
* 1368 1728
+ 5432 798
s 5433
* 5434 1719
s 5435
= 7 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 5
= 1682 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
imp 5449 1302
imp 5431 5450
all 5451
+ 534 1
= 5453 812
imp 5454 89
all 5455
imp 5456 89
mp 4423 2722 5337
= 5453 1241
imp 5459 89
all 5460
imp 5461 89
+ 705 1
= 5463 808
imp 5464 89
all 5465
imp 5466 89
= 5463 5
imp 5468 89
all 5469
imp 5470 89
imp 5317 5471
imp 5467 5472
+ 798 1
= 5474 17
imp 5475 89
all 5476
imp 5477 89
= 5474 5
imp 5479 89
all 5480
imp 5481 89
imp 108 5482
imp 5478 5483
all 5484
spec 125 527 2722
spec 5485 893 5486
spec 5473 798 5487
spec 102 527 2722
mp 5462 5488 5489
mp 4419 5490 2722
mp 5457 5458 5491
spec 5452 112 5492
spec 5409 5 5493
mp 3511 5494 2722
mp 5364 5495 2722
subst 2925 5 112 5496 2956
+ 52 127
= 5498 3429
= 1 3425
= 3425 1
+ 705 534
* 5502 893
* 1 1241
= 5504 1241
+ 798 705
= 1 5506
refl 5502
law 5508
subst 5507 5502 51 2722 5509
= 3002 1
+ 51 527
= 1241 1
+ 527 51
+ 1 534
= 5453 5515
spec 15 527 2722
spec 5516 51 5517
+ 534 51
= 1 5519
= 5519 1
+ 527 0
s 5522
+ 534 0
s 5524
= 5525 193
add0 527
law 5527
refl 5523
law 5529
subst 5526 5522 527 5528 5530
addS 527 0
law 5532
subst 5521 5523 893 5531 5533
refl 5514
law 5535
subst 5520 5514 893 5534 5536
subst 5513 5514 5512 5518 5537
refl 893
law 5539
subst 4382 893 5512 5538 5540
* 51 5512
+ 51 534
* 51 5543
= 5544 1
* 51 51
* 51 527
+ 5546 5547
* 51 534
+ 5546 5549
= 5550 1
+ 51 5547
+ 51 5549
= 5553 231
spec 56 527 2722
refl 5552
law 5556
subst 5554 5547 527 5555 5557
+ 1 5549
= 5550 5559
spec 56 51 2722
refl 5548
law 5562
subst 5560 5546 51 5561 5563
subst 5551 5552 5512 5558 5564
* 51 231
+ 5546 55
= 5566 5567
* 51 8
+ 963 55
= 5569 5570
all 5571
spec 74 51 2722
spec 5572 51 5573
spec 5568 527 5574
subst 5545 5548 5512 5565 5575
= 3002 55
refl 2970
law 5578
subst 5577 893 5512 5538 5579
subst 5511 5542 5512 5576 5580
subst 5511 5512 893 5541 5581
subst 5505 51 5502 5510 5582
* 527 534
* 527 705
+ 534 705
+ 5585 5586
+ 5584 5587
* 5506 1241
= 1 5589
= 5589 1
* 5586 5512
+ 705 798
* 5593 5543
= 5594 1
+ 5584 534
+ 5585 705
+ 5596 5597
* 534 705
+ 5599 705
* 534 798
+ 5601 798
+ 5600 5602
= 5603 1
+ 534 5597
+ 5584 5605
+ 705 5602
+ 5599 5607
+ 5599 1
= 5608 5609
+ 5601 1
+ 705 5611
+ 5601 5463
= 5612 5613
+ 798 8
+ 5 5474
= 5615 5616
all 5617
spec 34 534 2722
spec 5618 5585 5619
spec 5614 705 5620
refl 5606
law 5622
subst 5610 5605 5587 5621 5623
+ 5600 1
+ 5599 5463
= 5625 5626
* 705 798
+ 5628 5
+ 5629 1
+ 5628 8
= 5630 5631
all 5632
spec 23 5584 2722
spec 5633 534 5634
spec 5627 5597 5635
subst 5604 5606 5588 5624 5636
* 534 5512
* 705 5512
+ 5638 5639
* 705 5543
* 798 5543
+ 5641 5642
= 5643 1
+ 5596 5639
+ 5600 5642
= 5646 5625
= 5642 1
+ 705 5585
+ 1 798
= 5474 5650
spec 15 705 2722
spec 5651 5585 5652
* 705 51
* 705 527
+ 5654 5655
* 798 51
* 798 534
+ 5657 5658
= 5659 1
+ 705 5655
+ 798 5658
= 5662 5474
* 798 1
* 1 798
= 5664 5665
spec 66 705 2722
spec 5666 527 5667
refl 5661
law 5669
subst 5663 5655 5585 5668 5670
+ 1 5658
= 5659 5672
spec 53 705 2722
refl 5656
law 5675
subst 5673 5654 705 5674 5676
subst 5660 5661 5649 5671 5677
* 798 231
+ 5657 5664
= 5679 5680
* 812 8
* 812 5
* 812 1
+ 5683 5684
= 5682 5685
all 5686
spec 74 705 2722
spec 5687 51 5688
spec 5681 527 5689
subst 5648 5656 5649 5678 5690
subst 5648 5649 5597 5653 5691
refl 5645
law 5693
subst 5647 5639 5597 5692 5694
+ 1 5642
= 5643 5696
= 5641 1
+ 534 5584
+ 1 705
= 5463 5700
spec 15 534 2722
spec 5701 5584 5702
* 534 51
* 534 527
+ 5704 5705
* 705 534
+ 5654 5707
= 5708 1
+ 534 5705
+ 705 5707
= 5711 5463
* 705 1
* 1 705
= 5713 5714
spec 66 534 2722
spec 5715 527 5716
refl 5710
law 5718
subst 5712 5705 5584 5717 5719
+ 1 5707
= 5708 5721
spec 53 534 2722
refl 5706
law 5724
subst 5722 5704 534 5723 5725
subst 5709 5710 5699 5720 5726
* 705 231
+ 5654 5713
= 5728 5729
* 798 8
* 798 5
+ 5732 5664
= 5731 5733
all 5734
spec 74 534 2722
spec 5735 51 5736
spec 5730 527 5737
subst 5698 5706 5699 5727 5738
subst 5698 5699 5596 5703 5739
refl 5640
law 5741
subst 5697 5638 5596 5740 5742
subst 5644 5645 5598 5695 5743
* 5593 1
+ 5713 5664
= 5745 5746
+ 798 5
* 5748 1
+ 5664 59
= 5749 5750
all 5751
spec 80 534 2722
spec 5752 705 5753
spec 5747 5512 5754
subst 5595 5640 5598 5744 5755
subst 5595 5598 5588 5637 5756
* 5586 893
* 5593 1241
= 5759 5745
refl 5758
law 5761
subst 5760 893 5512 5538 5762
= 5589 5504
spec 5651 534 5652
refl 5503
law 5766
subst 5764 5502 5586 5765 5767
subst 5591 5758 5592 5763 5768
subst 5591 5592 5588 5757 5769
subst 5590 5503 5588 5770 5767
+ 5597 5596
+ 5602 5600
= 5773 1
+ 5584 5586
+ 5585 5775
+ 5601 5609
+ 5599 5611
= 5777 5778
* 705 812
+ 5780 8
+ 5780 1
+ 5 5782
= 5781 5783
all 5784
spec 34 5585 2722
spec 5785 5584 5786
spec 5779 5586 5787
+ 705 5596
+ 5585 5789
+ 798 5600
+ 5601 5791
= 5792 5611
= 5791 1
+ 5584 5502
+ 5599 5506
= 5796 5609
refl 5795
law 5798
subst 5797 5502 5586 5765 5799
+ 798 5609
+ 5599 5474
= 5801 5802
+ 812 8
+ 812 1
+ 5 5805
= 5804 5806
all 5807
spec 34 705 2722
spec 5808 5584 5809
spec 5803 534 5810
subst 5794 5795 5775 5800 5811
refl 5790
law 5813
subst 5793 5789 5775 5812 5814
+ 5602 1
+ 5601 5474
= 5816 5817
+ 5780 5
+ 5819 1
= 5820 5781
all 5821
spec 23 5585 2722
spec 5822 705 5823
spec 5818 5596 5824
subst 5774 5790 5776 5815 5825
subst 5774 5776 5588 5788 5826
+ 5597 3419
+ 5602 3424
= 5829 5816
= 3424 1
= 3424 5713
refl 3419
law 5833
subst 5832 893 5512 5538 5834
subst 5831 5638 5596 5740 5835
refl 5828
law 5837
subst 5830 3419 5596 5836 5838
+ 1 3424
= 3425 5840
= 3423 1
= 3423 5664
refl 3418
law 5844
subst 5843 893 5512 5538 5845
subst 5842 5639 5597 5692 5846
refl 3420
law 5848
subst 5841 3418 5597 5847 5849
subst 5501 5828 5772 5839 5850
subst 5501 5772 5588 5827 5851
subst 5501 5588 5503 5771 5852
subst 5501 5503 893 5583 5853
subst 5500 3420 893 5854 5849
* 1241 51
+ 5856 127
= 5857 1
+ 112 527
+ 51 5859
= 1 3429
+ 5512 112
+ 5543 127
= 5863 1
+ 51 2176
+ 534 127
+ 51 5866
= 5867 231
spec 5516 112 5517
refl 5865
law 5870
subst 5868 2176 5859 5869 5871
+ 5543 1
+ 51 5453
= 5873 5874
+ 51 5
+ 5876 1
+ 51 8
= 5877 5878
all 5879
spec 23 51 2722
spec 5880 527 5881
spec 5875 112 5882
subst 5864 5865 5860 5872 5883
subst 4358 893 5512 5538 4391
subst 3430 5862 5860 5884 5885
subst 5861 2317 5860 5886 4391
= 5857 4357
* 893 51
= 5856 1
* 5512 51
* 5543 51
= 5892 1
* 527 51
+ 5546 5894
+ 5546 5704
= 5896 1
+ 51 5894
+ 51 5704
= 5899 231
spec 53 527 2722
refl 5898
law 5902
subst 5900 5894 527 5901 5903
+ 1 5704
= 5896 5905
refl 5895
law 5907
subst 5906 5546 51 5561 5908
subst 5897 5898 5512 5904 5909
* 5543 1
* 534 1
+ 55 5912
= 5911 5913
* 5876 1
+ 55 59
= 5915 5916
all 5917
spec 80 51 2722
spec 5918 527 5919
spec 5914 51 5920
subst 5893 5895 5512 5910 5921
= 5856 52
refl 5889
law 5924
subst 5923 893 5512 5538 5925
subst 5890 5891 5512 5922 5926
+ 5889 112
refl 5928
law 5929
subst 5888 5889 5512 5927 5930
subst 5858 5862 5860 5884 5931
subst 5858 5860 2317 5887 5932
subst 5499 893 3420 5855 5933
subst 5347 112 5 5497 5934
subst 4396 51 1 5344 5935
subst 3428 2317 379 4393 5936
s 3427
+ 5938 1
* 3433 1534
+ 5940 1241
s 5941
* 5942 1727
s 5943
= 5939 5944
imp 5945 89
all 5946
imp 5947 89
* 1 5944
+ 5949 3427
= 1690 5950
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 5948 5955
imp 5956 89
= 797 5944
imp 5958 89
all 5959
imp 5960 89
+ 5949 379
= 1690 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5961 5967
imp 5968 89
+ 893 1
* 1542 1921
+ 5971 808
s 5972
* 5973 1690
s 5974
= 5970 5975
imp 5976 89
all 5977
imp 5978 89
* 1 5975
+ 5980 527
= 1719 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5979 5986
imp 5987 89
= 7 5975
imp 5989 89
all 5990
imp 5991 89
+ 5980 5
= 1719 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5992 5998
imp 5999 89
imp 6000 3417
imp 5988 6001
* 2326 1728
+ 6003 1368
s 6004
* 6005 1719
s 6006
= 169 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 17
= 1682 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
= 7 6007
imp 6021 89
all 6022
imp 6023 89
+ 6012 5
= 1682 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
imp 6032 104
imp 6020 6033
all 6034
* 298 1682
s 6036
= 169 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 17
= 3638 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
= 7 6037
imp 6051 89
all 6052
imp 6053 89
+ 6042 5
= 3638 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 6062 104
imp 6050 6063
all 6064
all 6065
* 2757 1368
+ 6067 893
= 3823 477
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 475 6073
imp 6074 89
= 3823 632
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 631 6080
imp 6081 89
imp 6082 104
imp 6075 6083
all 6084
all 6085
all 6086
spec 645 1727 2722
spec 6087 819 6088
spec 6066 6068 6089
spec 6035 127 6090
spec 6002 3422 6091
mp 5969 6092 2722
= 893 893
= 3707 1727
imp 6095 89
all 6096
imp 6097 89
= 5305 819
imp 6099 89
all 6100
imp 6101 89
= 1241 1241
= 169 4401
imp 6104 89
all 6105
imp 6106 89
+ 4406 17
= 1719 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6107 6113
imp 6114 89
* 812 808
* 798 808
+ 6116 6117
* 6118 17
+ 6119 5
s 6120
+ 6121 1
= 6122 5975
imp 6123 89
all 6124
imp 6125 89
+ 5980 6120
= 1719 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
imp 5406 6134
imp 6115 6135
imp 6103 6136
imp 6102 6137
imp 6098 6138
= 3891 1690
imp 6140 89
all 6141
imp 6142 89
= 5320 1727
imp 6144 89
all 6145
imp 6146 89
= 808 808
+ 5432 1368
s 6149
* 6150 1719
s 6151
= 169 6152
imp 6153 89
all 6154
imp 6155 89
* 1 6152
+ 6157 17
= 1682 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
* 819 1368
* 812 1368
+ 6166 6167
* 6168 17
+ 6169 5
s 6170
+ 6171 1
= 6172 6007
imp 6173 89
all 6174
imp 6175 89
+ 6012 6170
= 1682 6177
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
imp 6176 6182
imp 6183 89
imp 5449 6184
imp 6165 6185
imp 6148 6186
imp 6147 6187
imp 6143 6188
all 6189
= 4070 1719
imp 6191 89
all 6192
imp 6193 89
+ 1534 1
= 6195 1690
imp 6196 89
all 6197
imp 6198 89
= 1368 168
* 1534 1691
+ 6201 1534
s 6202
* 6203 1682
s 6204
= 169 6205
imp 6206 89
all 6207
imp 6208 89
* 1 6205
+ 6210 17
= 3638 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6209 6216
imp 6217 89
+ 6201 112
s 6219
* 6220 1682
s 6221
= 7 6222
imp 6223 89
all 6224
imp 6225 89
* 1 6222
+ 6227 5
= 3638 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6226 6233
imp 6234 89
* 1727 1534
* 819 1534
+ 6236 6237
* 6238 17
+ 6239 5
s 6240
+ 6241 1
* 2031 1691
+ 6243 1534
s 6244
* 6245 1682
s 6246
= 6242 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 6240
= 3638 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
imp 6235 6260
imp 6218 6261
imp 6200 6262
imp 6199 6263
imp 6194 6264
all 6265
all 6266
= 4243 1682
imp 6268 89
all 6269
imp 6270 89
= 128 1719
imp 6272 89
all 6273
imp 6274 89
* 1921 3245
+ 6276 127
s 6277
* 6278 3638
s 6279
= 169 6280
imp 6281 89
all 6282
imp 6283 89
* 1 6280
+ 6285 17
= 3823 6286
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 6284 6291
imp 6292 89
+ 6276 112
s 6294
* 6295 3638
s 6296
= 7 6297
imp 6298 89
all 6299
imp 6300 89
* 1 6297
+ 6302 5
= 3823 6303
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 6301 6308
imp 6309 89
* 1690 1921
* 1727 127
+ 6311 6312
* 6313 17
+ 6314 5
s 6315
+ 6316 1
* 2097 3245
+ 6318 127
s 6319
* 6320 3638
s 6321
= 6317 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 6315
= 3823 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6310 6335
imp 6293 6336
imp 807 6337
imp 6275 6338
imp 6271 6339
all 6340
all 6341
all 6342
spec 4530 893 2722
spec 6343 893 6344
spec 6267 527 6345
spec 6190 1 6346
spec 6139 5 6347
mp 5300 6348 2722
mp 4419 6349 2722
mp 6094 6350 5540
mp 3380 6351 2722
mp 5364 6352 2722
mp 5957 6093 6353
subst 3417 3422 379 5937 6354
mp 3416 2722 6355
intro 6356
gen 6357
mp 3382 3415 6358
intro 6359
dne 6360
mp 3362 2722 6361
intro 6362
gen 6363
mp 3327 3361 6364
intro 6365
dne 6366
mp 3307 2722 6367
intro 6368
gen 6369
mp 3233 3306 6370
intro 6371
dne 6372
mp 3200 2722 6373
intro 6374
gen 6375
mp 3163 3199 6376
intro 6377
dne 6378
intro 6379
intro 6380
gen 6381
gen 6382
intro 6383
intro 6384
intro 6385
gen 6386
mp 2840 3130 6387
intro 6388
intro 6389
intro 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
gen 6396
gen 6397
gen 6398
mp 2712 2735 6399
intro 6400
= 3234 578
imp 6402 89
all 6403
imp 6404 89
imp 6405 3439
= 797 893
imp 6407 89
all 6408
imp 6409 89
+ 808 112
= 6411 1368
= 577 2099
imp 6413 89
all 6414
imp 6415 89
+ 2104 127
= 17 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
imp 6424 89
imp 2096 6425
imp 6426 89
imp 6427 89
imp 977 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 3487
imp 6437 89
imp 6438 89
imp 3280 6439
imp 6440 89
imp 6441 89
imp 6412 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6410 6456
imp 6457 89
imp 6406 6458
imp 6459 89
imp 6405 191
imp 6436 1469
imp 6462 89
imp 6463 89
imp 3280 6464
imp 6465 89
imp 6466 89
imp 6412 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6410 6481
imp 6482 89
imp 6461 6483
imp 6484 89
= 112 1
imp 6485 6486
imp 6460 6487
= 3434 893
imp 6489 89
all 6490
imp 6491 89
imp 6492 1322
= 5970 1241
imp 6494 89
all 6495
imp 6496 89
+ 1368 112
= 6498 1534
= 577 3255
imp 6500 89
all 6501
imp 6502 89
+ 3260 127
= 17 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 6511 89
imp 3252 6512
imp 6513 89
imp 6514 89
imp 977 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 1988
imp 6524 89
imp 6525 89
imp 3481 6526
imp 6527 89
imp 6528 89
imp 6499 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6497 6543
imp 6544 89
imp 6493 6545
imp 6546 89
imp 6492 191
imp 6523 1469
imp 6549 89
imp 6550 89
imp 3481 6551
imp 6552 89
imp 6553 89
imp 6499 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6497 6568
imp 6569 89
imp 6548 6570
imp 6571 89
imp 6572 104
imp 6547 6573
all 6574
= 3707 112
imp 6576 89
all 6577
imp 6578 89
imp 6579 1322
= 113 808
imp 6581 89
all 6582
imp 6583 89
= 2176 1921
imp 3751 2228
imp 6586 89
imp 6587 89
imp 6585 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6584 6602
imp 6603 89
imp 6580 6604
imp 6605 89
imp 6579 191
imp 3751 2253
imp 6608 89
imp 6609 89
imp 6585 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6584 6624
imp 6625 89
imp 6607 6626
imp 6627 89
imp 6628 104
imp 6606 6629
all 6630
all 6631
spec 2279 576 2722
spec 6632 298 6633
spec 6575 17 6634
spec 6488 8 6635
mp 2571 6636 2722
= 5970 379
imp 6638 89
all 6639
imp 6640 89
imp 6641 2540
+ 379 1
= 6643 527
imp 6644 89
all 6645
imp 6646 89
+ 705 112
= 6648 798
= 797 1730
imp 6650 89
all 6651
imp 6652 89
+ 1735 379
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 89
imp 1726 6662
imp 6663 89
imp 6664 89
imp 977 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
= 577 1923
imp 6674 89
all 6675
imp 6676 89
+ 1928 127
= 17 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6677 6683
imp 6684 89
imp 6685 89
imp 1920 6686
imp 6687 89
imp 6688 89
imp 977 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 2547
imp 6698 89
imp 6699 89
imp 6673 6700
imp 6701 89
imp 6702 89
imp 6649 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6647 6717
imp 6718 89
imp 6642 6719
imp 6720 89
= 5970 578
imp 6722 89
all 6723
imp 6724 89
imp 6725 191
= 797 527
imp 6727 89
all 6728
imp 6729 89
= 6411 798
imp 6673 6464
imp 6732 89
imp 6733 89
imp 6731 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6730 6748
imp 6749 89
imp 6726 6750
imp 6751 89
= 25 0
imp 6405 6753
+ 527 127
* 59 6755
= 6756 17
imp 6757 89
imp 1463 6758
imp 6759 89
imp 6760 89
imp 6436 6761
imp 6762 89
imp 6763 89
imp 3280 6764
imp 6765 89
imp 6766 89
imp 6412 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6410 6781
imp 6782 89
imp 6754 6783
imp 6784 89
imp 6752 6785
imp 6721 6786
imp 1672 1322
imp 1755 1988
imp 6789 89
imp 6790 89
imp 1718 6791
imp 6792 89
imp 6793 89
imp 1681 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 1679 6808
imp 6809 89
imp 6788 6810
imp 6811 89
= 1668 893
imp 6813 89
all 6814
imp 6815 89
imp 6816 191
= 5970 534
imp 6818 89
all 6819
imp 6820 89
= 6498 812
imp 1718 6551
imp 6823 89
imp 6824 89
imp 6822 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6821 6839
imp 6840 89
imp 6817 6841
imp 6842 89
imp 6492 216
imp 6523 2131
imp 6845 89
imp 6846 89
imp 3481 6847
imp 6848 89
imp 6849 89
imp 6499 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6497 6864
imp 6865 89
imp 6844 6866
imp 6867 89
imp 6843 6868
imp 6812 6869
all 6870
= 5305 112
imp 6872 89
all 6873
imp 6874 89
imp 6875 1322
= 113 705
imp 6877 89
all 6878
imp 6879 89
= 2176 819
= 169 3638
imp 6882 89
all 6883
imp 6884 89
imp 6885 1001
all 6886
all 6887
* 3245 5
s 6889
= 797 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 379
= 17 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
imp 6903 89
imp 6888 6904
imp 6905 89
imp 6906 89
imp 977 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 2228
imp 6916 89
imp 6917 89
imp 6881 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6880 6932
imp 6933 89
imp 6876 6934
imp 6935 89
= 5305 298
imp 6937 89
all 6938
imp 6939 89
imp 6940 191
= 680 705
imp 6942 89
all 6943
imp 6944 89
= 2317 819
imp 6915 2356
imp 6947 89
imp 6948 89
imp 6946 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6945 6963
imp 6964 89
imp 6941 6965
imp 6966 89
= 3707 298
imp 6968 89
all 6969
imp 6970 89
imp 6971 216
= 680 808
imp 6973 89
all 6974
imp 6975 89
= 2317 1921
imp 3751 2415
imp 6978 89
imp 6979 89
imp 6977 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6976 6994
imp 6995 89
imp 6972 6996
imp 6997 89
imp 6967 6998
imp 6936 6999
all 7000
all 7001
spec 2441 127 2722
spec 7002 112 7003
spec 6871 5 7004
spec 6787 1 7005
mp 2012 7006 2722
mp 2082 7007 2722
mp 2155 6637 7008
intro 7009
intro 7010
intro 7011
gen 7012
gen 7013
gen 7014
gen 7015
gen 7016
mp 2580 6401 7017
intro 7018
imp 2458 1322
imp 1533 3938
imp 7021 89
imp 7022 89
imp 2515 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 240 7037
imp 7038 89
imp 7020 7039
imp 7040 89
= 680 51
imp 7042 89
all 7043
imp 7044 89
imp 7045 1322
= 2453 527
imp 1395 3938
imp 7048 89
imp 7049 89
imp 7047 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 508 7064
imp 7065 89
imp 7046 7066
imp 7067 89
imp 7045 191
imp 1395 2491
imp 7070 89
imp 7071 89
imp 7047 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 508 7086
imp 7087 89
imp 7069 7088
imp 7089 89
imp 7090 104
imp 7068 7091
= 577 51
imp 7093 89
all 7094
imp 7095 89
imp 7096 1322
= 2453 534
imp 2201 3938
imp 7099 89
imp 7100 89
imp 7098 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 374 7115
imp 7116 89
imp 7097 7117
imp 7118 89
imp 7096 191
imp 2201 2491
imp 7121 89
imp 7122 89
imp 7098 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 374 7137
imp 7138 89
imp 7120 7139
imp 7140 89
imp 7141 104
imp 7119 7142
all 7143
= 797 112
imp 7145 89
all 7146
imp 7147 89
imp 7148 1322
= 113 379
imp 7150 89
all 7151
imp 7152 89
= 2176 705
imp 1948 2228
imp 7155 89
imp 7156 89
imp 7154 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7153 7171
imp 7172 89
imp 7149 7173
imp 7174 89
imp 7148 191
imp 1948 2253
imp 7177 89
imp 7178 89
imp 7154 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7153 7193
imp 7194 89
imp 7176 7195
imp 7196 89
imp 7197 104
imp 7175 7198
all 7199
all 7200
spec 2279 5 2722
spec 7201 51 7202
spec 7144 1 7203
spec 7092 5 7204
mp 2536 7205 2722
spec 2512 5 2722
mp 7041 7206 7207
intro 7208
gen 7209
gen 7210
mp 2539 7019 7211
intro 7212
= 2737 51
imp 7214 89
all 7215
imp 7216 89
= 193 0
imp 7217 7218
= 2453 576
= 169 1368
imp 7221 89
all 7222
imp 7223 89
imp 7224 1001
all 7225
all 7226
* 3433 5
s 7228
= 797 7229
imp 7230 89
all 7231
imp 7232 89
* 1 7229
+ 7234 379
= 17 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7233 7240
imp 7241 89
imp 7242 89
imp 7227 7243
imp 7244 89
imp 7245 89
imp 977 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
* 59 576
= 7255 17
imp 7256 89
imp 1463 7257
imp 7258 89
imp 7259 89
imp 2488 7260
imp 7261 89
imp 7262 89
imp 7254 7263
imp 7264 89
imp 7265 89
imp 7220 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 235 7280
imp 7281 89
imp 7219 7282
imp 7283 89
imp 2512 7284
all 7285
= 231 51
imp 7287 89
all 7288
imp 7289 89
imp 7290 1597
= 231 0
imp 7292 89
all 7293
imp 7294 89
= 2453 0
= 797 964
imp 7297 89
all 7298
imp 7299 89
+ 969 379
= 17 7301
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7300 7306
imp 7307 89
imp 7308 89
imp 1004 7309
imp 7310 89
imp 7311 89
imp 977 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 2488 1640
imp 7321 89
imp 7322 89
imp 7320 7323
imp 7324 89
imp 7325 89
imp 7296 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7295 7340
imp 7341 89
imp 7291 7342
imp 7343 89
ind 2512
imp 244 1597
imp 216 89
all 7347
imp 7348 89
= 1599 0
imp 7320 1643
imp 7351 89
imp 7352 89
imp 7350 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7349 7367
imp 7368 89
imp 7346 7369
imp 7370 89
imp 244 7371
spec 1666 0 2722
spec 7372 51 7373
spec 92 51 2722
mp 7290 7374 7375
mp 7344 7345 7376
+ 985 1
= 7378 51
imp 7379 89
all 7380
imp 7381 89
imp 7382 191
= 231 168
imp 7384 89
all 7385
imp 7386 89
= 2453 578
= 797 1544
imp 7389 89
all 7390
imp 7391 89
+ 1549 379
= 17 7393
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 7392 7398
imp 7399 89
imp 7400 89
imp 1541 7401
imp 7402 89
imp 7403 89
imp 977 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 2491
imp 7413 89
imp 7414 89
imp 7388 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
imp 7387 7429
imp 7430 89
imp 7383 7431
imp 7432 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2722
spec 14 51 7437
+ 5 51
= 1 7439
= 7439 1
+ 1 0
s 7442
+ 5 0
s 7444
= 7445 193
add0 1
law 7447
refl 7443
law 7449
subst 7446 7442 1 7448 7450
addS 1 0
law 7452
subst 7441 7443 193 7451 7453
refl 7436
law 7455
subst 7440 7436 193 7454 7456
subst 7435 7436 231 7438 7457
refl 193
law 7459
subst 7434 193 231 7458 7460
imp 981 1802
= 2 17
imp 7463 89
all 7464
imp 7465 89
= 1804 379
imp 1533 1862
imp 7468 89
imp 7469 89
imp 7467 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7466 7484
imp 7485 89
imp 7462 7486
imp 7487 89
imp 7382 7292
+ 51 127
* 59 7490
= 7491 17
imp 7492 89
imp 1463 7493
imp 7494 89
imp 7495 89
imp 2488 7496
imp 7497 89
imp 7498 89
imp 7412 7499
imp 7500 89
imp 7501 89
imp 7388 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7387 7516
imp 7517 89
imp 7489 7518
imp 7519 89
imp 2536 7520
imp 7488 7521
= 680 0
imp 7523 89
all 7524
imp 7525 89
imp 7526 1322
= 1804 527
imp 1853 1988
imp 7529 89
imp 7530 89
imp 1395 7531
imp 7532 89
imp 7533 89
imp 7528 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 2844 7548
imp 7549 89
imp 7527 7550
imp 7551 89
= 2583 51
imp 7553 89
all 7554
imp 7555 89
imp 7556 216
= 231 298
imp 7558 89
all 7559
imp 7560 89
= 2453 893
imp 2488 2131
imp 7563 89
imp 7564 89
imp 2618 7565
imp 7566 89
imp 7567 89
imp 7562 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7561 7582
imp 7583 89
imp 7557 7584
imp 7585 89
imp 7090 7586
imp 7552 7587
all 7588
spec 2441 1 2722
spec 2440 0 7590
spec 7589 51 7591
spec 7522 1 7592
spec 1883 1 2722
mp 1883 7593 7594
mp 2512 7595 2722
subst 7433 231 193 7461 7596
intro 7597
gen 7598
mp 7286 7377 7599
mp 2513 7213 7600
intro 7601
= 2583 17
imp 7603 89
all 7604
imp 7605 89
imp 7606 191
= 25 298
imp 7608 89
all 7609
imp 7610 89
= 1359 893
imp 2618 1472
imp 7613 89
imp 7614 89
imp 7612 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7611 7629
imp 7630 89
imp 7607 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
all 7636
imp 2446 7637
all 7638
imp 240 191
imp 6753 89
all 7641
imp 7642 89
= 1359 0
imp 7320 1472
imp 7645 89
imp 7646 89
imp 7644 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
imp 7643 7661
imp 7662 89
imp 7640 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
all 7668
ind 2446
spec 7666 0 2722
spec 7372 1 7373
= 0 1
imp 7673 89
imp 7674 244
imp 97 7675
spec 210 0 2722
spec 7676 1 7677
spec 97 1 2722
mp 97 7678 7679
refl 0
law 7681
subst 191 0 1 2722 7682
mp 191 2722 7683
intro 7684
mp 7674 7680 7685
mp 244 7672 7686
mp 7371 7671 7687
intro 7688
mp 7668 2722 7689
intro 7690
imp 244 1802
imp 7320 2285
imp 7693 89
imp 7694 89
imp 7350 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7349 7709
imp 7710 89
imp 7692 7711
imp 7712 89
spec 7666 51 2722
subst 1302 1 0 2722 5343
spec 1883 0 2722
subst 7713 0 1 7715 7716
mp 7713 7714 7717
intro 7718
mp 7668 2722 7719
intro 7720
mp 192 7691 7721
intro 7722
dne 7723
gen 7724
mp 7669 7670 7725
spec 198 1 2722
mp 192 7727 2722
= 2378 112
imp 7729 89
all 7730
imp 7731 89
imp 7732 191
= 113 576
imp 7734 89
all 7735
imp 7736 89
= 2176 1241
imp 2412 2253
imp 7739 89
imp 7740 89
imp 7738 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7737 7755
imp 7756 89
imp 7733 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
= 577 17
imp 7763 89
all 7764
imp 7765 89
imp 7766 191
= 25 127
imp 7768 89
all 7769
imp 7770 89
= 1359 534
imp 2201 1472
imp 7773 89
imp 7774 89
imp 7772 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7771 7789
imp 7790 89
imp 7767 7791
imp 7792 89
imp 7793 89
all 7794
= 797 17
imp 7796 89
all 7797
imp 7798 89
imp 7799 191
= 25 379
imp 7801 89
all 7802
imp 7803 89
= 1359 705
imp 1948 1472
imp 7806 89
imp 7807 89
imp 7805 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7804 7822
imp 7823 89
imp 7800 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
spec 7829 1 2722
= 2083 127
imp 7831 89
all 7832
imp 7833 89
imp 7834 191
= 128 578
imp 7836 89
all 7837
imp 7838 89
= 1912 808
imp 1982 1469
imp 7841 89
imp 7842 89
imp 2124 7843
imp 7844 89
imp 7845 89
imp 7840 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7839 7860
imp 7861 89
imp 7835 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
= 797 298
imp 7868 89
all 7869
imp 7870 89
imp 7871 191
= 680 379
imp 7873 89
all 7874
imp 7875 89
= 2317 705
imp 1948 2356
imp 7878 89
imp 7879 89
imp 7877 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7876 7894
imp 7895 89
imp 7872 7896
imp 7897 89
imp 7898 89
all 7899
= 5970 17
imp 7901 89
all 7902
imp 7903 89
imp 7904 191
= 1359 798
imp 6673 1472
imp 7907 89
imp 7908 89
imp 7906 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 888 7923
imp 7924 89
imp 7905 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
spec 7930 6 2722
= 3234 379
imp 7932 89
all 7933
imp 7934 89
imp 7935 191
= 6643 893
imp 7937 89
all 7938
imp 7939 89
= 6648 1368
imp 6697 1469
imp 7942 89
imp 7943 89
imp 3280 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7940 7961
imp 7962 89
imp 7936 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7834 216
imp 1982 2131
imp 7970 89
imp 7971 89
imp 2124 7972
imp 7973 89
imp 7974 89
imp 7840 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7839 7989
imp 7990 89
imp 7969 7991
imp 7992 89
spec 7966 8 2722
= 3234 5
imp 7995 89
all 7996
imp 7997 89
= 18 0
imp 7998 7999
= 8 893
imp 8001 89
all 8002
imp 8003 89
= 1599 1368
+ 527 379
* 59 8006
= 8007 17
imp 8008 89
imp 1463 8009
imp 8010 89
imp 8011 89
imp 1634 8012
imp 8013 89
imp 8014 89
imp 3280 8015
imp 8016 89
imp 8017 89
imp 8005 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8004 8032
imp 8033 89
imp 8000 8034
imp 8035 89
refl 112
law 8037
subst 5407 112 168 2722 8038
= 5970 127
imp 8040 89
all 8041
imp 8042 89
imp 8043 2540
= 128 527
imp 8045 89
all 8046
imp 8047 89
= 1912 798
imp 1982 2547
imp 8050 89
imp 8051 89
imp 6673 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8048 8069
imp 8070 89
imp 8044 8071
imp 8072 89
= 5970 576
imp 8074 89
all 8075
imp 8076 89
imp 8077 191
= 577 527
imp 8079 89
all 8080
imp 8081 89
= 2022 798
imp 6673 2061
imp 8084 89
imp 8085 89
imp 8083 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8082 8100
imp 8101 89
imp 8078 8102
imp 8103 89
= 3234 576
imp 8105 89
all 8106
imp 8107 89
imp 8108 6753
= 577 893
imp 8110 89
all 8111
imp 8112 89
= 2022 1368
imp 2058 6761
imp 8115 89
imp 8116 89
imp 3280 8117
imp 8118 89
imp 8119 89
imp 8114 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8113 8134
imp 8135 89
imp 8109 8136
imp 8137 89
imp 8104 8138
imp 8073 8139
= 1668 379
imp 8141 89
all 8142
imp 8143 89
imp 8144 1322
= 6643 534
imp 8146 89
all 8147
imp 8148 89
= 6648 812
imp 6697 1988
imp 8151 89
imp 8152 89
imp 1718 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8149 8170
imp 8171 89
imp 8145 8172
imp 8173 89
= 1668 578
imp 8175 89
all 8176
imp 8177 89
imp 8178 191
= 797 534
imp 8180 89
all 8181
imp 8182 89
= 6411 812
imp 1718 6464
imp 8185 89
imp 8186 89
imp 8184 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8183 8201
imp 8202 89
imp 8179 8203
imp 8204 89
= 3434 578
imp 8206 89
all 8207
imp 8208 89
imp 8209 216
= 797 1241
imp 8211 89
all 8212
imp 8213 89
= 6411 1534
imp 6436 2131
imp 8216 89
imp 8217 89
imp 3481 8218
imp 8219 89
imp 8220 89
imp 8215 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8214 8235
imp 8236 89
imp 8210 8237
imp 8238 89
imp 8205 8239
imp 8174 8240
all 8241
spec 7002 17 7003
spec 8242 5 8243
spec 8140 1 8244
mp 7175 8245 2722
mp 7898 8246 2722
subst 8036 168 112 8039 8247
mp 7993 7994 8248
intro 8249
mp 7968 2722 8250
intro 8251
gen 8252
mp 7900 7931 8253
intro 8254
dne 8255
mp 7867 2722 8256
intro 8257
gen 8258
mp 7795 7830 8259
intro 8260
dne 8261
mp 7762 2722 8262
intro 8263
gen 8264
mp 196 7728 8265
intro 8266
dne 8267
mp 7636 2722 8268
intro 8269
= 7378 5
imp 8271 89
all 8272
imp 8273 89
imp 8274 1802
= 8 168
imp 8276 89
all 8277
imp 8278 89
= 1599 578
imp 7412 2285
imp 8281 89
imp 8282 89
imp 8280 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8279 8297
imp 8298 89
imp 8275 8299
imp 8300 89
spec 7634 51 2722
= 2583 5
imp 8303 89
all 8304
imp 8305 89
imp 8306 1802
= 8 298
imp 8308 89
all 8309
imp 8310 89
= 1599 893
imp 2618 2285
imp 8313 89
imp 8314 89
imp 8312 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8311 8329
imp 8330 89
imp 8307 8331
imp 8332 89
spec 1883 6 2722
subst 8333 0 1 7715 8334
mp 8301 8302 8335
intro 8336
mp 7636 2722 8337
intro 8338
mp 192 8270 8339
intro 8340
dne 8341
gen 8342
intro 8343
gen 8344
mp 7639 7726 8345
mp 2447 7602 8346
intro 8347
imp 2170 89
= 112 17
imp 8350 89
imp 3307 89
imp 6486 89
= 577 5
imp 8354 89
all 8355
imp 8356 89
imp 8353 8357
imp 650 8358
spec 210 17 2722
spec 8359 112 8360
= 797 5
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8366 884
spec 1887 112 2722
spec 8367 17 8368
mp 8349 8369 2722
mp 2175 8361 8370
subst 4359 17 112 2722 4388
mp 8350 2722 8372
intro 8373
mp 8352 8371 8374
imp 2087 7999
imp 2058 8012
imp 8377 89
imp 8378 89
imp 2124 8379
imp 8380 89
imp 8381 89
imp 2089 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 582 8396
imp 8397 89
imp 8376 8398
imp 8399 89
imp 2016 1322
imp 2058 1988
imp 8402 89
imp 8403 89
imp 1948 8404
imp 8405 89
imp 8406 89
imp 2023 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
all 8419
imp 8420 89
imp 2021 8421
imp 8422 89
imp 8401 8423
imp 8424 89
imp 1906 2540
imp 1948 8052
imp 8427 89
imp 8428 89
imp 1913 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 1911 8443
imp 8444 89
imp 8426 8445
imp 8446 89
+ 576 5
= 8448 379
imp 6641 3439
imp 6697 3487
imp 8451 89
imp 8452 89
imp 6673 8453
imp 8454 89
imp 8455 89
imp 6649 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 6647 8470
imp 8471 89
imp 8450 8472
imp 8473 89
= 113 0
imp 6405 8475
* 59 5866
= 8477 17
imp 8478 89
imp 1463 8479
imp 8480 89
imp 8481 89
imp 6436 8482
imp 8483 89
imp 8484 89
imp 3280 8485
imp 8486 89
imp 8487 89
imp 6412 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 6410 8502
imp 8503 89
imp 8476 8504
imp 8505 89
imp 6752 8506
imp 8474 8507
imp 8449 8508
+ 578 17
= 8510 527
imp 8511 6870
all 8512
+ 893 17
= 8514 534
= 5305 534
imp 8516 89
all 8517
imp 8518 89
imp 8519 1322
= 5453 705
imp 8521 89
all 8522
imp 8523 89
+ 812 112
= 8525 819
= 577 1693
imp 8527 89
all 8528
imp 8529 89
+ 1698 127
= 17 8531
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 8530 8536
imp 8537 89
imp 8538 89
imp 1689 8539
imp 8540 89
imp 8541 89
imp 977 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 1988
imp 8551 89
imp 8552 89
imp 6915 8553
imp 8554 89
imp 8555 89
imp 8526 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8524 8570
imp 8571 89
imp 8520 8572
imp 8573 89
= 5305 1241
imp 8575 89
all 8576
imp 8577 89
imp 8578 191
= 1668 705
imp 8580 89
all 8581
imp 8582 89
+ 1534 112
= 8584 819
= 577 3456
imp 8586 89
all 8587
imp 8588 89
+ 3461 127
= 17 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8597 89
imp 3453 8598
imp 8599 89
imp 8600 89
imp 977 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 1469
imp 8610 89
imp 8611 89
imp 6915 8612
imp 8613 89
imp 8614 89
imp 8585 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8583 8629
imp 8630 89
imp 8579 8631
imp 8632 89
= 3707 1241
imp 8634 89
all 8635
imp 8636 89
imp 8637 216
= 1668 808
imp 8639 89
all 8640
imp 8641 89
= 8584 1921
imp 8609 2131
imp 8644 89
imp 8645 89
imp 3751 8646
imp 8647 89
imp 8648 89
imp 8643 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8642 8663
imp 8664 89
imp 8638 8665
imp 8666 89
imp 8633 8667
imp 8574 8668
imp 8515 8669
all 8670
all 8671
= 1901 705
= 5320 127
imp 8674 89
all 8675
imp 8676 89
imp 8677 1322
= 128 798
imp 8679 89
all 8680
imp 8681 89
= 1912 1727
= 169 3823
imp 8684 89
all 8685
imp 8686 89
imp 8687 1001
all 8688
all 8689
* 3446 5
s 8691
= 797 8692
imp 8693 89
all 8694
imp 8695 89
* 1 8692
+ 8697 379
= 17 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
imp 8705 89
imp 8690 8706
imp 8707 89
imp 8708 89
imp 977 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 1991
imp 8718 89
imp 8719 89
imp 8683 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8682 8734
imp 8735 89
imp 8678 8736
imp 8737 89
= 5320 576
imp 8739 89
all 8740
imp 8741 89
imp 8742 191
= 577 798
imp 8744 89
all 8745
imp 8746 89
= 2022 1727
imp 8717 2061
imp 8749 89
imp 8750 89
imp 8748 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8747 8765
imp 8766 89
imp 8743 8767
imp 8768 89
= 3891 576
imp 8770 89
all 8771
imp 8772 89
imp 8773 216
= 577 1368
imp 8775 89
all 8776
imp 8777 89
= 2022 1728
imp 3935 2134
imp 8780 89
imp 8781 89
imp 8779 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8778 8796
imp 8797 89
imp 8774 8798
imp 8799 89
imp 8769 8800
imp 8738 8801
imp 8673 8802
all 8803
all 8804
all 8805
spec 2162 127 2722
spec 8806 112 8807
spec 8672 1 8808
spec 8513 17 8809
spec 8509 5 8810
mp 2313 8811 2722
mp 8447 8812 2722
mp 8425 8813 2722
mp 8400 2722 8814
intro 8815
gen 8816
mp 2315 8375 8817
intro 8818
dne 8819
mp 2436 2722 8820
intro 8821
imp 2087 191
imp 2124 2061
imp 8824 89
imp 8825 89
imp 2089 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 582 8840
imp 8841 89
imp 8823 8842
imp 8843 89
= 1 18
= 13 51
= 680 112
imp 8847 89
all 8848
imp 8849 89
imp 8850 1802
= 113 112
imp 8852 89
all 8853
imp 8854 89
= 2176 527
imp 2225 1859
imp 8857 89
imp 8858 89
imp 1395 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8855 8876
imp 8877 89
imp 8851 8878
imp 8879 89
imp 8850 1322
imp 1395 2228
imp 8882 89
imp 8883 89
imp 8856 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8855 8898
imp 8899 89
imp 8881 8900
imp 8901 89
= 577 127
imp 8903 89
all 8904
imp 8905 89
imp 8906 2540
= 128 127
imp 8908 89
all 8909
imp 8910 89
= 1912 534
imp 2201 8052
imp 8913 89
imp 8914 89
imp 8912 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8911 8929
imp 8930 89
imp 8907 8931
imp 8932 89
imp 8906 191
imp 2201 7843
imp 8935 89
imp 8936 89
imp 8912 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8911 8951
imp 8952 89
imp 8934 8953
imp 8954 89
= 17 1
imp 8955 8956
imp 8933 8957
= 797 379
imp 8959 89
all 8960
imp 8961 89
imp 8962 1322
= 6643 379
imp 8964 89
all 8965
imp 8966 89
= 6648 705
imp 1948 8153
imp 8969 89
imp 8970 89
imp 8968 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8967 8985
imp 8986 89
imp 8963 8987
imp 8988 89
imp 8962 191
imp 1948 7944
imp 8991 89
imp 8992 89
imp 8968 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 8967 9007
imp 9008 89
imp 8990 9009
imp 9010 89
imp 9011 104
imp 8989 9012
all 9013
= 5970 112
imp 9015 89
all 9016
imp 9017 89
imp 9018 1322
= 113 527
imp 9020 89
all 9021
imp 9022 89
= 2176 798
imp 6673 2228
imp 9025 89
imp 9026 89
imp 9024 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9023 9041
imp 9042 89
imp 9019 9043
imp 9044 89
imp 9018 191
imp 6673 2253
imp 9047 89
imp 9048 89
imp 9024 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9023 9063
imp 9064 89
imp 9046 9065
imp 9066 89
imp 9067 104
imp 9045 9068
all 9069
all 9070
spec 2279 17 2722
spec 9071 17 9072
spec 9014 5 9073
spec 8958 51 9074
imp 2745 2540
= 1912 127
imp 1829 8052
imp 9078 89
imp 9079 89
imp 9077 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 650 9094
imp 9095 89
imp 9076 9096
imp 9097 89
subst 9098 112 17 2722 2722
mp 8902 9075 9099
spec 2306 17 2722
mp 8880 9100 9101
subst 2925 5 51 9102 2956
imp 2082 191
imp 2016 9104
imp 7927 191
imp 7904 9106
all 9107
spec 1497 112 2722
spec 9108 168 9109
spec 9105 1 9110
= 7 576
imp 9112 89
all 9113
imp 9114 89
subst 5407 112 17 2722 8038
spec 92 168 2722
subst 9115 17 112 9116 9117
mp 2311 9111 9118
mp 2377 9119 2722
subst 1302 1 0 9120 5343
add0 51
law 9122
subst 7287 0 1 9121 9123
subst 8846 51 5 9103 9124
refl 8
law 9126
subst 8845 8 51 9125 9127
imp 9115 1802
= 2022 127
imp 2058 1859
imp 9131 89
imp 9132 89
imp 1829 9133
imp 9134 89
imp 9135 89
imp 9130 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 8357 9150
imp 9151 89
imp 9129 9152
imp 9153 89
= 298 193
refl 168
law 9156
subst 9155 17 112 9116 9157
spec 2306 168 2722
subst 9154 168 298 9158 9159
subst 8844 51 8 9128 9160
mp 2436 2722 9161
intro 9162
mp 8351 8822 9163
intro 9164
dne 9165
mp 2436 2722 9166
intro 9167
= 13 0
imp 1906 191
imp 1948 7843
imp 9171 89
imp 9172 89
imp 1913 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 1911 9187
imp 9188 89
imp 9170 9189
imp 9190 89
imp 9191 191
imp 1906 9192
spec 9108 17 9109
spec 9193 5 9194
mp 2170 9195 2722
mp 2249 9196 2722
subst 2925 5 0 9197 2956
= 2 0
= 113 298
imp 9200 89
all 9201
imp 9202 89
imp 650 8365
imp 1906 9204
= 5970 5
imp 9206 89
all 9207
imp 9208 89
imp 108 9209
imp 7904 9210
all 9211
spec 125 298 2722
spec 9212 17 9213
spec 9205 168 9214
mp 2170 9215 2722
spec 102 17 2722
mp 9203 9216 9217
mp 2311 9111 9218
mp 2377 9219 2722
subst 1302 1 0 9220 5343
add0 0
law 9222
subst 9199 0 1 9221 9223
subst 9169 0 5 9198 9224
subst 8845 8 0 9225 9127
= 2083 5
imp 9227 89
all 9228
imp 9229 89
imp 9230 1597
= 8 578
imp 9232 89
all 9233
imp 9234 89
= 1599 808
imp 2124 1643
imp 9237 89
imp 9238 89
imp 9236 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9235 9253
imp 9254 89
imp 9231 9255
imp 9256 89
imp 9230 9257
spec 1666 298 2722
spec 9258 168 9259
= 2083 6
imp 9261 89
all 9262
imp 9263 89
imp 8365 9264
spec 175 298 2722
spec 9265 17 9266
mp 2170 9267 2722
mp 2382 9260 9268
subst 8844 0 8 9226 9269
mp 2436 2722 9270
intro 9271
mp 8349 9168 9272
intro 9273
dne 9274
intro 9275
intro 9276
gen 9277
gen 9278
gen 9279
gen 9280
mp 2442 8348 9281
intro 9282
spec 1141 1 2722
imp 1507 1802
= 25 17
imp 9286 89
all 9287
imp 9288 89
= 1359 379
imp 1429 1859
imp 9291 89
imp 9292 89
imp 1533 9293
imp 9294 89
imp 9295 89
imp 9290 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9289 9310
imp 9311 89
imp 9285 9312
imp 9313 89
* 52 51
= 9315 1
= 7444 5
+ 17 0
= 9318 17
= 1854 5
imp 9320 8880
imp 1028 9321
imp 1235 9322
imp 1235 9323
imp 9319 9324
+ 112 0
= 9326 112
= 797 1438
imp 9328 89
all 9329
imp 9330 89
+ 1443 379
= 17 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9331 9337
imp 9338 89
imp 9339 89
imp 1436 9340
imp 9341 89
imp 9342 89
imp 977 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
= 577 1438
imp 9352 89
all 9353
imp 9354 89
+ 1443 127
= 17 9356
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
imp 9355 9361
imp 9362 89
imp 9363 89
imp 1436 9364
imp 9365 89
imp 9366 89
imp 977 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 8906 1802
imp 1982 1859
imp 9377 89
imp 9378 89
imp 2201 9379
imp 9380 89
imp 9381 89
imp 8912 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 8911 9396
imp 9397 89
imp 9376 9398
imp 9399 89
imp 1855 9400
imp 1028 9401
imp 9375 9402
imp 9351 9403
imp 9327 9404
all 9405
+ 127 0
= 9407 127
imp 8962 1802
imp 6697 1859
imp 9410 89
imp 9411 89
imp 1948 9412
imp 9413 89
imp 9414 89
imp 8968 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 8967 9429
imp 9430 89
imp 9409 9431
imp 9432 89
imp 1855 9433
imp 1028 9434
imp 1634 9435
imp 1829 9436
imp 9408 9437
all 9438
all 9439
= 5970 527
imp 9441 89
all 9442
imp 9443 89
imp 9444 1802
= 1675 527
imp 9446 89
all 9447
imp 9448 89
= 1680 798
imp 1755 1859
imp 9451 89
imp 9452 89
imp 6673 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9449 9470
imp 9471 89
imp 9445 9472
imp 9473 89
imp 1855 9474
imp 1463 9475
imp 1429 9476
imp 1533 9477
imp 9290 9478
all 9479
all 9480
all 9481
= 1668 534
imp 9483 89
all 9484
imp 9485 89
imp 9486 1673
= 5453 534
imp 9488 89
all 9489
imp 9490 89
= 8525 812
imp 8550 1761
imp 9493 89
imp 9494 89
imp 1718 9495
imp 9496 89
imp 9497 89
imp 9492 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9491 9512
imp 9513 89
imp 9487 9514
imp 9515 89
imp 1465 9516
imp 1463 9517
imp 2225 9518
imp 1395 9519
imp 8856 9520
all 9521
all 9522
all 9523
all 9524
= 5305 527
imp 9526 89
all 9527
imp 9528 89
imp 9529 1673
= 1675 705
imp 9531 89
all 9532
imp 9533 89
= 1680 819
imp 6915 1764
imp 9536 89
imp 9537 89
imp 9535 9538
imp 9539 89
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9534 9552
imp 9553 89
imp 9530 9554
imp 9555 89
imp 1465 9556
imp 1463 9557
imp 1429 9558
imp 2201 9559
imp 7772 9560
all 9561
all 9562
all 9563
all 9564
all 9565
spec 1796 5 2722
spec 9566 5 9567
spec 9525 51 9568
spec 9482 0 9569
spec 9440 1 9570
spec 9406 1 9571
spec 9325 51 9572
add0 5
law 9574
mp 9317 9573 9575
mp 1097 9576 2722
mp 1097 9577 2722
mp 1042 9578 2722
* 5 51
* 9580 51
= 9581 1
spec 53 1 2722
= 9581 52
refl 9315
law 9585
subst 9584 52 1 9583 9586
subst 9582 52 1 9583 9587
mp 9316 9579 9588
mp 9314 2722 9589
intro 9590
gen 9591
mp 1140 9284 9592
intro 9593
dne 9594
gen 9595
mp 2307 9283 9596
intro 9597
= 680 1404
imp 9599 89
all 9600
imp 9601 89
+ 1409 112
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 1402 9611
imp 9612 89
imp 9613 89
imp 977 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
spec 1141 127 2722
= 127 112
imp 1463 89
all 9627
spec 1141 17 2722
= 379 127
= 69 193
imp 9631 89
all 9632
= 59 0
imp 9634 89
spec 198 59 2722
= 0 59
imp 244 7674
spec 189 0 2722
spec 9638 59 9639
= 231 148
imp 9641 89
all 9642
imp 9643 89
imp 244 9644
imp 508 9645
spec 251 5 2722
spec 9646 1 9647
= 680 1957
imp 9649 89
all 9650
imp 9651 89
+ 1962 112
= 17 9653
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
imp 9652 9658
imp 9659 89
imp 9660 89
imp 1955 9661
imp 9662 89
imp 9663 89
imp 977 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 244
spec 2165 527 2722
spec 9673 5 9674
mp 2225 9675 2722
mp 240 9648 9676
= 680 1609
imp 9678 89
all 9679
imp 9680 89
+ 1614 112
= 17 9682
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
imp 9681 9687
imp 9688 89
imp 9689 89
imp 1607 9690
imp 9691 89
imp 9692 89
imp 977 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 244
spec 2165 112 2722
spec 9702 1 9703
mp 1463 9704 2722
mp 244 9677 9705
mp 248 9640 9706
= 1 69
refl 59
law 9709
subst 9708 59 0 2722 9710
mp 9637 9707 9711
intro 9712
mp 9635 9636 9713
= 527 379
* 527 193
* 379 193
= 9716 9717
* 534 193
= 9719 9716
= 534 527
imp 9720 9721
* 705 193
= 9723 221
= 705 5
imp 9724 9725
all 9726
spec 229 527 2722
spec 9727 379 9728
spec 9722 1 9729
* 527 1
= 5912 9731
* 534 363
= 9733 1
* 69 527
* 379 69
* 363 534
= 9737 1
= 127 1
* 69 379
* 363 527
= 9741 1
* 17 379
* 5 9743
* 527 363
= 1 9745
= 9745 1
* 5 17
* 379 9748
* 17 112
* 527 9750
= 9751 1
* 379 17
* 5 9753
* 527 112
* 17 9755
= 9756 70
* 1 527
= 9731 9758
spec 66 379 2722
spec 9759 17 9760
refl 9754
law 9762
subst 9757 9753 9743 9761 9763
* 5 379
* 9765 17
* 17 527
* 9767 1
* 17 9731
= 9768 9769
* 148 1
* 112 59
= 9771 9772
all 9773
spec 86 5 2722
spec 9774 379 9775
spec 9770 17 9776
* 379 5
* 9778 17
* 527 17
* 9780 112
* 1 112
= 9781 9782
spec 9759 5 9760
refl 9779
law 9785
subst 9783 9778 9765 9784 9786
= 1 9781
* 9780 1
* 527 70
= 9789 9790
* 534 5
* 9792 1
* 534 59
= 9793 9794
all 9795
spec 86 379 2722
spec 9796 5 9797
spec 9791 17 9798
subst 9788 9779 9749 9799 9786
subst 9752 9779 9766 9787 9800
subst 9752 9766 9754 9777 9801
subst 9752 9754 9744 9764 9802
= 9745 9731
= 253 9782
spec 66 17 2722
spec 9805 5 9806
refl 9736
law 9808
subst 9804 69 9748 9807 9809
subst 9747 9749 9744 9803 9810
subst 9746 9736 9744 9811 9809
* 9748 379
* 9750 1
* 17 253
= 9814 9815
spec 9774 17 9775
spec 9816 379 9817
= 9741 9758
refl 9740
law 9820
subst 9819 69 9748 9807 9821
subst 9742 9813 9744 9818 9822
subst 9742 9744 9736 9812 9823
= 1 9741
= 5970 1923
imp 9826 89
all 9827
imp 9828 89
+ 1928 527
= 17 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9829 9835
imp 9836 89
imp 9837 89
imp 1920 9838
imp 9839 89
imp 9840 89
imp 977 9841
imp 9842 89
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
= 5866 705
= 5320 705
imp 9851 89
all 9852
imp 9853 89
imp 9854 3552
= 5463 798
imp 9856 89
all 9857
imp 9858 89
+ 819 112
= 9860 1727
= 577 6890
imp 9862 89
all 9863
imp 9864 89
+ 6895 127
= 17 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 89
imp 6888 9874
imp 9875 89
imp 9876 89
imp 977 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 3600
imp 9886 89
imp 9887 89
imp 8717 9888
imp 9889 89
imp 9890 89
imp 9861 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9859 9905
imp 9906 89
imp 9855 9907
imp 9908 89
= 6195 798
imp 9910 89
all 9911
imp 9912 89
imp 9913 3631
= 5474 812
imp 9915 89
all 9916
imp 9917 89
+ 1727 112
= 9919 1690
= 169 4008
imp 9921 89
all 9922
imp 9923 89
imp 9924 1001
all 9925
all 9926
* 3639 5
s 9928
= 797 9929
imp 9930 89
all 9931
imp 9932 89
* 1 9929
+ 9934 379
= 17 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9933 9940
imp 9941 89
imp 9942 89
imp 9927 9943
imp 9944 89
imp 9945 89
imp 977 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
= 577 8692
imp 9955 89
all 9956
imp 9957 89
+ 8697 127
= 17 9959
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
imp 9958 9964
imp 9965 89
imp 9966 89
imp 8690 9967
imp 9968 89
imp 9969 89
imp 977 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 3682
imp 9979 89
imp 9980 89
imp 9954 9981
imp 9982 89
imp 9983 89
imp 9920 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9918 9998
imp 9999 89
imp 9914 10000
imp 10001 89
+ 705 379
= 10003 798
= 1668 1730
imp 10005 89
all 10006
imp 10007 89
+ 1735 534
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 89
imp 1726 10017
imp 10018 89
imp 10019 89
imp 977 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
* 253 527
= 10029 127
imp 9622 10030
imp 9849 10031
imp 10028 10032
imp 10004 10033
imp 10002 10034
+ 1921 1
= 10036 812
imp 10037 89
all 10038
imp 10039 89
imp 10040 3816
= 5805 819
imp 10042 89
all 10043
imp 10044 89
+ 1690 112
= 10046 1719
= 169 4184
imp 10048 89
all 10049
imp 10050 89
imp 10051 1001
all 10052
all 10053
* 3824 5
s 10055
= 797 10056
imp 10057 89
all 10058
imp 10059 89
* 1 10056
+ 10061 379
= 17 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10060 10067
imp 10068 89
imp 10069 89
imp 10054 10070
imp 10071 89
imp 10072 89
imp 977 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
= 577 9929
imp 10082 89
all 10083
imp 10084 89
+ 9934 127
= 17 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10085 10091
imp 10092 89
imp 10093 89
imp 9927 10094
imp 10095 89
imp 10096 89
imp 977 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 3866
imp 10106 89
imp 10107 89
imp 10081 10108
imp 10109 89
imp 10110 89
imp 10047 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10045 10125
imp 10126 89
imp 10041 10127
imp 10128 89
+ 798 527
= 10130 812
= 5305 1693
imp 10132 89
all 10133
imp 10134 89
+ 1698 705
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
imp 10143 89
imp 1689 10144
imp 10145 89
imp 10146 89
imp 977 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
= 680 1370
imp 10156 89
all 10157
imp 10158 89
+ 1375 112
= 17 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 89
imp 1367 10168
imp 10169 89
imp 10170 89
imp 977 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
= 3482 379
imp 10179 10180
imp 1755 10181
imp 10155 10182
imp 10131 10183
imp 10129 10184
all 10185
+ 1728 1
= 10187 819
imp 10188 89
all 10189
imp 10190 89
= 705 0
imp 10191 10192
+ 819 1
= 10194 1727
imp 10195 89
all 10196
imp 10197 89
+ 1719 112
= 10199 1682
= 169 4844
imp 10201 89
all 10202
imp 10203 89
imp 10204 1001
all 10205
all 10206
* 4009 5
s 10208
= 797 10209
imp 10210 89
all 10211
imp 10212 89
* 1 10209
+ 10214 379
= 17 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10213 10220
imp 10221 89
imp 10222 89
imp 10207 10223
imp 10224 89
imp 10225 89
imp 977 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
= 577 10056
imp 10235 89
all 10236
imp 10237 89
+ 10061 127
= 17 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10238 10244
imp 10245 89
imp 10246 89
imp 10054 10247
imp 10248 89
imp 10249 89
imp 977 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
all 10256
imp 10257 89
* 59 1727
= 10259 17
imp 10260 89
imp 1463 10261
imp 10262 89
imp 10263 89
imp 10258 10264
imp 10265 89
imp 10266 89
imp 10234 10267
imp 10268 89
imp 10269 89
imp 10200 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10198 10284
imp 10285 89
imp 10193 10286
imp 10287 89
+ 812 534
= 10289 819
imp 9672 1757
imp 8550 10291
imp 6915 10292
imp 10290 10293
imp 10288 10294
all 10295
all 10296
+ 1691 1
= 10298 1727
imp 10299 89
all 10300
imp 10301 89
= 798 0
imp 10302 10303
+ 1727 1
= 10305 1690
imp 10306 89
all 10307
imp 10308 89
+ 1682 112
= 10310 3638
= 169 4995
imp 10312 89
all 10313
imp 10314 89
imp 10315 1001
all 10316
all 10317
* 4185 5
s 10319
= 797 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 379
= 17 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
imp 10333 89
imp 10318 10334
imp 10335 89
imp 10336 89
imp 977 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
= 577 10209
imp 10346 89
all 10347
imp 10348 89
+ 10214 127
= 17 10350
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 10349 10355
imp 10356 89
imp 10357 89
imp 10207 10358
imp 10359 89
imp 10360 89
imp 977 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
* 59 1690
= 10370 17
imp 10371 89
imp 1463 10372
imp 10373 89
imp 10374 89
imp 10369 10375
imp 10376 89
imp 10377 89
imp 10345 10378
imp 10379 89
imp 10380 89
imp 10311 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10309 10395
imp 10396 89
imp 10304 10397
imp 10398 89
imp 1463 3596
imp 9885 10400
imp 8717 10401
imp 9861 10402
imp 10399 10403
all 10404
all 10405
all 10406
+ 3245 1
= 10408 1690
imp 10409 89
all 10410
imp 10411 89
imp 10412 1673
+ 1690 1
= 10414 1719
imp 10415 89
all 10416
imp 10417 89
+ 3638 112
= 10419 3823
= 169 5131
imp 10421 89
all 10422
imp 10423 89
imp 10424 1001
all 10425
all 10426
s 4844
* 10428 5
s 10429
= 797 10430
imp 10431 89
all 10432
imp 10433 89
* 1 10430
+ 10435 379
= 17 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10434 10441
imp 10442 89
imp 10443 89
imp 10427 10444
imp 10445 89
imp 10446 89
imp 977 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
= 577 10320
imp 10456 89
all 10457
imp 10458 89
+ 10325 127
= 17 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10459 10465
imp 10466 89
imp 10467 89
imp 10318 10468
imp 10469 89
imp 10470 89
imp 977 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10479 1761
imp 10480 89
imp 10481 89
imp 10455 10482
imp 10483 89
imp 10484 89
imp 10420 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
all 10497
imp 10498 89
imp 10418 10499
imp 10500 89
imp 10413 10501
imp 10502 89
imp 9978 1889
imp 9954 10504
imp 9920 10505
imp 10503 10506
all 10507
all 10508
all 10509
all 10510
+ 3446 1
= 10512 527
imp 10513 89
all 10514
imp 10515 89
imp 10516 1673
= 1675 1682
imp 10518 89
all 10519
imp 10520 89
= 1680 4008
= 169 5234
imp 10523 89
all 10524
imp 10525 89
imp 10526 1001
all 10527
all 10528
s 4995
* 10530 5
s 10531
= 797 10532
imp 10533 89
all 10534
imp 10535 89
* 1 10532
+ 10537 379
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10536 10543
imp 10544 89
imp 10545 89
imp 10529 10546
imp 10547 89
imp 10548 89
imp 977 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 1764
imp 10558 89
imp 10559 89
imp 10522 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10521 10574
imp 10575 89
imp 10517 10576
imp 10577 89
= 1359 1719
imp 10081 1890
imp 10579 10580
imp 10578 10581
all 10582
all 10583
all 10584
all 10585
all 10586
spec 1899 705 2722
spec 10587 534 10588
spec 10511 379 10589
spec 10407 127 10590
spec 10297 112 10591
spec 10186 17 10592
spec 10035 5 10593
mp 9909 10594 2722
mp 9850 10595 2722
mp 9849 10596 2722
mp 2201 10597 2722
mp 1634 10598 2722
subst 9825 9740 112 10599 9821
subst 9739 9740 9736 9824 10600
imp 9854 3631
imp 9885 3682
imp 10603 89
imp 10604 89
imp 8717 10605
imp 10606 89
imp 10607 89
imp 9861 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 9859 10622
imp 10623 89
imp 10602 10624
imp 10625 89
imp 9913 3816
imp 9978 3866
imp 10628 89
imp 10629 89
imp 9954 10630
imp 10631 89
imp 10632 89
imp 9920 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 9918 10647
imp 10648 89
imp 10627 10649
imp 10650 89
* 253 534
= 10652 127
imp 9622 10653
imp 9849 10654
imp 10028 10655
imp 10004 10656
imp 10651 10657
imp 10040 10192
imp 10105 10264
imp 10660 89
imp 10661 89
imp 10081 10662
imp 10663 89
imp 10664 89
imp 10047 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10045 10679
imp 10680 89
imp 10659 10681
imp 10682 89
= 1756 379
imp 10179 10684
imp 1755 10685
imp 10155 10686
imp 10131 10687
imp 10683 10688
all 10689
imp 10191 10303
imp 10258 10375
imp 10692 89
imp 10693 89
imp 10234 10694
imp 10695 89
imp 10696 89
imp 10200 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
all 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10198 10711
imp 10712 89
imp 10691 10713
imp 10714 89
imp 9672 3596
imp 8550 10716
imp 6915 10717
imp 10290 10718
imp 10715 10719
all 10720
all 10721
= 812 0
imp 10302 10723
* 59 1719
= 10725 17
imp 10726 89
imp 1463 10727
imp 10728 89
imp 10729 89
imp 10369 10730
imp 10731 89
imp 10732 89
imp 10345 10733
imp 10734 89
imp 10735 89
imp 10311 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10309 10750
imp 10751 89
imp 10724 10752
imp 10753 89
imp 1463 3678
imp 9885 10755
imp 8717 10756
imp 9861 10757
imp 10754 10758
all 10759
all 10760
all 10761
spec 10511 527 10589
spec 10762 127 10763
spec 10722 112 10764
spec 10690 17 10765
spec 10658 5 10766
mp 10626 10767 2722
mp 9850 10768 2722
mp 9849 10769 2722
mp 2201 10770 2722
mp 1634 10771 2722
subst 9738 112 9736 10601 10772
* 5 9767
= 1 9737
* 9748 527
spec 9816 527 9817
* 1 534
= 9737 10778
refl 9735
law 10780
subst 10779 69 9748 9807 10781
subst 9738 10776 10774 10777 10782
subst 10775 9735 10774 10783 10781
* 527 9748
* 534 9750
= 10786 1
* 5 9780
* 534 112
* 17 10789
= 10790 70
= 5912 10778
spec 66 527 2722
spec 10792 17 10793
refl 10788
law 10795
subst 10791 9780 9767 10794 10796
* 5 527
* 10798 17
* 17 534
* 10800 1
* 17 5912
= 10801 10802
spec 9774 527 9775
spec 10803 17 10804
* 527 5
* 10806 17
* 534 17
* 10808 112
= 10809 9782
spec 10792 5 10793
refl 10807
law 10812
subst 10810 10806 10798 10811 10813
= 1 10809
* 10808 1
* 534 70
= 10816 10817
* 705 5
* 10819 1
* 705 59
= 10820 10821
all 10822
spec 86 527 2722
spec 10823 5 10824
spec 10818 17 10825
subst 10815 10807 10785 10826 10813
subst 10787 10807 10799 10814 10827
subst 10787 10799 10788 10805 10828
subst 10787 10788 10774 10797 10829
= 9733 5912
* 527 69
refl 10832
law 10833
subst 10831 69 9748 9807 10834
subst 9734 10785 10774 10830 10835
subst 9734 10774 9735 10784 10836
subst 9734 9735 9736 10773 10837
subst 9732 69 193 2722 10838
mp 9718 9730 10839
mp 9715 2722 10840
intro 10841
gen 10842
mp 9633 9714 10843
intro 10844
dne 10845
mp 9630 2722 10846
intro 10847
gen 10848
mp 9628 9629 10849
intro 10850
dne 10851
mp 9626 2722 10852
intro 10853
gen 10854
mp 9624 9625 10855
intro 10856
dne 10857
mp 8350 2722 10858
intro 10859
gen 10860
mp 9624 9625 10861
intro 10862
dne 10863
mp 37 2722 10864
intro 10865
gen 10866
mp 2174 8370 10867
intro 10868
dne 10869
mp 104 2722 10870
intro 10871
spec 9193 1 9194
mp 2170 10873 2722
mp 2274 10874 2722
subst 1302 1 0 10875 5343
subst 8956 0 1 10876 9197
mp 104 2722 10877
intro 10878
mp 8349 10872 10879
intro 10880
dne 10881
intro 10882
intro 10883
gen 10884
gen 10885
gen 10886
gen 10887
mp 2280 9598 10888
intro 10889
imp 1166 244
all 10891
imp 2165 10892
all 10893
imp 1028 244
all 10895
ind 2165
spec 1029 1 2722
mp 1028 10898 2722
subst 1302 1 51 10899 5343
spec 235 0 2722
subst 244 51 1 10900 10901
intro 10902
gen 10903
mp 10896 10897 10904
= 5 303
imp 10906 89
imp 1463 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 1276 10912
spec 1210 5 2722
spec 10913 1 10914
mp 1166 10915 2722
subst 2925 5 1201 2722 2956
= 231 576
imp 10918 89
all 10919
imp 10920 89
= 231 583
imp 10922 89
all 10923
imp 10924 89
imp 244 10925
imp 10921 10926
spec 251 168 2722
spec 10927 1 10928
spec 235 17 2722
mp 7561 10929 10930
imp 1463 244
spec 10932 1 2722
mp 1200 10933 2722
mp 244 10931 10934
subst 244 1201 5 10917 10935
intro 10936
mp 1202 2722 2722
intro 10938
intro 10939
mp 1204 2722 10940
intro 10941
dne 10942
mp 1202 10937 10943
intro 10944
mp 1200 2722 2722
intro 10946
intro 10947
mp 1204 2722 10948
intro 10949
dne 10950
mp 1200 10945 10951
intro 10952
mp 1205 10953 2722
mp 240 2722 10954
intro 10955
gen 10956
mp 1207 10916 10957
intro 10958
dne 10959
intro 10960
gen 10961
intro 10962
gen 10963
mp 10894 10905 10964
mp 2166 10890 10965
intro 10966
imp 6405 7999
imp 6436 8012
imp 10969 89
imp 10970 89
imp 3280 10971
imp 10972 89
imp 10973 89
imp 6412 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 6410 10988
imp 10989 89
imp 10968 10990
imp 10991 89
+ 112 17
= 10993 0
imp 6492 10994
+ 534 527
* 59 10996
= 10997 17
imp 10998 89
imp 1463 10999
imp 11000 89
imp 11001 89
imp 6523 11002
imp 11003 89
imp 11004 89
imp 3481 11005
imp 11006 89
imp 11007 89
imp 6499 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 6497 11022
imp 11023 89
imp 10995 11024
imp 11025 89
imp 8637 7350
* 59 5502
= 11028 17
imp 11029 89
imp 1463 11030
imp 11031 89
imp 11032 89
imp 8609 11033
imp 11034 89
imp 11035 89
imp 3751 11036
imp 11037 89
imp 11038 89
imp 8643 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
imp 8642 11053
imp 11054 89
imp 11027 11055
imp 11056 89
* 578 1
* 1437 11058
* 11059 1599
* 1241 17
= 11060 11061
* 808 112
s 11063
+ 11064 1
= 11065 1544
imp 11066 89
all 11067
imp 11068 89
+ 1549 11063
= 17 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 11077 89
imp 1541 11078
imp 11079 89
imp 11080 89
imp 977 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
* 1368 127
s 11090
+ 11091 1
= 11092 2328
imp 11093 89
all 11094
imp 11095 89
+ 2333 11090
= 17 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
imp 11104 89
imp 2325 11105
imp 11106 89
imp 11107 89
imp 977 11108
imp 11109 89
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
* 1534 379
s 11117
+ 11118 1
= 11119 2033
imp 11120 89
all 11121
imp 11122 89
+ 2038 11117
= 17 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11123 11129
imp 11130 89
imp 11131 89
imp 2030 11132
imp 11133 89
imp 11134 89
imp 977 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
+ 893 578
= 11144 1241
+ 1241 893
= 11146 808
* 1921 527
s 11148
+ 11149 1
= 11150 2099
imp 11151 89
all 11152
imp 11153 89
+ 2104 11148
= 17 11155
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 11154 11160
imp 11161 89
imp 11162 89
imp 2096 11163
imp 11164 89
imp 11165 89
imp 977 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
= 680 2328
imp 11175 89
all 11176
imp 11177 89
+ 2333 112
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 2325 11187
imp 11188 89
imp 11189 89
imp 977 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
* 11061 1
* 11199 2125
= 11200 11063
= 3891 808
imp 11202 89
all 11203
imp 11204 89
= 2125 0
imp 11205 11206
= 5305 1368
imp 11208 89
all 11209
imp 11210 89
+ 1921 112
= 11212 1728
= 577 3726
imp 11214 89
all 11215
imp 11216 89
+ 3731 127
= 17 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11217 11223
imp 11224 89
imp 11225 89
imp 3724 11226
imp 11227 89
imp 11228 89
imp 977 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
* 59 5506
= 11238 17
imp 11239 89
imp 1463 11240
imp 11241 89
imp 11242 89
imp 11237 11243
imp 11244 89
imp 11245 89
imp 3935 11246
imp 11247 89
imp 11248 89
imp 11213 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11211 11263
imp 11264 89
imp 11207 11265
imp 11266 89
imp 11201 11267
imp 11198 11268
imp 11143 11269
imp 11174 11270
imp 11147 11271
+ 808 1241
= 11273 1368
* 1728 534
s 11275
+ 11276 1
= 11277 3255
imp 11278 89
all 11279
imp 11280 89
+ 3260 11275
= 17 11282
imp 11283 89
all 11284
imp 11285 89
imp 11286 89
imp 11281 11287
imp 11288 89
imp 11289 89
imp 3252 11290
imp 11291 89
imp 11292 89
imp 977 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
= 680 2033
imp 11302 89
all 11303
imp 11304 89
+ 2038 112
= 17 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11305 11311
imp 11312 89
imp 11313 89
imp 2030 11314
imp 11315 89
imp 11316 89
imp 977 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
= 8007 11090
= 4070 1368
imp 11327 89
all 11328
imp 11329 89
= 8006 0
imp 11330 11331
= 5320 1534
imp 11333 89
all 11334
imp 11335 89
+ 1728 112
= 11337 1691
= 577 3910
imp 11339 89
all 11340
imp 11341 89
+ 3915 127
= 17 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11342 11348
imp 11349 89
imp 11350 89
imp 3908 11351
imp 11352 89
imp 11353 89
imp 977 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
+ 812 798
* 59 11363
= 11364 17
imp 11365 89
imp 1463 11366
imp 11367 89
imp 11368 89
imp 11362 11369
imp 11370 89
imp 11371 89
imp 4114 11372
imp 11373 89
imp 11374 89
imp 11338 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11336 11389
imp 11390 89
imp 11332 11391
imp 11392 89
imp 11326 11393
imp 11325 11394
imp 6436 11395
imp 11301 11396
imp 11274 11397
all 11398
+ 1368 808
= 11400 1534
= 680 2099
imp 11402 89
all 11403
imp 11404 89
+ 2104 112
= 17 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11405 11411
imp 11412 89
imp 11413 89
imp 2096 11414
imp 11415 89
imp 11416 89
imp 977 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
= 4243 1534
imp 11426 89
all 11427
imp 11428 89
= 10996 0
imp 11429 11430
= 6195 1921
imp 11432 89
all 11433
imp 11434 89
+ 1691 112
= 11436 3245
= 577 4089
imp 11438 89
all 11439
imp 11440 89
+ 4094 127
= 17 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11441 11447
imp 11448 89
imp 11449 89
imp 4087 11450
imp 11451 89
imp 11452 89
imp 977 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
+ 819 812
* 59 11462
= 11463 17
imp 11464 89
imp 1463 11465
imp 11466 89
imp 11467 89
imp 11461 11468
imp 11469 89
imp 11470 89
imp 4287 11471
imp 11472 89
imp 11473 89
imp 11437 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11435 11488
imp 11489 89
imp 11431 11490
imp 11491 89
imp 10998 11492
imp 11425 11493
imp 6523 11494
imp 3481 11495
imp 11401 11496
all 11497
all 11498
+ 3253 1
= 11500 1921
imp 11501 89
all 11502
imp 11503 89
= 5502 0
imp 11504 11505
= 10036 1728
imp 11507 89
all 11508
imp 11509 89
+ 3245 112
= 11511 3446
= 169 10428
imp 11513 89
all 11514
imp 11515 89
imp 11516 1001
all 11517
all 11518
* 4010 5
s 11520
= 797 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 379
= 17 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
imp 11534 89
imp 11519 11535
imp 11536 89
imp 11537 89
imp 977 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
= 577 4262
imp 11547 89
all 11548
imp 11549 89
+ 4267 127
= 17 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11550 11556
imp 11557 89
imp 11558 89
imp 4260 11559
imp 11560 89
imp 11561 89
imp 977 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
+ 1727 819
* 59 11571
= 11572 17
imp 11573 89
imp 1463 11574
imp 11575 89
imp 11576 89
imp 11570 11577
imp 11578 89
imp 11579 89
imp 11546 11580
imp 11581 89
imp 11582 89
imp 11512 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
imp 11596 89
imp 11510 11597
imp 11598 89
imp 11506 11599
imp 11600 89
imp 11029 11601
imp 1463 11602
imp 8609 11603
imp 3751 11604
imp 8643 11605
all 11606
all 11607
all 11608
+ 3454 1
= 11610 1728
imp 11611 89
all 11612
imp 11613 89
imp 11614 1673
= 10187 1691
imp 11616 89
all 11617
imp 11618 89
+ 3446 112
= 11620 3639
= 169 10530
imp 11622 89
all 11623
imp 11624 89
imp 11625 1001
all 11626
all 11627
* 4186 5
s 11629
= 797 11630
imp 11631 89
all 11632
imp 11633 89
* 1 11630
+ 11635 379
= 17 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 11634 11641
imp 11642 89
imp 11643 89
imp 11628 11644
imp 11645 89
imp 11646 89
imp 977 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
= 577 11521
imp 11656 89
all 11657
imp 11658 89
+ 11526 127
= 17 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
imp 11659 11665
imp 11666 89
imp 11667 89
imp 11519 11668
imp 11669 89
imp 11670 89
imp 977 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
imp 11679 1761
imp 11680 89
imp 11681 89
imp 11655 11682
imp 11683 89
imp 11684 89
imp 11621 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11619 11699
imp 11700 89
imp 11615 11701
imp 11702 89
imp 1465 11703
imp 1463 11704
imp 11237 11705
imp 3935 11706
imp 11213 11707
all 11708
all 11709
all 11710
all 11711
= 1359 1691
+ 3648 1
= 11714 527
imp 11715 89
all 11716
imp 11717 89
imp 11718 1673
= 1675 3245
imp 11720 89
all 11721
imp 11722 89
= 1680 3824
s 5131
= 169 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 1001
all 11730
all 11731
s 10428
* 11733 5
s 11734
= 797 11735
imp 11736 89
all 11737
imp 11738 89
* 1 11735
+ 11740 379
= 17 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11739 11746
imp 11747 89
imp 11748 89
imp 11732 11749
imp 11750 89
imp 11751 89
imp 977 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 1764
imp 11761 89
imp 11762 89
imp 11724 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11723 11777
imp 11778 89
imp 11719 11779
imp 11780 89
imp 1465 11781
imp 1463 11782
imp 1429 11783
imp 4114 11784
imp 11713 11785
all 11786
all 11787
all 11788
all 11789
all 11790
spec 1796 1241 2722
spec 11791 893 11792
spec 11712 1599 11793
spec 11609 578 11794
spec 11499 11061 11795
spec 11399 1437 11796
spec 11272 11058 11797
= 11146 1
+ 893 379
s 11800
+ 1241 527
s 11802
= 11803 193
refl 11801
law 11805
subst 11804 11800 534 2722 11806
+ 379 527
+ 51 11808
+ 51 11809
= 1 11803
= 11803 1
+ 11809 51
+ 527 534
+ 51 11814
+ 11815 51
= 11816 1
+ 11808 51
+ 51 11818
+ 11814 51
+ 51 11820
= 11821 231
= 11820 1
+ 379 5512
+ 527 231
+ 51 1675
= 11825 11826
+ 534 8
+ 5 5453
= 11828 11829
all 11830
spec 34 379 2722
spec 11831 51 11832
spec 11827 527 11833
+ 379 5514
+ 527 5519
= 11836 1675
refl 11835
law 11838
subst 11837 5514 5512 5518 11839
+ 11814 1
+ 527 5453
= 11841 11842
+ 534 5
+ 11844 1
= 11845 11828
all 11846
spec 23 379 2722
spec 11847 527 11848
spec 11843 51 11849
subst 11823 11835 11824 11840 11850
subst 11823 11824 11809 11834 11851
refl 11819
law 11853
subst 11822 11818 11809 11852 11854
+ 11815 1
+ 51 11841
= 11856 11857
spec 5880 11808 5881
spec 11858 51 11859
subst 11817 11819 11810 11855 11860
s 11809
= 1 11816
+ 11809 0
s 11864
+ 11815 0
s 11866
= 11867 193
add0 11809
law 11869
refl 11865
law 11871
subst 11868 11864 11809 11870 11872
addS 11809 0
law 11874
subst 11817 11865 11862 11873 11875
refl 11813
law 11877
subst 11863 11813 11862 11876 11878
= 11802 1
+ 5512 379
+ 5543 527
= 11882 1
+ 51 8006
+ 51 10996
= 11885 231
spec 5516 379 5517
refl 11884
law 11888
subst 11886 8006 11808 11887 11889
spec 5875 379 5882
subst 11883 11884 11809 11890 11891
+ 1 527
= 11802 11893
refl 11800
law 11895
subst 11894 893 5512 5538 11896
subst 11880 11881 11809 11892 11897
subst 11804 11800 11809 11898 11806
subst 11812 11862 11813 11879 11899
subst 11812 11813 11810 11861 11900
subst 11811 11801 11810 11901 11806
+ 51 379
+ 5512 11903
+ 5543 5512
= 11905 1
+ 527 11903
+ 51 11907
+ 534 5512
+ 51 11909
= 11910 231
= 11909 1
+ 534 231
= 11913 5874
+ 705 8
+ 5 5463
= 11915 11916
all 11917
spec 34 527 2722
spec 11918 51 11919
spec 11914 379 11920
subst 11912 11884 11809 11890 11921
refl 11908
law 11923
subst 11911 11907 11809 11922 11924
spec 5875 11903 5882
subst 11906 11908 11810 11925 11926
+ 5512 578
+ 5543 893
= 11929 5873
= 893 1
+ 379 51
= 1675 11893
spec 15 379 2722
spec 11933 51 11934
= 1 5514
= 5514 1
+ 379 0
s 11938
= 5523 193
add0 379
law 11941
refl 11939
law 11943
subst 11940 11938 379 11942 11944
addS 379 0
law 11946
subst 11937 11939 578 11945 11947
refl 11932
law 11949
subst 11936 11932 578 11948 11950
subst 11931 11932 11903 11935 11951
refl 11928
law 11953
subst 11930 578 11903 11952 11954
+ 1 893
= 11146 11956
refl 11144
law 11958
subst 11957 893 5512 5538 11959
subst 11799 11928 11904 11955 11960
subst 11799 11904 11810 11927 11961
subst 11799 11810 11801 11902 11962
subst 11799 11801 1241 11807 11963
mp 11145 11798 11964
= 680 1923
imp 11966 89
all 11967
imp 11968 89
+ 1928 112
= 17 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 11969 11975
imp 11976 89
imp 11977 89
imp 1920 11978
imp 11979 89
imp 11980 89
imp 977 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
* 1921 112
s 11990
+ 11991 1
= 11992 2099
imp 11993 89
all 11994
imp 11995 89
+ 2104 11990
= 17 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11996 12002
imp 12003 89
imp 12004 89
imp 2096 12005
imp 12006 89
imp 12007 89
imp 977 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 11989 12016
spec 1137 534 2722
spec 12017 17 12018
mp 2201 12019 2722
mp 11143 11965 12020
* 1534 112
s 12022
+ 12023 1
= 12024 2033
imp 12025 89
all 12026
imp 12027 89
+ 2038 12022
= 17 12029
imp 12030 89
all 12031
imp 12032 89
imp 12033 89
imp 12028 12034
imp 12035 89
imp 12036 89
imp 2030 12037
imp 12038 89
imp 12039 89
imp 977 12040
imp 12041 89
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 9672 12048
spec 1137 527 2722
spec 12049 5 12050
mp 2225 12051 2722
mp 11116 12021 12052
* 1368 112
s 12054
+ 12055 1
= 12056 2328
imp 12057 89
all 12058
imp 12059 89
+ 2333 12054
= 17 12061
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
imp 12060 12066
imp 12067 89
imp 12068 89
imp 2325 12069
imp 12070 89
imp 12071 89
imp 977 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 10179 12080
spec 1137 379 2722
spec 12081 1 12082
mp 9622 12083 2722
mp 11089 12053 12084
* 11061 1437
* 12086 2125
= 12087 1
* 5 11058
* 12089 127
* 893 12090
* 1437 1
* 12092 112
* 578 12093
+ 12091 12094
* 17 1437
* 12096 379
* 1241 12097
* 11061 5
* 12099 127
* 893 12100
+ 12098 12101
= 12102 1
* 893 17
* 578 17
+ 12104 12105
* 1241 112
* 893 112
+ 12107 12108
* 193 112
= 12109 12110
= 1 705
= 1 11802
subst 12113 11800 534 2722 11896
refl 534
law 12115
subst 12112 534 11800 12114 12116
= 12109 1
+ 9743 9767
+ 17 12119
+ 17 12120
* 11801 17
* 11803 112
= 1 12123
= 12123 1
* 11810 17
+ 51 11815
* 12127 112
= 12128 1
* 51 17
* 11809 17
+ 12130 12131
* 51 112
* 11815 112
+ 12133 12134
= 12135 1
+ 17 12131
+ 112 12134
= 12138 113
= 12134 1
* 11808 17
+ 12130 12141
* 11814 112
+ 12133 12143
= 12144 1
+ 17 12141
+ 112 12143
= 12147 113
= 12143 1
+ 9753 9780
+ 9755 10789
= 12151 1
+ 9743 9780
* 112 527
+ 12154 10789
+ 12154 1
= 12155 12156
refl 12153
law 12158
subst 12157 9780 9767 10794 12159
+ 1 10789
= 12151 12161
refl 12150
law 12163
subst 12162 9753 9743 9761 12164
subst 12152 12153 12119 12160 12165
* 11814 1
+ 9731 5912
= 12167 12168
* 11844 1
+ 5912 59
= 12170 12171
all 12172
spec 80 379 2722
spec 12173 527 12174
spec 12169 17 12175
subst 12149 12150 12119 12166 12176
refl 12146
law 12178
subst 12148 12141 12119 12177 12179
+ 1 12143
= 12144 12181
spec 56 17 2722
refl 12142
law 12184
subst 12182 12130 17 12183 12185
subst 12145 12146 12120 12180 12186
* 11815 1
+ 55 12167
= 12188 12189
spec 5918 11808 5919
spec 12190 17 12191
subst 12140 12142 12120 12187 12192
refl 12137
law 12194
subst 12139 12131 12120 12193 12195
+ 1 12134
= 12135 12197
refl 12132
law 12199
subst 12198 12130 17 12183 12200
subst 12136 12137 12121 12196 12201
* 12127 1
+ 55 12188
= 12203 12204
spec 5918 11809 5919
spec 12205 17 12206
subst 12129 12132 12121 12202 12207
= 12123 9782
refl 12122
law 12210
subst 12209 11801 11810 11901 12211
subst 12125 12126 12121 12208 12212
subst 12124 12122 12121 12213 12211
+ 17 9767
+ 17 9743
+ 12215 12216
* 112 534
+ 112 12218
+ 112 12154
+ 12219 12220
= 12221 1
+ 9767 12216
+ 17 12223
+ 12218 12220
+ 112 12225
= 12226 113
= 12225 1
+ 9767 9743
+ 17 12229
+ 12218 12154
+ 112 12231
= 12232 113
+ 12218 1
+ 1 12218
= 12234 12235
spec 15 9767 2722
spec 12236 9743 12237
refl 12230
law 12239
subst 12233 12229 12119 12238 12240
+ 12218 113
+ 112 12234
= 12242 12243
* 127 705
+ 12245 8
+ 12245 1
+ 5 12247
= 12246 12248
all 12249
spec 34 9767 2722
spec 12250 17 12251
spec 12244 9743 12252
subst 12228 12230 12120 12241 12253
refl 12224
law 12255
subst 12227 12223 12120 12254 12256
+ 12219 1
= 12258 12243
+ 127 5
+ 12260 1
+ 127 8
= 12261 12262
all 12263
spec 23 17 2722
spec 12264 9767 12265
spec 12259 12216 12266
subst 12222 12224 12121 12257 12267
+ 12215 12105
+ 12219 12108
= 12270 12258
= 12108 1
* 11903 17
* 5512 112
= 12274 1
+ 12130 9753
+ 12133 9755
= 12277 1
+ 17 9753
+ 112 9755
= 12280 113
refl 12279
law 12282
subst 12281 9753 9743 9761 12283
+ 1 9755
= 12277 12285
refl 12276
law 12287
subst 12286 12130 17 12183 12288
subst 12278 12279 12216 12284 12289
* 5512 1
+ 55 9731
= 12291 12292
spec 5918 379 5919
spec 12293 17 12294
subst 12275 12276 12216 12290 12295
= 12108 9782
refl 12105
law 12298
subst 12297 578 11903 11952 12299
subst 12272 12273 12216 12296 12300
refl 12269
law 12302
subst 12271 12105 12216 12301 12303
+ 1 12108
= 12109 12305
= 12107 1
* 5512 17
* 5543 112
= 12309 1
+ 12130 9780
+ 12133 10789
= 12312 1
+ 17 9780
+ 112 10789
= 12315 113
refl 12314
law 12317
subst 12316 9780 9767 10794 12318
= 12312 12161
refl 12311
law 12321
subst 12320 12130 17 12183 12322
subst 12313 12314 12215 12319 12323
spec 5914 17 5920
subst 12310 12311 12215 12324 12325
= 12107 9782
refl 12104
law 12328
subst 12327 893 5512 5538 12329
subst 12307 12308 12215 12326 12330
refl 12106
law 12332
subst 12306 12104 12215 12331 12333
subst 12118 12269 12217 12304 12334
subst 12118 12217 12121 12268 12335
subst 12118 12121 12122 12214 12336
subst 12111 11800 534 12117 12337
* 1241 1
+ 12339 12101
= 12340 12109
= 1 12097
+ 527 578
= 12343 534
imp 8519 1673
imp 6915 9495
imp 12346 89
imp 12347 89
imp 8526 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 8524 12362
imp 12363 89
imp 12345 12364
imp 12365 89
+ 534 893
= 12367 705
* 70 379
= 12369 112
imp 11198 12370
imp 2201 12371
imp 9849 12372
imp 12368 12373
imp 9909 12374
+ 705 1241
= 12376 798
= 2542 127
imp 11325 12378
imp 6697 12379
imp 10028 12380
imp 12377 12381
imp 10002 12382
all 12383
+ 798 808
= 12385 812
imp 11425 3483
imp 1755 12387
imp 1718 12388
imp 12386 12389
imp 10129 12390
all 12391
all 12392
imp 1463 1757
imp 8550 12394
imp 6915 12395
imp 8526 12396
imp 10288 12397
all 12398
all 12399
all 12400
imp 10302 1673
imp 10369 1761
imp 12403 89
imp 12404 89
imp 10345 12405
imp 12406 89
imp 12407 89
imp 10311 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
all 12420
imp 12421 89
imp 10309 12422
imp 12423 89
imp 12402 12424
imp 12425 89
imp 9885 1889
imp 8717 12427
imp 9861 12428
imp 12426 12429
all 12430
all 12431
all 12432
all 12433
= 10408 527
imp 12435 89
all 12436
imp 12437 89
imp 12438 1673
= 1675 1719
imp 12440 89
all 12441
imp 12442 89
= 1680 3823
imp 10455 1764
imp 12445 89
imp 12446 89
imp 12444 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12443 12461
imp 12462 89
imp 12439 12463
imp 12464 89
= 1359 1690
imp 9954 1890
imp 12466 12467
imp 12465 12468
all 12469
all 12470
all 12471
all 12472
all 12473
spec 1899 534 2722
spec 12474 527 12475
spec 12434 127 12476
spec 12401 578 12477
spec 12393 17 12478
spec 12384 5 12479
spec 12375 11058 12480
mp 12366 12481 2722
= 12367 1
subst 12113 11800 11809 11898 11896
= 12367 5453
refl 12343
law 12486
subst 12485 578 11903 11952 12487
subst 12483 11907 11809 11922 12488
subst 12483 11809 11800 12484 12489
subst 12483 11800 534 2722 12490
mp 12344 12482 12491
mp 2201 12492 2722
mp 2225 12493 2722
mp 11089 12494 12084
refl 12090
law 12496
subst 12342 12090 17 12495 12497
* 893 1
+ 12107 12499
= 12500 12109
= 1 12100
= 11800 534
imp 8578 3439
imp 8609 3487
imp 12505 89
imp 12506 89
imp 6915 12507
imp 12508 89
imp 12509 89
imp 8585 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 8583 12524
imp 12525 89
imp 12504 12526
imp 12527 89
= 5320 808
imp 12529 89
all 12530
imp 12531 89
imp 12532 1673
= 5305 798
imp 12534 89
all 12535
imp 12536 89
= 11212 1727
imp 11237 1761
imp 12539 89
imp 12540 89
imp 8717 12541
imp 12542 89
imp 12543 89
imp 12538 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
all 12556
imp 12557 89
imp 12537 12558
imp 12559 89
imp 12533 12560
imp 12561 89
= 11802 705
* 11199 127
= 12564 112
imp 10179 12565
imp 11143 12566
imp 9849 12567
imp 12563 12568
imp 12562 12569
= 6195 1368
imp 12571 89
all 12572
imp 12573 89
imp 12574 3552
= 5320 812
imp 12576 89
all 12577
imp 12578 89
= 11337 1690
imp 11362 3600
imp 12581 89
imp 12582 89
imp 9954 12583
imp 12584 89
imp 12585 89
imp 12580 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12579 12600
imp 12601 89
imp 12575 12602
imp 12603 89
+ 808 534
= 12605 798
= 1983 127
imp 9672 12607
imp 6436 12608
imp 10028 12609
imp 12606 12610
imp 12604 12611
all 12612
= 10036 1534
imp 12614 89
all 12615
imp 12616 89
imp 12617 3631
= 6195 819
imp 12619 89
all 12620
imp 12621 89
= 11436 1719
imp 11461 3682
imp 12624 89
imp 12625 89
imp 10081 12626
imp 12627 89
imp 12628 89
imp 12623 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12622 12643
imp 12644 89
imp 12618 12645
imp 12646 89
+ 1368 705
= 12648 812
imp 11989 2543
imp 6523 12650
imp 1718 12651
imp 12649 12652
imp 12647 12653
all 12654
all 12655
= 10187 1921
imp 12657 89
all 12658
imp 12659 89
imp 12660 3816
= 10036 1727
imp 12662 89
all 12663
imp 12664 89
= 11511 1682
imp 11570 3866
imp 12667 89
imp 12668 89
imp 10234 12669
imp 12670 89
imp 12671 89
imp 12666 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
imp 12665 12686
imp 12687 89
imp 12661 12688
imp 12689 89
imp 1463 3483
imp 8609 12691
imp 6915 12692
imp 8585 12693
imp 12690 12694
all 12695
all 12696
all 12697
= 10298 1728
imp 12699 89
all 12700
imp 12701 89
imp 12702 1673
= 10187 1690
imp 12704 89
all 12705
imp 12706 89
= 11620 3638
imp 10345 11682
imp 12709 89
imp 12710 89
imp 12708 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
imp 12707 12725
imp 12726 89
imp 12703 12727
imp 12728 89
imp 11237 1889
imp 8717 12730
imp 12538 12731
imp 12729 12732
all 12733
all 12734
all 12735
all 12736
spec 12474 893 12475
spec 12737 112 12738
spec 12698 379 12739
spec 12656 17 12740
spec 12613 1437 12741
spec 12570 1 12742
mp 12528 12743 2722
mp 12503 12744 2722
mp 2201 12745 2722
mp 11116 12746 12052
mp 9622 12747 2722
refl 12093
law 12749
subst 12502 12093 17 12748 12750
subst 12501 17 12093 12751 12333
subst 12341 17 12090 12498 12752
subst 12103 12106 11061 12338 12753
* 5 112
* 1 12755
* 112 379
* 5 12757
* 1 12758
* 379 527
* 112 12760
* 5 12761
* 1 12762
* 5 12154
* 1 12764
* 5 127
* 1 12766
* 127 379
* 5 12768
* 1 12769
* 127 12760
* 5 12771
* 1 12772
* 127 527
* 5 12774
* 1 12775
+ 12773 12776
+ 12770 12777
+ 12767 12778
+ 12765 12779
+ 12763 12780
+ 12759 12781
+ 12756 12782
= 1 12102
+ 12763 12765
+ 12759 12785
+ 12756 12786
+ 12779 12787
* 17 12760
* 5 12789
* 379 5584
* 17 12791
* 5 12792
* 379 534
* 17 12794
* 5 12795
+ 12793 12796
+ 12790 12797
+ 9744 12798
* 17 127
* 5 12800
* 17 12774
* 5 12802
* 127 5584
* 17 12804
* 5 12805
* 127 534
* 17 12807
* 5 12808
+ 12806 12809
+ 12803 12810
+ 12801 12811
+ 12799 12812
= 12813 1
+ 12765 12778
+ 12763 12815
+ 12759 12816
+ 12756 12817
+ 12767 12818
+ 12809 12798
+ 12806 12820
+ 12803 12821
+ 12801 12822
+ 9744 12823
= 12824 1
+ 12767 12817
+ 12756 12826
+ 9744 12822
+ 12801 12828
+ 12801 1
= 12829 12830
= 12828 1
+ 12767 12816
+ 12759 12833
+ 9744 12821
+ 12803 12835
+ 12803 1
= 12836 12837
= 12835 1
+ 12767 12815
+ 12763 12840
+ 9744 12820
+ 12806 12842
+ 12806 1
= 12843 12844
+ 12809 1
+ 9744 12846
+ 9744 1
+ 12809 12848
= 12847 12849
* 17 12154
+ 12851 8
+ 12851 1
+ 5 12853
= 12852 12854
all 12855
spec 34 12767 2722
spec 12856 12765 12857
spec 12850 12778 12858
refl 12841
law 12860
subst 12845 12840 12780 12859 12861
+ 9744 12844
+ 12806 12848
= 12863 12864
spec 12856 12763 12857
spec 12865 12815 12866
subst 12839 12841 12781 12862 12867
refl 12834
law 12869
subst 12838 12833 12781 12868 12870
+ 9744 12837
+ 12803 12848
= 12872 12873
spec 12856 12759 12857
spec 12874 12816 12875
subst 12832 12834 12782 12871 12876
refl 12827
law 12878
subst 12831 12826 12782 12877 12879
+ 9744 12830
+ 12801 12848
= 12881 12882
spec 12856 12756 12857
spec 12883 12817 12884
subst 12825 12827 12783 12880 12885
+ 12778 12787
+ 12767 12887
+ 12798 12812
+ 9744 12889
= 12890 12848
= 12889 1
+ 12765 12777
+ 12763 12893
+ 12759 12894
+ 12756 12895
+ 12770 12896
+ 12809 12797
+ 12806 12898
+ 12803 12899
+ 12801 12900
+ 12790 12901
= 12902 1
+ 12770 12895
+ 12756 12904
+ 12790 12900
+ 12801 12906
= 12907 12830
= 12906 1
+ 12770 12894
+ 12759 12910
+ 12790 12899
+ 12803 12912
= 12913 12837
= 12912 1
+ 12770 12893
+ 12763 12916
+ 12790 12898
+ 12806 12918
= 12919 12844
+ 12790 12846
+ 12790 1
+ 12809 12922
= 12921 12923
* 112 5584
* 17 12925
+ 12926 8
+ 12926 1
+ 5 12928
= 12927 12929
all 12930
spec 34 12770 2722
spec 12931 12765 12932
spec 12924 12777 12933
refl 12917
law 12935
subst 12920 12916 12815 12934 12936
+ 12790 12844
+ 12806 12922
= 12938 12939
spec 12931 12763 12932
spec 12940 12893 12941
subst 12915 12917 12816 12937 12942
refl 12911
law 12944
subst 12914 12910 12816 12943 12945
+ 12790 12837
+ 12803 12922
= 12947 12948
spec 12931 12759 12932
spec 12949 12894 12950
subst 12909 12911 12817 12946 12951
refl 12905
law 12953
subst 12908 12904 12817 12952 12954
+ 12790 12830
+ 12801 12922
= 12956 12957
spec 12931 12756 12932
spec 12958 12895 12959
subst 12903 12905 12818 12955 12960
+ 12777 12787
+ 12770 12962
+ 12797 12812
+ 12790 12964
= 12965 12922
= 12964 1
+ 12765 12776
+ 12763 12968
+ 12759 12969
+ 12756 12970
+ 12773 12971
+ 12809 12796
+ 12806 12973
+ 12803 12974
+ 12801 12975
+ 12793 12976
= 12977 1
+ 12773 12970
+ 12756 12979
+ 12793 12975
+ 12801 12981
= 12982 12830
= 12981 1
+ 12773 12969
+ 12759 12985
+ 12793 12974
+ 12803 12987
= 12988 12837
= 12987 1
+ 12773 12968
+ 12763 12991
+ 12793 12973
+ 12806 12993
= 12994 12844
+ 12793 12846
+ 12793 1
+ 12809 12997
= 12996 12998
* 527 5599
* 112 13000
* 17 13001
+ 13002 8
+ 13002 1
+ 5 13004
= 13003 13005
all 13006
spec 34 12773 2722
spec 13007 12765 13008
spec 12999 12776 13009
refl 12992
law 13011
subst 12995 12991 12893 13010 13012
+ 12793 12844
+ 12806 12997
= 13014 13015
spec 13007 12763 13008
spec 13016 12968 13017
subst 12990 12992 12894 13013 13018
refl 12986
law 13020
subst 12989 12985 12894 13019 13021
+ 12793 12837
+ 12803 12997
= 13023 13024
spec 13007 12759 13008
spec 13025 12969 13026
subst 12984 12986 12895 13022 13027
refl 12980
law 13029
subst 12983 12979 12895 13028 13030
+ 12793 12830
+ 12801 12997
= 13032 13033
spec 13007 12756 13008
spec 13034 12970 13035
subst 12978 12980 12896 13031 13036
+ 12776 12787
+ 12773 13038
+ 12796 12812
+ 12793 13040
= 13041 12997
= 13040 1
+ 12776 12786
+ 12756 13044
+ 12796 12811
+ 12801 13046
= 13047 12830
= 13046 1
+ 12776 12785
+ 12759 13050
+ 12796 12810
+ 12803 13052
= 13053 12837
= 13052 1
+ 12776 12765
+ 12763 13056
+ 12796 12809
+ 12806 13058
= 13059 12844
+ 12796 1
+ 1 12796
= 13061 13062
spec 15 12776 2722
spec 13063 12765 13064
refl 13057
law 13066
subst 13060 13056 12968 13065 13067
+ 12796 12844
+ 12806 13061
= 13069 13070
* 112 5585
* 17 13072
+ 13073 8
+ 13073 1
+ 5 13075
= 13074 13076
all 13077
spec 34 12776 2722
spec 13078 12763 13079
spec 13071 12765 13080
subst 13055 13057 12969 13068 13081
refl 13051
law 13083
subst 13054 13050 12969 13082 13084
+ 12796 12837
+ 12803 13061
= 13086 13087
spec 13078 12759 13079
spec 13088 12785 13089
subst 13049 13051 12970 13085 13090
refl 13045
law 13092
subst 13048 13044 12970 13091 13093
+ 12796 12830
+ 12801 13061
= 13095 13096
spec 13078 12756 13079
spec 13097 12786 13098
subst 13043 13045 12971 13094 13099
refl 13039
law 13101
subst 13042 13038 12971 13100 13102
+ 12797 1
+ 12793 13061
= 13104 13105
+ 13002 5
+ 13107 1
= 13108 13003
all 13109
spec 23 12773 2722
spec 13110 12776 13111
spec 13106 12787 13112
subst 12967 13039 12972 13103 13113
subst 12967 12972 12896 13037 13114
refl 12963
law 13116
subst 12966 12962 12896 13115 13117
+ 12798 1
+ 12790 13104
= 13119 13120
+ 12926 5
+ 13122 1
= 13123 12927
all 13124
spec 23 12770 2722
spec 13125 12777 13126
spec 13121 12787 13127
subst 12892 12963 12897 13118 13128
subst 12892 12897 12818 12961 13129
refl 12888
law 13131
subst 12891 12887 12818 13130 13132
+ 12799 1
+ 9744 13119
= 13134 13135
+ 12851 5
+ 13137 1
= 13138 12852
all 13139
spec 23 12767 2722
spec 13140 12778 13141
spec 13136 12787 13142
subst 12814 12888 12819 13133 13143
subst 12814 12819 12783 12886 13144
+ 12779 12094
+ 12799 12101
= 13147 13134
= 12101 1
+ 12756 12765
* 11903 13150
+ 12801 12809
* 5512 13152
= 13153 1
+ 12759 12763
+ 13150 13155
+ 12803 12806
+ 13152 13157
= 13158 1
+ 12765 13155
+ 12756 13160
+ 12809 13157
+ 12801 13162
= 13163 12830
= 13162 1
+ 12765 12763
+ 12759 13166
+ 12809 12806
+ 12803 13168
= 13169 12837
+ 1 12809
= 12846 13171
spec 15 12765 2722
spec 13172 12763 13173
refl 13167
law 13175
subst 13170 13166 12785 13174 13176
+ 12809 12837
+ 12803 12846
= 13178 13179
* 379 705
* 112 13181
* 17 13182
+ 13183 8
+ 13183 1
+ 5 13185
= 13184 13186
all 13187
spec 34 12765 2722
spec 13188 12759 13189
spec 13180 12763 13190
subst 13165 13167 12786 13177 13191
refl 13161
law 13193
subst 13164 13160 12786 13192 13194
+ 13152 1
+ 12801 12846
= 13196 13197
* 17 12757
+ 13199 5
+ 13200 1
+ 13199 8
= 13201 13202
all 13203
spec 23 12756 2722
spec 13204 12765 13205
spec 13198 13155 13206
subst 13159 13161 12787 13195 13207
* 51 13150
* 379 13150
+ 13209 13210
* 51 13152
* 527 13152
+ 13212 13213
= 13214 1
+ 13150 13210
+ 13152 13213
= 13217 13196
= 13213 1
* 379 12756
* 379 12765
+ 13220 13221
* 527 12801
* 527 12809
+ 13223 13224
= 13225 1
+ 12759 13221
+ 12803 13224
= 13228 12837
= 13224 1
* 379 12764
* 1 13231
* 527 12808
* 5 13233
= 13234 59
= 13233 1
* 379 12154
* 5 13237
* 527 12807
* 17 13239
= 13240 70
= 13239 1
* 12757 527
* 12774 1
* 127 9731
= 13244 13245
* 9778 1
* 379 59
= 13247 13248
all 13249
spec 86 112 2722
spec 13250 379 13251
spec 13246 527 13252
* 379 112
* 13254 527
* 847 534
= 13256 10778
spec 9759 112 9760
refl 13255
law 13259
subst 13257 13254 12757 13258 13260
= 1 13256
* 847 1
* 127 1
* 527 13264
= 13263 13265
spec 9796 112 9797
spec 13266 527 13267
subst 13262 13255 13237 13268 13260
subst 13242 13255 13243 13261 13269
subst 13242 13243 12761 13253 13270
refl 13238
law 13272
subst 13241 13237 12761 13271 13273
* 9765 12154
spec 9770 12154 9776
* 9778 12154
* 9780 12807
* 1 12807
= 13278 13279
refl 13277
law 13281
subst 13280 9778 9765 9784 13282
= 1 13278
spec 9791 12154 9798
subst 13284 13277 13231 13285 13282
subst 13236 13277 13275 13283 13286
subst 13236 13275 13238 13276 13287
subst 13236 13238 12762 13274 13288
refl 13232
law 13290
subst 13235 13231 12762 13289 13291
* 1 379
* 13293 12764
* 10798 1
* 5 9731
= 13295 13296
spec 86 1 2722
spec 85 379 13298
spec 13297 12764 13299
* 379 1
* 13301 12764
* 10806 12808
* 1 12808
= 13303 13304
spec 9759 1 9760
refl 13302
law 13307
subst 13305 13301 13293 13306 13308
= 1 13303
* 10806 1
* 527 59
= 13311 13312
spec 9796 1 9797
spec 13313 12764 13314
subst 13310 13302 13221 13315 13308
subst 13230 13302 13294 13309 13316
subst 13230 13294 13232 13300 13317
subst 13230 13232 12763 13292 13318
refl 13227
law 13320
subst 13229 13221 12763 13319 13321
+ 1 13224
= 13225 13323
= 13223 1
* 379 12755
* 1 13326
* 527 12800
* 5 13328
= 13329 59
= 13328 1
* 5 13254
* 17 847
= 13333 70
refl 13332
law 13335
subst 13334 13254 12757 13258 13336
* 9765 112
spec 9770 112 9776
* 9778 112
* 9780 127
* 1 127
= 13341 13342
refl 13340
law 13344
subst 13343 9778 9765 9784 13345
= 1 13341
spec 9791 112 9798
subst 13347 13340 13326 13348 13345
subst 13331 13340 13338 13346 13349
subst 13331 13338 13332 13339 13350
subst 13331 13332 12758 13337 13351
refl 13327
law 13353
subst 13330 13326 12758 13352 13354
* 13293 12755
spec 13297 12755 13299
* 13301 12755
* 10806 12800
* 1 12800
= 13359 13360
refl 13358
law 13362
subst 13361 13301 13293 13306 13363
= 1 13359
spec 13313 12755 13314
subst 13365 13358 13220 13366 13363
subst 13325 13358 13356 13364 13367
subst 13325 13356 13327 13357 13368
subst 13325 13327 12759 13355 13369
refl 13222
law 13371
subst 13324 13220 12759 13370 13372
subst 13226 13227 13155 13322 13373
* 527 12830
+ 13223 9731
= 13375 13376
* 534 8
+ 9792 5912
= 13378 13379
all 13380
spec 74 379 2722
spec 13381 12756 13382
spec 13377 12765 13383
subst 13219 13222 13155 13374 13384
refl 13216
law 13386
subst 13218 13210 13155 13385 13387
+ 1 13213
= 13214 13389
= 13212 1
* 51 12756
* 51 12765
+ 13392 13393
* 51 12801
* 51 12809
+ 13395 13396
= 13397 1
+ 12756 13393
+ 12801 13396
= 13400 12830
spec 56 12765 2722
refl 13399
law 13403
subst 13401 13393 12765 13402 13404
+ 1 13396
= 13397 13406
spec 56 12756 2722
refl 13394
law 13409
subst 13407 13392 12756 13408 13410
subst 13398 13399 13150 13405 13411
* 51 12830
+ 13395 55
= 13413 13414
spec 5572 12756 5573
spec 13415 12765 13416
subst 13391 13394 13150 13412 13417
refl 13211
law 13419
subst 13390 13209 13150 13418 13420
subst 13215 13216 13156 13388 13421
spec 12293 13150 12294
subst 13154 13211 13156 13422 13423
subst 13154 13156 12787 13208 13424
* 11903 12093
* 5512 12100
= 13427 12291
= 12100 1
* 1 10798
+ 64 13430
* 13431 112
* 5 10800
+ 9748 13433
* 13434 127
= 13435 1
* 64 112
* 13430 112
+ 13437 13438
* 9748 127
* 13433 127
+ 13440 13441
= 13442 1
+ 12756 13438
+ 12801 13441
= 13445 12830
= 13441 1
* 10798 112
* 1 13448
* 10800 127
* 5 13450
= 13451 59
= 13450 1
* 5 9755
* 534 127
* 17 13455
= 13456 70
spec 10792 112 10793
refl 13454
law 13459
subst 13457 9755 12154 13458 13460
spec 10803 112 10804
subst 13453 13454 12764 13461 13462
refl 13449
law 13464
subst 13452 13448 12764 13463 13465
* 13433 1
* 5 10801
= 13467 13468
spec 85 10798 13298
spec 13469 112 13470
subst 13447 13449 12765 13466 13471
refl 13444
law 13473
subst 13446 13438 12765 13472 13474
+ 1 13441
= 13442 13476
* 9748 1
* 5 70
= 13478 13479
spec 85 5 13298
spec 13480 112 13481
refl 13439
law 13483
subst 13477 13437 12756 13482 13484
subst 13443 13444 13150 13475 13485
* 13434 1
+ 13478 13467
= 13487 13488
+ 9750 5
* 13490 1
+ 9814 59
= 13491 13492
all 13493
spec 80 64 2722
spec 13494 13430 13495
spec 13489 112 13496
subst 13436 13439 13150 13486 13497
= 12100 13342
= 12099 1
+ 5 10798
* 13501 1
+ 17 10800
* 13503 5
= 13504 1
+ 59 13295
* 10800 5
+ 69 13507
= 13508 1
+ 64 13295
+ 9748 13507
+ 9748 1
= 13511 13512
= 13507 1
* 5 9758
* 5 534
* 17 13516
= 13517 1
* 64 527
spec 13480 527 13481
* 69 534
= 13521 10778
* 1 17
= 70 13523
spec 66 5 2722
spec 13524 1 13525
refl 2542
law 13527
subst 13522 59 64 13526 13528
= 1 13521
spec 9774 1 9775
spec 84 527 13531
subst 13530 2542 13515 13532 13528
subst 13518 2542 13519 13529 13533
subst 13518 13519 13430 13520 13534
* 17 9792
= 13536 70
spec 10792 1 10793
refl 13296
law 13539
subst 13537 9731 9758 13538 13540
spec 10803 1 10804
subst 13514 13296 13515 13541 13542
subst 13514 13515 13430 13535 13543
refl 13510
law 13545
subst 13513 13295 13430 13544 13546
+ 1 13507
= 13508 13548
refl 13506
law 13550
subst 13549 59 64 13526 13551
subst 13509 13510 13431 13547 13552
* 13503 1
+ 70 10801
= 13554 13555
* 135 1
+ 253 59
= 13557 13558
all 13559
spec 80 5 2722
spec 13560 10798 13561
spec 13556 1 13562
subst 13505 13506 13431 13553 13563
= 12099 64
= 11061 1
* 5512 5
* 5543 17
= 13568 1
+ 963 10806
+ 12130 10808
= 13571 1
+ 5 10806
+ 17 10808
= 13574 25
refl 13573
law 13576
subst 13575 10806 10798 10811 13577
+ 1 10808
= 13571 13579
spec 56 5 2722
refl 13570
law 13582
subst 13580 963 5 13581 13583
subst 13572 13573 13501 13578 13584
spec 5914 5 5920
subst 13569 13570 13501 13585 13586
= 11061 13523
refl 1437
law 13589
subst 13588 893 5512 5538 13590
subst 13566 13567 13501 13587 13591
refl 12092
law 13593
subst 13565 1437 13501 13592 13594
subst 13500 13502 13431 13564 13595
subst 13499 12092 13431 13596 12750
subst 13429 13432 13150 13498 13597
refl 13426
law 13599
subst 13428 12093 13150 13598 13600
* 1 12100
= 12101 13602
refl 12094
law 13604
subst 13603 578 11903 11952 13605
subst 13149 13426 13151 13601 13606
subst 13149 13151 12787 13425 13607
refl 13146
law 13609
subst 13148 12094 12787 13608 13610
+ 1 12101
= 12102 13612
= 12098 1
+ 12767 12770
* 5512 13615
+ 9744 12790
* 5543 13617
= 13618 1
+ 13615 12777
+ 13617 1
+ 9744 12922
= 13621 13622
spec 13140 12770 13141
spec 13623 12777 13624
* 51 13615
* 527 13615
+ 13626 13627
* 51 13617
* 534 13617
+ 13629 13630
= 13631 1
+ 13615 13627
+ 13617 13630
= 13634 13621
= 13630 1
+ 12776 12773
spec 13063 12773 13064
* 527 12767
* 527 12770
+ 13639 13640
* 534 9744
* 534 12790
+ 13642 13643
= 13644 1
+ 12776 13640
+ 12796 13643
= 13647 13061
= 13643 1
* 527 12769
* 1 13650
* 534 12789
* 5 13652
= 13653 59
= 13652 1
* 527 12768
* 5 13656
* 534 12760
* 17 13658
= 13659 70
= 13658 1
* 527 379
* 127 13662
* 379 5705
= 13664 13301
spec 10792 379 10793
refl 13663
law 13667
subst 13665 13662 12760 13666 13668
* 12774 379
* 12794 1
* 379 5912
= 13671 13672
all 13313
spec 86 127 2722
spec 13674 527 13675
spec 13673 379 13676
* 847 379
* 846 527
= 13679 9758
spec 10792 127 10793
refl 13678
law 13682
subst 13680 847 12774 13681 13683
= 1 13679
* 846 1
* 534 13301
= 13686 13687
spec 10823 127 10824
spec 13688 379 13689
subst 13685 13678 13656 13690 13683
subst 13661 13678 13670 13684 13691
subst 13661 13670 13663 13677 13692
subst 13661 13663 12771 13669 13693
refl 13657
law 13695
subst 13660 13656 12771 13694 13696
* 10798 12768
spec 10803 12768 10804
* 10806 12768
* 10808 12760
* 1 12760
= 13701 13702
refl 13700
law 13704
subst 13703 10806 10798 10811 13705
= 1 13701
spec 10818 12768 10825
subst 13707 13700 13650 13708 13705
subst 13655 13700 13698 13706 13709
subst 13655 13698 13657 13699 13710
subst 13655 13657 12772 13697 13711
refl 13651
law 13713
subst 13654 13650 12772 13712 13714
* 9758 12769
* 13516 1
* 5 5912
= 13717 13718
spec 85 527 13298
spec 13719 12769 13720
* 9731 12769
* 9792 12789
* 1 12789
= 13723 13724
refl 13722
law 13726
subst 13725 9731 9758 13538 13727
= 1 13723
spec 10823 1 10824
spec 9795 12769 13730
subst 13729 13722 13640 13731 13727
subst 13649 13722 13716 13728 13732
subst 13649 13716 13651 13721 13733
subst 13649 13651 12773 13715 13734
refl 13646
law 13736
subst 13648 13640 12773 13735 13737
+ 1 13643
= 13644 13739
= 13642 1
* 527 12766
* 1 13742
* 534 9743
* 5 13744
= 13745 59
= 13744 1
* 5 847
* 17 846
= 13749 70
refl 13748
law 13751
subst 13750 847 12774 13681 13752
* 10798 127
spec 10803 127 10804
* 10806 127
* 10808 379
= 13757 13293
refl 13756
law 13759
subst 13758 10806 10798 10811 13760
= 1 13757
spec 10818 127 10825
subst 13762 13756 13742 13763 13760
subst 13747 13756 13754 13761 13764
subst 13747 13754 13748 13755 13765
subst 13747 13748 12775 13753 13766
refl 13743
law 13768
subst 13746 13742 12775 13767 13769
* 9758 12766
spec 13719 12766 13720
* 9731 12766
* 9792 9743
* 1 9743
= 13774 13775
refl 13773
law 13777
subst 13776 9731 9758 13538 13778
= 1 13774
spec 9795 12766 13730
subst 13780 13773 13639 13781 13778
subst 13741 13773 13771 13779 13782
subst 13741 13771 13743 13772 13783
subst 13741 13743 12776 13770 13784
refl 13641
law 13786
subst 13740 13639 12776 13785 13787
subst 13645 13646 13637 13738 13788
* 534 12848
+ 13642 5912
= 13790 13791
* 705 8
+ 10819 5713
= 13793 13794
all 13795
spec 74 527 2722
spec 13796 12767 13797
spec 13792 12770 13798
subst 13636 13641 13637 13789 13799
subst 13636 13637 12777 13638 13800
refl 13633
law 13802
subst 13635 13627 12777 13801 13803
+ 1 13630
= 13631 13805
= 13629 1
* 51 12767
* 51 12770
+ 13808 13809
* 51 9744
* 51 12790
+ 13811 13812
= 13813 1
+ 12767 13809
+ 9744 13812
= 13816 12848
spec 56 12770 2722
refl 13815
law 13819
subst 13817 13809 12770 13818 13820
+ 1 13812
= 13813 13822
spec 56 12767 2722
refl 13810
law 13825
subst 13823 13808 12767 13824 13826
subst 13814 13815 13615 13821 13827
* 51 12848
+ 13811 55
= 13829 13830
spec 5572 12767 5573
spec 13831 12770 13832
subst 13807 13810 13615 13828 13833
refl 13628
law 13835
subst 13806 13626 13615 13834 13836
subst 13632 13633 13620 13804 13837
spec 5914 13615 5920
subst 13619 13628 13620 13838 13839
subst 13619 13620 12779 13625 13840
* 5512 12090
* 5543 12097
= 13843 5911
= 12097 1
* 1 9765
+ 64 13846
* 13847 127
+ 9748 10774
* 13849 379
= 13850 1
* 64 127
* 13846 127
+ 13852 13853
* 10774 379
+ 9813 13855
= 13856 1
+ 12767 13853
+ 9744 13855
= 13859 12848
= 13855 1
* 9765 127
* 1 13862
* 9767 379
* 5 13864
= 13865 59
= 13864 1
* 379 127
* 5 13868
* 17 13662
= 13870 70
spec 9759 127 9760
refl 13869
law 13873
subst 13871 13868 12768 13872 13874
spec 9770 127 9776
subst 13867 13869 12769 13875 13876
refl 13863
law 13878
subst 13866 13862 12769 13877 13879
* 10774 1
* 5 9768
= 13881 13882
spec 85 9765 13298
spec 13883 127 13884
subst 13861 13863 12770 13880 13885
refl 13858
law 13887
subst 13860 13853 12770 13886 13888
+ 1 13855
= 13856 13890
spec 13480 127 13481
refl 13854
law 13893
subst 13891 13852 12767 13892 13894
subst 13857 13858 13615 13889 13895
* 13849 1
+ 13478 13881
= 13897 13898
spec 13494 13846 13495
spec 13899 127 13900
subst 13851 13854 13615 13896 13901
= 12097 13293
= 12096 1
+ 1 13293
* 5 13905
* 17 13501
= 13907 1
* 5 13293
+ 59 13909
* 17 10798
+ 69 13911
= 13912 1
+ 64 13909
+ 9748 13911
= 13915 13512
= 13911 1
* 64 379
spec 13480 379 13481
= 9735 9758
refl 1983
law 13921
subst 13920 59 64 13526 13922
= 1 9735
spec 84 379 13531
subst 13924 1983 13909 13925 13922
subst 13917 1983 13918 13923 13926
subst 13917 13918 13846 13919 13927
refl 13914
law 13929
subst 13916 13909 13846 13928 13930
+ 1 13911
= 13912 13932
refl 13910
law 13934
subst 13933 59 64 13526 13935
subst 13913 13914 13847 13931 13936
* 112 8
+ 148 253
= 13938 13939
all 13940
spec 74 5 2722
spec 13941 1 13942
spec 72 13293 13943
subst 13908 13910 13847 13937 13944
= 12096 70
= 1437 1
* 11903 1
= 13567 1
+ 55 13301
= 13570 1
+ 1 13301
= 13573 8
refl 13952
law 13954
subst 13953 13301 13293 13306 13955
+ 1 10806
= 13570 13957
spec 56 1 2722
refl 13950
law 13960
subst 13958 55 1 13959 13961
subst 13951 13952 13905 13956 13962
spec 12293 1 12294
subst 13949 13950 13905 13963 13964
= 1437 64
refl 11058
law 13967
subst 13966 578 11903 11952 13968
subst 13947 13948 13905 13965 13969
refl 12089
law 13971
subst 13946 11058 13905 13970 13972
subst 13904 13906 13847 13945 13973
subst 13903 12089 13847 13974 12497
subst 13845 13848 13615 13902 13975
refl 13842
law 13977
subst 13844 12090 13615 13976 13978
* 1 12097
= 12098 13980
refl 12091
law 13982
subst 13981 893 5512 5538 13983
subst 13614 13842 13616 13979 13984
subst 13614 13616 12779 13841 13985
refl 12095
law 13987
subst 13613 12091 12779 13986 13988
subst 12103 13146 12788 13611 13989
subst 12103 12788 12783 13145 13990
subst 12784 12095 12783 13991 13988
* 5 12760
* 1 13993
+ 13994 13430
+ 13846 13995
+ 64 13996
+ 112 127
* 13997 13998
* 17 5584
* 5 14000
+ 14001 13433
+ 10774 14002
+ 9748 14003
+ 127 379
* 14004 14005
= 14006 1
+ 12756 12767
+ 14008 12817
+ 12801 9744
+ 14010 12822
= 14011 1
+ 14010 1
= 14013 12882
spec 13204 12767 13205
spec 14014 12817 14015
subst 14012 12827 12783 12880 14016
* 64 13998
* 13996 13998
+ 14018 14019
* 9748 14005
* 14003 14005
+ 14021 14022
= 14023 1
+ 14008 14019
+ 14010 14022
= 14026 14013
= 14022 1
+ 12759 12770
+ 14029 12894
+ 12803 12790
+ 14031 12899
= 14032 1
+ 14031 1
= 14034 12948
* 112 12794
* 17 14036
+ 14037 5
+ 14038 1
+ 14037 8
= 14039 14040
all 14041
spec 23 12759 2722
spec 14042 12770 14043
spec 14035 12894 14044
subst 14033 12911 12817 12946 14045
* 13846 13998
* 13995 13998
+ 14047 14048
* 10774 14005
* 14002 14005
+ 14050 14051
= 14052 1
+ 14029 14048
+ 14031 14051
= 14055 14034
= 14051 1
+ 12763 12773
+ 14058 12968
+ 12806 12793
+ 14060 12973
= 14061 1
+ 14060 1
= 14063 13015
* 379 5599
* 112 14065
* 17 14066
+ 14067 5
+ 14068 1
+ 14067 8
= 14069 14070
all 14071
spec 23 12763 2722
spec 14072 12773 14073
spec 14064 12968 14074
subst 14062 12992 12894 13013 14075
* 13994 13998
* 13430 13998
+ 14077 14078
* 14001 14005
* 13433 14005
+ 14080 14081
= 14082 1
+ 14058 14078
+ 14060 14081
= 14085 14063
= 14081 1
* 13430 127
+ 13438 14088
* 13433 379
+ 13441 14090
= 14091 1
+ 12765 14088
+ 12809 14090
= 14094 12846
= 14090 1
* 1 13754
* 10800 379
* 5 14098
= 14099 59
= 14098 1
subst 14101 13748 12775 13753 13755
refl 14097
law 14103
subst 14100 13754 12775 14102 14104
spec 13469 127 13470
subst 14096 14097 12776 14105 14106
refl 14093
law 14108
subst 14095 14088 12776 14107 14109
+ 1 14090
= 14091 14111
refl 14089
law 14113
subst 14112 13438 12765 13472 14114
subst 14092 14093 12968 14110 14115
* 13433 128
+ 13441 13467
= 14117 14118
* 112 705
* 17 14120
* 14121 8
* 14121 5
* 14121 1
+ 14123 14124
= 14122 14125
all 14126
spec 74 13430 2722
spec 14127 112 14128
spec 14119 127 14129
subst 14087 14089 12968 14116 14130
refl 14084
law 14132
subst 14086 14078 12968 14131 14133
+ 1 14081
= 14082 14135
= 14080 1
* 13994 112
* 13994 127
+ 14138 14139
* 14001 127
* 14001 379
+ 14141 14142
= 14143 1
+ 12763 14139
+ 12806 14142
= 14146 12844
= 14142 1
* 13993 127
* 1 14149
* 14000 379
* 5 14151
= 14152 59
= 14151 1
* 12760 127
* 5 14155
* 5584 379
* 17 14157
= 14158 70
= 14157 1
* 379 12774
* 527 12794
= 14162 1
* 12768 527
* 12760 1
* 379 9731
= 14165 14166
spec 13674 379 13675
spec 14167 527 14168
* 13868 527
* 13662 534
= 14171 10778
refl 14170
law 14173
subst 14172 13868 12768 13872 14174
= 1 14171
* 13662 1
* 527 13301
= 14177 14178
spec 9796 127 9797
spec 14179 527 14180
subst 14176 14170 14161 14181 14174
subst 14163 14170 14164 14175 14182
subst 14163 14164 12771 14169 14183
* 379 847
* 527 846
= 14186 9731
refl 14185
law 14188
subst 14187 847 12774 13681 14189
* 5584 1
* 527 5912
= 14191 14192
spec 9796 527 9797
spec 14193 127 14194
subst 14160 14185 14161 14190 14195
subst 14160 14161 12771 14184 14196
refl 14156
law 14198
subst 14159 14155 12771 14197 14199
* 14000 1
* 17 14191
= 14201 14202
spec 9774 12760 9775
spec 14203 127 14204
subst 14154 14156 12772 14200 14205
refl 14150
law 14207
subst 14153 14149 12772 14206 14208
* 14001 1
* 5 14201
= 14210 14211
spec 85 13993 13298
spec 14212 127 14213
subst 14148 14150 12773 14209 14214
refl 14145
law 14216
subst 14147 14139 12773 14215 14217
+ 1 14142
= 14143 14219
= 14141 1
* 13993 112
* 1 14222
* 14000 127
* 5 14224
= 14225 59
= 14224 1
* 12760 112
* 5 14228
* 5584 127
* 17 14230
= 14231 70
= 14230 1
* 379 9755
* 527 13455
= 14235 9731
refl 14234
law 14237
subst 14236 9755 12154 13458 14238
spec 14193 112 14194
subst 14233 14234 13237 14239 14240
subst 14233 13237 12761 13271 14241
refl 14229
law 14243
subst 14232 14228 12761 14242 14244
spec 14203 112 14204
subst 14227 14229 12762 14245 14246
refl 14223
law 14248
subst 14226 14222 12762 14247 14249
spec 14212 112 14213
subst 14221 14223 12763 14250 14251
refl 14140
law 14253
subst 14220 14138 12763 14252 14254
subst 14144 14145 14058 14218 14255
* 14001 128
+ 14141 14210
= 14257 14258
* 112 5599
* 17 14260
* 14261 8
* 14261 5
* 14261 1
+ 14263 14264
= 14262 14265
all 14266
spec 74 13994 2722
spec 14267 112 14268
spec 14259 127 14269
subst 14137 14140 14058 14256 14270
refl 14079
law 14272
subst 14136 14077 14058 14271 14273
subst 14083 14084 14059 14134 14274
* 14002 1
+ 14210 13467
= 14276 14277
+ 14261 5
* 14279 1
+ 14264 59
= 14280 14281
all 14282
spec 80 13994 2722
spec 14283 13430 14284
spec 14278 13998 14285
subst 14057 14079 14059 14275 14286
subst 14057 14059 12894 14076 14287
refl 14054
law 14289
subst 14056 14048 12894 14288 14290
+ 1 14051
= 14052 14292
= 14050 1
* 13846 112
+ 14295 13853
* 10774 127
+ 14297 13855
= 14298 1
+ 12759 13853
+ 12803 13855
= 14301 12837
refl 14300
law 14303
subst 14302 13853 12770 13886 14304
= 14298 13890
= 14297 1
* 1 13338
* 9767 127
* 5 14309
= 14310 59
= 14309 1
subst 14312 13332 12758 13337 13339
refl 14308
law 14314
subst 14311 13338 12758 14313 14315
spec 13883 112 13884
subst 14307 14308 12759 14316 14317
refl 14296
law 14319
subst 14306 14295 12759 14318 14320
subst 14299 14300 14029 14305 14321
* 10774 128
+ 14297 13881
= 14323 14324
* 17 12218
* 14326 8
* 14326 5
* 14326 1
+ 14328 14329
= 14327 14330
all 14331
spec 74 13846 2722
spec 14332 112 14333
spec 14325 127 14334
subst 14294 14296 14029 14322 14335
refl 14049
law 14337
subst 14293 14047 14029 14336 14338
subst 14053 14054 14030 14291 14339
* 14003 1
+ 13881 14276
= 14341 14342
+ 14326 5
* 14344 1
+ 14329 59
= 14345 14346
all 14347
spec 80 13846 2722
spec 14348 13995 14349
spec 14343 13998 14350
subst 14028 14049 14030 14340 14351
subst 14028 14030 12817 14046 14352
refl 14025
law 14354
subst 14027 14019 12817 14353 14355
+ 1 14022
= 14023 14357
= 14021 1
+ 13437 13852
+ 13440 9813
= 14361 1
+ 12756 13852
+ 12801 9813
= 14364 12830
refl 14363
law 14366
subst 14365 13852 12767 13892 14367
+ 1 9813
= 14361 14369
refl 14360
law 14371
subst 14370 13437 12756 13482 14372
subst 14362 14363 14008 14368 14373
* 9748 128
+ 13440 13478
= 14375 14376
* 9750 8
* 9750 5
+ 14379 9814
= 14378 14380
all 14381
spec 74 64 2722
spec 14382 112 14383
spec 14377 127 14384
subst 14359 14360 14008 14374 14385
refl 14020
law 14387
subst 14358 14018 14008 14386 14388
subst 14024 14025 14009 14356 14389
* 14004 1
+ 13478 14341
= 14391 14392
spec 13494 13996 13495
spec 14393 13998 14394
subst 14007 14020 14009 14390 14395
subst 14007 14009 12783 14017 14396
* 13997 1599
* 14004 2125
= 14399 14391
+ 1 379
= 6643 14401
spec 15 127 2722
spec 14402 112 14403
refl 14398
law 14405
subst 14400 1599 13998 14404 14406
* 1 2125
= 12087 14408
= 12086 1
* 13501 13905
* 13503 13501
= 14412 1
+ 13847 13995
+ 13849 1
+ 10774 1
+ 9748 14416
= 14415 14417
+ 13490 1
+ 9750 8
= 14419 14420
all 14421
spec 23 64 2722
spec 14422 13846 14423
spec 14418 13995 14424
* 10798 13905
+ 13906 14426
* 10800 13501
+ 13907 14428
= 14429 1
+ 13847 14426
+ 13849 14428
= 14432 14415
= 14428 1
+ 13430 13994
+ 13433 1
+ 1 13433
= 14436 14437
spec 15 13430 2722
spec 14438 13994 14439
* 10798 13293
+ 13295 14441
* 10800 10798
+ 13507 14443
= 14444 1
+ 13430 14441
+ 13433 14443
= 14447 14436
= 14443 1
* 5 13702
* 5 5584
* 17 14451
= 14452 1
* 64 12760
spec 13480 12760 13481
* 59 12760
* 69 5584
* 1 5584
= 14457 14458
refl 14456
law 14460
subst 14459 59 64 13526 14461
= 1 14457
spec 84 12760 13531
subst 14463 14456 14450 14464 14461
subst 14453 14456 14454 14462 14465
subst 14453 14454 13994 14455 14466
* 527 13293
* 5 14468
* 534 10798
* 17 14470
= 14471 70
= 14470 1
* 1 13662
* 5 5705
= 14475 59
refl 14474
law 14477
subst 14476 13662 12760 13666 14478
* 9758 379
spec 13719 379 13720
* 9731 379
* 9792 527
= 14483 9758
refl 14482
law 14485
subst 14484 9731 9758 13538 14486
= 1 14483
spec 9795 379 13730
subst 14488 14482 14468 14489 14486
subst 14473 14482 14480 14487 14490
subst 14473 14480 14474 14481 14491
subst 14473 14474 13702 14479 14492
refl 14469
law 14494
subst 14472 14468 13702 14493 14495
spec 10803 13293 10804
subst 14449 14469 14450 14496 14497
subst 14449 14450 13994 14467 14498
refl 14446
law 14500
subst 14448 14441 13994 14499 14501
+ 1 14443
= 14444 14503
refl 14442
law 14505
subst 14504 13295 13430 13544 14506
subst 14445 14446 14435 14502 14507
* 10800 8
+ 13507 10801
= 14509 14510
* 14120 8
* 14120 5
* 14120 1
+ 14513 14514
= 14512 14515
all 14516
spec 74 10798 2722
spec 14517 1 14518
spec 14511 13293 14519
subst 14434 14442 14435 14508 14520
subst 14434 14435 13995 14440 14521
refl 14431
law 14523
subst 14433 14426 13995 14522 14524
+ 1 14428
= 14429 14526
refl 14427
law 14528
subst 14527 13906 13847 13945 14529
subst 14430 14431 14414 14525 14530
spec 13556 13905 13562
subst 14413 14427 14414 14531 14532
subst 14413 14414 13997 14425 14533
* 13501 11058
* 13503 1437
= 14536 13554
refl 14535
law 14538
subst 14537 11058 13905 13970 14539
* 1 1437
= 12086 14541
refl 11059
law 14543
subst 14542 1437 13501 13592 14544
subst 14410 14535 14411 14540 14545
subst 14410 14411 13997 14534 14546
refl 11060
law 14548
subst 14409 11059 13997 14547 14549
subst 12088 14398 13999 14407 14550
subst 12088 13999 12783 14397 14551
subst 12088 12783 12095 13992 14552
subst 12088 12095 11061 12754 14553
mp 11062 12085 14554
mp 11057 2722 14555
intro 14556
gen 14557
mp 9624 9625 14558
intro 14559
dne 14560
mp 11026 2722 14561
intro 14562
gen 14563
mp 9624 9625 14564
intro 14565
dne 14566
mp 10992 2722 14567
intro 14568
gen 14569
mp 9624 9625 14570
intro 14571
dne 14572
intro 14573
intro 14574
intro 14575
gen 14576
gen 14577
gen 14578
gen 14579
gen 14580
mp 2163 10967 14581
intro 14582
mp 1782 2722 2722
intro 14584
intro 14585
mp 1784 2722 14586
intro 14587
dne 14588
spec 1677 112 2722
mp 1360 14590 2722
intro 14591
mp 1679 14589 14592
= 9740 112
= 9741 127
* 127 112
* 14596 534
= 14597 379
* 13868 705
= 14599 527
* 13662 798
= 14601 1
= 1 534
= 5320 1693
imp 14604 89
all 14605
imp 14606 89
+ 1698 798
= 17 14608
imp 14609 89
all 14610
imp 14611 89
imp 14612 89
imp 14607 14613
imp 14614 89
imp 14615 89
imp 1689 14616
imp 14617 89
imp 14618 89
imp 977 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
= 6195 6890
imp 14628 89
all 14629
imp 14630 89
+ 6895 812
= 17 14632
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 14631 14637
imp 14638 89
imp 14639 89
imp 6888 14640
imp 14641 89
imp 14642 89
imp 977 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
= 680 6890
imp 14652 89
all 14653
imp 14654 89
+ 6895 112
= 17 14656
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 14655 14661
imp 14662 89
imp 14663 89
imp 6888 14664
imp 14665 89
imp 14666 89
imp 977 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
= 534 1
imp 14675 14676
imp 14651 14677
= 680 8692
imp 14679 89
all 14680
imp 14681 89
+ 8697 112
= 17 14683
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
imp 14682 14688
imp 14689 89
imp 14690 89
imp 8690 14691
imp 14692 89
imp 14693 89
imp 977 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 104
imp 9978 14703
all 14704
spec 1239 812 2722
spec 14705 527 14706
spec 14678 17 14707
mp 14627 14708 2722
mp 1718 14709 2722
refl 527
law 14711
subst 14603 527 17 14710 14712
* 13293 798
= 14714 112
= 5305 1730
imp 14716 89
all 14717
imp 14718 89
+ 1735 705
= 17 14720
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
imp 14719 14725
imp 14726 89
imp 14727 89
imp 1726 14728
imp 14729 89
imp 14730 89
imp 977 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
= 680 1693
imp 14740 89
all 14741
imp 14742 89
+ 1698 112
= 17 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14743 14749
imp 14750 89
imp 14751 89
imp 1689 14752
imp 14753 89
imp 14754 89
imp 977 14755
imp 14756 89
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
= 527 1
imp 14763 14764
imp 14627 14765
imp 14675 104
imp 9885 14767
all 14768
spec 1239 798 2722
spec 14769 379 14770
spec 14766 5 14771
mp 14739 14772 2722
mp 1755 14773 2722
subst 3432 379 5 14774 4355
* 70 798
= 14776 112
= 1 379
= 1668 1957
imp 14779 89
all 14780
imp 14781 89
+ 1962 534
= 17 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14782 14788
imp 14789 89
imp 14790 89
imp 1955 14791
imp 14792 89
imp 14793 89
imp 977 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
= 5305 1923
imp 14803 89
all 14804
imp 14805 89
+ 1928 705
= 17 14807
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 14806 14812
imp 14813 89
imp 14814 89
imp 1920 14815
imp 14816 89
imp 14817 89
imp 977 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 11989 3417
imp 14826 14827
= 680 1730
imp 14829 89
all 14830
imp 14831 89
+ 1735 112
= 17 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
imp 14832 14838
imp 14839 89
imp 14840 89
imp 1726 14841
imp 14842 89
imp 14843 89
imp 977 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14852 104
imp 1755 14853
all 14854
spec 1239 534 2722
spec 14855 127 14856
spec 14828 1 14857
mp 14802 14858 2722
imp 526 1001
all 14860
all 14861
* 298 5
s 14863
= 577 14864
imp 14865 89
all 14866
imp 14867 89
* 1 14864
+ 14869 127
= 17 14870
imp 14871 89
all 14872
imp 14873 89
imp 14874 89
imp 14868 14875
imp 14876 89
imp 14877 89
imp 14862 14878
imp 14879 89
imp 14880 89
imp 977 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
+ 798 534
= 1680 14890
= 4357 5700
= 127 705
imp 14892 14893
= 14401 13
= 379 5
imp 14895 14896
all 14897
spec 46 112 2722
spec 14898 534 14899
spec 14894 798 14900
+ 812 127
= 14902 1
+ 812 705
= 1 14904
refl 14890
law 14906
subst 14905 14890 812 2722 14907
subst 14903 812 14890 14908 2722
mp 14891 14901 14909
subst 14889 112 534 14910 2722
mp 9672 14859 14911
refl 127
law 14913
subst 14778 127 1 14912 14914
subst 14777 1 127 14915 2722
subst 14715 5 379 14775 14916
subst 14602 17 527 14713 14917
intro 14918
mp 1757 2722 2722
intro 14920
intro 14921
mp 1759 2722 14922
intro 14923
dne 14924
mp 1757 14919 14925
intro 14926
mp 1463 2722 2722
intro 14928
intro 14929
mp 1759 2722 14930
intro 14931
dne 14932
mp 1463 14927 14933
intro 14934
mp 1760 2722 2722
intro 14936
intro 14937
mp 1762 2722 14938
intro 14939
dne 14940
mp 1760 14935 14941
intro 14942
mp 1755 2722 2722
intro 14944
intro 14945
mp 1762 2722 14946
intro 14947
dne 14948
mp 1755 14943 14949
intro 14950
mp 1763 2722 2722
intro 14952
intro 14953
mp 1765 2722 14954
intro 14955
dne 14956
mp 1763 14951 14957
intro 14958
mp 1718 2722 2722
intro 14960
intro 14961
mp 1765 2722 14962
intro 14963
dne 14964
mp 1718 14959 14965
intro 14966
mp 1766 2722 2722
intro 14968
intro 14969
mp 1768 2722 14970
intro 14971
dne 14972
mp 1766 14967 14973
intro 14974
mp 1681 2722 2722
intro 14976
intro 14977
mp 1768 2722 14978
intro 14979
dne 14980
mp 1681 14975 14981
intro 14982
mp 1769 14983 2722
mp 14600 2722 14984
intro 14985
gen 14986
mp 1771 2722 14987
intro 14988
dne 14989
mp 14598 2722 14990
intro 14991
gen 14992
mp 1774 2722 14993
intro 14994
dne 14995
mp 14595 2722 14996
intro 14997
gen 14998
mp 1777 2722 14999
intro 15000
dne 15001
mp 14594 2722 15002
intro 15003
gen 15004
mp 1780 14593 15005
intro 15006
dne 15007
intro 15008
intro 15009
intro 15010
intro 15011
intro 15012
gen 15013
gen 15014
gen 15015
gen 15016
gen 15017
gen 15018
gen 15019
mp 1900 14583 15020
intro 15021
imp 204 89
spec 574 1 2722
spec 573 5 15024
mp 15023 15025 2722
mp 186 2722 15026
intro 15027
dne 15028
intro 15029
gen 15030
gen 15031
mp 1888 15022 15032
intro 15033
* 55 51
= 15035 1
+ 0 5
= 15037 5
+ 0 17
= 15039 17
= 15035 5
imp 7526 1802
imp 1395 1862
imp 15043 89
imp 15044 89
imp 7528 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
all 15057
imp 15058 89
imp 2844 15059
imp 15060 89
imp 15042 15061
imp 15062 89
imp 15041 15063
imp 1200 15064
imp 1042 15065
imp 1235 15066
imp 15040 15067
= 1804 112
= 577 0
imp 15070 89
all 15071
imp 15072 89
imp 15073 1802
= 2 127
imp 15075 89
all 15076
imp 15077 89
= 1804 534
imp 2201 1862
imp 15080 89
imp 15081 89
imp 15079 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15078 15096
imp 15097 89
imp 15074 15098
imp 15099 89
imp 1855 15100
imp 1463 15101
imp 1853 15102
imp 9351 15103
imp 15069 15104
all 15105
+ 0 127
= 15107 127
= 797 0
imp 15109 89
all 15110
imp 15111 89
imp 15112 1802
= 2 379
imp 15114 89
all 15115
imp 15116 89
= 1804 705
imp 1948 1862
imp 15119 89
imp 15120 89
imp 15118 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15117 15135
imp 15136 89
imp 15113 15137
imp 15138 89
imp 1855 15139
imp 9701 15140
imp 1853 15141
imp 1829 15142
imp 15108 15143
all 15144
all 15145
= 5970 0
imp 15147 89
all 15148
imp 15149 89
imp 15150 1802
= 2 527
imp 15152 89
all 15153
imp 15154 89
= 1804 798
imp 6673 1862
imp 15157 89
imp 15158 89
imp 15156 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15155 15173
imp 15174 89
imp 15151 15175
imp 15176 89
imp 1855 15177
imp 1463 15178
imp 1853 15179
imp 1533 15180
imp 7467 15181
all 15182
all 15183
all 15184
= 1668 0
imp 15186 89
all 15187
imp 15188 89
imp 15189 1673
= 2 534
imp 15191 89
all 15192
imp 15193 89
= 1804 812
imp 1853 1761
imp 15196 89
imp 15197 89
imp 1718 15198
imp 15199 89
imp 15200 89
imp 15195 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15194 15215
imp 15216 89
imp 15190 15217
imp 15218 89
imp 1465 15219
imp 1463 15220
imp 1853 15221
imp 1395 15222
imp 7528 15223
all 15224
all 15225
all 15226
all 15227
spec 9566 0 9567
spec 15228 51 15229
spec 15185 5 15230
spec 15146 1 15231
spec 15106 51 15232
spec 15068 1 15233
spec 3 5 2722
mp 15038 15234 15235
mp 1097 15236 2722
mp 1042 15237 2722
mp 1097 15238 2722
* 963 51
= 15240 1
= 15240 52
refl 15035
law 15243
subst 15242 55 1 13959 15244
subst 15241 52 1 9583 15245
mp 15036 15239 15246
mp 7488 2722 15247
intro 15248
gen 15249
mp 1140 9284 15250
intro 15251
dne 15252
gen 15253
mp 1884 15034 15254
intro 15255
spec 181 527 2722
= 5453 5
imp 15258 89
all 15259
imp 15260 89
imp 15261 5317
imp 8519 15262
spec 5331 379 5332
spec 15263 527 15264
mp 1672 15265 2722
mp 1679 15266 14592
mp 9486 15257 15267
intro 15268
dne 15269
intro 15270
mp 1674 2722 15271
+ 705 527
= 15273 798
imp 10179 3484
imp 15275 89
imp 15276 89
imp 6697 15277
imp 15278 89
imp 15279 89
imp 6673 15280
imp 15281 89
imp 15282 89
imp 15274 15283
imp 15284 89
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
all 15292
imp 15293 89
spec 1779 112 2722
+ 534 379
= 15296 705
= 1668 1923
imp 15298 89
all 15299
imp 15300 89
+ 1928 534
= 17 15302
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 15301 15307
imp 15308 89
imp 15309 89
imp 1920 15310
imp 15311 89
imp 15312 89
imp 977 15313
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
imp 15318 89
all 15319
imp 15320 89
imp 12378 89
imp 9622 15322
imp 15323 89
imp 15324 89
imp 1982 15325
imp 15326 89
imp 15327 89
imp 15321 15328
imp 15329 89
imp 15330 89
imp 15297 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 15336 89
all 15337
imp 15338 89
spec 15292 17 2722
= 6755 534
= 5970 1957
imp 15342 89
all 15343
imp 15344 89
+ 1962 527
= 17 15346
imp 15347 89
all 15348
imp 15349 89
imp 15350 89
imp 15345 15351
imp 15352 89
imp 15353 89
imp 1955 15354
imp 15355 89
imp 15356 89
imp 977 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 12370 89
imp 9701 15366
imp 15367 89
imp 15368 89
imp 1395 15369
imp 15370 89
imp 15371 89
imp 15365 15372
imp 15373 89
imp 15374 89
imp 15341 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
spec 15337 5 2722
spec 15378 1 2722
mp 1360 2722 2722
mp 1395 2722 2722
mp 1429 2722 2722
mp 1465 14928 2722
intro 15386
mp 1468 15385 15387
intro 15388
mp 1471 15384 15389
intro 15390
mp 1474 15383 15391
intro 15392
mp 1477 15382 15393
intro 15394
mp 15380 15381 15395
intro 15396
mp 15339 15340 15397
intro 15398
mp 15294 15295 15399
intro 15400
intro 15401
mp 1782 15272 15402
intro 15403
intro 15404
intro 15405
intro 15406
intro 15407
intro 15408
gen 15409
gen 15410
gen 15411
gen 15412
gen 15413
gen 15414
gen 15415
mp 1797 15256 15416
intro 15417
intro 7682
mp 1598 2722 15419
spec 181 5 2722
= 680 5
imp 15422 89
all 15423
imp 15424 89
imp 108 15425
imp 892 15426
imp 108 8357
imp 7766 15428
all 15429
spec 125 6 2722
spec 15430 1 15431
spec 15427 5 15432
mp 186 15433 2722
mp 204 15434 2722
mp 1507 15421 15435
intro 15436
dne 15437
intro 15438
mp 1661 15420 15439
intro 15440
intro 15441
gen 15442
gen 15443
mp 1667 15418 15444
intro 15445
= 680 298
imp 15447 89
all 15448
imp 15449 89
imp 15450 191
= 2317 527
imp 1395 2356
imp 15453 89
imp 15454 89
imp 15452 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
imp 8850 15469
imp 15470 89
imp 15451 15471
imp 15472 89
imp 15473 191
imp 15450 15474
imp 7793 191
imp 7766 15476
all 15477
spec 1497 5 2722
spec 15478 6 15479
spec 15475 1 15480
spec 92 6 2722
mp 1502 15481 15482
mp 1593 15483 2722
intro 15484
gen 15485
gen 15486
mp 1596 15446 15487
intro 15488
mp 1358 2722 2722
intro 15490
intro 15491
mp 1492 2722 15492
intro 15493
dne 15494
mp 892 15495 2722
intro 15496
intro 15497
gen 15498
gen 15499
gen 15500
mp 1498 15489 15501
intro 15502
* 985 578
+ 15504 51
s 15505
* 15506 534
s 15507
= 7 15508
imp 15509 89
all 15510
imp 15511 89
* 1 15508
+ 15513 5
= 705 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15512 15519
imp 15520 89
imp 15521 947
all 15522
imp 374 15523
imp 2741 15524
imp 1344 15525
all 15526
+ 3066 51
s 15528
* 15529 527
s 15530
= 7 15531
imp 15532 89
all 15533
imp 15534 89
* 1 15531
+ 15536 5
= 534 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15535 15542
imp 15543 89
imp 15544 947
all 15545
imp 508 15546
imp 374 15547
ind 1344
+ 2900 51
s 15550
* 15551 534
s 15552
= 7 15553
imp 15554 89
all 15555
imp 15556 89
* 1 15553
+ 15558 5
= 705 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15557 15564
imp 15565 89
imp 15566 947
= 231 379
imp 15568 89
all 15569
imp 15570 89
= 8 527
imp 15572 89
all 15573
imp 15574 89
* 17 893
+ 15576 17
s 15577
* 15578 705
s 15579
= 7 15580
imp 15581 89
all 15582
imp 15583 89
* 1 15580
+ 15585 5
= 798 15586
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15584 15591
imp 15592 89
imp 15593 947
all 15594
imp 884 15595
imp 15575 15596
= 797 812
imp 15598 89
all 15599
imp 15600 89
* 379 1368
+ 15602 127
s 15603
* 15604 819
s 15605
= 169 15606
imp 15607 89
all 15608
imp 15609 89
* 1 15606
+ 15611 17
= 1727 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15610 15617
imp 15618 89
+ 15602 112
s 15620
* 15621 819
s 15622
= 7 15623
imp 15624 89
all 15625
imp 15626 89
* 1 15623
+ 15628 5
= 1727 15629
imp 15630 89
all 15631
imp 15632 89
imp 15633 89
imp 15627 15634
imp 15635 89
* 705 379
+ 15637 13455
* 15638 17
+ 15639 5
s 15640
+ 15641 1
* 578 1368
+ 15643 127
s 15644
* 15645 819
s 15646
= 15642 15647
imp 15648 89
all 15649
imp 15650 89
* 1 15647
+ 15652 15640
= 1727 15653
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 15651 15658
imp 15659 89
imp 15636 15660
imp 15619 15661
imp 807 15662
imp 8682 15663
imp 15601 15664
all 15665
all 15666
all 15667
all 15668
all 15669
= 7 527
imp 15671 89
all 15672
imp 15673 89
* 6 578
+ 15675 0
s 15676
* 15677 534
s 15678
= 231 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 0
= 705 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
imp 15674 15692
all 15693
* 0 578
+ 15695 5
s 15696
* 15697 534
s 15698
= 231 15699
imp 15700 89
all 15701
imp 15702 89
* 1 15699
+ 15704 0
= 705 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15703 15710
imp 15711 89
imp 884 15712
imp 244 15713
all 15714
+ 752 0
s 15716
* 15717 527
s 15718
= 733 15719
imp 15720 89
all 15721
imp 15722 89
* 1 15719
+ 15724 51
= 534 15725
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15723 15730
imp 15731 89
+ 15695 0
s 15733
* 15734 534
s 15735
= 733 15736
imp 15737 89
all 15738
imp 15739 89
* 1 15736
+ 15741 51
= 705 15742
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
imp 15740 15747
imp 15748 89
* 0 893
+ 15750 5
s 15751
* 15752 705
s 15753
= 231 15754
imp 15755 89
all 15756
imp 15757 89
* 1 15754
+ 15759 0
= 798 15760
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 15758 15765
imp 15766 89
imp 15575 15767
imp 244 15768
all 15769
all 3119
= 797 819
imp 15772 89
all 15773
imp 15774 89
= 128 812
imp 15776 89
all 15777
imp 15778 89
* 379 1534
+ 15780 127
s 15781
* 15782 1727
s 15783
= 169 15784
imp 15785 89
all 15786
imp 15787 89
* 1 15784
+ 15789 17
= 1690 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15788 15795
imp 15796 89
+ 15780 112
s 15798
* 15799 1727
s 15800
= 7 15801
imp 15802 89
all 15803
imp 15804 89
* 1 15801
+ 15806 5
= 1690 15807
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
imp 15805 15812
imp 15813 89
* 798 379
+ 15815 847
* 15816 17
+ 15817 5
s 15818
+ 15819 1
* 578 1534
+ 15821 127
s 15822
* 15823 1727
s 15824
= 15820 15825
imp 15826 89
all 15827
imp 15828 89
* 1 15825
+ 15830 15818
= 1690 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15829 15836
imp 15837 89
imp 15814 15838
imp 15797 15839
imp 807 15840
imp 15779 15841
imp 15775 15842
all 15843
all 15844
all 15845
all 15846
all 15847
= 8 534
imp 15849 89
all 15850
imp 15851 89
* 17 1241
+ 15853 17
s 15854
* 15855 798
s 15856
= 7 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 5
= 812 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
imp 15870 947
all 15871
imp 15575 15872
imp 15852 15873
all 15874
imp 15848 15875
imp 15771 15876
imp 15770 15877
imp 15749 15878
+ 15750 0
s 15880
* 15881 705
s 15882
= 733 15883
imp 15884 89
all 15885
imp 15886 89
* 1 15883
+ 15888 51
= 798 15889
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 15887 15894
imp 15895 89
* 0 1241
+ 15897 5
s 15898
* 15899 798
s 15900
= 231 15901
imp 15902 89
all 15903
imp 15904 89
* 1 15901
+ 15906 0
= 812 15907
imp 15908 89
all 15909
imp 15910 89
imp 15911 89
imp 15905 15912
imp 15913 89
imp 15852 15914
imp 244 15915
all 15916
= 7 705
imp 15918 89
all 15919
imp 15920 89
* 6 1241
+ 15922 0
s 15923
* 15924 798
s 15925
= 231 15926
imp 15927 89
all 15928
imp 15929 89
* 1 15926
+ 15931 0
= 812 15932
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15930 15937
imp 15938 89
imp 15921 15939
all 15940
= 797 1727
imp 15942 89
all 15943
imp 15944 89
= 128 819
imp 15946 89
all 15947
imp 15948 89
* 379 1921
+ 15950 127
s 15951
* 15952 1690
s 15953
= 169 15954
imp 15955 89
all 15956
imp 15957 89
* 1 15954
+ 15959 17
= 1719 15960
imp 15961 89
all 15962
imp 15963 89
imp 15964 89
imp 15958 15965
imp 15966 89
+ 15950 112
s 15968
* 15969 1690
s 15970
= 7 15971
imp 15972 89
all 15973
imp 15974 89
* 1 15971
+ 15976 5
= 1719 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15975 15982
imp 15983 89
* 578 1921
+ 15985 127
s 15986
* 15987 1690
s 15988
= 852 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 850
= 1719 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
imp 15984 16002
imp 15967 16003
imp 807 16004
imp 15949 16005
imp 15945 16006
all 16007
all 16008
all 16009
all 16010
all 16011
= 8 705
imp 16013 89
all 16014
imp 16015 89
* 17 808
+ 16017 17
s 16018
* 16019 812
s 16020
= 7 16021
imp 16022 89
all 16023
imp 16024 89
* 1 16021
+ 16026 5
= 819 16027
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 16025 16032
imp 16033 89
imp 16034 947
all 16035
imp 15852 16036
imp 16016 16037
all 16038
imp 16012 16039
imp 15941 16040
imp 15917 16041
imp 15896 16042
all 16043
* 736 798
s 16045
= 733 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 51
= 812 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
* 754 812
s 16060
= 231 16061
imp 16062 89
all 16063
imp 16064 89
* 1 16061
+ 16066 0
= 819 16067
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 16065 16072
imp 16073 89
imp 378 16074
imp 244 16075
all 16076
= 7 798
imp 16078 89
all 16079
imp 16080 89
* 779 812
s 16082
= 231 16083
imp 16084 89
all 16085
imp 16086 89
* 1 16083
+ 16088 0
= 819 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16087 16094
imp 16095 89
imp 16081 16096
all 16097
= 797 1690
imp 16099 89
all 16100
imp 16101 89
* 811 1719
s 16103
= 169 16104
imp 16105 89
all 16106
imp 16107 89
* 1 16104
+ 16109 17
= 1682 16110
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 16108 16115
imp 16116 89
* 830 1719
s 16118
= 7 16119
imp 16120 89
all 16121
imp 16122 89
* 1 16119
+ 16124 5
= 1682 16125
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
imp 16123 16130
imp 16131 89
* 855 1719
s 16133
= 852 16134
imp 16135 89
all 16136
imp 16137 89
* 1 16134
+ 16139 850
= 1682 16140
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
imp 16138 16145
imp 16146 89
imp 16132 16147
imp 16117 16148
imp 807 16149
imp 806 16150
imp 16102 16151
all 16152
all 16153
all 16154
all 16155
all 16156
= 8 798
imp 16158 89
all 16159
imp 16160 89
* 931 819
s 16162
= 7 16163
imp 16164 89
all 16165
imp 16166 89
* 1 16163
+ 16168 5
= 1727 16169
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 16167 16174
imp 16175 89
imp 16176 947
all 16177
imp 378 16178
imp 16161 16179
all 16180
imp 16157 16181
imp 16098 16182
imp 16077 16183
imp 16059 16184
all 16185
all 16186
* 736 812
s 16188
= 733 16189
imp 16190 89
all 16191
imp 16192 89
* 1 16189
+ 16194 51
= 819 16195
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 16193 16200
imp 16201 89
* 754 819
s 16203
= 231 16204
imp 16205 89
all 16206
imp 16207 89
* 1 16204
+ 16209 0
= 1727 16210
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 16208 16215
imp 16216 89
imp 378 16217
imp 244 16218
all 16219
* 779 819
s 16221
= 231 16222
imp 16223 89
all 16224
imp 16225 89
* 1 16222
+ 16227 0
= 1727 16228
imp 16229 89
all 16230
imp 16231 89
imp 16232 89
imp 16226 16233
imp 16234 89
imp 776 16235
all 16236
* 811 1682
s 16238
= 169 16239
imp 16240 89
all 16241
imp 16242 89
* 1 16239
+ 16244 17
= 3638 16245
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
imp 16243 16250
imp 16251 89
* 830 1682
s 16253
= 7 16254
imp 16255 89
all 16256
imp 16257 89
* 1 16254
+ 16259 5
= 3638 16260
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 16258 16265
imp 16266 89
* 855 1682
s 16268
= 852 16269
imp 16270 89
all 16271
imp 16272 89
* 1 16269
+ 16274 850
= 3638 16275
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 16273 16280
imp 16281 89
imp 16267 16282
imp 16252 16283
imp 807 16284
imp 806 16285
imp 802 16286
all 16287
all 16288
all 16289
all 16290
all 16291
* 931 1727
s 16293
= 7 16294
imp 16295 89
all 16296
imp 16297 89
* 1 16294
+ 16299 5
= 1690 16300
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
imp 16298 16305
imp 16306 89
imp 16307 947
all 16308
imp 378 16309
imp 884 16310
all 16311
imp 16292 16312
imp 16237 16313
imp 16220 16314
imp 16202 16315
all 16316
all 16317
all 16318
= 1727 744
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
imp 742 16324
imp 16325 89
= 1690 762
imp 16327 89
all 16328
imp 16329 89
imp 16330 89
imp 760 16331
imp 16332 89
imp 378 16333
imp 244 16334
all 16335
= 1690 787
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 785 16341
imp 16342 89
imp 776 16343
all 16344
= 3823 821
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 818 16350
imp 16351 89
= 3823 838
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 836 16357
imp 16358 89
= 3823 863
imp 16360 89
all 16361
imp 16362 89
imp 16363 89
imp 861 16364
imp 16365 89
imp 16359 16366
imp 16352 16367
imp 807 16368
imp 806 16369
imp 802 16370
all 16371
all 16372
all 16373
all 16374
all 16375
= 1719 939
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
imp 937 16381
imp 16382 89
imp 16383 947
all 16384
imp 378 16385
imp 884 16386
all 16387
imp 16376 16388
imp 16345 16389
imp 16336 16390
imp 16326 16391
all 16392
all 16393
all 16394
all 16395
spec 961 527 2722
spec 16396 379 16397
spec 16319 127 16398
spec 16187 112 16399
spec 16044 17 16400
spec 15879 5 16401
mp 15732 16402 2722
mp 15715 16403 2722
mp 15694 16404 2722
mp 15670 16405 2722
spec 15597 51 16406
mp 15571 16407 2722
mp 374 16408 2722
spec 15567 1 16409
mp 15544 16410 2722
intro 16411
gen 16412
intro 16413
intro 16414
mp 15548 15549 16415
imp 1301 89
all 16417
* 168 798
s 16419
= 7 16420
imp 16421 89
all 16422
imp 16423 89
* 1 16420
+ 16425 5
= 812 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16424 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
+ 777 51
= 819 333
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 322 16442
imp 16443 89
imp 16444 89
all 16445
imp 16446 89
all 16447
spec 350 534 2722
spec 16448 527 16449
spec 16436 16437 16450
* 127 168
* 112 51
+ 16452 16453
* 16454 1
+ 16455 0
* 1 298
* 127 51
+ 16457 16458
* 16459 5
+ 16460 0
= 16461 51
subst 14778 127 0 2722 14914
+ 734 52
* 16464 5
+ 16465 0
= 16466 51
subst 5407 112 51 2722 8038
+ 734 5546
* 16469 1
+ 16470 0
= 16471 51
+ 3346 51
s 16473
* 16474 798
s 16475
= 7 16476
imp 16477 89
all 16478
imp 16479 89
* 1 16476
+ 16481 5
= 812 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16480 16487
imp 16488 89
imp 16489 947
= 680 534
imp 16491 89
all 16492
imp 16493 89
= 2583 534
imp 16495 89
all 16496
imp 16497 89
= 680 2582
imp 16499 89
all 16500
imp 16501 89
= 577 1108
imp 16503 89
all 16504
imp 16505 89
= 2378 5
imp 16507 89
all 16508
imp 16509 89
imp 16510 8357
imp 16506 16511
imp 108 8365
imp 7799 16513
all 16514
spec 125 168 2722
spec 16515 985 16516
spec 16512 527 16517
spec 102 168 2722
mp 16502 16518 16519
mp 16498 16520 2722
mp 16494 2722 16521
mp 3096 16522 2722
spec 16490 1 16523
mp 1301 16524 2722
subst 1302 1 51 16525 5343
* 16469 51
+ 16527 0
= 16528 1
+ 51 0
= 16528 7442
* 0 168
+ 16532 5546
* 16533 51
= 16527 1
= 16527 52
= 16469 1
+ 0 51
spec 3 51 2722
+ 0 5546
= 16540 2
refl 16540
law 16542
subst 16541 5546 51 5561 16543
+ 1 5546
= 16469 16545
= 734 1
+ 51 17
* 0 16548
spec 49 16548 2722
= 734 48
= 298 1
+ 17 51
+ 1 112
= 113 16554
spec 15 17 2722
spec 16555 51 16556
+ 112 51
= 1 16558
= 16558 1
s 9318
s 9326
= 16562 193
add0 17
law 16564
refl 16561
law 16566
subst 16563 9318 17 16565 16567
addS 17 0
law 16569
subst 16560 16561 168 16568 16570
refl 16553
law 16572
subst 16559 16553 168 16571 16573
subst 16552 16553 16548 16557 16574
refl 16532
law 16576
subst 16551 168 16548 16575 16577
subst 16547 16549 0 16550 16578
refl 16533
law 16580
subst 16546 16532 0 16579 16581
subst 16537 16540 16538 16544 16582
subst 16537 16538 51 16539 16583
refl 16534
law 16585
subst 16536 16533 51 16584 16586
subst 16535 5546 51 5561 16587
+ 16534 0
refl 16589
law 16590
subst 16531 16534 51 16588 16591
subst 16529 16530 51 9123 16592
subst 16472 51 1 16526 16593
subst 16467 51 112 16468 16594
subst 16462 0 127 16463 16595
* 379 298
+ 16597 16458
* 16598 5
+ 16599 0
s 16600
+ 16601 1
+ 2815 51
s 16603
* 16604 705
s 16605
= 16602 16606
imp 16607 89
all 16608
imp 16609 89
* 1 16606
+ 16611 16600
= 798 16612
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 16610 16617
imp 16618 89
= 169 16606
imp 16620 89
all 16621
imp 16622 89
+ 16611 17
= 798 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
imp 16623 16629
imp 16630 89
* 1108 1241
+ 16632 51
s 16633
* 16634 798
s 16635
= 680 16636
imp 16637 89
all 16638
imp 16639 89
* 1 16636
+ 16641 112
= 812 16642
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 16640 16647
imp 16648 89
= 7 16636
imp 16650 89
all 16651
imp 16652 89
+ 16641 5
= 812 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 89
imp 16653 16659
imp 16660 89
imp 16661 8956
imp 16649 16662
* 1249 808
+ 16664 51
s 16665
* 16666 812
s 16667
= 169 16668
imp 16669 89
all 16670
imp 16671 89
* 1 16668
+ 16673 17
= 819 16674
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 16672 16679
imp 16680 89
= 7 16668
imp 16682 89
all 16683
imp 16684 89
+ 16673 5
= 819 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16685 16691
imp 16692 89
imp 16693 104
imp 16681 16694
all 16695
* 298 819
s 16697
= 169 16698
imp 16699 89
all 16700
imp 16701 89
* 1 16698
+ 16703 17
= 1727 16704
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
imp 16702 16709
imp 16710 89
= 7 16698
imp 16712 89
all 16713
imp 16714 89
+ 16703 5
= 1727 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 16715 16721
imp 16722 89
imp 16723 104
imp 16711 16724
all 16725
all 16726
= 1690 477
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
imp 475 16732
imp 16733 89
= 1690 632
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
imp 631 16739
imp 16740 89
imp 16741 104
imp 16734 16742
all 16743
all 16744
all 16745
spec 645 705 2722
spec 16746 534 16747
spec 16727 15505 16748
spec 16696 5 16749
spec 16663 16456 16750
mp 16631 16751 2722
+ 1284 0
s 16753
* 16754 705
s 16755
= 231 16756
imp 16757 89
all 16758
imp 16759 89
* 1 16756
+ 16761 0
= 798 16762
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
imp 16760 16767
imp 16768 89
= 51 51
= 2378 705
imp 16771 89
all 16772
imp 16773 89
= 231 534
imp 16775 89
all 16776
imp 16777 89
= 169 16476
imp 16779 89
all 16780
imp 16781 89
+ 16481 17
= 812 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16782 16788
imp 16789 89
+ 3346 0
s 16791
* 16792 798
s 16793
= 7 16794
imp 16795 89
all 16796
imp 16797 89
* 1 16794
+ 16799 5
= 812 16800
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16798 16805
imp 16806 89
* 527 576
* 379 51
+ 16808 16809
* 16810 17
+ 16811 5
s 16812
+ 16813 1
= 16814 16636
imp 16815 89
all 16816
imp 16817 89
+ 16641 16812
= 812 16819
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 16818 16824
imp 16825 89
imp 16807 16826
imp 16790 16827
imp 16770 16828
imp 16778 16829
imp 16774 16830
= 2083 798
imp 16832 89
all 16833
imp 16834 89
= 231 705
imp 16836 89
all 16837
imp 16838 89
+ 853 51
s 16840
* 16841 812
s 16842
= 169 16843
imp 16844 89
all 16845
imp 16846 89
* 1 16843
+ 16848 17
= 819 16849
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
imp 16847 16854
imp 16855 89
+ 853 0
s 16857
* 16858 812
s 16859
= 7 16860
imp 16861 89
all 16862
imp 16863 89
* 1 16860
+ 16865 5
= 819 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16864 16871
imp 16872 89
* 534 578
+ 16874 5894
* 16875 17
+ 16876 5
s 16877
+ 16878 1
= 16879 16668
imp 16880 89
all 16881
imp 16882 89
+ 16673 16877
= 819 16884
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 16883 16889
imp 16890 89
imp 16873 16891
imp 16856 16892
imp 16770 16893
imp 16839 16894
imp 16835 16895
all 16896
= 3234 812
imp 16898 89
all 16899
imp 16900 89
= 231 798
imp 16902 89
all 16903
imp 16904 89
= 51 168
+ 3308 51
s 16907
* 16908 819
s 16909
= 169 16910
imp 16911 89
all 16912
imp 16913 89
* 1 16910
+ 16915 17
= 1727 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16914 16921
imp 16922 89
+ 3308 112
s 16924
* 16925 819
s 16926
= 7 16927
imp 16928 89
all 16929
imp 16930 89
* 1 16927
+ 16932 5
= 1727 16933
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
imp 16931 16938
imp 16939 89
+ 3418 5704
* 16941 17
+ 16942 5
s 16943
+ 16944 1
+ 6067 51
s 16946
* 16947 819
s 16948
= 16945 16949
imp 16950 89
all 16951
imp 16952 89
* 1 16949
+ 16954 16943
= 1727 16955
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
imp 16953 16960
imp 16961 89
imp 16940 16962
imp 16923 16963
imp 16906 16964
imp 16905 16965
imp 16901 16966
all 16967
all 16968
+ 3363 127
s 16970
* 16971 1727
s 16972
= 169 16973
imp 16974 89
all 16975
imp 16976 89
* 1 16973
+ 16978 17
= 1690 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16977 16984
imp 16985 89
+ 3363 112
s 16987
* 16988 1727
s 16989
= 7 16990
imp 16991 89
all 16992
imp 16993 89
* 1 16990
+ 16995 5
= 1690 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16994 17001
imp 17002 89
* 705 127
+ 3423 17004
* 17005 17
+ 17006 5
s 17007
+ 17008 1
+ 5940 127
s 17010
* 17011 1727
s 17012
= 17009 17013
imp 17014 89
all 17015
imp 17016 89
* 1 17013
+ 17018 17007
= 1690 17019
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
imp 17017 17024
imp 17025 89
imp 17003 17026
imp 16986 17027
imp 807 17028
imp 15779 17029
imp 5300 17030
all 17031
all 17032
all 17033
* 812 379
* 798 127
+ 17035 17036
* 17037 17
+ 17038 5
s 17039
+ 17040 1
= 17041 15989
imp 17042 89
all 17043
imp 17044 89
+ 15994 17039
= 1719 17046
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
imp 17045 17051
imp 17052 89
imp 15984 17053
imp 15967 17054
imp 807 17055
imp 15949 17056
imp 15945 17057
all 17058
all 17059
all 17060
all 17061
spec 17062 168 2722
spec 17034 51 17063
spec 16969 0 17064
spec 16897 1 17065
spec 16831 0 17066
mp 16498 17067 2722
mp 3096 17068 2722
refl 51
law 17070
mp 16770 17069 17071
mp 1301 17072 2722
spec 15940 17 2722
mp 16494 17074 16521
mp 16769 17073 17075
mp 16619 16752 17076
subst 8956 16456 51 16596 17077
mp 1283 2722 17078
intro 17079
gen 17080
mp 16418 16451 17081
intro 17082
dne 17083
intro 17084
gen 17085
intro 17086
intro 17087
intro 17088
gen 17089
mp 15527 16416 17090
intro 17091
intro 17092
intro 17093
intro 17094
intro 17095
intro 17096
gen 17097
gen 17098
gen 17099
gen 17100
gen 17101
gen 17102
mp 1357 15503 17103
intro 17104
= 577 1251
imp 17106 89
all 17107
imp 17108 89
+ 1256 127
= 17 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17109 17115
imp 17116 89
imp 17117 89
imp 1248 17118
imp 17119 89
imp 17120 89
imp 977 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
all 17127
imp 17128 89
= 7 16606
imp 17130 89
all 17131
imp 17132 89
+ 16611 5
= 798 17134
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
imp 17133 17139
imp 17140 89
imp 17141 1302
imp 17129 17142
all 17143
all 17144
imp 374 17145
imp 2741 17146
imp 1308 17147
all 17148
imp 15566 1302
imp 1853 17150
all 17151
all 17152
imp 508 17153
imp 374 17154
ind 1308
spec 1029 5 2722
mp 1853 17157 2722
subst 2925 5 51 17158 2956
+ 2970 51
s 17160
* 17161 705
s 17162
= 7 17163
imp 17164 89
all 17165
imp 17166 89
* 1 17163
+ 17168 5
= 798 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 17167 17174
imp 17175 89
imp 17176 947
+ 15815 17004
* 17178 17
+ 17179 5
s 17180
+ 17181 1
= 17182 15825
imp 17183 89
all 17184
imp 17185 89
+ 15830 17180
= 1690 17187
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 17186 17192
imp 17193 89
imp 15814 17194
imp 15797 17195
imp 807 17196
imp 15779 17197
imp 15775 17198
all 17199
all 17200
all 17201
all 17202
all 17203
+ 17035 847
* 17205 17
+ 17206 5
s 17207
+ 17208 1
= 17209 15989
imp 17210 89
all 17211
imp 17212 89
+ 15994 17207
= 1719 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17213 17219
imp 17220 89
imp 15984 17221
imp 15967 17222
imp 807 17223
imp 15949 17224
imp 15945 17225
all 17226
all 17227
all 17228
all 17229
all 17230
imp 17231 16039
imp 15941 17232
imp 15917 17233
imp 15896 17234
+ 15897 0
s 17236
* 17237 798
s 17238
= 733 17239
imp 17240 89
all 17241
imp 17242 89
* 1 17239
+ 17244 51
= 812 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 17243 17250
imp 17251 89
* 0 808
+ 17253 5
s 17254
* 17255 812
s 17256
= 231 17257
imp 17258 89
all 17259
imp 17260 89
* 1 17257
+ 17262 0
= 819 17263
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 17261 17268
imp 17269 89
imp 16016 17270
imp 244 17271
all 17272
* 6 808
+ 17274 0
s 17275
* 17276 812
s 17277
= 231 17278
imp 17279 89
all 17280
imp 17281 89
* 1 17278
+ 17283 0
= 819 17284
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
imp 17282 17289
imp 17290 89
imp 16081 17291
all 17292
= 128 1727
imp 17294 89
all 17295
imp 17296 89
* 379 1728
+ 17298 127
s 17299
* 17300 1719
s 17301
= 169 17302
imp 17303 89
all 17304
imp 17305 89
* 1 17302
+ 17307 17
= 1682 17308
imp 17309 89
all 17310
imp 17311 89
imp 17312 89
imp 17306 17313
imp 17314 89
+ 17298 112
s 17316
* 17317 1719
s 17318
= 7 17319
imp 17320 89
all 17321
imp 17322 89
* 1 17319
+ 17324 5
= 1682 17325
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 17323 17330
imp 17331 89
* 578 1728
+ 17333 127
s 17334
* 17335 1719
s 17336
= 852 17337
imp 17338 89
all 17339
imp 17340 89
* 1 17337
+ 17342 850
= 1682 17343
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 17341 17348
imp 17349 89
imp 17332 17350
imp 17315 17351
imp 807 17352
imp 17297 17353
imp 16102 17354
all 17355
all 17356
all 17357
all 17358
all 17359
* 17 1368
+ 17361 17
s 17362
* 17363 819
s 17364
= 7 17365
imp 17366 89
all 17367
imp 17368 89
* 1 17365
+ 17370 5
= 1727 17371
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
imp 17369 17376
imp 17377 89
imp 17378 947
all 17379
imp 16016 17380
imp 16161 17381
all 17382
imp 17360 17383
imp 17293 17384
imp 17273 17385
imp 17252 17386
all 17387
= 7 812
imp 17389 89
all 17390
imp 17391 89
imp 17392 16235
all 17393
= 797 1719
imp 17395 89
all 17396
imp 17397 89
imp 17398 16286
all 17399
all 17400
all 17401
all 17402
all 17403
= 8 812
imp 17405 89
all 17406
imp 17407 89
imp 17408 16310
all 17409
imp 17404 17410
imp 17394 17411
imp 16220 17412
imp 16202 17413
all 17414
all 17415
* 736 819
s 17417
= 733 17418
imp 17419 89
all 17420
imp 17421 89
* 1 17418
+ 17423 51
= 1727 17424
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
imp 17422 17429
imp 17430 89
* 754 1727
s 17432
= 231 17433
imp 17434 89
all 17435
imp 17436 89
* 1 17433
+ 17438 0
= 1690 17439
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 17437 17444
imp 17445 89
imp 378 17446
imp 244 17447
all 17448
* 779 1727
s 17450
= 231 17451
imp 17452 89
all 17453
imp 17454 89
* 1 17451
+ 17456 0
= 1690 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17455 17462
imp 17463 89
imp 776 17464
all 17465
* 811 3638
s 17467
= 169 17468
imp 17469 89
all 17470
imp 17471 89
* 1 17468
+ 17473 17
= 3823 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17472 17479
imp 17480 89
* 830 3638
s 17482
= 7 17483
imp 17484 89
all 17485
imp 17486 89
* 1 17483
+ 17488 5
= 3823 17489
imp 17490 89
all 17491
imp 17492 89
imp 17493 89
imp 17487 17494
imp 17495 89
* 855 3638
s 17497
= 852 17498
imp 17499 89
all 17500
imp 17501 89
* 1 17498
+ 17503 850
= 3823 17504
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
imp 17502 17509
imp 17510 89
imp 17496 17511
imp 17481 17512
imp 807 17513
imp 806 17514
imp 802 17515
all 17516
all 17517
all 17518
all 17519
all 17520
* 931 1690
s 17522
= 7 17523
imp 17524 89
all 17525
imp 17526 89
* 1 17523
+ 17528 5
= 1719 17529
imp 17530 89
all 17531
imp 17532 89
imp 17533 89
imp 17527 17534
imp 17535 89
imp 17536 947
all 17537
imp 378 17538
imp 884 17539
all 17540
imp 17521 17541
imp 17466 17542
imp 17449 17543
imp 17431 17544
all 17545
all 17546
all 17547
= 1690 744
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 742 17553
imp 17554 89
= 1719 762
imp 17556 89
all 17557
imp 17558 89
imp 17559 89
imp 760 17560
imp 17561 89
imp 378 17562
imp 244 17563
all 17564
= 1719 787
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
imp 785 17570
imp 17571 89
imp 776 17572
all 17573
= 4008 821
imp 17575 89
all 17576
imp 17577 89
imp 17578 89
imp 818 17579
imp 17580 89
= 4008 838
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
imp 836 17586
imp 17587 89
= 4008 863
imp 17589 89
all 17590
imp 17591 89
imp 17592 89
imp 861 17593
imp 17594 89
imp 17588 17595
imp 17581 17596
imp 807 17597
imp 806 17598
imp 802 17599
all 17600
all 17601
all 17602
all 17603
all 17604
= 1682 939
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 937 17610
imp 17611 89
imp 17612 947
all 17613
imp 378 17614
imp 884 17615
all 17616
imp 17605 17617
imp 17574 17618
imp 17565 17619
imp 17555 17620
all 17621
all 17622
all 17623
all 17624
spec 961 534 2722
spec 17625 527 17626
spec 17548 379 17627
spec 17416 127 17628
spec 17388 112 17629
spec 17235 17 17630
mp 15749 17631 2722
mp 15770 17632 2722
mp 15771 17633 2722
mp 17204 17634 2722
spec 15874 51 17635
mp 3096 17636 2722
mp 15571 17637 2722
spec 17177 1 17638
mp 15566 17639 2722
subst 104 51 5 17159 17640
intro 17641
intro 17642
gen 17643
gen 17644
intro 17645
intro 17646
mp 17155 17156 17647
= 7 16843
imp 17649 89
all 17650
imp 17651 89
+ 16848 5
= 819 17653
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 17652 17658
imp 17659 89
imp 17660 89
all 17661
* 168 819
s 17663
= 7 17664
imp 17665 89
all 17666
imp 17667 89
* 1 17664
+ 17669 5
= 1727 17670
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17668 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
= 1690 333
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 322 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
all 17690
spec 350 798 2722
spec 17691 705 17692
spec 17680 1285 17693
* 16810 1
+ 17695 0
* 16875 5
+ 17697 0
= 17698 1
= 5970 7229
imp 17700 89
all 17701
imp 17702 89
+ 7234 527
= 17 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17703 17709
imp 17710 89
imp 17711 89
imp 7227 17712
imp 17713 89
imp 17714 89
imp 977 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
= 680 1544
imp 17724 89
all 17725
imp 17726 89
+ 1549 112
= 17 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17727 17733
imp 17734 89
imp 17735 89
imp 1541 17736
imp 17737 89
imp 17738 89
imp 977 17739
imp 17740 89
imp 17741 89
all 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
= 1 12105
imp 17747 17748
imp 1533 17749
= 1 1437
imp 11198 17751
imp 2225 17752
all 17753
spec 1281 127 2722
spec 17754 5 17755
spec 17750 112 17756
mp 1634 17757 2722
mp 17723 17758 2722
subst 5407 112 583 17759 8038
* 1 578
+ 17761 5894
* 17762 5
+ 17763 0
= 17764 12105
subst 14603 527 51 2722 14712
+ 2900 52
* 17767 5
+ 17768 0
= 17769 12105
subst 3432 379 0 2722 4355
* 0 51
+ 2900 17772
* 17773 1
+ 17774 0
= 17775 12105
= 7 16910
imp 17777 89
all 17778
imp 17779 89
+ 16915 5
= 1727 17781
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
imp 17780 17786
imp 17787 89
imp 17788 2925
imp 1533 17789
+ 3363 51
s 17791
* 17792 1727
s 17793
= 7 17794
imp 17795 89
all 17796
imp 17797 89
* 1 17794
+ 17799 5
= 1690 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 17798 17805
imp 17806 89
imp 17807 1302
imp 2225 17808
all 17809
= 797 1249
imp 17811 89
all 17812
imp 17813 89
= 5970 2757
imp 17815 89
all 17816
imp 17817 89
imp 7998 9209
imp 17818 17819
= 1668 17
imp 17821 89
all 17822
imp 17823 89
= 1668 5
imp 17825 89
all 17826
imp 17827 89
imp 108 17828
imp 17824 17829
all 17830
spec 125 576 2722
spec 17831 1108 17832
spec 17820 705 17833
spec 102 576 2722
mp 17814 17834 17835
mp 16835 17836 2722
mp 802 2722 17837
mp 16839 17838 2722
spec 17810 5 17839
spec 17790 1 17840
mp 1634 17841 2722
mp 17660 17842 2722
subst 1302 1 5 17843 5343
* 17773 17
+ 17845 0
= 17846 1
+ 5 12766
= 12105 1
* 7490 5
= 12273 1
* 127 5
+ 963 17852
= 12276 1
+ 5 17852
= 12279 25
= 13301 13293
spec 66 127 2722
spec 17857 5 17858
refl 17855
law 17860
subst 17856 17852 12766 17859 17861
+ 1 9753
= 12276 17863
refl 17853
law 17865
subst 17864 963 5 13581 17866
subst 17854 17855 17848 17862 17867
= 13948 13950
spec 5918 127 5919
spec 17869 5 17870
subst 17851 17853 17848 17868 17871
= 12105 13523
= 578 1
+ 127 51
spec 14402 51 14403
= 1 11932
= 11932 1
s 9407
= 11939 193
add0 127
law 17881
refl 17879
law 17883
subst 17880 9407 127 17882 17884
addS 127 0
law 17886
subst 17878 17879 576 17885 17887
refl 17875
law 17889
subst 17877 17875 576 17888 17890
subst 17874 17875 7490 17876 17891
refl 583
law 17893
subst 17873 576 7490 17892 17894
subst 17849 17850 17848 17872 17895
subst 17748 583 17848 17896 17894
+ 17848 0
add0 17848
law 17899
= 17846 7442
+ 3066 17772
* 17902 5
= 17845 1
= 17845 13523
= 17773 1
+ 7490 0
add0 7490
law 17908
+ 7490 17772
+ 11903 17772
+ 11903 1
= 17911 17912
spec 49 51 2722
refl 17910
law 17915
subst 17913 17772 0 17914 17916
+ 1 17772
= 17773 17918
= 2900 1
* 51 7490
* 51 11903
= 17922 1
* 51 127
+ 5546 17924
* 51 379
+ 5546 17926
= 17927 1
+ 51 17924
+ 51 17926
= 17930 231
spec 56 127 2722
refl 17929
law 17933
subst 17931 17924 127 17932 17934
+ 1 17926
= 17927 17936
refl 17925
law 17938
subst 17937 5546 51 5561 17939
subst 17928 17929 7490 17935 17940
spec 5568 127 5574
subst 17923 17925 7490 17941 17942
= 2900 55
refl 3066
law 17945
subst 17944 576 7490 17892 17946
subst 17920 17921 7490 17943 17947
refl 17902
law 17949
subst 17919 3066 7490 17948 17950
subst 17906 17910 17907 17917 17951
subst 17906 17907 7490 17909 17952
refl 17903
law 17954
subst 17905 17902 7490 17953 17955
subst 17904 17850 17848 17872 17956
+ 17903 0
refl 17958
law 17959
subst 17901 17903 17848 17957 17960
subst 17847 17898 17848 17900 17961
subst 17847 17848 583 17897 17962
subst 17776 5 1 17844 17963
subst 17770 0 379 17771 17964
subst 17765 51 527 17766 17965
subst 17699 583 112 17760 17966
s 17698
+ 17968 1
= 17969 16668
imp 17970 89
all 17971
imp 17972 89
+ 16673 17698
= 819 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17973 17979
imp 17980 89
= 680 16668
imp 17982 89
all 17983
imp 17984 89
+ 16673 112
= 819 17986
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 17985 17991
imp 17992 89
= 577 16949
imp 17994 89
all 17995
imp 17996 89
+ 16954 127
= 1727 17998
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 17997 18003
imp 18004 89
= 7 16949
imp 18006 89
all 18007
imp 18008 89
+ 16954 5
= 1727 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18009 18015
imp 18016 89
imp 18017 6486
imp 18005 18018
+ 5940 51
s 18020
* 18021 1727
s 18022
= 169 18023
imp 18024 89
all 18025
imp 18026 89
* 1 18023
+ 18028 17
= 1690 18029
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 18027 18034
imp 18035 89
= 7 18023
imp 18037 89
all 18038
imp 18039 89
+ 18028 5
= 1690 18041
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
imp 18040 18046
imp 18047 89
imp 18048 104
imp 18036 18049
all 18050
* 298 1690
s 18052
= 169 18053
imp 18054 89
all 18055
imp 18056 89
* 1 18053
+ 18058 17
= 1719 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
imp 18057 18064
imp 18065 89
= 7 18053
imp 18067 89
all 18068
imp 18069 89
+ 18058 5
= 1719 18071
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
imp 18070 18076
imp 18077 89
imp 18078 104
imp 18066 18079
all 18080
all 18081
= 1682 477
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 475 18087
imp 18088 89
= 1682 632
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
imp 631 18094
imp 18095 89
imp 18096 104
imp 18089 18097
all 18098
all 18099
all 18100
spec 645 812 2722
spec 18101 798 18102
spec 18082 16633 18103
spec 18051 17 18104
spec 18019 17696 18105
mp 17993 18106 2722
= 231 16860
imp 18108 89
all 18109
imp 18110 89
+ 16865 0
= 819 18112
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 18111 18117
imp 18118 89
+ 3308 0
s 18120
* 18121 819
s 18122
= 7 18123
imp 18124 89
all 18125
imp 18126 89
* 1 18123
+ 18128 5
= 1727 18129
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 18127 18134
imp 18135 89
imp 18136 16962
imp 16923 18137
imp 16770 18138
imp 16905 18139
imp 16901 18140
= 231 812
imp 18142 89
all 18143
imp 18144 89
= 169 17794
imp 18146 89
all 18147
imp 18148 89
+ 17799 17
= 1690 18150
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
imp 18149 18155
imp 18156 89
+ 3363 0
s 18158
* 18159 1727
s 18160
= 7 18161
imp 18162 89
all 18163
imp 18164 89
* 1 18161
+ 18166 5
= 1690 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 89
imp 18165 18172
imp 18173 89
+ 3423 5654
* 18175 17
+ 18176 5
s 18177
+ 18178 1
= 18179 18023
imp 18180 89
all 18181
imp 18182 89
+ 18028 18177
= 1690 18184
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
imp 18183 18189
imp 18190 89
imp 18174 18191
imp 18157 18192
imp 16770 18193
imp 18145 18194
imp 5300 18195
all 18196
= 231 819
imp 18198 89
all 18199
imp 18200 89
+ 4397 51
s 18202
* 18203 1690
s 18204
= 169 18205
imp 18206 89
all 18207
imp 18208 89
* 1 18205
+ 18210 17
= 1719 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18209 18216
imp 18217 89
+ 4397 112
s 18219
* 18220 1690
s 18221
= 7 18222
imp 18223 89
all 18224
imp 18225 89
* 1 18222
+ 18227 5
= 1719 18228
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 18226 18233
imp 18234 89
+ 6116 5657
* 18236 17
+ 18237 5
s 18238
+ 18239 1
+ 5971 51
s 18241
* 18242 1690
s 18243
= 18240 18244
imp 18245 89
all 18246
imp 18247 89
* 1 18244
+ 18249 18238
= 1719 18250
imp 18251 89
all 18252
imp 18253 89
imp 18254 89
imp 18248 18255
imp 18256 89
imp 18235 18257
imp 18218 18258
imp 16906 18259
imp 18201 18260
imp 6098 18261
all 18262
all 18263
+ 5432 127
s 18265
* 18266 1719
s 18267
= 169 18268
imp 18269 89
all 18270
imp 18271 89
* 1 18268
+ 18273 17
= 1682 18274
imp 18275 89
all 18276
imp 18277 89
imp 18278 89
imp 18272 18279
imp 18280 89
+ 5432 112
s 18282
* 18283 1719
s 18284
= 7 18285
imp 18286 89
all 18287
imp 18288 89
* 1 18285
+ 18290 5
= 1682 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
imp 18289 18296
imp 18297 89
* 812 127
+ 6166 18299
* 18300 17
+ 18301 5
s 18302
+ 18303 1
+ 6003 127
s 18305
* 18306 1719
s 18307
= 18304 18308
imp 18309 89
all 18310
imp 18311 89
* 1 18308
+ 18313 18302
= 1682 18314
imp 18315 89
all 18316
imp 18317 89
imp 18318 89
imp 18312 18319
imp 18320 89
imp 18298 18321
imp 18281 18322
imp 807 18323
imp 17297 18324
imp 6143 18325
all 18326
all 18327
all 18328
= 128 1690
imp 18330 89
all 18331
imp 18332 89
* 379 1691
+ 18334 127
s 18335
* 18336 1682
s 18337
= 169 18338
imp 18339 89
all 18340
imp 18341 89
* 1 18338
+ 18343 17
= 3638 18344
imp 18345 89
all 18346
imp 18347 89
imp 18348 89
imp 18342 18349
imp 18350 89
+ 18334 112
s 18352
* 18353 1682
s 18354
= 7 18355
imp 18356 89
all 18357
imp 18358 89
* 1 18355
+ 18360 5
= 3638 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 18359 18366
imp 18367 89
* 1727 379
* 819 127
+ 18369 18370
* 18371 17
+ 18372 5
s 18373
+ 18374 1
* 578 1691
+ 18376 127
s 18377
* 18378 1682
s 18379
= 18375 18380
imp 18381 89
all 18382
imp 18383 89
* 1 18380
+ 18385 18373
= 3638 18386
imp 18387 89
all 18388
imp 18389 89
imp 18390 89
imp 18384 18391
imp 18392 89
imp 18368 18393
imp 18351 18394
imp 807 18395
imp 18333 18396
imp 17398 18397
all 18398
all 18399
all 18400
all 18401
spec 18402 576 2722
spec 18329 51 18403
spec 18264 0 18404
spec 18197 1 18405
spec 18141 0 18406
mp 16835 18407 2722
mp 16839 18408 2722
mp 16770 18409 17071
mp 17660 18410 2722
* 6 1368
+ 18412 0
s 18413
* 18414 819
s 18415
= 231 18416
imp 18417 89
all 18418
imp 18419 89
* 1 18416
+ 18421 0
= 1727 18422
imp 18423 89
all 18424
imp 18425 89
imp 18426 89
imp 18420 18427
imp 18428 89
imp 17392 18429
spec 18430 127 2722
mp 802 18431 17837
mp 18119 18411 18432
mp 17981 18107 18433
subst 6486 17696 112 17967 18434
mp 3307 2722 18435
intro 18436
gen 18437
mp 17662 17694 18438
intro 18439
dne 18440
mp 3200 2722 18441
intro 18442
gen 18443
mp 9628 9629 18444
intro 18445
dne 18446
intro 18447
intro 18448
gen 18449
gen 18450
intro 18451
intro 18452
intro 18453
gen 18454
mp 17149 17648 18455
intro 18456
intro 18457
intro 18458
intro 18459
intro 18460
intro 18461
gen 18462
gen 18463
gen 18464
gen 18465
gen 18466
gen 18467
mp 1321 17105 18468
intro 18469
* 578 127
s 18471
+ 18472 1
= 18473 1251
imp 18474 89
all 18475
imp 18476 89
+ 1256 18471
= 17 18478
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
imp 18477 18483
imp 18484 89
imp 18485 89
imp 1248 18486
imp 18487 89
imp 18488 89
imp 977 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
= 169 808
imp 18498 89
all 18499
imp 18500 89
imp 18501 1001
all 18502
all 18503
* 2757 5
s 18505
= 577 18506
imp 18507 89
all 18508
imp 18509 89
* 1 18506
+ 18511 127
= 17 18512
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
imp 18510 18517
imp 18518 89
imp 18519 89
imp 18504 18520
imp 18521 89
imp 18522 89
imp 977 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
= 680 18506
imp 18532 89
all 18533
imp 18534 89
+ 18511 112
= 17 18536
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18535 18541
imp 18542 89
imp 18543 89
imp 18504 18544
imp 18545 89
imp 18546 89
imp 977 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
all 18553
imp 18554 89
imp 18555 104
imp 18531 18556
= 577 7229
imp 18558 89
all 18559
imp 18560 89
+ 7234 127
= 17 18562
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 18561 18567
imp 18568 89
imp 18569 89
imp 7227 18570
imp 18571 89
imp 18572 89
imp 977 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
= 680 7229
imp 18582 89
all 18583
imp 18584 89
+ 7234 112
= 17 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18585 18591
imp 18592 89
imp 18593 89
imp 7227 18594
imp 18595 89
imp 18596 89
imp 977 18597
imp 18598 89
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
all 18603
imp 18604 89
imp 18605 104
imp 18581 18606
all 18607
spec 1239 168 2722
spec 18608 1 18609
spec 18557 982 18610
mp 1276 18611 2722
s 12108
+ 18613 1
= 18614 18506
imp 18615 89
all 18616
imp 18617 89
+ 18511 12108
= 17 18619
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 18618 18624
imp 18625 89
imp 18626 89
imp 18504 18627
imp 18628 89
imp 18629 89
imp 977 18630
imp 18631 89
imp 18632 89
all 18633
imp 18634 89
imp 18635 89
all 18636
imp 18637 89
imp 1463 18638
spec 1137 17 2722
spec 18639 5 18640
mp 1235 18641 2722
mp 18497 18612 18642
intro 18643
intro 18644
gen 18645
gen 18646
gen 18647
mp 1282 18470 18648
intro 18649
imp 1276 104
imp 17129 18651
all 18652
all 18653
imp 1239 18654
all 18655
imp 1028 104
imp 1853 18657
all 18658
all 18659
ind 1239
subst 8956 51 1 10900 17158
intro 18662
intro 18663
gen 18664
gen 18665
mp 18660 18661 18666
= 17 303
imp 18668 89
imp 1463 18669
imp 18670 89
imp 18671 89
all 18672
= 5 586
imp 18674 89
imp 9701 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
imp 18555 18680
spec 1210 17 2722
spec 18681 5 18682
mp 17129 18683 2722
= 17 586
imp 18685 89
imp 9701 18686
imp 18687 89
imp 18688 89
all 18689
= 5 11058
imp 18691 89
imp 9622 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 18605 18697
spec 1210 112 2722
spec 18698 5 18699
mp 18531 18700 2722
mp 18685 2722 2722
intro 18702
intro 18703
mp 18687 2722 18704
intro 18705
dne 18706
subst 4359 17 586 18707 4388
= 12105 11058
imp 9622 8956
imp 1533 18710
imp 10179 104
imp 2225 18712
all 18713
spec 18714 5 2722
spec 18711 1 18715
= 112 583
imp 18717 89
imp 1634 18718
mp 1634 2722 2722
intro 18720
intro 18721
mp 18719 2722 18722
intro 18723
dne 18724
mp 1634 18716 18725
mp 9701 2722 2722
intro 18727
intro 18728
mp 18687 2722 18729
intro 18730
dne 18731
mp 9701 18726 18732
subst 18709 5 1 18733 17894
subst 17849 586 17 18708 18734
mp 18717 2722 2722
intro 18736
intro 18737
mp 18719 2722 18738
intro 18739
dne 18740
subst 9739 583 17 18735 18741
mp 8350 2722 18742
intro 18743
gen 18744
mp 18690 18701 18745
intro 18746
dne 18747
mp 37 2722 18748
intro 18749
gen 18750
mp 18673 18684 18751
intro 18752
dne 18753
intro 18754
intro 18755
gen 18756
gen 18757
intro 18758
gen 18759
mp 18656 18667 18760
mp 1240 18650 18761
intro 18762
imp 18673 89
= 112 586
imp 18765 89
imp 9701 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
s 12105
= 7 18772
imp 18773 89
all 18774
imp 18775 89
* 1 18772
+ 18777 5
= 112 18778
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
imp 18776 18783
imp 18784 89
imp 18785 89
all 18786
= 379 333
imp 18788 89
all 18789
imp 18790 89
imp 18791 89
imp 322 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
all 18797
spec 350 5 2722
spec 18798 1 18799
spec 348 112 18800
= 127 11058
imp 18802 89
imp 9622 18803
imp 18804 89
imp 18805 89
all 18806
imp 18807 89
spec 18806 1 2722
= 127 970
imp 18810 89
all 18811
imp 18812 89
imp 18813 89
imp 968 18814
imp 18815 89
= 527 333
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 322 18821
imp 18822 89
= 527 993
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
imp 991 18828
imp 18829 89
imp 18823 18830
imp 1433 18831
all 18832
all 18833
= 169 1438
imp 18835 89
all 18836
imp 18837 89
+ 1443 17
= 127 18839
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
imp 18838 18844
imp 18845 89
imp 18846 89
imp 18834 18847
imp 18848 89
imp 18849 89
imp 18816 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
spec 9699 17 2722
s 12130
= 733 18857
imp 18858 89
all 18859
imp 18860 89
* 1 18857
+ 18862 51
= 112 18863
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
imp 18861 18868
imp 18869 89
* 985 127
s 18871
= 984 18872
imp 18873 89
all 18874
imp 18875 89
* 1 18872
+ 18877 982
= 379 18878
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
imp 18876 18883
imp 18884 89
imp 1072 18885
imp 1170 18886
all 18887
all 18888
imp 18889 18786
imp 18890 89
imp 18891 89
imp 18870 18892
imp 18893 89
spec 18853 5 2722
mp 18870 2722 2722
= 7 399
imp 18897 89
all 18898
imp 18899 89
* 1 399
+ 18901 5
= 527 18902
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18900 18907
imp 18908 89
+ 14864 1
* 2582 379
s 18911
= 18910 18912
imp 18913 89
all 18914
imp 18915 89
* 1 18912
+ 18917 14863
= 527 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18916 18923
imp 18924 89
imp 18909 18925
imp 6976 18926
* 985 527
s 18928
= 984 18929
imp 18930 89
all 18931
imp 18932 89
* 1 18929
+ 18934 982
= 534 18935
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 18933 18940
imp 18941 89
imp 543 18942
imp 7224 18943
all 18944
spec 18945 5 2722
spec 18927 1 18946
imp 5471 15425
imp 6945 18948
spec 15430 527 15431
spec 18949 893 18950
mp 1170 18951 2722
mp 5462 18952 5489
mp 1245 18947 18953
mp 1072 18954 2722
intro 18955
intro 18956
gen 18957
gen 18958
mp 18889 2722 18959
mp 18785 18960 2722
intro 18961
mp 18891 18896 18962
intro 18963
mp 18894 18895 18964
intro 18965
mp 18855 18856 18966
intro 18967
mp 9701 2722 18968
+ 1175 1
* 1249 17
s 18971
= 18970 18972
imp 18973 89
all 18974
imp 18975 89
* 1 18972
+ 18977 1174
= 112 18978
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
imp 18976 18983
imp 18984 89
= 577 18972
imp 18986 89
all 18987
imp 18988 89
+ 18977 127
= 112 18990
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 18989 18995
imp 18996 89
* 2757 112
s 18998
= 797 18999
imp 19000 89
all 19001
imp 19002 89
* 1 18999
+ 19004 379
= 127 19005
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
imp 19003 19010
imp 19011 89
= 7 18999
imp 19013 89
all 19014
imp 19015 89
+ 19004 5
= 127 19017
imp 19018 89
all 19019
imp 19020 89
imp 19021 89
imp 19016 19022
imp 19023 89
imp 19024 9739
imp 19012 19025
* 3433 127
s 19027
= 169 19028
imp 19029 89
all 19030
imp 19031 89
* 1 19028
+ 19033 17
= 379 19034
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
imp 19032 19039
imp 19040 89
= 7 19028
imp 19042 89
all 19043
imp 19044 89
+ 19033 5
= 379 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19045 19051
imp 19052 89
imp 19053 104
imp 19041 19054
all 19055
= 169 399
imp 19057 89
all 19058
imp 19059 89
+ 18901 17
= 527 19061
imp 19062 89
all 19063
imp 19064 89
imp 19065 89
imp 19060 19066
imp 19067 89
imp 18909 104
imp 19068 19069
all 19070
all 19071
= 534 477
imp 19073 89
all 19074
imp 19075 89
imp 19076 89
imp 475 19077
imp 19078 89
= 534 632
imp 19080 89
all 19081
imp 19082 89
imp 19083 89
imp 631 19084
imp 19085 89
imp 19086 104
imp 19079 19087
all 19088
all 19089
all 19090
spec 645 17 2722
spec 19091 5 19092
spec 19072 576 19093
spec 19056 112 19094
spec 19026 586 19095
mp 18997 19096 2722
= 797 578
imp 19098 89
all 19099
imp 19100 89
= 5970 893
imp 19102 89
all 19103
imp 19104 89
= 7 18613
imp 19106 89
all 19107
imp 19108 89
* 1 18613
+ 19110 5
= 127 19111
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 19109 19116
imp 19117 89
+ 1438 1
= 19119 18999
imp 19120 89
all 19121
imp 19122 89
+ 19004 1437
= 127 19124
imp 19125 89
all 19126
imp 19127 89
imp 19128 89
imp 19123 19129
imp 19130 89
imp 19118 19131
imp 19105 19132
imp 1245 18886
all 19134
spec 19135 127 2722
spec 19133 1 19136
spec 92 576 2722
mp 19101 19137 19138
mp 18785 19139 2722
mp 18985 19097 19140
mp 18765 18969 19141
intro 19142
mp 18768 18809 19143
intro 19144
mp 18808 2722 19145
intro 19146
gen 19147
mp 18787 18801 19148
intro 19149
dne 19150
intro 19151
mp 1154 2722 2722
intro 19153
intro 19154
mp 1156 2722 19155
intro 19156
dne 19157
mp 1154 19152 19158
intro 19159
mp 1104 2722 2722
intro 19161
intro 19162
mp 1156 2722 19163
intro 19164
dne 19165
mp 1104 19160 19166
intro 19167
mp 1157 2722 2722
intro 19169
intro 19170
mp 1159 2722 19171
intro 19172
dne 19173
mp 1157 19168 19174
intro 19175
mp 977 2722 2722
intro 19177
intro 19178
mp 1159 2722 19179
intro 19180
dne 19181
mp 977 19176 19182
intro 19183
mp 1160 19184 2722
mp 18771 2722 19185
intro 19186
gen 19187
mp 1162 2722 19188
intro 19189
dne 19190
mp 18764 2722 19191
intro 19192
gen 19193
mp 1165 2722 19194
intro 19195
dne 19196
intro 19197
gen 19198
gen 19199
mp 1211 18763 19200
intro 19201
imp 1166 89
all 19203
imp 19204 89
imp 1141 19205
all 19206
imp 1028 89
all 19208
imp 19209 89
ind 1141
spec 19208 51 2722
mp 1042 19212 2722
intro 19213
mp 19210 19211 19214
imp 1276 89
all 19216
imp 19217 89
spec 19216 58 2722
* 578 112
s 19220
+ 19221 1
= 19222 1251
imp 19223 89
all 19224
imp 19225 89
+ 1256 19220
= 17 19227
imp 19228 89
all 19229
imp 19230 89
imp 19231 89
imp 19226 19232
imp 19233 89
imp 19234 89
imp 1248 19235
imp 19236 89
imp 19237 89
imp 977 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
imp 1200 19246
spec 1137 5 2722
spec 19247 1 19248
mp 1097 19249 2722
mp 1135 19219 19250
intro 19251
mp 19218 2722 19252
intro 19253
gen 19254
mp 1140 2722 19255
intro 19256
dne 19257
intro 19258
gen 19259
mp 19207 19215 19260
mp 1142 19202 19261
intro 19262
* 893 379
s 19264
+ 19265 1
= 19266 18506
imp 19267 89
all 19268
imp 19269 89
+ 18511 19264
= 17 19271
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
imp 19270 19276
imp 19277 89
imp 19278 89
imp 18504 19279
imp 19280 89
imp 19281 89
imp 977 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
all 19288
imp 19289 89
= 7 396
imp 19291 89
all 19292
imp 19293 89
* 1 396
+ 19295 5
= 527 19296
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 19294 19301
imp 19302 89
imp 19303 340
imp 18501 19304
all 19305
all 19306
imp 19307 89
imp 19278 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 543 340
imp 7224 19316
all 19317
all 19318
imp 19319 89
imp 18593 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
all 19326
imp 19327 89
* 298 17
= 798 707
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
imp 704 19334
imp 19335 89
imp 19336 340
imp 698 19337
all 19338
all 19339
imp 19340 89
imp 694 19341
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
all 19347
imp 19348 89
all 19349
all 19350
spec 730 5 2722
spec 19351 1 19352
spec 728 298 19353
spec 19328 19329 19354
* 1241 527
s 19356
+ 19357 1
= 19358 7229
imp 19359 89
all 19360
imp 19361 89
+ 7234 19356
= 17 19363
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 19362 19368
imp 19369 89
imp 19370 89
imp 7227 19371
imp 19372 89
imp 19373 89
imp 977 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
* 808 534
s 19383
+ 19384 1
= 19385 1544
imp 19386 89
all 19387
imp 19388 89
+ 1549 19383
= 17 19390
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
imp 19389 19395
imp 19396 89
imp 19397 89
imp 1541 19398
imp 19399 89
imp 19400 89
imp 977 19401
imp 19402 89
imp 19403 89
all 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
= 112 970
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
imp 968 19414
imp 19415 89
= 379 993
imp 19417 89
all 19418
imp 19419 89
imp 19420 89
imp 991 19421
imp 19422 89
imp 18794 19423
imp 7224 19424
all 19425
all 19426
= 112 19363
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 19362 19432
imp 19433 89
imp 19434 89
imp 19427 19435
imp 19436 89
imp 19437 89
imp 19416 19438
imp 19439 89
imp 19440 89
all 19441
imp 19442 89
spec 19407 5 2722
spec 19441 1 2722
s 12133
= 733 19446
imp 19447 89
all 19448
imp 19449 89
* 1 19446
+ 19451 51
= 127 19452
imp 19453 89
all 19454
imp 19455 89
imp 19456 89
imp 19450 19457
imp 19458 89
= 231 893
imp 19460 89
all 19461
imp 19462 89
s 17924
= 7 19464
imp 19465 89
all 19466
imp 19467 89
* 1 19464
+ 19469 5
= 379 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19468 19475
imp 19476 89
= 7 18857
imp 19478 89
all 19479
imp 19480 89
+ 18862 5
= 112 19482
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
imp 19481 19487
imp 19488 89
imp 19477 19489
imp 3520 19490
spec 19306 0 2722
spec 19491 51 19492
spec 235 379 2722
mp 19463 19493 19494
mp 19459 19495 2722
mp 977 2722 19496
= 5 534
imp 19498 89
* 985 379
s 19500
= 984 19501
imp 19502 89
all 19503
imp 19504 89
* 1 19501
+ 19506 982
= 527 19507
imp 19508 89
all 19509
imp 19510 89
imp 19511 89
imp 19505 19512
imp 19513 89
= 7378 808
imp 19515 89
all 19516
imp 19517 89
= 2583 1368
imp 19519 89
all 19520
imp 19521 89
* 2582 527
s 19523
= 7 19524
imp 19525 89
all 19526
imp 19527 89
* 1 19524
+ 19529 5
= 534 19530
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
imp 19528 19535
imp 19536 89
* 2582 127
s 19538
= 7 19539
imp 19540 89
all 19541
imp 19542 89
* 1 19539
+ 19544 5
= 379 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
imp 19543 19550
imp 19551 89
imp 19537 19552
imp 19522 19553
imp 714 19303
imp 1538 19555
all 19556
spec 19557 6 2722
spec 19554 58 19558
= 2583 6
imp 19560 89
all 19561
imp 19562 89
imp 15425 19563
spec 175 6 2722
spec 19564 534 19565
mp 1433 19566 2722
mp 19518 19559 19567
= 680 798
imp 19569 89
all 19570
imp 19571 89
* 298 527
s 19573
= 7 19574
imp 19575 89
all 19576
imp 19577 89
* 1 19574
+ 19579 5
= 534 19580
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
imp 19578 19585
imp 19586 89
= 18910 19524
imp 19588 89
all 19589
imp 19590 89
+ 19529 14863
= 534 19592
imp 19593 89
all 19594
imp 19595 89
imp 19596 89
imp 19591 19597
imp 19598 89
imp 19587 19599
imp 19572 19600
* 985 534
s 19602
= 984 19603
imp 19604 89
all 19605
imp 19606 89
* 1 19603
+ 19608 982
= 705 19609
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19607 19614
imp 19615 89
imp 714 19616
imp 1399 19617
all 19618
spec 19619 5 2722
spec 19601 1 19620
mp 1433 19621 2722
all 19557
imp 2322 1058
all 19624
all 19625
= 680 1368
imp 19627 89
all 19628
imp 19629 89
imp 639 19587
imp 19630 19631
imp 19626 19632
imp 16433 714
imp 2027 19634
all 19635
all 19636
imp 19303 714
imp 1538 19638
imp 19637 19639
all 19640
* 168 812
s 19642
= 7 19643
imp 19644 89
all 19645
imp 19646 89
* 1 19643
+ 19648 5
= 819 19649
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
imp 19647 19654
imp 19655 89
imp 19656 1057
imp 526 19657
all 19658
all 19659
imp 543 1057
imp 1065 19661
imp 19660 19662
all 19663
all 19664
= 812 536
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
imp 533 19670
imp 19671 89
imp 17677 19672
imp 526 19673
all 19674
all 19675
= 705 658
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
imp 656 19681
imp 19682 89
imp 19683 16433
imp 1065 19684
imp 19676 19685
all 19686
all 19687
all 19688
imp 3342 543
imp 526 19690
all 19691
all 19692
imp 1072 19656
imp 1065 19694
imp 19693 19695
all 19696
all 19697
all 19698
all 19699
= 1719 1050
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
imp 1048 19705
imp 19706 89
imp 19707 543
imp 526 19708
all 19709
all 19710
= 1727 536
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 533 19716
imp 19717 89
imp 1072 19718
imp 1065 19719
imp 19711 19720
all 19721
all 19722
all 19723
all 19724
all 19725
spec 1081 379 2722
spec 19726 127 19727
spec 19700 112 19728
spec 19689 17 19729
spec 19665 1241 19730
spec 19641 5 19731
spec 19633 1 19732
mp 19623 19733 2722
mp 18501 19734 2722
mp 340 19735 2722
mp 19303 19622 19736
mp 19514 19568 19737
intro 19738
= 25 705
imp 19740 89
all 19741
imp 19742 89
imp 8956 89
imp 19744 15425
imp 121 19745
spec 210 5 2722
spec 19746 534 19747
= 680 6
imp 19749 89
all 19750
imp 19751 89
imp 19752 121
spec 267 5 2722
spec 19753 534 19754
mp 18501 19755 2722
mp 19743 19748 19756
mp 19499 19757 2722
mp 1433 19739 19758
mp 1000 2722 19759
intro 19760
* 6 17
s 19762
+ 19763 1
* 2736 127
s 19765
= 19764 19766
imp 19767 89
all 19768
imp 19769 89
* 1 19766
+ 19771 19762
= 379 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19770 19777
imp 19778 89
subst 2925 5 534 2722 2956
+ 1370 1
* 2326 127
s 19782
= 19781 19783
imp 19784 89
all 19785
imp 19786 89
* 1 19783
+ 19788 1369
= 379 19789
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
imp 19787 19794
imp 19795 89
= 7 11064
imp 19797 89
all 19798
imp 19799 89
* 1 11064
+ 19801 5
= 127 19802
imp 19803 89
all 19804
imp 19805 89
imp 19806 89
imp 19800 19807
imp 19808 89
= 1668 11064
imp 19810 89
all 19811
imp 19812 89
+ 19801 534
= 127 19814
imp 19815 89
all 19816
imp 19817 89
imp 19818 89
imp 19813 19819
imp 19820 89
= 5305 11091
imp 19822 89
all 19823
imp 19824 89
* 1 11091
+ 19826 705
= 379 19827
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
imp 19825 19832
imp 19833 89
= 7 11091
imp 19835 89
all 19836
imp 19837 89
+ 19826 5
= 379 19839
imp 19840 89
all 19841
imp 19842 89
imp 19843 89
imp 19838 19844
imp 19845 89
imp 19846 14676
imp 19834 19847
= 169 11118
imp 19849 89
all 19850
imp 19851 89
* 1 11118
+ 19853 17
= 527 19854
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 19852 19859
imp 19860 89
= 7 11118
imp 19862 89
all 19863
imp 19864 89
+ 19853 5
= 527 19866
imp 19867 89
all 19868
imp 19869 89
imp 19870 89
imp 19865 19871
imp 19872 89
imp 19873 104
imp 19861 19874
all 19875
= 169 19574
imp 19877 89
all 19878
imp 19879 89
+ 19579 17
= 534 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
imp 19880 19886
imp 19887 89
imp 19587 104
imp 19888 19889
all 19890
all 19891
= 705 477
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 475 19897
imp 19898 89
= 705 632
imp 19900 89
all 19901
imp 19902 89
imp 19903 89
imp 631 19904
imp 19905 89
imp 19906 104
imp 19899 19907
all 19908
all 19909
all 19910
spec 645 112 2722
spec 19911 17 19912
spec 19892 534 19913
spec 19876 527 19914
spec 19848 1 19915
* 808 379
s 19917
= 1668 19918
imp 19919 89
all 19920
imp 19921 89
* 1 19918
+ 19923 534
= 527 19924
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 19922 19929
imp 19930 89
= 5305 808
imp 19932 89
all 19933
imp 19934 89
= 5320 1368
imp 19936 89
all 19937
imp 19938 89
* 1368 527
s 19940
= 7 19941
imp 19942 89
all 19943
imp 19944 89
* 1 19941
+ 19946 5
= 534 19947
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
imp 19945 19952
imp 19953 89
imp 19954 19846
imp 19939 19955
spec 19557 534 2722
spec 19956 527 19957
spec 92 1241 2722
mp 19935 19958 19959
mp 19931 19960 2722
mp 19821 19916 19961
= 169 440
imp 19963 89
all 19964
imp 19965 89
* 1 440
+ 19967 17
= 379 19968
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 19966 19973
imp 19974 89
subst 19975 5 534 2722 2722
mp 19809 19962 19976
subst 19796 527 1 19977 2722
subst 19779 534 5 19780 19978
mp 1000 2722 19979
intro 19980
mp 19499 19761 19981
intro 19982
dne 19983
intro 19984
intro 19985
gen 19986
gen 19987
mp 18504 2722 19988
mp 19278 19989 2722
intro 19990
mp 19281 19497 19991
intro 19992
mp 19284 19445 19993
intro 19994
mp 19443 19444 19995
intro 19996
intro 19997
mp 19307 2722 2722
intro 19999
intro 20000
mp 19309 2722 20001
intro 20002
dne 20003
mp 19307 19998 20004
intro 20005
mp 19278 2722 2722
intro 20007
intro 20008
mp 19309 2722 20009
intro 20010
dne 20011
mp 19278 20006 20012
intro 20013
mp 19310 20014 2722
mp 19409 2722 20015
intro 20016
gen 20017
mp 19312 2722 20018
intro 20019
dne 20020
mp 19382 2722 20021
intro 20022
gen 20023
mp 19315 19355 20024
intro 20025
dne 20026
intro 20027
mp 694 2722 2722
intro 20029
intro 20030
mp 1087 2722 20031
intro 20032
dne 20033
mp 694 20028 20034
intro 20035
mp 1085 2722 2722
intro 20037
intro 20038
mp 1087 2722 20039
intro 20040
dne 20041
mp 1085 20036 20042
intro 20043
mp 1088 2722 2722
intro 20045
intro 20046
mp 1090 2722 20047
intro 20048
dne 20049
mp 1088 20044 20050
intro 20051
mp 1090 2722 19179
intro 20053
dne 20054
mp 977 20052 20055
intro 20056
mp 1091 20057 2722
mp 19290 2722 20058
intro 20059
gen 20060
mp 1093 2722 20061
intro 20062
dne 20063
mp 18497 2722 20064
intro 20065
gen 20066
mp 1096 2722 20067
intro 20068
dne 20069
intro 20070
gen 20071
gen 20072
mp 1138 19263 20073
intro 20074
* 298 534
s 20076
= 7 20077
imp 20078 89
all 20079
imp 20080 89
* 1 20077
+ 20082 5
= 705 20083
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
imp 20081 20088
imp 20089 89
imp 20090 89
all 20091
imp 1057 89
all 20093
imp 20094 89
= 812 333
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 322 20100
imp 20101 89
imp 20102 89
all 20103
imp 20104 89
all 20105
spec 350 527 2722
spec 20106 379 20107
spec 20095 5 20108
= 169 20077
imp 20110 89
all 20111
imp 20112 89
+ 20082 17
= 705 20114
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
imp 20113 20119
imp 20120 89
* 576 705
s 20122
= 7 20123
imp 20124 89
all 20125
imp 20126 89
* 1 20123
+ 20128 5
= 798 20129
imp 20130 89
all 20131
imp 20132 89
imp 20133 89
imp 20127 20134
imp 20135 89
* 576 527
s 20137
= 169 20138
imp 20139 89
all 20140
imp 20141 89
* 1 20138
+ 20143 17
= 534 20144
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
imp 20142 20149
imp 20150 89
= 7 20138
imp 20152 89
all 20153
imp 20154 89
+ 20143 5
= 534 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20155 20161
imp 20162 89
imp 20163 104
imp 20151 20164
* 578 534
s 20166
= 169 20167
imp 20168 89
all 20169
imp 20170 89
* 1 20167
+ 20172 17
= 705 20173
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 20171 20178
imp 20179 89
= 7 20167
imp 20181 89
all 20182
imp 20183 89
+ 20172 5
= 705 20185
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
imp 20184 20190
imp 20191 89
imp 20192 104
imp 20180 20193
all 20194
* 298 705
s 20196
= 169 20197
imp 20198 89
all 20199
imp 20200 89
* 1 20197
+ 20202 17
= 798 20203
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
imp 20201 20208
imp 20209 89
= 7 20197
imp 20211 89
all 20212
imp 20213 89
+ 20202 5
= 798 20215
imp 20216 89
all 20217
imp 20218 89
imp 20219 89
imp 20214 20220
imp 20221 89
imp 20222 104
imp 20210 20223
all 20224
all 20225
= 812 477
imp 20227 89
all 20228
imp 20229 89
imp 20230 89
imp 475 20231
imp 20232 89
= 812 632
imp 20234 89
all 20235
imp 20236 89
imp 20237 89
imp 631 20238
imp 20239 89
imp 20240 104
imp 20233 20241
all 20242
all 20243
all 20244
spec 645 379 2722
spec 20245 127 20246
spec 20226 17 20247
spec 20195 1 20248
spec 20165 5 20249
imp 20136 20163
imp 2021 20251
imp 698 19634
all 20253
spec 20254 17 2722
spec 20252 1 20255
mp 2316 20256 2722
mp 20090 20257 2722
mp 18909 20250 20258
mp 19068 20259 2722
subst 20136 1 5 20260 2722
mp 20121 2722 20261
intro 20262
gen 20263
mp 20092 20109 20264
intro 20265
dne 20266
intro 20267
intro 20268
intro 20269
gen 20270
gen 20271
gen 20272
gen 20273
gen 20274
gen 20275
gen 20276
mp 1082 20075 20277
intro 20278
= 51 970
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
imp 968 20284
imp 20285 89
= 51 333
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 322 20291
imp 20292 89
= 51 993
imp 20294 89
all 20295
imp 20296 89
imp 20297 89
imp 991 20298
imp 20299 89
imp 20293 20300
imp 981 20301
all 20302
all 20303
imp 20286 89
imp 20304 20305
imp 20306 89
imp 20307 89
imp 20286 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
spec 1040 51 2722
s 5546
= 733 20315
imp 20316 89
all 20317
imp 20318 89
* 1 20315
+ 20320 51
= 51 20321
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20319 20326
imp 20327 89
* 168 51
s 20329
= 7 20330
imp 20331 89
all 20332
imp 20333 89
* 1 20330
+ 20335 5
= 51 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20334 20341
imp 20342 89
* 985 51
s 20344
= 984 20345
imp 20346 89
all 20347
imp 20348 89
* 1 20345
+ 20350 982
= 51 20351
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 20349 20356
imp 20357 89
imp 20343 20358
imp 981 20359
all 20360
all 20361
imp 20328 89
imp 20362 20363
imp 20364 89
imp 20365 89
imp 20328 20366
imp 20367 89
spec 20311 51 2722
+ 732 0
= 20370 20315
spec 20317 0 2722
= 20370 1
+ 51 51
= 1 20315
= 20315 1
= 1 20374
= 20374 1
s 16530
= 20379 193
refl 20379
law 20381
subst 20380 16530 51 9123 20382
addS 51 0
law 20384
subst 20378 20379 732 20383 20385
refl 20374
law 20387
subst 20377 20374 732 20386 20388
= 20315 193
refl 20315
law 20391
subst 20390 5546 51 5561 20392
subst 20376 732 20374 20389 20393
subst 20375 20315 20374 20394 20392
+ 20374 0
add0 20374
law 20397
= 20370 7442
refl 20370
law 20400
subst 20399 732 20374 20389 20401
subst 20373 20396 20374 20398 20402
subst 20373 20374 20315 20395 20403
mp 20371 20372 20404
intro 20405
mp 20319 2722 20406
* 0 20315
+ 20408 51
= 51 20409
spec 20323 0 2722
= 1 20409
= 20409 1
= 20409 7436
= 20408 1
* 0 20374
spec 49 20374 2722
= 20408 48
refl 20408
law 20419
subst 20418 20315 20374 20394 20420
subst 20415 20416 0 20417 20421
refl 20409
law 20423
subst 20414 20408 0 20422 20424
subst 20413 16538 51 16539 20425
subst 20412 20409 51 20426 20424
mp 20410 20411 20427
intro 20428
mp 20325 20407 20429
intro 20430
mp 20328 2722 20431
imp 97 15425
imp 7526 20433
spec 15430 0 15431
spec 20434 5 20435
mp 981 20436 2722
spec 97 5 2722
mp 7466 20437 20438
mp 1507 15421 20439
intro 20440
dne 20441
intro 20442
intro 20443
gen 20444
gen 20445
mp 20362 2722 20446
mp 20328 20447 20431
intro 20448
mp 20365 20432 20449
intro 20450
mp 20368 20369 20451
intro 20452
mp 20313 20314 20453
intro 20454
mp 1042 20279 20455
intro 20456
= 17 51
= 577 18857
imp 20459 89
all 20460
imp 20461 89
+ 18862 127
= 112 20463
imp 20464 89
all 20465
imp 20466 89
imp 20467 89
imp 20462 20468
imp 20469 89
imp 19489 6486
imp 20470 20471
= 169 19446
imp 20473 89
all 20474
imp 20475 89
+ 19451 17
= 127 20477
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
imp 20476 20482
imp 20483 89
= 7 19446
imp 20485 89
all 20486
imp 20487 89
+ 19451 5
= 127 20489
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
imp 20488 20494
imp 20495 89
imp 20496 104
imp 20484 20497
all 20498
= 527 477
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
imp 475 20504
imp 20505 89
= 527 632
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
imp 631 20511
imp 20512 89
imp 20513 104
imp 20506 20514
all 20515
all 20516
all 20517
spec 645 5 2722
spec 20518 1 20519
spec 643 0 20520
spec 20499 17 20521
spec 20472 51 20522
mp 1016 20523 2722
mp 977 20524 2722
intro 20525
mp 1016 2722 2722
intro 20527
intro 20528
mp 1018 2722 20529
intro 20530
dne 20531
mp 1016 20526 20532
intro 20533
mp 1004 2722 2722
intro 20535
intro 20536
mp 1018 2722 20537
intro 20538
dne 20539
mp 1004 20534 20540
intro 20541
mp 1019 2722 2722
intro 20543
intro 20544
mp 1021 2722 20545
intro 20546
dne 20547
mp 1019 20542 20548
intro 20549
mp 1021 2722 19179
intro 20551
dne 20552
mp 977 20550 20553
intro 20554
mp 1022 20555 2722
mp 20458 2722 20556
intro 20557
gen 20558
mp 1024 2722 20559
intro 20560
dne 20561
mp 1283 2722 20562
intro 20563
gen 20564
mp 1027 2722 20565
intro 20566
dne 20567
intro 20568
gen 20569
mp 1030 20457 20570
intro 20571
+ 1323 168
s 20573
* 20574 534
s 20575
= 7 20576
imp 20577 89
all 20578
imp 20579 89
* 1 20576
+ 20581 5
= 705 20582
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
imp 20580 20587
imp 20588 89
imp 20589 947
all 20590
imp 2745 20591
imp 776 20592
imp 951 20593
all 20594
= 7 15719
imp 20596 89
all 20597
imp 20598 89
+ 15724 5
= 534 20600
imp 20601 89
all 20602
imp 20603 89
imp 20604 89
imp 20599 20605
imp 20606 89
imp 20607 947
all 20608
imp 2844 20609
imp 15078 20610
ind 951
= 169 15736
imp 20613 89
all 20614
imp 20615 89
+ 15741 17
= 705 20617
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
imp 20616 20622
imp 20623 89
= 7 15736
imp 20625 89
all 20626
imp 20627 89
+ 15741 5
= 705 20629
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
imp 20628 20634
imp 20635 89
imp 20636 104
imp 20624 20637
= 169 15883
imp 20639 89
all 20640
imp 20641 89
+ 15888 17
= 798 20643
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 20642 20648
imp 20649 89
= 7 15883
imp 20651 89
all 20652
imp 20653 89
+ 15888 5
= 798 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
imp 20654 20660
imp 20661 89
imp 20662 104
imp 20650 20663
all 20664
* 298 798
s 20666
= 169 20667
imp 20668 89
all 20669
imp 20670 89
* 1 20667
+ 20672 17
= 812 20673
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 20671 20678
imp 20679 89
= 7 20667
imp 20681 89
all 20682
imp 20683 89
+ 20672 5
= 812 20685
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 20684 20690
imp 20691 89
imp 20692 104
imp 20680 20693
all 20694
all 20695
= 819 477
imp 20697 89
all 20698
imp 20699 89
imp 20700 89
imp 475 20701
imp 20702 89
= 819 632
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 631 20708
imp 20709 89
imp 20710 104
imp 20703 20711
all 20712
all 20713
all 20714
spec 645 527 2722
spec 20715 379 20716
spec 20696 735 20717
spec 20665 1 20718
spec 20638 51 20719
mp 20607 20720 2722
mp 15732 20721 2722
intro 20722
gen 20723
intro 20724
intro 20725
mp 20611 20612 20726
+ 894 298
s 20728
* 20729 705
s 20730
= 7 20731
imp 20732 89
all 20733
imp 20734 89
* 1 20731
+ 20736 5
= 798 20737
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 20735 20742
imp 20743 89
imp 20744 89
all 20745
* 5 576
+ 20747 6
spec 16436 20748 16450
* 127 1241
+ 20750 127
s 20751
* 20752 798
s 20753
= 7 20754
imp 20755 89
all 20756
imp 20757 89
* 1 20754
+ 20759 5
= 812 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20758 20765
imp 20766 89
imp 20767 89
all 20768
imp 19656 89
all 20770
imp 20771 89
= 1727 333
imp 20773 89
all 20774
imp 20775 89
imp 20776 89
imp 322 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
all 20782
spec 350 705 2722
spec 20783 534 20784
spec 20772 930 20785
* 127 298
+ 13254 20787
* 20788 5
+ 20789 1
* 379 576
+ 847 20791
* 20792 1
+ 20793 5
= 20794 51
+ 20750 576
s 20796
* 20797 798
s 20798
= 169 20799
imp 20800 89
all 20801
imp 20802 89
* 1 20799
+ 20804 17
= 812 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20803 20810
imp 20811 89
= 577 576
imp 20813 89
all 20814
imp 20815 89
= 577 534
imp 20817 89
all 20818
imp 20819 89
= 797 705
imp 20821 89
all 20822
imp 20823 89
+ 809 578
s 20825
* 20826 812
s 20827
= 7 20828
imp 20829 89
all 20830
imp 20831 89
* 1 20828
+ 20833 5
= 819 20834
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
imp 20832 20839
imp 20840 89
imp 20841 191
imp 19101 20842
imp 20824 20843
= 25 798
imp 20845 89
all 20846
imp 20847 89
* 527 1368
+ 20849 17
s 20850
* 20851 819
s 20852
= 7 20853
imp 20854 89
all 20855
imp 20856 89
* 1 20853
+ 20858 5
= 1727 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
imp 20857 20864
imp 20865 89
imp 20866 191
imp 7904 20867
imp 20848 20868
all 20869
= 25 812
imp 20871 89
all 20872
imp 20873 89
* 112 1534
+ 20875 17
s 20876
* 20877 1727
s 20878
= 7 20879
imp 20880 89
all 20881
imp 20882 89
* 1 20879
+ 20884 5
= 1690 20885
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
imp 20883 20890
imp 20891 89
imp 20892 191
imp 892 20893
imp 20874 20894
all 20895
all 20896
imp 16161 20897
* 819 379
+ 20899 18299
* 20900 17
+ 20901 5
s 20902
+ 20903 1
= 20904 17337
imp 20905 89
all 20906
imp 20907 89
+ 17342 20902
= 1682 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20908 20914
imp 20915 89
imp 17332 20916
imp 17315 20917
imp 807 20918
imp 17297 20919
imp 16102 20920
all 20921
all 20922
all 20923
all 20924
all 20925
+ 17253 0
s 20927
* 20928 812
s 20929
= 733 20930
imp 20931 89
all 20932
imp 20933 89
* 1 20930
+ 20935 51
= 819 20936
imp 20937 89
all 20938
imp 20939 89
imp 20940 89
imp 20934 20941
imp 20942 89
* 0 1368
+ 20944 5
s 20945
* 20946 819
s 20947
= 231 20948
imp 20949 89
all 20950
imp 20951 89
* 1 20948
+ 20953 0
= 1727 20954
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
imp 20952 20959
imp 20960 89
imp 16161 20961
imp 244 20962
all 20963
all 18430
+ 18369 847
* 20966 17
+ 20967 5
s 20968
+ 20969 1
= 20970 18380
imp 20971 89
all 20972
imp 20973 89
+ 18385 20968
= 3638 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20974 20980
imp 20981 89
imp 18368 20982
imp 18351 20983
imp 807 20984
imp 18333 20985
imp 17398 20986
all 20987
all 20988
all 20989
all 20990
all 20991
= 25 819
imp 20993 89
all 20994
imp 20995 89
* 112 1921
+ 20997 17
s 20998
* 20999 1690
s 21000
= 7 21001
imp 21002 89
all 21003
imp 21004 89
* 1 21001
+ 21006 5
= 1719 21007
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
imp 21005 21012
imp 21013 89
imp 21014 191
imp 892 21015
imp 20996 21016
all 21017
all 21018
imp 17408 21019
all 21020
imp 20992 21021
imp 20965 21022
imp 20964 21023
imp 20943 21024
+ 20944 0
s 21026
* 21027 819
s 21028
= 733 21029
imp 21030 89
all 21031
imp 21032 89
* 1 21029
+ 21034 51
= 1727 21035
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
imp 21033 21040
imp 21041 89
+ 4577 5
s 21043
* 21044 1727
s 21045
= 231 21046
imp 21047 89
all 21048
imp 21049 89
* 1 21046
+ 21051 0
= 1690 21052
imp 21053 89
all 21054
imp 21055 89
imp 21056 89
imp 21050 21057
imp 21058 89
imp 17408 21059
imp 244 21060
all 21061
= 7 819
imp 21063 89
all 21064
imp 21065 89
* 6 1534
+ 21067 0
s 21068
* 21069 1727
s 21070
= 231 21071
imp 21072 89
all 21073
imp 21074 89
* 1 21071
+ 21076 0
= 1690 21077
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 21075 21082
imp 21083 89
imp 21066 21084
all 21085
= 797 1682
imp 21087 89
all 21088
imp 21089 89
* 379 3245
+ 21091 127
s 21092
* 21093 3638
s 21094
= 169 21095
imp 21096 89
all 21097
imp 21098 89
* 1 21095
+ 21100 17
= 3823 21101
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
imp 21099 21106
imp 21107 89
+ 21091 112
s 21109
* 21110 3638
s 21111
= 7 21112
imp 21113 89
all 21114
imp 21115 89
* 1 21112
+ 21117 5
= 3823 21118
imp 21119 89
all 21120
imp 21121 89
imp 21122 89
imp 21116 21123
imp 21124 89
* 578 3245
+ 21126 127
s 21127
* 21128 3638
s 21129
= 852 21130
imp 21131 89
all 21132
imp 21133 89
* 1 21130
+ 21135 850
= 3823 21136
imp 21137 89
all 21138
imp 21139 89
imp 21140 89
imp 21134 21141
imp 21142 89
imp 21125 21143
imp 21108 21144
imp 807 21145
imp 6275 21146
imp 21090 21147
all 21148
all 21149
all 21150
all 21151
all 21152
= 25 1727
imp 21154 89
all 21155
imp 21156 89
* 112 1728
+ 21158 17
s 21159
* 21160 1719
s 21161
= 7 21162
imp 21163 89
all 21164
imp 21165 89
* 1 21162
+ 21167 5
= 1682 21168
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
imp 21166 21173
imp 21174 89
imp 21175 191
imp 892 21176
imp 21157 21177
all 21178
all 21179
imp 4431 21180
all 21181
imp 21153 21182
imp 21086 21183
imp 21062 21184
imp 21042 21185
all 21186
* 736 1727
s 21188
= 733 21189
imp 21190 89
all 21191
imp 21192 89
* 1 21189
+ 21194 51
= 1690 21195
imp 21196 89
all 21197
imp 21198 89
imp 21199 89
imp 21193 21200
imp 21201 89
* 754 1690
s 21203
= 231 21204
imp 21205 89
all 21206
imp 21207 89
* 1 21204
+ 21209 0
= 1719 21210
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 21208 21215
imp 21216 89
imp 378 21217
imp 244 21218
all 21219
* 779 1690
s 21221
= 231 21222
imp 21223 89
all 21224
imp 21225 89
* 1 21222
+ 21227 0
= 1719 21228
imp 21229 89
all 21230
imp 21231 89
imp 21232 89
imp 21226 21233
imp 21234 89
imp 4535 21235
all 21236
* 811 3823
s 21238
= 169 21239
imp 21240 89
all 21241
imp 21242 89
* 1 21239
+ 21244 17
= 4008 21245
imp 21246 89
all 21247
imp 21248 89
imp 21249 89
imp 21243 21250
imp 21251 89
* 830 3823
s 21253
= 7 21254
imp 21255 89
all 21256
imp 21257 89
* 1 21254
+ 21259 5
= 4008 21260
imp 21261 89
all 21262
imp 21263 89
imp 21264 89
imp 21258 21265
imp 21266 89
* 855 3823
s 21268
= 852 21269
imp 21270 89
all 21271
imp 21272 89
* 1 21269
+ 21274 850
= 4008 21275
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
imp 21273 21280
imp 21281 89
imp 21267 21282
imp 21252 21283
imp 807 21284
imp 806 21285
imp 4457 21286
all 21287
all 21288
all 21289
all 21290
all 21291
* 896 1682
s 21293
= 7 21294
imp 21295 89
all 21296
imp 21297 89
* 1 21294
+ 21299 5
= 3638 21300
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 21298 21305
imp 21306 89
imp 21307 191
imp 892 21308
imp 888 21309
all 21310
all 21311
imp 4427 21312
all 21313
imp 21292 21314
imp 21237 21315
imp 21220 21316
imp 21202 21317
all 21318
all 21319
* 736 1690
s 21321
= 733 21322
imp 21323 89
all 21324
imp 21325 89
* 1 21322
+ 21327 51
= 1719 21328
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
imp 21326 21333
imp 21334 89
* 754 1719
s 21336
= 231 21337
imp 21338 89
all 21339
imp 21340 89
* 1 21337
+ 21342 0
= 1682 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 21341 21348
imp 21349 89
imp 378 21350
imp 244 21351
all 21352
* 779 1719
s 21354
= 231 21355
imp 21356 89
all 21357
imp 21358 89
* 1 21355
+ 21360 0
= 1682 21361
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 21359 21366
imp 21367 89
imp 776 21368
all 21369
* 811 4008
s 21371
= 169 21372
imp 21373 89
all 21374
imp 21375 89
* 1 21372
+ 21377 17
= 4184 21378
imp 21379 89
all 21380
imp 21381 89
imp 21382 89
imp 21376 21383
imp 21384 89
* 830 4008
s 21386
= 7 21387
imp 21388 89
all 21389
imp 21390 89
* 1 21387
+ 21392 5
= 4184 21393
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
imp 21391 21398
imp 21399 89
* 855 4008
s 21401
= 852 21402
imp 21403 89
all 21404
imp 21405 89
* 1 21402
+ 21407 850
= 4184 21408
imp 21409 89
all 21410
imp 21411 89
imp 21412 89
imp 21406 21413
imp 21414 89
imp 21400 21415
imp 21385 21416
imp 807 21417
imp 806 21418
imp 802 21419
all 21420
all 21421
all 21422
all 21423
all 21424
* 896 3638
s 21426
= 7 21427
imp 21428 89
all 21429
imp 21430 89
* 1 21427
+ 21432 5
= 3823 21433
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
imp 21431 21438
imp 21439 89
imp 21440 191
imp 892 21441
imp 888 21442
all 21443
all 21444
imp 884 21445
all 21446
imp 21425 21447
imp 21370 21448
imp 21353 21449
imp 21335 21450
all 21451
all 21452
all 21453
= 1682 744
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
imp 742 21459
imp 21460 89
= 3638 762
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
imp 760 21466
imp 21467 89
imp 378 21468
imp 244 21469
all 21470
= 3638 787
imp 21472 89
all 21473
imp 21474 89
imp 21475 89
imp 785 21476
imp 21477 89
imp 776 21478
all 21479
= 4844 821
imp 21481 89
all 21482
imp 21483 89
imp 21484 89
imp 818 21485
imp 21486 89
= 4844 838
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
imp 836 21492
imp 21493 89
= 4844 863
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
imp 861 21499
imp 21500 89
imp 21494 21501
imp 21487 21502
imp 807 21503
imp 806 21504
imp 802 21505
all 21506
all 21507
all 21508
all 21509
all 21510
= 4008 904
imp 21512 89
all 21513
imp 21514 89
imp 21515 89
imp 902 21516
imp 21517 89
imp 21518 191
imp 892 21519
imp 888 21520
all 21521
all 21522
imp 884 21523
all 21524
imp 21511 21525
imp 21480 21526
imp 21471 21527
imp 21461 21528
all 21529
all 21530
all 21531
all 21532
spec 927 798 2722
spec 21533 705 21534
spec 21454 534 21535
spec 21320 527 21536
spec 21187 379 21537
spec 21025 127 21538
mp 17252 21539 2722
mp 17273 21540 2722
mp 17293 21541 2722
mp 20926 21542 2722
spec 20898 112 21543
= 577 705
imp 21545 89
all 21546
imp 21547 89
= 128 576
imp 21549 89
all 21550
imp 21551 89
= 6643 578
imp 21553 89
all 21554
imp 21555 89
= 6643 5
imp 21557 89
all 21558
imp 21559 89
imp 8365 21560
imp 21556 21561
= 1675 17
imp 21563 89
all 21564
imp 21565 89
= 1675 5
imp 21567 89
all 21568
imp 21569 89
imp 108 21570
imp 21566 21571
all 21572
spec 125 112 2722
spec 21573 298 21574
spec 21562 534 21575
spec 102 112 2722
mp 21552 21576 21577
mp 21548 21578 2722
mp 806 21544 21579
spec 20870 298 21580
spec 20844 5 21581
mp 20820 21582 2722
spec 92 298 2722
mp 20816 21583 21584
mp 20812 21585 2722
subst 2925 5 0 21586 2956
* 20792 0
+ 21588 1
= 21589 51
+ 809 379
s 21591
* 21592 812
s 21593
= 7 21594
imp 21595 89
all 21596
imp 21597 89
* 1 21594
+ 21599 5
= 819 21600
imp 21601 89
all 21602
imp 21603 89
imp 21604 89
imp 21598 21605
imp 21606 89
imp 21607 947
= 128 534
imp 21609 89
all 21610
imp 21611 89
mp 806 2722 21579
spec 21562 527 21575
mp 21552 21614 21577
mp 20820 21615 2722
mp 21612 21613 21616
spec 21608 1 21617
mp 20767 21618 2722
subst 1302 1 51 21619 5343
+ 21588 51
= 21621 1
= 21621 7436
* 20788 0
= 21588 1
* 112 127
+ 12757 127
+ 21626 21627
* 21628 0
mul0 21628
law 21630
* 1 0
= 21588 21632
= 20792 1
+ 21626 127
+ 12757 21635
+ 12768 1
+ 12774 21637
+ 12774 1
+ 12768 21639
= 21638 21640
+ 12794 8
+ 12794 1
+ 5 21643
= 21642 21644
all 21645
spec 34 12757 2722
spec 21646 21626 21647
spec 21641 127 21648
+ 12757 20787
+ 12774 20791
= 21651 21639
= 20791 1
* 127 2453
* 379 7490
= 21655 1
+ 127 21626
spec 14402 21626 14403
+ 16458 14596
+ 16809 13868
= 21660 1
+ 127 14596
+ 379 13868
= 21663 6643
spec 17857 112 17858
refl 21662
law 21666
subst 21664 14596 21626 21665 21667
+ 1 13868
= 21660 21669
spec 53 127 2722
refl 21659
law 21672
subst 21670 16458 127 21671 21673
subst 21661 21662 21657 21668 21674
* 379 231
+ 16809 13301
= 21676 21677
* 527 8
+ 10806 9731
= 21679 21680
all 21681
spec 74 127 2722
spec 21682 51 21683
spec 21678 112 21684
subst 21656 21659 21657 21675 21685
subst 21656 21657 21635 21658 21686
= 20791 13301
= 576 1
= 128 4357
spec 15 112 2722
spec 21690 51 21691
= 1 17875
= 17875 1
= 17879 193
add0 112
law 21696
refl 16562
law 21698
subst 21695 9326 112 21697 21699
addS 112 0
law 21701
subst 21694 16562 298 21700 21702
refl 16558
law 21704
subst 21693 16558 298 21703 21705
subst 21689 16558 2453 21692 21706
refl 20787
law 21708
subst 21688 298 2453 21707 21709
subst 21653 21654 21635 21687 21710
refl 21650
law 21712
subst 21652 20787 21635 21711 21713
+ 1 20791
= 20792 21715
refl 20788
law 21717
subst 21716 13254 12757 13258 21718
subst 21634 21650 21636 21714 21719
subst 21634 21636 21628 21649 21720
refl 21624
law 21722
subst 21633 20788 21628 21721 21723
subst 21625 21629 0 21631 21724
+ 21624 51
refl 21726
law 21727
subst 21623 21624 0 21725 21728
subst 21622 16538 51 16539 21729
subst 21590 51 1 21620 21730
subst 20795 0 5 21587 21731
* 20792 17
+ 21733 5
s 21734
+ 21735 1
+ 3346 576
s 21737
* 21738 798
s 21739
= 21736 21740
imp 21741 89
all 21742
imp 21743 89
* 1 21740
+ 21745 21734
= 812 21746
imp 21747 89
all 21748
imp 21749 89
imp 21750 89
imp 21744 21751
imp 21752 89
= 680 21740
imp 21754 89
all 21755
imp 21756 89
+ 21745 112
= 812 21758
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 21757 21763
imp 21764 89
s 3401
* 21766 812
s 21767
= 577 21768
imp 21769 89
all 21770
imp 21771 89
* 1 21768
+ 21773 127
= 819 21774
imp 21775 89
all 21776
imp 21777 89
imp 21778 89
imp 21772 21779
imp 21780 89
= 7 21768
imp 21782 89
all 21783
imp 21784 89
+ 21773 5
= 819 21786
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
imp 21785 21791
imp 21792 89
imp 21793 6486
imp 21781 21794
+ 3308 893
s 21796
* 21797 819
s 21798
= 169 21799
imp 21800 89
all 21801
imp 21802 89
* 1 21799
+ 21804 17
= 1727 21805
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
imp 21803 21810
imp 21811 89
= 7 21799
imp 21813 89
all 21814
imp 21815 89
+ 21804 5
= 1727 21817
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
imp 21816 21822
imp 21823 89
imp 21824 104
imp 21812 21825
all 21826
* 298 1727
s 21828
= 169 21829
imp 21830 89
all 21831
imp 21832 89
* 1 21829
+ 21834 17
= 1690 21835
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
imp 21833 21840
imp 21841 89
= 7 21829
imp 21843 89
all 21844
imp 21845 89
+ 21834 5
= 1690 21847
imp 21848 89
all 21849
imp 21850 89
imp 21851 89
imp 21846 21852
imp 21853 89
imp 21854 104
imp 21842 21855
all 21856
all 21857
+ 1284 298
= 1719 477
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
imp 475 21864
imp 21865 89
= 1719 632
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
imp 631 21871
imp 21872 89
imp 21873 104
imp 21866 21874
all 21875
all 21876
all 21877
spec 645 798 2722
spec 21878 705 21879
spec 21858 21859 21880
spec 21827 17 21881
spec 21795 20790 21882
mp 21765 21883 2722
= 298 298
= 576 576
= 680 20828
imp 21887 89
all 21888
imp 21889 89
+ 20833 112
= 819 21891
imp 21892 89
all 21893
imp 21894 89
imp 21895 89
imp 21890 21896
imp 21897 89
* 527 578
+ 846 21899
* 21900 112
+ 21901 5
s 21902
+ 21903 1
= 21904 21768
imp 21905 89
all 21906
imp 21907 89
+ 21773 21902
= 819 21909
imp 21910 89
all 21911
imp 21912 89
imp 21913 89
imp 21908 21914
imp 21915 89
imp 21607 21916
imp 21898 21917
imp 21886 21918
imp 20824 21919
imp 802 21920
= 5970 812
imp 21922 89
all 21923
imp 21924 89
= 5970 798
imp 21926 89
all 21927
imp 21928 89
= 578 578
+ 20849 893
s 21931
* 21932 819
s 21933
= 169 21934
imp 21935 89
all 21936
imp 21937 89
* 1 21934
+ 21939 17
= 1727 21940
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 21938 21945
imp 21946 89
+ 20849 527
s 21948
* 21949 819
s 21950
= 7 21951
imp 21952 89
all 21953
imp 21954 89
* 1 21951
+ 21956 5
= 1727 21957
imp 21958 89
all 21959
imp 21960 89
imp 21961 89
imp 21955 21962
imp 21963 89
+ 5655 3419
* 21965 17
+ 21966 5
s 21967
+ 21968 1
= 21969 21799
imp 21970 89
all 21971
imp 21972 89
+ 21804 21967
= 1727 21974
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
imp 21973 21979
imp 21980 89
imp 21964 21981
imp 21947 21982
imp 21930 21983
imp 21929 21984
imp 21925 21985
all 21986
= 893 168
* 534 1534
+ 21989 1241
s 21990
* 21991 1727
s 21992
= 169 21993
imp 21994 89
all 21995
imp 21996 89
* 1 21993
+ 21998 17
= 1690 21999
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 21997 22004
imp 22005 89
+ 21989 112
s 22007
* 22008 1727
s 22009
= 7 22010
imp 22011 89
all 22012
imp 22013 89
* 1 22010
+ 22015 5
= 1690 22016
imp 22017 89
all 22018
imp 22019 89
imp 22020 89
imp 22014 22021
imp 22022 89
+ 5658 3424
* 22024 17
+ 22025 5
s 22026
+ 22027 1
= 22028 3367
imp 22029 89
all 22030
imp 22031 89
+ 3372 22026
= 1690 22033
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
imp 22032 22038
imp 22039 89
imp 22023 22040
imp 22006 22041
imp 21988 22042
imp 4419 22043
imp 4423 22044
all 22045
all 22046
= 5305 1727
imp 22048 89
all 22049
imp 22050 89
* 705 1921
+ 22052 127
s 22053
* 22054 1690
s 22055
= 169 22056
imp 22057 89
all 22058
imp 22059 89
* 1 22056
+ 22061 17
= 1719 22062
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
imp 22060 22067
imp 22068 89
+ 22052 112
s 22070
* 22071 1690
s 22072
= 7 22073
imp 22074 89
all 22075
imp 22076 89
* 1 22073
+ 22078 5
= 1719 22079
imp 22080 89
all 22081
imp 22082 89
imp 22083 89
imp 22077 22084
imp 22085 89
* 812 705
+ 22087 17036
* 22088 17
+ 22089 5
s 22090
+ 22091 1
+ 4397 127
s 22093
* 22094 1690
s 22095
= 22092 22096
imp 22097 89
all 22098
imp 22099 89
* 1 22096
+ 22101 22090
= 1719 22102
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 22100 22107
imp 22108 89
imp 22086 22109
imp 22069 22110
imp 807 22111
imp 15949 22112
imp 22051 22113
all 22114
all 22115
all 22116
spec 20925 112 2722
spec 22117 298 22118
spec 22047 112 22119
spec 21987 5 22120
spec 21921 1 22121
mp 21548 22122 2722
mp 20820 22123 2722
refl 298
law 22125
mp 21885 22124 22126
mp 20812 22127 2722
mp 20767 22128 2722
mp 21753 21884 22129
subst 6486 20790 51 21732 22130
mp 20458 2722 22131
intro 22132
gen 22133
mp 20769 20786 22134
intro 22135
dne 22136
mp 1283 2722 22137
intro 22138
gen 22139
mp 20746 20749 22140
intro 22141
dne 22142
intro 22143
gen 22144
intro 22145
intro 22146
intro 22147
gen 22148
mp 20595 20727 22149
intro 22150
intro 22151
intro 22152
intro 22153
gen 22154
gen 22155
gen 22156
gen 22157
gen 22158
gen 22159
mp 962 20572 22160
intro 22161
+ 1284 17
s 22163
* 22164 705
s 22165
= 7 22166
imp 22167 89
all 22168
imp 22169 89
* 1 22166
+ 22171 5
= 798 22172
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
imp 22170 22177
imp 22178 89
imp 22179 191
imp 7606 22180
imp 888 22181
all 22182
all 22183
imp 776 22184
imp 917 22185
all 22186
+ 15695 17
s 22188
* 22189 534
s 22190
= 7 22191
imp 22192 89
all 22193
imp 22194 89
* 1 22191
+ 22196 5
= 705 22197
imp 22198 89
all 22199
imp 22200 89
imp 22201 89
imp 22195 22202
imp 22203 89
imp 22204 191
imp 240 22205
imp 7804 22206
all 22207
all 22208
imp 15078 22209
ind 917
= 231 22191
imp 22212 89
all 22213
imp 22214 89
+ 22196 0
= 705 22216
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
imp 22215 22221
imp 22222 89
+ 15750 112
s 22224
* 22225 705
s 22226
= 169 22227
imp 22228 89
all 22229
imp 22230 89
* 1 22227
+ 22232 17
= 798 22233
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
imp 22231 22238
imp 22239 89
= 7 22227
imp 22241 89
all 22242
imp 22243 89
+ 22232 5
= 798 22245
imp 22246 89
all 22247
imp 22248 89
imp 22249 89
imp 22244 22250
imp 22251 89
imp 22252 104
imp 22240 22253
+ 15897 127
s 22255
* 22256 798
s 22257
= 169 22258
imp 22259 89
all 22260
imp 22261 89
* 1 22258
+ 22263 17
= 812 22264
imp 22265 89
all 22266
imp 22267 89
imp 22268 89
imp 22262 22269
imp 22270 89
= 7 22258
imp 22272 89
all 22273
imp 22274 89
+ 22263 5
= 812 22276
imp 22277 89
all 22278
imp 22279 89
imp 22280 89
imp 22275 22281
imp 22282 89
imp 22283 104
imp 22271 22284
all 22285
spec 3065 753 3088
spec 22286 1 22287
spec 22254 0 22288
mp 22204 22289 2722
spec 15769 5 2722
mp 240 22291 2722
mp 7804 22292 2722
mp 22223 22290 22293
intro 22294
intro 22295
intro 22296
gen 22297
gen 22298
intro 22299
mp 22210 22211 22300
= 17 193
imp 22302 89
all 22303
imp 1322 89
spec 198 5 2722
= 0 5
spec 9638 5 9639
= 231 2582
imp 22309 89
all 22310
imp 22311 89
= 231 1108
imp 22313 89
all 22314
imp 22315 89
imp 16510 244
imp 22316 22317
imp 108 244
imp 240 22319
all 22320
spec 125 51 2722
spec 22321 985 22322
spec 22318 5 22323
= 2 298
imp 22325 89
all 22326
imp 22327 89
imp 97 235
spec 175 0 2722
spec 22329 168 22330
spec 97 168 2722
mp 22328 22331 22332
mp 22312 22324 22333
mp 7606 22334 2722
mp 240 22308 22335
subst 2925 5 0 2722 2956
mp 22307 22336 22337
intro 22338
mp 22305 22306 22339
= 7 814
imp 22341 89
all 22342
imp 22343 89
+ 820 5
= 819 22345
imp 22346 89
all 22347
imp 22348 89
imp 22349 89
imp 22344 22350
imp 22351 89
imp 22352 89
all 22353
spec 17680 895 17693
+ 20849 112
s 22356
* 22357 819
s 22358
= 7 22359
imp 22360 89
all 22361
imp 22362 89
* 1 22359
+ 22364 5
= 1727 22365
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
imp 22363 22370
imp 22371 89
imp 22372 89
all 22373
+ 20750 5
spec 3345 22375 3360
* 848 5
+ 22377 1
+ 5655 846
* 22379 1
+ 22380 5
= 22381 0
+ 20849 379
s 22383
* 22384 819
s 22385
= 169 22386
imp 22387 89
all 22388
imp 22389 89
* 1 22386
+ 22391 17
= 1727 22392
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
imp 22390 22397
imp 22398 89
= 6643 798
imp 22400 89
all 22401
imp 22402 89
= 1675 812
imp 22404 89
all 22405
imp 22406 89
+ 21989 527
s 22408
* 22409 1727
s 22410
= 7 22411
imp 22412 89
all 22413
imp 22414 89
* 1 22411
+ 22416 5
= 1690 22417
imp 22418 89
all 22419
imp 22420 89
imp 22421 89
imp 22415 22422
imp 22423 89
imp 22424 191
imp 1672 22425
imp 22407 22426
= 5305 17
imp 22428 89
all 22429
imp 22430 89
+ 22052 17
s 22432
* 22433 1690
s 22434
= 7 22435
imp 22436 89
all 22437
imp 22438 89
* 1 22435
+ 22440 5
= 1719 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 22439 22446
imp 22447 89
imp 22448 191
imp 22431 22449
imp 20996 22450
all 22451
= 1675 893
imp 22453 89
all 22454
imp 22455 89
imp 17828 15261
imp 5462 22457
= 5463 17
imp 22459 89
all 22460
imp 22461 89
imp 108 5471
imp 22462 22463
all 22464
spec 125 379 2722
spec 22465 578 22466
spec 22458 798 22467
spec 102 379 2722
mp 22456 22468 22469
mp 21925 22470 2722
mp 22407 2722 22471
spec 22452 127 22472
spec 22427 5 22473
mp 22403 22474 2722
= 3434 5
imp 22476 89
all 22477
imp 22478 89
imp 22479 17828
imp 5304 22480
imp 108 5317
imp 22431 22482
all 22483
spec 125 578 2722
spec 22484 1249 22485
spec 22481 127 22486
= 1668 6
imp 22488 89
all 22489
imp 22490 89
imp 15261 22491
spec 175 379 2722
spec 22492 578 22493
mp 22456 22494 22469
mp 17818 22487 22495
mp 7935 22496 2722
mp 6641 22475 22497
mp 22399 22498 2722
subst 2925 5 0 22499 2956
* 22379 0
+ 22501 1
= 22502 0
= 113 798
imp 22504 89
all 22505
imp 22506 89
= 1668 127
imp 22508 89
all 22509
imp 22510 89
+ 21989 127
s 22512
* 22513 1727
s 22514
= 7 22515
imp 22516 89
all 22517
imp 22518 89
* 1 22515
+ 22520 5
= 1690 22521
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22519 22526
imp 22527 89
imp 22528 191
imp 22511 22529
imp 15779 22530
spec 22452 17 22472
spec 22531 1 22532
imp 8357 650
imp 21552 22534
= 6643 17
imp 22536 89
all 22537
imp 22538 89
imp 108 21560
imp 22539 22540
all 22541
spec 125 17 2722
spec 22542 168 22543
spec 22535 705 22544
mp 9203 22545 9217
subst 17408 127 168 2722 2722
mp 19572 22546 22547
mp 22507 22533 22548
= 3234 298
imp 22550 89
all 22551
imp 22552 89
= 3434 6
imp 22554 89
all 22555
imp 22556 89
imp 22557 17828
spec 267 578 2722
spec 22558 17 22559
subst 22479 127 168 2722 2722
mp 22553 22560 22561
mp 9018 22549 22562
mp 22372 22563 2722
subst 1302 1 0 22564 5343
+ 22501 0
= 22566 1
+ 0 0
= 22566 7442
* 848 0
= 22501 1
+ 12774 12794
* 22572 0
mul0 22572
law 22574
= 22501 21632
= 22379 1
+ 12794 12774
+ 5585 1
+ 1 5585
= 22579 22580
spec 15 12794 2722
spec 22581 12774 22582
+ 12794 847
+ 5585 846
= 22585 22579
refl 22584
law 22587
subst 22586 847 12774 13681 22588
+ 1 846
= 22379 22590
spec 5715 379 5716
refl 848
law 22593
subst 22591 846 12794 22592 22594
subst 22577 22584 22578 22589 22595
subst 22577 22578 22572 22583 22596
refl 22570
law 22598
subst 22576 848 22572 22597 22599
subst 22571 22573 0 22575 22600
+ 22570 0
refl 22602
law 22603
subst 22569 22570 0 22601 22604
subst 22567 22568 0 9223 22605
subst 22503 0 1 22565 22606
subst 22382 0 5 22500 22607
* 22379 17
+ 22609 5
s 22610
+ 22611 1
+ 3308 379
s 22613
* 22614 819
s 22615
= 22612 22616
imp 22617 89
all 22618
imp 22619 89
* 1 22616
+ 22621 22610
= 1727 22622
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
imp 22620 22627
imp 22628 89
= 577 22616
imp 22630 89
all 22631
imp 22632 89
+ 22621 127
= 1727 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 22633 22639
imp 22640 89
+ 3363 527
s 22642
* 22643 1727
s 22644
= 797 22645
imp 22646 89
all 22647
imp 22648 89
* 1 22645
+ 22650 379
= 1690 22651
imp 22652 89
all 22653
imp 22654 89
imp 22655 89
imp 22649 22656
imp 22657 89
= 7 22645
imp 22659 89
all 22660
imp 22661 89
+ 22650 5
= 1690 22663
imp 22664 89
all 22665
imp 22666 89
imp 22667 89
imp 22662 22668
imp 22669 89
imp 22670 9739
imp 22658 22671
+ 4397 534
s 22673
* 22674 1690
s 22675
= 169 22676
imp 22677 89
all 22678
imp 22679 89
* 1 22676
+ 22681 17
= 1719 22682
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
imp 22680 22687
imp 22688 89
= 7 22676
imp 22690 89
all 22691
imp 22692 89
+ 22681 5
= 1719 22694
imp 22695 89
all 22696
imp 22697 89
imp 22698 89
imp 22693 22699
imp 22700 89
imp 22701 104
imp 22689 22702
all 22703
* 298 1719
s 22705
= 169 22706
imp 22707 89
all 22708
imp 22709 89
* 1 22706
+ 22711 17
= 1682 22712
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 22710 22717
imp 22718 89
= 7 22706
imp 22720 89
all 22721
imp 22722 89
+ 22711 5
= 1682 22724
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
imp 22723 22729
imp 22730 89
imp 22731 104
imp 22719 22732
all 22733
all 22734
= 3638 477
imp 22736 89
all 22737
imp 22738 89
imp 22739 89
imp 475 22740
imp 22741 89
= 3638 632
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
imp 631 22747
imp 22748 89
imp 22749 104
imp 22742 22750
all 22751
all 22752
all 22753
spec 645 819 2722
spec 22754 812 22755
spec 22735 854 22756
spec 22704 112 22757
spec 22672 22378 22758
mp 22641 22759 2722
= 127 168
= 379 298
= 680 22411
imp 22763 89
all 22764
imp 22765 89
+ 22416 112
= 1690 22767
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
imp 22766 22772
imp 22773 89
+ 5658 5655
* 22775 112
+ 22776 5
s 22777
+ 22778 1
= 22779 22645
imp 22780 89
all 22781
imp 22782 89
+ 22650 22777
= 1690 22784
imp 22785 89
all 22786
imp 22787 89
imp 22788 89
imp 22783 22789
imp 22790 89
imp 22528 22791
imp 22774 22792
imp 22762 22793
imp 22407 22794
imp 4423 22795
= 5453 819
imp 22797 89
all 22798
imp 22799 89
= 527 576
+ 22052 534
s 22802
* 22803 1690
s 22804
= 169 22805
imp 22806 89
all 22807
imp 22808 89
* 1 22805
+ 22810 17
= 1719 22811
imp 22812 89
all 22813
imp 22814 89
imp 22815 89
imp 22809 22816
imp 22817 89
+ 22052 379
s 22819
* 22820 1690
s 22821
= 7 22822
imp 22823 89
all 22824
imp 22825 89
* 1 22822
+ 22827 5
= 1719 22828
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 22826 22833
imp 22834 89
+ 22087 5658
* 22836 17
+ 22837 5
s 22838
+ 22839 1
= 22840 22676
imp 22841 89
all 22842
imp 22843 89
+ 22681 22838
= 1719 22845
imp 22846 89
all 22847
imp 22848 89
imp 22849 89
imp 22844 22850
imp 22851 89
imp 22835 22852
imp 22818 22853
imp 22801 22854
imp 22800 22855
imp 22051 22856
all 22857
= 5320 1690
imp 22859 89
all 22860
imp 22861 89
= 5463 1727
imp 22863 89
all 22864
imp 22865 89
= 534 168
* 798 1728
+ 22868 705
s 22869
* 22870 1719
s 22871
= 169 22872
imp 22873 89
all 22874
imp 22875 89
* 1 22872
+ 22877 17
= 1682 22878
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22876 22883
imp 22884 89
+ 22868 112
s 22886
* 22887 1719
s 22888
= 7 22889
imp 22890 89
all 22891
imp 22892 89
* 1 22889
+ 22894 5
= 1682 22895
imp 22896 89
all 22897
imp 22898 89
imp 22899 89
imp 22893 22900
imp 22901 89
* 819 798
+ 22903 22087
* 22904 17
+ 22905 5
s 22906
+ 22907 1
+ 5432 705
s 22909
* 22910 1719
s 22911
= 22908 22912
imp 22913 89
all 22914
imp 22915 89
* 1 22912
+ 22917 22906
= 1682 22918
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
imp 22916 22923
imp 22924 89
imp 22902 22925
imp 22885 22926
imp 22867 22927
imp 22866 22928
imp 22862 22929
all 22930
all 22931
= 6195 1719
imp 22933 89
all 22934
imp 22935 89
* 812 1691
+ 22937 127
s 22938
* 22939 1682
s 22940
= 169 22941
imp 22942 89
all 22943
imp 22944 89
* 1 22941
+ 22946 17
= 3638 22947
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
imp 22945 22952
imp 22953 89
+ 22937 112
s 22955
* 22956 1682
s 22957
= 7 22958
imp 22959 89
all 22960
imp 22961 89
* 1 22958
+ 22963 5
= 3638 22964
imp 22965 89
all 22966
imp 22967 89
imp 22968 89
imp 22962 22969
imp 22970 89
* 1727 812
+ 22972 18370
* 22973 17
+ 22974 5
s 22975
+ 22976 1
+ 6201 127
s 22978
* 22979 1682
s 22980
= 22977 22981
imp 22982 89
all 22983
imp 22984 89
* 1 22981
+ 22986 22975
= 3638 22987
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
imp 22985 22992
imp 22993 89
imp 22971 22994
imp 22954 22995
imp 807 22996
imp 18333 22997
imp 22936 22998
all 22999
all 23000
all 23001
* 1690 379
+ 23003 6312
* 23004 17
+ 23005 5
s 23006
+ 23007 1
= 23008 21130
imp 23009 89
all 23010
imp 23011 89
+ 21135 23006
= 3823 23013
imp 23014 89
all 23015
imp 23016 89
imp 23017 89
imp 23012 23018
imp 23019 89
imp 21125 23020
imp 21108 23021
imp 807 23022
imp 6275 23023
imp 21090 23024
all 23025
all 23026
all 23027
all 23028
spec 23029 379 2722
spec 23002 127 23030
spec 22932 17 23031
spec 22858 5 23032
spec 22796 1 23033
mp 21925 23034 2722
mp 22403 23035 2722
mp 22761 23036 2722
mp 22399 23037 2722
mp 22372 23038 2722
mp 22629 22760 23039
subst 9739 22378 0 22608 23040
mp 3439 2722 23041
intro 23042
gen 23043
mp 22374 22376 23044
intro 23045
dne 23046
mp 2540 2722 23047
intro 23048
gen 23049
mp 22354 22355 23050
intro 23051
dne 23052
mp 1322 2722 23053
intro 23054
gen 23055
mp 22304 22340 23056
intro 23057
dne 23058
intro 23059
intro 23060
intro 23061
gen 23062
gen 23063
intro 23064
intro 23065
gen 23066
mp 22187 22301 23067
intro 23068
intro 23069
intro 23070
intro 23071
gen 23072
gen 23073
gen 23074
gen 23075
gen 23076
gen 23077
mp 928 22162 23078
intro 23079
imp 378 283
imp 244 23081
all 23082
+ 379 17
+ 23084 1
= 23085 5
imp 23086 89
all 23087
imp 23088 89
imp 23089 89
imp 23083 23090
imp 23091 89
imp 23092 89
imp 244 23093
imp 23094 89
imp 23095 89
all 23096
+ 2176 1
= 23098 5
imp 23099 89
all 23100
imp 23101 89
imp 23102 89
imp 286 23103
imp 23104 89
imp 23105 89
imp 244 23106
imp 23107 89
imp 23108 89
all 23109
imp 23110 89
spec 296 113 2722
spec 23111 5 23112
imp 1057 340
imp 1170 23114
all 23115
all 23116
imp 23117 89
imp 1223 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 714 665
imp 698 23127
all 23128
all 23129
imp 23130 89
all 23131
imp 884 283
imp 244 23133
all 23134
imp 1057 665
imp 1170 23136
all 23137
all 23138
imp 23139 89
all 23140
imp 23141 89
imp 21570 23142
imp 23135 23143
imp 244 23144
imp 16433 665
imp 526 23146
all 23147
all 23148
imp 23149 89
all 23150
imp 23151 89
imp 15261 23152
imp 286 23153
imp 244 23154
all 23155
= 819 536
imp 23157 89
all 23158
imp 23159 89
imp 23160 89
imp 533 23161
imp 23162 89
imp 23163 665
imp 526 23164
all 23165
all 23166
imp 23167 89
all 23168
imp 23169 89
imp 5471 23170
imp 286 23171
imp 244 23172
all 23173
all 23174
spec 678 127 2722
spec 23175 112 23176
spec 23156 17 23177
spec 23145 1 23178
mp 244 23179 2722
mp 23083 23180 2722
= 6643 23084
imp 23182 89
all 23183
imp 23184 89
= 1675 2176
imp 23186 89
all 23187
imp 23188 89
imp 23102 21570
imp 23189 23190
= 5453 17
imp 23192 89
all 23193
imp 23194 89
imp 108 15261
imp 23195 23196
all 23197
spec 125 127 2722
spec 23198 12260 23199
spec 23191 1 23200
= 12260 12260
spec 23183 5 2722
refl 12260
law 23204
mp 23202 23203 23205
intro 23206
mp 23185 23201 23207
mp 23089 23208 2722
mp 21560 23181 23209
imp 16433 340
imp 1433 23211
all 23212
all 23213
imp 23214 89
imp 9339 23215
imp 23216 89
imp 23217 89
all 23218
imp 23219 89
imp 23220 89
all 23221
imp 23222 89
= 577 19221
imp 23224 89
all 23225
imp 23226 89
* 1 19221
+ 23228 127
= 5 23229
imp 23230 89
all 23231
imp 23232 89
imp 23233 89
imp 23227 23234
imp 23235 89
= 127 19296
imp 23237 89
all 23238
imp 23239 89
imp 23240 89
imp 19294 23241
imp 23242 89
= 112 19296
imp 23244 89
all 23245
imp 23246 89
imp 23247 89
imp 19294 23248
imp 23249 89
imp 23243 23250
imp 1170 23251
all 23252
all 23253
imp 23254 89
imp 23236 23255
imp 23256 89
imp 23257 89
all 23258
imp 884 431
imp 244 23260
all 23261
imp 15575 512
imp 244 23263
all 23264
* 893 127
s 23266
= 169 23267
imp 23268 89
all 23269
imp 23270 89
* 1 23267
+ 23272 17
= 5 23273
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
imp 23271 23278
imp 23279 89
= 379 536
imp 23281 89
all 23282
imp 23283 89
imp 23284 89
imp 533 23285
imp 23286 89
imp 23287 550
imp 1433 23288
all 23289
all 23290
imp 23291 89
imp 23280 23292
imp 23293 89
imp 23294 89
all 23295
imp 23296 89
imp 279 23297
imp 23265 23298
imp 508 23299
imp 279 383
imp 244 23301
all 23302
= 5 19061
imp 23304 89
all 23305
imp 23306 89
imp 23307 89
imp 19060 23308
imp 23309 89
= 527 707
imp 23311 89
all 23312
imp 23313 89
imp 23314 89
imp 704 23315
imp 23316 89
= 112 707
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
imp 704 23322
imp 23323 89
imp 23317 23324
imp 526 23325
all 23326
all 23327
imp 23328 89
imp 23310 23329
imp 23330 89
imp 23331 89
all 23332
imp 23333 89
imp 378 23334
imp 23303 23335
imp 374 23336
all 23337
spec 566 1 2722
spec 565 5 23339
spec 23338 112 23340
spec 23300 17 23341
mp 240 23342 2722
mp 23262 23343 2722
= 23098 17
imp 23345 89
all 23346
imp 23347 89
= 113 2176
imp 23349 89
all 23350
imp 23351 89
= 128 5866
imp 23353 89
all 23354
imp 23355 89
+ 5866 1
= 23357 5
imp 23358 89
all 23359
imp 23360 89
imp 23361 650
imp 23356 23362
spec 22542 23084 22543
spec 23363 5 23364
+ 17 379
= 23366 23084
spec 23350 379 2722
spec 16555 379 16556
mp 23367 23368 23369
intro 23370
mp 23352 23365 23371
mp 23348 23372 2722
mp 117 23344 23373
= 5970 1609
imp 23375 89
all 23376
imp 23377 89
+ 1614 527
= 17 23379
imp 23380 89
all 23381
imp 23382 89
imp 23383 89
imp 23378 23384
imp 23385 89
imp 19656 340
imp 1604 23387
all 23388
all 23389
imp 23390 89
imp 23386 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
spec 23397 1 2722
imp 1057 23250
imp 1170 23401
all 23402
all 23403
imp 23404 89
imp 23236 23405
imp 23406 89
spec 23218 17 2722
mp 23236 2722 2722
= 379 19580
imp 23410 89
all 23411
imp 23412 89
imp 23413 89
imp 19578 23414
imp 23415 89
= 127 19580
imp 23417 89
all 23418
imp 23419 89
imp 23420 89
imp 19578 23421
imp 23422 89
imp 23416 23423
imp 6945 23424
= 379 707
imp 23426 89
all 23427
imp 23428 89
imp 23429 89
imp 704 23430
imp 23431 89
imp 23317 23432
imp 1604 23433
all 23434
spec 23435 5 2722
spec 23425 1 23436
mp 1170 23437 2722
imp 20692 23416
imp 6945 23439
imp 19656 23317
imp 1604 23441
all 23442
spec 23443 5 2722
spec 23440 1 23444
mp 1170 23445 2722
mp 1057 23446 2722
mp 23243 23438 23447
intro 23448
intro 23449
gen 23450
gen 23451
mp 23404 23409 23452
intro 23453
mp 23407 23408 23454
intro 23455
mp 23220 23400 23456
intro 23457
intro 23458
mp 23254 2722 2722
intro 23460
intro 23461
mp 23256 2722 23462
intro 23463
dne 23464
mp 23254 23459 23465
intro 23466
intro 23409
intro 23468
mp 23256 2722 23469
intro 23470
dne 23471
mp 23236 23467 23472
intro 23473
mp 23257 23474 2722
mp 23399 2722 23475
intro 23476
gen 23477
mp 23259 23374 23478
intro 23479
dne 23480
mp 23223 2722 23481
intro 23482
gen 23483
mp 23132 23210 23484
intro 23485
dne 23486
intro 23487
mp 23089 2722 2722
intro 23489
intro 23490
mp 23091 2722 23491
intro 23492
dne 23493
mp 23089 23488 23494
intro 23495
mp 23083 2722 2722
intro 23497
intro 23498
mp 23091 2722 23499
intro 23500
dne 23501
mp 23083 23496 23502
intro 23503
mp 23092 2722 2722
intro 23505
intro 23506
mp 23094 2722 23507
intro 23508
dne 23509
mp 23092 23504 23510
intro 23511
mp 244 2722 2722
intro 23513
intro 23514
mp 23094 2722 23515
intro 23516
dne 23517
mp 244 23512 23518
intro 23519
mp 23095 23520 2722
mp 23126 2722 23521
intro 23522
gen 23523
mp 23097 23113 23524
intro 23525
dne 23526
gen 23527
gen 23528
gen 23529
gen 23530
mp 731 23080 23531
intro 23532
= 169 127
imp 23534 89
all 23535
imp 23536 89
imp 714 23250
imp 23537 23538
all 23539
all 23540
imp 23541 89
all 23542
imp 23543 89
imp 279 23544
all 23545
spec 23545 5 2722
spec 92 5 2722
mp 9289 23547 23548
intro 23549
= 169 576
imp 23551 89
all 23552
imp 23553 89
imp 23554 23538
all 23555
all 23556
imp 23557 89
all 23558
imp 23559 89
imp 438 23560
imp 23545 23561
all 23562
imp 981 666
all 23564
all 23565
imp 23566 89
all 23567
imp 23568 89
imp 7466 23569
ind 23545
= 0 333
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
imp 322 23576
imp 23577 89
imp 19303 23578
imp 981 23579
all 23580
all 23581
spec 23567 0 2722
mp 23582 23583 20446
intro 23584
intro 23585
mp 23570 23571 23586
mp 279 2722 2722
= 169 578
imp 23589 89
all 23590
imp 23591 89
imp 1057 550
imp 23592 23593
all 23594
all 23595
imp 23596 89
all 23597
imp 23598 89
imp 19587 89
all 23600
imp 714 89
all 23602
imp 23603 89
= 798 333
imp 23605 89
all 23606
imp 23607 89
imp 23608 89
imp 322 23609
imp 23610 89
imp 23611 89
all 23612
imp 23613 89
all 23614
spec 350 379 2722
spec 23615 127 23616
spec 23604 5 23617
imp 16433 23324
imp 1101 23619
all 23620
all 23621
imp 23622 89
all 23623
imp 23624 89
* 576 379
s 23626
= 169 23627
imp 23628 89
all 23629
imp 23630 89
* 1 23627
+ 23632 17
= 5 23633
imp 23634 89
all 23635
imp 23636 89
imp 23637 89
imp 23631 23638
imp 23639 89
imp 23432 23324
imp 698 23641
all 23642
all 23643
imp 23644 89
imp 23640 23645
imp 23646 89
imp 23647 89
all 23648
= 59 527
imp 23650 89
all 23651
imp 23652 89
imp 884 23653
imp 244 23654
all 23655
* 578 527
s 23657
= 169 23658
imp 23659 89
all 23660
imp 23661 89
* 1 23658
+ 23663 17
= 5 23664
imp 23665 89
all 23666
imp 23667 89
imp 23668 89
imp 23662 23669
imp 23670 89
= 527 1050
imp 23672 89
all 23673
imp 23674 89
imp 23675 89
imp 1048 23676
imp 23677 89
= 112 1050
imp 23679 89
all 23680
imp 23681 89
imp 23682 89
imp 1048 23683
imp 23684 89
imp 23678 23685
imp 1170 23686
all 23687
all 23688
imp 23689 89
imp 23671 23690
imp 23691 89
imp 23692 89
all 23693
imp 23694 89
imp 884 23695
imp 23656 23696
imp 15571 23697
= 59 534
imp 23699 89
all 23700
imp 23701 89
imp 279 23702
imp 244 23703
all 23704
= 5 20114
imp 23706 89
all 23707
imp 23708 89
imp 23709 89
imp 20113 23710
imp 23711 89
= 534 16426
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
imp 16424 23717
imp 23718 89
= 112 16426
imp 23720 89
all 23721
imp 23722 89
imp 23723 89
imp 16424 23724
imp 23725 89
imp 23719 23726
imp 526 23727
all 23728
all 23729
imp 23730 89
imp 23712 23731
imp 23732 89
imp 23733 89
all 23734
imp 23735 89
imp 15575 23736
imp 23705 23737
imp 3096 23738
all 23739
= 705 536
imp 23741 89
all 23742
imp 23743 89
imp 23744 89
imp 533 23745
imp 23746 89
imp 23747 550
imp 526 23748
all 23749
all 23750
imp 23751 89
imp 522 23752
imp 23753 89
imp 23754 89
all 23755
imp 23756 89
imp 279 23757
imp 515 23758
imp 508 23759
all 23760
all 23761
spec 566 5 2722
spec 23762 112 23763
spec 23740 17 23764
spec 23698 1 23765
mp 374 23766 2722
imp 15852 23653
imp 244 23768
spec 23769 1 2722
mp 244 23770 2722
imp 21560 108
imp 7804 23772
spec 125 1 2722
spec 124 112 23774
spec 23773 379 23775
mp 378 23776 2722
mp 8048 23777 2722
mp 15575 23771 23778
intro 23779
intro 23780
gen 23781
mp 386 23767 23782
= 5453 127
imp 23784 89
all 23785
imp 23786 89
imp 5471 108
imp 19743 23788
spec 124 527 23774
spec 23789 112 23790
* 576 534
s 23792
= 7 23793
imp 23794 89
all 23795
imp 23796 89
* 1 23793
+ 23798 5
= 705 23799
imp 23800 89
all 23801
imp 23802 89
imp 23803 89
imp 23797 23804
imp 23805 89
imp 23806 16016
imp 1057 16161
all 23808
imp 20102 17408
all 23810
all 23811
spec 571 527 2722
spec 23812 379 23813
spec 23809 17 23814
spec 23807 1 23815
mp 19587 23816 2722
mp 15852 23791 23817
mp 23787 23818 2722
mp 378 23783 23819
imp 19656 23685
imp 1245 23821
all 23822
all 23823
imp 23824 89
all 23825
imp 23826 89
spec 23825 1 2722
= 5 379
imp 23829 89
= 527 20215
imp 23831 89
all 23832
imp 23833 89
imp 23834 89
imp 20214 23835
imp 23836 89
= 127 20215
imp 23838 89
all 23839
imp 23840 89
imp 23841 89
imp 20214 23842
imp 23843 89
imp 23837 23844
imp 16494 23845
= 379 16426
imp 23847 89
all 23848
imp 23849 89
imp 23850 89
imp 16424 23851
imp 23852 89
imp 23719 23853
imp 1433 23854
all 23855
spec 23856 5 2722
spec 23846 1 23857
mp 698 23858 2722
imp 3061 23837
imp 16494 23860
imp 17677 23719
imp 1433 23862
all 23863
spec 23864 5 2722
spec 23861 1 23865
mp 698 23866 2722
mp 16433 23867 2722
mp 23432 23859 23868
intro 23869
spec 19746 379 19747
spec 19753 379 19754
mp 1101 23872 2722
mp 888 23871 23873
mp 23830 23874 2722
mp 698 23870 23875
mp 23324 2722 23876
intro 23877
* 6 705
s 23879
= 169 23880
imp 23881 89
all 23882
imp 23883 89
* 1 23880
+ 23885 17
= 127 23886
imp 23887 89
all 23888
imp 23889 89
imp 23890 89
imp 23884 23891
imp 23892 89
subst 2925 5 379 2722 2956
* 893 798
s 23895
= 7 23896
imp 23897 89
all 23898
imp 23899 89
* 1 23896
+ 23901 5
= 812 23902
imp 23903 89
all 23904
imp 23905 89
imp 23906 89
imp 23900 23907
imp 23908 89
* 1241 705
s 23910
= 7 23911
imp 23912 89
all 23913
imp 23914 89
* 1 23911
+ 23916 5
= 127 23917
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
imp 23915 23922
imp 23923 89
= 577 23896
imp 23925 89
all 23926
imp 23927 89
+ 23901 127
= 812 23929
imp 23930 89
all 23931
imp 23932 89
imp 23933 89
imp 23928 23934
imp 23935 89
* 1241 812
s 23937
= 797 23938
imp 23939 89
all 23940
imp 23941 89
* 1 23938
+ 23943 379
= 819 23944
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
imp 23942 23949
imp 23950 89
= 7 23938
imp 23952 89
all 23953
imp 23954 89
+ 23943 5
= 819 23956
imp 23957 89
all 23958
imp 23959 89
imp 23960 89
imp 23955 23961
imp 23962 89
imp 23963 9739
imp 23951 23964
* 808 819
s 23966
= 169 23967
imp 23968 89
all 23969
imp 23970 89
* 1 23967
+ 23972 17
= 1727 23973
imp 23974 89
all 23975
imp 23976 89
imp 23977 89
imp 23971 23978
imp 23979 89
= 7 23967
imp 23981 89
all 23982
imp 23983 89
+ 23972 5
= 1727 23985
imp 23986 89
all 23987
imp 23988 89
imp 23989 89
imp 23984 23990
imp 23991 89
imp 23992 104
imp 23980 23993
all 23994
spec 21858 379 21880
spec 23995 112 23996
spec 23965 1 23997
mp 23936 23998 2722
mp 23909 23999 2722
subst 23924 112 1 24000 2722
intro 24001
* 6 812
s 24003
= 169 24004
imp 24005 89
all 24006
imp 24007 89
* 1 24004
+ 24009 17
= 819 24010
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
imp 24008 24015
imp 24016 89
subst 3432 379 5 23894 4355
subst 24017 5 379 24018 2722
mp 23909 24002 24019
subst 23893 379 5 23894 24020
mp 23324 2722 24021
intro 24022
mp 23830 23878 24023
intro 24024
dne 24025
intro 24026
intro 24027
gen 24028
gen 24029
mp 23622 23828 24030
intro 24031
intro 24032
mp 23644 2722 2722
intro 24034
intro 24035
mp 23646 2722 24036
intro 24037
dne 24038
mp 23644 24033 24039
intro 24040
mp 23640 2722 2722
intro 24042
intro 24043
mp 23646 2722 24044
intro 24045
dne 24046
mp 23640 24041 24047
intro 24048
mp 23647 24049 2722
mp 23827 2722 24050
intro 24051
gen 24052
mp 23649 23820 24053
intro 24054
dne 24055
mp 23625 2722 24056
intro 24057
gen 24058
mp 23601 23618 24059
intro 24060
dne 24061
mp 23599 2722 24062
intro 24063
gen 24064
mp 23543 23588 24065
intro 24066
dne 24067
intro 24068
= 25 168
imp 24070 89
all 24071
imp 24072 89
imp 186 108
imp 24073 24074
spec 124 193 23774
spec 24075 17 24076
spec 102 1 2722
mp 102 24077 24078
mp 438 24079 2722
mp 279 24069 24080
intro 24081
intro 24082
gen 24083
mp 23563 23587 24084
mp 23546 23550 24085
intro 24086
intro 24087
intro 24088
gen 24089
gen 24090
gen 24091
gen 24092
mp 679 23533 24093
intro 24094
+ 485 5
= 24096 379
imp 24097 89
all 24098
imp 24099 89
imp 24100 89
imp 631 24101
imp 24102 89
+ 485 17
= 24104 379
imp 24105 89
all 24106
imp 24107 89
imp 24108 89
imp 475 24109
imp 24110 89
= 680 23627
imp 24112 89
all 24113
imp 24114 89
* 23627 1
+ 24116 112
= 24117 527
imp 24118 89
all 24119
imp 24120 89
imp 24121 89
imp 24115 24122
imp 24123 89
= 7 23627
imp 24125 89
all 24126
imp 24127 89
+ 24116 5
= 24129 527
imp 24130 89
all 24131
imp 24132 89
imp 24133 89
imp 24128 24134
imp 24135 89
imp 24136 8956
imp 24124 24137
* 23658 1
+ 24139 17
= 24140 534
imp 24141 89
all 24142
imp 24143 89
imp 24144 89
imp 23662 24145
imp 24146 89
= 7 23658
imp 24148 89
all 24149
imp 24150 89
+ 24139 5
= 24152 534
imp 24153 89
all 24154
imp 24155 89
imp 24156 89
imp 24151 24157
imp 24158 89
imp 24159 104
imp 24147 24160
all 24161
= 602 705
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
imp 601 24167
imp 24168 89
= 304 705
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
imp 302 24174
imp 24175 89
imp 24176 104
imp 24169 24177
all 24178
all 24179
spec 621 127 2722
spec 24180 317 24181
spec 24162 5 24182
spec 24138 1 24183
+ 23632 5
= 527 24185
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
imp 24128 24190
imp 24191 89
imp 24192 24136
* 529 1
+ 24194 5
= 24195 534
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 533 24200
imp 24201 89
imp 543 24202
all 24203
= 705 333
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
imp 322 24209
imp 24210 89
= 324 705
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
imp 322 24216
imp 24217 89
imp 24211 24218
all 24219
all 24220
spec 626 127 2722
spec 24221 112 24222
spec 24204 17 24223
spec 24193 5 24224
mp 484 24225 2722
mp 24111 24184 24226
spec 24193 1 24224
mp 639 24228 2722
mp 24103 24227 24229
intro 24230
intro 24231
gen 24232
gen 24233
gen 24234
gen 24235
gen 24236
mp 646 24095 24237
intro 24238
mp 322 2722 2722
intro 24240
intro 24241
mp 339 2722 24242
intro 24243
dne 24244
mp 322 2722 24245
mp 337 2722 2722
intro 24247
intro 24248
mp 339 2722 24249
intro 24250
dne 24251
spec 24106 1 2722
* 443 5
+ 24254 17
= 24255 1
subst 14778 127 333 2722 14914
= 24255 42
= 485 476
spec 66 318 2722
spec 24259 1 24260
refl 324
law 24262
subst 24258 323 332 24261 24263
subst 24256 333 127 24257 24264
mp 325 24253 24265
intro 24266
mp 24108 2722 24267
intro 24268
gen 24269
mp 336 24252 24270
intro 24271
dne 24272
mp 328 24246 24273
intro 24274
intro 24275
gen 24276
gen 24277
gen 24278
gen 24279
mp 627 24239 24280
intro 24281
imp 588 89
all 24283
+ 583 17
= 584 24285
= 4357 16554
imp 24287 9626
spec 14898 17 14899
spec 24288 583 24289
+ 12105 127
= 24291 1
+ 11058 112
+ 12105 112
= 24293 24294
imp 279 8956
imp 121 24296
spec 214 5 2722
spec 24297 1 24298
= 680 578
imp 24300 89
all 24301
imp 24302 89
+ 1174 112
= 24304 527
+ 11058 127
= 24306 527
imp 24307 204
imp 24305 24308
imp 8113 24309
+ 1437 127
= 24311 534
+ 12499 379
= 24313 534
imp 24314 204
imp 24312 24315
imp 8214 24316
all 24317
= 5970 808
imp 24319 89
all 24320
imp 24321 89
+ 1608 379
= 24323 705
+ 12339 17
= 24325 705
imp 24326 204
imp 24324 24327
imp 24322 24328
all 24329
all 24330
+ 1403 112
= 24332 798
* 808 1
+ 24334 17
= 24335 798
imp 24336 204
imp 24333 24337
imp 8778 24338
all 24339
all 24340
all 24341
= 584 812
= 587 812
imp 24344 204
imp 24343 24345
imp 582 24346
all 24347
all 24348
all 24349
all 24350
spec 596 379 2722
spec 24351 127 24352
spec 24342 17 24353
spec 24331 112 24354
spec 24318 1 24355
spec 24310 5 24356
mp 24303 24357 2722
mp 588 24358 2722
mp 585 24359 2722
mp 108 24299 24360
= 24291 527
= 24293 527
imp 24363 279
imp 24362 24364
imp 6410 24365
+ 1437 379
= 24367 534
+ 12499 127
= 24369 534
imp 24370 204
imp 24368 24371
imp 6497 24372
all 24373
+ 1608 527
= 24375 705
imp 24376 24327
imp 8642 24377
all 24378
all 24379
spec 24342 112 24353
spec 24380 17 24381
spec 24374 5 24382
spec 24366 1 24383
mp 582 24384 2722
mp 585 24385 2722
mp 588 24386 2722
mp 204 24361 24387
subst 2925 5 1 24388 2956
subst 1302 1 5 24389 5343
refl 24285
law 24391
subst 24295 5 1 24390 24392
= 1 24304
refl 587
law 24395
subst 24394 587 379 2722 24396
subst 14764 587 24285 24393 24397
subst 24292 379 24285 24398 2722
mp 24286 24290 24399
mp 8350 2722 24400
intro 24401
gen 24402
mp 24284 2722 24403
intro 24404
dne 24405
mp 37 2722 24406
intro 24407
gen 24408
mp 605 2722 24409
intro 24410
dne 24411
intro 24412
mp 613 2722 2722
intro 24414
intro 24415
mp 615 2722 24416
intro 24417
dne 24418
mp 613 24413 24419
intro 24420
mp 302 2722 2722
intro 24422
intro 24423
mp 615 2722 24424
intro 24425
dne 24426
mp 302 24421 24427
intro 24428
mp 616 24429 2722
intro 24430
mp 606 2722 2722
intro 24432
intro 24433
mp 608 2722 24434
intro 24435
dne 24436
mp 606 24431 24437
intro 24438
mp 601 2722 2722
intro 24440
intro 24441
mp 608 2722 24442
intro 24443
dne 24444
mp 601 24439 24445
intro 24446
mp 609 24447 2722
intro 24448
intro 24449
gen 24450
gen 24451
gen 24452
gen 24453
mp 622 24282 24454
intro 24455
s 24291
+ 24457 1
= 24458 24291
imp 24459 89
all 24460
imp 24461 89
spec 181 584 2722
+ 24304 1
= 24464 24291
imp 24465 89
all 24466
imp 24467 89
= 24458 24304
imp 24469 89
all 24470
imp 24471 89
+ 12108 379
s 24473
+ 24474 1
+ 12104 127
= 24475 24476
imp 24477 89
all 24478
imp 24479 89
+ 24476 1
= 24481 5
imp 24482 89
all 24483
imp 24484 89
= 24475 5
imp 24486 89
all 24487
imp 24488 89
imp 24485 24489
imp 24480 24490
* 1241 127
+ 24492 527
s 24493
+ 24494 1
= 24495 17
imp 24496 89
all 24497
imp 24498 89
= 24495 5
imp 24500 89
all 24501
imp 24502 89
imp 108 24503
imp 24499 24504
all 24505
s 584
spec 125 24507 2722
spec 24506 587 24508
spec 24491 584 24509
+ 12105 578
+ 24511 1
= 24512 24304
imp 24513 89
all 24514
imp 24515 89
= 24458 24511
imp 24517 89
all 24518
imp 24519 89
+ 12108 893
= 24475 24521
imp 24522 89
all 24523
imp 24524 89
+ 24521 1
= 24526 5
imp 24527 89
all 24528
imp 24529 89
imp 24530 24489
imp 24525 24531
+ 583 576
spec 24506 24533 24508
spec 24532 587 24534
+ 12105 576
+ 24536 1
= 24537 24511
imp 24538 89
all 24539
imp 24540 89
= 24458 24536
imp 24542 89
all 24543
imp 24544 89
+ 12108 578
= 24475 24546
imp 24547 89
all 24548
imp 24549 89
+ 24546 1
= 24551 5
imp 24552 89
all 24553
imp 24554 89
imp 24555 24489
imp 24550 24556
+ 583 298
spec 24506 24558 24508
spec 24557 24533 24559
= 24507 24558
= 24457 1
imp 24562 24489
spec 110 24507 2722
spec 24563 24558 24564
= 1 24536
addS 583 112
law 24567
refl 24558
law 24569
subst 24566 24558 24507 24568 24570
mp 24561 24565 24571
mp 24545 24560 24572
+ 12105 1
= 24574 12105
imp 24575 89
all 24576
imp 24577 89
+ 12108 1
= 24579 12108
imp 24580 89
all 24581
imp 24582 89
+ 12108 5
= 24551 24584
imp 24585 89
all 24586
imp 24587 89
imp 8365 24588
imp 24583 24589
+ 24492 1
= 24591 24492
imp 24592 89
all 24593
imp 24594 89
+ 24492 17
+ 24596 1
+ 24492 5
= 24597 24598
imp 24599 89
all 24600
imp 24601 89
imp 108 24602
imp 24595 24603
all 24604
+ 19917 1
= 24606 112
imp 24607 89
all 24608
imp 24609 89
+ 19917 17
+ 24611 1
= 24612 135
imp 24613 89
all 24614
imp 24615 89
imp 108 24616
imp 24610 24617
all 24618
all 24619
spec 144 583 2722
spec 24620 583 24621
spec 24605 298 24622
spec 24590 576 24623
spec 92 583 2722
mp 24578 24624 24625
mp 582 24626 2722
mp 24541 24573 24627
mp 24520 24535 24628
+ 1174 1
= 24630 24304
imp 24631 89
all 24632
imp 24633 89
= 24512 1174
imp 24635 89
all 24636
imp 24637 89
= 24526 12104
imp 24639 89
all 24640
imp 24641 89
+ 12104 1
= 24643 5
imp 24644 89
all 24645
imp 24646 89
imp 24647 24530
imp 24642 24648
+ 24492 1241
+ 24650 1
= 24651 17
imp 24652 89
all 24653
imp 24654 89
= 24651 5
imp 24656 89
all 24657
imp 24658 89
imp 108 24659
imp 24655 24660
all 24661
spec 125 24533 2722
spec 24662 586 24663
spec 24649 587 24664
* 578 168
+ 24666 1
= 24667 1174
imp 24668 89
all 24669
imp 24670 89
= 24512 24666
imp 24672 89
all 24673
imp 24674 89
* 893 298
= 24526 24676
imp 24677 89
all 24678
imp 24679 89
+ 24676 1
= 24681 5
imp 24682 89
all 24683
imp 24684 89
imp 24685 24530
imp 24680 24686
* 576 6
spec 24662 24688 24663
spec 24687 586 24689
= 24533 24688
= 24511 1
imp 24692 24530
spec 110 24533 2722
spec 24693 24688 24694
= 1 24666
mulS 576 5
law 24697
refl 24688
law 24699
subst 24696 24688 24533 24698 24700
mp 24691 24695 24701
mp 24675 24690 24702
= 24681 1437
imp 24704 89
all 24705
imp 24706 89
imp 15425 24707
imp 19105 24708
= 1668 1241
imp 24710 89
all 24711
imp 24712 89
+ 11061 1
= 24714 1608
imp 24715 89
all 24716
imp 24717 89
imp 108 24718
imp 24713 24719
all 24720
* 808 17
+ 24722 1
= 24723 148
imp 24724 89
all 24725
imp 24726 89
imp 108 24727
imp 6875 24728
all 24729
all 24730
spec 157 576 2722
spec 24731 576 24732
spec 24721 6 24733
spec 24709 1 24734
mp 19101 24735 19138
mp 186 24736 2722
mp 24671 24703 24737
mp 24638 24665 24738
= 587 587
spec 24632 17 2722
mp 24740 24741 24396
intro 24742
mp 24634 24739 24743
mp 24516 24629 24744
mp 24472 24510 24745
= 587 584
= 24304 1
imp 24748 24485
spec 110 587 2722
spec 24749 584 24750
= 1 24291
refl 584
law 24753
subst 24752 584 379 2722 24754
subst 24748 379 584 24755 2722
mp 24747 24751 24756
mp 24468 24746 24757
mp 24462 24463 24758
intro 24759
mp 186 24760 15026
intro 24761
dne 24762
intro 24763
intro 24764
intro 24765
gen 24766
gen 24767
gen 24768
gen 24769
gen 24770
gen 24771
mp 597 24456 24772
intro 24773
imp 1302 89
spec 210 1 2722
spec 209 5 24776
imp 287 279
spec 206 5 2722
spec 24778 1 24779
mp 200 24780 2722
mp 204 24777 24781
imp 8956 121
spec 110 5 2722
spec 24783 1 24784
subst 1302 1 5 2722 5343
mp 104 24785 24786
mp 108 2722 24787
intro 24788
mp 24775 24782 24789
intro 24790
gen 24791
gen 24792
mp 575 24774 24793
intro 24794
+ 5 332
= 24796 127
spec 7802 332 2722
* 5 443
+ 17 24799
= 24800 1
= 25 42
spec 15 5 2722
spec 24802 332 24803
subst 24801 333 127 24257 24804
mp 24797 24798 24805
intro 24806
mp 7804 2722 24807
intro 24808
gen 24809
mp 336 24252 24810
intro 24811
dne 24812
intro 24813
gen 24814
gen 24815
gen 24816
gen 24817
mp 572 24795 24818
intro 24819
* 6 379
s 24821
* 24822 1
* 23627 17
s 24824
= 24823 24825
imp 24826 89
all 24827
imp 24828 89
imp 2745 24829
all 24830
imp 24831 89
all 24832
imp 204 383
imp 244 24834
all 24835
* 6 527
s 24837
* 24838 1
* 19574 17
s 24840
= 24839 24841
imp 24842 89
all 24843
imp 24844 89
imp 438 24845
all 24846
imp 24847 89
all 24848
imp 24849 89
imp 24836 24850
imp 374 24851
spec 457 17 2722
spec 24852 5 24853
mp 508 24854 2722
mp 515 24855 2722
+ 23632 112
= 5 24857
imp 24858 89
all 24859
imp 24860 89
imp 24861 89
imp 24115 24862
imp 24863 89
imp 714 23324
imp 698 24865
all 24866
all 24867
imp 24868 89
imp 24864 24869
imp 24870 89
imp 24871 89
all 24872
imp 24873 89
s 24254
* 442 379
+ 24876 17
* 24875 24877
+ 379 24878
= 24879 477
imp 24880 89
all 24881
imp 24882 89
imp 24883 89
imp 475 24884
imp 24885 89
* 23658 112
s 24887
* 23657 534
+ 24889 127
* 24888 24890
+ 534 24891
= 24892 536
imp 24893 89
all 24894
imp 24895 89
imp 24896 89
imp 533 24897
imp 24898 89
imp 543 24899
imp 526 24900
all 24901
all 24902
imp 24903 89
imp 24886 24904
imp 24905 89
s 323
* 317 127
+ 24908 5
* 24907 24909
+ 127 24910
spec 24872 24911 2722
= 25 442
imp 24913 89
all 24914
imp 24915 89
imp 121 19752
spec 175 5 2722
spec 24917 317 24918
= 128 442
imp 24920 89
all 24921
imp 24922 89
imp 21560 121
imp 7153 24924
= 128 17
imp 24926 89
all 24927
imp 24928 89
imp 108 650
imp 24929 24930
all 24931
spec 125 5 2722
spec 24932 112 24933
spec 24925 317 24934
mp 7771 24935 2722
+ 17924 1
= 24937 442
imp 24938 89
all 24939
imp 24940 89
= 128 17924
imp 24942 89
all 24943
imp 24944 89
= 6643 17926
imp 24946 89
all 24947
imp 24948 89
+ 17926 1
= 24950 5
imp 24951 89
all 24952
imp 24953 89
imp 24954 21560
imp 24949 24955
spec 21573 12133 21574
spec 24956 317 24957
= 112 12133
imp 9739 21560
spec 110 112 2722
spec 24960 12133 24961
= 1 17924
spec 56 112 2722
refl 12133
law 24965
subst 24963 12133 112 24964 24966
mp 24959 24962 24967
mp 24945 24958 24968
= 24950 583
imp 24970 89
all 24971
imp 24972 89
imp 21560 24973
imp 10921 24974
+ 12130 1
= 24976 1174
imp 24977 89
all 24978
imp 24979 89
imp 108 24980
imp 3209 24981
all 24982
= 24976 148
imp 24984 89
all 24985
imp 24986 89
imp 108 24987
imp 508 24988
all 24989
all 24990
spec 157 51 2722
spec 24991 168 24992
spec 24983 112 24993
spec 24975 112 24994
mp 7561 24995 10930
spec 92 112 2722
mp 8911 24996 24997
mp 24941 24969 24998
mp 24923 24936 24999
mp 24916 24919 25000
mp 475 2722 25001
* 1 24909
+ 25003 127
* 25004 318
+ 25005 5
= 24911 25006
spec 24881 25004 2722
s 485
* 25009 24877
+ 379 25010
* 1 24877
+ 25012 379
* 25013 443
+ 25014 17
= 25011 25015
s 24116
* 23626 527
+ 25018 5
* 25017 25019
+ 527 25020
* 1 25019
+ 25022 527
* 25023 23627
+ 25024 5
= 25021 25025
all 25026
s 24139
* 23657 17
+ 25029 5
* 25028 25030
+ 17 25031
* 1 25030
+ 25033 17
* 25034 23658
+ 25035 5
= 25032 25036
all 25037
all 25038
spec 470 317 2722
spec 25039 127 25040
spec 25027 5 25041
spec 25016 1 25042
mp 25007 25008 25043
intro 25044
mp 24883 25002 25045
intro 25046
mp 24886 2722 25047
= 24194 24891
imp 25049 89
all 25050
imp 25051 89
* 20077 1
= 25053 5
imp 25054 89
all 25055
imp 25056 89
+ 705 5
= 25058 20114
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 20113 25063
imp 25064 89
imp 25057 25065
imp 20121 25066
+ 25018 112
* 24825 25068
= 169 20123
imp 25070 89
all 25071
imp 25072 89
+ 20128 17
= 798 25074
imp 25075 89
all 25076
imp 25077 89
imp 25078 89
imp 25073 25079
imp 25080 89
* 20123 1
= 25082 5
imp 25083 89
all 25084
imp 25085 89
= 5748 25074
imp 25087 89
all 25088
imp 25089 89
imp 25090 89
imp 25073 25091
imp 25092 89
imp 25086 25093
imp 25081 25094
all 25095
* 20667 1
= 25097 5
imp 25098 89
all 25099
imp 25100 89
+ 812 5
= 25102 20673
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
imp 20671 25107
imp 25108 89
imp 25101 25109
imp 20680 25110
all 25111
all 25112
+ 819 5
= 25114 477
imp 25115 89
all 25116
imp 25117 89
imp 25118 89
imp 475 25119
imp 25120 89
imp 489 25121
imp 20703 25122
all 25123
all 25124
all 25125
spec 503 527 2722
spec 25126 379 25127
spec 25113 5 25128
spec 25096 1 25129
spec 25067 25069 25130
mp 543 25131 2722
= 24194 24888
imp 25133 89
all 25134
imp 25135 89
* 893 534
s 25137
* 25138 127
s 25139
= 25053 25140
imp 25141 89
all 25142
imp 25143 89
* 25140 5
= 25053 25145
imp 25146 89
all 25147
imp 25148 89
imp 25144 25149
= 25082 17
imp 25151 89
all 25152
imp 25153 89
= 25082 69
imp 25155 89
all 25156
imp 25157 89
imp 25154 25158
all 25159
spec 264 24822 2722
spec 25160 24825 25161
spec 25150 25068 25162
* 6 534
s 25164
* 25165 1
= 25166 25140
imp 25167 89
all 25168
imp 25169 89
imp 15674 25170
spec 25171 5 2722
mp 526 25172 2722
mp 25136 25163 25173
mp 25052 25132 25174
intro 25175
intro 25176
gen 25177
gen 25178
mp 24903 25048 25179
intro 25180
mp 24906 24912 25181
intro 25182
mp 24874 2722 25183
intro 25184
gen 25185
mp 24833 24856 25186
intro 25187
dne 25188
intro 25189
intro 25190
intro 25191
gen 25192
gen 25193
gen 25194
gen 25195
mp 567 24820 25196
intro 25197
mp 475 2722 2722
intro 25199
intro 25200
mp 483 2722 25201
intro 25202
dne 25203
mp 475 2722 25204
mp 481 2722 2722
intro 25206
intro 25207
mp 483 2722 25208
intro 25209
dne 25210
+ 527 17
= 25212 24857
imp 25213 89
all 25214
imp 25215 89
= 24116 17
imp 25217 89
all 25218
+ 23663 127
= 1912 25220
imp 25221 89
all 25222
imp 25223 89
* 8 23627
+ 25225 112
= 25212 25226
spec 25222 8 2722
* 18 23658
+ 25229 127
= 16554 25230
* 5 23627
+ 25232 112
subst 14603 527 25233 2722 14712
* 17 23658
+ 25235 127
+ 25236 1
= 25237 25230
* 23658 5
= 1 25239
refl 24116
law 25241
subst 25240 24116 17 2722 25242
subst 4359 17 24116 25243 4388
+ 25236 25239
= 25245 1
* 1 12768
+ 9765 112
+ 12769 25248
+ 5 25249
+ 13293 25250
+ 25247 25251
+ 1 25252
= 1 25230
= 25230 1
+ 12769 9765
+ 5 25256
+ 13293 25257
+ 25247 25258
+ 1 25259
+ 25260 112
+ 12789 9767
+ 17 25262
+ 10798 25263
+ 13993 25264
+ 5 25265
+ 25266 127
= 25267 1
+ 25259 112
+ 1 25269
+ 25265 127
+ 5 25271
= 25272 8
= 25271 1
+ 25258 112
+ 25247 25275
+ 25264 127
+ 13993 25277
+ 13993 1
= 25278 25279
= 25277 1
+ 25257 112
+ 13293 25282
+ 25263 127
+ 10798 25284
+ 10798 1
= 25285 25286
= 25284 1
+ 25256 112
+ 5 25289
+ 25262 127
+ 17 25291
= 25292 25
+ 25262 1
+ 9767 1
+ 12789 25295
= 25294 25296
+ 12925 5
+ 25298 1
+ 12925 8
= 25299 25300
all 25301
spec 23 12769 2722
spec 25302 9765 25303
spec 25297 112 25304
refl 25290
law 25306
subst 25293 25289 25249 25305 25307
+ 25263 1
+ 17 25294
= 25309 25310
+ 112 8
= 159 25312
all 25313
spec 23 5 2722
spec 25314 25256 25315
spec 25311 112 25316
subst 25288 25290 25250 25308 25317
refl 25283
law 25319
subst 25287 25282 25250 25318 25320
+ 25264 1
+ 10798 25309
= 25322 25323
+ 10800 5
+ 25325 1
+ 10800 8
= 25326 25327
all 25328
spec 23 13293 2722
spec 25329 25257 25330
spec 25324 112 25331
subst 25281 25283 25251 25321 25332
refl 25276
law 25334
subst 25280 25275 25251 25333 25335
+ 25265 1
+ 13993 25322
= 25337 25338
+ 14000 5
+ 25340 1
+ 14000 8
= 25341 25342
all 25343
spec 23 25247 2722
spec 25344 25258 25345
spec 25339 112 25346
subst 25274 25276 25252 25336 25347
refl 25270
law 25349
subst 25273 25269 25252 25348 25350
+ 25266 1
+ 5 25337
= 25352 25353
spec 23 1 2722
spec 22 25259 25355
spec 25354 112 25356
subst 25268 25270 25253 25351 25357
= 25230 4357
= 25229 1
+ 12768 379
+ 51 25361
* 13 25362
+ 5 17
+ 12760 527
+ 51 25365
* 25364 25366
= 25367 1
+ 25247 13293
+ 1 25369
+ 25370 25257
+ 13993 10798
+ 5 25372
+ 25373 25263
= 25374 1
+ 25369 25257
+ 1 25376
+ 25372 25263
+ 5 25378
= 25379 8
+ 25372 1
+ 13993 25286
= 25381 25382
spec 25344 13293 25345
spec 25383 25257 25384
refl 25377
law 25386
subst 25380 25376 25259 25385 25387
+ 25373 1
+ 5 25381
= 25389 25390
spec 22 25369 25355
spec 25391 25257 25392
subst 25375 25377 25260 25388 25393
* 1 25362
* 5 25362
+ 25395 25396
* 5 25366
* 17 25366
+ 25398 25399
= 25400 1
+ 25370 25396
+ 25373 25399
= 25403 25389
= 25399 1
* 5 25361
+ 9580 25406
* 17 51
* 17 25365
+ 25408 25409
= 25410 1
+ 5 25406
+ 17 25409
= 25413 25
+ 12760 1
* 17 25415
+ 12789 70
= 25416 25417
spec 13941 12768 13942
spec 25418 379 25419
refl 25412
law 25421
subst 25414 25406 25256 25420 25422
+ 1 25409
= 25410 25424
spec 53 5 2722
refl 25407
law 25427
subst 25425 9580 5 25426 25428
subst 25411 25412 25257 25423 25429
* 17 231
+ 25408 70
= 25431 25432
spec 13941 51 13942
spec 25433 25361 25434
subst 25405 25407 25257 25430 25435
refl 25402
law 25437
subst 25404 25396 25257 25436 25438
+ 1 25399
= 25400 25440
= 25398 1
* 1 25361
+ 52 25443
* 5 25365
+ 9580 25445
= 25446 1
+ 1 25443
+ 5 25445
= 25449 8
* 5 25415
+ 13993 59
= 25451 25452
spec 74 1 2722
spec 73 12768 25454
spec 25453 379 25455
refl 25448
law 25457
subst 25450 25443 25369 25456 25458
+ 1 25445
= 25446 25460
refl 25444
law 25462
subst 25461 52 1 9583 25463
subst 25447 25448 25370 25459 25464
* 5 231
+ 9580 59
= 25466 25467
spec 73 51 25454
spec 25468 25361 25469
subst 25442 25444 25370 25465 25470
refl 25397
law 25472
subst 25441 25395 25370 25471 25473
subst 25401 25402 25371 25439 25474
* 25364 1
+ 59 70
= 25476 25477
spec 80 1 2722
spec 79 5 25479
spec 25478 25362 25480
subst 25368 25397 25371 25475 25481
subst 25368 25371 25260 25394 25482
* 13 23627
* 25364 23658
= 25485 25476
= 23658 1
+ 25361 51
+ 25365 51
= 25489 1
+ 12768 11903
+ 12760 231
+ 51 25415
= 25492 25493
+ 5584 8
+ 5584 1
+ 5 25496
= 25495 25497
all 25498
spec 34 12768 2722
spec 25499 51 25500
spec 25494 379 25501
+ 12768 11932
+ 12760 5514
= 25504 25415
refl 25503
law 25506
subst 25505 11932 11903 11935 25507
+ 25365 1
+ 12760 1675
= 25509 25510
+ 5584 5
+ 25512 1
= 25513 25495
all 25514
spec 23 12768 2722
spec 25515 379 25516
spec 25511 51 25517
subst 25490 25503 25491 25508 25518
subst 25490 25491 25362 25502 25519
s 25361
= 1 25489
+ 25361 0
s 25523
+ 25365 0
s 25525
= 25526 193
add0 25361
law 25528
refl 25524
law 25530
subst 25527 25523 25361 25529 25531
addS 25361 0
law 25533
subst 25490 25524 25521 25532 25534
refl 25488
law 25536
subst 25522 25488 25521 25535 25537
= 23658 193
= 23657 1
* 7490 379
* 11903 527
= 25542 1
+ 379 12768
spec 11933 12768 11934
+ 17926 12768
+ 5547 12760
+ 1 12760
= 25547 25548
spec 56 379 2722
refl 25546
law 25551
subst 25549 17926 379 25550 25552
spec 17869 379 17870
subst 25543 25546 25544 25553 25554
subst 25543 25544 25361 25545 25555
= 23657 9758
refl 23626
law 25558
subst 25557 576 7490 17892 25559
subst 25540 25541 25361 25556 25560
refl 23627
law 25562
subst 25539 23626 25361 25561 25563
subst 25487 25521 25488 25538 25564
subst 25487 25488 25362 25520 25565
refl 25484
law 25567
subst 25486 23627 25362 25566 25568
= 25229 23663
spec 24802 1 24803
refl 25225
law 25572
subst 25570 8 13 25571 25573
subst 25360 25484 25363 25569 25574
subst 25360 25363 25260 25483 25575
refl 25226
law 25577
subst 25359 25225 25260 25576 25578
subst 25255 25261 25253 25358 25579
subst 25254 25226 25253 25580 25578
+ 25250 25370
+ 9767 127
+ 12789 25583
+ 17 25584
+ 25585 25373
= 25586 1
+ 13293 25249
+ 25247 25588
+ 1 25589
+ 5 25590
+ 10798 25584
+ 13993 25592
+ 5 25593
+ 17 25594
= 25595 1
+ 5 25589
+ 1 25597
+ 17 25593
+ 5 25599
= 25600 8
= 25599 1
+ 5 25588
+ 25247 25603
+ 17 25592
+ 13993 25605
= 25606 25279
+ 17 25286
+ 10798 25
= 25608 25609
+ 5 113
= 25312 25611
all 25612
spec 34 5 2722
spec 25613 13293 25614
spec 25610 25249 25615
refl 25604
law 25617
subst 25607 25603 25251 25616 25618
+ 17 25279
+ 13993 25
= 25620 25621
spec 25613 25247 25614
spec 25622 25588 25623
subst 25602 25604 25252 25619 25624
refl 25598
law 25626
subst 25601 25597 25252 25625 25627
spec 25613 1 25614
spec 32 25589 25629
subst 25596 25598 25253 25628 25630
+ 25249 25370
+ 5 25632
+ 25584 25373
+ 17 25634
= 25635 25
= 25634 1
+ 13293 25248
+ 25247 25638
+ 1 25639
+ 12769 25640
+ 10798 25583
+ 13993 25642
+ 5 25643
+ 12789 25644
= 25645 1
+ 12769 25639
+ 1 25647
+ 12789 25643
+ 5 25649
= 25650 8
= 25649 1
+ 12769 25638
+ 25247 25653
+ 12789 25642
+ 13993 25655
= 25656 25279
+ 12789 25286
+ 12789 1
+ 10798 25659
= 25658 25660
+ 12925 1
+ 5 25662
= 25300 25663
all 25664
spec 34 12769 2722
spec 25665 13293 25666
spec 25661 25248 25667
refl 25654
law 25669
subst 25657 25653 25588 25668 25670
+ 12789 25279
+ 13993 25659
= 25672 25673
spec 25665 25247 25666
spec 25674 25638 25675
subst 25652 25654 25589 25671 25676
refl 25648
law 25678
subst 25651 25647 25589 25677 25679
+ 12789 8
+ 5 25659
= 25681 25682
spec 25665 1 25666
spec 25683 25639 25684
subst 25646 25648 25590 25680 25685
+ 25248 25370
+ 12769 25687
+ 25583 25373
+ 12789 25689
= 25690 25659
= 25689 1
+ 13293 112
+ 25247 25693
+ 1 25694
+ 9765 25695
+ 10798 127
+ 13993 25697
+ 5 25698
+ 9767 25699
= 25700 1
+ 9765 25694
+ 1 25702
+ 9767 25698
+ 5 25704
= 25705 8
= 25704 1
+ 9765 25693
+ 25247 25708
+ 9767 25697
+ 13993 25710
= 25711 25279
+ 9767 25286
+ 10798 25295
= 25713 25714
+ 12218 8
+ 5 12234
= 25716 25717
all 25718
spec 34 9765 2722
spec 25719 13293 25720
spec 25715 112 25721
refl 25709
law 25723
subst 25712 25708 25638 25722 25724
+ 9767 25279
+ 13993 25295
= 25726 25727
spec 25719 25247 25720
spec 25728 25693 25729
subst 25707 25709 25639 25725 25730
refl 25703
law 25732
subst 25706 25702 25639 25731 25733
+ 9767 8
+ 5 25295
= 25735 25736
spec 25719 1 25720
spec 25737 25694 25738
subst 25701 25703 25640 25734 25739
+ 112 25370
+ 9765 25741
+ 127 25373
+ 9767 25743
= 25744 25295
= 25743 1
+ 112 25369
+ 1 25747
+ 127 25372
+ 5 25749
= 25750 8
= 25749 1
+ 112 13293
+ 25247 25753
+ 127 10798
+ 13993 25755
= 25756 25279
spec 21690 13293 21691
refl 25754
law 25759
subst 25757 25753 25693 25758 25760
+ 127 25279
+ 13993 128
= 25762 25763
+ 379 8
+ 5 6643
= 25765 25766
all 25767
spec 34 112 2722
spec 25768 25247 25769
spec 25764 13293 25770
subst 25752 25754 25694 25761 25771
refl 25748
law 25773
subst 25751 25747 25694 25772 25774
+ 5 128
= 12262 25776
spec 25768 1 25769
spec 25777 25369 25778
subst 25746 25748 25695 25775 25779
refl 25742
law 25781
subst 25745 25741 25695 25780 25782
+ 25583 1
+ 9767 128
= 25784 25785
+ 12218 5
+ 25787 1
= 25788 25716
all 25789
spec 23 9765 2722
spec 25790 112 25791
spec 25786 25370 25792
subst 25692 25742 25696 25783 25793
subst 25692 25696 25640 25740 25794
refl 25688
law 25796
subst 25691 25687 25640 25795 25797
+ 25584 1
+ 12789 25784
= 25799 25800
spec 25302 25248 25303
spec 25801 25370 25802
subst 25637 25688 25641 25798 25803
subst 25637 25641 25590 25686 25804
refl 25633
law 25806
subst 25636 25632 25590 25805 25807
+ 25585 1
+ 17 25799
= 25809 25810
spec 25314 25249 25315
spec 25811 25370 25812
subst 25587 25633 25591 25808 25813
subst 25587 25591 25253 25631 25814
+ 25250 24116
+ 25585 25239
= 25817 25809
= 25239 1
* 25362 1
* 25366 5
= 25821 1
* 25361 1
+ 55 25823
* 25365 5
+ 963 25825
= 25826 1
+ 1 25823
+ 5 25825
= 25829 8
= 25825 1
* 12768 1
+ 25832 13301
* 12760 5
+ 25834 10806
= 25835 1
+ 25247 13301
+ 13993 10806
= 25838 25279
refl 25837
law 25840
subst 25839 13301 13293 13306 25841
= 25835 13957
= 25834 1
* 127 13293
* 379 10798
= 25846 1
* 13342 379
* 9765 1
* 5 13301
= 25849 25850
spec 85 127 13298
spec 25851 379 25852
* 13264 379
* 9778 527
= 25855 9758
spec 17857 1 17858
refl 25854
law 25858
subst 25856 13264 13342 25857 25859
= 1 25855
spec 13674 1 13675
spec 13249 379 25862
subst 25861 25854 25845 25863 25859
subst 25847 25854 25848 25860 25864
subst 25847 25848 25247 25853 25865
* 127 13301
* 379 10806
= 25868 13301
refl 25867
law 25870
subst 25869 13301 13293 13306 25871
spec 14167 1 14168
subst 25844 25867 25845 25872 25873
subst 25844 25845 25247 25866 25874
refl 25833
law 25876
subst 25843 25832 25247 25875 25877
subst 25836 25837 25369 25842 25878
* 25365 1
+ 14165 9731
= 25880 25881
* 25512 1
+ 14191 59
= 25883 25884
all 25885
spec 80 12768 2722
spec 25886 379 25887
spec 25882 1 25888
subst 25831 25833 25369 25879 25889
refl 25828
law 25891
subst 25830 25823 25369 25890 25892
+ 1 25825
= 25826 25894
refl 25824
law 25896
subst 25895 55 1 13959 25897
subst 25827 25828 25370 25893 25898
* 25366 1
+ 55 25880
= 25900 25901
spec 5918 25361 5919
spec 25902 1 25903
subst 25822 25824 25370 25899 25904
= 25239 64
subst 25906 23627 25362 25566 25242
subst 25819 25820 25370 25905 25907
refl 25816
law 25909
subst 25818 24116 25370 25908 25910
+ 1 25239
= 25245 25912
= 25236 1
= 25236 4357
= 25235 1
= 25235 70
refl 25232
law 25918
subst 25917 23627 25362 25566 25919
subst 25916 25396 25257 25436 25920
refl 25233
law 25922
subst 25915 25232 25257 25921 25923
subst 25914 25282 25250 25318 25924
+ 25233 24116
refl 25926
law 25927
subst 25913 25233 25250 25925 25928
subst 25246 25816 25582 25911 25929
subst 25246 25582 25253 25815 25930
subst 25246 25253 25226 25581 25931
subst 25238 24116 17 25244 25932
subst 25231 25233 527 25234 25933
mp 25227 25228 25934
intro 25935
mp 25224 2722 25936
intro 25937
gen 25938
mp 25219 2722 25939
intro 25940
dne 25941
mp 25216 2722 25942
intro 25943
gen 25944
mp 480 25211 25945
intro 25946
dne 25947
mp 494 25205 25948
intro 25949
intro 25950
intro 25951
gen 25952
gen 25953
gen 25954
gen 25955
gen 25956
mp 504 25198 25957
intro 25958
+ 14596 17
* 681 25960
+ 112 25961
= 25962 1
* 1 9750
* 112 112
* 17 25965
* 1 25966
+ 17 9750
+ 5 25968
+ 25967 25969
+ 25964 25970
+ 12756 25971
+ 64 25972
* 5 25960
+ 25974 112
* 25975 576
+ 25976 17
= 1 25977
= 25977 1
+ 25967 25968
+ 25964 25980
+ 12756 25981
+ 64 25982
+ 25983 5
* 5 21626
* 127 127
* 112 25986
* 5 25987
+ 112 21626
+ 25988 25989
+ 25985 25990
+ 12801 25991
+ 9748 25992
+ 25993 17
= 25994 1
+ 25982 5
+ 64 25996
+ 25992 17
+ 9748 25998
= 25999 13512
= 25998 1
+ 25981 5
+ 12756 26002
+ 25991 17
+ 12801 26004
= 26005 12830
= 26004 1
+ 25980 5
+ 25964 26008
+ 25990 17
+ 25985 26010
+ 25985 1
= 26011 26012
= 26010 1
+ 25968 5
+ 25967 26015
+ 25989 17
+ 25988 26017
+ 25988 1
= 26018 26019
= 26017 1
+ 5 9750
+ 17 26022
+ 112 25
+ 17 113
= 26024 26025
all 25777
spec 34 17 2722
spec 26027 5 26028
spec 26026 9750 26029
+ 17 13490
+ 21626 17
+ 112 26032
= 26033 113
+ 21626 1
+ 1 21626
= 26035 26036
spec 15 9750 2722
spec 26037 5 26038
refl 26031
law 26040
subst 26034 13490 26022 26039 26041
+ 25989 1
+ 112 26035
= 26043 26044
spec 12264 9750 12265
spec 26045 5 26046
subst 26021 26031 26023 26042 26047
subst 26021 26023 25969 26030 26048
refl 26016
law 26050
subst 26020 26015 25969 26049 26051
+ 25990 1
+ 25988 26043
= 26053 26054
* 379 379
* 127 26056
* 17 26057
+ 26058 5
+ 26059 1
+ 26058 8
= 26060 26061
all 26062
spec 23 25967 2722
spec 26063 25968 26064
spec 26055 5 26065
subst 26014 26016 25970 26052 26066
refl 26009
law 26068
subst 26013 26008 25970 26067 26069
+ 25991 1
+ 25985 26053
= 26071 26072
* 17 12768
+ 26074 5
+ 26075 1
+ 26074 8
= 26076 26077
all 26078
spec 23 25964 2722
spec 26079 25980 26080
spec 26073 5 26081
subst 26007 26009 25971 26070 26082
refl 26003
law 26084
subst 26006 26002 25971 26083 26085
+ 25992 1
+ 12801 26071
= 26087 26088
spec 13204 25981 13205
spec 26089 5 26090
subst 26001 26003 25972 26086 26091
refl 25997
law 26093
subst 26000 25996 25972 26092 26094
+ 25993 1
+ 9748 26087
= 26096 26097
spec 14422 25982 14423
spec 26098 5 26099
subst 25995 25997 25973 26095 26100
= 25977 42
= 25976 1
+ 25964 17
+ 64 26104
* 26105 2453
+ 25985 112
+ 9748 26107
* 26108 7490
= 26109 1
+ 64 12756
+ 26111 25981
+ 9748 12801
+ 26113 1
+ 9748 12830
= 26114 26115
spec 14422 12756 14423
spec 26116 25981 26117
* 64 2453
* 26104 2453
+ 26119 26120
* 9748 7490
* 26107 7490
+ 26122 26123
= 26124 1
+ 26111 26120
+ 26113 26123
= 26127 26114
= 26123 1
+ 25964 25967
+ 26130 25968
+ 25985 25988
+ 26132 1
+ 25985 26019
= 26133 26134
spec 26079 25967 26080
spec 26135 25968 26136
* 25964 2453
* 17 2453
+ 26138 26139
* 25985 7490
* 112 7490
+ 26141 26142
= 26143 1
+ 26130 26139
+ 26132 26142
= 26146 26133
= 26142 1
+ 25408 9750
+ 16453 21626
= 26150 26036
spec 53 17 2722
refl 26149
law 26153
subst 26151 25408 17 26152 26154
* 112 231
+ 16453 253
= 26156 26157
* 127 8
+ 17852 13264
= 26159 26160
all 26161
spec 74 17 2722
spec 26162 51 26163
spec 26158 112 26164
subst 26148 26149 25968 26155 26165
refl 26145
law 26167
subst 26147 26139 25968 26166 26168
+ 1 26142
= 26143 26170
= 26141 1
* 25964 51
* 25964 112
+ 26173 26174
* 25985 51
* 25985 127
+ 26176 26177
= 26178 1
+ 25964 26174
+ 25985 26177
= 26181 26012
= 26177 1
* 9750 112
* 1 26184
* 21626 127
* 5 26186
= 26187 59
* 21626 1
* 112 13264
= 26189 26190
* 17852 1
* 127 59
= 26192 26193
all 26194
spec 86 17 2722
spec 26195 112 26196
spec 26191 112 26197
refl 26185
law 26199
subst 26188 26184 25966 26198 26200
* 25985 1
* 5 26189
= 26202 26203
spec 85 9750 13298
spec 26204 112 26205
subst 26183 26185 25967 26201 26206
refl 26180
law 26208
subst 26182 26174 25967 26207 26209
+ 1 26177
= 26178 26211
spec 53 25964 2722
refl 26175
law 26214
subst 26212 26173 25964 26213 26215
subst 26179 26180 26130 26210 26216
* 25985 231
+ 26176 26202
= 26218 26219
* 26074 8
* 26074 5
* 26074 1
+ 26222 26223
= 26221 26224
all 26225
spec 74 25964 2722
spec 26226 51 26227
spec 26220 112 26228
subst 26172 26175 26130 26217 26229
refl 26140
law 26231
subst 26171 26138 26130 26230 26232
subst 26144 26145 26131 26169 26233
* 26107 1
+ 26202 253
= 26235 26236
* 26075 1
+ 26223 59
= 26238 26239
all 26240
spec 80 25964 2722
spec 26241 17 26242
spec 26237 2453 26243
subst 26129 26140 26131 26234 26244
subst 26129 26131 25981 26137 26245
refl 26126
law 26247
subst 26128 26120 25981 26246 26248
+ 1 26123
= 26124 26250
= 26122 1
* 64 51
+ 26253 13437
* 9748 51
+ 26255 13440
= 26256 1
+ 64 13437
+ 9748 13440
= 26259 13512
refl 26258
law 26261
subst 26260 13437 12756 13482 26262
+ 1 13440
= 26256 26264
spec 53 64 2722
refl 26254
law 26267
subst 26265 26253 64 26266 26268
subst 26257 26258 26111 26263 26269
* 9748 231
+ 26255 13478
= 26271 26272
spec 14382 51 14383
spec 26273 112 26274
subst 26252 26254 26111 26270 26275
refl 26121
law 26277
subst 26251 26119 26111 26276 26278
subst 26125 26126 26112 26249 26279
* 26108 1
+ 13478 26235
= 26281 26282
spec 13494 26104 13495
spec 26283 2453 26284
subst 26110 26121 26112 26280 26285
subst 26110 26112 25983 26118 26286
* 26105 298
* 26108 576
= 26289 26281
refl 26288
law 26291
subst 26290 298 2453 21707 26292
* 1 576
= 25976 26294
= 25975 1
+ 64 25964
+ 26297 17
+ 9748 25985
+ 26299 1
+ 9748 26012
= 26300 26301
spec 14422 25964 14423
spec 26302 17 26303
= 25975 16554
= 25974 1
* 1 26022
* 5 25
+ 9748 59
= 26308 26309
spec 73 5 25454
spec 26310 9750 26311
= 25974 59
= 25960 1
= 25960 42
= 13264 13342
spec 66 112 2722
spec 26316 17 26317
refl 460
law 26319
subst 26315 363 9750 26318 26320
subst 26314 13490 26022 26039 26321
refl 463
law 26323
subst 26313 460 26022 26322 26324
subst 26306 26307 26297 26312 26325
refl 464
law 26327
subst 26305 463 26297 26326 26328
subst 26296 26298 26105 26304 26329
refl 465
law 26331
subst 26295 464 26105 26330 26332
subst 26103 26288 26106 26293 26333
subst 26103 26106 25983 26287 26334
refl 466
law 26336
subst 26102 465 25983 26335 26337
subst 25979 25984 25973 26101 26338
subst 25978 466 25973 26339 26337
+ 25967 26022
+ 25964 26341
+ 12756 26342
+ 64 26343
+ 17 26344
+ 17 21626
+ 25988 26346
+ 25985 26347
+ 12801 26348
+ 9748 26349
+ 112 26350
= 26351 1
+ 17 26343
+ 64 26353
+ 112 26349
+ 9748 26355
= 26356 13512
= 26355 1
+ 17 26342
+ 12756 26359
+ 112 26348
+ 12801 26361
= 26362 12830
= 26361 1
+ 17 26341
+ 25964 26365
+ 112 26347
+ 25985 26367
= 26368 26012
= 26367 1
+ 25967 26023
+ 112 26346
+ 25988 26372
= 26373 26019
refl 26371
law 26375
subst 26374 26023 25969 26030 26376
+ 112 26019
+ 25988 113
= 26378 26379
spec 26027 25967 26028
spec 26380 26022 26381
subst 26370 26371 25970 26377 26382
refl 26366
law 26384
subst 26369 26365 25970 26383 26385
+ 112 26012
+ 25985 113
= 26387 26388
spec 26027 25964 26028
spec 26389 26341 26390
subst 26364 26366 25971 26386 26391
refl 26360
law 26393
subst 26363 26359 25971 26392 26394
+ 112 12830
+ 12801 113
= 26396 26397
spec 26027 12756 26028
spec 26398 26342 26399
subst 26358 26360 25972 26395 26400
refl 26354
law 26402
subst 26357 26353 25972 26401 26403
+ 112 13512
+ 9748 113
= 26405 26406
spec 26027 64 26028
spec 26407 26343 26408
subst 26352 26354 25973 26404 26409
= 25962 113
= 25961 1
+ 1 9782
+ 51 26413
* 26414 26022
+ 51 17848
* 26416 26346
= 26417 1
+ 12756 26130
+ 64 26419
+ 26022 26420
+ 12801 26132
+ 9748 26422
+ 26346 26423
= 26424 1
+ 25967 9750
+ 25964 26426
+ 12756 26427
+ 64 26428
+ 5 26429
+ 25988 21626
+ 25985 26431
+ 12801 26432
+ 9748 26433
+ 17 26434
= 26435 1
+ 5 26428
+ 64 26437
+ 17 26433
+ 9748 26439
= 26440 13512
= 26439 1
+ 5 26427
+ 12756 26443
+ 17 26432
+ 12801 26445
= 26446 12830
= 26445 1
+ 5 26426
+ 25964 26449
+ 17 26431
+ 25985 26451
= 26452 26012
+ 17 26019
+ 25988 25
= 26454 26455
spec 25613 25967 25614
spec 26456 9750 26457
refl 26450
law 26459
subst 26453 26449 26341 26458 26460
+ 17 26012
+ 25985 25
= 26462 26463
spec 25613 25964 25614
spec 26464 26426 26465
subst 26448 26450 26342 26461 26466
refl 26444
law 26468
subst 26447 26443 26342 26467 26469
+ 17 12830
+ 12801 25
= 26471 26472
spec 25613 12756 25614
spec 26473 26427 26474
subst 26442 26444 26343 26470 26475
refl 26438
law 26477
subst 26441 26437 26343 26476 26478
+ 17 13512
+ 9748 25
= 26480 26481
spec 25613 64 25614
spec 26482 26428 26483
subst 26436 26438 26344 26479 26484
+ 9750 26420
+ 5 26486
+ 21626 26423
+ 17 26488
= 26489 25
= 26488 1
+ 9750 26419
+ 64 26492
+ 21626 26422
+ 9748 26494
= 26495 13512
= 26494 1
+ 9750 26130
+ 12756 26498
+ 21626 26132
+ 12801 26500
= 26501 12830
= 26500 1
+ 9750 25967
+ 25964 26504
+ 21626 25988
+ 25985 26506
= 26507 26012
spec 26037 25967 26038
refl 26505
law 26510
subst 26508 26504 26426 26509 26511
+ 21626 26012
+ 25985 26035
= 26513 26514
+ 12768 8
+ 5 21637
= 26516 26517
all 26518
spec 34 9750 2722
spec 26519 25964 26520
spec 26515 25967 26521
subst 26503 26505 26427 26512 26522
refl 26499
law 26524
subst 26502 26498 26427 26523 26525
+ 21626 12830
+ 12801 26035
= 26527 26528
spec 26519 12756 26520
spec 26529 26130 26530
subst 26497 26499 26428 26526 26531
refl 26493
law 26533
subst 26496 26492 26428 26532 26534
+ 21626 13512
+ 9748 26035
= 26536 26537
spec 26519 64 26520
spec 26538 26419 26539
subst 26491 26493 26429 26535 26540
refl 26487
law 26542
subst 26490 26486 26429 26541 26543
+ 26346 1
+ 17 26035
= 26545 26546
spec 25314 9750 25315
spec 26547 26420 26548
subst 26425 26487 26430 26544 26549
subst 26425 26430 26344 26485 26550
* 51 26022
* 26413 26022
+ 26552 26553
* 51 26346
* 17848 26346
+ 26555 26556
= 26557 1
+ 26022 26553
+ 26346 26556
= 26560 26545
= 26556 1
+ 12756 25967
+ 26297 26563
+ 12801 25988
+ 26299 26565
= 26566 1
+ 25964 26563
+ 64 26568
+ 25985 26565
+ 9748 26570
= 26571 13512
+ 25985 12830
+ 12801 26012
= 26573 26574
+ 26074 1
+ 5 26576
= 26077 26577
all 26578
spec 34 25964 2722
spec 26579 12756 26580
spec 26575 25967 26581
refl 26569
law 26583
subst 26572 26568 26419 26582 26584
spec 26302 26563 26303
subst 26567 26569 26420 26585 26586
* 9782 26022
+ 26307 26588
* 5 26346
* 12766 26346
+ 26590 26591
= 26592 1
+ 26297 26588
+ 26299 26591
= 26595 26300
= 26591 1
* 9782 5
* 9782 9750
+ 26598 26599
* 12766 17
* 12766 21626
+ 26601 26602
= 26603 1
+ 12756 26599
+ 12801 26602
= 26606 12830
= 26602 1
* 112 9750
* 1 26609
* 127 21626
* 5 26611
= 26612 59
= 26611 1
* 363 112
* 14596 127
= 26616 13342
refl 26615
law 26618
subst 26617 363 9750 26318 26619
= 1 26616
* 14596 1
* 127 253
= 26622 26623
spec 13250 17 13251
spec 26624 112 26625
subst 26621 26615 26609 26626 26619
subst 26614 26615 26184 26620 26627
subst 26614 26184 25966 26198 26628
refl 26610
law 26630
subst 26613 26609 25966 26629 26631
* 12766 1
* 5 13264
= 26633 26634
spec 85 112 13298
spec 26635 9750 26636
subst 26608 26610 25967 26632 26637
refl 26605
law 26639
subst 26607 26599 25967 26638 26640
+ 1 26602
= 26603 26642
= 26601 1
* 1 148
* 5 146
= 26646 59
spec 26316 5 26317
refl 26645
law 26649
subst 26647 148 12755 26648 26650
spec 26635 5 26636
subst 26644 26645 12756 26651 26652
refl 26600
law 26654
subst 26643 26598 12756 26653 26655
subst 26604 26605 26563 26641 26656
* 12766 25
+ 26601 26633
= 26658 26659
* 9743 8
* 9743 5
* 9743 1
+ 26662 26663
= 26661 26664
all 26665
spec 74 9782 2722
spec 26666 5 26667
spec 26660 9750 26668
subst 26597 26600 26563 26657 26669
refl 26594
law 26671
subst 26596 26588 26563 26670 26672
+ 1 26591
= 26592 26674
refl 26589
law 26676
subst 26675 26307 26297 26312 26677
subst 26593 26594 26564 26673 26678
* 17848 1
+ 59 26633
= 26680 26681
spec 79 9782 25479
spec 26682 26022 26683
subst 26562 26589 26564 26679 26684
subst 26562 26564 26420 26587 26685
refl 26559
law 26687
subst 26561 26553 26420 26686 26688
+ 1 26556
= 26557 26690
= 26555 1
* 51 9750
+ 963 26693
* 51 21626
+ 12130 26695
= 26696 1
+ 5 26693
+ 17 26695
= 26699 25
spec 56 9750 2722
refl 26698
law 26702
subst 26700 26693 9750 26701 26703
+ 1 26695
= 26696 26705
refl 26694
law 26707
subst 26706 963 5 13581 26708
subst 26697 26698 26022 26704 26709
* 51 25
+ 12130 55
= 26711 26712
spec 5572 5 5573
spec 26713 9750 26714
subst 26692 26694 26022 26710 26715
refl 26554
law 26717
subst 26691 26552 26022 26716 26718
subst 26558 26559 26421 26689 26719
* 26416 1
+ 55 26680
= 26721 26722
spec 5918 26413 5919
spec 26723 26022 26724
subst 26418 26554 26421 26720 26725
subst 26418 26421 26344 26551 26726
* 26414 460
* 26416 25960
= 26729 26721
refl 26728
law 26731
subst 26730 460 26022 26322 26732
* 1 25960
= 25961 26734
= 681 1
+ 26413 51
+ 17848 51
= 26738 1
+ 51 9782
+ 1 26740
+ 5 231
= 26742 5878
spec 34 1 2722
spec 33 51 26744
spec 26743 9782 26745
+ 9782 51
+ 1 26747
+ 12766 51
+ 5 26749
= 26750 8
+ 12766 1
+ 1 12766
= 26752 26753
spec 15 9782 2722
spec 26754 51 26755
refl 26748
law 26757
subst 26751 26747 26740 26756 26758
+ 17848 1
+ 5 26752
= 26760 26761
spec 22 9782 25355
spec 26762 51 26763
subst 26739 26748 26741 26759 26764
subst 26739 26741 26414 26746 26765
s 26413
= 1 26738
+ 26413 0
s 26769
s 17898
= 26771 193
add0 26413
law 26773
refl 26770
law 26775
subst 26772 26769 26413 26774 26776
addS 26413 0
law 26778
subst 26739 26770 26767 26777 26779
refl 26737
law 26781
subst 26768 26737 26767 26780 26782
= 681 193
= 583 1
* 2453 1
= 17850 1
+ 55 253
= 17853 1
+ 1 253
= 17855 8
spec 26316 1 26317
refl 26790
law 26793
subst 26791 253 9782 26792 26794
+ 1 17852
= 17853 26796
refl 26788
law 26798
subst 26797 55 1 13959 26799
subst 26789 26790 26413 26795 26800
* 7490 1
+ 55 13264
= 26802 26803
spec 5918 112 5919
spec 26804 1 26805
subst 26787 26788 26413 26801 26806
= 583 64
refl 303
law 26809
subst 26808 298 2453 21707 26810
subst 26785 26786 26413 26807 26811
refl 459
law 26813
subst 26784 303 26413 26812 26814
subst 26736 26767 26737 26783 26815
subst 26736 26737 26414 26766 26816
refl 461
law 26818
subst 26735 459 26414 26817 26819
subst 26412 26728 26415 26733 26820
subst 26412 26415 26344 26727 26821
refl 462
law 26823
subst 26411 461 26344 26822 26824
subst 25963 26345 25973 26410 26825
subst 25963 25973 466 26340 26826
gen 26827
gen 26828
gen 26829
gen 26830
mp 471 25959 26831
intro 26832
imp 438 24829
all 26834
imp 26835 89
all 26836
imp 26837 89
imp 204 26838
all 26839
spec 26839 1 2722
spec 92 1 2722
mp 92 26841 26842
intro 26843
imp 302 24829
all 26845
imp 26846 89
all 26847
imp 26848 89
imp 394 26849
imp 26839 26850
all 26851
imp 1801 449
all 26853
imp 26854 89
all 26855
imp 26856 89
imp 97 26857
ind 26839
* 6 112
s 26860
* 26861 1
* 318 0
s 26863
= 26862 26864
imp 26865 89
all 26866
imp 26867 89
imp 1801 26868
all 26869
spec 26855 0 2722
spec 181 1 2722
imp 97 186
imp 981 26873
all 15427
spec 125 193 2722
spec 26875 0 26876
spec 26874 1 26877
mp 1801 26878 2722
mp 97 26879 7679
mp 180 26872 26880
intro 26881
dne 26882
intro 26883
gen 26884
mp 26870 26871 26885
intro 26886
intro 26887
mp 26858 26859 26888
spec 24075 5 24076
mp 102 26890 24078
mp 394 26891 2722
mp 204 2722 26892
* 23658 17
s 26894
= 24839 26895
imp 26896 89
all 26897
imp 26898 89
imp 9115 26899
all 26900
imp 26901 89
all 26902
imp 26903 89
* 399 5
= 26905 25017
imp 26906 89
all 26907
imp 26908 89
imp 26909 89
all 26910
* 529 5
= 26912 25028
imp 26913 89
all 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 2745 26919
imp 8911 26920
imp 23656 26921
imp 15571 26922
imp 15575 23702
imp 244 26924
all 26925
* 700 5
s 25053
= 26927 26928
imp 26929 89
all 26930
imp 26931 89
imp 26932 89
all 26933
imp 26934 89
imp 394 26935
imp 7804 26936
imp 26926 26937
imp 3096 26938
all 26939
= 59 705
imp 26941 89
all 26942
imp 26943 89
imp 378 26944
imp 244 26945
all 26946
* 1044 5
* 20197 1
s 26949
= 26948 26950
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
all 26955
imp 26956 89
imp 394 26957
imp 390 26958
imp 26947 26959
imp 16778 26960
all 26961
all 26962
spec 415 112 2722
spec 26963 17 26964
spec 26940 17 26965
spec 26923 5 26966
mp 374 26967 2722
mp 386 26968 2722
spec 92 17 2722
mp 8855 26969 26970
mp 1065 26971 2722
= 7 578
imp 26973 89
all 26974
imp 26975 89
* 25138 17
s 26977
= 25166 26978
imp 26979 89
all 26980
imp 26981 89
imp 26976 26982
all 26983
imp 26984 89
all 26985
imp 26986 89
= 7 893
imp 26988 89
all 26989
imp 26990 89
* 23880 1
* 23911 17
s 26993
= 26992 26994
imp 26995 89
all 26996
imp 26997 89
imp 26991 26998
all 26999
imp 27000 89
all 27001
imp 27002 89
* 127 26978
+ 27004 17
* 25138 27005
s 27006
= 25166 27007
imp 27008 89
all 27009
imp 27010 89
imp 26976 27011
all 27012
* 17 25017
+ 27014 1
spec 27001 27015 2722
* 1044 1
= 27017 5
imp 27018 89
all 27019
imp 27020 89
s 25239
* 24888 27022
* 112 27022
+ 27024 5
* 23658 27025
s 27026
= 1 27007
* 25138 1
s 27029
* 127 27030
+ 27031 1
* 25138 27032
s 27033
* 25140 27030
= 27034 27035
* 23911 1
s 27037
* 5 27038
+ 27039 1
* 23911 27040
s 27041
* 23911 5
s 27043
* 27044 27038
= 27042 27045
all 27046
spec 426 23658 2722
spec 27047 112 27048
spec 27036 5 27049
refl 27027
law 27051
subst 27028 27027 27023 27050 27052
imp 5407 89
* 25140 26978
= 25166 27055
imp 27056 89
all 27057
imp 27058 89
* 23911 379
s 27060
= 27017 27061
imp 27062 89
all 27063
imp 27064 89
* 27061 5
= 27017 27066
imp 27067 89
all 27068
imp 27069 89
imp 27065 27070
= 25097 17
imp 27072 89
all 27073
imp 27074 89
= 25097 69
imp 27076 89
all 27077
imp 27078 89
imp 27075 27079
all 27080
* 193 527
s 27082
spec 264 27083 2722
spec 27081 24888 27084
spec 27071 27022 27085
= 26992 27061
imp 27087 89
all 27088
imp 27089 89
imp 15674 27090
spec 27091 1 2722
spec 209 127 24776
spec 267 1 2722
spec 266 127 27094
mp 26976 27095 2722
mp 884 27093 27096
mp 27054 27097 2722
mp 776 27092 27098
mp 25170 27086 27099
mp 27059 2722 27100
intro 27101
* 23911 112
s 27103
* 27061 27104
= 26992 27105
imp 27106 89
all 27107
imp 27108 89
subst 1302 1 127 2722 5343
* 893 705
s 27111
* 27112 1
= 27113 5
imp 27114 89
all 27115
imp 27116 89
* 27022 24888
= 1 27055
* 25140 1
* 1 25140
= 27120 27121
spec 66 24888 2722
spec 27122 27022 27123
refl 27023
law 27125
subst 27119 27023 27118 27124 27126
* 20167 1
= 27128 26978
imp 27129 89
all 27130
imp 27131 89
= 27113 27104
imp 27133 89
all 27134
imp 27135 89
* 27104 5
= 27113 27137
imp 27138 89
all 27139
imp 27140 89
imp 27136 27141
* 1241 798
s 27143
* 27144 1
= 27145 17
imp 27146 89
all 27147
imp 27148 89
= 27145 69
imp 27150 89
all 27151
imp 27152 89
imp 27149 27153
all 27154
spec 264 20138 2722
spec 27155 27022 27156
spec 27142 24888 27157
* 20138 17
= 27159 27022
spec 27130 17 2722
mp 27160 27161 2722
intro 27162
mp 27132 27158 27163
subst 27117 27118 27023 27127 27164
subst 27109 127 1 27110 27165
mp 27059 2722 27166
intro 27167
mp 27054 27102 27168
intro 27169
dne 27170
subst 27021 27023 27027 27053 27171
intro 27172
gen 27173
mp 27013 27016 27174
intro 27175
mp 27003 2722 27176
intro 27177
gen 27178
mp 26908 2722 27179
intro 27180
dne 27181
mp 26987 2722 27182
intro 27183
gen 27184
mp 26911 26972 27185
intro 27186
dne 27187
mp 26904 2722 27188
intro 27189
gen 27190
mp 26837 26893 27191
intro 27192
dne 27193
intro 27194
intro 27195
gen 27196
mp 26852 26889 27197
mp 26840 26844 27198
intro 27199
intro 27200
gen 27201
gen 27202
mp 458 26833 27203
intro 27204
s 148
* 17 27206
+ 27207 5
* 112 27208
s 27209
= 27210 1
* 17 17
* 5 27212
* 1 27213
+ 13523 9748
+ 27214 27215
+ 51 27216
s 363
* 27218 27206
= 1 27219
= 27219 1
+ 51 9748
+ 51 13523
* 27222 27223
+ 51 9750
+ 51 12755
* 27225 27226
= 27227 1
+ 27214 9748
+ 27223 27229
* 5 25966
+ 27231 9750
+ 27226 27232
= 27233 1
+ 13523 27229
+ 51 27235
+ 12755 27232
+ 51 27237
= 27238 231
+ 27231 1
+ 12755 27240
+ 12755 1
+ 27231 27242
= 27241 27243
+ 12800 8
+ 12800 1
+ 5 27246
= 27245 27247
all 27248
spec 34 13523 2722
spec 27249 27214 27250
spec 27244 9748 27251
refl 27236
law 27253
subst 27239 27235 27216 27252 27254
+ 27226 1
+ 51 27242
= 27256 27257
spec 5880 13523 5881
spec 27258 27229 27259
subst 27234 27236 27217 27255 27260
* 51 27223
* 9748 27223
+ 27262 27263
* 51 27226
* 9750 27226
+ 27265 27266
= 27267 1
+ 27223 27263
+ 27226 27266
= 27270 27256
= 27266 1
+ 9748 27214
+ 9750 1
+ 1 9750
= 27274 27275
spec 15 9748 2722
spec 27276 27214 27277
* 9748 13523
+ 26255 27279
* 9750 51
* 9750 12755
+ 27281 27282
= 27283 1
+ 9748 27279
+ 9750 27282
= 27286 27274
= 27282 1
* 1 27212
* 5 27289
* 5 25965
* 17 27291
= 27292 1
* 64 27212
spec 13480 27212 13481
* 59 27212
* 69 25965
* 1 25965
= 27297 27298
refl 27296
law 27300
subst 27299 59 64 13526 27301
= 1 27297
spec 84 27212 13531
subst 27303 27296 27290 27304 27301
subst 27293 27296 27294 27302 27305
subst 27293 27294 27214 27295 27306
* 17 13523
* 5 27308
* 112 12755
* 17 27310
= 27311 70
= 27310 1
* 13523 17
* 12755 1
* 5 253
= 27315 27316
spec 85 17 13298
spec 27317 17 27318
* 70 17
* 148 112
= 27321 9782
spec 9805 1 9806
refl 27320
law 27324
subst 27322 70 13523 27323 27325
= 1 27321
spec 26195 1 26196
spec 9773 17 27328
subst 27327 27320 27308 27329 27325
subst 27313 27320 27314 27326 27330
subst 27313 27314 27289 27319 27331
refl 27309
law 27333
subst 27312 27308 27289 27332 27334
spec 9816 13523 9817
subst 27288 27309 27290 27335 27336
subst 27288 27290 27214 27307 27337
refl 27285
law 27339
subst 27287 27279 27214 27338 27340
+ 1 27282
= 27283 27342
spec 53 9748 2722
refl 27280
law 27345
subst 27343 26255 9748 27344 27346
subst 27284 27285 27273 27341 27347
* 9750 231
+ 27281 9814
= 27349 27350
* 21626 8
* 21626 5
+ 27353 26189
= 27352 27354
all 27355
spec 74 9748 2722
spec 27356 51 27357
spec 27351 13523 27358
subst 27272 27280 27273 27348 27359
subst 27272 27273 27229 27278 27360
refl 27269
law 27362
subst 27271 27263 27229 27361 27363
+ 1 27266
= 27267 27365
= 27265 1
* 51 13523
+ 5546 27368
* 51 12755
+ 5546 27370
= 27371 1
+ 51 27368
+ 51 27370
= 27374 231
spec 56 13523 2722
refl 27373
law 27377
subst 27375 27368 13523 27376 27378
+ 1 27370
= 27371 27380
refl 27369
law 27382
subst 27381 5546 51 5561 27383
subst 27372 27373 27223 27379 27384
spec 5568 13523 5574
subst 27367 27369 27223 27385 27386
refl 27264
law 27388
subst 27366 27262 27223 27387 27389
subst 27268 27269 27230 27364 27390
* 27225 1
+ 55 9814
= 27392 27393
spec 5918 9748 5919
spec 27394 27223 27395
subst 27228 27264 27230 27391 27396
subst 27228 27230 27217 27261 27397
* 27222 417
* 27225 27206
= 27400 27392
= 27206 1
+ 13523 51
+ 1 12755
= 27242 27404
spec 15 13523 2722
spec 27405 51 27406
s 13523
+ 12755 51
= 1 27409
= 27409 1
+ 13523 0
s 27412
+ 12755 0
s 27414
= 27415 193
add0 13523
law 27417
refl 27413
law 27419
subst 27416 27412 13523 27418 27420
addS 13523 0
law 27422
subst 27411 27413 27408 27421 27423
refl 27403
law 27425
subst 27410 27403 27408 27424 27426
= 27206 193
refl 417
law 27429
subst 27428 70 13523 27323 27430
subst 27402 27408 27403 27427 27431
subst 27402 27403 27223 27407 27432
refl 27399
law 27434
subst 27401 417 27223 27433 27435
* 1 27206
= 27219 27437
= 27218 1
+ 9748 51
spec 27276 51 27277
s 9748
+ 9750 51
= 1 27443
= 27443 1
+ 9748 0
s 27446
+ 9750 0
s 27448
= 27449 193
add0 9748
law 27451
refl 27447
law 27453
subst 27450 27446 9748 27452 27454
addS 9748 0
law 27456
subst 27445 27447 27442 27455 27457
refl 27440
law 27459
subst 27444 27440 27442 27458 27460
= 27218 193
refl 422
law 27463
subst 27462 69 9748 9807 27464
subst 27439 27442 27440 27461 27465
subst 27439 27440 27222 27441 27466
refl 423
law 27468
subst 27438 422 27222 27467 27469
subst 27221 27399 27224 27436 27470
subst 27221 27224 27217 27398 27471
subst 27220 423 27217 27472 27469
+ 27216 51
+ 12755 9750
+ 27231 27475
+ 27476 51
= 27477 1
+ 51 27215
+ 27214 27479
+ 27231 231
+ 51 27240
= 27481 27482
* 17 25987
+ 27484 8
+ 27484 1
+ 5 27486
= 27485 27487
all 27488
spec 34 27214 2722
spec 27489 51 27490
spec 27483 27215 27491
+ 27215 51
+ 27214 27493
+ 27475 51
+ 27231 27495
= 27496 27240
= 27495 1
+ 13523 27222
+ 12755 231
= 27500 27257
spec 27249 51 27250
spec 27501 9748 27502
+ 13523 27440
+ 12755 27443
= 27505 27242
refl 27504
law 27507
subst 27506 27440 27222 27441 27508
+ 27475 1
+ 12755 27274
= 27510 27511
+ 12800 5
+ 27513 1
= 27514 27245
all 27515
spec 23 13523 2722
spec 27516 9748 27517
spec 27512 51 27518
subst 27498 27504 27499 27509 27519
subst 27498 27499 27479 27503 27520
refl 27494
law 27522
subst 27497 27493 27479 27521 27523
+ 27476 1
+ 27231 27510
= 27525 27526
+ 27484 5
+ 27528 1
= 27529 27485
all 27530
spec 23 27214 2722
spec 27531 27215 27532
spec 27527 51 27533
subst 27478 27494 27480 27524 27534
subst 27478 27480 27217 27492 27535
s 27216
= 1 27477
+ 27216 0
s 27539
+ 27476 0
s 27541
= 27542 193
add0 27216
law 27544
refl 27540
law 27546
subst 27543 27539 27216 27545 27547
addS 27216 0
law 27549
subst 27478 27540 27537 27548 27550
refl 27474
law 27552
subst 27538 27474 27537 27551 27553
= 27210 193
= 27209 1
* 1 9748
+ 27557 5
+ 1 27558
* 17 27559
* 5 9750
+ 27561 17
+ 5 27562
* 112 27563
= 27564 1
* 17 27558
+ 70 27566
* 112 27562
+ 148 27568
= 27569 1
+ 13523 27566
+ 12755 27568
= 27572 27242
= 27568 1
* 17 27557
+ 27575 69
* 112 27561
+ 27577 363
= 27578 1
+ 27214 69
+ 27231 363
= 27581 27240
refl 27580
law 27583
subst 27582 69 9748 9807 27584
+ 1 363
= 27578 27586
= 27577 1
* 17 9748
* 1 27589
* 5 26609
= 27591 59
= 26609 1
* 9748 17
spec 9816 17 9817
* 69 17
= 26615 9782
refl 27596
law 27598
subst 27597 69 9748 9807 27599
= 1 26615
* 363 1
* 112 70
= 27602 27603
spec 26195 5 26196
spec 27604 17 27605
subst 27601 27596 27589 27606 27599
subst 27593 27596 27594 27600 27607
subst 27593 27594 27213 27595 27608
refl 27590
law 27610
subst 27592 27589 27213 27609 27611
* 13523 9748
spec 27317 9748 27318
* 70 9748
* 148 9750
= 27616 25964
refl 27615
law 27618
subst 27617 70 13523 27323 27619
= 1 27616
spec 9773 9748 27328
subst 27621 27615 27575 27622 27619
subst 27588 27615 27613 27620 27623
subst 27588 27613 27590 27614 27624
subst 27588 27590 27214 27612 27625
refl 27576
law 27627
subst 27587 27575 27214 27626 27628
subst 27579 27580 27229 27585 27629
+ 27561 1
* 112 27631
+ 27577 253
= 27632 27633
spec 26162 27557 26163
spec 27634 5 27635
subst 27574 27576 27229 27630 27636
refl 27571
law 27638
subst 27573 27566 27229 27637 27639
+ 1 27568
= 27569 27641
refl 27567
law 27643
subst 27642 70 13523 27323 27644
subst 27570 27571 27235 27640 27645
spec 26162 1 26163
spec 13940 27558 27647
subst 27565 27567 27235 27646 27648
subst 27565 27235 27216 27252 27649
= 27209 253
= 27208 1
+ 27558 1
+ 27562 5
= 27654 1
+ 27557 13
+ 27561 8
+ 5 27631
= 27657 27658
* 17 21626
+ 27660 8
+ 27660 1
+ 5 27662
= 27661 27663
all 27664
spec 34 27557 2722
spec 27665 1 27666
spec 27659 5 27667
+ 27557 8
+ 27561 18
= 27670 27631
refl 27669
law 27672
subst 27671 8 13 25571 27673
+ 27562 1
+ 27561 25
= 27675 27676
+ 27660 5
+ 27678 1
= 27679 27661
all 27680
spec 23 27557 2722
spec 27681 5 27682
spec 27677 1 27683
subst 27655 27669 27656 27674 27684
subst 27655 27656 27559 27668 27685
= 27208 13
= 27207 1
* 5 27223
* 17 27226
= 27690 1
+ 5 27557
spec 24802 27557 24803
* 5 13523
+ 9580 27694
* 17 12755
+ 25408 27696
= 27697 1
+ 5 27694
+ 17 27696
= 27700 25
= 27696 1
* 64 17
spec 13480 17 13481
* 59 17
* 69 112
= 27706 9782
refl 27705
law 27708
subst 27707 59 64 13526 27709
= 1 27706
spec 84 17 13531
subst 27711 27705 27694 27712 27709
subst 27702 27705 27703 27710 27713
subst 27702 27703 27557 27704 27714
refl 27699
law 27716
subst 27701 27694 27557 27715 27717
+ 1 27696
= 27697 27719
refl 27695
law 27721
subst 27720 9580 5 25426 27722
subst 27698 27699 27692 27718 27723
spec 25433 13523 25434
subst 27691 27695 27692 27724 27725
subst 27691 27692 27558 27693 27726
= 27207 70
refl 418
law 27729
subst 27728 417 27223 27433 27730
subst 27688 27689 27558 27727 27731
refl 419
law 27733
subst 27687 418 27558 27732 27734
subst 27652 27653 27559 27686 27735
refl 420
law 27737
subst 27651 419 27559 27736 27738
subst 27556 27560 27216 27650 27739
refl 421
law 27741
subst 27555 420 27216 27740 27742
subst 27211 27537 27474 27554 27743
subst 27211 27474 27217 27536 27744
subst 27211 27217 423 27473 27745
gen 27746
gen 27747
gen 27748
mp 427 27205 27749
intro 27750
* 19574 5
* 20138 1
s 27753
= 27752 27754
imp 27755 89
all 27756
imp 27757 89
imp 27758 89
all 27759
imp 27760 89
= 58 379
imp 27762 89
all 27763
spec 23655 193 2722
spec 235 1 2722
mp 235 27765 27766
imp 650 186
imp 23537 27768
spec 26875 17 26876
spec 27769 112 27770
+ 193 5
= 27772 17
spec 436 5 2722
+ 6 17
= 27775 1
+ 51 13
+ 168 5
= 1 27778
= 27778 1
+ 16548 5
= 27781 1
+ 51 18
= 27783 231
refl 5878
law 27785
subst 27784 8 13 25571 27786
+ 16548 1
+ 51 25
= 27788 27789
spec 5880 5 5881
spec 27790 1 27791
subst 27782 5878 27777 27787 27792
= 27778 13
= 168 1
spec 24802 51 24803
= 1 16553
= 16553 1
= 16561 193
refl 7445
law 27800
subst 27799 7444 5 9575 27801
addS 5 0
law 27803
subst 27798 7445 6 27802 27804
refl 7439
law 27806
subst 27797 7439 6 27805 27807
subst 27795 7439 5876 27796 27808
refl 7
law 27810
subst 27794 6 5876 27809 27811
subst 27780 5877 27777 27793 27812
subst 27779 7 27777 27813 27811
+ 231 5
spec 5880 1 5881
spec 5879 5 27816
= 27775 42
refl 27772
law 27819
subst 27818 193 231 7458 27820
subst 27776 27815 27777 27817 27821
subst 27776 27777 7 27814 27822
subst 27776 7 17 2722 27823
mp 27773 27774 27824
intro 27825
mp 438 27771 27826
mp 2175 27827 2722
mp 2745 27767 27828
* 23793 5
s 27128
= 27830 27831
imp 27832 89
all 27833
imp 27834 89
imp 27835 89
all 27836
imp 27837 89
* 19574 1
* 19573 19573
* 19573 27840
s 27841
= 27839 27842
imp 27843 89
all 27844
= 231 19573
imp 27846 89
all 27847
imp 27848 89
spec 361 395 2722
spec 10927 379 10928
mp 7561 27851 10930
mp 3096 27852 2722
mp 27849 27850 27853
* 578 705
s 27855
* 27856 5
s 27113
= 27857 27858
imp 27859 89
all 27860
imp 27861 89
imp 27862 89
all 27863
imp 27864 89
* 576 17
* 576 23792
* 27866 27867
+ 27868 5
* 23793 27869
= 27870 27831
imp 27871 89
all 27872
imp 27873 89
* 298 19573
* 14863 27875
+ 27876 1
spec 27863 27877 2722
* 19574 27877
* 20138 27876
s 27880
= 27879 27881
spec 27872 27876 2722
= 27870 1
* 19574 27876
+ 27885 27839
* 23793 27868
+ 27887 27830
= 27888 1
+ 27885 27842
* 23792 23792
* 23792 27891
s 27892
+ 27887 27893
= 27894 1
* 528 27876
s 27896
+ 27885 27897
* 20076 27868
s 27899
+ 27887 27900
= 27901 1
+ 19574 528
* 27903 27876
s 27904
+ 23793 20076
* 27906 27868
s 27907
* 1 27868
s 27909
= 27908 27910
= 1 20167
= 20167 1
+ 298 168
* 27914 527
s 27915
+ 576 298
* 27917 534
s 27918
= 27919 1
+ 19573 528
s 27921
= 1 27906
+ 23793 1
+ 23792 1
s 27925
= 27924 27926
spec 11 19573 2722
spec 27927 528 27928
refl 27903
law 27930
subst 27923 27903 27922 27929 27931
= 27919 193
* 27917 1
+ 586 303
= 27934 27935
+ 578 5
* 27937 1
+ 11058 59
= 27938 27939
all 27940
spec 80 298 2722
spec 27941 168 27942
spec 27936 527 27943
refl 27916
law 27945
subst 27933 27915 27921 27944 27946
subst 27920 27922 27903 27932 27947
s 10778
= 20167 27949
s 1901
= 1 27917
addS 298 17
law 27953
refl 27914
law 27955
subst 27952 27914 27951 27954 27956
= 578 193
+ 576 112
= 1 27959
refl 1901
law 27961
subst 27960 1901 127 2722 27962
refl 576
law 27964
subst 27958 127 1901 27963 27965
subst 17874 27951 27914 27957 27966
refl 20138
law 27968
subst 27950 576 27914 27967 27969
subst 27913 27916 27903 27948 27970
subst 27912 20138 27903 27971 27969
refl 27905
law 27973
subst 27911 27903 20138 27972 27974
+ 27885 27896
s 27976
+ 27887 27899
s 27978
= 27979 193
= 1 27907
* 27906 1
* 23793 1
* 20076 1
+ 27983 27984
= 27982 27985
+ 27856 5
* 27987 1
* 27856 1
+ 27989 59
= 27988 27990
all 27991
spec 80 19574 2722
spec 27992 528 27993
spec 27986 27876 27994
refl 27904
law 27996
subst 27981 27904 27976 27995 27997
refl 27977
law 27999
subst 27980 27976 27904 27998 28000
addS 27885 27896
law 28002
subst 27902 27977 27905 28001 28003
subst 27902 27905 27881 27975 28004
+ 27887 193
= 27894 28006
= 1 27899
= 27899 1
* 168 14863
* 527 27875
* 28010 28011
* 534 27867
* 1 28013
= 28014 27892
* 298 27866
= 1 28016
= 28016 1
* 298 982
* 576 19329
= 28020 586
refl 28019
law 28022
subst 28021 982 527 2722 28023
+ 27561 12755
+ 9748 28025
+ 5 28026
= 1 28020
= 28020 1
+ 5 9748
* 2453 28030
* 7490 25968
= 28032 1
+ 28030 28025
+ 25968 1
+ 17 27274
= 28035 28036
spec 25314 9748 25315
spec 28037 28025 28038
* 51 28030
* 112 28030
+ 28040 28041
* 51 25968
* 127 25968
+ 28043 28044
= 28045 1
+ 28030 28041
+ 25968 28044
= 28048 28035
= 28044 1
+ 12755 27561
+ 1 12800
= 27246 28052
spec 15 12755 2722
spec 28053 27561 28054
* 112 9748
+ 148 28056
* 127 9750
+ 146 28058
= 28059 1
+ 12755 28056
+ 12800 28058
= 28062 27246
= 28058 1
* 5 363
* 17 14596
= 28066 70
refl 28065
law 28068
subst 28067 363 9750 26318 28069
* 12755 17
* 12800 1
* 17 13264
= 28072 28073
spec 9774 112 9775
spec 28074 17 28075
* 148 17
* 146 112
= 28078 9782
refl 28077
law 28080
subst 28079 148 12755 26648 28081
= 1 28078
* 146 1
* 127 70
= 28084 28085
spec 13250 5 13251
spec 28086 17 28087
subst 28083 28077 28056 28088 28081
subst 28064 28077 28071 28082 28089
subst 28064 28071 28065 28076 28090
subst 28064 28065 27561 28070 28091
refl 28061
law 28093
subst 28063 28056 27561 28092 28094
+ 1 28058
= 28059 28096
refl 28057
law 28098
subst 28097 148 12755 26648 28099
subst 28060 28061 28051 28095 28100
* 127 25
+ 146 13264
= 28102 28103
* 379 8
+ 9778 13301
= 28105 28106
all 28107
spec 74 112 2722
spec 28108 5 28109
spec 28104 9748 28110
subst 28050 28057 28051 28101 28111
subst 28050 28051 28025 28055 28112
refl 28047
law 28114
subst 28049 28041 28025 28113 28115
+ 1 28044
= 28045 28117
= 28043 1
* 51 9748
+ 963 28120
+ 12130 26693
= 28122 1
+ 5 28120
+ 17 26693
= 28125 25
spec 56 9748 2722
refl 28124
law 28128
subst 28126 28120 9748 28127 28129
+ 1 26693
= 28122 28131
refl 28121
law 28133
subst 28132 963 5 13581 28134
subst 28123 28124 28030 28130 28135
spec 26713 9748 26714
subst 28119 28121 28030 28136 28137
refl 28042
law 28139
subst 28118 28040 28030 28138 28140
subst 28046 28047 28034 28116 28141
spec 26804 28030 26805
subst 28033 28042 28034 28142 28143
subst 28033 28034 28027 28039 28144
* 2453 982
* 7490 19329
= 28147 26802
= 19329 1
* 16548 5
* 2453 17
= 28151 1
+ 963 69
+ 12130 363
= 28154 1
+ 5 69
+ 17 363
= 28157 25
refl 28156
law 28159
subst 28158 69 9748 9807 28160
= 28154 27586
refl 28153
law 28163
subst 28162 963 5 13581 28164
subst 28155 28156 28030 28161 28165
= 26786 26788
spec 5918 17 5919
spec 28167 5 28168
subst 28152 28153 28030 28166 28169
= 19329 13523
refl 982
law 28172
subst 28171 168 16548 16575 28173
subst 28149 28150 28030 28170 28174
refl 28146
law 28176
subst 28148 982 28030 28175 28177
* 1 19329
= 28020 28179
subst 28180 298 2453 21707 28023
subst 28029 28146 28031 28178 28181
subst 28029 28031 28027 28145 28182
subst 28028 28019 28027 28183 28023
+ 5 12755
* 16548 28185
+ 17 12800
* 2453 28187
= 28188 1
+ 9748 27561
+ 28185 28190
+ 9750 27660
+ 28187 28192
= 28193 1
+ 12755 28190
+ 5 28195
+ 12800 28192
+ 17 28197
= 28198 25
= 28197 1
+ 9748 28051
+ 12800 27660
+ 9750 28202
= 28203 27274
refl 28201
law 28205
subst 28204 28051 28025 28055 28206
+ 12800 27274
+ 9750 27246
= 28208 28209
+ 12757 8
+ 12757 1
+ 5 28212
= 28211 28213
all 28214
spec 34 12755 2722
spec 28215 9748 28216
spec 28210 27561 28217
subst 28200 28201 28026 28207 28218
refl 28196
law 28220
subst 28199 28195 28026 28219 28221
+ 28187 1
+ 17 27246
= 28223 28224
spec 25314 12755 25315
spec 28225 28190 28226
subst 28194 28196 28027 28222 28227
* 51 28185
* 17 28185
+ 28229 28230
* 51 28187
* 112 28187
+ 28232 28233
= 28234 1
+ 28185 28230
+ 28187 28233
= 28237 28223
= 28233 1
+ 69 27696
* 112 12800
+ 363 28241
= 28242 1
+ 9748 27696
+ 9750 28241
= 28245 27274
= 28241 1
* 9748 112
spec 9816 112 9817
* 363 127
= 28250 13342
refl 27706
law 28252
subst 28251 69 9748 9807 28253
= 1 28250
spec 27604 112 27605
subst 28255 27706 27696 28256 28253
subst 28247 27706 28248 28254 28257
subst 28247 28248 27561 28249 28258
refl 28244
law 28260
subst 28246 27696 27561 28259 28261
+ 1 28241
= 28242 28263
refl 28240
law 28265
subst 28264 69 9748 9807 28266
subst 28243 28244 28190 28262 28267
* 112 25
+ 363 253
= 28269 28270
spec 26162 5 26163
spec 28271 12755 28272
subst 28239 28240 28190 28268 28273
refl 28236
law 28275
subst 28238 28230 28190 28274 28276
+ 1 28233
= 28234 28278
= 28232 1
+ 963 27370
* 51 12800
+ 12130 28282
= 28283 1
+ 5 27370
+ 17 28282
= 28286 25
spec 56 12755 2722
refl 28285
law 28289
subst 28287 27370 12755 28288 28290
+ 1 28282
= 28283 28292
refl 28281
law 28294
subst 28293 963 5 13581 28295
subst 28284 28285 28185 28291 28296
spec 26713 12755 26714
subst 28280 28281 28185 28297 28298
refl 28231
law 28300
subst 28279 28229 28185 28299 28301
subst 28235 28236 28191 28277 28302
spec 28167 28185 28168
subst 28189 28231 28191 28303 28304
subst 28189 28191 28027 28228 28305
* 16548 14863
* 2453 27866
= 28308 26786
= 27866 1
* 2453 5
* 7490 17
= 28312 1
+ 963 148
+ 12130 146
= 28315 1
+ 5 148
+ 17 146
= 28318 25
refl 28317
law 28320
subst 28319 148 12755 26648 28321
+ 1 146
= 28315 28323
refl 28314
law 28325
subst 28324 963 5 13581 28326
subst 28316 28317 28185 28322 28327
spec 26804 5 26805
subst 28313 28314 28185 28328 28329
= 27866 13523
refl 14863
law 28332
subst 28331 298 2453 21707 28333
subst 28310 28311 28185 28330 28334
refl 28307
law 28336
subst 28309 14863 28185 28335 28337
* 1 27866
= 28016 28339
refl 28010
law 28341
subst 28340 168 16548 16575 28342
subst 28018 28307 28186 28338 28343
subst 28018 28186 28027 28306 28344
subst 28018 28027 28019 28184 28345
subst 28018 28019 19573 28024 28346
subst 28017 28010 19573 28347 28342
* 23792 1
= 28349 27892
= 1 28013
= 28013 1
* 527 298
* 28353 19573
* 534 576
* 28355 23792
* 1 23792
= 28356 28357
spec 10792 298 10793
refl 28354
law 28360
subst 28358 28353 19573 28359 28361
= 1 28356
* 28355 1
* 534 586
= 28364 28365
spec 10823 298 10824
spec 28366 19573 28367
subst 28363 28354 28011 28368 28361
subst 28352 28354 27840 28362 28369
refl 28011
law 28371
subst 28351 28011 27840 28370 28372
refl 27841
law 28374
subst 28350 27840 28011 28373 28375
subst 28015 19573 28010 28348 28376
* 27866 1
* 20076 28378
* 28016 5912
= 28379 28380
* 20122 59
* 583 5713
= 28382 28383
all 28384
* 12105 59
* 1174 70
= 28386 28387
all 28388
all 28389
spec 369 168 2722
spec 28390 527 28391
spec 28385 14863 28392
spec 28381 27875 28393
subst 28009 28012 27841 28377 28394
refl 27896
law 28396
subst 28008 27896 27841 28395 28397
refl 27890
law 28399
subst 28007 27841 27896 28398 28400
subst 27895 27898 27881 28005 28401
+ 27887 1
= 27888 28403
refl 27886
law 28405
subst 28404 27839 27842 2722 28406
subst 27889 27890 27881 28402 28407
+ 27868 1
* 23793 28409
+ 27887 27983
= 28410 28411
* 27856 8
+ 27857 27989
= 28413 28414
all 28415
spec 74 19574 2722
spec 28416 27876 28417
spec 28412 1 28418
subst 27884 27886 27881 28408 28419
mp 27882 27883 28420
intro 28421
mp 27874 27878 28422
intro 28423
mp 27865 2722 28424
intro 28425
gen 28426
mp 27845 27854 28427
intro 28428
dne 28429
mp 27838 2722 28430
intro 28431
gen 28432
mp 27764 27829 28433
intro 28434
dne 28435
mp 27761 2722 28436
intro 28437
gen 28438
mp 393 2722 28439
intro 28440
dne 28441
intro 28442
intro 28443
intro 28444
intro 28445
gen 28446
gen 28447
gen 28448
gen 28449
mp 416 27751 28450
intro 28451
* 14596 69
= 28453 1
* 112 83
* 112 69
* 127 28456
= 28457 1
* 112 13479
* 146 148
= 1 28460
spec 28086 70 28087
refl 365
law 28463
subst 28461 365 28459 28462 28464
= 28457 13264
= 28456 1
* 17 148
= 1 28468
= 28468 1
= 28468 70
refl 13479
law 28472
subst 28471 70 13523 27323 28473
subst 28470 27694 27557 27715 28474
subst 28469 13479 27557 28475 28473
* 17 64
= 28056 1
* 1 69
= 28065 59
refl 28479
law 28481
subst 28480 69 9748 9807 28482
* 13523 5
spec 27317 5 27318
* 70 5
= 28077 13523
refl 28486
law 28488
subst 28487 70 13523 27323 28489
= 1 28077
spec 9773 5 27328
subst 28491 28486 28477 28492 28489
subst 28478 28486 28484 28490 28493
subst 28478 28484 28479 28485 28494
subst 28478 28479 27557 28483 28495
= 28456 253
refl 83
law 28498
subst 28497 59 64 13526 28499
subst 28467 28477 27557 28496 28500
subst 28467 27557 13479 28476 28501
refl 28455
law 28503
subst 28466 83 13479 28502 28504
subst 28458 28459 365 28465 28505
spec 26624 59 26625
subst 28454 28455 365 28506 28507
gen 28508
gen 28509
gen 28510
gen 28511
mp 370 28452 28512
intro 28513
spec 352 1 2722
mp 244 28515 2722
* 17 27212
s 28517
= 1201 28518
imp 28519 89
all 28520
imp 28521 89
s 59
* 6 28523
= 28524 356
spec 28520 28523 2722
s 64
* 193 28527
* 1 1
* 1 28529
s 28530
= 28528 28531
subst 2925 5 193 2722 2956
* 6 5
s 28534
* 2736 28535
= 28536 1
+ 28529 28530
+ 28529 28538
+ 28529 28539
+ 1 28540
+ 1 28541
+ 1 28542
+ 51 28543
+ 51 28544
* 193 193
* 193 28546
s 28547
* 6 6
* 6 28549
s 28550
= 1 28551
= 28551 1
+ 28544 51
+ 354 355
+ 354 28555
+ 354 28556
+ 5 28557
+ 5 28558
+ 5 28559
+ 51 28560
+ 28561 51
= 28562 1
+ 28543 51
+ 51 28564
+ 28560 51
+ 51 28566
= 28567 231
= 28566 1
+ 51 28542
+ 1 28570
spec 26743 28542 26745
+ 28542 51
+ 1 28573
+ 28559 51
+ 5 28575
= 28576 8
= 28575 1
+ 51 28541
+ 1 28579
spec 26743 28541 26745
+ 28541 51
+ 1 28582
+ 28558 51
+ 5 28584
= 28585 8
= 28584 1
+ 51 28540
+ 1 28588
spec 26743 28540 26745
+ 28540 51
+ 1 28591
+ 28557 51
+ 5 28593
= 28594 8
= 28593 1
+ 51 28539
+ 28529 28597
+ 354 231
+ 354 1
+ 51 28600
= 28599 28601
+ 27212 8
+ 27212 1
+ 5 28604
= 28603 28605
all 28606
spec 34 28529 2722
spec 28607 51 28608
spec 28602 28539 28609
+ 28539 51
+ 28529 28611
+ 28556 51
+ 354 28613
= 28614 28600
= 28613 1
+ 51 28538
+ 28529 28617
spec 28602 28538 28609
+ 28538 51
+ 28529 28620
+ 28555 51
+ 354 28622
= 28623 28600
= 28622 1
+ 51 28530
+ 28529 28626
spec 28602 28530 28609
+ 28530 51
+ 28529 28629
+ 355 51
+ 354 28631
= 28632 28600
+ 355 1
+ 1 355
= 28634 28635
spec 15 28530 2722
spec 28636 51 28637
refl 28630
law 28639
subst 28633 28629 28626 28638 28640
+ 28555 1
+ 354 28634
= 28642 28643
+ 27212 5
+ 28645 1
= 28646 28603
all 28647
spec 23 28529 2722
spec 28648 28530 28649
spec 28644 51 28650
subst 28625 28630 28627 28641 28651
subst 28625 28627 28617 28628 28652
refl 28621
law 28654
subst 28624 28620 28617 28653 28655
+ 28556 1
+ 354 28642
= 28657 28658
spec 28648 28538 28649
spec 28659 51 28660
subst 28616 28621 28618 28656 28661
subst 28616 28618 28597 28619 28662
refl 28612
law 28664
subst 28615 28611 28597 28663 28665
+ 28557 1
+ 354 28657
= 28667 28668
spec 28648 28539 28649
spec 28669 51 28670
subst 28596 28612 28598 28666 28671
subst 28596 28598 28588 28610 28672
refl 28592
law 28674
subst 28595 28591 28588 28673 28675
+ 28558 1
+ 5 28667
= 28677 28678
spec 22 28540 25355
spec 28679 51 28680
subst 28587 28592 28589 28676 28681
subst 28587 28589 28579 28590 28682
refl 28583
law 28684
subst 28586 28582 28579 28683 28685
+ 28559 1
+ 5 28677
= 28687 28688
spec 22 28541 25355
spec 28689 51 28690
subst 28578 28583 28580 28686 28691
subst 28578 28580 28570 28581 28692
refl 28574
law 28694
subst 28577 28573 28570 28693 28695
+ 28560 1
+ 5 28687
= 28697 28698
spec 22 28542 25355
spec 28699 51 28700
subst 28569 28574 28571 28696 28701
subst 28569 28571 28544 28572 28702
refl 28565
law 28704
subst 28568 28564 28544 28703 28705
+ 28561 1
+ 51 28697
= 28707 28708
spec 5880 28543 5881
spec 28709 51 28710
subst 28563 28565 28545 28706 28711
s 28544
= 1 28562
+ 28544 0
s 28715
+ 28561 0
s 28717
= 28718 193
add0 28544
law 28720
refl 28716
law 28722
subst 28719 28715 28544 28721 28723
addS 28544 0
law 28725
subst 28563 28716 28713 28724 28726
refl 28554
law 28728
subst 28714 28554 28713 28727 28729
= 28551 193
= 28550 1
+ 1 28529
+ 1 28733
+ 51 28734
* 231 28735
+ 5 354
+ 5 28737
+ 51 28738
* 5876 28739
= 28740 1
+ 1 28539
+ 28735 28742
+ 5 28556
+ 28739 28744
= 28745 1
+ 28734 28742
+ 51 28747
+ 28738 28744
+ 51 28749
= 28750 231
= 28749 1
+ 28733 28742
+ 1 28753
+ 28737 28744
+ 5 28755
= 28756 8
= 28755 1
+ 28529 28742
+ 1 28759
+ 354 28744
+ 5 28761
= 28762 8
+ 354 8
+ 5 28600
= 28764 28765
spec 28607 1 28608
spec 28766 28539 28767
refl 28760
law 28769
subst 28763 28759 28541 28768 28770
+ 28737 1
= 28772 28765
spec 22 28529 25355
spec 28773 28742 28774
subst 28758 28760 28542 28771 28775
refl 28754
law 28777
subst 28757 28753 28542 28776 28778
+ 28738 1
+ 5 28772
= 28780 28781
spec 22 28733 25355
spec 28782 28742 28783
subst 28752 28754 28543 28779 28784
refl 28748
law 28786
subst 28751 28747 28543 28785 28787
+ 28739 1
+ 51 28780
= 28789 28790
spec 5880 28734 5881
spec 28791 28742 28792
subst 28746 28748 28544 28788 28793
* 51 28735
* 1 28735
+ 28795 28796
* 51 28739
* 5 28739
+ 28798 28799
= 28800 1
+ 28735 28796
+ 28739 28799
= 28803 28789
= 28799 1
* 1 28734
+ 52 28806
* 5 28738
+ 9580 28808
= 28809 1
+ 1 28806
+ 5 28808
= 28812 8
= 28808 1
* 1 28733
+ 28529 28815
* 5 28737
+ 354 28817
= 28818 28600
* 5 8
+ 354 59
= 28820 28821
spec 73 1 25454
spec 28822 28529 28823
refl 28816
law 28825
subst 28819 28815 28538 28824 28826
spec 28822 28733 28823
subst 28814 28816 28539 28827 28828
refl 28811
law 28830
subst 28813 28806 28539 28829 28831
+ 1 28808
= 28809 28833
refl 28807
law 28835
subst 28834 52 1 9583 28836
subst 28810 28811 28742 28832 28837
spec 25468 28734 25469
subst 28805 28807 28742 28838 28839
refl 28802
law 28841
subst 28804 28796 28742 28840 28842
+ 1 28799
= 28800 28844
= 28798 1
* 51 28734
+ 5546 28847
* 51 28738
+ 5546 28849
= 28850 1
+ 51 28847
+ 51 28849
= 28853 231
= 28849 1
* 51 28733
+ 55 28856
* 51 28737
+ 963 28858
= 28859 1
+ 1 28856
+ 5 28858
= 28862 8
= 28858 1
* 51 28529
+ 55 28865
* 51 354
+ 963 28867
= 28868 1
+ 1 28865
+ 5 28867
= 28871 8
spec 56 28529 2722
refl 28870
law 28874
subst 28872 28865 28529 28873 28875
+ 1 28867
= 28868 28877
refl 28866
law 28879
subst 28878 55 1 13959 28880
subst 28869 28870 28733 28876 28881
spec 5572 1 5573
spec 5571 28529 28883
subst 28864 28866 28733 28882 28884
refl 28861
law 28886
subst 28863 28856 28733 28885 28887
+ 1 28858
= 28859 28889
refl 28857
law 28891
subst 28890 55 1 13959 28892
subst 28860 28861 28734 28888 28893
spec 5571 28733 28883
subst 28855 28857 28734 28894 28895
refl 28852
law 28897
subst 28854 28847 28734 28896 28898
+ 1 28849
= 28850 28900
refl 28848
law 28902
subst 28901 5546 51 5561 28903
subst 28851 28852 28735 28899 28904
spec 5568 28734 5574
subst 28846 28848 28735 28905 28906
refl 28797
law 28908
subst 28845 28795 28735 28907 28909
subst 28801 28802 28743 28843 28910
spec 5918 1 5919
spec 5917 28735 28912
subst 28741 28797 28743 28911 28913
subst 28741 28743 28544 28794 28914
* 231 28546
* 5876 28549
= 28917 5915
= 28549 1
* 231 231
* 5876 5876
= 28921 1
+ 231 28733
spec 5879 28733 27816
* 1 231
+ 5566 28925
* 51 5876
* 5 5876
+ 28927 28928
= 28929 1
+ 231 28925
+ 5876 28928
= 28932 5877
= 28928 1
+ 52 28529
+ 9580 354
+ 1 354
= 28936 28937
refl 28935
law 28939
subst 28938 52 1 9583 28940
spec 25468 1 25469
subst 28934 28935 28733 28941 28942
refl 28931
law 28944
subst 28933 28925 28733 28943 28945
+ 1 28928
= 28929 28947
= 28927 1
+ 5546 963
= 28950 1
+ 51 55
+ 51 963
= 28953 231
refl 28952
law 28955
subst 28954 55 1 13959 28956
+ 1 963
= 28950 28958
refl 5567
law 28960
subst 28959 5546 51 5561 28961
subst 28951 28952 231 28957 28962
spec 5568 1 5574
subst 28949 5567 231 28963 28964
refl 28926
law 28966
subst 28948 5566 231 28965 28967
subst 28930 28931 28923 28946 28968
spec 5917 231 28912
subst 28922 28926 28923 28969 28970
subst 28922 28923 28735 28924 28971
* 231 193
* 5876 6
= 28974 5915
refl 28973
law 28976
subst 28975 193 231 7458 28977
* 1 6
= 28549 28979
refl 28546
law 28981
subst 28980 193 231 7458 28982
subst 28919 28973 28920 28978 28983
subst 28919 28920 28735 28972 28984
refl 28916
law 28986
subst 28918 28546 28735 28985 28987
* 1 28549
= 28550 28989
refl 28547
law 28991
subst 28990 193 231 7458 28992
subst 28732 28916 28736 28988 28993
subst 28732 28736 28544 28915 28994
refl 28548
law 28996
subst 28731 28547 28544 28995 28997
subst 28553 28713 28554 28730 28998
subst 28553 28554 28545 28712 28999
subst 28552 28548 28545 29000 28997
+ 51 231
+ 51 28733
* 29002 29003
+ 51 5876
+ 51 28737
* 29005 29006
= 29007 1
+ 1 28742
+ 51 29009
+ 29003 29010
+ 5 28744
+ 51 29012
+ 29006 29013
= 29014 1
+ 28733 29010
+ 51 29016
+ 28737 29013
+ 51 29018
= 29019 231
= 29018 1
+ 28529 29010
+ 1 29022
+ 354 29013
+ 5 29024
= 29025 8
= 29024 1
+ 28529 29009
+ 51 29028
+ 354 29012
+ 51 29030
= 29031 231
= 29030 1
spec 28766 28742 28767
subst 29033 28760 28542 28771 29034
refl 29029
law 29036
subst 29032 29028 28542 29035 29037
spec 28602 29009 28609
subst 29027 29029 28570 29038 29039
refl 29023
law 29041
subst 29026 29022 28570 29040 29042
spec 28773 29010 28774
subst 29021 29023 28571 29043 29044
subst 29021 28571 28544 28572 29045
refl 29017
law 29047
subst 29020 29016 28544 29046 29048
+ 29006 1
+ 51 28772
= 29050 29051
spec 5880 28733 5881
spec 29052 29010 29053
subst 29015 29017 28545 29049 29054
* 51 29003
* 231 29003
+ 29056 29057
* 51 29006
* 5876 29006
+ 29059 29060
= 29061 1
+ 29003 29057
+ 29006 29060
= 29064 29050
= 29060 1
+ 1 28538
+ 29003 29067
+ 5 28555
+ 29006 29069
= 29070 1
+ 28733 29067
+ 51 29072
+ 28737 29069
+ 51 29074
= 29075 231
= 29074 1
+ 28529 29067
+ 1 29078
+ 354 29069
+ 5 29080
= 29081 8
spec 28766 28538 28767
refl 29079
law 29084
subst 29082 29078 28742 29083 29085
spec 28773 29067 28774
subst 29077 29079 29009 29086 29087
refl 29073
law 29089
subst 29076 29072 29009 29088 29090
spec 29052 29067 29053
subst 29071 29073 29010 29091 29092
* 1 29003
+ 29056 29094
* 5 29006
+ 29059 29096
= 29097 1
+ 29003 29094
+ 29006 29096
= 29100 29050
= 29096 1
+ 52 28815
+ 9580 28817
= 29104 1
+ 1 28815
+ 5 28817
= 29107 8
refl 29106
law 29109
subst 29108 28815 28538 28824 29110
+ 1 28817
= 29104 29112
refl 29103
law 29114
subst 29113 52 1 9583 29115
subst 29105 29106 29067 29111 29116
spec 25468 28733 25469
subst 29102 29103 29067 29117 29118
refl 29099
law 29120
subst 29101 29094 29067 29119 29121
+ 1 29096
= 29097 29123
= 29059 1
+ 5546 28856
+ 5546 28858
= 29127 1
+ 51 28856
+ 51 28858
= 29130 231
refl 29129
law 29132
subst 29131 28856 28733 28885 29133
= 29127 28889
refl 29126
law 29136
subst 29135 5546 51 5561 29137
subst 29128 29129 29003 29134 29138
spec 5568 28733 5574
subst 29125 29126 29003 29139 29140
refl 29095
law 29142
subst 29124 29056 29003 29141 29143
subst 29098 29099 29068 29122 29144
spec 5917 29003 28912
subst 29066 29095 29068 29145 29146
subst 29066 29068 29010 29093 29147
refl 29063
law 29149
subst 29065 29057 29010 29148 29150
+ 1 29060
= 29061 29152
refl 29058
law 29154
subst 29153 29056 29003 29141 29155
subst 29062 29063 29011 29151 29156
* 29005 1
+ 55 5915
= 29158 29159
spec 5918 231 5919
spec 29160 29003 29161
subst 29008 29058 29011 29157 29162
subst 29008 29011 28545 29055 29163
* 193 1
s 29165
* 29002 29166
* 29005 28535
= 29168 29158
= 28535 1
+ 28733 51
+ 28737 51
= 29172 1
+ 51 28529
+ 1 29174
spec 26743 28529 26745
+ 28529 51
+ 1 29177
+ 354 51
+ 5 29179
= 29180 8
= 28600 28937
spec 15 28529 2722
spec 29182 51 29183
refl 29178
law 29185
subst 29181 29177 29174 29184 29186
spec 28773 51 28774
subst 29173 29178 29175 29187 29188
subst 29173 29175 29003 29176 29189
s 28733
= 1 29172
+ 28733 0
s 29193
+ 28737 0
s 29195
= 29196 193
add0 28733
law 29198
refl 29194
law 29200
subst 29197 29193 28733 29199 29201
addS 28733 0
law 29203
subst 29173 29194 29191 29202 29204
refl 29171
law 29206
subst 29192 29171 29191 29205 29207
= 28535 193
= 28534 1
* 231 1
* 5876 5
= 29212 1
+ 55 28529
+ 963 354
= 29215 28937
refl 29214
law 29217
subst 29216 55 1 13959 29218
spec 5917 1 28912
subst 29213 29214 28733 29219 29220
= 28534 64
refl 29165
law 29223
subst 29222 193 231 7458 29224
subst 29210 29211 28733 29221 29225
refl 29166
law 29227
subst 29209 29165 28733 29226 29228
subst 29170 29191 29171 29208 29229
subst 29170 29171 29003 29190 29230
refl 29167
law 29232
subst 29169 29166 29003 29231 29233
* 1 28535
= 28536 29235
s 193
= 2736 1
+ 231 51
+ 5876 51
= 29240 1
+ 51 7436
+ 51 7439
= 29243 231
refl 29242
law 29245
subst 29244 7436 231 7438 29246
spec 5879 51 27816
subst 29241 29242 29002 29247 29248
s 231
= 1 29240
+ 231 0
s 29252
+ 5876 0
s 29254
= 29255 193
add0 231
law 29257
refl 29253
law 29259
subst 29256 29252 231 29258 29260
addS 231 0
law 29262
subst 29241 29253 29250 29261 29263
refl 29239
law 29265
subst 29251 29239 29250 29264 29266
= 2736 193
refl 29237
law 29269
subst 29268 193 231 7458 29270
subst 29238 29250 29239 29267 29271
subst 29238 29239 29002 29249 29272
* 29237 29166
refl 29274
law 29275
subst 29236 29237 29002 29273 29276
subst 28537 29167 29004 29234 29277
subst 28537 29004 28545 29164 29278
subst 28537 28545 28548 29001 29279
subst 28532 193 5 28533 29280
mp 28525 28526 29281
intro 29282
mp 28522 2722 29283
intro 29284
gen 29285
mp 196 28516 29286
intro 29287
dne 29288
intro 29289
gen 29290
mp 362 28514 29291
intro 29292
spec 9638 1 9639
mp 244 29294 2722
mp 7673 29295 7715
intro 29296
mp 192 7727 29297
intro 29298
gen 29299
mp 353 29293 29300
intro 29301
imp 331 89
all 29303
= 24096 17
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
imp 631 29309
imp 29310 89
imp 29311 89
all 29312
imp 29313 89
* 193 5
spec 315 29315 2722
spec 29314 17 29316
imp 639 89
all 29318
imp 29319 89
spec 29318 1 2722
imp 24103 639
* 396 1
+ 29323 5
= 29324 527
imp 29325 89
all 29326
imp 29327 89
imp 29328 89
imp 19294 29329
imp 29330 89
imp 29331 19303
all 29332
= 324 534
imp 29334 89
all 29335
imp 29336 89
imp 29337 89
imp 322 29338
imp 29339 89
= 534 333
imp 29341 89
all 29342
imp 29343 89
imp 29344 89
imp 322 29345
imp 29346 89
imp 29340 29347
all 29348
all 29349
spec 344 112 2722
spec 29350 17 29351
spec 29333 5 29352
spec 29322 1 29353
mp 331 29354 2722
mp 340 29321 29355
intro 29356
mp 29320 2722 29357
intro 29358
gen 29359
mp 29304 29317 29360
intro 29361
dne 29362
gen 29363
gen 29364
gen 29365
mp 351 29302 29366
intro 29367
mp 330 2722 24242
intro 29369
dne 29370
mp 322 2722 29371
mp 328 2722 2722
intro 29373
intro 29374
mp 330 2722 29375
intro 29376
dne 29377
spec 479 1 2722
= 1 24255
subst 29380 324 127 2722 24263
subst 3417 324 333 24264 29381
mp 334 29379 29382
intro 29383
mp 481 2722 29384
intro 29385
gen 29386
mp 327 29378 29387
intro 29388
dne 29389
mp 337 29372 29390
intro 29391
intro 29392
gen 29393
gen 29394
gen 29395
gen 29396
mp 345 29368 29397
intro 29398
= 304 168
imp 29400 89
all 29401
imp 29402 89
imp 29403 89
imp 302 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 314 29409
all 29410
= 7 168
imp 29412 89
all 29413
imp 29414 89
+ 1201 5
= 29416 0
imp 29417 89
all 29418
imp 29419 89
imp 29420 89
imp 29415 29421
imp 29422 89
imp 29423 89
all 29424
imp 29425 89
ind 314
+ 58 0
= 29428 0
imp 29429 89
all 29430
imp 29431 89
imp 29432 89
imp 235 29433
imp 29434 89
spec 29424 0 2722
mp 235 2722 27766
* 193 0
+ 29438 0
= 29439 0
spec 29430 0 2722
* 6 0
+ 29442 0
= 29443 1
mul0 193
law 29445
add0 29438
law 29447
subst 29444 29438 0 29446 29448
mp 29440 29441 29449
intro 29450
mp 29432 29437 29451
intro 29452
mp 29435 29436 29453
intro 29454
mp 29426 29427 29455
+ 586 5
= 29457 298
imp 29458 89
all 29459
imp 29460 89
imp 29461 89
imp 9115 29462
imp 29463 89
imp 29464 89
all 29465
imp 29466 89
mp 308 2722 2722
intro 29468
intro 29469
mp 310 2722 29470
intro 29471
dne 29472
+ 11058 5
= 29474 576
imp 29475 89
all 29476
imp 29477 89
imp 29478 89
imp 26976 29479
imp 29480 89
imp 29481 89
all 29482
imp 29483 89
= 6 298
imp 29485 89
= 7378 576
imp 29487 89
all 29488
imp 29489 89
+ 586 168
= 29491 298
imp 29492 89
all 29493
imp 29494 89
imp 29495 89
imp 29490 29496
imp 29497 89
spec 29482 6 2722
imp 27795 89
imp 29500 8306
imp 15425 29501
spec 210 6 2722
spec 29502 298 29503
mp 23554 29504 2722
mp 29486 29505 2722
mp 29490 2722 29506
+ 303 6
= 29508 168
spec 29493 1 2722
+ 583 168
= 29511 1
s 304
s 24285
= 29514 193
refl 29513
law 29516
subst 29515 304 17 2722 29517
addS 303 5
law 29519
subst 29512 29513 168 29518 29520
mp 29509 29510 29521
intro 29522
mp 29495 29507 29523
intro 29524
mp 29498 29499 29525
intro 29526
mp 29484 2722 29527
intro 29528
+ 586 0
= 29530 298
imp 29531 89
all 29532
imp 29533 89
imp 29534 89
imp 10921 29535
imp 29536 89
spec 29482 0 2722
spec 235 112 2722
mp 10921 2722 29539
* 298 193
+ 29541 0
= 29542 168
spec 29532 193 2722
+ 24688 0
= 29545 1
+ 303 298
= 24533 1
+ 64 1
+ 64 168
= 29549 29550
= 1 576
= 1 168
refl 6
law 29554
subst 29553 6 298 2722 29555
subst 29552 298 6 29556 22126
+ 58 6
refl 29558
law 29559
subst 29551 6 298 29557 29560
subst 29548 29508 168 29521 29561
mulS 298 1
law 29563
add0 29541
law 29565
subst 29546 29541 29547 29564 29566
subst 29546 29547 168 29562 29567
mp 29543 29544 29568
intro 29569
mp 29534 29540 29570
intro 29571
mp 29537 29538 29572
intro 29573
mp 29484 2722 29574
intro 29575
mp 29486 29529 29576
intro 29577
dne 29578
mp 29484 2722 29579
intro 29580
gen 29581
mp 307 29473 29582
intro 29583
dne 29584
intro 29585
mp 310 2722 24424
intro 29587
dne 29588
mp 302 29586 29589
mp 29467 2722 29590
intro 29591
gen 29592
mp 313 2722 29593
intro 29594
dne 29595
intro 29596
gen 29597
mp 29411 29456 29598
gen 29599
mp 316 29399 29600
intro 29601
imp 8311 283
imp 244 29603
all 29604
imp 29605 287
imp 29606 89
imp 29607 89
imp 244 29608
imp 29609 89
imp 29610 89
all 29611
imp 29612 89
imp 295 29613
all 29614
imp 7349 283
imp 244 29616
all 29617
imp 29618 200
imp 29619 89
imp 29620 89
imp 244 29621
imp 29622 89
imp 29623 89
all 29624
imp 29625 89
ind 295
= 59 168
imp 29628 89
all 29629
imp 29630 89
imp 7349 29631
imp 244 29632
all 29633
imp 102 89
imp 29634 29635
imp 29636 89
imp 29637 89
imp 235 29638
imp 29639 89
spec 29624 193 2722
spec 181 0 2722
spec 22321 1 22322
spec 22320 0 29643
mp 244 29644 2722
mp 7349 29645 2722
mp 7295 29642 29646
intro 29647
dne 29648
intro 29649
intro 29650
gen 29651
mp 29634 2722 29652
mp 102 29653 24078
intro 29654
mp 29637 29437 29655
intro 29656
mp 29640 29641 29657
intro 29658
mp 29626 29627 29659
= 8 576
imp 29661 89
all 29662
imp 29663 89
imp 29664 283
imp 244 29665
all 29666
imp 650 89
imp 29667 29668
imp 29669 89
imp 29670 89
imp 244 29671
imp 29672 89
imp 29673 89
all 29674
imp 29675 89
* 5 168
= 231 29677
imp 29678 89
all 29679
imp 29680 89
* 17 298
= 59 29682
imp 29683 89
all 29684
imp 29685 89
imp 8311 29686
imp 244 29687
all 29688
= 113 29677
imp 29690 89
all 29691
imp 29692 89
imp 29693 89
imp 29689 29694
imp 29695 89
imp 29696 89
imp 29681 29697
imp 29698 89
spec 29674 28979 2722
spec 251 1 2722
spec 250 6 29701
mp 244 29702 2722
spec 235 5 2722
mp 7387 29703 29704
mp 29681 2722 29705
imp 29553 89
= 70 112
imp 29708 89
all 29709
imp 29710 89
= 70 148
imp 29712 89
all 29713
imp 29714 89
imp 29711 29715
spec 264 1 2722
spec 263 5 29717
spec 29716 168 29718
imp 378 431
imp 244 29720
spec 29721 1 2722
mp 244 29722 2722
spec 266 17 27094
spec 209 168 24776
mp 8311 29725 2722
mp 29707 29726 2722
mp 302 29724 29727
mp 279 29723 29728
mp 283 29719 29729
mp 29686 2722 29730
intro 29731
= 64 29677
spec 29684 5 2722
= 13523 29682
subst 1302 1 168 2722 5343
= 303 16457
spec 66 168 2722
spec 29737 5 29738
subst 29735 168 1 29736 29739
mp 29733 29734 29740
intro 29741
mp 29686 2722 29742
intro 29743
mp 29707 29732 29744
intro 29745
dne 29746
intro 29747
intro 29748
gen 29749
mp 29689 2722 29750
= 8 29677
imp 29752 89
all 29753
imp 29754 89
spec 22542 1 22543
spec 24931 28979 29756
mp 121 29757 2722
spec 274 1 2722
spec 273 6 29759
mp 7387 29760 29704
mp 29755 29758 29761
mp 29693 29751 29762
intro 29763
mp 29696 29706 29764
intro 29765
mp 29699 29700 29766
intro 29767
intro 29768
mp 121 2722 2722
intro 29770
intro 29771
mp 288 2722 29772
intro 29773
dne 29774
mp 121 29769 29775
intro 29776
mp 286 2722 2722
intro 29778
intro 29779
mp 288 2722 29780
intro 29781
dne 29782
mp 286 29777 29783
intro 29784
mp 289 2722 2722
intro 29786
intro 29787
mp 291 2722 29788
intro 29789
dne 29790
mp 289 29785 29791
intro 29792
mp 291 2722 23515
intro 29794
dne 29795
mp 244 29793 29796
intro 29797
mp 292 29798 2722
mp 29676 2722 29799
intro 29800
gen 29801
mp 294 2722 29802
intro 29803
dne 29804
intro 29805
gen 29806
mp 29615 29660 29807
gen 29808
mp 297 29602 29809
intro 29810
+ 25408 1
= 29812 69
imp 29813 89
all 29814
imp 29815 89
= 25 25408
imp 29817 89
all 29818
imp 29819 89
= 113 16453
imp 29821 89
all 29822
imp 29823 89
+ 16453 1
= 29825 5
imp 29826 89
all 29827
imp 29828 89
imp 29829 121
imp 29824 29830
spec 24932 9580 24933
spec 29831 59 29832
= 5 9580
spec 24783 9580 24784
= 1 25408
refl 9580
law 29837
subst 29836 9580 5 25426 29838
mp 29834 29835 29839
mp 29820 29833 29840
= 29825 148
imp 29842 89
all 29843
imp 29844 89
imp 244 29845
imp 8855 29846
= 147 17852
imp 29848 89
all 29849
imp 29850 89
imp 108 29851
imp 8911 29852
all 29853
= 6643 112
imp 29855 89
all 29856
imp 29857 89
+ 9753 1
= 29859 148
imp 29860 89
all 29861
imp 29862 89
imp 108 29863
imp 29858 29864
all 29865
all 29866
spec 157 5 2722
spec 29867 5 29868
spec 29854 51 29869
spec 29847 1 29870
mp 9289 29871 23548
mp 244 29872 2722
mp 29816 29841 29873
intro 29874
gen 29875
gen 29876
mp 275 29811 29877
intro 29878
+ 16553 1
= 29880 7439
imp 29881 89
all 29882
imp 29883 89
= 12261 18
imp 29885 89
all 29886
imp 29887 89
imp 29888 24929
all 29889
spec 166 5 2722
spec 29890 1 29891
spec 164 51 29892
= 169 7439
imp 29894 89
all 29895
imp 29896 89
= 29880 168
imp 29898 89
all 29899
imp 29900 89
+ 16558 1
= 29902 298
imp 29903 89
all 29904
imp 29905 89
= 29902 5
imp 29907 89
all 29908
imp 29909 89
imp 15425 29910
imp 29906 29911
+ 17875 1
= 29913 17
imp 29914 89
all 29915
imp 29916 89
= 29913 5
imp 29918 89
all 29919
imp 29920 89
imp 108 29921
imp 29917 29922
all 29923
spec 125 7439 2722
spec 29924 6 29925
spec 29912 7436 29926
= 7439 6
imp 27798 29910
spec 110 7439 2722
spec 29929 6 29930
subst 29553 6 5876 27809 29555
subst 27798 5876 6 29932 27796
mp 29928 29931 29933
mp 29901 29927 29934
= 7 7439
imp 29936 89
all 29937
imp 29938 89
= 680 168
imp 29940 89
all 29941
imp 29942 89
imp 186 15425
imp 29943 29944
spec 15430 193 15431
spec 29945 7436 29946
mp 173 29947 2722
= 193 7436
imp 7435 186
spec 110 193 2722
spec 29950 7436 29951
subst 7440 7436 231 7438 7456
subst 7435 231 7436 29953 7458
mp 29949 29952 29954
mp 29939 29948 29955
mp 29897 29935 29956
mp 29884 29893 29957
intro 29958
gen 29959
gen 29960
mp 268 29879 29961
intro 29962
= 13264 363
imp 29964 89
all 29965
imp 29966 89
* 112 64
= 29968 69
spec 29965 64 2722
* 127 9748
= 29971 1
* 253 5
* 17852 17
= 29974 13523
refl 29973
law 29976
subst 29975 253 17 2722 29977
= 1 29974
spec 13250 1 13251
spec 26194 5 29980
subst 29979 29973 29968 29981 29977
subst 29972 29973 69 29978 29982
mp 29969 29970 29983
intro 29984
mp 29967 2722 29985
intro 29986
gen 29987
mp 256 2722 29988
intro 29989
dne 29990
intro 29991
gen 29992
gen 29993
gen 29994
mp 265 29963 29995
intro 29996
+ 5546 1
= 29998 69
imp 29999 89
all 30000
imp 30001 89
= 231 5546
imp 30003 89
all 30004
imp 30005 89
= 29998 5
imp 30007 89
all 30008
imp 30009 89
imp 30010 244
imp 30006 30011
spec 22321 5546 22322
spec 30012 59 30013
= 51 5546
= 51 1
imp 30016 244
spec 110 51 2722
spec 30017 5546 30018
= 1 5546
refl 5546
law 30021
subst 30020 5546 51 5561 30022
mp 30015 30019 30023
mp 30006 30014 30024
= 29998 148
imp 30026 89
all 30027
imp 30028 89
imp 244 30029
imp 508 30030
= 24976 17852
imp 30032 89
all 30033
imp 30034 89
imp 108 30035
imp 374 30036
all 30037
spec 24991 5 24992
spec 30038 51 30039
spec 30031 1 30040
mp 240 30041 2722
mp 244 30042 2722
mp 30002 30025 30043
intro 30044
intro 30045
gen 30046
gen 30047
mp 252 29997 30048
intro 30049
spec 22329 1 22330
mp 97 30051 7679
gen 30052
mp 236 30050 30053
intro 30054
imp 117 89
= 221 220
* 112 193
= 220 30058
imp 30059 3307
imp 2175 30060
= 30058 221
= 112 5
imp 30062 30063
imp 24929 30064
all 30065
spec 226 5 2722
spec 30066 17 30067
spec 30061 1 30068
imp 29668 378
spec 206 17 2722
spec 30070 5 30071
mp 30056 30072 2722
mp 390 30069 30073
* 112 6
= 1 30075
refl 220
law 30077
subst 30076 220 221 2722 30078
mp 30057 30074 30079
subst 2925 5 17 30080 2956
mp 37 2722 30081
intro 30082
= 30058 220
imp 30084 8350
imp 132 30085
* 127 193
= 30087 221
= 127 5
imp 30088 30089
imp 22539 30090
all 30091
spec 226 17 2722
spec 30092 5 30093
spec 30086 1 30094
mp 117 30095 2722
mp 222 30096 2722
mp 37 2722 30097
intro 30098
mp 30056 30083 30099
intro 30100
dne 30101
intro 30102
gen 30103
gen 30104
gen 30105
mp 230 30055 30106
intro 30107
= 28979 0
= 127 128
= 1 9407
refl 9326
law 30112
subst 30111 9326 112 21697 30113
subst 30110 0 1 7715 30114
subst 9739 113 17 2722 30115
intro 30116
= 29549 0
= 13512 0
imp 30119 191
spec 218 64 2722
spec 30120 1 30121
+ 9748 5
= 30123 1
= 1 29677
mulS 1 5
law 30126
refl 28979
law 30128
subst 30125 28979 29549 30127 30129
subst 30124 28979 0 2722 30130
mp 30118 30122 30131
mp 191 30117 30132
intro 30133
+ 30075 28979
+ 30075 0
= 30135 30136
+ 1 29677
= 30138 7442
= 29677 0
imp 30139 30140
+ 1 29682
= 30142 13
= 29682 5
imp 30143 30144
all 30145
spec 46 28979 2722
spec 30146 0 30147
spec 30141 30075 30148
+ 16452 29677
= 30150 1
* 113 6
* 12260 168
= 30153 1
* 17 6
* 112 168
= 30156 1
+ 16452 0
= 1 30158
add0 30075
law 30160
refl 30136
law 30162
subst 30159 30136 30075 30161 30163
= 1 16452
refl 30075
law 30166
subst 30165 30075 30155 2722 30167
subst 30157 30075 30136 30164 30168
* 1 168
= 30153 30170
refl 30152
law 30172
subst 30171 113 17 2722 30173
subst 30154 30155 30136 30169 30174
+ 12755 112
+ 64 30176
+ 1 30177
= 1 30153
* 16554 5876
+ 5 127
* 30181 16548
= 30182 1
+ 1 64
+ 30184 30176
+ 28030 1
+ 5 13512
= 30186 30187
spec 22 64 25355
spec 30188 30176 30189
* 1 5876
* 112 5876
+ 30191 30192
* 5 16548
* 127 16548
+ 30194 30195
= 30196 1
+ 30184 30192
+ 28030 30195
= 30199 30186
= 30195 1
+ 112 12755
spec 21690 12755 21691
+ 16453 148
+ 16458 146
= 30205 1
+ 112 148
+ 127 146
= 30208 128
refl 30207
law 30210
subst 30209 148 12755 26648 30211
= 30205 28323
spec 53 112 2722
refl 30204
law 30215
subst 30213 16453 112 30214 30216
subst 30206 30207 30202 30212 30217
* 127 231
+ 16458 13264
= 30219 30220
spec 28108 51 28109
spec 30221 5 30222
subst 30201 30204 30202 30218 30223
subst 30201 30202 30176 30203 30224
refl 30198
law 30226
subst 30200 30192 30176 30225 30227
+ 1 30195
= 30196 30229
= 30194 1
+ 52 64
+ 9580 9748
+ 1 9748
= 30233 30234
refl 30232
law 30236
subst 30235 52 1 9583 30237
spec 25468 5 25469
subst 30231 30232 30184 30238 30239
refl 30193
law 30241
subst 30230 30191 30184 30240 30242
subst 30197 30198 30185 30228 30243
* 30181 1
+ 59 13264
= 30245 30246
spec 79 112 25479
spec 30247 5876 30248
subst 30183 30193 30185 30244 30249
subst 30183 30185 30178 30190 30250
* 16554 6
* 30181 168
= 30253 30245
refl 30252
law 30255
subst 30254 6 5876 27809 30256
spec 21690 1 21691
subst 30171 113 16554 30258 30173
subst 30154 30252 30180 30257 30259
subst 30154 30180 30178 30251 30260
subst 30179 30152 30178 30261 30173
+ 30176 30184
+ 12800 127
+ 30264 28030
= 30265 1
+ 64 112
+ 1 30267
+ 12755 30268
+ 9748 127
+ 5 30270
+ 12800 30271
= 30272 1
+ 12755 30267
+ 1 30274
+ 12800 30270
+ 5 30276
= 30277 8
+ 12800 13512
+ 9748 27246
= 30279 30280
spec 28215 64 28216
spec 30281 112 30282
refl 30275
law 30284
subst 30278 30274 30177 30283 30285
spec 28215 1 28216
spec 27248 30267 30287
subst 30273 30275 30178 30286 30288
+ 112 30184
+ 12755 30290
+ 127 28030
+ 12800 30292
= 30293 27246
= 30292 1
+ 112 64
+ 1 30296
+ 127 9748
+ 5 30298
= 30299 8
spec 21690 64 21691
refl 30297
law 30302
subst 30300 30296 30267 30301 30303
spec 25777 64 25778
subst 30295 30297 30268 30304 30305
refl 30291
law 30307
subst 30294 30290 30268 30306 30308
+ 30264 1
+ 12800 128
= 30310 30311
+ 12757 5
+ 30313 1
= 30314 28211
all 30315
spec 23 12755 2722
spec 30316 112 30317
spec 30312 30184 30318
subst 30266 30291 30269 30309 30319
subst 30266 30269 30178 30289 30320
+ 30176 28979
+ 30264 29677
= 30323 30310
= 29677 1
= 29677 59
subst 30326 6 5876 27809 30129
subst 30325 30191 30184 30240 30327
refl 30322
law 30329
subst 30324 28979 30184 30328 30330
= 30150 30138
= 16452 1
= 16452 13264
subst 30334 6 5876 27809 30167
subst 30333 30192 30176 30225 30335
refl 30135
law 30337
subst 30332 30075 30176 30336 30338
subst 30151 30322 30263 30331 30339
subst 30151 30263 30178 30321 30340
subst 30151 30178 30152 30262 30341
subst 30151 30152 30136 30175 30342
mp 30137 30149 30343
mp 30109 30134 30344
mp 8350 2722 30345
intro 30346
gen 30347
mp 116 2722 30348
intro 30349
dne 30350
intro 30351
intro 30352
gen 30353
gen 30354
gen 30355
mp 227 30108 30356
intro 30357
+ 5 193
= 30359 0
imp 30360 7218
imp 217 30361
all 30362
= 7442 0
imp 30364 1597
ind 217
mp 30365 30366 15419
= 9 0
nz 8
law 30369
s 18
= 30371 1
+ 17 6
= 1 30373
addS 5 1
law 30375
refl 30359
law 30377
subst 30374 30359 9 30376 30378
subst 30372 30359 0 2722 30379
mp 30368 30370 30380
intro 30381
dne 30382
intro 30383
intro 30384
gen 30385
mp 30363 30367 30386
gen 30387
mp 219 30358 30388
intro 30389
spec 19746 1 19747
mp 108 30391 2722
mp 187 30392 2722
mp 186 15433 30393
mp 204 30394 2722
mp 1507 15421 30395
intro 30396
dne 30397
intro 30398
intro 30399
gen 30400
gen 30401
mp 215 30390 30402
intro 30403
spec 2168 1 2722
= 8448 1
= 1 133
refl 135
law 30408
subst 30407 135 17 2722 30409
subst 4359 17 135 30410 4388
= 8448 128
+ 51 16554
+ 112 193
+ 127 6
= 1 30415
= 30415 1
+ 112 231
+ 127 5876
= 30419 1
+ 51 113
+ 51 12260
= 30422 231
refl 30421
law 30424
subst 30423 113 16554 30258 30425
+ 127 231
+ 51 128
= 30427 30428
spec 25768 51 25769
spec 30429 1 30430
subst 30420 30421 30413 30426 30431
= 30415 128
refl 30414
law 30434
subst 30433 193 231 7458 30435
subst 30417 30418 30413 30432 30436
subst 30416 30414 30413 30437 30435
+ 2453 1
+ 7490 5
= 30440 1
+ 7490 1
= 30442 30428
spec 5880 112 5881
spec 30443 1 30444
subst 30441 30421 30413 30426 30445
= 8448 13
refl 680
law 30448
subst 30447 298 2453 21707 30449
subst 30406 30439 30413 30446 30450
subst 30406 30413 30414 30438 30451
subst 30412 193 5 28533 30452
subst 30406 135 17 30411 30453
mp 889 30405 30454
intro 30455
mp 2170 2722 30456
intro 30457
gen 30458
mp 196 7728 30459
intro 30460
dne 30461
mp 892 2722 30462
intro 30463
= 112 113
= 1 9326
refl 9318
law 30467
subst 30466 9318 17 16565 30468
subst 30465 0 1 7715 30469
subst 6486 25 5 2722 30470
mp 37 2722 30471
intro 30472
dne 30473
mp 892 2722 30474
intro 30475
mp 192 30464 30476
intro 30477
dne 30478
mp 892 2722 30479
intro 30480
gen 30481
mp 107 2722 30482
intro 30483
dne 30484
intro 30485
intro 30486
gen 30487
gen 30488
mp 211 30404 30489
intro 30490
imp 1885 8279
all 30492
imp 206 30493
all 30494
imp 97 89
imp 30496 7349
all 30497
ind 206
mp 97 2722 7679
intro 30500
dne 30501
intro 30502
gen 30503
mp 30498 30499 30504
spec 175 1 2722
spec 174 17 30506
spec 30070 1 2722
= 577 6
imp 30509 89
all 30510
imp 30511 89
imp 650 30512
spec 175 17 2722
spec 30513 1 30514
mp 121 30515 2722
subst 8357 193 5 28533 30516
mp 892 2722 30517
intro 30518
mp 287 30508 30519
mp 279 30507 30520
subst 29664 193 5 28533 30521
mp 7611 2722 30522
intro 30523
gen 30524
mp 196 7728 30525
intro 30526
dne 30527
mp 8279 2722 30528
intro 30529
spec 97 6 2722
subst 8311 0 1 7715 30531
mp 8279 2722 30532
intro 30533
mp 192 30530 30534
intro 30535
dne 30536
intro 30537
gen 30538
intro 30539
gen 30540
mp 30495 30505 30541
mp 207 30491 30542
intro 30543
imp 7218 89
= 6 193
imp 30546 89
all 30547
imp 30548 89
imp 30545 30549
imp 198 30550
all 30551
imp 1597 89
= 0 193
imp 30554 89
all 30555
imp 30556 89
imp 30553 30557
ind 198
mp 1597 2722 7682
intro 30560
dne 30561
intro 30562
mp 30558 30559 30563
= 193 193
spec 30547 1 2722
mp 30565 30566 7460
intro 30567
intro 30568
intro 30569
gen 30570
mp 30552 30564 30571
mp 199 30544 30572
intro 30573
spec 110 1 2722
spec 109 5 30575
subst 2925 5 1 2722 2956
mp 1302 30576 30577
mp 204 15434 30578
mp 1507 15421 30579
intro 30580
intro 30581
gen 30582
gen 30583
mp 190 30574 30584
intro 30585
nz 1
law 30587
= 30359 7444
+ 1 6
= 30590 7442
= 6 0
imp 30591 30592
+ 1 168
= 30594 13
= 168 5
imp 30595 30596
all 30597
spec 46 193 2722
spec 30598 0 30599
spec 30593 5 30600
= 30373 1
= 1 9318
refl 7444
law 30604
subst 30603 7444 5 9575 30605
subst 27780 5 7444 30606 2722
+ 17 5876
= 30608 1
+ 17 231
= 30610 27789
spec 25613 51 25614
spec 30611 1 30612
subst 30609 5878 27777 27787 30613
= 30373 25
subst 30615 193 231 7458 30378
subst 30602 26742 27777 30614 30616
subst 30602 27777 7 27814 30617
subst 30602 7 7444 30607 30618
mp 30589 30601 30619
mp 7218 30588 30620
mp 89 2722 30621
intro 30622
gen 30623
mp 179 2722 30624
intro 30625
dne 30626
intro 30627
gen 30628
mp 182 30586 30629
intro 30630
spec 29941 1 2722
+ 298 5
= 30633 193
= 1 135
refl 25
law 30636
subst 30635 25 5 2722 30637
subst 2925 5 25 30638 2956
= 30633 1
+ 51 42
s 25
s 135
= 1 30643
= 30643 1
+ 42 51
+ 5 112
+ 30647 51
= 30648 1
+ 1 16548
spec 26743 17 26745
+ 1 16553
+ 5 16558
= 30653 8
refl 30652
law 30655
subst 30654 16553 16548 16557 30656
+ 30647 1
= 30658 25611
spec 22 17 25355
spec 30659 51 30660
subst 30649 30652 30650 30657 30661
subst 30649 30650 30641 30651 30662
s 42
= 1 30648
+ 42 0
s 30666
+ 30647 0
s 30668
= 30669 193
add0 42
law 30671
refl 30667
law 30673
subst 30670 30666 42 30672 30674
addS 42 0
law 30676
subst 30649 30667 30664 30675 30677
refl 30646
law 30679
subst 30665 30646 30664 30678 30680
= 30643 193
spec 16555 1 16556
refl 30642
law 30684
subst 30682 25 42 30683 30685
subst 30645 30664 30646 30681 30686
subst 30645 30646 30641 30663 30687
subst 30644 30642 30641 30688 30685
+ 2453 5
= 30690 1
+ 51 135
= 30692 231
refl 27789
law 30694
subst 30693 25 42 30683 30695
= 30439 30421
spec 5880 17 5881
spec 30697 1 30698
subst 30691 27789 30641 30696 30699
= 30633 13
refl 169
law 30702
subst 30701 168 16548 16575 30703
subst 30640 27788 30641 30700 30704
subst 30640 30641 30642 30689 30705
subst 30634 25 5 30639 30706
mp 170 30632 30707
intro 30708
mp 29943 2722 30709
intro 30710
gen 30711
mp 107 2722 30712
intro 30713
dne 30714
intro 30715
gen 30716
gen 30717
mp 176 30631 30718
intro 30719
spec 130 1 2722
+ 113 5
= 30722 18
= 12261 113
= 12260 112
imp 30724 30725
= 23085 8
= 23084 5
imp 30727 30728
all 30729
spec 40 113 2722
spec 30730 17 30731
spec 30726 5 30732
+ 12260 17
= 30734 1
+ 1 30647
+ 133 5
= 1 30737
= 30737 1
+ 17 127
+ 30740 5
= 30741 1
+ 5 16554
spec 32 112 25629
+ 17 12260
= 30745 25
refl 25611
law 30747
subst 30746 113 16554 30258 30748
+ 30740 1
+ 17 128
= 30750 30751
spec 25314 112 25315
spec 30752 1 30753
subst 30742 25611 30743 30749 30754
subst 30742 30743 30736 30744 30755
= 30737 13
spec 21690 5 21691
refl 159
law 30759
subst 30757 135 30647 30758 30760
subst 30739 30658 30736 30756 30761
subst 30738 159 30736 30762 30760
+ 16554 5
+ 30181 17
= 30765 1
+ 1 135
+ 5 133
= 30768 8
refl 30767
law 30770
subst 30769 135 30647 30758 30771
+ 30181 1
= 30773 25776
spec 22 112 25355
spec 30774 5 30775
subst 30766 30767 30736 30772 30776
= 30734 42
refl 30722
law 30779
subst 30778 113 16554 30258 30780
subst 30735 30764 30736 30777 30781
subst 30735 30736 159 30763 30782
subst 30735 159 18 2722 30783
mp 30723 30733 30784
mp 114 30721 30785
intro 30786
mp 132 2722 30787
intro 30788
gen 30789
mp 162 2722 30790
intro 30791
dne 30792
intro 30793
gen 30794
gen 30795
gen 30796
mp 167 30720 30797
intro 30798
+ 13254 1
= 30800 146
imp 30801 89
all 30802
imp 30803 89
+ 847 1
= 30805 13254
imp 30806 89
all 30807
imp 30808 89
+ 12755 13264
+ 13254 30810
= 30811 146
spec 30807 30810 2722
+ 12800 64
+ 847 30814
= 30815 9782
= 1 25212
refl 490
law 30818
subst 30817 490 127 2722 30819
subst 14778 127 490 30820 14914
* 25212 5
+ 12800 30822
+ 847 30823
* 25212 1
= 30824 30825
= 1 12260
refl 113
law 30828
subst 30827 113 17 2722 30829
subst 4359 17 113 30830 4388
= 30824 1
+ 12755 12757
+ 13293 30833
+ 64 30834
* 490 113
* 25212 12260
= 1 30837
= 30837 1
+ 5 379
* 30840 16554
+ 17 527
* 30842 30181
= 30843 1
+ 64 12755
+ 13293 12757
+ 30845 30846
+ 9748 12800
+ 10798 12774
+ 30848 30849
= 30850 1
+ 12755 30846
+ 64 30852
+ 12800 30849
+ 9748 30854
= 30855 13512
+ 12800 25286
+ 10798 27246
= 30857 30858
spec 28215 13293 28216
spec 30859 12757 30860
refl 30853
law 30862
subst 30856 30852 30834 30861 30863
+ 30848 1
= 30865 30280
spec 14422 12755 14423
spec 30866 30846 30867
subst 30851 30853 30835 30864 30868
* 5 16554
* 379 16554
+ 30870 30871
* 17 30181
* 527 30181
+ 30873 30874
= 30875 1
+ 30845 30871
+ 30848 30874
= 30878 30865
= 30874 1
+ 13301 13254
+ 10806 847
= 30882 1
+ 13293 13254
+ 10798 847
= 30885 25286
refl 30884
law 30887
subst 30886 13254 12757 13258 30888
+ 1 847
= 30882 30890
refl 30881
law 30892
subst 30891 13301 13293 13306 30893
subst 30883 30884 30846 30889 30894
spec 13381 1 13382
spec 21681 112 30896
subst 30880 30881 30846 30895 30897
refl 30877
law 30899
subst 30879 30871 30846 30898 30900
+ 1 30874
= 30875 30902
= 30873 1
+ 59 12755
+ 69 12800
= 30906 28052
refl 30905
law 30908
subst 30907 59 64 13526 30909
spec 72 112 13943
subst 30904 30905 30845 30910 30911
refl 30872
law 30913
subst 30903 30870 30845 30912 30914
subst 30876 30877 30847 30901 30915
* 30842 1
+ 70 9731
= 30917 30918
spec 13560 379 13561
spec 30919 16554 30920
subst 30844 30872 30847 30916 30921
subst 30844 30847 30835 30869 30922
* 30840 113
* 30842 12260
= 30925 30917
refl 30924
law 30927
subst 30926 113 16554 30258 30928
* 1 12260
= 30837 30930
spec 11933 5 11934
refl 30836
law 30933
subst 30931 490 30840 30932 30934
subst 30839 30924 30841 30929 30935
subst 30839 30841 30835 30923 30936
subst 30838 30836 30835 30937 30934
+ 13293 12755
+ 64 30939
+ 12757 30940
+ 10798 12800
+ 9748 30942
+ 12774 30943
= 30944 1
+ 12757 30939
+ 64 30946
+ 12774 30942
+ 9748 30948
= 30949 13512
= 30948 1
+ 12757 12755
+ 13293 30952
+ 12774 12800
+ 10798 30954
= 30955 25286
+ 1 12774
= 21639 30957
spec 15 12757 2722
spec 30958 12755 30959
refl 30953
law 30961
subst 30956 30952 30833 30960 30962
+ 12774 25286
+ 10798 21639
= 30964 30965
spec 21646 13293 21647
spec 30966 12755 30967
subst 30951 30953 30834 30963 30968
refl 30947
law 30970
subst 30950 30946 30834 30969 30971
+ 12774 13512
+ 9748 21639
= 30973 30974
spec 21646 64 21647
spec 30975 30939 30976
subst 30945 30947 30835 30972 30977
* 490 1
+ 12755 30979
+ 12757 30980
+ 12774 30823
= 30982 21639
= 30823 1
+ 64 13293
+ 12755 30985
+ 9748 10798
+ 12800 30987
= 30988 1
+ 12755 13293
+ 64 30990
+ 12800 10798
+ 9748 30992
= 30993 13512
spec 28053 13293 28054
refl 30991
law 30996
subst 30994 30990 30939 30995 30997
spec 30281 13293 30282
subst 30989 30991 30940 30998 30999
= 30823 27246
= 30822 1
* 30840 1
* 30842 5
= 31004 1
+ 59 13301
+ 69 10806
= 31007 1
+ 64 13301
+ 9748 10806
= 31010 13512
refl 31009
law 31012
subst 31011 13301 13293 13306 31013
= 31007 13957
refl 31006
law 31016
subst 31015 59 64 13526 31017
subst 31008 31009 30985 31014 31018
spec 30919 1 30920
subst 31005 31006 30985 31019 31020
= 30822 64
refl 30979
law 31023
subst 31022 490 30840 30932 31024
subst 31002 31003 30985 31021 31025
refl 30980
law 31027
subst 31001 30979 30985 31026 31028
subst 30984 30986 30940 31000 31029
refl 30981
law 31031
subst 30983 30980 30940 31030 31032
+ 1 30823
= 30824 31034
+ 13254 30980
refl 31036
law 31037
subst 31035 13254 12757 13258 31038
subst 30832 30981 30941 31033 31039
subst 30832 30941 30835 30978 31040
subst 30832 30835 30836 30938 31041
subst 30826 113 17 30831 31042
subst 30816 490 127 30821 31043
mp 30812 30813 31044
intro 31045
mp 30809 2722 31046
intro 31047
gen 31048
mp 116 2722 31049
intro 31050
dne 31051
mp 30804 2722 31052
intro 31053
gen 31054
mp 131 2722 31055
intro 31056
dne 31057
intro 31058
intro 31059
gen 31060
gen 31061
gen 31062
gen 31063
mp 158 30799 31064
intro 31065
+ 1359 1
= 31067 133
imp 31068 89
all 31069
imp 31070 89
+ 6755 1
= 31072 1359
imp 31073 89
all 31074
imp 31075 89
+ 1359 8
= 31077 133
spec 31074 8 2722
+ 6755 18
= 31080 16554
+ 25212 1
= 31080 31082
= 31080 1
+ 112 379
+ 5 31085
+ 1 31086
+ 490 113
+ 25212 12260
= 1 31089
= 31089 1
+ 30840 16554
+ 30842 30181
= 31093 1
+ 1 31085
+ 5 31095
spec 32 31085 25629
+ 379 16554
+ 5 31098
+ 527 30181
+ 17 31100
= 31101 25
= 31100 1
+ 1 1359
+ 5 6755
= 31105 8
spec 11933 112 11934
refl 31104
law 31108
subst 31106 1359 31085 31107 31109
+ 527 8
+ 5 1675
= 31111 31112
spec 11831 1 11832
spec 31113 112 31114
subst 31103 31104 31095 31110 31115
refl 31099
law 31117
subst 31102 31098 31095 31116 31118
+ 30842 1
+ 17 1675
= 31120 31121
spec 25314 379 25315
spec 31122 16554 31123
subst 31094 31099 31096 31119 31124
subst 31094 31096 31087 31097 31125
+ 30840 113
+ 30842 12260
= 31128 31120
refl 31127
law 31130
subst 31129 113 16554 30258 31131
+ 1 12260
= 31089 31133
refl 31088
law 31135
subst 31134 490 30840 30932 31136
subst 31091 31127 31092 31132 31137
subst 31091 31092 31087 31126 31138
subst 31090 31088 31087 31139 31136
+ 31085 13
+ 127 527
+ 31142 25364
= 31143 1
+ 1 30840
+ 112 31145
+ 5 30842
+ 127 31147
= 31148 1
+ 112 30840
+ 1 31150
+ 127 30842
+ 5 31152
= 31153 8
+ 127 25
= 31155 30751
spec 25768 5 25769
spec 31156 379 31157
refl 31151
law 31159
subst 31154 31150 31086 31158 31160
spec 25777 30840 25778
subst 31149 31151 31087 31161 31162
+ 379 13
+ 112 31164
+ 527 25364
+ 127 31166
= 31167 128
= 31166 1
+ 1 490
+ 5 25212
= 31171 8
refl 31170
law 31173
subst 31172 490 30840 30932 31174
spec 31113 5 31114
subst 31169 31170 31145 31175 31176
refl 31165
law 31178
subst 31168 31164 31145 31177 31179
+ 31142 1
+ 127 1675
= 31181 31182
+ 490 1
= 31184 25765
all 31185
spec 23 112 2722
spec 31186 379 31187
spec 31183 13 31188
subst 31144 31165 31146 31180 31189
subst 31144 31146 31087 31163 31190
+ 31085 8
+ 31142 18
= 31193 31181
refl 31192
law 31195
subst 31194 8 13 25571 31196
+ 1 18
= 31080 31198
refl 31077
law 31200
subst 31199 1359 31085 31107 31201
subst 31084 31192 31141 31197 31202
subst 31084 31141 31087 31191 31203
subst 31084 31087 31088 31140 31204
subst 31083 113 17 30831 31205
subst 31081 490 127 30821 31206
mp 31078 31079 31207
intro 31208
mp 31076 2722 31209
intro 31210
gen 31211
mp 116 2722 31212
intro 31213
dne 31214
mp 31071 2722 31215
intro 31216
gen 31217
mp 131 2722 31218
intro 31219
dne 31220
intro 31221
intro 31222
gen 31223
gen 31224
gen 31225
gen 31226
mp 145 31066 31227
intro 31228
= 12262 17
spec 29856 8 2722
+ 379 18
= 31232 1
= 31232 13
= 1 23084
subst 31235 12260 112 2722 23205
subst 5407 112 12260 31236 8038
+ 1 30181
+ 23084 5
= 1 31239
= 31239 1
+ 23366 5
= 31242 1
+ 5 4357
spec 32 127 25629
+ 17 490
= 31246 25
spec 14402 1 14403
refl 25776
law 31249
subst 31247 128 4357 31248 31250
+ 23366 1
+ 17 6643
= 31252 31253
spec 25314 127 25315
spec 31254 1 31255
subst 31243 25776 31244 31251 31256
subst 31243 31244 31238 31245 31257
= 31239 13
spec 14402 5 14403
refl 12261
law 31261
subst 31259 12260 30181 31260 31262
subst 31241 30773 31238 31258 31263
subst 31240 12261 31238 31264 31262
+ 127 13
+ 379 25364
= 31267 1
+ 5 23084
= 31269 8
refl 31133
law 31271
subst 31270 12260 30181 31260 31272
all 31113
spec 34 127 2722
spec 31274 1 31275
spec 25767 5 31276
subst 31268 31133 31238 31273 31277
= 31232 6643
refl 12262
law 31280
subst 31279 8 13 25571 31281
subst 31233 31266 31238 31278 31282
subst 31233 31238 12261 31265 31283
subst 31234 12260 112 31237 31284
subst 31233 113 17 30831 31285
mp 31230 31231 31286
intro 31287
mp 29858 2722 31288
intro 31289
gen 31290
mp 116 2722 31291
intro 31292
dne 31293
mp 24929 2722 31294
intro 31295
gen 31296
mp 116 2722 31297
intro 31298
dne 31299
intro 31300
intro 31301
gen 31302
gen 31303
gen 31304
mp 126 31229 31305
intro 31306
= 7444 1
spec 106 0 2722
= 9318 1
subst 31310 5 1 2722 9575
mp 31308 31309 31311
intro 31312
intro 31313
gen 31314
gen 31315
mp 111 31307 31316
intro 31317
= 7436 193
spec 100 51 2722
subst 7441 231 193 7461 7438
mp 31319 31320 31321
intro 31322
gen 31323
mp 103 31318 31324
intro 31325
spec 95 1 2722
spec 3 1 2722
mp 3 31327 31328
intro 31329
gen 31330
mp 98 31326 31331
intro 31332
= 7442 1
spec 90 0 2722
mp 31334 31335 7448
intro 31336
gen 31337
mp 93 31333 31338
intro 31339
* 69 193
* 17 221
= 31341 31342
imp 84 31343
all 31344
* 5 21632
= 1635 31346
ind 84
* 69 0
= 31349 1
* 5 0
* 17 0
= 31352 70
= 1 31351
mul0 1
law 31355
refl 21632
law 31357
subst 31354 21632 0 31356 31358
refl 31351
law 31360
subst 31353 0 21632 31359 31361
= 1 31352
mul0 5
law 31364
subst 31363 31351 0 31365 31361
subst 7673 31351 31346 31362 31366
mul0 59
law 31368
subst 31350 0 31346 31367 31369
mp 31347 31348 31370
* 363 6
= 31372 1
+ 82 69
* 363 5
+ 31375 363
= 31376 1
+ 83 69
+ 28456 363
= 31379 1
+ 59 5
* 17 31381
+ 69 17
* 112 31383
= 31384 253
= 1 30155
mulS 5 1
law 31387
refl 221
law 31389
subst 31386 221 31381 31388 31390
refl 31382
law 31392
subst 31385 31381 221 31391 31393
= 1 31384
+ 69 1
* 112 31396
+ 28456 253
= 31397 31398
spec 26162 59 26163
spec 31399 5 31400
subst 31395 31382 31378 31401 31393
subst 31380 31382 31342 31394 31402
= 31376 27586
refl 31374
law 31405
subst 31404 82 83 2722 31406
subst 31377 31378 31342 31403 31407
mulS 69 1
law 31409
subst 31373 31374 31342 31408 31410
intro 31411
gen 31412
mp 31345 31371 31413
gen 31414
gen 31415
mp 87 31340 31416
intro 31417
* 10993 5
= 31419 1
* 1 18
* 5 10993
= 31422 1
+ 13523 64
+ 12755 9748
= 31425 1
+ 70 64
+ 148 9748
+ 148 1
= 31428 31429
spec 66 1 2722
spec 65 5 31431
refl 31427
law 31433
subst 31430 64 59 31432 31434
= 31425 30234
spec 65 17 31431
refl 31424
law 31438
subst 31436 13523 70 31437 31439
subst 31426 31427 77 31435 31440
* 5 113
+ 12755 59
= 31442 31443
spec 73 17 25454
spec 31444 5 31445
subst 31423 31424 77 31441 31446
* 10993 1
* 1 10993
= 31448 31449
spec 66 18 2722
spec 31450 1 31451
subst 31420 31421 77 31447 31452
gen 31453
gen 31454
gen 31455
mp 81 31418 31456
intro 31457
* 17 30359
+ 69 220
= 31459 31460
imp 72 31461
all 31462
* 5 7442
+ 59 31351
= 31464 31465
ind 72
* 17 7444
= 31468 1
= 69 1
+ 59 0
+ 69 0
= 31472 31396
refl 31471
law 31474
subst 31473 0 31351 31366 31475
= 1 31472
add0 59
law 31478
subst 31477 31471 59 31479 31475
subst 31470 31471 31465 31476 31480
= 31468 70
refl 31464
law 31483
subst 31482 7442 1 7448 31484
subst 31469 59 31465 31481 31485
mp 31466 31467 31486
* 112 30373
= 31488 1
* 17 9
* 112 30371
= 31491 1
+ 68 17
* 112 18
+ 31494 112
= 31495 1
+ 71 17
+ 363 148
+ 31498 112
= 31499 1
+ 70 17
+ 69 31501
+ 148 112
+ 363 31503
+ 363 1
= 31504 31505
mulS 17 1
law 31507
subst 30076 220 31501 31508 30078
refl 31502
law 31510
subst 31506 31501 220 31509 31511
+ 31498 1
+ 363 31429
= 31513 31514
+ 14596 5
+ 31516 1
+ 14596 8
= 31517 31518
all 31519
spec 23 69 2722
spec 31520 70 31521
spec 31515 17 31522
subst 31500 31502 31460 31512 31523
= 31495 16554
refl 31493
law 31526
subst 31525 68 71 2722 31527
subst 31496 31497 31460 31524 31528
mulS 17 8
law 31530
subst 31492 31493 31460 31529 31531
= 31488 253
refl 31459
law 31534
subst 31533 30359 9 30376 31535
subst 31489 31490 31460 31532 31536
intro 31537
gen 31538
mp 31463 31487 31539
gen 31540
gen 31541
mp 75 31458 31542
intro 31543
= 221 29315
imp 65 31545
all 31546
= 21632 48
ind 65
= 31351 1
* 0 5
= 1 31551
spec 49 1 2722
refl 48
law 31554
subst 31552 48 0 31553 31555
subst 31550 0 48 31556 31356
mp 31548 31549 31557
= 30155 1
= 31383 1
+ 64 5
= 1 19762
spec 62 1 2722
spec 61 5 31563
refl 29315
law 31565
subst 31562 29315 31561 31564 31566
= 31383 42
refl 31381
law 31569
subst 31568 59 64 2722 31570
subst 31560 31561 29315 31567 31571
subst 31559 31381 29315 31572 31388
intro 31573
gen 31574
mp 31547 31558 31575
gen 31576
mp 67 31544 31577
intro 31578
* 6 193
+ 221 193
= 31580 31581
imp 61 31582
all 31583
+ 21632 0
= 29438 31585
ind 61
= 29442 1
+ 31351 0
= 1 31589
add0 21632
law 31591
refl 31585
law 31593
subst 31590 31585 21632 31592 31594
subst 7673 21632 31585 31595 31359
subst 31588 0 31585 31596 29446
mp 31586 31587 31597
* 168 6
= 31599 1
+ 982 168
= 31601 1
+ 60 6
+ 69 5
+ 31604 168
= 31605 1
+ 60 5
s 31607
+ 31604 17
s 31609
= 31610 1
+ 31381 1
s 31612
+ 31383 5
s 31614
= 31615 1
+ 31381 193
+ 31383 6
= 31618 30590
refl 31617
law 31620
subst 31619 31381 221 31391 31621
= 1 31618
addS 31381 1
law 31624
subst 31623 31617 31613 31625 31621
subst 31616 31617 31581 31622 31626
= 31610 193
+ 31604 1
+ 31396 5
= 31629 31630
+ 460 1
+ 31505 5
= 31632 31633
all 31634
spec 29 59 2722
spec 31635 1 31636
spec 31631 5 31637
refl 31608
law 31639
subst 31628 31607 31612 31638 31640
subst 31611 31613 31581 31627 31641
addS 60 5
law 31643
subst 31606 31608 31581 31642 31644
= 31601 30594
subst 31646 58 60 2722 29560
subst 31602 31603 31581 31645 31647
mulS 6 1
law 31649
subst 31600 29558 31581 31648 31650
intro 31651
gen 31652
mp 31584 31598 31653
gen 31654
mp 63 31579 31655
intro 31656
* 51 193
= 31658 193
imp 56 31659
all 31660
* 51 0
= 31662 0
ind 56
mul0 51
law 31665
mp 31663 31664 31666
* 51 6
= 31668 1
+ 55 51
+ 963 51
= 31671 1
+ 55 0
s 31673
+ 963 0
s 31675
= 31676 1
s 55
= 964 193
refl 31678
law 31680
subst 31679 55 1 2722 31681
= 31676 193
add0 55
law 31684
refl 31674
law 31686
subst 31683 31673 55 31685 31687
subst 31677 31678 193 31682 31688
addS 55 0
law 31690
subst 31672 31674 193 31689 31691
mulS 51 1
law 31693
subst 31669 31670 193 31692 31694
intro 31695
gen 31696
mp 31661 31667 31697
mp 57 31657 31698
intro 31699
= 9580 1
+ 21632 1
+ 31351 5
= 31703 1
= 31703 13
refl 31702
law 31706
subst 31705 21632 0 31356 31707
subst 31704 2 1 31328 31708
mulS 1 0
law 31710
subst 31701 31702 1 31709 31711
gen 31712
mp 54 31700 31713
intro 31714
* 0 193
= 31716 0
imp 49 31717
all 31718
* 0 0
= 31720 0
ind 49
mul0 0
law 31723
mp 31721 31722 31724
* 0 6
= 31726 1
+ 48 0
+ 31551 0
= 31729 1
add0 48
law 31731
subst 31730 48 0 2722 31732
mulS 0 1
law 31734
subst 31727 31728 0 31733 31735
intro 31736
gen 31737
mp 31719 31725 31738
mp 50 31715 31739
intro 31740
= 113 25
imp 31742 8350
= 128 8
imp 31744 30089
all 31745
spec 40 17 2722
spec 31746 5 31747
spec 31743 1 31748
= 135 1
= 30647 1
spec 14 5 7437
subst 31751 13 8 31752 2722
subst 31750 42 8 31753 30683
mp 36 31749 31754
intro 31755
gen 31756
gen 31757
gen 31758
mp 47 31741 31759
intro 31760
+ 17 193
= 31762 30359
imp 31763 37
imp 38 31764
all 31765
= 7444 7442
imp 31767 104
ind 38
subst 31310 7442 1 7448 2722
subst 8956 7444 1 31770 30606
intro 31771
mp 31768 31769 31772
= 30642 9
inj 25 8
law 31775
+ 112 6
= 31777 1
subst 31778 30359 9 30376 2722
= 1 31777
addS 17 1
law 31781
refl 31762
law 31783
subst 31780 31762 30642 31782 31784
subst 30645 31762 9 31779 31785
mp 31774 31776 31786
mp 36 2722 31787
intro 31788
intro 31789
gen 31790
mp 31766 31773 31791
gen 31792
gen 31793
mp 41 31761 31794
intro 31795
+ 112 18
= 31797 1
+ 10993 5
= 31799 1
+ 25364 1
+ 3431 1
= 31802 26025
spec 25314 17 25315
spec 31803 1 31804
= 31799 13
spec 16555 5 16556
refl 19
law 31808
subst 31806 18 25364 31807 31809
subst 31800 31801 31 31805 31810
= 1 31799
+ 10993 1
= 31813 26024
spec 12264 5 12265
spec 31814 1 31815
subst 31812 19 20 31816 31809
subst 31798 19 31 31811 31817
gen 31818
gen 31819
gen 31820
mp 35 31796 31821
intro 31822
+ 17 13
+ 135 17
= 1 31825
spec 12264 1 12265
spec 25313 5 31827
refl 26
law 31829
subst 31826 26 31824 31828 31830
= 31797 113
refl 20
law 31833
subst 31832 8 13 25571 31834
subst 31798 31824 26 31831 31835
subst 31800 20 26 31836 31816
gen 31837
gen 31838
gen 31839
mp 30 31823 31840
intro 31841
+ 18 193
+ 17 30359
= 31843 31844
imp 21 31845
all 31846
+ 8 0
+ 5 7442
= 31848 31849
ind 21
+ 18 0
= 31852 1
= 18 25
= 1 7444
refl 7442
law 31856
subst 31855 7442 1 7448 31857
subst 31854 1 7442 31858 9127
add0 8
law 31860
subst 31853 8 31849 31859 31861
mp 31850 31851 31862
+ 10993 6
= 31864 1
s 19
s 31799
= 31867 1
s 20
s 31797
= 31870 1
+ 17 9
+ 112 30371
= 31873 113
refl 31872
law 31875
subst 31874 9 30359 30379 31876
= 1 31873
addS 17 8
law 31879
subst 31878 31872 31869 31880 31876
subst 31871 31872 31844 31877 31881
= 31867 193
refl 31866
law 31884
subst 31883 19 20 2722 31885
subst 31868 31869 31844 31882 31886
addS 18 1
law 31888
subst 31865 31866 31844 31887 31889
intro 31890
gen 31891
mp 31847 31863 31892
gen 31893
gen 31894
mp 24 31842 31895
intro 31896
= 30359 27772
imp 14 31898
all 31899
= 7442 2
ind 14
= 1 15037
refl 2
law 31904
subst 31903 2 1 31328 31905
subst 31308 1 2 31906 7448
mp 31901 31902 31907
s 13
= 1 27775
spec 11 1 2722
spec 10 5 31911
subst 31910 27772 31909 31912 27820
= 30371 193
refl 9
law 31915
subst 31914 8 13 2722 31916
subst 30372 31909 27772 31913 31917
subst 30602 9 27772 31918 30376
intro 31919
gen 31920
mp 31900 31908 31921
gen 31922
mp 16 31897 31923
intro 31924
+ 6 193
s 30359
= 31926 31927
imp 10 31928
all 31929
+ 193 0
= 31931 7443
ind 10
+ 6 0
= 31934 1
subst 30546 1 7442 31858 7460
add0 193
law 31937
subst 31935 193 7443 31936 31938
mp 31932 31933 31939
+ 168 6
= 31941 1
s 7
s 27778
= 31944 1
s 9
s 30371
= 31947 193
refl 31946
law 31949
subst 31948 9 30359 30379 31950
= 31944 193
refl 31943
law 31953
subst 31952 7 9 2722 31954
subst 31945 31946 31927 31951 31955
addS 6 1
law 31957
subst 31942 31943 31927 31956 31958
intro 31959
gen 31960
mp 31930 31940 31961
gen 31962
mp 12 31925 31963
intro 31964
+ 0 193
= 31966 193
imp 3 31967
all 31968
= 22568 0
ind 3
mp 31970 31971 9223
+ 0 6
= 31973 1
s 2
s 15037
= 31976 193
refl 31975
law 31978
subst 31977 2 1 2722 31979
addS 0 1
law 31981
subst 31974 31975 193 31980 31982
intro 31983
gen 31984
mp 31969 31972 31985
mp 4 31965 31986"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 8
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 8 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0)) → False)) → False) → False)) → False)))) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)) → False)) → False) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((n7 + n11) = n3) → False)) → False) → ((n7 = (Nat.succ n8)) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))) → False)) → False) → False)) → False))))))))))) → ((n4 = (Nat.succ 0)) → ((n5 = 0) → (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = n7)))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0)) → False)) → False) → False)) → False)))) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)) → False)) → False) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((n7 + n11) = n3) → False)) → False) → ((n7 = (Nat.succ n8)) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))) → False)) → False) → False)) → False))))))))))) → ((n4 = 0) → ((n5 = (Nat.succ 0)) → (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n3) → False)) → False) → (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (n7 = (Nat.succ 0))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n6) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0)) → False)) → False) → False)) → False)))) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)) → False)) → False) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((n7 + n11) = n3) → False)) → False) → ((n7 = (Nat.succ n8)) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))) → False)) → False) → False)) → False))))))))))) → (((n4 + n5) = (Nat.succ 0)) → (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False) → (∀ n7 : Nat, (∀ n8 : Nat, ((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, ((((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ n6)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n6)) * n1))) + n8)) → False)) → False) → False)) → False) → (n8 = n7))))))))))))))))))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0))))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n2)) → ((∃ n11 : Nat, ((n7 + n11) = n3)) → ((n7 = (Nat.succ n8)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))) → ((n4 = (Nat.succ 0)) → ((n5 = 0) → (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)))))))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1))) + n8)))) → (n8 = n7)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0))))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n2)) → ((∃ n11 : Nat, ((n7 + n11) = n3)) → ((n7 = (Nat.succ n8)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))) → ((n4 = 0) → ((n5 = (Nat.succ 0)) → (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n3)) → (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + (Nat.succ 0))) * n1))) + n7)))) → (n7 = (Nat.succ 0))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + 0)) * n1))) + (Nat.succ 0))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n6)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ ((0 * (Nat.succ n3)) + n6)) * n1))) + 0))))))) → ((∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + 0)) * n1))) + 0)))))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n6) + n11) = n2)) → ((∃ n11 : Nat, ((n7 + n11) = n3)) → ((n7 = (Nat.succ n8)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n7)) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ ((n6 * (Nat.succ n3)) + n8)) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((((n4 * n6) + (n5 * n7)) * n9) + n10)) + n11) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n7)) * n1))) + ((((n4 * n6) + (n5 * n7)) * n9) + n10))))))))))))))) → (((n4 + n5) = (Nat.succ 0)) → (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → ((∃ n7 : Nat, ((n6 + n7) = n3)) → (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (Nat.succ (Nat.succ 0)))) → (n7 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ n6)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ n6))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ (Nat.succ 0)))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ n6) * (Nat.succ n3)) + n6)) * n1))) + n8)))) → (n8 = n7))))))))))))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))))))) :=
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
