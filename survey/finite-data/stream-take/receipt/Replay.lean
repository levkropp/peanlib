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
+ 1 3
= 9 146
all 147
all 148
s 1
+ 3 150
= 151 86
all 152
all 153
* 3 150
* 3 1
+ 156 3
= 155 157
all 158
all 159
* 1 3
= 156 161
all 162
all 163
+ 0 3
+ 165 1
+ 0 9
= 166 167
all 168
all 169
all 170
+ 1 42
= 172 1
all 173
* 1 42
= 175 42
all 176
imp 177 5
imp 174 178
imp 179 5
imp 180 5
imp 171 181
imp 182 5
imp 183 5
imp 164 184
imp 185 5
imp 186 5
imp 160 187
imp 188 5
imp 189 5
imp 154 190
imp 191 5
imp 192 5
imp 149 193
imp 194 5
imp 195 5
imp 145 196
imp 197 5"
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
= 8 5
bot
imp 73 74
all 75
imp 76 74
all 77
= 2 5
imp 79 74
all 80
imp 81 74
all 82
= 8 6
imp 84 74
all 85
imp 86 74
all 87
= 5 1
= 25 5
imp 90 74
all 91
imp 92 74
imp 89 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 74
all 100
imp 101 74
= 98 5
imp 103 74
all 104
imp 105 74
imp 93 106
imp 102 107
all 108
all 109
all 110
v n4
+ 112 1
= 113 97
imp 114 74
all 115
imp 116 74
+ 112 17
+ 118 1
+ 97 5
= 119 120
imp 121 74
all 122
imp 123 74
imp 93 124
imp 117 125
all 126
all 127
all 128
all 129
+ 120 1
= 131 18
imp 132 74
all 133
imp 134 74
imp 135 102
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 74
all 143
imp 144 74
imp 93 145
all 146
all 147
= 7 5
imp 149 74
all 150
imp 151 74
imp 152 74
all 153
= 1 0
imp 155 74
s 1
= 5 157
imp 158 74
all 159
imp 160 74
imp 156 161
all 162
imp 93 74
= 8 17
imp 165 74
all 166
imp 167 74
imp 164 168
all 169
all 170
imp 89 74
= 141 5
imp 173 74
all 174
imp 175 74
imp 172 176
imp 93 177
all 178
all 179
imp 168 89
imp 93 181
all 182
all 183
= 7 17
imp 185 74
all 186
imp 187 74
imp 164 188
all 189
all 190
imp 176 74
imp 192 168
all 193
all 194
imp 145 93
all 196
all 197
imp 188 74
imp 199 93
all 200
all 201
s 6
+ 203 1
= 204 140
imp 205 74
all 206
imp 207 74
imp 188 208
all 209
all 210
imp 208 188
all 212
all 213
+ 51 1
= 215 6
imp 216 74
all 217
imp 218 74
all 219
s 97
+ 221 1
= 222 17
imp 223 74
all 224
imp 225 74
= 222 5
imp 227 74
all 228
imp 229 74
imp 176 230
imp 226 231
all 232
all 233
all 234
= 9 17
= 7 97
imp 237 74
all 238
imp 239 74
imp 236 240
all 241
all 242
all 243
s 120
= 245 112
s 25
= 247 112
s 112
+ 249 1
= 250 97
imp 251 74
all 252
imp 253 74
imp 254 188
imp 248 255
imp 246 256
all 257
all 258
all 259
all 260
all 261
+ 5 157
= 263 9
all 264
all 265
* 5 157
+ 56 5
= 267 268
all 269
all 270
+ 1 0
= 272 1
all 273
* 1 0
= 275 0
all 276
imp 277 74
imp 274 278
imp 279 74
imp 280 74
imp 24 281
imp 282 74
imp 283 74
imp 64 284
imp 285 74
imp 286 74
imp 271 287
imp 288 74
imp 289 74
imp 266 290
imp 291 74
imp 292 74
imp 16 293
imp 294 74
imp 262 74
imp 244 296
imp 297 74
imp 298 74
imp 235 299
imp 300 74
imp 301 74
imp 180 302
imp 303 74
imp 304 74
imp 198 305
imp 306 74
imp 307 74
imp 148 308
imp 309 74
imp 310 74
imp 220 311
imp 312 74
imp 313 74
imp 214 314
imp 315 74
imp 316 74
imp 211 317
imp 318 74
imp 319 74
imp 202 320
imp 321 74
imp 322 74
imp 184 323
imp 324 74
hyp
mp 184 326 326
mp 202 326 326
mp 211 326 326
mp 214 326 326
mp 220 326 326
mp 148 326 326
mp 198 326 326
mp 180 326 326
mp 235 326 326
mp 244 326 326
mp 262 336 326
intro 337
mp 298 335 338
intro 339
mp 301 334 340
intro 341
mp 304 333 342
intro 343
mp 307 332 344
intro 345
mp 310 331 346
intro 347
mp 313 330 348
intro 349
mp 316 329 350
intro 351
mp 319 328 352
intro 353
mp 322 327 354
intro 355
mp 325 326 356
= 25 42
spec 15 5 326
spec 358 1 359
gen 360
gen 361
mp 16 326 362
+ 17 6
= 364 1
+ 51 13
s 18
= 1 367
= 367 1
+ 13 51
+ 5 17
+ 371 51
= 372 1
+ 51 5
+ 1 374
+ 5 215
+ 51 8
= 376 377
spec 34 1 326
spec 33 51 379
spec 378 5 380
+ 5 51
+ 1 382
+ 17 51
+ 5 384
= 385 8
spec 358 51 359
refl 383
law 388
subst 386 382 374 387 389
+ 371 1
= 391 31
spec 23 1 326
spec 22 5 393
spec 392 51 394
subst 373 383 375 390 395
subst 373 375 366 381 396
s 13
= 1 372
+ 13 0
s 400
+ 371 0
s 402
= 403 157
add0 13
law 405
refl 401
law 407
subst 404 400 13 406 408
addS 13 0
law 410
subst 373 401 398 409 411
refl 370
law 413
subst 399 370 398 412 414
= 367 157
refl 9
law 417
subst 416 8 13 360 418
subst 369 398 370 415 419
subst 369 370 366 397 420
subst 368 9 366 421 418
+ 17 374
= 423 1
+ 51 18
= 425 215
refl 377
law 427
subst 426 8 13 360 428
+ 17 215
+ 51 25
= 430 431
+ 97 8
+ 5 98
= 433 434
all 435
spec 34 5 326
spec 436 51 437
spec 432 1 438
subst 424 377 366 429 439
= 364 25
= 6 1
+ 1 51
spec 15 1 326
spec 14 51 444
= 1 382
= 382 1
s 272
+ 5 0
s 449
= 450 157
add0 1
law 452
refl 448
law 454
subst 451 272 1 453 455
addS 1 0
law 457
subst 447 448 157 456 458
refl 443
law 460
subst 446 443 157 459 461
subst 442 443 215 445 462
refl 263
law 464
subst 441 157 215 463 465
subst 365 376 366 440 466
subst 365 366 9 422 467
gen 468
gen 469
mp 266 326 470
* 17 6
= 472 1
+ 61 5
+ 66 17
= 1 475
= 475 42
* 1 17
= 67 478
spec 63 5 326
spec 479 1 480
refl 268
law 482
subst 477 56 61 481 483
subst 476 268 474 484 483
* 5 215
* 17 374
= 487 1
+ 5 61
spec 358 61 359
* 5 51
+ 491 56
* 17 51
+ 493 66
= 494 1
+ 5 56
+ 17 66
= 497 25
refl 496
law 499
subst 498 56 61 481 500
+ 1 66
= 494 502
spec 53 5 326
refl 492
law 505
subst 503 491 5 504 506
subst 495 496 489 501 507
* 17 215
+ 493 67
= 509 510
* 97 8
* 97 5
* 97 1
+ 513 514
= 512 515
all 516
spec 71 5 326
spec 517 51 518
spec 511 1 519
subst 488 492 489 508 520
subst 488 489 474 490 521
= 472 67
refl 267
law 524
subst 523 157 215 463 525
subst 473 486 474 522 526
subst 473 474 268 485 527
gen 528
gen 529
mp 271 326 530
gen 481
gen 532
mp 64 326 533
+ 97 17
+ 535 5
= 536 1
+ 1 371
+ 97 18
= 1 539
= 539 1
+ 17 13
+ 97 371
= 543 1
+ 1 18
+ 5 535
= 546 8
+ 1 97
= 98 548
spec 15 17 326
spec 549 5 550
refl 545
law 552
subst 547 18 371 551 553
+ 112 8
+ 5 113
= 555 556
all 557
spec 34 17 326
spec 558 1 559
spec 435 5 560
subst 544 545 538 554 561
= 539 98
refl 20
law 564
subst 563 8 13 360 565
subst 541 542 538 562 566
subst 540 20 538 567 565
+ 17 97
+ 569 5
= 570 1
+ 5 42
spec 436 1 437
spec 32 17 573
+ 17 120
= 575 25
spec 549 1 550
refl 31
law 578
subst 576 25 42 577 579
+ 569 1
+ 17 98
= 581 582
= 131 433
all 584
spec 23 5 326
spec 585 17 586
spec 583 1 587
subst 571 31 572 580 588
subst 571 572 538 574 589
= 536 13
refl 19
law 592
subst 591 18 371 551 593
subst 537 391 538 590 594
subst 537 538 20 568 595
gen 596
gen 597
gen 598
mp 24 326 599
gen 453
mp 274 326 601
mul0 1
law 603
gen 604
mp 277 602 605
intro 606
mp 280 600 607
intro 608
mp 283 534 609
intro 610
mp 286 531 611
intro 612
mp 289 471 613
intro 614
mp 292 363 615
intro 616
mp 295 357 617
intro 618
intro 619
+ 6 112
+ 621 1
+ 17 112
= 622 623
imp 624 74
all 625
imp 626 74
+ 140 5
+ 628 1
= 629 120
imp 630 74
all 631
imp 632 74
= 141 97
imp 634 74
all 635
imp 636 74
imp 633 637
+ 221 5
+ 639 1
= 640 18
imp 641 74
all 642
imp 643 74
imp 644 226
all 645
spec 138 157 326
spec 646 5 647
spec 638 97 648
+ 249 5
+ 650 1
= 651 623
imp 652 74
all 653
imp 654 74
= 622 650
imp 656 74
all 657
imp 658 74
v n5
+ 140 660
+ 661 1
s 660
+ 663 17
= 662 664
imp 665 74
all 666
imp 667 74
+ 664 1
= 669 5
imp 670 74
all 671
imp 672 74
= 662 5
imp 674 74
all 675
imp 676 74
imp 673 677
imp 668 678
+ 5 97
v n6
+ 221 681
+ 682 1
= 683 17
imp 684 74
all 685
imp 686 74
= 683 5
imp 688 74
all 689
imp 690 74
imp 93 691
imp 687 692
all 693
+ 157 97
spec 110 695 326
spec 694 222 696
spec 679 680 697
= 695 222
= 621 1
imp 700 677
spec 95 695 326
spec 701 222 702
+ 51 548
= 1 650
= 650 1
+ 51 97
+ 707 1
+ 51 112
+ 709 5
= 710 1
+ 51 98
+ 112 5
+ 51 713
= 714 215
+ 1 112
= 113 716
spec 15 97 326
spec 717 1 718
refl 712
law 720
subst 715 98 548 719 721
+ 709 1
+ 51 113
= 723 724
+ 374 1
= 726 377
all 727
spec 23 51 326
spec 728 97 729
spec 725 1 730
subst 711 712 704 722 731
= 650 13
= 249 1
+ 97 51
spec 717 51 718
+ 112 51
= 1 737
= 737 1
+ 97 0
s 740
+ 112 0
s 742
= 743 157
add0 97
law 745
refl 741
law 747
subst 744 740 97 746 748
addS 97 0
law 750
subst 739 741 221 749 751
refl 735
law 753
subst 738 735 221 752 754
subst 734 735 707 736 755
refl 222
law 757
subst 733 221 707 756 758
subst 706 708 704 732 759
subst 705 222 704 760 758
+ 215 97
spec 728 1 729
spec 727 97 763
= 621 716
refl 695
law 766
subst 765 157 215 463 767
subst 700 762 704 764 768
subst 700 704 222 761 769
mp 699 703 770
mp 659 698 771
= 119 623
imp 773 74
all 774
imp 775 74
= 651 118
imp 777 74
all 778
imp 779 74
+ 660 97
= 669 781
imp 782 74
all 783
imp 784 74
+ 781 1
= 786 5
imp 787 74
all 788
imp 789 74
imp 790 673
imp 785 791
s 681
+ 793 97
+ 794 1
= 795 17
imp 796 74
all 797
imp 798 74
= 795 5
imp 800 74
all 801
imp 802 74
imp 93 803
imp 799 804
all 805
spec 110 222 326
spec 806 120 807
spec 792 680 808
= 131 118
imp 810 74
all 811
imp 812 74
= 651 120
imp 814 74
all 815
imp 816 74
= 669 118
imp 818 74
all 819
imp 820 74
= 119 5
imp 822 74
all 823
imp 824 74
imp 825 673
imp 821 826
spec 806 25 807
spec 827 120 828
+ 663 1
= 830 112
imp 831 74
all 832
imp 833 74
= 669 713
imp 835 74
all 836
imp 837 74
imp 93 838
imp 834 839
+ 793 1
= 841 660
imp 842 74
all 843
imp 844 74
+ 793 17
+ 846 1
+ 660 5
= 847 848
imp 849 74
all 850
imp 851 74
imp 93 852
imp 845 853
all 854
v n7
s 856
+ 857 1
= 858 97
imp 859 74
all 860
imp 861 74
+ 857 17
+ 863 1
= 864 120
imp 865 74
all 866
imp 867 74
imp 93 868
imp 862 869
all 870
all 871
spec 129 221 326
spec 872 17 873
spec 855 1 874
spec 840 1 875
mp 254 876 326
spec 77 1 326
mp 77 877 878
mp 817 829 879
+ 245 1
s 118
= 881 882
imp 883 74
all 884
imp 885 74
+ 882 1
= 887 6
imp 888 74
all 889
imp 890 74
imp 891 825
spec 197 25 326
spec 892 120 893
+ 660 1
= 895 882
imp 896 74
all 897
imp 898 74
= 881 660
imp 900 74
all 901
imp 902 74
= 887 681
imp 904 74
all 905
imp 906 74
+ 681 1
= 908 5
imp 909 74
all 910
imp 911 74
= 887 5
imp 913 74
all 914
imp 915 74
imp 912 916
imp 907 917
s 781
+ 919 1
= 920 17
imp 921 74
all 922
imp 923 74
= 920 5
imp 925 74
all 926
imp 927 74
imp 93 928
imp 924 929
all 930
spec 110 247 326
spec 931 112 932
spec 918 245 933
= 245 1
imp 935 916
spec 95 247 326
spec 936 112 937
mp 248 938 326
mp 903 934 939
= 112 245
= 660 1
imp 942 912
spec 95 112 326
spec 943 245 944
= 1 882
refl 245
law 947
subst 946 245 112 326 948
mp 941 945 949
mp 899 940 950
mp 886 894 951
mp 813 880 952
mp 780 809 953
= 120 680
= 118 1
imp 956 790
spec 95 120 326
spec 957 680 958
spec 717 5 718
mp 955 959 960
mp 776 954 961
mp 655 772 962
mp 627 649 963
intro 964
intro 965
intro 966
gen 967
gen 968
gen 969
gen 970
gen 971
mp 262 620 972
intro 973
+ 157 5
= 975 17
spec 238 5 326
+ 6 17
= 978 1
+ 215 5
spec 727 5 763
= 978 42
refl 975
law 983
subst 982 157 215 463 984
subst 979 980 366 981 985
subst 979 366 9 422 986
subst 979 9 17 326 987
mp 976 977 988
intro 989
intro 990
gen 991
gen 992
gen 993
mp 244 974 994
intro 995
= 250 5
imp 997 74
all 998
imp 999 74
imp 106 1000
imp 254 1001
= 830 17
imp 1003 74
all 1004
imp 1005 74
= 830 5
imp 1007 74
all 1008
imp 1009 74
imp 93 1010
imp 1006 1011
all 1012
spec 110 140 326
spec 1013 5 1014
spec 1002 1 1015
mp 226 1016 326
= 25 140
imp 1018 74
all 1019
imp 1020 74
= 98 221
imp 1022 74
all 1023
imp 1024 74
imp 230 106
imp 1025 1026
= 113 17
imp 1028 74
all 1029
imp 1030 74
= 113 5
imp 1032 74
all 1033
imp 1034 74
imp 93 1035
imp 1031 1036
all 1037
spec 110 5 326
spec 1038 6 1039
spec 1027 1 1040
spec 87 5 326
mp 1021 1041 1042
mp 176 1043 326
mp 93 1017 1044
intro 1045
intro 1046
gen 1047
gen 1048
gen 1049
mp 235 996 1050
intro 1051
= 17 1
imp 1053 74
imp 1054 230
imp 106 1055
spec 179 5 326
spec 1056 1 1057
mp 93 1058 326
mp 172 1059 326
intro 1060
intro 1061
gen 1062
gen 1063
mp 180 1052 1064
intro 1065
= 222 6
imp 1067 74
all 1068
imp 1069 74
imp 1070 106
spec 197 5 326
spec 1071 1 1072
mp 145 1073 326
intro 1074
gen 1075
gen 1076
mp 198 1066 1077
intro 1078
imp 106 1070
spec 147 5 326
spec 1080 1 1081
mp 93 1082 326
intro 1083
gen 1084
gen 1085
mp 148 1079 1086
intro 1087
imp 82 219
spec 147 0 326
spec 1089 1 1090
spec 82 1 326
mp 82 1091 1092
gen 1093
mp 220 1088 1094
intro 1095
s 140
+ 1097 1
= 1098 6
imp 1099 74
all 1100
imp 1101 74
imp 1102 176
spec 197 157 326
spec 1103 5 1104
mp 208 1105 326
intro 1106
gen 1107
gen 1108
mp 214 1096 1109
intro 1110
imp 176 1102
spec 147 157 326
spec 1112 5 1113
mp 188 1114 326
intro 1115
gen 1116
gen 1117
mp 211 1111 1118
intro 1119
spec 194 1 326
spec 193 5 1121
mp 199 1122 326
intro 1123
gen 1124
gen 1125
mp 202 1120 1126
intro 1127
= 8 97
imp 1129 74
all 1130
imp 1131 74
imp 1132 1053
imp 106 1133
spec 183 5 326
spec 1134 1 1135
mp 93 1136 326
mp 168 1137 326
intro 1138
intro 1139
gen 1140
gen 1141
mp 184 1128 1142
intro 1143
+ 384 1
= 1145 382
imp 1146 74
all 1147
imp 1148 74
+ 713 1
= 1150 18
imp 1151 74
all 1152
imp 1153 74
imp 1154 1031
all 1155
spec 138 5 326
spec 1156 1 1157
spec 136 51 1158
= 141 382
imp 1160 74
all 1161
imp 1162 74
= 1145 140
imp 1164 74
all 1165
imp 1166 74
+ 735 1
= 1168 221
imp 1169 74
all 1170
imp 1171 74
= 1168 5
imp 1173 74
all 1174
imp 1175 74
imp 230 1176
imp 1172 1177
+ 737 1
= 1179 17
imp 1180 74
all 1181
imp 1182 74
= 1179 5
imp 1184 74
all 1185
imp 1186 74
imp 93 1187
imp 1183 1188
all 1189
spec 110 382 326
spec 1190 6 1191
spec 1178 443 1192
= 382 6
= 384 1
imp 1195 1176
spec 95 382 326
spec 1196 6 1197
= 1 140
= 140 1
= 1 384
+ 17 0
s 1202
= 1203 157
add0 5
law 1205
refl 450
law 1207
subst 1204 449 5 1206 1208
addS 5 0
law 1210
subst 1195 450 6 1209 1211
refl 382
law 1213
subst 1201 382 6 1212 1214
subst 1200 382 374 387 1215
refl 6
law 1217
subst 1199 6 374 1216 1218
subst 1195 374 6 1219 387
mp 1194 1198 1220
mp 1167 1193 1221
= 7 382
imp 1223 74
all 1224
imp 1225 74
= 222 140
imp 1227 74
all 1228
imp 1229 74
imp 1230 231
= 250 17
imp 1232 74
all 1233
imp 1234 74
imp 93 1000
imp 1235 1236
all 1237
spec 110 6 326
spec 1238 157 1239
spec 1231 443 1240
mp 145 1241 326
= 157 443
imp 442 176
spec 95 157 326
spec 1244 443 1245
subst 446 443 215 445 461
subst 442 215 443 1247 463
mp 1243 1246 1248
mp 1226 1242 1249
mp 1163 1222 1250
mp 1149 1159 1251
intro 1252
gen 1253
gen 1254
mp 198 1144 1255
intro 1256
imp 168 74
spec 190 1 326
spec 189 5 1259
mp 1258 1260 326
mp 176 326 1261
intro 1262
dne 1263
intro 1264
gen 1265
gen 1266
mp 195 1257 1267
intro 1268
= 1 5
imp 1270 74
spec 179 1 326
spec 178 5 1272
imp 106 74
imp 1274 1132
spec 170 5 326
spec 1275 1 1276
mp 164 1277 326
mp 168 1273 1278
imp 1053 106
spec 95 5 326
spec 1280 1 1281
refl 1
law 1283
subst 1270 1 5 326 1284
mp 89 1282 1285
mp 93 326 1286
intro 1287
mp 1271 1279 1288
intro 1289
gen 1290
gen 1291
mp 191 1269 1292
intro 1293
= 141 17
imp 1295 74
all 1296
imp 1297 74
spec 153 5 326
imp 93 230
imp 226 1300
spec 1238 1 1239
spec 1301 5 1302
mp 176 1303 1060
mp 168 1304 326
mp 1298 1299 1305
intro 1306
dne 1307
intro 1308
intro 1309
gen 1310
gen 1311
mp 184 1294 1312
intro 1313
spec 162 1 326
mp 156 1315 326
spec 252 1 326
= 1 97
= 1 118
refl 120
law 1320
subst 1319 120 17 326 1321
refl 17
law 1323
subst 1318 17 120 1322 1324
= 650 113
= 1 17
refl 5
law 1328
subst 1327 5 157 326 1329
+ 97 157
+ 112 6
= 1 1332
= 1332 1
+ 97 215
+ 112 374
= 1336 1
+ 112 215
= 1338 724
+ 660 8
+ 5 895
= 1340 1341
all 1342
spec 34 97 326
spec 1343 51 1344
spec 1339 1 1345
subst 1337 712 704 722 1346
= 1332 113
refl 1331
law 1349
subst 1348 157 215 463 1350
subst 1334 1335 704 1347 1351
subst 1333 1331 704 1352 1350
subst 706 704 1331 1353 760
subst 1326 157 5 1330 1354
subst 706 120 17 1325 1355
mp 223 1317 1356
intro 1357
mp 254 326 1358
intro 1359
gen 1360
mp 160 1316 1361
intro 1362
dne 1363
mp 226 326 1364
intro 1365
= 97 1
= 97 98
subst 1270 1 0 326 1284
= 1 740
add0 17
law 1371
refl 1202
law 1373
subst 1370 1202 17 1372 1374
subst 1368 0 1 1369 1375
subst 1367 25 5 326 1376
mp 37 326 1377
intro 1378
dne 1379
mp 226 326 1380
intro 1381
mp 156 1366 1382
intro 1383
dne 1384
mp 226 326 1385
intro 1386
gen 1387
mp 92 326 1388
intro 1389
dne 1390
intro 1391
intro 1392
gen 1393
gen 1394
mp 180 1314 1395
intro 1396
= 8 140
imp 1398 74
all 1399
imp 1400 74
imp 192 1401
all 1402
imp 170 1403
all 1404
imp 82 74
= 8 0
imp 1407 74
all 1408
imp 1409 74
imp 1406 1410
all 1411
ind 170
mp 82 326 1092
intro 1414
dne 1415
intro 1416
gen 1417
mp 1412 1413 1418
= 25 221
imp 1420 74
all 1421
imp 1422 74
= 8 249
imp 1424 74
all 1425
imp 1426 74
spec 147 1 326
spec 146 17 1428
imp 1035 74
= 8 112
imp 1431 74
all 1432
imp 1433 74
imp 1430 1434
spec 1435 1 326
= 250 6
imp 1437 74
all 1438
imp 1439 74
imp 1035 1440
spec 147 17 326
spec 1441 1 1442
mp 106 1443 326
subst 1000 157 5 1330 1444
mp 226 326 1445
intro 1446
mp 1274 1436 1447
mp 1132 1429 1448
subst 1427 157 5 1330 1449
mp 1423 326 1450
intro 1451
gen 1452
mp 160 1316 1453
intro 1454
dne 1455
mp 1401 326 1456
intro 1457
= 8 221
imp 1459 74
all 1460
imp 1461 74
spec 82 6 326
subst 1462 0 1 1369 1463
mp 1401 326 1464
intro 1465
mp 156 1458 1466
intro 1467
dne 1468
intro 1469
gen 1470
intro 1471
gen 1472
mp 1405 1419 1473
mp 171 1397 1474
intro 1475
= 157 0
imp 1477 74
= 6 157
imp 1479 74
all 1480
imp 1481 74
imp 1478 1482
imp 162 1483
all 1484
= 0 0
imp 1486 74
= 0 157
imp 1488 74
all 1489
imp 1490 74
imp 1487 1491
ind 162
refl 0
law 1494
mp 1486 326 1495
intro 1496
dne 1497
intro 1498
mp 1492 1493 1499
= 157 157
spec 1480 1 326
refl 157
law 1503
mp 1501 1502 1504
intro 1505
intro 1506
intro 1507
gen 1508
mp 1485 1500 1509
mp 163 1476 1510
intro 1511
nz 1
law 1513
= 263 449
+ 1 6
= 1516 272
= 6 0
imp 1517 1518
+ 1 140
= 1520 13
= 140 5
imp 1521 1522
all 1523
spec 46 157 326
spec 1524 0 1525
spec 1519 5 1526
= 628 1
= 1 1202
refl 449
law 1530
subst 1529 449 5 1206 1531
subst 1528 5 449 1532 326
= 1 628
+ 51 17
+ 1535 5
= 1536 1
+ 1535 1
= 1538 431
spec 728 5 729
spec 1539 1 1540
subst 1537 377 366 429 1541
= 628 13
refl 7
law 1544
subst 1543 6 374 1216 1545
subst 1528 726 366 1542 1546
subst 1534 7 366 1547 1545
subst 365 366 7 1548 467
subst 365 7 449 1533 1549
mp 1515 1527 1550
mp 1477 1514 1551
mp 74 326 1552
intro 1553
gen 1554
mp 151 326 1555
intro 1556
dne 1557
intro 1558
gen 1559
mp 154 1512 1560
intro 1561
spec 1228 1 326
= 639 157
= 1 120
refl 25
law 1566
subst 1565 25 5 326 1567
subst 1327 5 25 1568 1329
= 639 1
+ 51 42
= 1 245
+ 42 51
+ 680 51
= 1574 1
+ 1 1535
spec 378 17 380
+ 1 384
+ 5 735
= 1579 8
spec 549 51 550
refl 1578
law 1582
subst 1580 384 1535 1581 1583
+ 680 1
= 1585 434
spec 22 17 393
spec 1586 51 1587
subst 1575 1578 1576 1584 1588
subst 1575 1576 1571 1577 1589
s 42
= 1 1574
+ 42 0
s 1593
+ 680 0
s 1595
= 1596 157
add0 42
law 1598
refl 1594
law 1600
subst 1597 1593 42 1599 1601
addS 42 0
law 1603
subst 1575 1594 1591 1602 1604
refl 1573
law 1606
subst 1592 1573 1591 1605 1607
= 245 157
refl 247
law 1610
subst 1609 25 42 577 1611
subst 935 1591 1573 1608 1612
subst 935 1573 1571 1590 1613
subst 1572 247 1571 1614 1611
+ 707 5
= 1616 1
+ 51 120
= 1618 215
refl 431
law 1620
subst 1619 25 42 577 1621
= 708 712
spec 728 17 729
spec 1623 1 1624
subst 1617 431 1571 1622 1625
= 639 13
= 221 1
= 1 735
= 735 1
= 741 157
refl 1203
law 1632
subst 1631 1202 17 1372 1633
addS 17 0
law 1635
subst 1630 1203 140 1634 1636
refl 384
law 1638
subst 1629 384 140 1637 1639
subst 1628 384 1535 1581 1640
refl 141
law 1642
subst 1627 140 1535 1641 1643
subst 1570 1538 1571 1626 1644
subst 1570 1571 247 1615 1645
subst 1564 25 5 1569 1646
mp 142 1563 1647
intro 1648
mp 1230 326 1649
intro 1650
gen 1651
mp 92 326 1652
intro 1653
dne 1654
intro 1655
gen 1656
gen 1657
mp 148 1562 1658
intro 1659
spec 115 1 326
+ 98 5
= 1662 18
= 1150 98
= 713 97
imp 1664 1665
+ 660 17
+ 1667 1
= 1668 8
= 1667 5
imp 1669 1670
all 1671
spec 40 98 326
spec 1672 17 1673
spec 1666 5 1674
+ 713 17
= 1676 1
+ 1 680
+ 118 5
= 1 1679
= 1679 1
+ 623 5
= 1682 1
+ 5 548
spec 32 97 573
+ 17 713
= 1686 25
refl 434
law 1688
subst 1687 98 548 719 1689
+ 623 1
+ 17 113
= 1691 1692
spec 585 97 586
spec 1693 1 1694
subst 1683 434 1684 1690 1695
subst 1683 1684 1678 1685 1696
= 1679 13
refl 131
law 1699
subst 1698 120 680 960 1700
subst 1681 1585 1678 1697 1701
subst 1680 131 1678 1702 1700
+ 548 5
+ 5 112
+ 1705 17
= 1706 1
+ 1 120
+ 5 118
= 1709 8
refl 1708
law 1711
subst 1710 120 680 960 1712
+ 1705 1
= 1714 556
spec 22 97 393
spec 1715 5 1716
subst 1707 1708 1678 1713 1717
= 1676 42
refl 1662
law 1720
subst 1719 98 548 719 1721
subst 1677 1704 1678 1718 1722
subst 1677 1678 131 1703 1723
subst 1677 131 18 326 1724
mp 1663 1675 1725
mp 99 1661 1726
intro 1727
mp 117 326 1728
intro 1729
gen 1730
mp 134 326 1731
intro 1732
dne 1733
intro 1734
gen 1735
gen 1736
gen 1737
mp 139 1660 1738
intro 1739
= 786 118
imp 1741 74
all 1742
imp 1743 74
+ 681 112
+ 1745 1
= 1746 781
imp 1747 74
all 1748
imp 1749 74
+ 781 8
= 1751 118
spec 1748 8 326
+ 1745 18
= 1754 548
= 1 660
+ 681 17
= 1 1757
refl 848
law 1759
subst 1758 848 112 326 1760
refl 112
law 1762
subst 1756 112 848 1761 1763
+ 1757 1
= 1754 1765
= 1 713
refl 98
law 1768
subst 1767 98 17 326 1769
subst 1318 17 98 1770 1324
= 1754 1
+ 97 660
+ 5 1773
+ 1 1774
+ 848 98
+ 1757 713
= 1 1777
= 1777 1
+ 5 660
+ 1780 548
+ 17 681
+ 1782 1705
= 1783 1
+ 1 1773
+ 5 1785
spec 32 1773 573
+ 660 548
+ 5 1788
+ 681 1705
+ 17 1790
= 1791 25
= 1790 1
+ 1 781
+ 5 1745
= 1795 8
+ 1 681
= 908 1797
spec 15 660 326
spec 1798 97 1799
refl 1794
law 1801
subst 1796 781 1773 1800 1802
+ 681 8
+ 5 908
= 1804 1805
+ 856 8
+ 856 1
+ 5 1808
= 1807 1809
all 1810
spec 34 660 326
spec 1811 1 1812
spec 1806 97 1813
subst 1793 1794 1785 1803 1814
refl 1789
law 1816
subst 1792 1788 1785 1815 1817
+ 1782 1
+ 17 908
= 1819 1820
spec 585 660 586
spec 1821 548 1822
subst 1784 1789 1786 1818 1823
subst 1784 1786 1775 1787 1824
+ 1780 98
+ 1782 713
= 1827 1819
refl 1826
law 1829
subst 1828 98 548 719 1830
+ 1 713
= 1777 1832
spec 1798 5 1799
refl 1776
law 1835
subst 1833 848 1780 1834 1836
subst 1779 1826 1781 1831 1837
subst 1779 1781 1775 1825 1838
subst 1778 1776 1775 1839 1836
+ 1773 13
+ 112 681
+ 1842 371
= 1843 1
+ 1 1780
+ 97 1845
+ 5 1782
+ 112 1847
= 1848 1
+ 97 1780
+ 1 1850
+ 112 1782
+ 5 1852
= 1853 8
+ 112 25
= 1855 1692
spec 1343 5 1344
spec 1856 660 1857
refl 1851
law 1859
subst 1854 1850 1774 1858 1860
spec 1343 1 1344
spec 557 1780 1862
subst 1849 1851 1775 1861 1863
+ 660 13
+ 97 1865
+ 681 371
+ 112 1867
= 1868 113
= 1867 1
+ 1 848
+ 5 1757
= 1872 8
refl 1871
law 1874
subst 1873 848 1780 1834 1875
spec 1806 5 1813
subst 1870 1871 1845 1876 1877
refl 1866
law 1879
subst 1869 1865 1845 1878 1880
+ 1842 1
+ 112 908
= 1882 1883
+ 848 1
= 1885 1340
all 1886
spec 23 97 326
spec 1887 660 1888
spec 1884 13 1889
subst 1844 1866 1846 1881 1890
subst 1844 1846 1775 1864 1891
+ 1773 8
+ 1842 18
= 1894 1882
refl 1893
law 1896
subst 1895 8 13 360 1897
= 1754 545
refl 1751
law 1900
subst 1899 781 1773 1800 1901
subst 1772 1893 1841 1898 1902
subst 1772 1841 1775 1892 1903
subst 1772 1775 1776 1840 1904
subst 1766 98 17 1771 1905
subst 1755 848 112 1764 1906
mp 1752 1753 1907
intro 1908
mp 1750 326 1909
intro 1910
gen 1911
mp 101 326 1912
intro 1913
dne 1914
mp 1744 326 1915
intro 1916
gen 1917
mp 116 326 1918
intro 1919
dne 1920
intro 1921
intro 1922
gen 1923
gen 1924
gen 1925
gen 1926
mp 130 1740 1927
intro 1928
= 895 97
imp 1930 74
all 1931
imp 1932 74
= 555 17
spec 1931 8 326
+ 660 18
= 1936 1
= 1936 13
= 1 112
= 1 1667
refl 713
law 1941
subst 1940 713 97 326 1942
refl 97
law 1944
subst 1939 97 713 1943 1945
+ 1 1705
+ 1667 5
= 1 1948
= 1948 1
+ 17 660
+ 1951 5
= 1952 1
+ 5 716
spec 32 112 573
+ 17 848
= 1956 25
+ 1 660
= 895 1958
spec 15 112 326
spec 1959 1 1960
refl 556
law 1962
subst 1957 113 716 1961 1963
+ 1951 1
+ 17 895
= 1965 1966
spec 585 112 586
spec 1967 1 1968
subst 1953 556 1954 1964 1969
subst 1953 1954 1947 1955 1970
= 1948 13
spec 1959 5 1960
refl 1150
law 1974
subst 1972 713 1705 1973 1975
subst 1950 1714 1947 1971 1976
subst 1949 1150 1947 1977 1975
+ 112 13
+ 660 371
= 1980 1
+ 5 1667
= 1982 8
refl 1832
law 1984
subst 1983 713 1705 1973 1985
all 1806
spec 34 112 326
spec 1987 1 1988
spec 1342 5 1989
subst 1981 1832 1947 1986 1990
= 1936 895
refl 555
law 1993
subst 1992 8 13 360 1994
subst 1937 1979 1947 1991 1995
subst 1937 1947 1150 1978 1996
subst 1938 713 97 1946 1997
subst 1937 98 17 1771 1998
mp 1934 1935 1999
intro 2000
mp 1933 326 2001
intro 2002
gen 2003
mp 101 326 2004
intro 2005
dne 2006
mp 1031 326 2007
intro 2008
gen 2009
mp 101 326 2010
intro 2011
dne 2012
intro 2013
intro 2014
gen 2015
gen 2016
gen 2017
mp 111 1929 2018
intro 2019
= 449 1
spec 91 0 326
= 1202 1
subst 2023 5 1 326 1206
mp 2021 2022 2024
intro 2025
intro 2026
gen 2027
gen 2028
mp 96 2020 2029
intro 2030
= 443 157
spec 85 51 326
= 1 6
subst 2034 157 215 463 1504
subst 447 215 157 2035 445
mp 2032 2033 2036
intro 2037
gen 2038
mp 88 2031 2039
intro 2040
spec 80 1 326
spec 3 1 326
mp 3 2042 2043
intro 2044
gen 2045
mp 83 2041 2046
intro 2047
spec 75 0 326
mp 273 2049 453
intro 2050
gen 2051
mp 78 2048 2052
intro 2053
* 17 263
* 17 157
+ 66 2056
= 2055 2057
imp 69 2058
all 2059
* 5 272
* 5 0
+ 56 2062
= 2061 2063
ind 69
* 17 449
= 2066 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2070 2071
* 17 0
= 1 2073
mul0 5
law 2075
refl 2062
law 2077
subst 2074 2062 0 2076 2078
refl 2069
law 2080
subst 2072 0 2062 2079 2081
= 1 2070
add0 56
law 2084
subst 2083 2069 56 2085 2081
subst 2068 2069 2063 2082 2086
= 2066 67
refl 2061
law 2089
subst 2088 272 1 453 2090
subst 2067 56 2063 2087 2091
mp 2064 2065 2092
* 97 364
= 2094 1
* 17 9
* 97 367
= 2097 1
+ 65 17
* 97 18
+ 2100 97
= 2101 1
+ 68 17
* 97 17
+ 2104 513
+ 2105 97
= 2106 1
+ 67 17
+ 66 2108
+ 513 97
+ 2104 2110
+ 2104 1
= 2111 2112
* 97 6
= 1 2114
mulS 17 1
law 2116
refl 2056
law 2118
subst 2115 2056 2108 2117 2119
refl 2109
law 2121
subst 2113 2108 2056 2120 2122
+ 2105 1
+ 513 1
+ 2104 2125
= 2124 2126
* 112 97
+ 2128 5
+ 2129 1
+ 2128 8
= 2130 2131
all 2132
spec 23 66 326
spec 2133 67 2134
spec 2127 17 2135
subst 2107 2109 2057 2123 2136
= 2101 548
refl 2099
law 2139
subst 2138 65 68 326 2140
subst 2102 2103 2057 2137 2141
mulS 17 8
law 2143
subst 2098 2099 2057 2142 2144
= 2094 514
addS 5 1
law 2147
refl 2055
law 2149
subst 2146 263 9 2148 2150
subst 2095 2096 2057 2145 2151
intro 2152
gen 2153
mp 2060 2093 2154
gen 2155
gen 2156
mp 72 2054 2157
intro 2158
* 157 5
= 267 2160
imp 62 2161
all 2162
= 275 48
ind 62
= 2062 1
* 0 5
= 1 2167
spec 49 1 326
refl 48
law 2170
subst 2168 48 0 2169 2171
subst 2166 0 48 2172 604
mp 2164 2165 2173
= 475 1
* 6 17
= 1 2176
spec 59 1 326
spec 58 5 2178
refl 2160
law 2180
subst 2177 2160 474 2179 2181
subst 477 56 61 326 483
subst 2175 474 2160 2182 2183
mulS 5 1
law 2185
subst 473 268 2160 2184 2186
intro 2187
gen 2188
mp 2163 2174 2189
gen 2190
mp 64 2159 2191
intro 2192
* 6 157
+ 267 157
= 2194 2195
imp 58 2196
all 2197
* 157 0
+ 275 0
= 2199 2200
ind 58
* 6 0
= 2203 1
= 0 1
+ 2062 0
= 1 2206
add0 275
law 2208
refl 2200
law 2210
subst 2207 2200 275 2209 2211
= 1 2062
refl 275
law 2214
subst 2213 275 0 604 2215
subst 2205 275 2200 2212 2216
mul0 157
law 2218
subst 2204 0 2200 2217 2219
mp 2201 2202 2220
* 140 6
= 2222 1
+ 55 6
* 140 5
+ 2225 140
= 2226 1
+ 57 6
+ 66 5
+ 2229 140
= 2230 1
+ 57 5
s 2232
+ 2229 17
s 2234
= 2235 1
+ 268 1
s 2237
+ 475 5
s 2239
= 2240 1
+ 268 157
+ 475 6
= 2243 1516
= 1 472
subst 2245 267 268 2186 525
refl 2242
law 2247
subst 2244 268 267 2246 2248
= 1 2243
addS 268 1
law 2251
subst 2250 2242 2238 2252 2248
subst 2241 2242 2195 2249 2253
= 2235 157
+ 2229 1
+ 2071 5
= 2256 2257
+ 2104 5
+ 2259 1
+ 2112 5
= 2260 2261
all 2262
spec 29 56 326
spec 2263 1 2264
spec 2258 5 2265
refl 2233
law 2267
subst 2255 2232 2237 2266 2268
subst 2236 2238 2195 2254 2269
addS 57 5
law 2271
subst 2231 2233 2195 2270 2272
= 2226 1520
refl 2224
law 2275
subst 2274 55 57 326 2276
subst 2227 2228 2195 2273 2277
mulS 6 1
law 2279
subst 2223 2224 2195 2278 2280
intro 2281
gen 2282
mp 2198 2221 2283
gen 2284
mp 60 2193 2285
intro 2286
= 491 1
+ 275 1
+ 2062 5
= 2290 1
= 2290 13
refl 2289
law 2293
subst 2292 275 0 604 2294
subst 2291 2 1 2043 2295
mulS 1 0
law 2297
subst 2288 2289 1 2296 2298
gen 2299
mp 54 2287 2300
intro 2301
* 0 157
= 2303 0
imp 49 2304
all 2305
* 0 0
= 2307 0
ind 49
mul0 0
law 2310
mp 2308 2309 2311
* 0 6
= 2313 1
+ 48 0
+ 2167 0
= 2316 1
add0 48
law 2318
subst 2317 48 0 326 2319
mulS 0 1
law 2321
subst 2314 2315 0 2320 2322
intro 2323
gen 2324
mp 2306 2312 2325
mp 50 2302 2326
intro 2327
= 98 25
= 97 17
imp 2329 2330
= 113 8
= 112 5
imp 2332 2333
all 2334
spec 40 17 326
spec 2335 5 2336
spec 2331 1 2337
= 120 1
= 680 1
spec 14 5 444
subst 2340 13 8 2341 326
subst 2339 42 8 2342 577
mp 36 2338 2343
intro 2344
gen 2345
gen 2346
gen 2347
mp 47 2328 2348
intro 2349
+ 17 157
= 2351 263
imp 2352 37
imp 38 2353
all 2354
= 449 272
imp 2356 89
ind 38
subst 2023 272 1 453 326
subst 1053 449 1 2359 1532
intro 2360
mp 2357 2358 2361
= 247 9
inj 25 8
law 2364
+ 97 6
= 2366 1
subst 2367 263 9 2148 326
= 1 2366
addS 17 1
law 2370
refl 2351
law 2372
subst 2369 2351 247 2371 2373
subst 935 2351 9 2368 2374
mp 2363 2365 2375
mp 36 326 2376
intro 2377
intro 2378
gen 2379
mp 2355 2362 2380
gen 2381
gen 2382
mp 41 2350 2383
intro 2384
subst 537 391 31 588 594
= 1 536
+ 535 1
+ 97 25
= 2388 2389
= 1150 555
all 2391
spec 23 17 326
spec 2392 5 2393
spec 2390 1 2394
subst 2387 19 20 2395 593
subst 541 19 31 2386 2396
gen 2397
gen 2398
gen 2399
mp 35 2385 2400
intro 2401
+ 120 17
= 1 2403
spec 2392 1 2393
spec 584 5 2405
refl 26
law 2407
subst 2404 26 542 2406 2408
subst 541 542 26 2409 566
subst 537 20 26 2410 2395
gen 2411
gen 2412
gen 2413
mp 30 2402 2414
intro 2415
+ 18 157
+ 17 263
= 2417 2418
imp 21 2419
all 2420
+ 8 0
+ 5 272
= 2422 2423
ind 21
+ 18 0
= 2426 1
= 18 25
= 1 449
refl 272
law 2430
subst 2429 272 1 453 2431
refl 8
law 2433
subst 2428 1 272 2432 2434
add0 8
law 2436
subst 2427 8 2423 2435 2437
mp 2424 2425 2438
+ 535 6
= 2440 1
s 19
s 536
= 2443 1
s 20
s 539
= 2446 1
+ 17 9
+ 97 367
= 2449 98
= 1 364
subst 2451 263 9 2148 465
refl 2448
law 2453
subst 2450 9 263 2452 2454
= 1 2449
addS 17 8
law 2457
subst 2456 2448 2445 2458 2454
subst 2447 2448 2418 2455 2459
= 2443 157
refl 2442
law 2462
subst 2461 19 20 326 2463
subst 2444 2445 2418 2460 2464
addS 18 1
law 2466
subst 2441 2442 2418 2465 2467
intro 2468
gen 2469
mp 2421 2439 2470
gen 2471
gen 2472
mp 24 2416 2473
intro 2474
= 263 975
imp 14 2476
all 2477
= 272 2
ind 14
+ 0 5
= 1 2481
refl 2
law 2483
subst 2482 2 1 2043 2484
subst 2021 1 2 2485 453
mp 2479 2480 2486
= 1 978
spec 11 1 326
spec 10 5 2489
subst 2488 975 398 2490 984
subst 416 8 13 326 418
subst 369 398 975 2491 2492
subst 365 9 975 2493 2148
intro 2494
gen 2495
mp 2478 2487 2496
gen 2497
mp 16 2475 2498
intro 2499
+ 6 157
s 263
= 2501 2502
imp 10 2503
all 2504
+ 157 0
= 2506 448
ind 10
+ 6 0
= 2509 1
subst 1479 1 272 2432 1504
add0 157
law 2512
subst 2510 157 448 2511 2513
mp 2507 2508 2514
+ 140 6
= 2516 1
s 7
s 628
= 2519 1
s 9
s 367
= 2522 157
refl 2521
law 2524
subst 2523 9 263 2452 2525
= 2519 157
refl 2518
law 2528
subst 2527 7 9 326 2529
subst 2520 2521 2502 2526 2530
addS 6 1
law 2532
subst 2517 2518 2502 2531 2533
intro 2534
gen 2535
mp 2505 2515 2536
gen 2537
mp 12 2500 2538
intro 2539
+ 0 157
= 2541 157
imp 3 2542
all 2543
+ 0 0
= 2545 0
ind 3
add0 0
law 2548
mp 2546 2547 2549
+ 0 6
= 2551 1
s 2
s 2481
= 2554 157
refl 2553
law 2556
subst 2555 2 1 326 2557
addS 0 1
law 2559
subst 2552 2553 157 2558 2560
intro 2561
gen 2562
mp 2544 2550 2563
mp 4 2540 2564"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 17 result1 bodyOk))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) ∧ ((∀ n0 : Nat, ((n0 + 0) = n0)) ∧ (∀ n0 : Nat, ((n0 * 0) = 0))))))))) :=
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
