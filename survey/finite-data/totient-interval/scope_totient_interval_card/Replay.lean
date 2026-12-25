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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n8
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 8
all 132
imp 133 8
all 134
all 135
v n7
= 48 137
imp 138 8
all 139
imp 140 8
imp 141 59
all 142
imp 143 79
imp 143 8
imp 145 93
imp 146 8
imp 144 147
imp 148 8
imp 47 149
imp 28 150
all 151
all 152
imp 153 120
imp 154 8
imp 155 8
imp 21 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 161 8
all 162
imp 163 8
imp 164 8
all 165
imp 166 8
all 167
v n9
= 48 169
imp 170 8
all 171
imp 172 8
imp 173 59
all 174
imp 175 79
imp 175 8
imp 177 93
imp 178 8
imp 176 179
imp 180 8
imp 47 181
imp 28 182
all 183
all 184
imp 185 120
imp 186 8
imp 187 8
imp 21 188
imp 189 8
imp 190 8
all 191
imp 192 8
imp 193 8
all 194
imp 195 8
+ 49 24
= 23 197
imp 198 8
all 199
imp 200 8
imp 201 182
all 202
all 203
v n5
+ 205 31
s 206
+ 207 2
+ 24 38
s 209
* 210 4
s 211
= 208 212
imp 213 8
all 214
imp 215 8
* 2 212
+ 217 206
= 12 218
imp 219 8
all 220
imp 221 8
imp 222 8
imp 216 223
imp 224 8
imp 225 8
imp 204 226
imp 227 8
imp 228 8
imp 21 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 196 237
all 238
all 239
imp 164 240
all 241
all 242
= 23 49
imp 244 8
all 245
imp 246 8
imp 247 182
all 248
all 249
+ 104 2
s 24
* 252 4
s 253
= 251 254
imp 255 8
all 256
imp 257 8
* 2 254
+ 259 38
= 12 260
imp 261 8
all 262
imp 263 8
imp 264 8
imp 258 265
imp 266 8
imp 267 8
imp 250 268
imp 269 8
imp 270 8
imp 21 271
imp 272 8
imp 273 8
all 274
imp 275 8
imp 276 8
all 277
imp 278 8
= 23 137
imp 280 8
all 281
imp 282 8
imp 283 182
all 284
all 285
s 205
* 287 4
s 288
= 103 289
imp 290 8
all 291
imp 292 8
* 2 289
+ 294 31
= 12 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 293 300
imp 301 8
imp 302 8
imp 286 303
imp 304 8
imp 305 8
imp 21 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
* 169 205
+ 49 315
= 23 316
imp 317 8
all 318
imp 319 8
v n10
= 48 321
imp 322 8
all 323
imp 324 8
imp 325 59
all 326
imp 327 79
imp 327 8
imp 329 93
imp 330 8
imp 328 331
imp 332 8
imp 47 333
imp 320 334
all 335
all 336
* 205 31
+ 38 338
s 339
+ 340 2
* 137 31
+ 24 342
s 343
* 344 4
s 345
= 341 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 339
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 337 360
imp 361 8
imp 362 8
imp 21 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
all 371
imp 314 372
imp 279 373
all 374
all 375
all 376
all 377
= 3 137
imp 379 8
all 380
imp 381 8
= 24 0
= 31 0
imp 383 384
= 30 49
imp 386 8
all 387
imp 388 8
* 137 38
+ 390 2
= 391 205
imp 392 8
imp 389 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 382 398
imp 399 8
imp 385 400
imp 401 8
v n11
= 23 403
imp 404 8
all 405
imp 406 8
v n12
= 48 408
imp 409 8
all 410
imp 411 8
imp 412 59
all 413
imp 414 79
imp 414 8
imp 416 93
imp 417 8
imp 415 418
imp 419 8
imp 47 420
imp 407 421
all 422
all 423
+ 287 2
s 169
* 426 4
s 427
= 425 428
imp 429 8
all 430
imp 431 8
* 2 428
+ 433 205
= 12 434
imp 435 8
all 436
imp 437 8
imp 438 8
imp 432 439
imp 440 8
imp 441 8
imp 424 442
imp 443 8
imp 444 8
imp 21 445
imp 446 8
imp 447 8
all 448
imp 449 8
imp 450 8
all 451
imp 452 8
= 23 321
imp 454 8
all 455
imp 456 8
imp 457 421
all 458
all 459
s 49
* 461 4
s 462
= 251 463
imp 464 8
all 465
imp 466 8
* 2 463
+ 468 38
= 12 469
imp 470 8
all 471
imp 472 8
imp 473 8
imp 467 474
imp 475 8
imp 476 8
imp 460 477
imp 478 8
imp 479 8
imp 21 480
imp 481 8
imp 482 8
all 483
imp 484 8
imp 485 8
all 486
imp 487 8
+ 321 169
= 23 489
imp 490 8
all 491
imp 492 8
imp 493 421
all 494
all 495
+ 49 137
s 497
* 498 4
s 499
= 103 500
imp 501 8
all 502
imp 503 8
* 2 500
+ 505 31
= 12 506
imp 507 8
all 508
imp 509 8
imp 510 8
imp 504 511
imp 512 8
imp 513 8
imp 496 514
imp 515 8
imp 516 8
imp 21 517
imp 518 8
imp 519 8
all 520
imp 521 8
imp 522 8
all 523
imp 524 8
+ 4 2
* 31 104
+ 12 527
= 526 528
imp 529 8
all 530
imp 531 8
imp 525 532
imp 488 533
imp 453 534
imp 402 535
imp 382 536
all 537
all 538
all 539
all 540
all 541
all 542
all 543
imp 544 8
imp 378 545
imp 546 8
imp 547 8
imp 243 548
imp 549 8
imp 550 8
imp 168 551
imp 552 8
imp 553 8
imp 136 554
imp 555 8"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
* 51 5
s 222
= 221 223
imp 224 89
all 225
imp 226 89
* 1 223
+ 228 0
= 17 229
imp 230 89
all 231
imp 232 89
imp 233 89
imp 227 234
imp 235 89
= 174 0
imp 237 89
all 238
imp 239 89
* 173 117
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 5
= 132 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
v n6
= 59 256
imp 257 89
all 258
imp 259 89
= 59 117
imp 261 89
all 262
imp 263 89
= 1 51
imp 264 265
imp 260 266
all 267
s 6
+ 269 1
s 173
* 271 117
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 6
= 132 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 268 286
imp 268 89
= 7 273
imp 289 89
all 290
imp 291 89
+ 278 5
= 132 293
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
imp 288 300
imp 301 89
imp 287 302
imp 303 89
imp 255 304
imp 240 305
all 306
all 307
imp 236 89
imp 308 309
imp 310 89
imp 311 89
imp 236 312
imp 313 89
imp 314 89
all 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
= 221 6
imp 322 89
all 323
imp 324 89
all 325
= 221 17
imp 327 89
all 328
imp 329 89
= 221 5
imp 331 89
all 332
imp 333 89
= 221 69
imp 335 89
all 336
imp 337 89
imp 334 338
imp 330 339
all 340
all 341
* 117 1
= 343 17
imp 344 89
all 345
imp 346 89
= 343 69
imp 348 89
all 349
imp 350 89
imp 347 351
all 352
all 353
all 354
imp 178 113
all 356
all 357
= 25 69
imp 359 89
all 360
imp 361 89
imp 334 362
all 363
all 364
= 8 117
imp 366 89
all 367
imp 368 89
= 59 17
imp 370 89
all 371
imp 372 89
imp 369 373
imp 334 374
all 375
imp 126 89
imp 376 377
imp 378 89
imp 379 89
imp 334 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
s 117
= 7 388
imp 389 89
all 390
imp 391 89
* 388 1
+ 393 5
= 394 17
imp 395 89
all 396
imp 397 89
imp 398 89
imp 392 399
imp 400 89
imp 401 89
all 402
imp 403 89
all 404
all 405
* 242 1
+ 407 5
= 408 132
imp 409 89
all 410
imp 411 89
imp 412 89
imp 246 413
imp 414 89
imp 415 255
all 416
all 417
all 418
all 419
imp 255 89
all 421
imp 422 89
all 423
all 424
all 425
imp 334 202
all 427
* 5 5
* 5 429
s 430
= 58 431
imp 432 89
all 433
imp 434 89
imp 334 435
all 436
* 117 17
* 438 59
* 153 70
= 439 440
all 441
all 442
all 443
all 444
= 221 132
imp 446 89
all 447
imp 448 89
= 8 132
imp 450 89
all 451
imp 452 89
v n5
= 59 454
imp 455 89
all 456
imp 457 89
imp 453 458
imp 334 459
all 460
= 25 117
imp 462 89
all 463
imp 464 89
= 7 17
imp 466 89
all 467
imp 468 89
* 173 454
s 470
* 471 5
* 388 454
s 473
* 474 1
s 475
= 472 476
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
imp 469 483
imp 465 484
imp 461 485
imp 449 486
all 487
all 488
all 489
all 490
s 70
* 5 492
+ 493 1
* 17 494
s 495
s 69
* 497 492
= 496 498
all 499
all 500
all 501
imp 209 264
imp 334 503
all 504
= 7 117
imp 506 89
all 507
imp 508 89
* 6 132
s 510
* 511 1
* 388 132
s 513
* 514 17
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 509 520
all 521
imp 522 89
all 523
imp 524 89
imp 505 525
imp 330 526
all 527
all 528
s 393
+ 438 5
* 530 531
+ 17 532
* 1 531
+ 534 17
* 535 388
+ 536 5
= 533 537
all 538
all 539
all 540
all 541
= 174 514
imp 543 89
all 544
imp 545 89
* 1 514
+ 547 17
= 454 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 514 1
= 556 5
imp 557 89
all 558
imp 559 89
+ 454 5
= 561 548
imp 562 89
all 563
imp 564 89
imp 565 89
imp 546 566
imp 567 89
imp 560 568
imp 555 569
all 570
all 571
all 572
all 573
all 574
= 221 117
imp 576 89
all 577
imp 578 89
= 59 132
imp 580 89
all 581
imp 582 89
imp 369 583
imp 334 584
all 585
= 5 548
imp 587 89
all 588
imp 589 89
imp 590 89
imp 546 591
imp 592 89
= 174 454
imp 594 89
all 595
imp 596 89
* 173 256
s 598
= 7 599
imp 600 89
all 601
imp 602 89
v n7
* 1 599
+ 605 5
= 604 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 603 611
imp 612 89
= 117 606
imp 614 89
all 615
imp 616 89
imp 617 89
imp 603 618
imp 619 89
imp 613 620
imp 597 621
all 622
all 623
imp 624 89
imp 593 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 369 630
imp 586 631
imp 579 632
all 633
all 634
all 635
all 636
imp 255 453
all 638
all 639
all 640
all 641
imp 205 469
all 643
all 644
s 132
+ 646 1
s 454
= 647 648
imp 649 89
all 650
imp 651 89
* 646 5
+ 653 117
= 654 454
* 646 1
+ 656 17
= 657 454
imp 658 209
imp 655 659
imp 652 660
all 661
all 662
all 663
all 664
all 665
all 666
= 174 388
imp 668 89
all 669
imp 670 89
+ 393 17
= 672 132
imp 673 89
all 674
imp 675 89
imp 676 89
imp 671 677
imp 678 89
= 394 132
imp 680 89
all 681
imp 682 89
imp 683 89
imp 392 684
imp 685 89
imp 686 109
imp 679 687
all 688
all 689
all 690
all 691
imp 255 415
all 693
all 694
all 695
all 696
= 7 514
imp 698 89
all 699
imp 700 89
+ 547 5
= 454 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
imp 709 109
imp 555 710
all 711
all 712
all 713
all 714
all 715
= 133 5
imp 717 89
all 718
imp 719 89
* 173 132
s 721
= 7 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 5
= 117 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
imp 613 735
imp 597 736
all 737
all 738
imp 739 89
all 740
imp 741 89
imp 720 742
imp 376 743
imp 334 744
all 745
all 746
all 747
all 748
+ 388 1
s 653
= 750 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 117
= 17 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
= 174 256
imp 765 89
all 766
imp 767 89
* 173 604
s 769
= 7 770
imp 771 89
all 772
imp 773 89
v n8
* 1 770
+ 776 5
= 775 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 774 782
imp 783 89
imp 784 255
imp 768 785
all 786
all 787
imp 788 89
imp 764 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 794 89
all 795
imp 796 89
all 797
all 798
all 799
all 800
* 173 775
s 802
= 7 803
imp 804 89
all 805
imp 806 89
v n9
* 1 803
+ 809 5
= 808 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 807 815
imp 816 89
imp 817 613
imp 597 818
all 819
all 820
= 174 117
imp 822 89
all 823
imp 824 89
= 454 728
imp 826 89
all 827
imp 828 89
imp 829 89
imp 726 830
imp 831 89
imp 832 613
imp 825 833
imp 821 834
all 835
all 836
all 837
all 838
all 839
all 840
all 841
= 59 775
imp 843 89
all 844
imp 845 89
imp 846 266
all 847
imp 848 286
imp 848 89
imp 850 300
imp 851 89
imp 849 852
imp 853 89
imp 255 854
imp 768 855
all 856
all 857
imp 764 89
imp 858 859
imp 860 89
imp 861 89
imp 236 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 583 266
all 871
imp 872 89
s 256
= 174 874
imp 875 89
all 876
imp 877 89
imp 878 855
all 879
all 880
s 646
* 882 5
s 883
= 750 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 117
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 236 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 873 909
imp 870 910
all 911
all 912
all 913
s 388
+ 915 1
= 916 884
imp 917 89
all 918
imp 919 89
+ 889 388
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 881 929
imp 930 89
imp 931 89
imp 236 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 872 940
imp 870 941
all 942
all 943
all 944
imp 870 89
all 946
imp 947 89
all 948
all 949
= 59 604
imp 951 89
all 952
imp 953 89
imp 954 266
all 955
imp 956 286
imp 956 89
imp 958 300
imp 959 89
imp 957 960
imp 961 89
imp 255 962
imp 768 963
all 964
all 965
imp 966 859
imp 967 89
imp 968 89
imp 236 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
all 980
imp 240 963
all 982
all 983
= 750 223
imp 985 89
all 986
imp 987 89
+ 228 117
= 17 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 988 994
imp 995 89
imp 996 89
imp 984 997
imp 998 89
imp 999 89
imp 236 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 196
all 1009
all 1010
= 174 604
imp 1012 89
all 1013
imp 1014 89
= 59 808
imp 1016 89
all 1017
imp 1018 89
imp 1019 266
all 1020
imp 1021 286
imp 1021 89
imp 1023 300
imp 1024 89
imp 1022 1025
imp 1026 89
imp 255 1027
imp 1015 1028
all 1029
all 1030
* 648 5
s 1032
= 750 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 117
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
imp 1046 89
imp 1031 1047
imp 1048 89
imp 1049 89
imp 236 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 583 265
imp 458 1059
all 1060
imp 1061 199
imp 1061 89
imp 1063 109
imp 1064 89
imp 1062 1065
imp 1066 89
imp 1067 89
imp 1058 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 909 1073
all 1074
all 1075
all 1076
= 647 1033
imp 1078 89
all 1079
imp 1080 89
+ 1038 132
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1081 1087
imp 1088 89
imp 1089 89
imp 1031 1090
imp 1091 89
imp 1092 89
imp 236 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1058 109
imp 1101 1102
all 1103
all 1104
all 1105
all 1106
s 604
= 174 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 1028
all 1113
all 1114
s 648
* 1116 5
s 1117
= 750 1118
imp 1119 89
all 1120
imp 1121 89
* 1 1118
+ 1123 117
= 17 1124
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1131 89
imp 1115 1132
imp 1133 89
imp 1134 89
imp 236 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
= 1 6
imp 1061 1144
= 1 5
imp 1063 1146
imp 1147 89
imp 1145 1148
imp 1149 89
imp 1143 1150
imp 1101 1151
all 1152
all 1153
all 1154
all 1155
= 343 5
imp 1157 89
all 1158
imp 1159 89
= 343 18
imp 1161 89
all 1162
imp 1163 89
imp 1160 1164
imp 347 1165
all 1166
all 1167
all 1168
= 8 0
imp 1170 89
all 1171
imp 1172 89
imp 1173 196
all 1174
imp 1164 1160
imp 347 1176
all 1177
all 1178
all 1179
+ 117 17
= 59 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 265
imp 264 1186
all 1187
imp 373 265
imp 264 1189
all 1190
imp 1188 1191
imp 1191 1188
imp 1193 89
imp 1192 1194
imp 1195 89
all 1196
all 1197
imp 768 1028
all 1199
all 1200
imp 1201 859
imp 1202 89
imp 1203 89
imp 236 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
+ 775 256
= 174 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 1028
all 1218
all 1219
+ 454 117
s 1221
+ 1222 1
+ 256 132
s 1224
* 1225 5
s 1226
= 1223 1227
imp 1228 89
all 1229
imp 1230 89
* 1 1227
+ 1232 1221
= 17 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1240 89
imp 1220 1241
imp 1242 89
imp 1243 89
imp 236 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1212 1252
all 1253
all 1254
imp 977 1255
all 1256
all 1257
= 174 775
imp 1259 89
all 1260
imp 1261 89
imp 1262 1028
all 1263
all 1264
* 874 5
s 1266
= 647 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 132
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1280 89
imp 1265 1281
imp 1282 89
imp 1283 89
imp 236 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
* 808 454
+ 775 1293
= 174 1294
imp 1295 89
all 1296
imp 1297 89
v n10
= 59 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 266
all 1304
imp 1305 286
imp 1305 89
imp 1307 300
imp 1308 89
imp 1306 1309
imp 1310 89
imp 255 1311
imp 1298 1312
all 1313
all 1314
* 454 117
+ 132 1316
s 1317
+ 1318 1
* 604 117
+ 256 1320
s 1321
* 1322 5
s 1323
= 1319 1324
imp 1325 89
all 1326
imp 1327 89
* 1 1324
+ 1329 1317
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1328 1335
imp 1336 89
imp 1337 89
imp 1315 1338
imp 1339 89
imp 1340 89
imp 236 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
all 1349
imp 1058 1350
imp 1292 1351
all 1352
all 1353
all 1354
all 1355
imp 1217 1312
all 1357
all 1358
= 750 1227
imp 1360 89
all 1361
imp 1362 89
+ 1232 117
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 1359 1372
imp 1373 89
imp 1374 89
imp 236 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
= 8 1181
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 126 1388
imp 1389 89
imp 1383 1390
all 1391
all 1392
imp 870 1393
all 1394
all 1395
all 1396
imp 1262 1312
all 1398
all 1399
imp 1400 1281
imp 1401 89
imp 1402 89
imp 236 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1015 1312
all 1412
all 1413
imp 1414 1047
imp 1415 89
imp 1416 89
imp 236 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 113
imp 1411 1426
imp 137 1427
all 1428
all 1429
all 1430
all 1431
all 1432
= 647 117
imp 1434 89
all 1435
imp 1436 89
s 138
+ 1438 1
= 1439 140
imp 1440 89
all 1441
imp 1442 89
imp 113 1443
imp 1437 1444
all 1445
all 1446
all 1447
all 1448
= 5 0
imp 1450 196
+ 69 1
= 1452 117
imp 1453 89
imp 509 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 330 1459
imp 1460 89
imp 1451 1461
imp 1462 89
* 17 6
= 750 1464
imp 1465 89
all 1466
imp 1467 89
imp 1463 1468
imp 330 1469
all 1470
all 1471
all 1472
= 221 604
imp 1474 89
all 1475
imp 1476 89
= 256 0
= 117 0
imp 1478 1479
= 7 775
imp 1481 89
all 1482
imp 1483 89
* 604 132
+ 1485 1
= 1486 454
imp 1487 89
imp 1484 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1477 1493
imp 1494 89
imp 1480 1495
imp 1496 89
v n11
= 174 1498
imp 1499 89
all 1500
imp 1501 89
v n12
= 59 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 266
all 1508
imp 1509 286
imp 1509 89
imp 1511 300
imp 1512 89
imp 1510 1513
imp 1514 89
imp 255 1515
imp 1502 1516
all 1517
all 1518
+ 648 1
s 808
* 1521 5
s 1522
= 1520 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 454
= 17 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
imp 1519 1537
imp 1538 89
imp 1539 89
imp 236 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
= 174 1299
imp 1549 89
all 1550
imp 1551 89
imp 1552 1516
all 1553
all 1554
s 775
* 1556 5
s 1557
= 647 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 132
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
imp 1571 89
imp 1555 1572
imp 1573 89
imp 1574 89
imp 236 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
+ 1299 808
= 174 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 1516
all 1589
all 1590
+ 775 604
s 1592
* 1593 5
s 1594
= 750 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 117
= 17 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1608 89
imp 1591 1609
imp 1610 89
imp 1611 89
imp 236 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
* 117 646
+ 17 1621
= 8 1622
imp 1623 89
all 1624
imp 1625 89
imp 1620 1626
imp 1583 1627
imp 1548 1628
imp 1497 1629
imp 1477 1630
all 1631
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
imp 1638 89
imp 1356 1639
imp 1640 89
imp 1641 89
imp 1258 1642
imp 1643 89
imp 1644 89
imp 981 1645
imp 1646 89
hyp
mp 950 1648 1648
mp 981 1648 1648
mp 1258 1648 1648
mp 1356 1648 1648
mp 1638 1652 1648
intro 1653
mp 1641 1651 1654
intro 1655
mp 1644 1650 1656
intro 1657
mp 1647 1649 1658
intro 1659
intro 1660
* 1498 1556
+ 1299 1662
= 174 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 1516
all 1668
all 1669
* 454 874
+ 132 1671
s 1672
+ 1673 1
* 808 874
+ 775 1675
s 1676
* 1677 5
s 1678
= 1674 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 1672
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1670 1693
imp 1694 89
imp 1695 89
imp 236 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 256 454
+ 1705 1
* 604 646
+ 256 1707
= 1706 1708
imp 1709 89
all 1710
imp 1711 89
+ 604 256
+ 1713 1
* 775 648
+ 604 1715
= 1714 1716
imp 1717 89
all 1718
imp 1719 89
+ 1498 1299
= 174 1721
imp 1722 89
all 1723
imp 1724 89
v n13
= 59 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 266
all 1731
imp 1732 286
imp 1732 89
imp 1734 300
imp 1735 89
imp 1733 1736
imp 1737 89
imp 255 1738
imp 1725 1739
all 1740
all 1741
+ 808 775
s 1743
* 1744 5
s 1745
= 647 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 132
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1742 1760
imp 1761 89
imp 1762 89
imp 236 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 1503 1521
+ 1498 1772
= 174 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 1739
all 1778
all 1779
* 1299 1108
+ 808 1781
s 1782
* 1783 5
s 1784
= 750 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 117
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1798 89
imp 1780 1799
imp 1800 89
imp 1801 89
imp 236 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 113
imp 1771 1811
imp 1720 1812
* 17 388
+ 5 1814
+ 1592 1
= 1816 1676
imp 1817 89
all 1818
imp 1819 89
+ 1503 1498
= 174 1821
imp 1822 89
all 1823
imp 1824 89
v n14
= 59 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 266
all 1831
imp 1832 286
imp 1832 89
imp 1834 300
imp 1835 89
imp 1833 1836
imp 1837 89
imp 255 1838
imp 1825 1839
all 1840
all 1841
s 1584
* 1843 5
s 1844
= 647 1845
imp 1846 89
all 1847
imp 1848 89
* 1 1845
+ 1850 132
= 17 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1849 1856
imp 1857 89
imp 1858 89
imp 1842 1859
imp 1860 89
imp 1861 89
imp 236 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
s 1299
* 1726 1871
+ 1503 1872
= 174 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 1839
all 1878
all 1879
s 1663
* 1881 5
s 1882
= 750 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 117
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 89
imp 1880 1897
imp 1898 89
imp 1899 89
imp 236 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 113
imp 1870 1909
imp 1820 1910
all 1911
+ 1743 1
= 1913 117
imp 1914 89
all 1915
imp 1916 89
+ 1726 1503
= 174 1918
imp 1919 89
all 1920
imp 1921 89
v n15
= 59 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 266
all 1928
imp 1929 286
imp 1929 89
imp 1931 300
imp 1932 89
imp 1930 1933
imp 1934 89
imp 255 1935
imp 1922 1936
all 1937
all 1938
s 1721
* 1940 5
s 1941
= 647 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 132
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
imp 1955 89
imp 1939 1956
imp 1957 89
imp 1958 89
imp 236 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1015 1936
all 1968
all 1969
imp 1970 1047
imp 1971 89
imp 1972 89
imp 236 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 113
imp 1967 1982
imp 1917 1983
all 1984
all 1985
* 256 388
+ 454 1987
v n16
= 59 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 266
all 1994
imp 1995 286
imp 1995 89
imp 1997 300
imp 1998 89
imp 1996 1999
imp 2000 89
imp 255 2001
imp 1262 2002
all 2003
all 2004
imp 2005 1281
imp 2006 89
imp 2007 89
imp 236 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 1015 2002
all 2017
all 2018
imp 2019 1047
imp 2020 89
imp 2021 89
imp 236 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 113
imp 2016 2031
imp 137 2032
all 2033
all 2034
all 2035
+ 454 132
spec 1432 256 1648
spec 2036 2037 2038
spec 1986 1988 2039
spec 1912 1 2040
spec 1813 1815 2041
+ 454 1
= 2043 1707
imp 2044 89
all 2045
imp 2046 89
+ 256 1
= 2048 256
imp 2049 89
all 2050
imp 2051 89
+ 604 1
= 2053 604
imp 2054 89
all 2055
imp 2056 89
= 2048 5
imp 2058 89
all 2059
imp 2060 89
+ 604 5
= 1714 2062
imp 2063 89
all 2064
imp 2065 89
imp 2061 2066
imp 2057 2067
+ 775 1
= 2069 775
imp 2070 89
all 2071
imp 2072 89
+ 775 17
+ 2074 1
+ 775 5
= 2075 2076
imp 2077 89
all 2078
imp 2079 89
imp 113 2080
imp 2073 2081
all 2082
+ 808 1
= 2084 117
imp 2085 89
all 2086
imp 2087 89
+ 808 17
+ 2089 1
= 2090 140
imp 2091 89
all 2092
imp 2093 89
imp 113 2094
imp 2088 2095
all 2096
all 2097
spec 149 454 1648
spec 2098 454 2099
spec 2083 132 2100
spec 2068 1987 2101
spec 97 454 1648
mp 2052 2102 2103
= 1520 1707
imp 2105 89
all 2106
imp 2107 89
= 2043 648
imp 2109 89
all 2110
imp 2111 89
= 2048 874
imp 2113 89
all 2114
imp 2115 89
+ 874 1
= 2117 5
imp 2118 89
all 2119
imp 2120 89
imp 2121 2061
imp 2116 2122
= 2053 17
imp 2124 89
all 2125
imp 2126 89
= 2053 5
imp 2128 89
all 2129
imp 2130 89
imp 113 2131
imp 2127 2132
all 2133
spec 130 132 1648
spec 2134 646 2135
spec 2123 1987 2136
spec 107 132 1648
mp 2112 2137 2138
= 221 775
imp 2140 89
all 2141
imp 2142 89
= 604 0
imp 2144 196
= 7 808
imp 2146 89
all 2147
imp 2148 89
* 775 5
+ 2150 1
= 2151 256
imp 2152 89
imp 2149 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2143 2158
imp 2159 89
imp 2145 2160
imp 2161 89
* 775 6
= 2117 2163
imp 2164 89
all 2165
imp 2166 89
imp 2162 2167
imp 2143 2168
= 1452 604
imp 2170 89
imp 509 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 330 2176
imp 2177 89
imp 1451 2178
imp 2179 89
+ 1108 1
= 2181 1464
imp 2182 89
all 2183
imp 2184 89
imp 2180 2185
imp 330 2186
all 2187
spec 1472 132 1648
spec 2188 256 2189
spec 2169 117 2190
mp 1477 2191 1648
mp 1497 2192 1648
mp 2108 2139 2193
mp 2047 2104 2194
mp 1712 2042 2195
mp 1620 2196 1648
* 1503 454
+ 1498 2198
= 174 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 1739
all 2204
all 2205
* 256 117
+ 454 2207
s 2208
+ 2209 1
* 1299 117
+ 808 2211
s 2212
* 2213 5
s 2214
= 2210 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 2208
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2206 2229
imp 2230 89
imp 2231 89
imp 236 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
= 174 1503
imp 2241 89
all 2242
imp 2243 89
imp 2244 1739
all 2245
all 2246
* 1871 5
s 2248
= 2117 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 256
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 89
imp 2247 2263
imp 2264 89
imp 2265 89
imp 236 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 1502 1739
all 2275
all 2276
= 750 1523
imp 2278 89
all 2279
imp 2280 89
+ 1528 117
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 89
imp 2277 2290
imp 2291 89
imp 2292 89
imp 236 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
* 1726 454
+ 1503 2302
= 174 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 1839
all 2308
all 2309
+ 132 1320
s 2311
+ 2312 1
* 1498 117
+ 1299 2314
s 2315
* 2316 5
s 2317
= 2313 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 2311
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2310 2332
imp 2333 89
imp 2334 89
imp 236 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
all 2343
imp 2301 2344
imp 2274 2345
= 174 1726
imp 2347 89
all 2348
imp 2349 89
imp 2350 1839
all 2351
all 2352
s 1498
* 2354 5
s 2355
= 647 2356
imp 2357 89
all 2358
imp 2359 89
* 1 2356
+ 2361 132
= 17 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2360 2367
imp 2368 89
imp 2369 89
imp 2353 2370
imp 2371 89
imp 2372 89
imp 236 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2244 1839
all 2382
all 2383
= 750 2249
imp 2385 89
all 2386
imp 2387 89
+ 2254 117
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2388 2394
imp 2395 89
imp 2396 89
imp 2384 2397
imp 2398 89
imp 2399 89
imp 236 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
* 1826 454
+ 1726 2409
= 174 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 1936
all 2415
all 2416
* 1503 117
+ 1498 2418
s 2419
* 2420 5
s 2421
= 1319 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 1317
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2417 2436
imp 2437 89
imp 2438 89
imp 236 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
all 2447
imp 2408 2448
imp 2381 2449
all 2450
= 174 1826
imp 2452 89
all 2453
imp 2454 89
imp 2455 1936
all 2456
all 2457
s 1503
* 2459 5
s 2460
= 647 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 132
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 89
imp 2458 2475
imp 2476 89
imp 2477 89
imp 236 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
* 1923 454
+ 775 2487
= 174 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 2002
all 2493
all 2494
* 1726 117
+ 256 2496
s 2497
* 2498 5
s 2499
= 1319 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 1317
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2495 2514
imp 2515 89
imp 2516 89
imp 236 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
all 2525
imp 1981 2526
imp 2486 2527
all 2528
all 2529
spec 1355 256 1648
spec 2530 454 2531
spec 2451 17 2532
spec 2346 5 2533
mp 1548 2534 1648
mp 1583 2535 1648
spec 2240 388 2536
mp 1704 2197 2537
intro 2538
intro 2539
intro 2540
intro 2541
intro 2542
gen 2543
gen 2544
gen 2545
gen 2546
gen 2547
gen 2548
gen 2549
mp 1638 1661 2550
intro 2551
mp 1460 1648 1648
intro 2553
intro 2554
mp 1462 1648 2555
intro 2556
dne 2557
mp 330 2558 1648
* 117 173
= 647 2560
imp 2561 89
all 2562
imp 2563 89
+ 5 438
s 2565
+ 2566 1
= 2567 2560
imp 2568 89
all 2569
imp 2570 89
= 647 2566
imp 2572 89
all 2573
imp 2574 89
* 132 117
+ 17 2576
s 2577
= 1520 2578
imp 2579 89
all 2580
imp 2581 89
+ 2578 1
= 2583 5
imp 2584 89
all 2585
imp 2586 89
= 1520 5
imp 2588 89
all 2589
imp 2590 89
imp 2587 2591
imp 2582 2592
= 2117 17
imp 2594 89
all 2595
imp 2596 89
imp 113 2121
imp 2597 2598
all 2599
+ 1 69
s 2601
spec 130 388 1648
spec 2600 2602 2603
spec 2593 1464 2604
= 388 2602
= 646 1
imp 2607 2591
spec 115 388 1648
spec 2608 2602 2609
= 646 198
= 132 1
= 531 1
* 5 17
+ 1 2614
= 1 2565
= 2565 8
* 1 117
= 343 2618
spec 66 17 1648
spec 2619 5 2620
refl 2601
law 2622
subst 2617 69 2614 2621 2623
subst 2616 2601 2615 2624 2623
+ 2614 1
* 17 117
+ 2627 1
+ 1 2627
= 2628 2629
spec 15 2614 1648
spec 2630 1 2631
= 531 13
refl 1452
law 2634
subst 2633 69 2614 2621 2635
subst 2613 2626 2615 2632 2636
subst 2613 2615 2601 2625 2637
= 1 531
subst 2639 1452 117 1648 2635
subst 2612 1452 2601 2638 2640
refl 388
law 2642
subst 2611 117 2601 2641 2643
mp 2606 2610 2644
mp 2575 2605 2645
+ 117 438
+ 2647 1
= 2648 2560
imp 2649 89
all 2650
imp 2651 89
= 2567 2647
imp 2653 89
all 2654
imp 2655 89
+ 132 2576
= 2583 2657
imp 2658 89
all 2659
imp 2660 89
+ 2657 1
= 2662 5
imp 2663 89
all 2664
imp 2665 89
imp 2666 2587
imp 2661 2667
* 454 132
+ 117 2669
s 2670
+ 2671 1
= 2672 17
imp 2673 89
all 2674
imp 2675 89
= 2672 5
imp 2677 89
all 2678
imp 2679 89
imp 113 2680
imp 2676 2681
all 2682
+ 17 69
spec 130 2602 1648
spec 2683 2684 2685
spec 2668 1464 2686
+ 438 1
= 2688 438
imp 2689 89
all 2690
imp 2691 89
= 174 132
imp 2693 89
all 2694
imp 2695 89
+ 2576 1
= 2697 5
imp 2698 89
all 2699
imp 2700 89
+ 132 5
= 2583 2702
imp 2703 89
all 2704
imp 2705 89
imp 2701 2706
imp 2696 2707
= 750 454
imp 2709 89
all 2710
imp 2711 89
s 1181
+ 2713 1
= 2714 561
imp 2715 89
all 2716
imp 2717 89
imp 113 2718
imp 2712 2719
all 2720
spec 1448 1 1648
spec 1447 17 2722
spec 2721 69 2723
spec 2708 69 2724
mp 509 2725 1648
spec 97 69 1648
mp 2692 2726 2727
mp 2656 2687 2728
= 2684 1464
= 2647 1
imp 2731 2666
spec 115 2684 1648
spec 2732 1464 2733
+ 2614 17
= 1 2560
= 2560 1
+ 51 5
* 17 2738
+ 51 17
* 117 2740
= 2741 1
+ 17 2614
+ 1 117
= 118 2744
spec 15 17 1648
spec 2745 2614 2746
* 17 51
+ 2748 69
* 117 51
+ 2750 438
= 2751 1
= 2647 118
refl 2684
law 2754
subst 2753 69 2614 2621 2755
+ 1 438
= 2751 2757
spec 53 17 1648
refl 2749
law 2760
subst 2758 2748 17 2759 2761
subst 2752 2684 2743 2756 2762
* 117 221
+ 2750 343
= 2764 2765
* 132 8
* 132 5
* 132 1
+ 2768 2769
= 2767 2770
all 2771
spec 74 17 1648
spec 2772 51 2773
spec 2766 5 2774
subst 2742 2749 2743 2763 2775
subst 2742 2743 2735 2747 2776
= 2560 343
= 173 1
+ 5 51
= 25 42
spec 15 5 1648
spec 2781 51 2782
+ 17 51
= 1 2784
= 2784 1
+ 5 0
s 2787
+ 17 0
s 2789
= 2790 198
add0 5
law 2792
refl 2788
law 2794
subst 2791 2787 5 2793 2795
addS 5 0
law 2797
subst 2786 2788 6 2796 2798
refl 2780
law 2800
subst 2785 2780 6 2799 2801
subst 2779 2780 2738 2783 2802
refl 1464
law 2804
subst 2778 6 2738 2803 2805
subst 2737 2739 2735 2777 2806
subst 2736 1464 2735 2807 2805
subst 2731 2743 2735 2747 2756
subst 2731 2735 1464 2808 2809
mp 2730 2734 2810
mp 2652 2729 2811
mp 2571 2646 2812
intro 2813
mp 1453 1648 1648
intro 2815
intro 2816
mp 1455 1648 2817
intro 2818
dne 2819
mp 1453 2814 2820
intro 2821
mp 509 1648 1648
intro 2823
intro 2824
mp 1455 1648 2825
intro 2826
dne 2827
mp 509 2822 2828
intro 2829
mp 1456 2830 1648
mp 2564 1648 2831
intro 2832
gen 2833
mp 1458 2559 2834
intro 2835
dne 2836
intro 2837
intro 2838
gen 2839
gen 2840
gen 2841
mp 1473 2552 2842
intro 2843
+ 646 17
+ 2845 1
= 2846 140
imp 2847 89
all 2848
imp 2849 89
= 1439 2845
imp 2851 89
all 2852
imp 2853 89
+ 648 117
= 1223 2855
imp 2856 89
all 2857
imp 2858 89
+ 2855 1
= 2860 5
imp 2861 89
all 2862
imp 2863 89
= 1223 5
imp 2865 89
all 2866
imp 2867 89
imp 2864 2868
imp 2859 2869
+ 1225 1
= 2871 17
imp 2872 89
all 2873
imp 2874 89
= 2871 5
imp 2876 89
all 2877
imp 2878 89
imp 113 2879
imp 2875 2880
all 2881
+ 388 5
s 140
spec 130 2884 1648
spec 2882 2883 2885
spec 2870 25 2886
= 2884 2883
= 1438 1
imp 2889 2868
spec 115 2884 1648
spec 2890 2883 2891
= 1 2845
s 133
= 647 2894
spec 11 117 1648
spec 2895 5 2896
refl 2883
law 2898
subst 2893 2883 2884 2897 2899
mp 2888 2892 2900
mp 2854 2887 2901
= 1520 132
imp 2903 89
all 2904
imp 2905 89
= 2860 2702
imp 2907 89
all 2908
imp 2909 89
imp 126 2910
imp 2906 2911
= 2117 454
imp 2913 89
all 2914
imp 2915 89
+ 874 17
+ 2917 1
= 2918 561
imp 2919 89
all 2920
imp 2921 89
imp 113 2922
imp 2916 2923
all 2924
= 2181 117
imp 2926 89
all 2927
imp 2928 89
+ 1108 17
+ 2930 1
= 2931 140
imp 2932 89
all 2933
imp 2934 89
imp 113 2935
imp 2929 2936
all 2937
all 2938
spec 149 388 1648
spec 2939 17 2940
spec 2925 5 2941
spec 2912 1 2942
mp 1437 2943 1648
mp 113 2944 1648
mp 2850 2902 2945
intro 2946
intro 2947
gen 2948
gen 2949
gen 2950
gen 2951
mp 1449 2844 2952
intro 2953
= 25 140
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 122 2959
+ 808 454
= 174 2961
imp 2962 89
all 2963
imp 2964 89
= 59 1498
imp 2966 89
all 2967
imp 2968 89
imp 2969 266
all 2970
imp 2971 286
imp 2971 89
imp 2973 300
imp 2974 89
imp 2972 2975
imp 2976 89
imp 255 2977
imp 2965 2978
all 2979
all 2980
+ 604 117
s 2982
* 2983 5
s 2984
= 647 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 132
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
imp 2998 89
imp 2981 2999
imp 3000 89
imp 3001 89
imp 236 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
+ 1299 256
= 174 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 1516
all 3016
all 3017
+ 775 132
s 3019
* 3020 5
s 3021
= 750 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 117
= 17 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
imp 3035 89
imp 3018 3036
imp 3037 89
imp 3038 89
imp 236 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
= 8 138
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
imp 720 3052
imp 3053 89
imp 3047 3054
+ 1498 256
= 174 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 1739
all 3061
all 3062
+ 808 132
s 3064
* 3065 5
s 3066
= 750 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 117
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
imp 3080 89
imp 3063 3081
imp 3082 89
imp 3083 89
imp 236 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
= 2043 5
imp 3093 89
all 3094
imp 3095 89
+ 454 17
= 8 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
imp 3092 3104
all 3105
= 174 808
imp 3107 89
all 3108
imp 3109 89
imp 3110 2978
all 3111
all 3112
* 1108 5
s 3114
= 1520 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 454
= 17 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 89
imp 3113 3129
imp 3130 89
imp 3131 89
imp 236 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
= 750 1558
imp 3141 89
all 3142
imp 3143 89
+ 1563 117
= 17 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 89
imp 1555 3153
imp 3154 89
imp 3155 89
imp 236 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
+ 1503 256
= 174 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 1839
all 3170
all 3171
+ 1299 132
s 3173
* 3174 5
s 3175
= 750 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 117
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3172 3190
imp 3191 89
imp 3192 89
imp 236 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 1390
all 3202
all 3203
imp 3164 3204
imp 768 1739
all 3206
all 3207
imp 3208 859
imp 3209 89
imp 3210 89
imp 236 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 1217 1936
all 3220
all 3221
imp 3222 1372
imp 3223 89
imp 3224 89
imp 236 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 1390
all 3234
all 3235
imp 3219 3236
all 3237
spec 1396 454 1648
spec 3238 132 3239
spec 3205 17 3240
mp 3140 3241 1648
spec 3106 1 3242
spec 3055 5 3243
imp 597 1516
all 3245
all 3246
* 388 5
s 3248
= 1520 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 454
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3247 3263
imp 3264 89
imp 3265 89
imp 236 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 1 561
refl 133
law 3276
subst 3275 133 117 1648 3277
subst 3274 117 133 3278 1648
mp 3010 3244 3279
mp 122 1648 1648
intro 3281
intro 3282
mp 2960 3280 3283
intro 3284
dne 3285
mp 122 1648 3286
intro 3287
gen 3288
mp 136 1648 3289
intro 3290
dne 3291
intro 3292
intro 3293
intro 3294
gen 3295
gen 3296
gen 3297
gen 3298
gen 3299
mp 1433 2954 3300
intro 3301
+ 775 874
= 174 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 1312
all 3308
all 3309
+ 256 646
s 3311
* 3312 5
s 3313
= 750 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 117
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 3327 89
imp 3310 3328
imp 3329 89
imp 3330 89
imp 236 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
+ 117 173
= 8 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 126 3345
imp 3346 89
imp 3339 3347
all 3348
imp 1392 3349
all 3350
+ 604 0
= 174 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 1028
all 3357
all 3358
+ 454 0
s 3360
* 3361 5
s 3362
= 750 3363
imp 3364 89
all 3365
imp 3366 89
* 1 3363
+ 3368 117
= 17 3369
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 3367 3374
imp 3375 89
imp 3376 89
imp 3359 3377
imp 3378 89
imp 3379 89
imp 236 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
= 8 2789
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 113 3393
imp 3394 89
imp 3388 3395
all 3396
ind 1392
= 17 1
imp 3399 126
spec 115 5 1648
spec 3400 1 3401
= 1520 1267
imp 3403 89
all 3404
imp 3405 89
+ 1272 454
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
imp 1400 3415
imp 3416 89
imp 3417 89
imp 236 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
= 750 1267
imp 3427 89
all 3428
imp 3429 89
+ 1272 117
= 17 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3430 3436
imp 3437 89
imp 3438 89
imp 1400 3439
imp 3440 89
imp 3441 89
imp 236 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 3399
imp 3426 3451
= 647 3115
imp 3453 89
all 3454
imp 3455 89
+ 3120 132
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 3464 89
imp 3113 3465
imp 3466 89
imp 3467 89
imp 236 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
= 750 3115
imp 3477 89
all 3478
imp 3479 89
+ 3120 117
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
imp 3113 3489
imp 3490 89
imp 3491 89
imp 236 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 109
imp 3476 3501
all 3502
imp 1015 1516
all 3504
all 3505
imp 3506 1090
imp 3507 89
imp 3508 89
imp 236 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3506 1047
imp 3518 89
imp 3519 89
imp 236 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 109
imp 3517 3529
all 3530
all 3531
spec 1106 117 1648
spec 3532 17 3533
spec 3503 5 3534
spec 3452 1 3535
mp 1101 3536 1648
imp 597 1312
all 3538
all 3539
= 647 3249
imp 3541 89
all 3542
imp 3543 89
+ 3254 132
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 3540 3553
imp 3554 89
imp 3555 89
imp 236 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
add0 17
law 3565
subst 3564 2789 17 3566 1648
mp 1058 3537 3567
mp 109 3402 3568
mp 113 1648 3569
= 1 2787
spec 115 1 1648
spec 114 2787 3572
= 1 2789
refl 2787
law 3575
subst 3574 2787 5 2793 3576
= 1 17
refl 5
law 3579
subst 3578 5 1 3568 3580
subst 109 5 2787 3577 3581
mp 3571 3573 3582
mp 3392 3570 3583
intro 3584
intro 3585
gen 3586
mp 3397 3398 3587
+ 808 604
= 174 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 2978
all 3594
all 3595
+ 604 454
s 3597
* 3598 5
s 3599
= 750 3600
imp 3601 89
all 3602
imp 3603 89
* 1 3600
+ 3605 117
= 17 3606
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
imp 3604 3611
imp 3612 89
imp 3613 89
imp 3596 3614
imp 3615 89
imp 3616 89
imp 236 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 768 1516
all 3628
all 3629
imp 3630 859
imp 3631 89
imp 3632 89
imp 236 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
spec 949 132 1648
spec 3644 140 3645
= 133 17
imp 3647 89
all 3648
imp 3649 89
+ 132 388
= 25 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
+ 132 117
= 8 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 720 3664
imp 3665 89
= 59 1224
imp 3667 89
all 3668
imp 3669 89
imp 3670 265
imp 954 3671
all 3672
imp 3673 89
+ 454 646
= 8 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3096 3680
imp 3681 89
imp 3673 199
imp 3674 109
imp 3684 89
imp 3683 3685
s 3589
= 174 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 2978
all 3692
all 3693
s 3598
* 3695 5
s 3696
= 647 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 132
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
imp 3710 89
imp 3694 3711
imp 3712 89
imp 3713 89
imp 236 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
+ 1299 775
= 174 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 1516
all 3728
all 3729
s 1213
* 3731 5
s 3732
= 647 3733
imp 3734 89
all 3735
imp 3736 89
* 1 3733
+ 3738 132
= 17 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 3737 3744
imp 3745 89
imp 3746 89
imp 3730 3747
imp 3748 89
imp 3749 89
imp 236 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
s 3723
= 174 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 1516
all 3764
all 3765
s 3731
* 3767 5
s 3768
= 750 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 117
= 17 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 89
imp 3766 3783
imp 3784 89
imp 3785 89
imp 236 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
= 59 3597
imp 3795 89
all 3796
imp 3797 89
imp 3798 265
imp 846 3799
all 3800
imp 3801 1144
imp 3801 89
imp 3803 1146
imp 3804 89
imp 3802 3805
imp 3806 89
imp 3794 3807
imp 3758 3808
+ 1498 808
= 174 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 1739
all 3815
all 3816
* 3687 5
s 3818
= 647 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 132
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 3832 89
imp 3817 3833
imp 3834 89
imp 3835 89
imp 236 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
s 3810
= 174 3845
imp 3846 89
all 3847
imp 3848 89
imp 3849 1739
all 3850
all 3851
s 3687
* 3853 5
s 3854
= 750 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 117
= 17 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
imp 3868 89
imp 3852 3869
imp 3870 89
imp 3871 89
imp 236 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
= 59 1213
imp 3881 89
all 3882
imp 3883 89
imp 3884 265
imp 1019 3885
all 3886
imp 3887 1144
imp 3887 89
imp 3889 1146
imp 3890 89
imp 3888 3891
imp 3892 89
imp 3880 3893
imp 3844 3894
all 3895
imp 1015 1839
all 3897
all 3898
imp 3899 1090
imp 3900 89
imp 3901 89
imp 236 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 1112 1839
all 3911
all 3912
imp 3913 1132
imp 3914 89
imp 3915 89
imp 236 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 1303 1059
all 3925
imp 3926 1144
imp 3926 89
imp 3928 1146
imp 3929 89
imp 3927 3930
imp 3931 89
imp 3924 3932
imp 3910 3933
all 3934
all 3935
spec 1155 454 1648
spec 3936 138 3937
spec 3896 1 3938
spec 3809 5 3939
mp 3625 3940 1648
+ 132 173
+ 454 388
= 3943 1
+ 17 132
+ 51 3945
= 1 1222
= 1222 1
+ 3945 51
+ 117 454
+ 3950 51
= 3951 1
+ 51 132
+ 17 3953
+ 117 221
+ 51 118
= 3955 3956
+ 132 8
+ 5 133
= 3958 3959
all 3960
spec 34 17 1648
spec 3961 51 3962
spec 3957 132 3963
+ 132 51
+ 17 3965
+ 454 51
+ 117 3967
= 3968 118
+ 1 454
= 2043 3970
spec 15 132 1648
spec 3971 51 3972
refl 3966
law 3974
subst 3969 3965 3953 3973 3975
+ 3950 1
+ 117 2043
= 3977 3978
+ 2702 1
= 3980 3958
all 3981
spec 23 17 1648
spec 3982 132 3983
spec 3979 51 3984
subst 3952 3966 3954 3976 3985
subst 3952 3954 3946 3964 3986
s 3945
= 1 3951
+ 3945 0
s 3990
+ 3950 0
s 3992
= 3993 198
add0 3945
law 3995
refl 3991
law 3997
subst 3994 3990 3945 3996 3998
addS 3945 0
law 4000
subst 3952 3991 3988 3999 4001
refl 3949
law 4003
subst 3989 3949 3988 4002 4004
= 1222 198
spec 3971 17 3972
refl 1438
law 4008
subst 4006 138 3945 4007 4009
subst 3948 3988 3949 4005 4010
subst 3948 3949 3946 3987 4011
subst 3947 1438 3946 4012 4009
+ 132 2740
+ 51 117
+ 454 4015
= 4016 1
+ 51 138
+ 51 1221
= 4019 221
refl 4018
law 4021
subst 4020 138 3945 4007 4022
+ 454 221
+ 51 2043
= 4024 4025
+ 256 8
+ 5 2048
= 4027 4028
all 4029
spec 34 132 1648
spec 4030 51 4031
spec 4026 17 4032
subst 4017 4018 3946 4023 4033
= 3943 2043
= 388 1
spec 2745 51 2746
+ 117 51
= 1 4038
= 4038 1
+ 117 0
s 4041
= 4042 198
refl 2790
law 4044
subst 4043 2789 17 3566 4045
addS 17 0
law 4047
subst 4040 2790 173 4046 4048
refl 2784
law 4050
subst 4039 2784 173 4049 4051
subst 4036 2784 2740 4037 4052
refl 3942
law 4054
subst 4035 173 2740 4053 4055
subst 3944 4014 3946 4034 4056
subst 3944 3946 1438 4013 4057
subst 3274 3942 1438 4058 1648
mp 3722 3941 4059
mp 3684 1648 1648
intro 4061
intro 4062
mp 3686 4060 4063
intro 4064
dne 4065
mp 3674 4066 1648
subst 3578 5 1 4067 3580
= 8 3651
imp 4069 89
all 4070
imp 4071 89
mp 720 1648 1648
+ 3659 1
= 4074 3651
imp 4075 89
all 4076
imp 4077 89
= 25 2037
imp 4079 89
all 4080
imp 4081 89
+ 2037 1
= 4083 5
imp 4084 89
all 4085
imp 4086 89
imp 4087 113
imp 4082 4088
spec 130 1 1648
spec 129 1181 4090
spec 4089 3340 4091
mp 3663 4092 1648
= 118 388
imp 4094 89
all 4095
imp 4096 89
= 133 132
imp 4098 89
all 4099
imp 4100 89
= 2043 454
imp 4102 89
all 4103
imp 4104 89
= 4083 561
imp 4106 89
all 4107
imp 4108 89
imp 720 4109
imp 4105 4110
+ 256 17
+ 4112 1
+ 256 5
= 4113 4114
imp 4115 89
all 4116
imp 4117 89
imp 113 4118
imp 2052 4119
all 4120
= 2053 117
imp 4122 89
all 4123
imp 4124 89
+ 604 17
+ 4126 1
= 4127 140
imp 4128 89
all 4129
imp 4130 89
imp 113 4131
imp 4125 4132
all 4133
all 4134
spec 149 117 1648
spec 4135 117 4136
spec 4121 17 4137
spec 4111 173 4138
spec 97 117 1648
mp 4101 4139 4140
spec 107 17 1648
mp 4097 4141 4142
mp 4078 4093 4143
mp 4072 4073 4144
intro 4145
subst 3682 1 5 4068 4146
mp 3658 1648 4147
intro 4148
mp 3683 1648 1648
intro 4150
intro 4151
mp 3686 4060 4152
intro 4153
dne 4154
mp 3673 4155 1648
subst 3578 5 198 4156 3580
= 7 3651
imp 4158 89
all 4159
imp 4160 89
= 133 6
imp 4162 89
all 4163
imp 4164 89
= 2043 17
imp 4166 89
all 4167
imp 4168 89
imp 113 3096
imp 4169 4170
= 2048 17
imp 4172 89
all 4173
imp 4174 89
imp 113 2061
imp 4175 4176
all 4177
spec 130 117 1648
spec 4178 1 4179
spec 4171 198 4180
mp 720 4181 1648
spec 107 1 1648
mp 107 4182 4183
mp 4165 1648 4184
= 7 6
imp 4186 89
all 4187
imp 4188 89
= 174 173
imp 4190 89
all 4191
imp 4192 89
imp 191 191
imp 4193 4194
= 750 17
imp 4196 89
all 4197
imp 4198 89
= 750 5
imp 4200 89
all 4201
imp 4202 89
imp 113 4203
imp 4199 4204
all 4205
spec 130 198 1648
spec 4206 198 4207
spec 4195 3340 4208
= 198 198
= 6 1
imp 4211 191
spec 115 198 1648
spec 4212 198 4213
refl 198
law 4215
mp 4210 4214 4216
mp 4189 4209 4217
s 3659
+ 4219 1
= 4220 3651
imp 4221 89
all 4222
imp 4223 89
= 7 4219
imp 4225 89
all 4226
imp 4227 89
s 2037
= 174 4229
imp 4230 89
all 4231
imp 4232 89
+ 4229 1
= 4234 5
imp 4235 89
all 4236
imp 4237 89
imp 4238 191
imp 4233 4239
spec 4206 2713 4207
spec 4240 3340 4241
spec 180 1 1648
spec 179 1181 4243
mp 3663 4244 1648
mp 4228 4242 4245
= 2713 3340
= 4219 1
imp 4248 4238
spec 115 2713 1648
spec 4249 3340 4250
+ 17 117
+ 51 4252
= 1 3651
= 3651 1
+ 117 2740
+ 132 4015
= 4257 1
+ 51 1181
+ 51 3659
= 4260 221
+ 1 132
= 133 4262
spec 15 117 1648
spec 4263 17 4264
refl 4259
law 4266
subst 4261 1181 4252 4265 4267
+ 132 221
+ 51 133
= 4269 4270
+ 454 8
+ 5 2043
= 4272 4273
all 4274
spec 34 117 1648
spec 4275 51 4276
spec 4271 17 4277
subst 4258 4259 4253 4268 4278
= 3651 133
refl 3340
law 4281
subst 4280 173 2740 4053 4282
subst 4255 4256 4253 4279 4283
subst 4254 3340 4253 4284 4282
+ 4252 51
+ 117 132
+ 4287 51
= 4288 1
+ 17 4015
spec 3957 117 3963
+ 17 4038
+ 117 3965
= 4293 118
spec 4263 51 4264
refl 4292
law 4296
subst 4294 4038 4015 4295 4297
+ 4287 1
+ 117 133
= 4299 4300
spec 3982 117 3983
spec 4301 51 4302
subst 4289 4292 4290 4298 4303
subst 4289 4290 4253 4291 4304
s 4252
= 1 4288
+ 4252 0
s 4308
+ 4287 0
s 4310
= 4311 198
add0 4252
law 4313
refl 4309
law 4315
subst 4312 4308 4252 4314 4316
addS 4252 0
law 4318
subst 4289 4309 4306 4317 4319
refl 4286
law 4321
subst 4307 4286 4306 4320 4322
= 4219 198
refl 2713
law 4325
subst 4324 1181 4252 4265 4326
subst 4248 4306 4286 4323 4327
subst 4248 4286 4253 4305 4328
subst 4248 4253 3340 4285 4329
mp 4247 4251 4330
mp 4224 4246 4331
mp 4161 4218 4332
mp 4161 4185 4333
intro 4334
subst 3682 198 5 4157 4335
mp 3658 1648 4336
intro 4337
mp 3674 4149 4338
intro 4339
dne 4340
intro 4341
mp 3663 1648 1648
intro 4343
intro 4344
mp 3665 1648 4345
intro 4346
dne 4347
mp 3663 4342 4348
intro 4349
intro 4073
intro 4351
mp 3665 1648 4352
intro 4353
dne 4354
mp 720 4350 4355
intro 4356
= 750 3733
imp 4358 89
all 4359
imp 4360 89
+ 3738 117
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 4369 89
imp 3730 4370
imp 4371 89
imp 4372 89
imp 236 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
= 8 2037
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 3096 4386
imp 4387 89
imp 4381 4388
spec 4389 1 1648
mp 3625 4390 1648
mp 3666 4357 4391
mp 3658 1648 4392
intro 4393
gen 4394
mp 3627 3646 4395
intro 4396
dne 4397
intro 4398
gen 4399
intro 4400
gen 4401
mp 3351 3588 4402
intro 4403
gen 4404
gen 4405
gen 4406
mp 1397 3302 4407
intro 4408
* 808 648
+ 775 4410
= 174 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 1312
all 4416
all 4417
* 454 388
+ 132 4419
s 4420
+ 4421 1
* 604 388
+ 256 4423
s 4424
* 4425 5
s 4426
= 4422 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 4420
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
imp 4418 4441
imp 4442 89
imp 4443 89
imp 236 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 1349 4452
all 4453
* 775 0
+ 604 4455
= 174 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 1028
all 4461
all 4462
* 132 0
+ 117 4464
s 4465
+ 4466 1
* 256 0
+ 454 4468
s 4469
* 4470 5
s 4471
= 4467 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 4465
= 17 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
imp 4485 89
imp 4463 4486
imp 4487 89
imp 4488 89
imp 236 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
ind 1349
* 454 0
+ 132 4499
s 4500
+ 4501 1
= 4502 3249
imp 4503 89
all 4504
imp 4505 89
+ 3254 4500
= 17 4507
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
imp 4506 4512
imp 4513 89
imp 4514 89
imp 3540 4515
imp 4516 89
imp 4517 89
imp 236 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
* 117 0
+ 17 4527
= 1 4465
= 4465 1
= 4465 118
mul0 117
law 4532
refl 4528
law 4534
subst 4531 4527 0 4533 4535
subst 4530 2789 17 3566 4536
subst 4529 4528 17 4537 4535
* 5 0
+ 1 4539
* 17 0
+ 5 4541
= 1 4542
= 4542 1
+ 1 0
add0 1
law 4546
= 4542 8
mul0 5
law 4549
refl 4540
law 4551
subst 4548 4539 0 4550 4552
subst 4544 4545 1 4547 4553
subst 4543 4540 1 4554 4552
subst 3450 1 4540 4555 1648
subst 4526 17 4528 4538 4556
mp 4497 4498 4557
imp 597 2978
all 4559
all 4560
* 256 646
+ 454 4562
s 4563
+ 4564 1
= 4565 3249
imp 4566 89
all 4567
imp 4568 89
+ 3254 4563
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 4561 4578
imp 4579 89
imp 4580 89
imp 236 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
+ 117 2769
+ 132 4590
* 132 198
+ 117 4592
* 454 5
+ 132 4594
+ 454 4595
= 4596 1
* 1 132
+ 4598 4287
* 454 6
+ 132 4600
= 1 4601
= 4601 1
+ 4598 132
+ 117 4604
* 5 454
+ 4606 1
+ 132 4607
+ 4606 133
= 4608 4609
spec 4275 4598 4276
spec 4610 132 4611
= 4601 133
= 4600 1
* 132 221
* 454 2738
= 4616 1
+ 132 4598
spec 3971 4598 3972
* 132 51
+ 4620 2769
* 454 51
+ 4622 4594
= 4623 1
+ 132 2769
+ 454 4594
= 4626 2043
* 454 1
* 1 454
= 4628 4629
spec 66 132 1648
spec 4630 1 4631
refl 4625
law 4633
subst 4627 2769 4598 4632 4634
+ 1 4594
= 4623 4636
spec 53 132 1648
refl 4621
law 4639
subst 4637 4620 132 4638 4640
subst 4624 4625 4618 4635 4641
* 454 221
+ 4622 4628
= 4643 4644
* 256 8
* 256 5
* 256 1
+ 4647 4648
= 4646 4649
all 4650
spec 74 132 1648
spec 4651 51 4652
spec 4645 1 4653
subst 4617 4621 4618 4642 4654
subst 4617 4618 4604 4619 4655
= 4600 4628
+ 1 51
spec 15 1 1648
spec 14 51 4659
= 1 2780
= 2780 1
s 4545
= 2788 198
refl 4663
law 4665
subst 4664 4545 1 4547 4666
addS 1 0
law 4668
subst 4662 4663 198 4667 4669
refl 4658
law 4671
subst 4661 4658 198 4670 4672
subst 4211 4658 221 4660 4673
refl 4592
law 4675
subst 4657 198 221 4674 4676
subst 4614 4615 4604 4656 4677
refl 4593
law 4679
subst 4613 4592 4604 4678 4680
subst 4603 4605 4599 4612 4681
subst 4602 4593 4599 4682 4680
+ 4598 117
+ 132 4684
+ 4606 132
+ 454 4686
= 4687 1
+ 4598 3659
+ 4606 2037
= 4690 4607
spec 3971 117 3972
refl 4689
law 4693
subst 4691 3659 4287 4692 4694
+ 454 4607
+ 4606 2043
= 4696 4697
spec 4030 4598 4031
spec 4698 117 4699
subst 4688 4689 4599 4695 4700
= 4596 2043
= 4595 1
+ 117 4598
spec 4263 4598 4264
= 4595 133
refl 4590
law 4707
subst 4706 2769 4598 4632 4708
subst 4703 4704 4684 4705 4709
refl 4591
law 4711
subst 4702 4590 4684 4710 4712
subst 4597 4685 4599 4701 4713
subst 4597 4599 4593 4683 4714
* 1299 256
+ 808 4716
+ 1299 4717
= 174 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 2978
all 4723
all 4724
* 775 132
+ 604 4726
+ 775 4727
s 4728
* 4729 5
s 4730
= 750 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 117
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4744 89
imp 4725 4745
imp 4746 89
imp 4747 89
imp 236 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
+ 5 70
+ 17 4757
* 17 198
+ 5 4759
+ 17 153
+ 117 4761
= 4762 1
* 1 17
+ 5 17
+ 4764 4765
* 117 6
+ 17 4767
= 1 4768
= 4768 1
+ 4764 17
+ 5 4771
* 5 117
+ 4773 1
+ 17 4774
+ 4773 25
= 4775 4776
+ 117 8
+ 5 118
= 4778 4779
all 4780
spec 34 5 1648
spec 4781 4764 4782
spec 4777 17 4783
= 4768 25
= 4767 1
* 17 221
* 117 2738
= 4788 1
+ 17 4764
spec 2745 4764 2746
+ 2748 70
+ 2750 153
= 4793 1
+ 17 70
+ 117 153
= 4796 118
spec 2619 1 2620
refl 4795
law 4799
subst 4797 70 4764 4798 4800
+ 1 153
= 4793 4802
refl 4792
law 4804
subst 4803 2748 17 2759 4805
subst 4794 4795 4790 4801 4806
spec 2766 1 2774
subst 4789 4792 4790 4807 4808
subst 4789 4790 4771 4791 4809
= 4767 343
refl 4759
law 4812
subst 4811 198 221 4674 4813
subst 4786 4787 4771 4810 4814
refl 4760
law 4816
subst 4785 4759 4771 4815 4817
subst 4770 4772 4766 4784 4818
subst 4769 4760 4766 4819 4817
+ 4764 5
+ 17 4821
+ 4773 17
+ 117 4823
= 4824 1
+ 4764 18
+ 4773 1181
= 4827 4774
spec 2745 5 2746
refl 4826
law 4830
subst 4828 18 4765 4829 4831
+ 117 4774
+ 4773 118
= 4833 4834
spec 3961 4764 3962
spec 4835 5 4836
subst 4825 4826 4766 4832 4837
= 4762 118
= 4761 1
+ 5 4764
spec 2781 4764 2782
= 4761 25
refl 4757
law 4844
subst 4843 70 4764 4798 4845
subst 4840 4841 4821 4842 4846
refl 4758
law 4848
subst 4839 4757 4821 4847 4849
subst 4763 4822 4766 4838 4850
subst 4763 4766 4760 4820 4851
= 174 4717
imp 4853 89
all 4854
imp 4855 89
imp 4856 2978
all 4857
all 4858
s 4727
* 4860 5
s 4861
= 750 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 117
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
imp 4875 89
imp 4859 4876
imp 4877 89
imp 4878 89
imp 236 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
+ 256 117
s 4888
+ 4889 1
= 4890 4731
imp 4891 89
all 4892
imp 4893 89
+ 4736 4888
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
imp 4902 89
imp 4725 4903
imp 4904 89
imp 4905 89
imp 236 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4887 4914
imp 3060 1516
all 4916
all 4917
+ 2983 1
= 4919 3067
imp 4920 89
all 4921
imp 4922 89
+ 3072 2982
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4923 4929
imp 4930 89
imp 4931 89
imp 4918 4932
imp 4933 89
imp 4934 89
imp 236 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 3641 4943
all 4944
imp 3110 1312
all 4946
all 4947
imp 4948 3129
imp 4949 89
imp 4950 89
imp 236 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 1552 2978
all 4960
all 4961
imp 4962 3153
imp 4963 89
imp 4964 89
imp 236 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 3169 1739
all 4974
all 4975
= 1223 3176
imp 4977 89
all 4978
imp 4979 89
+ 3181 1221
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4980 4986
imp 4987 89
imp 4988 89
imp 4976 4989
imp 4990 89
imp 4991 89
imp 236 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 3219 5000
all 5001
all 5002
imp 4973 5003
spec 1257 132 1648
spec 5004 17 5005
mp 4959 5006 1648
spec 4945 4590 5007
spec 4915 4757 5008
mp 1349 5009 1648
subst 4756 4758 4760 4852 5010
subst 4589 4591 4593 4715 5011
intro 5012
gen 5013
mp 4454 4558 5014
intro 5015
intro 5016
gen 5017
gen 5018
gen 5019
gen 5020
mp 1356 4409 5021
intro 5022
imp 878 1028
all 5024
all 5025
imp 5026 898
imp 5027 89
imp 5028 89
imp 236 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 3307 1028
all 5038
all 5039
= 1223 3314
imp 5041 89
all 5042
imp 5043 89
+ 3319 1221
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 5040 5053
imp 5054 89
imp 5055 89
imp 236 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5037 5064
all 5065
imp 1254 5066
all 5067
imp 240 855
all 5069
all 5070
imp 5071 997
imp 5072 89
imp 5073 89
imp 236 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 3356 855
all 5083
all 5084
= 4220 3363
imp 5086 89
all 5087
imp 5088 89
+ 3368 3659
= 17 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5089 5095
imp 5096 89
imp 5097 89
imp 5085 5098
imp 5099 89
imp 5100 89
imp 236 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5082 5109
all 5110
ind 1254
+ 775 0
= 174 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 1028
all 5118
all 5119
+ 256 0
s 5121
* 5122 5
s 5123
= 1223 5124
imp 5125 89
all 5126
imp 5127 89
* 1 5124
+ 5129 1221
= 17 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5128 5135
imp 5136 89
imp 5137 89
imp 5120 5138
imp 5139 89
imp 5140 89
imp 236 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5071 309
imp 5150 89
imp 5151 89
imp 236 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 240 1028
all 5161
all 5162
imp 5163 309
imp 5164 89
imp 5165 89
imp 236 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5163 997
imp 5175 89
imp 5176 89
imp 236 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
= 0 1
imp 5185 5186
imp 5174 5187
imp 240 1312
all 5189
all 5190
= 647 223
imp 5192 89
all 5193
imp 5194 89
+ 228 132
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
imp 5203 89
imp 5191 5204
imp 5205 89
imp 5206 89
imp 236 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5191 997
imp 5216 89
imp 5217 89
imp 236 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 109
imp 5215 5227
all 5228
imp 1015 2978
all 5230
all 5231
imp 5232 1090
imp 5233 89
imp 5234 89
imp 236 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5232 1047
imp 5244 89
imp 5245 89
imp 236 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 109
imp 5243 5255
all 5256
all 5257
spec 1106 17 1648
spec 5258 0 5259
spec 5229 0 5260
spec 5188 1 5261
spec 320 17 1648
mp 5160 5262 5263
mp 5082 5264 1648
imp 597 1028
all 5266
all 5267
+ 3361 1
= 5269 3249
imp 5270 89
all 5271
imp 5272 89
+ 3254 3360
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 5268 5282
imp 5283 89
imp 5284 89
imp 236 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
= 1 4041
refl 2789
law 5295
subst 5294 2789 17 3566 5296
imp 1265 3439
imp 5298 89
imp 5299 89
imp 236 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
subst 5308 5 2787 3577 1648
subst 5293 17 2789 5297 5309
subst 5149 0 1 5265 5310
intro 5311
gen 5312
mp 5111 5112 5313
imp 1425 89
all 5315
imp 768 2978
all 5317
all 5318
imp 5319 859
imp 5320 89
imp 5321 89
imp 236 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
spec 949 117 1648
spec 5333 5 5334
+ 808 1108
= 174 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 1312
all 5341
all 5342
+ 604 648
s 5344
* 5345 5
s 5346
= 2871 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 1224
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
imp 5360 89
imp 5343 5361
imp 5362 89
imp 5363 89
imp 236 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 3593 1312
all 5373
all 5374
= 4890 3600
imp 5376 89
all 5377
imp 5378 89
+ 3605 4888
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5379 5385
imp 5386 89
imp 5387 89
imp 5375 5388
imp 5389 89
imp 5390 89
imp 236 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 260 1059
all 5400
imp 5401 89
+ 1299 1556
= 174 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 2978
all 5408
all 5409
s 3303
* 5411 5
s 5412
= 4919 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 2982
= 17 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5426 89
imp 5410 5427
imp 5428 89
imp 5429 89
imp 236 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5401 199
imp 5402 109
imp 5440 89
imp 5439 5441
imp 1112 1312
all 5443
all 5444
= 647 1118
imp 5446 89
all 5447
imp 5448 89
+ 1123 132
= 17 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
imp 5457 89
imp 5445 5458
imp 5459 89
imp 5460 89
imp 236 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 1262 2978
all 5470
all 5471
imp 5472 1281
imp 5473 89
imp 5474 89
imp 236 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
= 174 1556
imp 5484 89
all 5485
imp 5486 89
imp 5487 2978
all 5488
all 5489
s 874
* 5491 5
s 5492
= 750 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 117
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
imp 5506 89
imp 5490 5507
imp 5508 89
imp 5509 89
imp 236 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 458 265
imp 954 5519
all 5520
imp 5521 1144
imp 5521 89
imp 5523 1146
imp 5524 89
imp 5522 5525
imp 5526 89
imp 5518 5527
imp 5483 5528
imp 3110 1516
all 5530
all 5531
imp 5532 3465
imp 5533 89
imp 5534 89
imp 236 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
= 174 1521
imp 5544 89
all 5545
imp 5546 89
imp 5547 1516
all 5548
all 5549
s 1108
* 5551 5
s 5552
= 750 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 117
= 17 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
imp 5566 89
imp 5550 5567
imp 5568 89
imp 5569 89
imp 236 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 260 265
imp 846 5579
all 5580
imp 5581 1144
imp 5581 89
imp 5583 1146
imp 5584 89
imp 5582 5585
imp 5586 89
imp 5578 5587
imp 5543 5588
all 5589
imp 1015 1739
all 5591
all 5592
imp 5593 1090
imp 5594 89
imp 5595 89
imp 236 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 1112 1739
all 5605
all 5606
imp 5607 1132
imp 5608 89
imp 5609 89
imp 236 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 1019 1059
all 5619
imp 5620 1144
imp 5620 89
imp 5622 1146
imp 5623 89
imp 5621 5624
imp 5625 89
imp 5618 5626
imp 5604 5627
all 5628
all 5629
spec 1155 132 1648
spec 5630 17 5631
spec 5590 1 5632
spec 5529 5 5633
mp 1425 5634 1648
mp 5469 5635 1648
mp 5440 1648 1648
intro 5637
intro 5638
mp 5442 5636 5639
intro 5640
dne 5641
mp 5402 5642 1648
subst 3578 5 1 5643 3580
+ 604 132
s 5645
+ 5646 1
= 5647 3249
imp 5648 89
all 5649
imp 5650 89
+ 3254 5645
= 17 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5651 5657
imp 5658 89
imp 5659 89
imp 4561 5660
imp 5661 89
imp 5662 89
imp 236 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
= 1 3943
subst 5672 3942 3946 4057 4055
subst 3948 3946 3942 5673 4012
imp 3763 2978
all 5675
all 5676
imp 5677 3783
imp 5678 89
imp 5679 89
imp 236 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
refl 118
law 5689
imp 260 3671
all 5691
imp 5692 89
imp 3727 2978
all 5694
all 5695
imp 5696 4370
imp 5697 89
imp 5698 89
imp 236 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 954 3799
all 5708
imp 5709 89
imp 5710 5688
imp 5707 5711
imp 878 1516
all 5713
all 5714
imp 5715 898
imp 5716 89
imp 5717 89
imp 236 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 850 5726
imp 3641 5727
all 5728
spec 913 132 1648
spec 5729 138 5730
spec 5712 118 5731
mp 5399 5732 1648
imp 5692 5401
imp 5401 5692
imp 5735 89
imp 5734 5736
= 59 4126
imp 5738 89
all 5739
imp 5740 89
imp 5741 265
imp 954 5742
all 5743
imp 954 1189
all 5745
imp 5744 5746
imp 5746 5744
imp 5748 89
imp 5747 5749
imp 5750 89
spec 1197 132 1648
spec 5751 17 5752
mp 5734 1648 1648
intro 5754
intro 5755
mp 5737 5753 5756
intro 5757
dne 5758
mp 5692 5759 1648
mp 5401 1648 5760
intro 5761
mp 5693 5733 5762
subst 5688 118 118 5690 5763
subst 5671 1438 3942 5674 5764
subst 5438 1 5 5644 5765
mp 5372 1648 5766
intro 5767
mp 5439 1648 1648
intro 5769
intro 5770
mp 5442 5636 5771
intro 5772
dne 5773
mp 5401 5774 1648
subst 3578 5 198 5775 3580
+ 604 646
s 5777
+ 5778 1
= 5779 3249
imp 5780 89
all 5781
imp 5782 89
+ 3254 5777
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5791 89
imp 4561 5792
imp 5793 89
imp 5794 89
imp 236 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
s 118
+ 117 198
s 2702
= 5806 1
+ 51 2744
+ 132 6
= 1 5809
= 5809 1
+ 132 2738
= 5812 1
+ 51 2702
= 5814 221
spec 4263 1 4264
refl 3956
law 5817
subst 5815 118 2744 5816 5818
spec 4271 1 4277
subst 5813 3956 5808 5819 5820
= 5809 133
refl 5805
law 5823
subst 5822 198 221 4674 5824
subst 5811 3955 5808 5821 5825
subst 5810 5805 5808 5826 5824
+ 2744 51
+ 5 132
+ 5829 51
= 5830 1
+ 1 4015
+ 5 221
+ 51 8
= 5833 5834
spec 34 1 1648
spec 33 51 5836
spec 5835 117 5837
+ 1 4038
+ 5 3965
= 5840 8
refl 5839
law 5842
subst 5841 4038 4015 4295 5843
+ 5829 1
= 5845 3959
spec 23 1 1648
spec 22 117 5847
spec 5846 51 5848
subst 5831 5839 5832 5844 5849
subst 5831 5832 5808 5838 5850
s 2744
= 1 5830
+ 2744 0
s 5854
+ 5829 0
s 5856
= 5857 198
add0 2744
law 5859
refl 5855
law 5861
subst 5858 5854 2744 5860 5862
addS 2744 0
law 5864
subst 5831 5855 5852 5863 5865
refl 5828
law 5867
subst 5853 5828 5852 5866 5868
= 5806 198
refl 5804
law 5871
subst 5870 118 2744 5816 5872
subst 5807 5852 5828 5869 5873
subst 5807 5828 5808 5851 5874
subst 5807 5808 5805 5827 5875
= 916 3769
imp 5877 89
all 5878
imp 5879 89
+ 3774 388
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5880 5886
imp 5887 89
imp 5888 89
imp 5677 5889
imp 5890 89
imp 5891 89
imp 236 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5709 5900
imp 5707 5901
imp 5715 929
imp 5903 89
imp 5904 89
imp 236 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
imp 848 5913
imp 3641 5914
all 5915
spec 944 132 1648
spec 5916 138 5917
spec 5902 118 5918
mp 5399 5919 1648
mp 5735 1648 1648
intro 5921
intro 5922
mp 5737 5753 5923
intro 5924
dne 5925
mp 5401 5926 1648
mp 5692 5920 5927
subst 5688 5804 5805 5876 5928
subst 5803 1438 3942 5674 5929
subst 5438 198 5 5776 5930
mp 5372 1648 5931
intro 5932
mp 5402 5768 5933
intro 5934
dne 5935
intro 5936
imp 5472 3439
imp 5938 89
imp 5939 89
imp 236 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
= 4919 3733
imp 5949 89
all 5950
imp 5951 89
+ 3738 2982
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 5960 89
imp 5696 5961
imp 5962 89
imp 5963 89
imp 236 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5948 5972
spec 5973 1 1648
mp 1425 5974 1648
mp 5399 5937 5975
mp 5372 1648 5976
intro 5977
gen 5978
mp 5316 5335 5979
intro 5980
dne 5981
intro 5982
gen 5983
intro 5984
gen 5985
mp 5068 5314 5986
intro 5987
gen 5988
gen 5989
mp 1258 5023 5990
intro 5991
= 59 3659
imp 5993 89
all 5994
imp 5995 89
imp 5996 265
imp 583 5997
spec 5998 1 1648
mp 264 5999 1648
= 70 132
imp 6001 89
all 6002
imp 6003 89
= 70 5
imp 6005 89
all 6006
imp 6007 89
= 70 2702
imp 6009 89
all 6010
imp 6011 89
imp 6008 6012
imp 6004 6013
spec 1168 1 1648
spec 1167 17 6015
spec 6014 5 6016
mp 264 6017 1648
mp 373 6018 1648
mp 1185 6000 6019
intro 6020
intro 6021
gen 6022
intro 6023
mp 1192 1648 6024
spec 871 1 1648
mp 264 6026 1648
imp 6012 6008
imp 6004 6028
spec 1179 1 1648
spec 1178 17 6030
spec 6029 5 6031
mp 264 6032 1648
mp 1185 6033 1648
mp 373 6027 6034
intro 6035
intro 6036
gen 6037
intro 6038
mp 1193 6025 6039
intro 6040
gen 6041
gen 6042
mp 1198 5992 6043
intro 6044
= 2769 17
imp 6046 89
all 6047
imp 6048 89
= 2769 1181
imp 6050 89
all 6051
= 4628 117
imp 6053 89
all 6054
imp 6055 89
= 4074 132
imp 6057 89
all 6058
imp 6059 89
= 17 0
= 4648 5
imp 6062 89
all 6063
imp 6064 89
= 1 117
refl 17
law 6067
subst 6066 17 0 1648 6068
spec 92 132 1648
subst 6065 0 17 6069 6070
intro 6071
= 118 0
imp 6073 89
all 6074
imp 6075 89
spec 1174 17 1648
+ 0 132
= 4299 6078
imp 6079 89
all 6080
imp 6081 89
+ 0 5
= 3980 6083
imp 6084 89
all 6085
imp 6086 89
= 133 0
imp 6088 89
all 6089
imp 6090 89
imp 6087 6091
+ 561 1
= 6093 18
imp 6094 89
all 6095
imp 6096 89
imp 6097 4169
all 6098
spec 171 17 1648
spec 6099 0 6100
spec 6092 117 6101
= 4074 6078
imp 6103 89
all 6104
imp 6105 89
= 4299 3659
imp 6107 89
all 6108
imp 6109 89
+ 132 454
+ 6111 1
= 6112 2037
imp 6113 89
all 6114
imp 6115 89
= 6112 5
imp 6117 89
all 6118
imp 6119 89
imp 4087 6120
imp 6116 6121
+ 0 117
+ 454 256
+ 6124 1
= 6125 17
imp 6126 89
all 6127
imp 6128 89
= 6125 5
imp 6130 89
all 6131
imp 6132 89
imp 113 6133
imp 6129 6134
all 6135
spec 130 4252 1648
spec 6136 1181 6137
spec 6122 6123 6138
= 4252 1181
= 4287 1
imp 6141 6120
spec 115 4252 1648
spec 6142 1181 6143
= 1 3659
refl 1181
law 6146
subst 6145 1181 4252 4265 6147
mp 6140 6144 6148
mp 6110 6139 6149
= 133 6078
imp 6151 89
all 6152
imp 6153 89
= 4083 454
imp 6155 89
all 6156
imp 6157 89
imp 3096 4087
imp 6158 6159
= 1706 17
imp 6161 89
all 6162
imp 6163 89
= 1706 5
imp 6165 89
all 6166
imp 6167 89
imp 113 6168
imp 6164 6169
all 6170
spec 130 1181 1648
spec 6171 117 6172
spec 6160 6123 6173
mp 6060 6174 1648
= 117 6123
imp 2612 3096
spec 115 117 1648
spec 6177 6123 6178
= 1 6078
spec 3 117 1648
refl 6123
law 6182
subst 6180 6123 117 6181 6183
mp 6176 6179 6184
mp 6154 6175 6185
mp 6106 6150 6186
mp 6082 6102 6187
mp 6076 6077 6188
mp 6061 6072 6189
intro 6190
+ 4594 1
= 6192 132
imp 6193 89
all 6194
imp 6195 89
= 4074 4594
imp 6197 89
all 6198
imp 6199 89
* 256 17
= 4083 6201
imp 6202 89
all 6203
imp 6204 89
+ 6201 1
= 6206 5
imp 6207 89
all 6208
imp 6209 89
imp 6210 4087
imp 6205 6211
spec 6171 2769 6172
spec 6212 117 6213
= 1181 2769
= 3659 1
imp 6216 4087
spec 115 1181 1648
spec 6217 2769 6218
= 1 4594
refl 2769
law 6221
subst 6220 2769 1181 1648 6222
mp 6215 6219 6223
mp 6200 6214 6224
* 454 17
+ 6226 1
= 6227 132
imp 6228 89
all 6229
imp 6230 89
= 6192 6226
imp 6232 89
all 6233
imp 6234 89
= 6206 2207
imp 6236 89
all 6237
imp 6238 89
+ 2207 1
= 6240 5
imp 6241 89
all 6242
imp 6243 89
imp 6244 6210
imp 6239 6245
+ 1320 1
= 6247 17
imp 6248 89
all 6249
imp 6250 89
= 6247 5
imp 6252 89
all 6253
imp 6254 89
imp 113 6255
imp 6251 6256
all 6257
spec 130 2769 1648
spec 6258 2768 6259
spec 6246 117 6260
= 6206 4647
imp 6262 89
all 6263
imp 6264 89
imp 113 6265
imp 2052 6266
* 604 17
+ 6268 1
* 604 5
= 6269 6270
imp 6271 89
all 6272
imp 6273 89
imp 113 6274
imp 2057 6275
all 6276
= 2069 117
imp 6278 89
all 6279
imp 6280 89
* 775 17
+ 6282 1
= 6283 153
imp 6284 89
all 6285
imp 6286 89
imp 113 6287
imp 6281 6288
all 6289
all 6290
spec 162 132 1648
spec 6291 132 6292
spec 6277 1 6293
spec 6267 5 6294
spec 97 132 1648
mp 4105 6295 6296
imp 377 369
spec 211 5 1648
spec 6298 1 6299
mp 205 6300 1648
mp 209 6297 6301
mp 6235 6261 6302
= 2768 117
= 6226 1
imp 6305 6244
spec 115 2768 1648
spec 6306 117 6307
mp 6304 6308 1648
mp 6231 6303 6309
mp 6196 6225 6310
mp 6060 6191 6311
mp 6056 1648 6312
intro 6313
= 4648 132
imp 6315 89
all 6316
imp 6317 89
spec 6316 1 1648
+ 132 4628
= 6320 3659
+ 1 4647
= 6322 4262
= 4647 132
imp 6323 6324
+ 1 6268
= 6326 13
= 6268 5
imp 6327 6328
all 6329
spec 46 4628 1648
spec 6330 117 6331
spec 6325 132 6332
+ 454 4647
= 6334 1
+ 6226 4628
+ 2207 4647
= 6337 1
* 454 25
* 256 140
= 6340 1
= 6340 4648
refl 6339
law 6343
subst 6342 25 5 1648 6344
subst 6341 4594 3659 1648 6345
= 1 6340
* 256 118
+ 2207 4648
= 6348 6349
* 604 8
* 604 1
+ 6270 6352
= 6351 6353
all 6354
spec 74 454 1648
spec 6355 17 6356
spec 6350 1 6357
subst 6347 6339 6336 6358 6344
subst 6338 6339 3659 6346 6359
= 6334 6322
= 1 2207
refl 6226
law 6363
subst 6362 6226 132 1648 6364
refl 6320
law 6366
subst 6361 132 6226 6365 6367
subst 6335 6336 3659 6360 6368
mp 6321 6333 6369
mp 6053 6319 6370
intro 6371
mp 6318 1648 6372
intro 6373
gen 6374
mp 112 1648 6375
intro 6376
dne 6377
mp 6056 1648 6378
intro 6379
mp 205 6314 6380
intro 6381
dne 6382
mp 6056 1648 6383
intro 6384
gen 6385
mp 6052 1648 6386
intro 6387
dne 6388
mp 6049 1648 6389
intro 6390
gen 6391
mp 346 1648 6392
intro 6393
dne 6394
intro 6395
intro 6396
gen 6397
gen 6398
gen 6399
mp 1180 6045 6400
intro 6401
spec 219 1 1648
spec 218 0 6403
mp 1173 6404 1648
spec 102 1 1648
mp 102 6405 6406
intro 6407
gen 6408
mp 1175 6402 6409
intro 6410
imp 6052 89
= 4628 3659
imp 6413 89
all 6414
imp 6415 89
= 2767 1181
spec 6414 8 1648
* 454 18
= 6419 1
+ 6226 4594
= 6421 1
subst 4706 2769 17 1648 4708
= 6421 4636
refl 2770
law 6425
subst 6424 2768 117 1648 6426
subst 6422 4590 1181 6423 6427
= 6339 6336
spec 4651 5 4652
spec 6429 1 6430
subst 6420 2770 1181 6428 6431
mp 6417 6418 6432
intro 6433
mp 6416 1648 6434
intro 6435
gen 6436
mp 6048 1648 6437
intro 6438
dne 6439
mp 6412 1648 6440
intro 6441
gen 6442
mp 346 1648 6443
intro 6444
dne 6445
intro 6446
intro 6447
gen 6448
gen 6449
gen 6450
mp 1169 6411 6451
intro 6452
+ 882 1
= 6454 1118
imp 6455 89
all 6456
imp 6457 89
+ 1123 646
= 17 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
imp 6466 89
imp 1115 6467
imp 6468 89
imp 6469 89
imp 236 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 5487 1312
all 6479
all 6480
= 647 5493
imp 6482 89
all 6483
imp 6484 89
+ 5498 132
= 17 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6485 6491
imp 6492 89
imp 6493 89
imp 6481 6494
imp 6495 89
imp 6496 89
imp 236 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6481 5507
imp 6506 89
imp 6507 89
imp 236 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 109
imp 6505 6517
imp 5547 2978
all 6519
all 6520
= 647 5553
imp 6522 89
all 6523
imp 6524 89
+ 5558 132
= 17 6526
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 6525 6531
imp 6532 89
imp 6533 89
imp 6521 6534
imp 6535 89
imp 6536 89
imp 236 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6521 5567
imp 6546 89
imp 6547 89
imp 236 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 109
imp 6545 6557
all 6558
spec 3532 173 3533
spec 6559 1 6560
spec 6518 6 6561
mp 1143 6562 1648
imp 260 5519
all 6564
= 916 5493
imp 6566 89
all 6567
imp 6568 89
+ 5498 388
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6577 89
imp 6481 6578
imp 6579 89
imp 6580 89
imp 236 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6565 6589
imp 3450 6590
imp 878 2978
all 6592
all 6593
imp 6594 929
imp 6595 89
imp 6596 89
imp 236 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 956 6605
imp 5330 6606
all 6607
spec 944 117 1648
spec 6608 17 6609
spec 6591 5 6610
mp 1101 6611 1648
mp 1061 6612 1648
mp 6478 6563 6613
intro 6614
mp 1145 1648 6615
imp 1115 5458
imp 6617 89
imp 6618 89
imp 236 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
spec 6518 5 6561
mp 1143 6628 1648
imp 6565 89
imp 6630 6516
imp 3450 6631
imp 6594 898
imp 6633 89
imp 6634 89
imp 236 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 958 6643
imp 5330 6644
all 6645
spec 913 117 1648
spec 6646 17 6647
spec 6632 5 6648
mp 1101 6649 1648
mp 1063 6650 1648
mp 6627 6629 6651
intro 6652
mp 1147 6616 6653
intro 6654
intro 6655
intro 6656
gen 6657
gen 6658
gen 6659
gen 6660
mp 1156 6453 6661
intro 6662
imp 1143 109
imp 6627 6664
all 6665
all 6666
imp 1105 6667
all 6668
imp 5071 5204
imp 6670 89
imp 6671 89
imp 236 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 5082 109
imp 6680 6681
all 6682
all 6683
ind 1105
imp 5185 196
spec 1010 17 1648
spec 6686 1 6687
mp 5082 6688 1648
refl 1
law 6690
subst 1146 1 0 6689 6691
spec 6686 5 6687
mp 6680 6693 1648
subst 3399 0 1 6692 6694
intro 6695
intro 6696
gen 6697
gen 6698
mp 6684 6685 6699
= 17 198
imp 6565 6701
imp 6630 3399
imp 6703 89
imp 6702 6704
imp 6705 89
imp 6706 89
imp 3450 6707
imp 6708 89
imp 6709 89
all 6710
imp 954 5579
all 6712
imp 6713 199
imp 6713 89
imp 6715 109
imp 6716 89
imp 6714 6717
imp 6718 89
imp 6719 89
imp 3500 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6516 6725
imp 846 1059
all 6727
imp 6728 199
imp 6728 89
imp 6730 109
imp 6731 89
imp 6729 6732
imp 6733 89
imp 6734 89
imp 3528 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6643 6740
all 6741
spec 1076 117 1648
spec 6742 17 6743
spec 6726 5 6744
mp 6627 6745 1648
imp 6713 6701
imp 6715 3399
imp 6748 89
imp 6747 6749
imp 6750 89
imp 6751 89
imp 3500 6752
imp 6753 89
imp 6754 89
all 6755
imp 954 265
imp 846 6757
all 6758
imp 6759 199
imp 6759 89
imp 6761 109
imp 6762 89
imp 6760 6763
imp 6764 89
imp 6765 89
imp 3164 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6556 6771
imp 5593 1047
imp 6773 89
imp 6774 89
imp 236 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 5620 199
imp 5622 109
imp 6785 89
imp 6784 6786
imp 6787 89
imp 6788 89
imp 6783 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 5726 6794
all 6795
spec 1076 132 1648
spec 6796 117 6797
spec 6772 5 6798
mp 6505 6799 1648
= 117 17
mp 6748 1648 1648
intro 6802
intro 6803
mp 6750 1648 6804
intro 6805
dne 6806
mp 6715 6807 1648
subst 6066 17 1 6808 6068
= 1520 1558
imp 6810 89
all 6811
imp 6812 89
+ 1563 454
= 17 6814
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 6813 6819
imp 6820 89
imp 6821 89
imp 1555 6822
imp 6823 89
imp 6824 89
imp 236 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 3164 3399
imp 6833 6834
= 647 1523
imp 6836 89
all 6837
imp 6838 89
+ 1528 132
= 17 6840
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 6839 6845
imp 6846 89
imp 6847 89
imp 2277 6848
imp 6849 89
imp 6850 89
imp 236 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 2301 109
imp 6859 6860
all 6861
spec 6862 5 1648
spec 6835 1 6863
mp 3476 6864 1648
mp 3500 6865 1648
subst 3399 1 17 6809 6866
= 117 6
imp 6713 6868
= 117 5
imp 6715 6870
imp 6871 89
imp 6869 6872
mp 6871 1648 1648
intro 6874
intro 6875
mp 6873 1648 6876
intro 6877
dne 6878
mp 6715 6879 1648
subst 2612 5 17 6867 6880
mp 6801 1648 6881
intro 6882
mp 6747 1648 1648
intro 6884
intro 6885
mp 6750 1648 6886
intro 6887
dne 6888
mp 6713 6889 1648
subst 6066 17 198 6890 6068
= 173 198
refl 6
law 6893
subst 6892 5 1 6866 6894
subst 2779 198 17 6891 6895
mp 6869 1648 1648
intro 6897
intro 6898
mp 6873 1648 6899
intro 6900
dne 6901
mp 6713 6902 1648
subst 2612 6 17 6896 6903
mp 6801 1648 6904
intro 6905
mp 6715 6883 6906
intro 6907
dne 6908
intro 6909
mp 6751 1648 1648
intro 6911
intro 6912
mp 6753 1648 6913
intro 6914
dne 6915
mp 6751 6910 6916
intro 6917
mp 3500 1648 1648
intro 6919
intro 6920
mp 6753 1648 6921
intro 6922
dne 6923
mp 3500 6918 6924
intro 6925
mp 6754 6926 1648
mp 6801 1648 6927
intro 6928
gen 6929
mp 6756 6800 6930
intro 6931
dne 6932
intro 6933
mp 6706 1648 1648
intro 6935
intro 6936
mp 6708 1648 6937
intro 6938
dne 6939
mp 6706 6934 6940
intro 6941
mp 3450 1648 1648
intro 6943
intro 6944
mp 6708 1648 6945
intro 6946
dne 6947
mp 3450 6942 6948
intro 6949
mp 6709 6950 1648
mp 37 1648 6951
intro 6952
gen 6953
mp 6711 6746 6954
intro 6955
dne 6956
intro 6957
intro 6958
gen 6959
gen 6960
intro 6961
gen 6962
mp 6669 6700 6963
gen 6964
mp 1107 6663 6965
intro 6966
imp 6711 89
= 117 198
imp 6713 6969
= 117 1
imp 6715 6971
imp 6972 89
imp 6970 6973
imp 6974 89
imp 6975 89
imp 3500 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
* 648 17
s 6982
= 7 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 5
= 117 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
imp 6996 89
all 6997
= 454 248
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 246 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
all 7008
spec 425 5 1648
spec 7009 1 7010
spec 423 117 7011
= 132 198
imp 6759 7013
imp 6761 2612
imp 7015 89
imp 7014 7016
imp 7017 89
imp 7018 89
imp 3164 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
spec 7022 1 1648
= 132 229
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 227 7030
imp 7031 89
= 256 248
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 246 7037
imp 7038 89
= 256 279
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 277 7044
imp 7045 89
imp 1305 7046
= 256 293
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 292 7052
imp 7053 89
imp 1307 7054
imp 7055 89
imp 7047 7056
imp 7057 89
imp 7039 7058
imp 1262 7059
all 7060
all 7061
= 174 1267
imp 7063 89
all 7064
imp 7065 89
+ 1272 17
= 132 7067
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
imp 7032 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
spec 3498 17 1648
* 51 17
s 7085
= 221 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 0
= 117 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
* 271 132
s 7100
= 270 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 6
= 454 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
imp 1021 7114
= 7 7101
imp 7116 89
all 7117
imp 7118 89
+ 7106 5
= 454 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 1023 7127
imp 7128 89
imp 7115 7129
imp 7130 89
imp 832 7131
imp 1015 7132
all 7133
all 7134
imp 7135 6997
imp 7136 89
imp 7137 89
imp 7099 7138
imp 7139 89
spec 7081 5 1648
mp 7099 1648 1648
= 750 1556
imp 7143 89
all 7144
imp 7145 89
= 7 474
imp 7147 89
all 7148
imp 7149 89
* 1 474
+ 7151 5
= 256 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
* 915 454
s 7160
= 270 7161
imp 7162 89
all 7163
imp 7164 89
* 1 7161
+ 7166 6
= 256 7167
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7165 7172
imp 7173 89
imp 3926 7174
= 7 7161
imp 7176 89
all 7177
imp 7178 89
+ 7166 5
= 256 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 3928 7187
imp 7188 89
imp 7175 7189
imp 7190 89
imp 7159 7191
imp 7146 7192
* 271 256
s 7194
= 270 7195
imp 7196 89
all 7197
imp 7198 89
* 1 7195
+ 7200 6
= 604 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7199 7206
imp 7207 89
imp 2971 7208
= 7 7195
imp 7210 89
all 7211
imp 7212 89
+ 7200 5
= 604 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
imp 2973 7221
imp 7222 89
imp 7209 7223
imp 7224 89
imp 613 7225
imp 5547 7226
all 7227
spec 7228 5 1648
spec 7193 1 7229
= 2053 1108
imp 7231 89
all 7232
imp 7233 89
= 750 775
imp 7235 89
all 7236
imp 7237 89
= 2069 5
imp 7239 89
all 7240
imp 7241 89
imp 7242 4203
imp 7238 7243
= 647 17
imp 7245 89
all 7246
imp 7247 89
= 647 5
imp 7249 89
all 7250
imp 7251 89
imp 113 7252
imp 7248 7253
all 7254
spec 130 6 1648
spec 7255 256 7256
spec 7244 874 7257
mp 1015 7258 1648
spec 107 256 1648
mp 7234 7259 7260
mp 1112 7230 7261
mp 832 7262 1648
intro 7263
intro 7264
gen 7265
gen 7266
mp 7135 1648 7267
mp 6996 7268 1648
intro 7269
mp 7137 7142 7270
intro 7271
mp 7140 7141 7272
intro 7273
mp 7083 7084 7274
intro 7275
mp 3500 1648 7276
* 1116 17
s 7278
= 270 7279
imp 7280 89
all 7281
imp 7282 89
* 1 7279
+ 7284 6
= 117 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
= 647 7279
imp 7293 89
all 7294
imp 7295 89
+ 7284 132
= 117 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
* 5491 117
s 7305
= 1520 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 454
= 132 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 7 7306
imp 7320 89
all 7321
imp 7322 89
+ 7311 5
= 132 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7331 2612
imp 7319 7332
* 5551 132
s 7334
= 174 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 17
= 454 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
= 7 7335
imp 7349 89
all 7350
imp 7351 89
+ 7340 5
= 454 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7352 7358
imp 7359 89
imp 7360 109
imp 7348 7361
all 7362
= 174 474
imp 7364 89
all 7365
imp 7366 89
+ 7151 17
= 256 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7367 7373
imp 7374 89
imp 7159 109
imp 7375 7376
all 7377
all 7378
= 604 548
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 546 7384
imp 7385 89
= 604 702
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 701 7391
imp 7392 89
imp 7393 109
imp 7386 7394
all 7395
all 7396
all 7397
spec 715 17 1648
spec 7398 5 7399
spec 7379 646 7400
spec 7363 117 7401
spec 7333 198 7402
mp 7304 7403 1648
imp 6713 7292
= 7 7279
imp 7406 89
all 7407
imp 7408 89
+ 7284 5
= 117 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7409 7415
imp 7416 89
imp 6715 7417
imp 7418 89
imp 7405 7419
= 1520 648
imp 7421 89
all 7422
imp 7423 89
= 2117 874
imp 7425 89
all 7426
imp 7427 89
* 874 117
s 7429
= 7 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 5
= 132 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
= 270 7306
imp 7444 89
all 7445
imp 7446 89
+ 7311 6
= 132 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7447 7453
imp 7454 89
imp 6759 7455
imp 6761 7331
imp 7457 89
imp 7456 7458
imp 7459 89
imp 7443 7460
imp 7428 7461
imp 1112 7132
all 7463
spec 7464 132 1648
spec 7462 1 7465
spec 97 646 1648
mp 7424 7466 7467
mp 6996 7468 1648
mp 7405 1648 1648
intro 7470
intro 7471
mp 7420 7469 7472
intro 7473
dne 7474
mp 6713 7475 1648
mp 7292 7404 7476
intro 7477
mp 6970 1648 7478
spec 7333 1 7402
mp 7304 7480 1648
mp 7418 1648 1648
intro 7482
intro 7483
mp 7420 7469 7484
intro 7485
dne 7486
mp 6715 7487 1648
mp 7417 7481 7488
intro 7489
mp 6972 7479 7490
intro 7491
mp 6975 7277 7492
intro 7493
mp 6978 7025 7494
intro 7495
mp 7024 1648 7496
intro 7497
gen 7498
mp 6998 7012 7499
intro 7500
dne 7501
intro 7502
mp 897 1648 1648
intro 7504
intro 7505
mp 899 1648 7506
intro 7507
dne 7508
mp 897 7503 7509
intro 7510
mp 881 1648 1648
intro 7512
intro 7513
mp 899 1648 7514
intro 7515
dne 7516
mp 881 7511 7517
intro 7518
mp 900 1648 1648
intro 7520
intro 7521
mp 902 1648 7522
intro 7523
dne 7524
mp 900 7519 7525
intro 7526
mp 236 1648 1648
intro 7528
intro 7529
mp 902 1648 7530
intro 7531
dne 7532
mp 236 7527 7533
intro 7534
mp 903 7535 1648
mp 6981 1648 7536
intro 7537
gen 7538
mp 905 1648 7539
intro 7540
dne 7541
mp 6968 1648 7542
intro 7543
gen 7544
mp 908 1648 7545
intro 7546
dne 7547
intro 7548
gen 7549
gen 7550
gen 7551
mp 1077 6967 7552
intro 7553
= 647 7086
imp 7555 89
all 7556
imp 7557 89
+ 7091 132
= 117 7559
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 7558 7564
imp 7565 89
= 7 7086
imp 7567 89
all 7568
imp 7569 89
+ 7091 5
= 117 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 6971
imp 7566 7579
* 51 117
s 7581
= 174 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 17
= 132 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
= 7 7582
imp 7596 89
all 7597
imp 7598 89
+ 7587 5
= 132 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
imp 7607 109
imp 7595 7608
all 7609
= 256 548
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 546 7615
imp 7616 89
= 256 702
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 701 7622
imp 7623 89
imp 7624 109
imp 7617 7625
all 7626
all 7627
all 7628
spec 715 5 1648
spec 7629 1 7630
spec 713 0 7631
spec 7610 17 7632
spec 7580 0 7633
mp 996 7634 1648
mp 236 7635 1648
intro 7636
mp 996 1648 1648
intro 7638
intro 7639
mp 998 1648 7640
intro 7641
dne 7642
mp 996 7637 7643
intro 7644
mp 984 1648 1648
intro 7646
intro 7647
mp 998 1648 7648
intro 7649
dne 7650
mp 984 7645 7651
intro 7652
mp 999 1648 1648
intro 7654
intro 7655
mp 1001 1648 7656
intro 7657
dne 7658
mp 999 7653 7659
intro 7660
mp 1001 1648 7530
intro 7662
dne 7663
mp 236 7661 7664
intro 7665
mp 1002 7666 1648
mp 6061 1648 7667
intro 7668
gen 7669
mp 1004 1648 7670
intro 7671
dne 7672
mp 1450 1648 7673
intro 7674
gen 7675
mp 1007 1648 7676
intro 7677
dne 7678
intro 7679
gen 7680
gen 7681
mp 1011 7554 7682
intro 7683
spec 949 1 1648
spec 948 1 7685
gen 7686
mp 981 7684 7687
intro 7688
imp 909 89
all 7690
imp 7691 89
imp 948 7692
all 7693
imp 1008 89
all 7695
imp 7696 89
ind 948
spec 7695 0 1648
spec 320 1 1648
mp 320 7699 7700
intro 7701
mp 7697 7698 7702
imp 1143 89
all 7704
imp 7705 89
spec 7704 1 1648
imp 1063 1143
imp 1058 7708
imp 768 1312
all 7710
all 7711
imp 7712 859
imp 7713 89
imp 7714 89
imp 236 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 878 1312
all 7724
all 7725
imp 7726 898
imp 7727 89
imp 7728 89
imp 236 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 288 7737
imp 7723 7738
all 7739
spec 913 17 1648
spec 7740 5 7741
spec 7709 1 7742
mp 870 7743 1648
mp 873 7744 1648
mp 909 7707 7745
intro 7746
mp 7706 1648 7747
intro 7748
spec 7704 198 1648
= 916 1118
imp 7751 89
all 7752
imp 7753 89
+ 1123 388
= 17 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7754 7760
imp 7761 89
imp 7762 89
imp 1115 7763
imp 7764 89
imp 7765 89
imp 236 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 1061 7774
imp 1058 7775
imp 7726 929
imp 7777 89
imp 7778 89
imp 236 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
imp 268 7787
imp 7723 7788
all 7789
spec 944 17 1648
spec 7790 5 7791
spec 7776 1 7792
mp 870 7793 1648
mp 872 7794 1648
mp 940 7750 7795
intro 7796
mp 7706 1648 7797
intro 7798
mp 873 7749 7799
intro 7800
dne 7801
mp 7706 1648 7802
intro 7803
gen 7804
mp 947 1648 7805
intro 7806
dne 7807
intro 7808
gen 7809
mp 7694 7703 7810
gen 7811
mp 950 7689 7812
intro 7813
+ 1116 1
= 7815 5493
imp 7816 89
all 7817
imp 7818 89
+ 5498 648
= 17 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 89
imp 6481 7828
imp 7829 89
imp 7830 89
imp 236 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
= 7 471
imp 7840 89
all 7841
imp 7842 89
* 1 471
+ 7844 5
= 256 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7843 7850
imp 7851 89
imp 7852 255
imp 5487 7853
all 7854
all 7855
imp 7856 89
imp 7827 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 613 255
imp 5547 7865
all 7866
all 7867
imp 7868 89
imp 5566 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
= 808 777
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 774 7882
imp 7883 89
imp 7884 255
imp 768 7885
all 7886
all 7887
imp 7888 89
imp 764 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
all 7897
all 7898
spec 800 5 1648
spec 7899 1 7900
spec 798 388 7901
spec 7877 173 7902
+ 5491 1
= 7904 5553
imp 7905 89
all 7906
imp 7907 89
+ 5558 874
= 17 7909
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 7908 7914
imp 7915 89
imp 7916 89
imp 6521 7917
imp 7918 89
imp 7919 89
imp 236 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
= 174 1871
imp 7929 89
all 7930
imp 7931 89
imp 7932 1516
all 7933
all 7934
+ 5551 1
s 1556
* 7937 5
s 7938
= 7936 7939
imp 7940 89
all 7941
imp 7942 89
* 1 7939
+ 7944 1108
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
imp 7952 89
imp 7935 7953
imp 7954 89
imp 7955 89
imp 236 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 6759 7827
= 1520 5493
imp 7966 89
all 7967
imp 7968 89
+ 5498 454
= 17 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7969 7975
imp 7976 89
imp 6761 7977
imp 7978 89
imp 7965 7979
imp 7980 89
= 117 229
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 227 7986
imp 7987 89
= 454 279
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 277 7993
imp 7994 89
imp 2971 7995
= 454 293
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 292 8001
imp 8002 89
imp 2973 8003
imp 8004 89
imp 7996 8005
imp 8006 89
imp 7005 8007
imp 5547 8008
all 8009
all 8010
= 117 7909
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 7908 8016
imp 8017 89
imp 8018 89
imp 8011 8019
imp 8020 89
imp 8021 89
imp 7988 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
spec 7962 5 1648
spec 8025 1 1648
= 221 7582
imp 8030 89
all 8031
imp 8032 89
+ 7587 0
= 132 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
= 221 874
imp 8042 89
all 8043
imp 8044 89
= 221 1108
imp 8046 89
all 8047
imp 8048 89
* 51 132
s 8050
= 7 8051
imp 8052 89
all 8053
imp 8054 89
* 1 8051
+ 8056 5
= 454 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8055 8062
imp 8063 89
imp 8064 7578
imp 8049 8065
spec 7855 0 1648
spec 8066 0 8067
spec 325 454 1648
mp 8045 8068 8069
mp 8041 8070 1648
mp 236 1648 8071
= 5 604
imp 8073 89
* 271 454
s 8075
= 270 8076
imp 8077 89
all 8078
imp 8079 89
* 1 8076
+ 8081 6
= 256 8082
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
imp 8080 8087
imp 8088 89
+ 271 1
= 8090 1556
imp 8091 89
all 8092
imp 8093 89
= 916 1521
imp 8095 89
all 8096
imp 8097 89
* 915 256
s 8099
= 7 8100
imp 8101 89
all 8102
imp 8103 89
* 1 8100
+ 8105 5
= 604 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
* 915 132
s 8114
= 7 8115
imp 8116 89
all 8117
imp 8118 89
* 1 8115
+ 8120 5
= 454 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8119 8126
imp 8127 89
imp 8113 8128
imp 8098 8129
imp 784 7852
imp 7932 8131
all 8132
spec 8133 6 1648
spec 8130 198 8134
= 916 6
imp 8136 89
all 8137
imp 8138 89
imp 4203 8139
spec 180 6 1648
spec 8140 604 8141
mp 1262 8142 1648
mp 8094 8135 8143
imp 1305 8089
= 7 8076
imp 8146 89
all 8147
imp 8148 89
+ 8081 5
= 256 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 1307 8157
imp 8158 89
imp 8145 8159
= 750 808
imp 8161 89
all 8162
imp 8163 89
* 388 256
s 8165
= 7 8166
imp 8167 89
all 8168
imp 8169 89
* 1 8166
+ 8171 5
= 604 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8170 8177
imp 8178 89
imp 2969 1059
all 8180
= 270 8100
imp 8182 89
all 8183
imp 8184 89
+ 8105 6
= 604 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8185 8191
imp 8192 89
imp 8181 8193
imp 8181 89
imp 8195 8113
imp 8196 89
imp 8194 8197
imp 8198 89
imp 8179 8199
imp 8164 8200
* 271 604
s 8202
= 270 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 6
= 775 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
imp 1509 8216
= 7 8203
imp 8218 89
all 8219
imp 8220 89
+ 8208 5
= 775 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8221 8227
imp 8228 89
imp 1511 8229
imp 8230 89
imp 8217 8231
imp 8232 89
imp 784 8233
imp 1552 8234
all 8235
spec 8236 5 1648
spec 8201 1 8237
mp 1262 8238 1648
all 8133
= 174 2354
imp 8241 89
all 8242
imp 8243 89
imp 8244 818
all 8245
all 8246
= 750 1521
imp 8248 89
all 8249
imp 8250 89
imp 709 8179
imp 8251 8252
imp 8247 8253
= 174 2459
imp 8255 89
all 8256
imp 8257 89
* 173 808
s 8259
= 7 8260
imp 8261 89
all 8262
imp 8263 89
* 1 8260
+ 8265 5
= 1299 8266
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 8264 8271
imp 8272 89
imp 8273 784
imp 8258 8274
all 8275
all 8276
imp 7852 784
imp 7932 8278
imp 8277 8279
all 8280
* 173 1299
s 8282
= 7 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 5
= 1498 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
imp 8296 817
imp 597 8297
all 8298
all 8299
imp 613 817
imp 825 8301
imp 8300 8302
all 8303
all 8304
* 173 1498
s 8306
= 7 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 5
= 1503 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
= 1299 606
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 603 8325
imp 8326 89
imp 8320 8327
imp 597 8328
all 8329
all 8330
= 775 728
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 726 8336
imp 8337 89
imp 8338 8273
imp 825 8339
imp 8331 8340
all 8341
all 8342
all 8343
* 173 1503
s 8345
= 7 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 5
= 1726 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
imp 8359 613
imp 597 8360
all 8361
all 8362
imp 832 8296
imp 825 8364
imp 8363 8365
all 8366
all 8367
all 8368
all 8369
= 1826 810
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 807 8375
imp 8376 89
imp 8377 613
imp 597 8378
all 8379
all 8380
= 1503 606
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 603 8386
imp 8387 89
imp 832 8388
imp 825 8389
imp 8381 8390
all 8391
all 8392
all 8393
all 8394
all 8395
spec 841 454 1648
spec 8396 132 8397
spec 8370 117 8398
spec 8344 17 8399
spec 8305 1108 8400
spec 8281 5 8401
spec 8254 1 8402
mp 8240 8403 1648
mp 5487 8404 1648
mp 255 8405 1648
mp 7852 8239 8406
mp 8145 1648 1648
intro 8408
intro 8409
mp 8160 8407 8410
intro 8411
dne 8412
mp 1305 8413 1648
mp 8089 8144 8414
intro 8415
mp 1306 1648 8416
spec 8130 1 8134
mp 8094 8418 8143
mp 8158 1648 1648
intro 8420
intro 8421
mp 8160 8407 8422
intro 8423
dne 8424
mp 1307 8425 1648
mp 8157 8419 8426
intro 8427
mp 1308 8417 8428
intro 8429
intro 8430
= 25 775
imp 8432 89
all 8433
imp 8434 89
imp 3399 89
imp 8436 4203
imp 126 8437
spec 215 5 1648
spec 8438 604 8439
= 750 6
imp 8441 89
all 8442
imp 8443 89
imp 8444 126
spec 357 5 1648
spec 8445 604 8446
mp 5487 8447 1648
mp 8435 8440 8448
mp 8074 8449 1648
mp 1262 8431 8450
mp 1311 1648 8451
intro 8452
imp 2969 1189
all 8454
* 269 132
s 8456
= 8090 8457
imp 8458 89
all 8459
imp 8460 89
* 1 8457
+ 8462 173
= 454 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 8461 8468
imp 8469 89
imp 8455 8470
imp 8455 89
= 174 8457
imp 8473 89
all 8474
imp 8475 89
+ 8462 17
= 454 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8472 8484
imp 8485 89
imp 8471 8486
imp 8487 89
subst 3578 5 604 1648 3580
imp 1303 265
imp 2969 8490
all 8491
s 1521
* 8493 132
s 8494
= 270 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 6
= 454 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
imp 8492 8508
imp 8492 89
= 7 8495
imp 8511 89
all 8512
imp 8513 89
+ 8500 5
= 454 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
imp 8514 8520
imp 8521 89
imp 8510 8522
imp 8523 89
imp 8509 8524
imp 8525 89
* 1556 117
s 8527
= 7 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 5
= 132 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
= 2181 8528
imp 8542 89
all 8543
imp 8544 89
+ 8533 604
= 132 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 8545 8551
imp 8552 89
+ 1556 1
* 1521 132
s 8555
= 8554 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 775
= 454 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
= 7 8556
imp 8570 89
all 8571
imp 8572 89
+ 8561 5
= 454 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8573 8579
imp 8580 89
= 604 1
imp 8581 8582
imp 8569 8583
* 1871 454
s 8585
= 174 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 17
= 256 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
= 7 8586
imp 8600 89
all 8601
imp 8602 89
+ 8591 5
= 256 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 109
imp 8599 8612
all 8613
= 174 8166
imp 8615 89
all 8616
imp 8617 89
+ 8171 17
= 604 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
imp 8179 109
imp 8626 8627
all 8628
all 8629
= 775 548
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 546 8635
imp 8636 89
= 775 702
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 701 8642
imp 8643 89
imp 8644 109
imp 8637 8645
all 8646
all 8647
all 8648
spec 715 117 1648
spec 8649 17 8650
spec 8630 604 8651
spec 8614 256 8652
spec 8584 1 8653
* 1556 454
s 8655
= 2181 8656
imp 8657 89
all 8658
imp 8659 89
* 1 8656
+ 8661 604
= 256 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
= 8554 1556
imp 8670 89
all 8671
imp 8672 89
+ 1521 1
= 8674 1521
imp 8675 89
all 8676
imp 8677 89
* 1521 256
s 8679
= 7 8680
imp 8681 89
all 8682
imp 8683 89
* 1 8680
+ 8685 5
= 604 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8684 8691
imp 8692 89
imp 8693 8581
imp 8678 8694
spec 8133 604 1648
spec 8695 256 8696
spec 97 1108 1648
mp 8673 8697 8698
mp 8669 8699 1648
mp 8553 8654 8700
= 174 511
imp 8702 89
all 8703
imp 8704 89
* 1 511
+ 8706 17
= 454 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
subst 8714 5 604 1648 1648
mp 8541 8701 8715
subst 8526 256 1 8716 1648
subst 8488 604 5 8489 8717
mp 1311 1648 8718
intro 8719
mp 8074 8453 8720
intro 8721
dne 8722
intro 8723
intro 8724
gen 8725
gen 8726
mp 6481 1648 8727
mp 7827 8728 1648
intro 8729
mp 7830 8072 8730
intro 8731
mp 7833 8029 8732
intro 8733
mp 8027 8028 8734
intro 8735
intro 8736
intro 1648
mp 7965 1648 8738
mp 6759 1648 1648
intro 8740
dne 8741
intro 8742
mp 7978 8739 8743
intro 8744
mp 7981 8737 8745
intro 8746
mp 7856 1648 1648
intro 8748
intro 8749
mp 7858 1648 8750
intro 8751
dne 8752
mp 7856 8747 8753
intro 8754
mp 7827 1648 1648
intro 8756
intro 8757
mp 7858 1648 8758
intro 8759
dne 8760
mp 7827 8755 8761
intro 8762
mp 7859 8763 1648
mp 7964 1648 8764
intro 8765
gen 8766
mp 7861 1648 8767
intro 8768
dne 8769
mp 7928 1648 8770
intro 8771
gen 8772
mp 7864 7903 8773
intro 8774
dne 8775
intro 8776
mp 764 1648 1648
intro 8778
intro 8779
mp 860 1648 8780
intro 8781
dne 8782
mp 764 8777 8783
intro 8784
mp 858 1648 1648
intro 8786
intro 8787
mp 860 1648 8788
intro 8789
dne 8790
mp 858 8785 8791
intro 8792
mp 861 1648 1648
intro 8794
intro 8795
mp 863 1648 8796
intro 8797
dne 8798
mp 861 8793 8799
intro 8800
mp 863 1648 7530
intro 8802
dne 8803
mp 236 8801 8804
intro 8805
mp 864 8806 1648
mp 7839 1648 8807
intro 8808
gen 8809
mp 866 1648 8810
intro 8811
dne 8812
mp 6478 1648 8813
intro 8814
gen 8815
mp 869 1648 8816
intro 8817
dne 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
mp 945 7814 8824
intro 8825
imp 7977 89
imp 6481 8827
imp 8828 89
imp 8829 89
imp 236 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 7977 7857
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
spec 7877 17 7902
= 2117 5553
imp 8847 89
all 8848
imp 8849 89
+ 5558 256
= 17 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8850 8856
imp 8857 89
imp 8858 89
imp 6521 8859
imp 8860 89
imp 8861 89
imp 236 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
= 2181 7939
imp 8871 89
all 8872
imp 8873 89
+ 7944 604
= 17 8875
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 8874 8880
imp 8881 89
imp 8882 89
imp 7935 8883
imp 8884 89
imp 8885 89
imp 236 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
= 117 8851
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8850 8899
imp 8900 89
imp 8901 89
imp 8011 8902
imp 8903 89
imp 8904 89
imp 7988 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
spec 8892 5 1648
spec 8908 1 1648
mp 7977 8728 1648
intro 8913
mp 8829 8072 8914
intro 8915
mp 8832 8912 8916
intro 8917
mp 8910 8911 8918
intro 8919
intro 8920
mp 7965 1648 8743
mp 7978 8922 8738
intro 8923
mp 7981 8921 8924
intro 8925
mp 8839 1648 8750
intro 8927
dne 8928
mp 7856 8926 8929
intro 8930
mp 7977 1648 1648
intro 8932
intro 8933
mp 8839 1648 8934
intro 8935
dne 8936
mp 7977 8931 8937
intro 8938
mp 8840 8939 1648
mp 8894 1648 8940
intro 8941
gen 8942
mp 8842 1648 8943
intro 8944
dne 8945
mp 8870 1648 8946
intro 8947
gen 8948
mp 8845 8846 8949
intro 8950
dne 8951
intro 8952
mp 764 8953 8783
intro 8954
mp 858 8955 8791
intro 8956
mp 861 8957 8799
intro 8958
mp 236 8959 8804
intro 8960
mp 864 8961 1648
mp 8838 1648 8962
intro 8963
gen 8964
mp 866 1648 8965
intro 8966
dne 8967
mp 6627 1648 8968
intro 8969
gen 8970
mp 869 1648 8971
intro 8972
dne 8973
intro 8974
intro 8975
gen 8976
gen 8977
gen 8978
mp 914 8826 8979
intro 8980
* 388 604
s 8982
= 7 8983
imp 8984 89
all 8985
imp 8986 89
* 1 8983
+ 8988 5
= 775 8989
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
imp 8987 8994
imp 8995 89
imp 8996 89
all 8997
imp 817 89
all 8999
imp 9000 89
= 1299 248
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 246 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
all 9011
spec 425 256 1648
spec 9012 454 9013
spec 9001 5 9014
= 174 8983
imp 9016 89
all 9017
imp 9018 89
+ 8988 17
= 775 9020
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
imp 9019 9025
imp 9026 89
* 646 775
s 9028
= 7 9029
imp 9030 89
all 9031
imp 9032 89
* 1 9029
+ 9034 5
= 808 9035
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 9033 9040
imp 9041 89
* 646 256
s 9043
= 174 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 17
= 604 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
= 7 9044
imp 9058 89
all 9059
imp 9060 89
+ 9049 5
= 604 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9061 9067
imp 9068 89
imp 9069 109
imp 9057 9070
* 648 604
s 9072
= 174 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 17
= 775 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
= 7 9073
imp 9087 89
all 9088
imp 9089 89
+ 9078 5
= 775 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9090 9096
imp 9097 89
imp 9098 109
imp 9086 9099
all 9100
* 388 775
s 9102
= 174 9103
imp 9104 89
all 9105
imp 9106 89
* 1 9103
+ 9108 17
= 808 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
imp 9107 9114
imp 9115 89
= 7 9103
imp 9117 89
all 9118
imp 9119 89
+ 9108 5
= 808 9121
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 9120 9126
imp 9127 89
imp 9128 109
imp 9116 9129
all 9130
all 9131
= 1299 548
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
imp 546 9137
imp 9138 89
= 1299 702
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 701 9144
imp 9145 89
imp 9146 109
imp 9139 9147
all 9148
all 9149
all 9150
spec 715 454 1648
spec 9151 132 9152
spec 9132 17 9153
spec 9101 1 9154
spec 9071 5 9155
= 750 132
imp 9157 89
all 9158
imp 9159 89
= 647 454
imp 9161 89
all 9162
imp 9163 89
imp 9042 9069
imp 9164 9165
imp 768 8274
all 9167
spec 9168 17 1648
spec 9166 1 9169
mp 9160 9170 1648
mp 8996 9171 1648
mp 7159 9156 9172
mp 7375 9173 1648
subst 9042 1 5 9174 1648
mp 9027 1648 9175
intro 9176
gen 9177
mp 8998 9015 9178
intro 9179
dne 9180
intro 9181
intro 9182
intro 9183
gen 9184
gen 9185
gen 9186
gen 9187
gen 9188
gen 9189
gen 9190
mp 842 8981 9191
intro 9192
imp 453 373
imp 334 9194
all 9195
+ 3097 1
= 9197 5
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
imp 9196 9202
imp 9203 89
imp 9204 89
imp 334 9205
imp 9206 89
imp 9207 89
all 9208
+ 4888 1
= 9210 5
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 376 9215
imp 9216 89
imp 9217 89
imp 334 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
spec 386 118 1648
spec 9223 5 9224
imp 817 255
imp 1015 9226
all 9227
all 9228
imp 9229 89
imp 1089 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 784 735
imp 768 9239
all 9240
all 9241
imp 9242 89
all 9243
= 8 454
imp 9245 89
all 9246
imp 9247 89
imp 9248 373
imp 334 9249
all 9250
imp 817 735
imp 1015 9252
all 9253
all 9254
imp 9255 89
all 9256
imp 9257 89
imp 2061 9258
imp 9251 9259
imp 334 9260
imp 8273 735
imp 597 9262
all 9263
all 9264
imp 9265 89
all 9266
imp 9267 89
imp 2131 9268
imp 376 9269
imp 334 9270
all 9271
= 1498 606
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 603 9277
imp 9278 89
imp 9279 735
imp 597 9280
all 9281
all 9282
imp 9283 89
all 9284
imp 9285 89
imp 7242 9286
imp 376 9287
imp 334 9288
all 9289
all 9290
spec 748 132 1648
spec 9291 117 9292
spec 9272 17 9293
spec 9261 1 9294
mp 334 9295 1648
mp 9196 9296 1648
= 2043 3097
imp 9298 89
all 9299
imp 9300 89
= 2048 4888
imp 9302 89
all 9303
imp 9304 89
imp 9214 2061
imp 9305 9306
spec 2134 2702 2135
spec 9307 1 9308
= 2702 2702
spec 9299 5 1648
refl 2702
law 9312
mp 9310 9311 9313
intro 9314
mp 9301 9309 9315
mp 9201 9316 1648
mp 3096 9297 9317
imp 8273 255
imp 1262 9319
all 9320
all 9321
imp 9322 89
imp 3414 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
* 648 117
s 9332
= 647 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 132
= 5 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
= 132 7845
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 7843 9351
imp 9352 89
= 117 7845
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 7843 9358
imp 9359 89
imp 9353 9360
imp 1015 9361
all 9362
all 9363
imp 9364 89
imp 9346 9365
imp 9366 89
imp 9367 89
all 9368
imp 9248 264
imp 334 9370
all 9371
= 8 256
imp 9373 89
all 9374
imp 9375 89
imp 9376 583
imp 334 9377
all 9378
* 874 132
s 9380
= 174 9381
imp 9382 89
all 9383
imp 9384 89
* 1 9381
+ 9386 17
= 5 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9385 9392
imp 9393 89
= 454 606
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
imp 603 9399
imp 9400 89
imp 9401 620
imp 1262 9402
all 9403
all 9404
imp 9405 89
imp 9394 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 369 9411
imp 9379 9412
imp 579 9413
imp 369 458
imp 334 9415
all 9416
= 5 7368
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 7367 9422
imp 9423 89
= 256 777
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 774 9429
imp 9430 89
= 117 777
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 774 9436
imp 9437 89
imp 9431 9438
imp 597 9439
all 9440
all 9441
imp 9442 89
imp 9424 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 453 9448
imp 9417 9449
imp 449 9450
all 9451
spec 636 1 1648
spec 635 5 9453
spec 9452 117 9454
spec 9414 17 9455
mp 330 9456 1648
mp 9372 9457 1648
= 9210 17
imp 9459 89
all 9460
imp 9461 89
= 118 4888
imp 9463 89
all 9464
imp 9465 89
= 133 5645
imp 9467 89
all 9468
imp 9469 89
+ 5645 1
= 9471 5
imp 9472 89
all 9473
imp 9474 89
imp 9475 720
imp 9470 9476
all 4171
spec 130 17 1648
spec 9478 3097 9479
spec 9477 5 9480
+ 17 454
= 9482 3097
spec 9464 454 1648
spec 2745 454 2746
mp 9483 9484 9485
intro 9486
mp 9466 9481 9487
mp 9462 9488 1648
mp 122 9458 9489
= 2117 3115
imp 9491 89
all 9492
imp 9493 89
+ 3120 256
= 17 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9494 9500
imp 9501 89
imp 8296 255
imp 3110 9503
all 9504
all 9505
imp 9506 89
imp 9502 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
spec 9513 1 1648
imp 817 9360
imp 1015 9517
all 9518
all 9519
imp 9520 89
imp 9346 9521
imp 9522 89
spec 9326 17 1648
mp 9346 1648 1648
= 454 8172
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 8170 9530
imp 9531 89
= 132 8172
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 8170 9537
imp 9538 89
imp 9532 9539
imp 7238 9540
= 454 777
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 774 9546
imp 9547 89
imp 9431 9548
imp 3110 9549
all 9550
spec 9551 5 1648
spec 9541 1 9552
mp 1015 9553 1648
* 388 808
s 9555
= 7 9556
imp 9557 89
all 9558
imp 9559 89
* 1 9556
+ 9561 5
= 1299 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9560 9567
imp 9568 89
imp 9569 9532
imp 7238 9570
imp 8296 9431
imp 3110 9572
all 9573
spec 9574 5 1648
spec 9571 1 9575
mp 1015 9576 1648
mp 817 9577 1648
mp 9353 9554 9578
intro 9579
intro 9580
gen 9581
gen 9582
mp 9520 9525 9583
intro 9584
mp 9523 9524 9585
intro 9586
mp 9328 9516 9587
intro 9588
intro 9589
mp 9364 1648 1648
intro 9591
intro 9592
mp 9366 1648 9593
intro 9594
dne 9595
mp 9364 9590 9596
intro 9597
intro 9525
intro 9599
mp 9366 1648 9600
intro 9601
dne 9602
mp 9346 9598 9603
intro 9604
mp 9367 9605 1648
mp 9515 1648 9606
intro 9607
gen 9608
mp 9369 9490 9609
intro 9610
dne 9611
mp 9331 1648 9612
intro 9613
gen 9614
mp 9244 9318 9615
intro 9616
dne 9617
intro 9618
mp 9201 1648 1648
intro 9620
intro 9621
mp 9203 1648 9622
intro 9623
dne 9624
mp 9201 9619 9625
intro 9626
mp 9196 1648 1648
intro 9628
intro 9629
mp 9203 1648 9630
intro 9631
dne 9632
mp 9196 9627 9633
intro 9634
mp 9204 1648 1648
intro 9636
intro 9637
mp 9206 1648 9638
intro 9639
dne 9640
mp 9204 9635 9641
intro 9642
mp 334 1648 1648
intro 9644
intro 9645
mp 9206 1648 9646
intro 9647
dne 9648
mp 334 9643 9649
intro 9650
mp 9207 9651 1648
mp 9238 1648 9652
intro 9653
gen 9654
mp 9209 9225 9655
intro 9656
dne 9657
gen 9658
gen 9659
gen 9660
gen 9661
mp 801 9193 9662
intro 9663
imp 784 9360
imp 2696 9665
all 9666
all 9667
imp 9668 89
all 9669
imp 9670 89
imp 369 9671
all 9672
= 25 17
imp 9674 89
all 9675
imp 9676 89
spec 9672 5 1648
spec 97 5 1648
mp 9677 9678 9679
intro 9680
= 174 646
imp 9682 89
all 9683
imp 9684 89
imp 9685 9665
all 9686
all 9687
imp 9688 89
all 9689
imp 9690 89
imp 509 9691
imp 9672 9692
all 9693
= 2 17
imp 9695 89
all 9696
imp 9697 89
imp 240 736
all 9699
all 9700
imp 9701 89
all 9702
imp 9703 89
imp 9698 9704
ind 9672
= 0 248
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 246 9711
imp 9712 89
imp 7852 9713
imp 240 9714
all 9715
all 9716
spec 9702 0 1648
= 174 17
imp 9719 89
all 9720
imp 9721 89
spec 186 5 1648
= 750 0
imp 9724 89
all 9725
imp 9726 89
imp 102 4203
imp 9727 9728
spec 7255 0 7256
spec 9729 5 9730
mp 240 9731 1648
spec 102 5 1648
mp 9698 9732 9733
mp 9722 9723 9734
intro 9735
dne 9736
intro 9737
intro 9738
gen 9739
gen 9740
mp 9717 9718 9741
intro 9742
intro 9743
mp 9705 9706 9744
mp 369 1648 1648
= 174 648
imp 9747 89
all 9748
imp 9749 89
imp 817 620
imp 9750 9751
all 9752
all 9753
imp 9754 89
all 9755
imp 9756 89
imp 8179 89
all 9758
imp 784 89
all 9760
imp 9761 89
= 808 248
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 246 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
all 9772
spec 425 454 1648
spec 9773 132 9774
spec 9762 5 9775
imp 8273 9438
imp 878 9777
all 9778
all 9779
imp 9780 89
all 9781
imp 9782 89
* 646 454
s 9784
= 174 9785
imp 9786 89
all 9787
imp 9788 89
* 1 9785
+ 9790 17
= 5 9791
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
imp 9789 9796
imp 9797 89
imp 9548 9438
imp 768 9799
all 9800
all 9801
imp 9802 89
imp 9798 9803
imp 9804 89
imp 9805 89
all 9806
= 221 454
imp 9808 89
all 9809
imp 9810 89
imp 9248 260
imp 334 9812
all 9813
* 648 256
s 9815
= 174 9816
imp 9817 89
all 9818
imp 9819 89
* 1 9816
+ 9821 17
= 5 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9820 9827
imp 9828 89
= 256 810
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 807 9834
imp 9835 89
= 117 810
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 807 9841
imp 9842 89
imp 9836 9843
imp 1015 9844
all 9845
all 9846
imp 9847 89
imp 9829 9848
imp 9849 89
imp 9850 89
all 9851
imp 9852 89
imp 9248 9853
imp 9814 9854
imp 9811 9855
= 221 256
imp 9857 89
all 9858
imp 9859 89
imp 369 954
imp 334 9861
all 9862
= 5 9020
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9019 9868
imp 9869 89
= 604 8266
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 8264 9875
imp 9876 89
= 117 8266
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 8264 9882
imp 9883 89
imp 9877 9884
imp 597 9885
all 9886
all 9887
imp 9888 89
imp 9870 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9376 9894
imp 9863 9895
imp 9860 9896
all 9897
= 775 606
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 603 9903
imp 9904 89
imp 9905 620
imp 597 9906
all 9907
all 9908
imp 9909 89
imp 593 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 369 9915
imp 586 9916
imp 579 9917
all 9918
all 9919
spec 636 5 1648
spec 9920 117 9921
spec 9898 17 9922
spec 9856 1 9923
mp 449 9924 1648
= 8 604
imp 9926 89
all 9927
imp 9928 89
imp 9929 260
imp 334 9930
spec 9931 1 1648
mp 334 9932 1648
= 133 256
imp 9934 89
all 9935
imp 9936 89
= 25 454
imp 9938 89
all 9939
imp 9940 89
imp 3096 113
imp 9941 9942
spec 129 117 4090
spec 9943 454 9944
mp 453 9945 1648
mp 9937 9946 1648
mp 9376 9933 9947
intro 9948
intro 9949
gen 9950
mp 461 9925 9951
= 2053 132
imp 9953 89
all 9954
imp 9955 89
imp 7242 113
imp 8435 9957
spec 129 256 4090
spec 9958 117 9959
* 646 604
s 9961
= 7 9962
imp 9963 89
all 9964
imp 9965 89
* 1 9962
+ 9967 5
= 775 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9966 9973
imp 9974 89
= 8 775
imp 9976 89
all 9977
imp 9978 89
imp 9975 9979
= 8 808
imp 9981 89
all 9982
imp 9983 89
imp 817 9984
all 9985
= 8 1299
imp 9987 89
all 9988
imp 9989 89
imp 9008 9990
all 9991
all 9992
spec 641 256 1648
spec 9993 454 9994
spec 9986 17 9995
spec 9980 1 9996
mp 8179 9997 1648
mp 9929 9960 9998
mp 9956 9999 1648
mp 453 9952 10000
imp 8296 9843
imp 1112 10002
all 10003
all 10004
imp 10005 89
all 10006
imp 10007 89
spec 10006 1 1648
= 5 454
imp 10010 89
= 750 604
imp 10012 89
all 10013
imp 10014 89
= 256 9121
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 9120 10020
imp 10021 89
= 132 9121
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 9120 10027
imp 10028 89
imp 10022 10029
imp 10015 10030
= 454 8266
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 8264 10036
imp 10037 89
imp 9877 10038
imp 1262 10039
all 10040
spec 10041 5 1648
spec 10031 1 10042
mp 768 10043 1648
* 388 1299
s 10045
= 7 10046
imp 10047 89
all 10048
imp 10049 89
* 1 10046
+ 10051 5
= 1498 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 10050 10057
imp 10058 89
imp 10059 10022
imp 10015 10060
imp 8320 9877
imp 1262 10062
all 10063
spec 10064 5 1648
spec 10061 1 10065
mp 768 10066 1648
mp 8273 10067 1648
mp 9548 10044 10068
intro 10069
= 25 256
imp 10071 89
all 10072
imp 10073 89
spec 8438 454 8439
spec 8445 454 8446
mp 878 10076 1648
mp 10074 10075 10077
mp 10011 10078 1648
mp 768 10070 10079
mp 9438 1648 10080
intro 10081
* 6 775
s 10083
= 174 10084
imp 10085 89
all 10086
imp 10087 89
* 1 10084
+ 10089 17
= 132 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10088 10095
imp 10096 89
subst 3578 5 454 1648 3580
* 874 808
s 10099
= 7 10100
imp 10101 89
all 10102
imp 10103 89
* 1 10100
+ 10105 5
= 1299 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10104 10111
imp 10112 89
* 1108 775
s 10114
= 7 10115
imp 10116 89
all 10117
imp 10118 89
* 1 10115
+ 10120 5
= 132 10121
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
imp 10119 10126
imp 10127 89
= 647 10100
imp 10129 89
all 10130
imp 10131 89
+ 10105 132
= 1299 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
* 1108 1299
s 10141
= 1520 10142
imp 10143 89
all 10144
imp 10145 89
* 1 10142
+ 10147 454
= 1498 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10146 10153
imp 10154 89
= 7 10142
imp 10156 89
all 10157
imp 10158 89
+ 10147 5
= 1498 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10159 10165
imp 10166 89
imp 10167 2612
imp 10155 10168
* 1556 1498
s 10170
= 174 10171
imp 10172 89
all 10173
imp 10174 89
* 1 10171
+ 10176 17
= 1503 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10175 10182
imp 10183 89
= 7 10171
imp 10185 89
all 10186
imp 10187 89
+ 10176 5
= 1503 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10188 10194
imp 10195 89
imp 10196 109
imp 10184 10197
all 10198
* 388 1503
s 10200
= 174 10201
imp 10202 89
all 10203
imp 10204 89
* 1 10201
+ 10206 17
= 1726 10207
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 10205 10212
imp 10213 89
= 7 10201
imp 10215 89
all 10216
imp 10217 89
+ 10206 5
= 1726 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 109
imp 10214 10227
all 10228
all 10229
= 1826 548
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
imp 546 10235
imp 10236 89
= 1826 702
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 701 10242
imp 10243 89
imp 10244 109
imp 10237 10245
all 10246
all 10247
all 10248
spec 715 808 1648
spec 10249 775 10250
spec 10230 454 10251
spec 10199 117 10252
spec 10169 1 10253
mp 10140 10254 1648
mp 10113 10255 1648
subst 10128 117 1 10256 1648
intro 10257
* 6 1299
s 10259
= 174 10260
imp 10261 89
all 10262
imp 10263 89
* 1 10260
+ 10265 17
= 1498 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10264 10271
imp 10272 89
= 1 256
refl 454
law 10275
subst 10274 454 5 10098 10276
subst 10273 5 454 10277 1648
mp 10113 10258 10278
subst 10097 454 5 10098 10279
mp 9438 1648 10280
intro 10281
mp 10011 10082 10282
intro 10283
dne 10284
intro 10285
intro 10286
gen 10287
gen 10288
mp 9780 10009 10289
intro 10290
intro 10291
mp 9802 1648 1648
intro 10293
intro 10294
mp 9804 1648 10295
intro 10296
dne 10297
mp 9802 10292 10298
intro 10299
mp 9798 1648 1648
intro 10301
intro 10302
mp 9804 1648 10303
intro 10304
dne 10305
mp 9798 10300 10306
intro 10307
mp 9805 10308 1648
mp 10008 1648 10309
intro 10310
gen 10311
mp 9807 10001 10312
intro 10313
dne 10314
mp 9783 1648 10315
intro 10316
gen 10317
mp 9759 9776 10318
intro 10319
dne 10320
mp 9757 1648 10321
intro 10322
gen 10323
mp 9670 9746 10324
intro 10325
dne 10326
intro 10327
= 25 173
imp 10329 89
all 10330
imp 10331 89
imp 191 113
imp 10332 10333
spec 129 198 4090
spec 10334 17 10335
mp 107 10336 4183
mp 509 10337 1648
mp 369 10328 10338
intro 10339
intro 10340
gen 10341
mp 9694 9745 10342
mp 9673 9681 10343
intro 10344
intro 10345
intro 10346
gen 10347
gen 10348
gen 10349
gen 10350
mp 749 9664 10351
intro 10352
+ 556 5
= 10354 454
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 701 10359
imp 10360 89
+ 556 17
= 10362 454
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 546 10367
imp 10368 89
= 750 9785
imp 10370 89
all 10371
imp 10372 89
* 9785 1
+ 10374 117
= 10375 256
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10373 10380
imp 10381 89
= 7 9785
imp 10383 89
all 10384
imp 10385 89
+ 10374 5
= 10387 256
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10386 10392
imp 10393 89
imp 10394 3399
imp 10382 10395
* 9816 1
+ 10397 17
= 10398 604
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 9820 10403
imp 10404 89
= 7 9816
imp 10406 89
all 10407
imp 10408 89
+ 10397 5
= 10410 604
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10409 10415
imp 10416 89
imp 10417 109
imp 10405 10418
all 10419
= 672 775
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 671 10425
imp 10426 89
= 394 775
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 392 10432
imp 10433 89
imp 10434 109
imp 10427 10435
all 10436
all 10437
spec 691 132 1648
spec 10438 241 10439
spec 10420 5 10440
spec 10396 1 10441
+ 9790 5
= 256 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 10386 10448
imp 10449 89
imp 10450 10394
* 599 1
+ 10452 5
= 10453 604
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 603 10458
imp 10459 89
imp 613 10460
all 10461
= 775 248
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 246 10467
imp 10468 89
= 408 775
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 246 10474
imp 10475 89
imp 10469 10476
all 10477
all 10478
spec 696 132 1648
spec 10479 117 10480
spec 10462 17 10481
spec 10451 5 10482
mp 555 10483 1648
mp 10369 10442 10484
spec 10451 1 10482
mp 709 10486 1648
mp 10361 10485 10487
intro 10488
intro 10489
gen 10490
gen 10491
gen 10492
gen 10493
gen 10494
mp 716 10353 10495
intro 10496
mp 246 1648 1648
intro 10498
intro 10499
mp 254 1648 10500
intro 10501
dne 10502
mp 246 1648 10503
mp 252 1648 1648
intro 10505
intro 10506
mp 254 1648 10507
intro 10508
dne 10509
spec 10364 1 1648
* 514 5
+ 10512 17
= 10513 1
= 1 454
refl 132
law 10516
subst 10515 132 248 1648 10517
= 10513 42
= 556 547
spec 66 242 1648
spec 10520 1 10521
refl 408
law 10523
subst 10519 407 247 10522 10524
subst 10514 248 132 10518 10525
mp 409 10511 10526
intro 10527
mp 10366 1648 10528
intro 10529
gen 10530
mp 251 10510 10531
intro 10532
dne 10533
mp 412 10504 10534
intro 10535
intro 10536
gen 10537
gen 10538
gen 10539
gen 10540
mp 697 10497 10541
intro 10542
imp 658 89
all 10544
+ 653 17
= 654 10546
= 4262 2744
= 132 117
imp 10548 10549
= 3970 13
= 454 5
imp 10551 10552
all 10553
spec 46 117 1648
spec 10554 17 10555
spec 10550 653 10556
+ 6982 132
= 10558 1
= 256 1
* 648 1
+ 10561 117
+ 6982 117
= 10562 10563
imp 369 3399
imp 126 10565
spec 219 5 1648
spec 10566 1 10567
= 750 648
imp 10569 89
all 10570
imp 10571 89
= 647 874
imp 10573 89
all 10574
imp 10575 89
+ 1032 117
= 10577 256
+ 10561 132
= 10579 256
imp 10580 209
imp 10578 10581
imp 10576 10582
= 1520 1108
imp 10584 89
all 10585
imp 10586 89
+ 1266 132
= 10588 604
* 874 1
+ 10590 454
= 10591 604
imp 10592 209
imp 10589 10593
imp 10587 10594
all 10595
= 2117 1556
imp 10597 89
all 10598
imp 10599 89
+ 3114 454
= 10601 775
* 1108 1
+ 10603 17
= 10604 775
imp 10605 209
imp 10602 10606
imp 10600 10607
all 10608
all 10609
= 647 1521
imp 10611 89
all 10612
imp 10613 89
+ 1557 117
= 10615 808
* 1556 1
+ 10617 17
= 10618 808
imp 10619 209
imp 10616 10620
imp 10614 10621
all 10622
all 10623
all 10624
= 654 1299
= 657 1299
imp 10627 209
imp 10626 10628
imp 652 10629
all 10630
all 10631
all 10632
all 10633
spec 666 454 1648
spec 10634 132 10635
spec 10625 17 10636
spec 10610 117 10637
spec 10596 1 10638
spec 10583 5 10639
mp 10572 10640 1648
mp 658 10641 1648
mp 655 10642 1648
mp 113 10568 10643
= 1520 874
imp 10645 89
all 10646
imp 10647 89
= 10558 256
= 10562 256
imp 10650 369
imp 10649 10651
imp 10648 10652
= 2117 1108
imp 10654 89
all 10655
imp 10656 89
+ 1266 454
= 10658 604
+ 10590 132
= 10660 604
imp 10661 209
imp 10659 10662
imp 10657 10663
all 10664
= 2181 1556
imp 10666 89
all 10667
imp 10668 89
+ 3114 256
= 10670 775
imp 10671 10606
imp 10669 10672
all 10673
all 10674
spec 10625 117 10636
spec 10675 17 10676
spec 10665 5 10677
spec 10653 1 10678
mp 652 10679 1648
mp 655 10680 1648
mp 658 10681 1648
mp 209 10644 10682
subst 3578 5 1 10683 3580
subst 1146 1 5 10684 6691
refl 10546
law 10686
subst 10564 5 1 10685 10687
= 1 10577
refl 657
law 10690
subst 10689 657 454 1648 10691
subst 10560 657 10546 10688 10692
subst 10559 454 10546 10693 1648
mp 10547 10557 10694
mp 6801 1648 10695
intro 10696
gen 10697
mp 10545 1648 10698
intro 10699
dne 10700
mp 37 1648 10701
intro 10702
gen 10703
mp 675 1648 10704
intro 10705
dne 10706
intro 10707
mp 683 1648 1648
intro 10709
intro 10710
mp 685 1648 10711
intro 10712
dne 10713
mp 683 10708 10714
intro 10715
mp 392 1648 1648
intro 10717
intro 10718
mp 685 1648 10719
intro 10720
dne 10721
mp 392 10716 10722
intro 10723
mp 686 10724 1648
intro 10725
mp 676 1648 1648
intro 10727
intro 10728
mp 678 1648 10729
intro 10730
dne 10731
mp 676 10726 10732
intro 10733
mp 671 1648 1648
intro 10735
intro 10736
mp 678 1648 10737
intro 10738
dne 10739
mp 671 10734 10740
intro 10741
mp 679 10742 1648
intro 10743
intro 10744
gen 10745
gen 10746
gen 10747
gen 10748
mp 692 10543 10749
intro 10750
s 10558
+ 10752 1
= 10753 10558
imp 10754 89
all 10755
imp 10756 89
spec 186 654 1648
+ 10577 1
= 10759 10558
imp 10760 89
all 10761
imp 10762 89
= 10753 10577
imp 10764 89
all 10765
imp 10766 89
+ 7429 454
s 10768
+ 10769 1
* 874 17
+ 10771 132
= 10770 10772
imp 10773 89
all 10774
imp 10775 89
+ 10772 1
= 10777 5
imp 10778 89
all 10779
imp 10780 89
= 10770 5
imp 10782 89
all 10783
imp 10784 89
imp 10781 10785
imp 10776 10786
* 1108 132
+ 10788 256
s 10789
+ 10790 1
= 10791 17
imp 10792 89
all 10793
imp 10794 89
= 10791 5
imp 10796 89
all 10797
imp 10798 89
imp 113 10799
imp 10795 10800
all 10801
s 654
spec 130 10803 1648
spec 10802 657 10804
spec 10787 654 10805
+ 6982 648
+ 10807 1
= 10808 10577
imp 10809 89
all 10810
imp 10811 89
= 10753 10807
imp 10813 89
all 10814
imp 10815 89
+ 7429 874
= 10770 10817
imp 10818 89
all 10819
imp 10820 89
+ 10817 1
= 10822 5
imp 10823 89
all 10824
imp 10825 89
imp 10826 10785
imp 10821 10827
+ 653 646
spec 10802 10829 10804
spec 10828 657 10830
+ 6982 646
+ 10832 1
= 10833 10807
imp 10834 89
all 10835
imp 10836 89
= 10753 10832
imp 10838 89
all 10839
imp 10840 89
+ 7429 648
= 10770 10842
imp 10843 89
all 10844
imp 10845 89
+ 10842 1
= 10847 5
imp 10848 89
all 10849
imp 10850 89
imp 10851 10785
imp 10846 10852
+ 653 388
spec 10802 10854 10804
spec 10853 10829 10855
= 10803 10854
= 10752 1
imp 10858 10785
spec 115 10803 1648
spec 10859 10854 10860
= 1 10832
addS 653 117
law 10863
refl 10854
law 10865
subst 10862 10854 10803 10864 10866
mp 10857 10861 10867
mp 10841 10856 10868
+ 6982 1
= 10870 6982
imp 10871 89
all 10872
imp 10873 89
+ 7429 1
= 10875 7429
imp 10876 89
all 10877
imp 10878 89
+ 7429 5
= 10847 10880
imp 10881 89
all 10882
imp 10883 89
imp 2591 10884
imp 10879 10885
+ 10788 1
= 10887 10788
imp 10888 89
all 10889
imp 10890 89
+ 10788 17
+ 10892 1
+ 10788 5
= 10893 10894
imp 10895 89
all 10896
imp 10897 89
imp 113 10898
imp 10891 10899
all 10900
+ 8655 1
= 10902 117
imp 10903 89
all 10904
imp 10905 89
+ 8655 17
+ 10907 1
= 10908 140
imp 10909 89
all 10910
imp 10911 89
imp 113 10912
imp 10906 10913
all 10914
all 10915
spec 149 653 1648
spec 10916 653 10917
spec 10901 388 10918
spec 10886 646 10919
spec 97 653 1648
mp 10874 10920 10921
mp 652 10922 1648
mp 10837 10869 10923
mp 10816 10831 10924
+ 1032 1
= 10926 10577
imp 10927 89
all 10928
imp 10929 89
= 10808 1032
imp 10931 89
all 10932
imp 10933 89
= 10822 10771
imp 10935 89
all 10936
imp 10937 89
+ 10771 1
= 10939 5
imp 10940 89
all 10941
imp 10942 89
imp 10943 10826
imp 10938 10944
+ 10788 1108
+ 10946 1
= 10947 17
imp 10948 89
all 10949
imp 10950 89
= 10947 5
imp 10952 89
all 10953
imp 10954 89
imp 113 10955
imp 10951 10956
all 10957
spec 130 10829 1648
spec 10958 656 10959
spec 10945 657 10960
* 648 173
+ 10962 1
= 10963 1032
imp 10964 89
all 10965
imp 10966 89
= 10808 10962
imp 10968 89
all 10969
imp 10970 89
* 874 388
= 10822 10972
imp 10973 89
all 10974
imp 10975 89
+ 10972 1
= 10977 5
imp 10978 89
all 10979
imp 10980 89
imp 10981 10826
imp 10976 10982
* 646 6
spec 10958 10984 10959
spec 10983 656 10985
= 10829 10984
= 10807 1
imp 10988 10826
spec 115 10829 1648
spec 10989 10984 10990
= 1 10962
mulS 646 5
law 10993
refl 10984
law 10995
subst 10992 10984 10829 10994 10996
mp 10987 10991 10997
mp 10971 10986 10998
= 10977 1266
imp 11000 89
all 11001
imp 11002 89
imp 4203 11003
imp 7428 11004
= 2181 1108
imp 11006 89
all 11007
imp 11008 89
* 1108 17
+ 11010 1
= 11011 3114
imp 11012 89
all 11013
imp 11014 89
imp 113 11015
imp 11009 11016
all 11017
= 8554 117
imp 11019 89
all 11020
imp 11021 89
* 1556 17
+ 11023 1
= 11024 153
imp 11025 89
all 11026
imp 11027 89
imp 113 11028
imp 11022 11029
all 11030
all 11031
spec 162 646 1648
spec 11032 646 11033
spec 11018 6 11034
spec 11005 1 11035
mp 7424 11036 7467
mp 191 11037 1648
mp 10967 10999 11038
mp 10934 10961 11039
= 657 657
spec 10928 17 1648
mp 11041 11042 10691
intro 11043
mp 10930 11040 11044
mp 10812 10925 11045
mp 10767 10806 11046
= 657 654
= 10577 1
imp 11049 10781
spec 115 657 1648
spec 11050 654 11051
= 1 10558
refl 654
law 11054
subst 11053 654 454 1648 11055
subst 11049 454 654 11056 1648
mp 11048 11052 11057
mp 10763 11047 11058
mp 10757 10758 11059
intro 11060
imp 209 89
spec 644 1 1648
spec 643 5 11063
mp 11062 11064 1648
mp 191 11061 11065
intro 11066
dne 11067
intro 11068
intro 11069
intro 11070
gen 11071
gen 11072
gen 11073
gen 11074
gen 11075
gen 11076
mp 667 10751 11077
intro 11078
imp 1146 89
spec 215 1 1648
spec 214 5 11081
mp 209 11082 6301
subst 1146 1 5 1648 6691
mp 109 3402 11084
mp 113 1648 11085
intro 11086
mp 11080 11083 11087
intro 11088
gen 11089
gen 11090
mp 645 11079 11091
intro 11092
+ 5 247
= 11094 132
spec 9939 247 1648
* 5 514
+ 17 11097
= 11098 1
spec 2781 247 2782
subst 11099 248 132 10518 11100
mp 11095 11096 11101
intro 11102
mp 9941 1648 11103
intro 11104
gen 11105
mp 251 10510 11106
intro 11107
dne 11108
intro 11109
gen 11110
gen 11111
gen 11112
gen 11113
mp 642 11093 11114
intro 11115
= 7 132
imp 11117 89
all 11118
imp 11119 89
* 6 454
s 11121
* 11122 1
* 9785 17
s 11124
= 11123 11125
imp 11126 89
all 11127
imp 11128 89
imp 11120 11129
all 11130
imp 11131 89
all 11132
imp 209 458
imp 334 11134
all 11135
* 6 256
s 11137
* 11138 1
* 8166 17
s 11140
= 11139 11141
imp 11142 89
all 11143
imp 11144 89
imp 509 11145
all 11146
imp 11147 89
all 11148
imp 11149 89
imp 11136 11150
imp 449 11151
spec 528 17 1648
spec 11152 5 11153
mp 579 11154 1648
mp 586 11155 1648
+ 9790 117
= 5 11157
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 10373 11162
imp 11163 89
imp 784 9438
imp 768 11165
all 11166
all 11167
imp 11168 89
imp 11164 11169
imp 11170 89
imp 11171 89
all 11172
imp 11173 89
s 10512
* 513 454
+ 11176 17
* 11175 11177
+ 454 11178
= 11179 548
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 546 11184
imp 11185 89
* 9816 117
s 11187
* 9815 604
+ 11189 132
* 11188 11190
+ 604 11191
= 11192 606
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 603 11197
imp 11198 89
imp 613 11199
imp 597 11200
all 11201
all 11202
imp 11203 89
imp 11186 11204
imp 11205 89
s 407
* 241 132
+ 11208 5
* 11207 11209
+ 132 11210
spec 11172 11211 1648
= 25 513
imp 11213 89
all 11214
imp 11215 89
imp 126 8444
spec 180 5 1648
spec 11217 241 11218
= 133 513
imp 11220 89
all 11221
imp 11222 89
= 25 132
imp 11224 89
all 11225
imp 11226 89
= 118 454
imp 11228 89
all 11229
imp 11230 89
imp 3096 126
imp 11231 11232
imp 113 720
imp 3650 11234
all 11235
spec 130 5 1648
spec 11236 117 11237
spec 11233 241 11238
mp 11227 11239 1648
+ 8050 1
= 11241 513
imp 11242 89
all 11243
imp 11244 89
= 133 8050
imp 11246 89
all 11247
imp 11248 89
* 51 454
= 2043 11250
imp 11251 89
all 11252
imp 11253 89
+ 11250 1
= 11255 5
imp 11256 89
all 11257
imp 11258 89
imp 11259 3096
imp 11254 11260
spec 4178 7581 4179
spec 11261 241 11262
= 117 7581
spec 6177 7581 6178
= 1 8050
spec 56 117 1648
refl 7581
law 11268
subst 11266 7581 117 11267 11269
mp 11264 11265 11270
mp 11249 11263 11271
= 221 388
imp 11273 89
all 11274
imp 11275 89
= 221 646
imp 11277 89
all 11278
imp 11279 89
= 11255 653
imp 11281 89
all 11282
imp 11283 89
imp 3096 11284
imp 11280 11285
= 221 648
imp 11287 89
all 11288
imp 11289 89
+ 7085 1
= 11291 1032
imp 11292 89
all 11293
imp 11294 89
imp 113 11295
imp 11290 11296
all 11297
= 11291 153
imp 11299 89
all 11300
imp 11301 89
imp 113 11302
imp 579 11303
all 11304
all 11305
spec 162 51 1648
spec 11306 173 11307
spec 11298 117 11308
spec 11286 117 11309
spec 325 17 1648
mp 11276 11310 11311
mp 4101 11312 4140
mp 11245 11272 11313
mp 11223 11240 11314
mp 11216 11219 11315
mp 546 1648 11316
* 1 11209
+ 11318 132
* 11319 242
+ 11320 5
= 11211 11321
spec 11181 11319 1648
s 556
* 11324 11177
+ 454 11325
* 1 11177
+ 11327 454
* 11328 514
+ 11329 17
= 11326 11330
s 10374
* 9784 256
+ 11333 5
* 11332 11334
+ 256 11335
* 1 11334
+ 11337 256
* 11338 9785
+ 11339 5
= 11336 11340
all 11341
s 10397
* 9815 17
+ 11344 5
* 11343 11345
+ 17 11346
* 1 11345
+ 11348 17
* 11349 9816
+ 11350 5
= 11347 11351
all 11352
all 11353
spec 541 241 1648
spec 11354 132 11355
spec 11342 5 11356
spec 11331 1 11357
mp 11322 11323 11358
intro 11359
mp 11183 11317 11360
intro 11361
mp 11186 1648 11362
= 10452 11191
imp 11364 89
all 11365
imp 11366 89
* 8983 1
= 11368 5
imp 11369 89
all 11370
imp 11371 89
= 2076 9020
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 9019 11377
imp 11378 89
imp 11372 11379
imp 9027 11380
+ 11333 117
* 11125 11382
= 174 9029
imp 11384 89
all 11385
imp 11386 89
+ 9034 17
= 808 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
* 9029 1
= 11396 5
imp 11397 89
all 11398
imp 11399 89
+ 808 5
= 11401 11388
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11387 11406
imp 11407 89
imp 11400 11408
imp 11395 11409
all 11410
= 174 9556
imp 11412 89
all 11413
imp 11414 89
+ 9561 17
= 1299 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
* 9556 1
= 11424 5
imp 11425 89
all 11426
imp 11427 89
+ 1299 5
= 11429 11416
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11415 11434
imp 11435 89
imp 11428 11436
imp 11423 11437
all 11438
all 11439
= 1498 548
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 546 11445
imp 11446 89
+ 1498 5
= 11448 548
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 546 11453
imp 11454 89
imp 560 11455
imp 11447 11456
all 11457
all 11458
all 11459
spec 574 256 1648
spec 11460 454 11461
spec 11440 5 11462
spec 11411 1 11463
spec 11381 11383 11464
mp 613 11465 1648
= 10452 11188
imp 11467 89
all 11468
imp 11469 89
* 874 604
s 11471
* 11472 132
s 11473
= 11368 11474
imp 11475 89
all 11476
imp 11477 89
* 11474 5
= 11368 11479
imp 11480 89
all 11481
imp 11482 89
imp 11478 11483
= 11396 17
imp 11485 89
all 11486
imp 11487 89
= 11396 69
imp 11489 89
all 11490
imp 11491 89
imp 11488 11492
all 11493
spec 354 11122 1648
spec 11494 11125 11495
spec 11484 11382 11496
= 7 256
imp 11498 89
all 11499
imp 11500 89
* 6 604
s 11502
* 11503 1
= 11504 11474
imp 11505 89
all 11506
imp 11507 89
imp 11501 11508
spec 11509 5 1648
mp 597 11510 1648
mp 11470 11497 11511
mp 11367 11466 11512
intro 11513
intro 11514
gen 11515
gen 11516
mp 11203 11363 11517
intro 11518
mp 11206 11212 11519
intro 11520
mp 11174 1648 11521
intro 11522
gen 11523
mp 11133 11156 11524
intro 11525
dne 11526
intro 11527
intro 11528
intro 11529
gen 11530
gen 11531
gen 11532
gen 11533
mp 637 11116 11534
intro 11535
mp 546 1648 1648
intro 11537
intro 11538
mp 554 1648 11539
intro 11540
dne 11541
mp 546 1648 11542
mp 552 1648 1648
intro 11544
intro 11545
mp 554 1648 11546
intro 11547
dne 11548
= 4112 11157
imp 11550 89
all 11551
imp 11552 89
= 10374 17
imp 11554 89
all 11555
+ 9821 132
= 2982 11557
imp 11558 89
all 11559
imp 11560 89
* 8 9785
+ 11562 117
= 4112 11563
spec 11559 8 1648
* 18 9816
+ 11566 132
= 2744 11567
* 5 9785
+ 11569 117
= 1 604
refl 256
law 11572
subst 11571 256 11570 1648 11573
* 17 9816
+ 11575 132
+ 11576 1
= 11577 11567
* 9816 5
= 1 11579
refl 10374
law 11581
subst 11580 10374 17 1648 11582
subst 6066 17 10374 11583 6068
+ 11576 11579
= 11585 1
* 132 454
* 1 11587
* 5 11587
+ 4606 117
+ 11589 11590
+ 5 11591
+ 4629 11592
+ 11588 11593
+ 1 11594
= 1 11567
= 11567 1
+ 11589 4606
+ 5 11598
+ 4629 11599
+ 11588 11600
+ 1 11601
+ 11602 117
* 454 256
* 5 11604
* 5 256
* 17 11604
* 17 256
+ 11607 11608
+ 17 11609
+ 11606 11610
+ 11605 11611
+ 5 11612
+ 11613 132
= 11614 1
+ 11601 117
+ 1 11616
+ 11612 132
+ 5 11618
= 11619 8
= 11618 1
+ 11600 117
+ 11588 11622
+ 11611 132
+ 11605 11624
+ 11605 1
= 11625 11626
= 11624 1
+ 11599 117
+ 4629 11629
+ 11610 132
+ 11606 11631
+ 11606 1
= 11632 11633
= 11631 1
+ 11598 117
+ 5 11636
+ 11609 132
+ 17 11638
= 11639 25
+ 11609 1
+ 11608 1
+ 11607 11642
= 11641 11643
* 256 604
* 117 11645
+ 11646 5
+ 11647 1
+ 11646 8
= 11648 11649
all 11650
spec 23 11589 1648
spec 11651 4606 11652
spec 11644 117 11653
refl 11637
law 11655
subst 11640 11636 11591 11654 11656
+ 11610 1
+ 17 11641
= 11658 11659
= 164 4778
all 11661
spec 23 5 1648
spec 11662 11598 11663
spec 11660 117 11664
subst 11635 11637 11592 11657 11665
refl 11630
law 11667
subst 11634 11629 11592 11666 11668
+ 11611 1
+ 11606 11658
= 11670 11671
* 17 604
+ 11673 5
+ 11674 1
+ 11673 8
= 11675 11676
all 11677
spec 23 4629 1648
spec 11678 11599 11679
spec 11672 117 11680
subst 11628 11630 11593 11669 11681
refl 11623
law 11683
subst 11627 11622 11593 11682 11684
+ 11612 1
+ 11605 11670
= 11686 11687
* 17 11645
+ 11689 5
+ 11690 1
+ 11689 8
= 11691 11692
all 11693
spec 23 11588 1648
spec 11694 11600 11695
spec 11688 117 11696
subst 11621 11623 11594 11685 11697
refl 11617
law 11699
subst 11620 11616 11594 11698 11700
+ 11613 1
+ 5 11686
= 11702 11703
spec 22 11601 5847
spec 11704 117 11705
subst 11615 11617 11595 11701 11706
= 11567 4262
= 11566 1
+ 11587 454
+ 51 11710
* 13 11711
+ 11604 256
+ 51 11713
* 4765 11714
= 11715 1
+ 11588 4629
+ 1 11717
+ 11718 11599
+ 11605 11606
+ 5 11720
+ 11721 11610
= 11722 1
+ 11717 11599
+ 1 11724
+ 11720 11610
+ 5 11726
= 11727 8
+ 11720 1
+ 11605 11633
= 11729 11730
spec 11694 4629 11695
spec 11731 11599 11732
refl 11725
law 11734
subst 11728 11724 11601 11733 11735
+ 11721 1
+ 5 11729
= 11737 11738
spec 22 11717 5847
spec 11739 11599 11740
subst 11723 11725 11602 11736 11741
* 1 11711
* 5 11711
+ 11743 11744
* 5 11714
* 17 11714
+ 11746 11747
= 11748 1
+ 11718 11744
+ 11721 11747
= 11751 11737
= 11747 1
* 5 51
* 5 11710
+ 11754 11755
* 17 11713
+ 2748 11757
= 11758 1
+ 5 11755
+ 17 11757
= 11761 25
+ 11604 1
* 17 11763
+ 11607 70
= 11764 11765
* 117 8
+ 153 343
= 11767 11768
all 11769
spec 74 5 1648
spec 11770 11587 11771
spec 11766 454 11772
refl 11760
law 11774
subst 11762 11755 11598 11773 11775
+ 1 11757
= 11758 11777
spec 53 5 1648
refl 11756
law 11780
subst 11778 11754 5 11779 11781
subst 11759 11760 11599 11776 11782
= 4787 4792
spec 11770 51 11771
spec 11784 11710 11785
subst 11753 11756 11599 11783 11786
refl 11750
law 11788
subst 11752 11744 11599 11787 11789
+ 1 11747
= 11748 11791
= 11746 1
* 1 11710
+ 52 11794
* 5 11713
+ 11754 11796
= 11797 1
+ 1 11794
+ 5 11796
= 11800 8
* 5 11763
+ 11605 59
= 11802 11803
spec 74 1 1648
spec 73 11587 11805
spec 11804 454 11806
refl 11799
law 11808
subst 11801 11794 11717 11807 11809
+ 1 11796
= 11797 11811
spec 53 1 1648
refl 11795
law 11814
subst 11812 52 1 11813 11815
subst 11798 11799 11718 11810 11816
* 5 221
+ 11754 59
= 11818 11819
spec 73 51 11805
spec 11820 11710 11821
subst 11793 11795 11718 11817 11822
refl 11745
law 11824
subst 11792 11743 11718 11823 11825
subst 11749 11750 11719 11790 11826
* 4765 1
+ 59 70
= 11828 11829
spec 80 1 1648
spec 79 5 11831
spec 11830 11711 11832
subst 11716 11745 11719 11827 11833
subst 11716 11719 11602 11742 11834
* 13 9785
* 4765 9816
= 11837 11828
= 9816 1
+ 11710 51
+ 11713 51
= 11841 1
+ 51 454
+ 11587 11843
+ 11604 221
+ 51 11763
= 11845 11846
+ 11645 8
+ 11645 1
+ 5 11849
= 11848 11850
all 11851
spec 34 11587 1648
spec 11852 51 11853
spec 11847 454 11854
+ 11587 3967
+ 256 51
+ 11604 11857
= 11858 11763
+ 1 256
= 2048 11860
spec 15 454 1648
spec 11861 51 11862
refl 11856
law 11864
subst 11859 3967 11843 11863 11865
+ 11713 1
+ 11604 2048
= 11867 11868
+ 11645 5
+ 11870 1
= 11871 11848
all 11872
spec 23 11587 1648
spec 11873 454 11874
spec 11869 51 11875
subst 11842 11856 11844 11866 11876
subst 11842 11844 11711 11855 11877
s 11710
= 1 11841
+ 11710 0
s 11881
+ 11713 0
s 11883
= 11884 198
add0 11710
law 11886
refl 11882
law 11888
subst 11885 11881 11710 11887 11889
addS 11710 0
law 11891
subst 11842 11882 11879 11890 11892
refl 11840
law 11894
subst 11880 11840 11879 11893 11895
= 9816 198
= 9815 1
* 3953 454
* 11843 256
= 11900 1
+ 454 11587
spec 11861 11587 11862
+ 11250 11587
* 51 256
+ 11905 11604
+ 1 11604
= 11906 11907
spec 56 454 1648
refl 11904
law 11910
subst 11908 11250 454 11909 11911
* 11843 1
+ 55 4628
= 11913 11914
* 2738 1
+ 55 59
= 11916 11917
all 11918
spec 80 51 1648
spec 11919 132 11920
spec 11915 454 11921
subst 11901 11904 11902 11912 11922
subst 11901 11902 11710 11903 11923
* 1 256
= 9815 11925
= 648 1
= 1 3967
= 3967 1
+ 132 0
s 11930
= 3361 198
add0 132
law 11933
refl 11931
law 11935
subst 11932 11930 132 11934 11936
addS 132 0
law 11938
subst 11929 11931 646 11937 11939
refl 3965
law 11941
subst 11928 3965 646 11940 11942
subst 11927 3965 3953 3973 11943
refl 9784
law 11945
subst 11926 646 3953 11944 11946
subst 11898 11899 11710 11924 11947
refl 9785
law 11949
subst 11897 9784 11710 11948 11950
subst 11839 11879 11840 11896 11951
subst 11839 11840 11711 11878 11952
refl 11836
law 11954
subst 11838 9785 11711 11953 11955
= 11566 9821
spec 2781 1 2782
refl 11562
law 11959
subst 11957 8 13 11958 11960
subst 11709 11836 11712 11956 11961
subst 11709 11712 11602 11835 11962
refl 11563
law 11964
subst 11708 11562 11602 11963 11965
subst 11597 11603 11595 11707 11966
subst 11596 11563 11595 11967 11965
+ 11592 11718
+ 11608 132
+ 11607 11970
+ 17 11971
+ 11972 11721
= 11973 1
+ 4629 11591
+ 11588 11975
+ 1 11976
+ 5 11977
+ 11606 11971
+ 11605 11979
+ 5 11980
+ 17 11981
= 11982 1
+ 5 11976
+ 1 11984
+ 17 11980
+ 5 11986
= 11987 8
= 11986 1
+ 5 11975
+ 11588 11990
+ 17 11979
+ 11605 11992
= 11993 11626
+ 17 11633
+ 11606 25
= 11995 11996
spec 4781 4629 4782
spec 11997 11591 11998
refl 11991
law 12000
subst 11994 11990 11593 11999 12001
+ 17 11626
+ 11605 25
= 12003 12004
spec 4781 11588 4782
spec 12005 11975 12006
subst 11989 11991 11594 12002 12007
refl 11985
law 12009
subst 11988 11984 11594 12008 12010
spec 4781 1 4782
spec 32 11976 12012
subst 11983 11985 11595 12011 12013
+ 11591 11718
+ 5 12015
+ 11971 11721
+ 17 12017
= 12018 25
= 12017 1
+ 4629 11590
+ 11588 12021
+ 1 12022
+ 11589 12023
+ 11606 11970
+ 11605 12025
+ 5 12026
+ 11607 12027
= 12028 1
+ 11589 12022
+ 1 12030
+ 11607 12026
+ 5 12032
= 12033 8
= 12032 1
+ 11589 12021
+ 11588 12036
+ 11607 12025
+ 11605 12038
= 12039 11626
+ 11607 11633
+ 11607 1
+ 11606 12042
= 12041 12043
+ 11646 1
+ 5 12045
= 11649 12046
all 12047
spec 34 11589 1648
spec 12048 4629 12049
spec 12044 11590 12050
refl 12037
law 12052
subst 12040 12036 11975 12051 12053
+ 11607 11626
+ 11605 12042
= 12055 12056
spec 12048 11588 12049
spec 12057 12021 12058
subst 12035 12037 11976 12054 12059
refl 12031
law 12061
subst 12034 12030 11976 12060 12062
+ 11607 8
+ 5 12042
= 12064 12065
spec 12048 1 12049
spec 12066 12022 12067
subst 12029 12031 11977 12063 12068
+ 11590 11718
+ 11589 12070
+ 11970 11721
+ 11607 12072
= 12073 12042
= 12072 1
+ 4629 117
+ 11588 12076
+ 1 12077
+ 4606 12078
+ 11606 132
+ 11605 12080
+ 5 12081
+ 11608 12082
= 12083 1
+ 4606 12077
+ 1 12085
+ 11608 12081
+ 5 12087
= 12088 8
= 12087 1
+ 4606 12076
+ 11588 12091
+ 11608 12080
+ 11605 12093
= 12094 11626
+ 11608 11633
+ 11606 11642
= 12096 12097
* 117 604
+ 12099 8
+ 12099 1
+ 5 12101
= 12100 12102
all 12103
spec 34 4606 1648
spec 12104 4629 12105
spec 12098 117 12106
refl 12092
law 12108
subst 12095 12091 12021 12107 12109
+ 11608 11626
+ 11605 11642
= 12111 12112
spec 12104 11588 12105
spec 12113 12076 12114
subst 12090 12092 12022 12110 12115
refl 12086
law 12117
subst 12089 12085 12022 12116 12118
+ 11608 8
+ 5 11642
= 12120 12121
spec 12104 1 12105
spec 12122 12077 12123
subst 12084 12086 12023 12119 12124
+ 117 11718
+ 4606 12126
+ 132 11721
+ 11608 12128
= 12129 11642
= 12128 1
+ 117 11717
+ 1 12132
+ 132 11720
+ 5 12134
= 12135 8
= 12134 1
+ 117 4629
+ 11588 12138
+ 132 11606
+ 11605 12140
= 12141 11626
spec 4263 4629 4264
refl 12139
law 12144
subst 12142 12138 12076 12143 12145
+ 132 11626
+ 11605 133
= 12147 12148
spec 4275 11588 4276
spec 12149 4629 12150
subst 12137 12139 12077 12146 12151
refl 12133
law 12153
subst 12136 12132 12077 12152 12154
spec 4275 1 4276
spec 3960 11717 12156
subst 12131 12133 12078 12155 12157
refl 12127
law 12159
subst 12130 12126 12078 12158 12160
+ 11970 1
+ 11608 133
= 12162 12163
+ 12099 5
+ 12165 1
= 12166 12100
all 12167
spec 23 4606 1648
spec 12168 117 12169
spec 12164 11718 12170
subst 12075 12127 12079 12161 12171
subst 12075 12079 12023 12125 12172
refl 12071
law 12174
subst 12074 12070 12023 12173 12175
+ 11971 1
+ 11607 12162
= 12177 12178
spec 11651 11590 11652
spec 12179 11718 12180
subst 12020 12071 12024 12176 12181
subst 12020 12024 11977 12069 12182
refl 12016
law 12184
subst 12019 12015 11977 12183 12185
+ 11972 1
+ 17 12177
= 12187 12188
spec 11662 11591 11663
spec 12189 11718 12190
subst 11974 12016 11978 12186 12191
subst 11974 11978 11595 12014 12192
+ 11592 10374
+ 11972 11579
= 12195 12187
= 11579 1
* 11711 1
* 11714 5
= 12199 1
* 11710 1
+ 55 12201
* 11713 5
+ 222 12203
= 12204 1
+ 1 12201
+ 5 12203
= 12207 8
= 12203 1
* 11587 1
+ 12210 4628
* 11604 5
+ 12212 4647
= 12213 1
+ 11588 4628
+ 11605 4647
= 12216 11626
= 4648 11925
spec 66 454 1648
spec 12218 1 12219
refl 12215
law 12221
subst 12217 4628 4629 12220 12222
= 12213 6322
= 12212 1
* 132 4629
* 454 11606
= 12227 1
* 4598 454
* 4606 1
* 5 4628
= 12230 12231
spec 86 1 1648
spec 85 132 12233
spec 12232 454 12234
* 2769 454
* 4594 256
= 12237 11925
refl 12236
law 12239
subst 12238 2769 4598 4632 12240
= 1 12237
* 4594 1
* 454 59
= 12243 12244
* 4647 1
* 256 59
= 12246 12247
all 12248
spec 86 132 1648
spec 12249 1 12250
spec 12245 454 12251
subst 12242 12236 12226 12252 12240
subst 12228 12236 12229 12241 12253
subst 12228 12229 11588 12235 12254
* 132 4628
* 454 4647
= 12257 4628
refl 12256
law 12259
subst 12258 4628 4629 12220 12260
* 11604 1
* 454 4648
= 12262 12263
spec 12249 454 12250
spec 12264 1 12265
subst 12225 12256 12226 12261 12266
subst 12225 12226 11588 12255 12267
refl 12211
law 12269
subst 12224 12210 11588 12268 12270
subst 12214 12215 11717 12223 12271
* 11713 1
+ 12262 4648
= 12273 12274
* 11870 1
* 11645 1
+ 12277 59
= 12276 12278
all 12279
spec 80 11587 1648
spec 12280 454 12281
spec 12275 1 12282
subst 12209 12211 11717 12272 12283
refl 12206
law 12285
subst 12208 12201 11717 12284 12286
+ 1 12203
= 12204 12288
spec 56 1 1648
refl 12202
law 12291
subst 12289 55 1 12290 12292
subst 12205 12206 11718 12287 12293
* 11714 1
+ 55 12273
= 12295 12296
spec 11919 11710 11920
spec 12297 1 12298
subst 12200 12202 11718 12294 12299
= 11579 64
subst 12301 9785 11711 11953 11582
subst 12197 12198 11718 12300 12302
refl 12194
law 12304
subst 12196 10374 11718 12303 12305
+ 1 11579
= 11585 12307
= 11576 1
= 11576 4262
= 11575 1
= 11575 70
refl 11569
law 12313
subst 12312 9785 11711 11953 12314
subst 12311 11744 11599 11787 12315
refl 11570
law 12317
subst 12310 11569 11599 12316 12318
subst 12309 11629 11592 11666 12319
+ 11570 10374
refl 12321
law 12322
subst 12308 11570 11592 12320 12323
subst 11586 12194 11969 12306 12324
subst 11586 11969 11595 12193 12325
subst 11586 11595 11563 11968 12326
subst 11578 10374 17 11584 12327
subst 11568 11570 256 11574 12328
mp 11564 11565 12329
intro 12330
mp 11561 1648 12331
intro 12332
gen 12333
mp 11556 1648 12334
intro 12335
dne 12336
mp 11553 1648 12337
intro 12338
gen 12339
mp 551 11549 12340
intro 12341
dne 12342
mp 565 11543 12343
intro 12344
intro 12345
intro 12346
gen 12347
gen 12348
gen 12349
gen 12350
gen 12351
mp 575 11536 12352
intro 12353
+ 2576 17
* 751 12355
+ 117 12356
= 12357 1
* 1 4773
* 1 2627
* 117 117
* 17 12361
* 1 12362
+ 17 2627
+ 5 12364
+ 12363 12365
+ 12360 12366
+ 12359 12367
+ 64 12368
* 5 12355
+ 12370 117
* 12371 646
+ 12372 17
= 1 12373
= 12373 1
+ 12363 12364
+ 12360 12376
+ 12359 12377
+ 64 12378
+ 12379 5
* 17 132
* 5 12381
* 117 132
* 5 12383
* 132 132
* 117 12385
* 5 12386
+ 117 12383
+ 12387 12388
+ 12384 12389
+ 12382 12390
+ 2614 12391
+ 12392 17
= 12393 1
+ 12378 5
+ 64 12395
+ 12391 17
+ 2614 12397
= 12398 2626
= 12397 1
+ 12377 5
+ 12359 12401
+ 12390 17
+ 12382 12403
+ 12382 1
= 12404 12405
= 12403 1
+ 12376 5
+ 12360 12408
+ 12389 17
+ 12384 12410
+ 12384 1
= 12411 12412
= 12410 1
+ 12364 5
+ 12363 12415
+ 12388 17
+ 12387 12417
+ 12387 1
= 12418 12419
= 12417 1
+ 5 2627
+ 17 12422
+ 117 25
+ 17 118
= 12424 12425
spec 3961 5 3962
spec 12426 2627 12427
+ 2627 5
+ 17 12429
+ 12383 17
+ 117 12431
= 12432 118
+ 12383 1
+ 1 12383
= 12434 12435
spec 15 2627 1648
spec 12436 5 12437
refl 12430
law 12439
subst 12433 12429 12422 12438 12440
+ 12388 1
+ 117 12434
= 12442 12443
spec 3982 2627 3983
spec 12444 5 12445
subst 12421 12430 12423 12441 12446
subst 12421 12423 12365 12428 12447
refl 12416
law 12449
subst 12420 12415 12365 12448 12450
+ 12389 1
+ 12387 12442
= 12452 12453
* 454 454
* 132 12455
* 17 12456
+ 12457 5
+ 12458 1
+ 12457 8
= 12459 12460
all 12461
spec 23 12363 1648
spec 12462 12364 12463
spec 12454 5 12464
subst 12414 12416 12366 12451 12465
refl 12409
law 12467
subst 12413 12408 12366 12466 12468
+ 12390 1
+ 12384 12452
= 12470 12471
* 17 11587
+ 12473 5
+ 12474 1
+ 12473 8
= 12475 12476
all 12477
spec 23 12360 1648
spec 12478 12376 12479
spec 12472 5 12480
subst 12407 12409 12367 12469 12481
refl 12402
law 12483
subst 12406 12401 12367 12482 12484
+ 12391 1
+ 12382 12470
= 12486 12487
* 117 454
* 17 12489
+ 12490 5
+ 12491 1
+ 12490 8
= 12492 12493
all 12494
spec 23 12359 1648
spec 12495 12377 12496
spec 12488 5 12497
subst 12400 12402 12368 12485 12498
refl 12396
law 12500
subst 12399 12395 12368 12499 12501
+ 12392 1
+ 2614 12486
= 12503 12504
+ 12429 1
+ 2627 8
= 12506 12507
all 12508
spec 23 64 1648
spec 12509 12378 12510
spec 12505 5 12511
subst 12394 12396 12369 12502 12512
= 12373 42
= 12372 1
+ 12360 17
+ 64 12516
* 12517 4015
+ 12384 117
+ 2614 12519
* 12520 3953
= 12521 1
+ 64 12359
+ 12523 12377
+ 2614 12382
+ 12525 1
+ 2614 12405
= 12526 12527
spec 12509 12359 12510
spec 12528 12377 12529
* 64 4015
* 12516 4015
+ 12531 12532
* 2614 3953
* 12519 3953
+ 12534 12535
= 12536 1
+ 12523 12532
+ 12525 12535
= 12539 12526
= 12535 1
+ 12360 12363
+ 12542 12364
+ 12384 12387
+ 12544 1
+ 12384 12419
= 12545 12546
spec 12478 12363 12479
spec 12547 12364 12548
* 12360 4015
* 17 4015
+ 12550 12551
* 12384 3953
* 117 3953
+ 12553 12554
= 12555 1
+ 12542 12551
+ 12544 12554
= 12558 12545
= 12554 1
+ 2748 2627
+ 2750 12383
= 12562 12435
refl 12561
law 12564
subst 12563 2748 17 2759 12565
spec 2766 117 2774
subst 12560 12561 12364 12566 12567
refl 12557
law 12569
subst 12559 12551 12364 12568 12570
+ 1 12554
= 12555 12572
= 12553 1
* 12360 51
* 12360 117
+ 12575 12576
* 12384 51
* 12384 132
+ 12578 12579
= 12580 1
+ 12360 12576
+ 12384 12579
= 12583 12412
= 12579 1
* 2627 117
* 1 12586
* 12383 132
* 5 12588
= 12589 59
* 12383 1
* 117 2769
= 12591 12592
* 2768 1
* 132 59
= 12594 12595
all 12596
spec 86 17 1648
spec 12597 117 12598
spec 12593 117 12599
refl 12587
law 12601
subst 12590 12586 12362 12600 12602
* 12384 1
* 5 12591
= 12604 12605
spec 85 2627 12233
spec 12606 117 12607
subst 12585 12587 12363 12603 12608
refl 12582
law 12610
subst 12584 12576 12363 12609 12611
+ 1 12579
= 12580 12613
spec 53 12360 1648
refl 12577
law 12616
subst 12614 12575 12360 12615 12617
subst 12581 12582 12542 12612 12618
* 12384 221
+ 12578 12604
= 12620 12621
* 12473 8
* 12473 5
* 12473 1
+ 12624 12625
= 12623 12626
all 12627
spec 74 12360 1648
spec 12628 51 12629
spec 12622 117 12630
subst 12574 12577 12542 12619 12631
refl 12552
law 12633
subst 12573 12550 12542 12632 12634
subst 12556 12557 12543 12571 12635
* 12519 1
+ 12604 343
= 12637 12638
* 12474 1
+ 12625 59
= 12640 12641
all 12642
spec 80 12360 1648
spec 12643 17 12644
spec 12639 4015 12645
subst 12541 12552 12543 12636 12646
subst 12541 12543 12377 12549 12647
refl 12538
law 12649
subst 12540 12532 12377 12648 12650
+ 1 12535
= 12536 12652
= 12534 1
* 64 51
* 64 117
+ 12655 12656
* 2614 51
* 2614 132
+ 12658 12659
= 12660 1
+ 64 12656
+ 2614 12659
= 12663 2626
* 2614 1
* 5 70
= 12665 12666
spec 85 5 12233
spec 12667 117 12668
refl 12662
law 12670
subst 12664 12656 12359 12669 12671
+ 1 12659
= 12660 12673
spec 53 64 1648
refl 12657
law 12676
subst 12674 12655 64 12675 12677
subst 12661 12662 12523 12672 12678
* 2614 221
+ 12658 12665
= 12680 12681
* 2627 8
* 2627 5
* 2627 1
+ 12684 12685
= 12683 12686
all 12687
spec 74 64 1648
spec 12688 51 12689
spec 12682 117 12690
subst 12654 12657 12523 12679 12691
refl 12533
law 12693
subst 12653 12531 12523 12692 12694
subst 12537 12538 12524 12651 12695
* 12520 1
+ 12665 12637
= 12697 12698
* 12429 1
+ 12685 59
= 12700 12701
all 12702
spec 80 64 1648
spec 12703 12516 12704
spec 12699 4015 12705
subst 12522 12533 12524 12696 12706
subst 12522 12524 12379 12530 12707
* 12517 388
* 12520 646
= 12710 12697
= 1 3965
= 3965 1
= 11931 198
add0 117
law 12715
refl 4042
law 12717
subst 12714 4041 117 12716 12718
addS 117 0
law 12720
subst 12713 4042 388 12719 12721
refl 4038
law 12723
subst 12712 4038 388 12722 12724
subst 2607 4038 4015 4295 12725
refl 12709
law 12727
subst 12711 388 4015 12726 12728
* 1 646
= 12372 12730
= 12371 1
+ 64 12360
+ 12733 17
+ 2614 12384
+ 12735 1
+ 2614 12412
= 12736 12737
spec 12509 12360 12510
spec 12738 17 12739
= 12371 2744
= 12370 1
* 1 12422
* 5 25
+ 2614 59
= 12744 12745
spec 73 5 11805
spec 12746 2627 12747
= 12370 59
= 12355 1
= 12355 42
= 2769 4598
spec 66 117 1648
spec 12752 17 12753
refl 531
law 12755
subst 12751 438 2627 12754 12756
subst 12750 12429 12422 12438 12757
refl 534
law 12759
subst 12749 531 12422 12758 12760
subst 12742 12743 12733 12748 12761
refl 535
law 12763
subst 12741 534 12733 12762 12764
subst 12732 12734 12517 12740 12765
refl 536
law 12767
subst 12731 535 12517 12766 12768
subst 12515 12709 12518 12729 12769
subst 12515 12518 12379 12708 12770
refl 537
law 12772
subst 12514 536 12379 12771 12773
subst 12375 12380 12369 12513 12774
subst 12374 537 12369 12775 12773
+ 12363 12422
+ 12360 12777
+ 12359 12778
+ 64 12779
+ 17 12780
+ 17 12383
+ 12387 12782
+ 12384 12783
+ 12382 12784
+ 2614 12785
+ 117 12786
= 12787 1
+ 17 12779
+ 64 12789
+ 117 12785
+ 2614 12791
= 12792 2626
= 12791 1
+ 17 12778
+ 12359 12795
+ 117 12784
+ 12382 12797
= 12798 12405
= 12797 1
+ 17 12777
+ 12360 12801
+ 117 12783
+ 12384 12803
= 12804 12412
= 12803 1
+ 12363 12423
+ 117 12782
+ 12387 12808
= 12809 12419
refl 12807
law 12811
subst 12810 12423 12365 12428 12812
+ 117 12419
+ 12387 118
= 12814 12815
spec 3961 12363 3962
spec 12816 12422 12817
subst 12806 12807 12366 12813 12818
refl 12802
law 12820
subst 12805 12801 12366 12819 12821
+ 117 12412
+ 12384 118
= 12823 12824
spec 3961 12360 3962
spec 12825 12777 12826
subst 12800 12802 12367 12822 12827
refl 12796
law 12829
subst 12799 12795 12367 12828 12830
+ 117 12405
+ 12382 118
= 12832 12833
spec 3961 12359 3962
spec 12834 12778 12835
subst 12794 12796 12368 12831 12836
refl 12790
law 12838
subst 12793 12789 12368 12837 12839
+ 117 2626
+ 2614 118
= 12841 12842
spec 3961 64 3962
spec 12843 12779 12844
subst 12788 12790 12369 12840 12845
= 12357 118
= 12356 1
+ 1 2618
+ 51 12849
* 12850 12422
* 5 132
+ 5 12852
+ 51 12853
* 12854 12782
= 12855 1
+ 12359 12542
+ 64 12857
+ 12422 12858
+ 12382 12544
+ 2614 12860
+ 12782 12861
= 12862 1
+ 12363 2627
+ 12360 12864
+ 12359 12865
+ 64 12866
+ 5 12867
+ 12387 12383
+ 12384 12869
+ 12382 12870
+ 2614 12871
+ 17 12872
= 12873 1
+ 5 12866
+ 64 12875
+ 17 12871
+ 2614 12877
= 12878 2626
= 12877 1
+ 5 12865
+ 12359 12881
+ 17 12870
+ 12382 12883
= 12884 12405
= 12883 1
+ 5 12864
+ 12360 12887
+ 17 12869
+ 12384 12889
= 12890 12412
+ 17 12419
+ 12387 25
= 12892 12893
spec 4781 12363 4782
spec 12894 2627 12895
refl 12888
law 12897
subst 12891 12887 12777 12896 12898
+ 17 12412
+ 12384 25
= 12900 12901
spec 4781 12360 4782
spec 12902 12864 12903
subst 12886 12888 12778 12899 12904
refl 12882
law 12906
subst 12885 12881 12778 12905 12907
+ 17 12405
+ 12382 25
= 12909 12910
spec 4781 12359 4782
spec 12911 12865 12912
subst 12880 12882 12779 12908 12913
refl 12876
law 12915
subst 12879 12875 12779 12914 12916
+ 17 2626
+ 2614 25
= 12918 12919
spec 4781 64 4782
spec 12920 12866 12921
subst 12874 12876 12780 12917 12922
+ 2627 12858
+ 5 12924
+ 12383 12861
+ 17 12926
= 12927 25
= 12926 1
+ 2627 12857
+ 64 12930
+ 12383 12860
+ 2614 12932
= 12933 2626
= 12932 1
+ 2627 12542
+ 12359 12936
+ 12383 12544
+ 12382 12938
= 12939 12405
= 12938 1
+ 2627 12363
+ 12360 12942
+ 12383 12387
+ 12384 12944
= 12945 12412
spec 12436 12363 12437
refl 12943
law 12948
subst 12946 12942 12864 12947 12949
+ 12383 12412
+ 12384 12434
= 12951 12952
+ 11587 8
+ 11587 1
+ 5 12955
= 12954 12956
all 12957
spec 34 2627 1648
spec 12958 12360 12959
spec 12953 12363 12960
subst 12941 12943 12865 12950 12961
refl 12937
law 12963
subst 12940 12936 12865 12962 12964
+ 12383 12405
+ 12382 12434
= 12966 12967
spec 12958 12359 12959
spec 12968 12542 12969
subst 12935 12937 12866 12965 12970
refl 12931
law 12972
subst 12934 12930 12866 12971 12973
+ 12383 2626
+ 2614 12434
= 12975 12976
spec 12958 64 12959
spec 12977 12857 12978
subst 12929 12931 12867 12974 12979
refl 12925
law 12981
subst 12928 12924 12867 12980 12982
+ 12782 1
+ 17 12434
= 12984 12985
spec 11662 2627 11663
spec 12986 12858 12987
subst 12863 12925 12868 12983 12988
subst 12863 12868 12780 12923 12989
* 51 12422
* 12849 12422
+ 12991 12992
* 51 12782
* 12853 12782
+ 12994 12995
= 12996 1
+ 12422 12992
+ 12782 12995
= 12999 12984
= 12995 1
+ 12359 12363
+ 12733 13002
+ 12382 12387
+ 12735 13004
= 13005 1
+ 12360 13002
+ 64 13007
+ 12384 13004
+ 2614 13009
= 13010 2626
+ 12384 12405
+ 12382 12412
= 13012 13013
+ 12473 1
+ 5 13015
= 12476 13016
all 13017
spec 34 12360 1648
spec 13018 12359 13019
spec 13014 12363 13020
refl 13008
law 13022
subst 13011 13007 12857 13021 13023
spec 12738 13002 12739
subst 13006 13008 12858 13024 13025
* 2618 12422
+ 12743 13027
* 5 12782
* 12852 12782
+ 13029 13030
= 13031 1
+ 12733 13027
+ 12735 13030
= 13034 12736
= 13030 1
* 2618 5
* 2618 2627
+ 13037 13038
* 12852 17
* 12852 12383
+ 13040 13041
= 13042 1
+ 12359 13038
+ 12382 13041
= 13045 12405
= 13041 1
* 117 2627
* 1 13048
* 132 12383
* 5 13050
= 13051 59
= 13050 1
* 438 117
* 2576 132
= 13055 4598
refl 13054
law 13057
subst 13056 438 2627 12754 13058
= 1 13055
* 2576 1
* 132 343
= 13061 13062
all 12245
spec 86 117 1648
spec 13064 17 13065
spec 13063 117 13066
subst 13060 13054 13048 13067 13058
subst 13053 13054 12586 13059 13068
subst 13053 12586 12362 12600 13069
refl 13049
law 13071
subst 13052 13048 12362 13070 13072
* 12852 1
* 5 2769
= 13074 13075
spec 85 117 12233
spec 13076 2627 13077
subst 13047 13049 12363 13073 13078
refl 13044
law 13080
subst 13046 13038 12363 13079 13081
+ 1 13041
= 13042 13083
= 13040 1
* 1 153
* 5 151
= 13087 59
spec 12752 5 12753
refl 13086
law 13090
subst 13088 153 4773 13089 13091
spec 13076 5 13077
subst 13085 13086 12359 13092 13093
refl 13039
law 13095
subst 13084 13037 12359 13094 13096
subst 13043 13044 13002 13082 13097
* 12852 25
+ 13040 13074
= 13099 13100
* 17 454
* 13102 8
* 13102 5
* 13102 1
+ 13104 13105
= 13103 13106
all 13107
spec 74 2618 1648
spec 13108 5 13109
spec 13101 2627 13110
subst 13036 13039 13002 13098 13111
refl 13033
law 13113
subst 13035 13027 13002 13112 13114
+ 1 13030
= 13031 13116
refl 13028
law 13118
subst 13117 12743 12733 12748 13119
subst 13032 13033 13003 13115 13120
* 12853 1
+ 59 13074
= 13122 13123
spec 79 2618 11831
spec 13124 12422 13125
subst 13001 13028 13003 13121 13126
subst 13001 13003 12858 13026 13127
refl 12998
law 13129
subst 13000 12992 12858 13128 13130
+ 1 12995
= 12996 13132
= 12994 1
* 51 2627
+ 222 13135
* 51 12383
+ 7085 13137
= 13138 1
+ 5 13135
+ 17 13137
= 13141 25
spec 56 2627 1648
refl 13140
law 13144
subst 13142 13135 2627 13143 13145
+ 1 13137
= 13138 13147
spec 56 5 1648
refl 13136
law 13150
subst 13148 222 5 13149 13151
subst 13139 13140 12422 13146 13152
* 51 25
+ 7085 55
= 13154 13155
* 51 8
+ 222 55
= 13157 13158
all 13159
spec 74 51 1648
spec 13160 5 13161
spec 13156 2627 13162
subst 13134 13136 12422 13153 13163
refl 12993
law 13165
subst 13133 12991 12422 13164 13166
subst 12997 12998 12859 13131 13167
* 12854 1
+ 55 13122
= 13169 13170
spec 11919 12849 11920
spec 13171 12422 13172
subst 12856 12993 12859 13168 13173
subst 12856 12859 12780 12990 13174
* 12850 531
* 12854 12355
= 13177 13169
refl 13176
law 13179
subst 13178 531 12422 12758 13180
* 1 12355
= 12356 13182
= 751 1
+ 12849 51
+ 12853 51
= 13186 1
+ 51 2618
+ 1 13188
spec 5835 2618 5837
+ 2618 51
+ 1 13191
+ 12852 51
+ 5 13193
= 13194 8
+ 12852 1
+ 1 12852
= 13196 13197
spec 15 2618 1648
spec 13198 51 13199
refl 13192
law 13201
subst 13195 13191 13188 13200 13202
+ 12853 1
+ 5 13196
= 13204 13205
spec 22 2618 5847
spec 13206 51 13207
subst 13187 13192 13189 13203 13208
subst 13187 13189 12850 13190 13209
s 12849
= 1 13186
+ 12849 0
s 13213
+ 12853 0
s 13215
= 13216 198
add0 12849
law 13218
refl 13214
law 13220
subst 13217 13213 12849 13219 13221
addS 12849 0
law 13223
subst 13187 13214 13211 13222 13224
refl 13185
law 13226
subst 13212 13185 13211 13225 13227
= 751 198
= 653 1
* 4015 1
* 3953 5
= 13232 1
+ 55 343
+ 222 2768
= 13235 1
+ 1 343
+ 5 2768
= 13238 8
spec 12752 1 12753
refl 13237
law 13241
subst 13239 343 2618 13240 13242
+ 1 2768
= 13235 13244
refl 13234
law 13246
subst 13245 55 1 12290 13247
subst 13236 13237 12849 13243 13248
* 3953 1
+ 55 2769
= 13250 13251
spec 11919 117 11920
spec 13252 1 13253
subst 13233 13234 12849 13249 13254
= 653 64
refl 393
law 13257
subst 13256 388 4015 12726 13258
subst 13230 13231 12849 13255 13259
refl 530
law 13261
subst 13229 393 12849 13260 13262
subst 13184 13211 13185 13228 13263
subst 13184 13185 12850 13210 13264
refl 532
law 13266
subst 13183 530 12850 13265 13267
subst 12848 13176 12851 13181 13268
subst 12848 12851 12780 13175 13269
refl 533
law 13271
subst 12847 532 12780 13270 13272
subst 12358 12781 12369 12846 13273
subst 12358 12369 537 12776 13274
gen 13275
gen 13276
gen 13277
gen 13278
mp 542 12354 13279
intro 13280
imp 509 11129
all 13282
imp 13283 89
all 13284
imp 13285 89
imp 209 13286
all 13287
spec 13287 1 1648
spec 97 1 1648
mp 97 13289 13290
intro 13291
imp 392 11129
all 13293
imp 13294 89
all 13295
imp 13296 89
imp 469 13297
imp 13287 13298
all 13299
= 7 0
imp 13301 89
all 13302
imp 13303 89
imp 13304 520
all 13305
imp 13306 89
all 13307
imp 13308 89
imp 102 13309
ind 13287
* 6 117
s 13312
* 13313 1
* 242 0
s 13315
= 13314 13316
imp 13317 89
all 13318
imp 13319 89
imp 13304 13320
all 13321
spec 13307 0 1648
spec 186 1 1648
imp 102 191
imp 240 13325
spec 4206 0 4207
spec 13326 1 13327
mp 13304 13328 1648
mp 102 13329 6406
mp 185 13324 13330
intro 13331
dne 13332
intro 13333
gen 13334
mp 13322 13323 13335
intro 13336
intro 13337
mp 13310 13311 13338
spec 10334 5 10335
mp 107 13340 4183
mp 469 13341 1648
mp 209 1648 13342
= 7 646
imp 13344 89
all 13345
imp 13346 89
* 9816 17
s 13348
= 11139 13349
imp 13350 89
all 13351
imp 13352 89
imp 13347 13353
all 13354
imp 13355 89
all 13356
imp 13357 89
* 474 5
= 13359 11332
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
all 13364
= 118 117
imp 13366 89
all 13367
imp 13368 89
* 599 5
= 13370 11343
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
imp 11120 13377
imp 4101 13378
imp 9814 13379
imp 9811 13380
imp 9376 954
imp 334 13382
all 13383
* 770 5
s 11368
= 13385 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 469 13393
imp 9941 13394
imp 13384 13395
imp 9860 13396
all 13397
imp 453 846
imp 334 13399
all 13400
* 803 5
* 9103 1
s 13403
= 13402 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 469 13411
imp 465 13412
imp 13401 13413
imp 1477 13414
all 13415
all 13416
spec 490 117 1648
spec 13417 17 13418
spec 13398 17 13419
spec 13381 5 13420
mp 449 13421 1648
mp 461 13422 1648
spec 97 17 1648
mp 13369 13423 13424
mp 825 13425 1648
= 7 648
imp 13427 89
all 13428
imp 13429 89
* 11472 17
s 13431
= 11504 13432
imp 13433 89
all 13434
imp 13435 89
imp 13430 13436
all 13437
imp 13438 89
all 13439
imp 13440 89
= 7 874
imp 13442 89
all 13443
imp 13444 89
* 10084 1
* 10115 17
s 13447
= 13446 13448
imp 13449 89
all 13450
imp 13451 89
imp 13445 13452
all 13453
imp 13454 89
all 13455
imp 13456 89
* 132 13432
+ 13458 17
* 11472 13459
s 13460
= 11504 13461
imp 13462 89
all 13463
imp 13464 89
imp 13430 13465
all 13466
* 17 11332
+ 13468 1
spec 13455 13469 1648
* 803 1
= 13471 5
imp 13472 89
all 13473
imp 13474 89
s 11579
* 11188 13476
* 117 13476
+ 13478 5
* 9816 13479
s 13480
= 1 13461
* 11472 1
s 13483
* 132 13484
+ 13485 1
* 11472 13486
s 13487
* 11474 13484
= 13488 13489
* 10115 1
s 13491
* 5 13492
+ 13493 1
* 10115 13494
s 13495
* 10115 5
s 13497
* 13498 13492
= 13496 13499
all 13500
spec 501 9816 1648
spec 13501 117 13502
spec 13490 5 13503
refl 13481
law 13505
subst 13482 13481 13477 13504 13506
= 1 132
imp 13508 89
* 11474 13432
= 11504 13510
imp 13511 89
all 13512
imp 13513 89
* 10115 454
s 13515
= 13471 13516
imp 13517 89
all 13518
imp 13519 89
* 13516 5
= 13471 13521
imp 13522 89
all 13523
imp 13524 89
imp 13520 13525
= 11424 17
imp 13527 89
all 13528
imp 13529 89
= 11424 69
imp 13531 89
all 13532
imp 13533 89
imp 13530 13534
all 13535
* 198 256
s 13537
spec 354 13538 1648
spec 13536 11188 13539
spec 13526 13476 13540
= 7 454
imp 13542 89
all 13543
imp 13544 89
= 13446 13516
imp 13546 89
all 13547
imp 13548 89
imp 11501 13549
spec 13550 1 1648
spec 214 132 11081
spec 357 1 1648
spec 356 132 13553
mp 13430 13554 1648
mp 9248 13552 13555
mp 13509 13556 1648
mp 13545 13551 13557
mp 11508 13541 13558
mp 13514 1648 13559
intro 13560
* 10115 117
s 13562
* 13516 13563
= 13446 13564
imp 13565 89
all 13566
imp 13567 89
subst 1146 1 132 1648 6691
* 874 775
s 13570
* 13571 1
= 13572 5
imp 13573 89
all 13574
imp 13575 89
* 13476 11188
= 1 13510
* 11474 1
* 1 11474
= 13579 13580
spec 66 11188 1648
spec 13581 13476 13582
refl 13477
law 13584
subst 13578 13477 13577 13583 13585
* 9073 1
= 13587 13432
imp 13588 89
all 13589
imp 13590 89
= 13572 13563
imp 13592 89
all 13593
imp 13594 89
* 13563 5
= 13572 13596
imp 13597 89
all 13598
imp 13599 89
imp 13595 13600
* 1108 808
s 13602
* 13603 1
= 13604 17
imp 13605 89
all 13606
imp 13607 89
= 13604 69
imp 13609 89
all 13610
imp 13611 89
imp 13608 13612
all 13613
spec 354 9044 1648
spec 13614 13476 13615
spec 13601 11188 13616
* 9044 17
= 13618 13476
spec 13589 17 1648
mp 13619 13620 1648
intro 13621
mp 13591 13617 13622
subst 13576 13577 13477 13586 13623
subst 13568 132 1 13569 13624
mp 13514 1648 13625
intro 13626
mp 13509 13561 13627
intro 13628
dne 13629
subst 13475 13477 13481 13507 13630
intro 13631
gen 13632
mp 13467 13470 13633
intro 13634
mp 13457 1648 13635
intro 13636
gen 13637
mp 13362 1648 13638
intro 13639
dne 13640
mp 13441 1648 13641
intro 13642
gen 13643
mp 13365 13426 13644
intro 13645
dne 13646
mp 13358 1648 13647
intro 13648
gen 13649
mp 13285 13343 13650
intro 13651
dne 13652
intro 13653
intro 13654
gen 13655
mp 13300 13339 13656
mp 13288 13292 13657
intro 13658
intro 13659
gen 13660
gen 13661
mp 529 13281 13662
intro 13663
s 153
* 17 13665
+ 13666 5
* 117 13667
s 13668
= 13669 1
* 17 17
* 5 13671
* 1 13672
+ 4764 2614
+ 13673 13674
+ 51 13675
s 438
* 13677 13665
= 1 13678
= 13678 1
+ 51 2614
+ 51 4764
* 13681 13682
+ 51 2627
+ 51 4773
* 13684 13685
= 13686 1
+ 13673 2614
+ 13682 13688
* 5 12362
+ 13690 2627
+ 13685 13691
= 13692 1
+ 4764 13688
+ 51 13694
+ 4773 13691
+ 51 13696
= 13697 221
+ 13690 1
+ 4773 13699
+ 13690 4774
= 13700 13701
+ 12381 8
+ 12381 1
+ 5 13704
= 13703 13705
all 13706
spec 34 4764 1648
spec 13707 13673 13708
spec 13702 2614 13709
refl 13695
law 13711
subst 13698 13694 13675 13710 13712
+ 13685 1
+ 51 4774
= 13714 13715
+ 2738 1
= 13717 5834
all 13718
spec 23 51 1648
spec 13719 4764 13720
spec 13716 13688 13721
subst 13693 13695 13676 13713 13722
* 51 13682
* 2614 13682
+ 13724 13725
* 51 13685
* 2627 13685
+ 13727 13728
= 13729 1
+ 13682 13725
+ 13685 13728
= 13732 13714
= 13728 1
+ 2614 13673
spec 2630 13673 2631
* 2614 4764
+ 12658 13737
* 2627 51
* 2627 4773
+ 13739 13740
= 13741 1
+ 2614 13737
+ 2627 13740
= 13744 2628
= 13740 1
* 1 13671
* 5 13747
* 5 12361
* 17 13749
= 13750 1
* 64 13671
spec 12667 13671 12668
* 59 13671
* 69 12361
* 1 12361
= 13755 13756
= 70 4764
spec 66 5 1648
spec 13758 1 13759
refl 13754
law 13761
subst 13757 59 64 13760 13762
= 1 13755
* 153 1
* 117 59
= 13765 13766
all 13767
spec 86 5 1648
spec 13768 1 13769
spec 84 13671 13770
subst 13764 13754 13748 13771 13762
subst 13751 13754 13752 13763 13772
subst 13751 13752 13673 13753 13773
* 17 4764
* 5 13775
* 117 4773
* 17 13777
= 13778 70
= 13777 1
* 4764 17
* 4773 1
* 5 343
= 13782 13783
spec 85 17 12233
spec 13784 17 13785
* 70 17
* 153 117
= 13788 2618
refl 13787
law 13790
subst 13789 70 4764 4798 13791
= 1 13788
spec 12597 1 12598
spec 13767 17 13794
subst 13793 13787 13775 13795 13791
subst 13780 13787 13781 13792 13796
subst 13780 13781 13747 13786 13797
refl 13776
law 13799
subst 13779 13775 13747 13798 13800
* 17 343
= 12685 13802
spec 13768 17 13769
spec 13803 4764 13804
subst 13746 13776 13748 13801 13805
subst 13746 13748 13673 13774 13806
refl 13743
law 13808
subst 13745 13737 13673 13807 13809
+ 1 13740
= 13741 13811
spec 53 2614 1648
refl 13738
law 13814
subst 13812 12658 2614 13813 13815
subst 13742 13743 13735 13810 13816
* 2627 221
+ 13739 12685
= 13818 13819
* 12383 8
* 12383 5
+ 13822 12591
= 13821 13823
all 13824
spec 74 2614 1648
spec 13825 51 13826
spec 13820 4764 13827
subst 13734 13738 13735 13817 13828
subst 13734 13735 13688 13736 13829
refl 13731
law 13831
subst 13733 13725 13688 13830 13832
+ 1 13728
= 13729 13834
= 13727 1
* 51 51
* 51 4764
+ 13837 13838
* 51 4773
+ 13837 13840
= 13841 1
+ 51 13838
+ 51 13840
= 13844 221
spec 56 4764 1648
refl 13843
law 13847
subst 13845 13838 4764 13846 13848
+ 1 13840
= 13841 13850
spec 56 51 1648
refl 13839
law 13853
subst 13851 13837 51 13852 13854
subst 13842 13843 13682 13849 13855
* 51 221
+ 13837 55
= 13857 13858
spec 13160 51 13161
spec 13859 4764 13860
subst 13836 13839 13682 13856 13861
refl 13726
law 13863
subst 13835 13724 13682 13862 13864
subst 13730 13731 13689 13833 13865
* 13684 1
+ 55 12685
= 13867 13868
spec 11919 2614 11920
spec 13869 13682 13870
subst 13687 13726 13689 13866 13871
subst 13687 13689 13676 13723 13872
* 13681 492
* 13684 13665
= 13875 13867
= 13665 1
+ 4764 51
+ 1 4773
= 4774 13879
spec 15 4764 1648
spec 13880 51 13881
s 4764
+ 4773 51
= 1 13884
= 13884 1
+ 4764 0
s 13887
+ 4773 0
s 13889
= 13890 198
add0 4764
law 13892
refl 13888
law 13894
subst 13891 13887 4764 13893 13895
addS 4764 0
law 13897
subst 13886 13888 13883 13896 13898
refl 13878
law 13900
subst 13885 13878 13883 13899 13901
= 13665 198
refl 492
law 13904
subst 13903 70 4764 4798 13905
subst 13877 13883 13878 13902 13906
subst 13877 13878 13682 13882 13907
refl 13874
law 13909
subst 13876 492 13682 13908 13910
* 1 13665
= 13678 13912
= 13677 1
+ 2614 51
spec 2630 51 2631
s 2614
+ 2627 51
= 1 13918
= 13918 1
+ 2614 0
s 13921
+ 2627 0
s 13923
= 13924 198
add0 2614
law 13926
refl 13922
law 13928
subst 13925 13921 2614 13927 13929
addS 2614 0
law 13931
subst 13920 13922 13917 13930 13932
refl 13915
law 13934
subst 13919 13915 13917 13933 13935
= 13677 198
refl 497
law 13938
subst 13937 69 2614 2621 13939
subst 13914 13917 13915 13936 13940
subst 13914 13915 13681 13916 13941
refl 498
law 13943
subst 13913 497 13681 13942 13944
subst 13680 13874 13683 13911 13945
subst 13680 13683 13676 13873 13946
subst 13679 498 13676 13947 13944
+ 13675 51
+ 4773 2627
+ 13690 13950
+ 13951 51
= 13952 1
+ 51 13674
+ 13673 13954
+ 13690 221
+ 51 13699
= 13956 13957
* 17 12386
+ 13959 8
+ 13959 1
+ 5 13961
= 13960 13962
all 13963
spec 34 13673 1648
spec 13964 51 13965
spec 13958 13674 13966
+ 13674 51
+ 13673 13968
+ 13950 51
+ 13690 13970
= 13971 13699
= 13970 1
+ 4764 13681
+ 4773 221
= 13975 13715
spec 13707 51 13708
spec 13976 2614 13977
+ 4764 13915
+ 4773 13918
= 13980 4774
refl 13979
law 13982
subst 13981 13915 13681 13916 13983
+ 13950 1
+ 4773 2628
= 13985 13986
+ 12381 5
+ 13988 1
= 13989 13703
all 13990
spec 23 4764 1648
spec 13991 2614 13992
spec 13987 51 13993
subst 13973 13979 13974 13984 13994
subst 13973 13974 13954 13978 13995
refl 13969
law 13997
subst 13972 13968 13954 13996 13998
+ 13951 1
+ 13690 13985
= 14000 14001
+ 13959 5
+ 14003 1
= 14004 13960
all 14005
spec 23 13673 1648
spec 14006 13674 14007
spec 14002 51 14008
subst 13953 13969 13955 13999 14009
subst 13953 13955 13676 13967 14010
s 13675
= 1 13952
+ 13675 0
s 14014
+ 13951 0
s 14016
= 14017 198
add0 13675
law 14019
refl 14015
law 14021
subst 14018 14014 13675 14020 14022
addS 13675 0
law 14024
subst 13953 14015 14012 14023 14025
refl 13949
law 14027
subst 14013 13949 14012 14026 14028
= 13669 198
= 13668 1
* 1 2614
+ 14032 5
+ 1 14033
* 17 14034
* 5 2627
+ 14036 17
+ 5 14037
* 117 14038
= 14039 1
* 17 14033
+ 70 14041
* 117 14037
+ 153 14043
= 14044 1
+ 4764 14041
+ 4773 14043
= 14047 4774
= 14043 1
* 17 14032
+ 14050 69
* 117 14036
+ 14052 438
= 14053 1
+ 13673 69
+ 13690 438
= 14056 13699
refl 14055
law 14058
subst 14057 69 2614 2621 14059
= 14053 2757
= 14052 1
* 17 2614
* 1 14063
* 5 13048
= 14065 59
= 13048 1
* 2614 17
spec 13803 17 13804
* 69 17
= 13054 2618
refl 14070
law 14072
subst 14071 69 2614 2621 14073
= 1 13054
* 438 1
* 117 70
= 14076 14077
spec 12597 5 12598
spec 14078 17 14079
subst 14075 14070 14063 14080 14073
subst 14067 14070 14068 14074 14081
subst 14067 14068 13672 14069 14082
refl 14064
law 14084
subst 14066 14063 13672 14083 14085
* 4764 2614
spec 13784 2614 13785
* 70 2614
* 153 2627
= 14090 12360
refl 14089
law 14092
subst 14091 70 4764 4798 14093
= 1 14090
spec 13767 2614 13794
subst 14095 14089 14050 14096 14093
subst 14062 14089 14087 14094 14097
subst 14062 14087 14064 14088 14098
subst 14062 14064 13673 14086 14099
refl 14051
law 14101
subst 14061 14050 13673 14100 14102
subst 14054 14055 13688 14060 14103
+ 14036 1
* 117 14105
+ 14052 343
= 14106 14107
spec 2772 14032 2773
spec 14108 5 14109
subst 14049 14051 13688 14104 14110
refl 14046
law 14112
subst 14048 14041 13688 14111 14113
+ 1 14043
= 14044 14115
refl 14042
law 14117
subst 14116 70 4764 4798 14118
subst 14045 14046 13694 14114 14119
spec 2772 1 2773
spec 11769 14033 14121
subst 14040 14042 13694 14120 14122
subst 14040 13694 13675 13710 14123
= 13668 343
= 13667 1
+ 14033 1
+ 14037 5
= 14128 1
+ 14032 13
+ 14036 8
+ 5 14105
= 14131 14132
* 17 12383
+ 14134 8
+ 14134 1
+ 5 14136
= 14135 14137
all 14138
spec 34 14032 1648
spec 14139 1 14140
spec 14133 5 14141
+ 14032 8
+ 14036 18
= 14144 14105
refl 14143
law 14146
subst 14145 8 13 11958 14147
+ 14037 1
+ 14036 25
= 14149 14150
+ 14134 5
+ 14152 1
= 14153 14135
all 14154
spec 23 14032 1648
spec 14155 5 14156
spec 14151 1 14157
subst 14129 14143 14130 14148 14158
subst 14129 14130 14034 14142 14159
= 13667 13
= 13666 1
* 5 13682
* 17 13685
= 14164 1
+ 5 14032
spec 2781 14032 2782
* 5 4764
+ 11754 14168
* 17 4773
+ 2748 14170
= 14171 1
+ 5 14168
+ 17 14170
= 14174 25
= 14170 1
* 64 17
spec 12667 17 12668
* 59 17
* 69 117
= 14180 2618
refl 14179
law 14182
subst 14181 59 64 13760 14183
= 1 14180
spec 84 17 13770
subst 14185 14179 14168 14186 14183
subst 14176 14179 14177 14184 14187
subst 14176 14177 14032 14178 14188
refl 14173
law 14190
subst 14175 14168 14032 14189 14191
+ 1 14170
= 14171 14193
refl 14169
law 14195
subst 14194 11754 5 11779 14196
subst 14172 14173 14166 14192 14197
spec 11784 4764 11785
subst 14165 14169 14166 14198 14199
subst 14165 14166 14033 14167 14200
= 13666 70
refl 493
law 14203
subst 14202 492 13682 13908 14204
subst 14162 14163 14033 14201 14205
refl 494
law 14207
subst 14161 493 14033 14206 14208
subst 14126 14127 14034 14160 14209
refl 495
law 14211
subst 14125 494 14034 14210 14212
subst 14031 14035 13675 14124 14213
refl 496
law 14215
subst 14030 495 13675 14214 14216
subst 13670 14012 13949 14029 14217
subst 13670 13949 13676 14011 14218
subst 13670 13676 498 13948 14219
gen 14220
gen 14221
gen 14222
mp 502 13664 14223
intro 14224
* 8166 5
* 9044 1
s 14227
= 14226 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
= 58 454
imp 14236 89
all 14237
spec 9813 198 1648
spec 325 1 1648
mp 325 14239 14240
= 118 132
imp 14242 89
all 14243
imp 14244 89
imp 720 191
imp 2696 14246
spec 4206 17 4207
spec 14247 117 14248
+ 198 5
= 14250 17
spec 507 5 1648
+ 6 17
= 14253 1
+ 51 13
+ 173 5
= 1 14256
= 14256 1
+ 2740 5
= 14259 1
+ 51 18
= 14261 221
refl 5834
law 14263
subst 14262 8 13 11958 14264
+ 2740 1
+ 51 25
= 14266 14267
spec 13719 5 13720
spec 14268 1 14269
subst 14260 5834 14255 14265 14270
= 14256 13
refl 7
law 14273
subst 14272 6 2738 2803 14274
subst 14258 13717 14255 14271 14275
subst 14257 7 14255 14276 14274
+ 221 5
spec 13719 1 13720
spec 13718 5 14279
= 14253 42
refl 14250
law 14282
subst 14281 198 221 4674 14283
subst 14254 14278 14255 14280 14284
subst 14254 14255 7 14277 14285
subst 14254 7 17 1648 14286
mp 14251 14252 14287
intro 14288
mp 509 14249 14289
mp 14245 14290 1648
mp 11120 14241 14291
* 9962 5
s 13587
= 14293 14294
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
all 14299
imp 14300 89
* 8166 1
* 8165 8165
* 8165 14303
s 14304
= 14302 14305
imp 14306 89
all 14307
= 221 8165
imp 14309 89
all 14310
imp 14311 89
spec 436 470 1648
= 221 653
imp 14314 89
all 14315
imp 14316 89
imp 334 14317
imp 11280 14318
spec 341 173 1648
spec 14319 454 14320
mp 11276 14321 11311
mp 9860 14322 1648
mp 14312 14313 14323
* 648 775
s 14325
* 14326 5
s 13572
= 14327 14328
imp 14329 89
all 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
* 646 17
* 646 9961
* 14336 14337
+ 14338 5
* 9962 14339
= 14340 14294
imp 14341 89
all 14342
imp 14343 89
* 388 8165
* 3248 14345
+ 14346 1
spec 14333 14347 1648
* 8166 14347
* 9044 14346
s 14350
= 14349 14351
spec 14342 14346 1648
= 14340 1
* 8166 14346
+ 14355 14302
* 9962 14338
+ 14357 14293
= 14358 1
+ 14355 14305
* 9961 9961
* 9961 14361
s 14362
+ 14357 14363
= 14364 1
* 598 14346
s 14366
+ 14355 14367
* 8982 14338
s 14369
+ 14357 14370
= 14371 1
+ 8166 598
* 14373 14346
s 14374
+ 9962 8982
* 14376 14338
s 14377
* 1 14338
s 14379
= 14378 14380
= 1 9073
= 9073 1
+ 388 173
* 14384 256
s 14385
+ 646 388
* 14387 604
s 14388
= 14389 1
+ 8165 598
s 14391
= 1 14376
+ 9962 1
+ 9961 1
s 14395
= 14394 14396
spec 11 8165 1648
spec 14397 598 14398
refl 14373
law 14400
subst 14393 14373 14392 14399 14401
= 14389 198
* 14387 1
+ 656 393
= 14404 14405
+ 648 5
* 14407 1
+ 10561 59
= 14408 14409
all 14410
spec 80 388 1648
spec 14411 173 14412
spec 14406 256 14413
refl 14386
law 14415
subst 14403 14385 14391 14414 14416
subst 14390 14392 14373 14402 14417
* 1 604
s 14419
= 9073 14420
+ 388 17
s 14422
= 1 14387
addS 388 17
law 14425
refl 14384
law 14427
subst 14424 14384 14423 14426 14428
= 648 198
+ 646 117
= 1 14431
refl 14422
law 14433
subst 14432 14422 132 1648 14434
refl 646
law 14436
subst 14430 132 14422 14435 14437
subst 11927 14423 14384 14429 14438
refl 9044
law 14440
subst 14421 646 14384 14439 14441
subst 14383 14386 14373 14418 14442
subst 14382 9044 14373 14443 14441
refl 14375
law 14445
subst 14381 14373 9044 14444 14446
+ 14355 14366
s 14448
+ 14357 14369
s 14450
= 14451 198
= 1 14377
* 14376 1
* 9962 1
* 8982 1
+ 14455 14456
= 14454 14457
+ 14326 5
* 14459 1
* 14326 1
+ 14461 59
= 14460 14462
all 14463
spec 80 8166 1648
spec 14464 598 14465
spec 14458 14346 14466
refl 14374
law 14468
subst 14453 14374 14448 14467 14469
refl 14449
law 14471
subst 14452 14448 14374 14470 14472
addS 14355 14366
law 14474
subst 14372 14449 14375 14473 14475
subst 14372 14375 14351 14447 14476
+ 14357 198
= 14364 14478
= 1 14369
= 14369 1
* 173 3248
* 256 14345
* 14482 14483
* 604 14337
* 1 14485
= 14486 14362
* 388 14336
= 1 14488
= 14488 1
* 173 5
* 388 14491
* 388 17
* 646 14493
= 14494 656
refl 14492
law 14496
subst 14495 14491 256 1648 14497
+ 14036 4773
+ 2614 14499
+ 5 14500
= 1 14494
= 14494 1
+ 5 2614
* 4015 14504
* 3953 12364
= 14506 1
+ 14504 14499
+ 12364 1
+ 17 2628
= 14509 14510
spec 11662 2614 11663
spec 14511 14499 14512
* 51 14504
* 117 14504
+ 14514 14515
* 51 12364
* 132 12364
+ 14517 14518
= 14519 1
+ 14504 14515
+ 12364 14518
= 14522 14509
= 14518 1
+ 4773 14036
+ 1 12381
= 13704 14526
spec 15 4773 1648
spec 14527 14036 14528
* 117 2614
+ 153 14530
* 132 2627
+ 151 14532
= 14533 1
+ 4773 14530
+ 12381 14532
= 14536 13704
= 14532 1
* 5 438
* 17 2576
= 14540 70
refl 14539
law 14542
subst 14541 438 2627 12754 14543
* 4773 17
* 12381 1
* 17 2769
= 14546 14547
spec 13768 117 13769
spec 14548 17 14549
* 153 17
* 151 117
= 14552 2618
refl 14551
law 14554
subst 14553 153 4773 13089 14555
= 1 14552
* 151 1
* 132 70
= 14558 14559
spec 13064 5 13065
spec 14560 17 14561
subst 14557 14551 14530 14562 14555
subst 14538 14551 14545 14556 14563
subst 14538 14545 14539 14550 14564
subst 14538 14539 14036 14544 14565
refl 14535
law 14567
subst 14537 14530 14036 14566 14568
+ 1 14532
= 14533 14570
refl 14531
law 14572
subst 14571 153 4773 13089 14573
subst 14534 14535 14525 14569 14574
* 132 25
+ 151 2769
= 14576 14577
* 454 8
+ 4594 4628
= 14579 14580
all 14581
spec 74 117 1648
spec 14582 5 14583
spec 14578 2614 14584
subst 14524 14531 14525 14575 14585
subst 14524 14525 14499 14529 14586
refl 14521
law 14588
subst 14523 14515 14499 14587 14589
+ 1 14518
= 14519 14591
= 14517 1
* 51 2614
+ 222 14594
+ 7085 13135
= 14596 1
+ 5 14594
+ 17 13135
= 14599 25
spec 56 2614 1648
refl 14598
law 14602
subst 14600 14594 2614 14601 14603
+ 1 13135
= 14596 14605
refl 14595
law 14607
subst 14606 222 5 13149 14608
subst 14597 14598 14504 14604 14609
spec 13156 2614 13162
subst 14593 14595 14504 14610 14611
refl 14516
law 14613
subst 14592 14514 14504 14612 14614
subst 14520 14521 14508 14590 14615
spec 13252 14504 13253
subst 14507 14516 14508 14616 14617
subst 14507 14508 14501 14513 14618
* 4015 14491
* 3953 14493
= 14621 13250
= 14493 1
* 2740 5
* 4015 17
= 14625 1
+ 222 69
+ 7085 438
= 14628 1
+ 5 69
+ 17 438
= 14631 25
refl 14630
law 14633
subst 14632 69 2614 2621 14634
= 14628 2757
refl 14627
law 14637
subst 14636 222 5 13149 14638
subst 14629 14630 14504 14635 14639
= 13231 13234
spec 11919 17 11920
spec 14641 5 14642
subst 14626 14627 14504 14640 14643
= 14493 4764
refl 14491
law 14646
subst 14645 173 2740 4053 14647
subst 14623 14624 14504 14644 14648
refl 14620
law 14650
subst 14622 14491 14504 14649 14651
* 1 14493
= 14494 14653
subst 14654 388 4015 12726 14497
subst 14503 14620 14505 14652 14655
subst 14503 14505 14501 14619 14656
subst 14502 14492 14501 14657 14497
+ 5 4773
* 2740 14659
+ 17 12381
* 4015 14661
= 14662 1
+ 2614 14036
+ 14659 14664
+ 2627 14134
+ 14661 14666
= 14667 1
+ 4773 14664
+ 5 14669
+ 12381 14666
+ 17 14671
= 14672 25
= 14671 1
+ 2614 14525
+ 12381 14134
+ 2627 14676
= 14677 2628
refl 14675
law 14679
subst 14678 14525 14499 14529 14680
+ 12381 2628
+ 2627 13704
= 14682 14683
+ 12489 8
+ 12489 1
+ 5 14686
= 14685 14687
all 14688
spec 34 4773 1648
spec 14689 2614 14690
spec 14684 14036 14691
subst 14674 14675 14500 14681 14692
refl 14670
law 14694
subst 14673 14669 14500 14693 14695
+ 14661 1
+ 17 13704
= 14697 14698
spec 11662 4773 11663
spec 14699 14664 14700
subst 14668 14670 14501 14696 14701
* 51 14659
* 17 14659
+ 14703 14704
* 51 14661
* 117 14661
+ 14706 14707
= 14708 1
+ 14659 14704
+ 14661 14707
= 14711 14697
= 14707 1
+ 69 14170
* 117 12381
+ 438 14715
= 14716 1
+ 2614 14170
+ 2627 14715
= 14719 2628
= 14715 1
* 2614 117
spec 13803 117 13804
* 438 132
= 14724 4598
refl 14180
law 14726
subst 14725 69 2614 2621 14727
= 1 14724
spec 14078 117 14079
subst 14729 14180 14170 14730 14727
subst 14721 14180 14722 14728 14731
subst 14721 14722 14036 14723 14732
refl 14718
law 14734
subst 14720 14170 14036 14733 14735
+ 1 14715
= 14716 14737
refl 14714
law 14739
subst 14738 69 2614 2621 14740
subst 14717 14718 14664 14736 14741
* 117 25
+ 438 343
= 14743 14744
spec 2772 5 2773
spec 14745 4773 14746
subst 14713 14714 14664 14742 14747
refl 14710
law 14749
subst 14712 14704 14664 14748 14750
+ 1 14707
= 14708 14752
= 14706 1
+ 222 13840
* 51 12381
+ 7085 14756
= 14757 1
+ 5 13840
+ 17 14756
= 14760 25
spec 56 4773 1648
refl 14759
law 14763
subst 14761 13840 4773 14762 14764
+ 1 14756
= 14757 14766
refl 14755
law 14768
subst 14767 222 5 13149 14769
subst 14758 14759 14659 14765 14770
spec 13156 4773 13162
subst 14754 14755 14659 14771 14772
refl 14705
law 14774
subst 14753 14703 14659 14773 14775
subst 14709 14710 14665 14751 14776
spec 14641 14659 14642
subst 14663 14705 14665 14777 14778
subst 14663 14665 14501 14702 14779
* 2740 3248
* 4015 14336
= 14782 13231
= 14336 1
* 4015 5
* 3953 17
= 14786 1
+ 222 153
+ 7085 151
= 14789 1
+ 5 153
+ 17 151
= 14792 25
refl 14791
law 14794
subst 14793 153 4773 13089 14795
+ 1 151
= 14789 14797
refl 14788
law 14799
subst 14798 222 5 13149 14800
subst 14790 14791 14659 14796 14801
spec 13252 5 13253
subst 14787 14788 14659 14802 14803
= 14336 4764
refl 3248
law 14806
subst 14805 388 4015 12726 14807
subst 14784 14785 14659 14804 14808
refl 14781
law 14810
subst 14783 3248 14659 14809 14811
* 1 14336
= 14488 14813
refl 14482
law 14815
subst 14814 173 2740 4053 14816
subst 14490 14781 14660 14812 14817
subst 14490 14660 14501 14780 14818
subst 14490 14501 14492 14658 14819
subst 14490 14492 8165 14498 14820
subst 14489 14482 8165 14821 14816
* 9961 1
= 14823 14362
= 1 14485
= 14485 1
* 1987 8165
* 1707 9961
* 1 9961
= 14828 14829
= 6352 14419
spec 66 256 1648
spec 14831 388 14832
refl 14827
law 14834
subst 14830 1987 8165 14833 14835
= 1 14828
* 1707 1
* 604 656
= 14838 14839
* 2150 1
* 775 59
= 14841 14842
all 14843
spec 86 256 1648
spec 14844 388 14845
spec 14840 8165 14846
subst 14837 14827 14483 14847 14835
subst 14826 14827 14303 14836 14848
refl 14483
law 14850
subst 14825 14483 14303 14849 14851
refl 14304
law 14853
subst 14824 14303 14483 14852 14854
subst 14487 8165 14482 14822 14855
* 14336 1
* 8982 14857
* 14488 6352
= 14858 14859
* 9028 59
* 775 1
* 653 14862
= 14861 14863
all 14864
* 6982 59
* 1032 70
= 14866 14867
all 14868
all 14869
spec 444 173 1648
spec 14870 256 14871
spec 14865 3248 14872
spec 14860 14345 14873
subst 14481 14484 14304 14856 14874
refl 14366
law 14876
subst 14480 14366 14304 14875 14877
refl 14360
law 14879
subst 14479 14304 14366 14878 14880
subst 14365 14368 14351 14477 14881
+ 14357 1
= 14358 14883
refl 14356
law 14885
subst 14884 14302 14305 1648 14886
subst 14359 14360 14351 14882 14887
+ 14338 1
* 9962 14889
+ 14357 14455
= 14890 14891
* 14326 8
+ 14327 14461
= 14893 14894
all 14895
spec 74 8166 1648
spec 14896 14346 14897
spec 14892 1 14898
subst 14354 14356 14351 14888 14899
mp 14352 14353 14900
intro 14901
mp 14344 14348 14902
intro 14903
mp 14335 1648 14904
intro 14905
gen 14906
mp 14308 14324 14907
intro 14908
dne 14909
mp 14301 1648 14910
intro 14911
gen 14912
mp 14238 14292 14913
intro 14914
dne 14915
mp 14235 1648 14916
intro 14917
gen 14918
mp 468 1648 14919
intro 14920
dne 14921
intro 14922
intro 14923
intro 14924
intro 14925
gen 14926
gen 14927
gen 14928
gen 14929
mp 491 14225 14930
intro 14931
* 2576 69
= 14933 1
* 117 83
* 117 69
* 132 14936
= 14937 1
* 117 12666
* 151 153
= 1 14940
spec 14560 70 14561
refl 440
law 14943
subst 14941 440 14939 14942 14944
= 14937 2769
= 14936 1
* 17 153
= 1 14948
= 14948 1
= 14948 70
refl 12666
law 14952
subst 14951 70 4764 4798 14953
subst 14950 14168 14032 14189 14954
subst 14949 12666 14032 14955 14953
* 17 64
= 14530 1
* 1 69
= 14539 59
refl 14959
law 14961
subst 14960 69 2614 2621 14962
* 4764 5
spec 13784 5 13785
* 70 5
= 14551 4764
refl 14966
law 14968
subst 14967 70 4764 4798 14969
= 1 14551
spec 13767 5 13794
subst 14971 14966 14957 14972 14969
subst 14958 14966 14964 14970 14973
subst 14958 14964 14959 14965 14974
subst 14958 14959 14032 14963 14975
= 14936 343
refl 83
law 14978
subst 14977 59 64 13760 14979
subst 14947 14957 14032 14976 14980
subst 14947 14032 12666 14956 14981
refl 14935
law 14983
subst 14946 83 12666 14982 14984
subst 14938 14939 440 14945 14985
spec 13063 59 13066
subst 14934 14935 440 14986 14987
gen 14988
gen 14989
gen 14990
gen 14991
mp 445 14932 14992
intro 14993
spec 427 1 1648
mp 334 14995 1648
* 173 1
* 17 13671
s 14998
= 14997 14999
imp 15000 89
all 15001
imp 15002 89
s 59
* 6 15004
= 15005 431
spec 15001 15004 1648
s 64
* 198 15008
* 1 1
* 1 15010
s 15011
= 15009 15012
subst 3578 5 198 1648 3580
* 6 5
s 15015
* 269 15016
= 15017 1
+ 15010 15011
+ 15010 15019
+ 15010 15020
+ 1 15021
+ 1 15022
+ 1 15023
+ 51 15024
+ 51 15025
* 198 198
* 198 15027
s 15028
* 6 6
* 6 15030
s 15031
= 1 15032
= 15032 1
+ 15025 51
+ 429 430
+ 429 15036
+ 429 15037
+ 5 15038
+ 5 15039
+ 5 15040
+ 51 15041
+ 15042 51
= 15043 1
+ 15024 51
+ 51 15045
+ 15041 51
+ 51 15047
= 15048 221
= 15047 1
+ 51 15023
+ 1 15051
spec 5835 15023 5837
+ 15023 51
+ 1 15054
+ 15040 51
+ 5 15056
= 15057 8
= 15056 1
+ 51 15022
+ 1 15060
spec 5835 15022 5837
+ 15022 51
+ 1 15063
+ 15039 51
+ 5 15065
= 15066 8
= 15065 1
+ 51 15021
+ 1 15069
spec 5835 15021 5837
+ 15021 51
+ 1 15072
+ 15038 51
+ 5 15074
= 15075 8
= 15074 1
+ 51 15020
+ 15010 15078
+ 429 221
+ 429 1
+ 51 15081
= 15080 15082
+ 13671 8
+ 13671 1
+ 5 15085
= 15084 15086
all 15087
spec 34 15010 1648
spec 15088 51 15089
spec 15083 15020 15090
+ 15020 51
+ 15010 15092
+ 15037 51
+ 429 15094
= 15095 15081
= 15094 1
+ 51 15019
+ 15010 15098
spec 15083 15019 15090
+ 15019 51
+ 15010 15101
+ 15036 51
+ 429 15103
= 15104 15081
= 15103 1
+ 51 15011
+ 15010 15107
spec 15083 15011 15090
+ 15011 51
+ 15010 15110
+ 430 51
+ 429 15112
= 15113 15081
+ 430 1
+ 1 430
= 15115 15116
spec 15 15011 1648
spec 15117 51 15118
refl 15111
law 15120
subst 15114 15110 15107 15119 15121
+ 15036 1
+ 429 15115
= 15123 15124
+ 13671 5
+ 15126 1
= 15127 15084
all 15128
spec 23 15010 1648
spec 15129 15011 15130
spec 15125 51 15131
subst 15106 15111 15108 15122 15132
subst 15106 15108 15098 15109 15133
refl 15102
law 15135
subst 15105 15101 15098 15134 15136
+ 15037 1
+ 429 15123
= 15138 15139
spec 15129 15019 15130
spec 15140 51 15141
subst 15097 15102 15099 15137 15142
subst 15097 15099 15078 15100 15143
refl 15093
law 15145
subst 15096 15092 15078 15144 15146
+ 15038 1
+ 429 15138
= 15148 15149
spec 15129 15020 15130
spec 15150 51 15151
subst 15077 15093 15079 15147 15152
subst 15077 15079 15069 15091 15153
refl 15073
law 15155
subst 15076 15072 15069 15154 15156
+ 15039 1
+ 5 15148
= 15158 15159
spec 22 15021 5847
spec 15160 51 15161
subst 15068 15073 15070 15157 15162
subst 15068 15070 15060 15071 15163
refl 15064
law 15165
subst 15067 15063 15060 15164 15166
+ 15040 1
+ 5 15158
= 15168 15169
spec 22 15022 5847
spec 15170 51 15171
subst 15059 15064 15061 15167 15172
subst 15059 15061 15051 15062 15173
refl 15055
law 15175
subst 15058 15054 15051 15174 15176
+ 15041 1
+ 5 15168
= 15178 15179
spec 22 15023 5847
spec 15180 51 15181
subst 15050 15055 15052 15177 15182
subst 15050 15052 15025 15053 15183
refl 15046
law 15185
subst 15049 15045 15025 15184 15186
+ 15042 1
+ 51 15178
= 15188 15189
spec 13719 15024 13720
spec 15190 51 15191
subst 15044 15046 15026 15187 15192
s 15025
= 1 15043
+ 15025 0
s 15196
+ 15042 0
s 15198
= 15199 198
add0 15025
law 15201
refl 15197
law 15203
subst 15200 15196 15025 15202 15204
addS 15025 0
law 15206
subst 15044 15197 15194 15205 15207
refl 15035
law 15209
subst 15195 15035 15194 15208 15210
= 15032 198
= 15031 1
+ 1 15010
+ 1 15214
+ 51 15215
* 221 15216
+ 5 429
+ 5 15218
+ 51 15219
* 2738 15220
= 15221 1
+ 1 15020
+ 15216 15223
+ 5 15037
+ 15220 15225
= 15226 1
+ 15215 15223
+ 51 15228
+ 15219 15225
+ 51 15230
= 15231 221
= 15230 1
+ 15214 15223
+ 1 15234
+ 15218 15225
+ 5 15236
= 15237 8
= 15236 1
+ 15010 15223
+ 1 15240
+ 429 15225
+ 5 15242
= 15243 8
+ 429 8
+ 5 15081
= 15245 15246
spec 15088 1 15089
spec 15247 15020 15248
refl 15241
law 15250
subst 15244 15240 15022 15249 15251
+ 15218 1
= 15253 15246
spec 22 15010 5847
spec 15254 15223 15255
subst 15239 15241 15023 15252 15256
refl 15235
law 15258
subst 15238 15234 15023 15257 15259
+ 15219 1
+ 5 15253
= 15261 15262
spec 22 15214 5847
spec 15263 15223 15264
subst 15233 15235 15024 15260 15265
refl 15229
law 15267
subst 15232 15228 15024 15266 15268
+ 15220 1
+ 51 15261
= 15270 15271
spec 13719 15215 13720
spec 15272 15223 15273
subst 15227 15229 15025 15269 15274
* 51 15216
* 1 15216
+ 15276 15277
* 51 15220
* 5 15220
+ 15279 15280
= 15281 1
+ 15216 15277
+ 15220 15280
= 15284 15270
= 15280 1
* 1 15215
+ 52 15287
* 5 15219
+ 11754 15289
= 15290 1
+ 1 15287
+ 5 15289
= 15293 8
= 15289 1
* 1 15214
+ 15010 15296
* 5 15218
+ 429 15298
= 15299 15081
* 5 8
+ 429 59
= 15301 15302
spec 73 1 11805
spec 15303 15010 15304
refl 15297
law 15306
subst 15300 15296 15019 15305 15307
spec 15303 15214 15304
subst 15295 15297 15020 15308 15309
refl 15292
law 15311
subst 15294 15287 15020 15310 15312
+ 1 15289
= 15290 15314
refl 15288
law 15316
subst 15315 52 1 11813 15317
subst 15291 15292 15223 15313 15318
spec 11820 15215 11821
subst 15286 15288 15223 15319 15320
refl 15283
law 15322
subst 15285 15277 15223 15321 15323
+ 1 15280
= 15281 15325
= 15279 1
* 51 15215
+ 13837 15328
* 51 15219
+ 13837 15330
= 15331 1
+ 51 15328
+ 51 15330
= 15334 221
= 15330 1
* 51 15214
+ 55 15337
* 51 15218
+ 222 15339
= 15340 1
+ 1 15337
+ 5 15339
= 15343 8
= 15339 1
* 51 15010
+ 55 15346
* 51 429
+ 222 15348
= 15349 1
+ 1 15346
+ 5 15348
= 15352 8
spec 56 15010 1648
refl 15351
law 15355
subst 15353 15346 15010 15354 15356
+ 1 15348
= 15349 15358
refl 15347
law 15360
subst 15359 55 1 12290 15361
subst 15350 15351 15214 15357 15362
spec 13160 1 13161
spec 13159 15010 15364
subst 15345 15347 15214 15363 15365
refl 15342
law 15367
subst 15344 15337 15214 15366 15368
+ 1 15339
= 15340 15370
refl 15338
law 15372
subst 15371 55 1 12290 15373
subst 15341 15342 15215 15369 15374
spec 13159 15214 15364
subst 15336 15338 15215 15375 15376
refl 15333
law 15378
subst 15335 15328 15215 15377 15379
+ 1 15330
= 15331 15381
refl 15329
law 15383
subst 15382 13837 51 13852 15384
subst 15332 15333 15216 15380 15385
spec 13859 15215 13860
subst 15327 15329 15216 15386 15387
refl 15278
law 15389
subst 15326 15276 15216 15388 15390
subst 15282 15283 15224 15324 15391
spec 11919 1 11920
spec 11918 15216 15393
subst 15222 15278 15224 15392 15394
subst 15222 15224 15025 15275 15395
* 221 15027
* 2738 15030
= 15398 11916
= 15030 1
* 221 221
* 2738 2738
= 15402 1
+ 221 15214
spec 13718 15214 14279
* 1 221
+ 13857 15406
* 51 2738
* 5 2738
+ 15408 15409
= 15410 1
+ 221 15406
+ 2738 15409
= 15413 13717
= 15409 1
+ 52 15010
+ 11754 429
+ 1 429
= 15417 15418
refl 15416
law 15420
subst 15419 52 1 11813 15421
spec 11820 1 11821
subst 15415 15416 15214 15422 15423
refl 15412
law 15425
subst 15414 15406 15214 15424 15426
+ 1 15409
= 15410 15428
= 15408 1
+ 13837 222
= 15431 1
+ 51 55
+ 51 222
= 15434 221
refl 15433
law 15436
subst 15435 55 1 12290 15437
+ 1 222
= 15431 15439
refl 13858
law 15441
subst 15440 13837 51 13852 15442
subst 15432 15433 221 15438 15443
spec 13859 1 13860
subst 15430 13858 221 15444 15445
refl 15407
law 15447
subst 15429 13857 221 15446 15448
subst 15411 15412 15404 15427 15449
spec 11918 221 15393
subst 15403 15407 15404 15450 15451
subst 15403 15404 15216 15405 15452
* 221 198
* 2738 6
= 15455 11916
refl 15454
law 15457
subst 15456 198 221 4674 15458
* 1 6
= 15030 15460
refl 15027
law 15462
subst 15461 198 221 4674 15463
subst 15400 15454 15401 15459 15464
subst 15400 15401 15216 15453 15465
refl 15397
law 15467
subst 15399 15027 15216 15466 15468
* 1 15030
= 15031 15470
refl 15028
law 15472
subst 15471 198 221 4674 15473
subst 15213 15397 15217 15469 15474
subst 15213 15217 15025 15396 15475
refl 15029
law 15477
subst 15212 15028 15025 15476 15478
subst 15034 15194 15035 15211 15479
subst 15034 15035 15026 15193 15480
subst 15033 15029 15026 15481 15478
+ 51 221
+ 51 15214
* 15483 15484
+ 51 2738
+ 51 15218
* 15486 15487
= 15488 1
+ 1 15223
+ 51 15490
+ 15484 15491
+ 5 15225
+ 51 15493
+ 15487 15494
= 15495 1
+ 15214 15491
+ 51 15497
+ 15218 15494
+ 51 15499
= 15500 221
= 15499 1
+ 15010 15491
+ 1 15503
+ 429 15494
+ 5 15505
= 15506 8
= 15505 1
+ 15010 15490
+ 51 15509
+ 429 15493
+ 51 15511
= 15512 221
= 15511 1
spec 15247 15223 15248
subst 15514 15241 15023 15252 15515
refl 15510
law 15517
subst 15513 15509 15023 15516 15518
spec 15083 15490 15090
subst 15508 15510 15051 15519 15520
refl 15504
law 15522
subst 15507 15503 15051 15521 15523
spec 15254 15491 15255
subst 15502 15504 15052 15524 15525
subst 15502 15052 15025 15053 15526
refl 15498
law 15528
subst 15501 15497 15025 15527 15529
+ 15487 1
+ 51 15253
= 15531 15532
spec 13719 15214 13720
spec 15533 15491 15534
subst 15496 15498 15026 15530 15535
* 51 15484
* 221 15484
+ 15537 15538
* 51 15487
* 2738 15487
+ 15540 15541
= 15542 1
+ 15484 15538
+ 15487 15541
= 15545 15531
= 15541 1
+ 1 15019
+ 15484 15548
+ 5 15036
+ 15487 15550
= 15551 1
+ 15214 15548
+ 51 15553
+ 15218 15550
+ 51 15555
= 15556 221
= 15555 1
+ 15010 15548
+ 1 15559
+ 429 15550
+ 5 15561
= 15562 8
spec 15247 15019 15248
refl 15560
law 15565
subst 15563 15559 15223 15564 15566
spec 15254 15548 15255
subst 15558 15560 15490 15567 15568
refl 15554
law 15570
subst 15557 15553 15490 15569 15571
spec 15533 15548 15534
subst 15552 15554 15491 15572 15573
* 1 15484
+ 15537 15575
* 5 15487
+ 15540 15577
= 15578 1
+ 15484 15575
+ 15487 15577
= 15581 15531
= 15577 1
+ 52 15296
+ 11754 15298
= 15585 1
+ 1 15296
+ 5 15298
= 15588 8
refl 15587
law 15590
subst 15589 15296 15019 15305 15591
+ 1 15298
= 15585 15593
refl 15584
law 15595
subst 15594 52 1 11813 15596
subst 15586 15587 15548 15592 15597
spec 11820 15214 11821
subst 15583 15584 15548 15598 15599
refl 15580
law 15601
subst 15582 15575 15548 15600 15602
+ 1 15577
= 15578 15604
= 15540 1
+ 13837 15337
+ 13837 15339
= 15608 1
+ 51 15337
+ 51 15339
= 15611 221
refl 15610
law 15613
subst 15612 15337 15214 15366 15614
= 15608 15370
refl 15607
law 15617
subst 15616 13837 51 13852 15618
subst 15609 15610 15484 15615 15619
spec 13859 15214 13860
subst 15606 15607 15484 15620 15621
refl 15576
law 15623
subst 15605 15537 15484 15622 15624
subst 15579 15580 15549 15603 15625
spec 11918 15484 15393
subst 15547 15576 15549 15626 15627
subst 15547 15549 15491 15574 15628
refl 15544
law 15630
subst 15546 15538 15491 15629 15631
+ 1 15541
= 15542 15633
refl 15539
law 15635
subst 15634 15537 15484 15622 15636
subst 15543 15544 15492 15632 15637
* 15486 1
+ 55 11916
= 15639 15640
spec 11919 221 11920
spec 15641 15484 15642
subst 15489 15539 15492 15638 15643
subst 15489 15492 15026 15536 15644
* 198 1
s 15646
* 15483 15647
* 15486 15016
= 15649 15639
= 15016 1
+ 15214 51
+ 15218 51
= 15653 1
+ 51 15010
+ 1 15655
spec 5835 15010 5837
+ 15010 51
+ 1 15658
+ 429 51
+ 5 15660
= 15661 8
= 15081 15418
spec 15 15010 1648
spec 15663 51 15664
refl 15659
law 15666
subst 15662 15658 15655 15665 15667
spec 15254 51 15255
subst 15654 15659 15656 15668 15669
subst 15654 15656 15484 15657 15670
s 15214
= 1 15653
+ 15214 0
s 15674
+ 15218 0
s 15676
= 15677 198
add0 15214
law 15679
refl 15675
law 15681
subst 15678 15674 15214 15680 15682
addS 15214 0
law 15684
subst 15654 15675 15672 15683 15685
refl 15652
law 15687
subst 15673 15652 15672 15686 15688
= 15016 198
= 15015 1
* 221 1
* 2738 5
= 15693 1
+ 55 15010
+ 222 429
= 15696 15418
refl 15695
law 15698
subst 15697 55 1 12290 15699
spec 11918 1 15393
subst 15694 15695 15214 15700 15701
= 15015 64
refl 15646
law 15704
subst 15703 198 221 4674 15705
subst 15691 15692 15214 15702 15706
refl 15647
law 15708
subst 15690 15646 15214 15707 15709
subst 15651 15672 15652 15689 15710
subst 15651 15652 15484 15671 15711
refl 15648
law 15713
subst 15650 15647 15484 15712 15714
* 1 15016
= 15017 15716
s 198
= 269 1
+ 221 51
+ 2738 51
= 15721 1
+ 51 4658
+ 51 2780
= 15724 221
refl 15723
law 15726
subst 15725 4658 221 4660 15727
spec 13718 51 14279
subst 15722 15723 15483 15728 15729
s 221
= 1 15721
+ 221 0
s 15733
+ 2738 0
s 15735
= 15736 198
add0 221
law 15738
refl 15734
law 15740
subst 15737 15733 221 15739 15741
addS 221 0
law 15743
subst 15722 15734 15731 15742 15744
refl 15720
law 15746
subst 15732 15720 15731 15745 15747
= 269 198
refl 15718
law 15750
subst 15749 198 221 4674 15751
subst 15719 15731 15720 15748 15752
subst 15719 15720 15483 15730 15753
* 15718 15647
refl 15755
law 15756
subst 15717 15718 15483 15754 15757
subst 15018 15648 15485 15715 15758
subst 15018 15485 15026 15645 15759
subst 15018 15026 15029 15482 15760
subst 15013 198 5 15014 15761
mp 15006 15007 15762
intro 15763
mp 15003 1648 15764
intro 15765
gen 15766
mp 201 14996 15767
intro 15768
dne 15769
intro 15770
gen 15771
mp 437 14994 15772
intro 15773
spec 203 1 1648
imp 5186 89
imp 334 15776
spec 194 0 1648
spec 15777 1 15778
mp 334 15779 1648
subst 1146 1 0 1648 6691
mp 5186 15780 15781
intro 15782
mp 197 15775 15783
intro 15784
gen 15785
mp 428 15774 15786
intro 15787
imp 415 89
all 15789
= 10354 17
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 701 15795
imp 15796 89
imp 15797 89
all 15798
imp 15799 89
* 198 5
spec 405 15801 1648
spec 15800 17 15802
imp 709 89
all 15804
imp 15805 89
spec 15804 1 1648
imp 10361 709
* 471 1
+ 15809 5
= 15810 256
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
imp 7843 15815
imp 15816 89
imp 15817 7852
all 15818
= 408 604
imp 15820 89
all 15821
imp 15822 89
imp 15823 89
imp 246 15824
imp 15825 89
= 604 248
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 246 15831
imp 15832 89
imp 15826 15833
all 15834
all 15835
spec 419 117 1648
spec 15836 17 15837
spec 15819 5 15838
spec 15808 1 15839
mp 415 15840 1648
mp 255 15807 15841
intro 15842
mp 15806 1648 15843
intro 15844
gen 15845
mp 15790 15803 15846
intro 15847
dne 15848
gen 15849
gen 15850
gen 15851
mp 426 15788 15852
intro 15853
mp 414 1648 10500
intro 15855
dne 15856
mp 246 1648 15857
mp 412 1648 1648
intro 15859
intro 15860
mp 414 1648 15861
intro 15862
dne 15863
spec 550 1 1648
= 454 1
= 1 10513
subst 15867 408 132 1648 10524
subst 15866 408 248 10525 15868
mp 249 15865 15869
intro 15870
mp 552 1648 15871
intro 15872
gen 15873
mp 411 15864 15874
intro 15875
dne 15876
mp 252 15858 15877
intro 15878
intro 15879
gen 15880
gen 15881
gen 15882
gen 15883
mp 420 15854 15884
intro 15885
= 394 173
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
imp 392 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 404 15896
all 15897
= 7 173
imp 15899 89
all 15900
imp 15901 89
+ 14997 5
= 15903 0
imp 15904 89
all 15905
imp 15906 89
imp 15907 89
imp 15902 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
ind 404
+ 58 0
= 15915 0
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 325 15920
imp 15921 89
spec 15911 0 1648
mp 325 1648 14240
* 198 0
+ 15925 0
= 15926 0
spec 15917 0 1648
* 6 0
+ 15929 0
= 15930 1
mul0 198
law 15932
add0 15925
law 15934
subst 15931 15925 0 15933 15935
mp 15927 15928 15936
intro 15937
mp 15919 15924 15938
intro 15939
mp 15922 15923 15940
intro 15941
mp 15913 15914 15942
+ 656 5
= 15944 388
imp 15945 89
all 15946
imp 15947 89
imp 15948 89
imp 13347 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
mp 398 1648 1648
intro 15955
intro 15956
mp 400 1648 15957
intro 15958
dne 15959
+ 10561 5
= 15961 646
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
imp 13430 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
= 6 388
imp 15972 89
= 8090 646
imp 15974 89
all 15975
imp 15976 89
+ 656 173
= 15978 388
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15977 15983
imp 15984 89
spec 15969 6 1648
imp 2779 89
= 916 5
imp 15988 89
all 15989
imp 15990 89
imp 15987 15991
imp 4203 15992
spec 215 6 1648
spec 15993 388 15994
mp 9685 15995 1648
mp 15973 15996 1648
mp 15977 1648 15997
+ 393 6
= 15999 173
spec 15980 1 1648
+ 653 173
= 16002 1
s 394
s 10546
= 16005 198
refl 16004
law 16007
subst 16006 394 17 1648 16008
addS 393 5
law 16010
subst 16003 16004 173 16009 16011
mp 16000 16001 16012
intro 16013
mp 15982 15998 16014
intro 16015
mp 15985 15986 16016
intro 16017
mp 15971 1648 16018
intro 16019
+ 656 0
= 16021 388
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 11280 16026
imp 16027 89
spec 15969 0 1648
spec 325 117 1648
mp 11280 1648 16030
* 388 198
+ 16032 0
= 16033 173
spec 16023 198 1648
+ 10984 0
= 16036 1
+ 393 388
= 10829 1
+ 64 1
+ 64 173
= 16040 16041
= 1 646
= 1 173
subst 16044 6 388 1648 6894
subst 16043 388 6 16045 2643
+ 58 6
refl 16047
law 16048
subst 16042 6 388 16046 16049
subst 16039 15999 173 16012 16050
mulS 388 1
law 16052
add0 16032
law 16054
subst 16037 16032 16038 16053 16055
subst 16037 16038 173 16051 16056
mp 16034 16035 16057
intro 16058
mp 16025 16031 16059
intro 16060
mp 16028 16029 16061
intro 16062
mp 15971 1648 16063
intro 16064
mp 15973 16020 16065
intro 16066
dne 16067
mp 15971 1648 16068
intro 16069
gen 16070
mp 397 15960 16071
intro 16072
dne 16073
intro 16074
mp 400 1648 10719
intro 16076
dne 16077
mp 392 16075 16078
mp 15954 1648 16079
intro 16080
gen 16081
mp 403 1648 16082
intro 16083
dne 16084
intro 16085
gen 16086
mp 15898 15943 16087
gen 16088
mp 406 15886 16089
intro 16090
= 8 388
imp 16092 89
all 16093
imp 16094 89
imp 16095 373
imp 334 16096
all 16097
imp 16098 377
imp 16099 89
imp 16100 89
imp 334 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 385 16106
all 16107
imp 1173 373
imp 334 16109
all 16110
imp 16111 205
imp 16112 89
imp 16113 89
imp 334 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
ind 385
= 59 173
imp 16121 89
all 16122
imp 16123 89
imp 1173 16124
imp 334 16125
all 16126
imp 107 89
imp 16127 16128
imp 16129 89
imp 16130 89
imp 325 16131
imp 16132 89
spec 16117 198 1648
= 221 0
imp 16135 89
all 16136
imp 16137 89
spec 186 0 1648
imp 113 334
imp 330 16140
all 16141
spec 130 51 1648
spec 16142 1 16143
spec 16141 0 16144
mp 334 16145 1648
mp 1173 16146 1648
mp 16138 16139 16147
intro 16148
dne 16149
intro 16150
intro 16151
gen 16152
mp 16127 1648 16153
mp 107 16154 4183
intro 16155
mp 16130 15924 16156
intro 16157
mp 16133 16134 16158
intro 16159
mp 16119 16120 16160
= 8 646
imp 16162 89
all 16163
imp 16164 89
imp 16165 373
imp 334 16166
all 16167
imp 720 89
imp 16168 16169
imp 16170 89
imp 16171 89
imp 334 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
* 5 173
= 221 16178
imp 16179 89
all 16180
imp 16181 89
= 59 1814
imp 16183 89
all 16184
imp 16185 89
imp 16095 16186
imp 334 16187
all 16188
= 118 16178
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 16189 16194
imp 16195 89
imp 16196 89
imp 16182 16197
imp 16198 89
spec 16175 15460 1648
= 221 173
imp 16201 89
all 16202
imp 16203 89
spec 341 1 1648
spec 340 6 16205
mp 334 16206 1648
spec 325 5 1648
mp 16204 16207 16208
mp 16182 1648 16209
imp 16044 89
= 70 117
imp 16212 89
all 16213
imp 16214 89
= 70 153
imp 16216 89
all 16217
imp 16218 89
imp 16215 16219
spec 354 1 1648
spec 353 5 16221
spec 16220 173 16222
imp 453 264
imp 334 16224
spec 16225 1 1648
mp 334 16226 1648
spec 356 17 13553
spec 214 173 11081
mp 16095 16229 1648
mp 16211 16230 1648
mp 392 16228 16231
mp 369 16227 16232
mp 373 16223 16233
mp 16186 1648 16234
intro 16235
= 64 16178
spec 16184 5 1648
= 4764 1814
subst 1146 1 173 1648 6691
* 1 388
= 393 16241
spec 66 173 1648
spec 16242 5 16243
subst 16239 173 1 16240 16244
mp 16237 16238 16245
intro 16246
mp 16186 1648 16247
intro 16248
mp 16211 16236 16249
intro 16250
dne 16251
intro 16252
intro 16253
gen 16254
mp 16189 1648 16255
= 8 16178
imp 16257 89
all 16258
imp 16259 89
spec 9478 1 9479
spec 11235 15460 16261
mp 126 16262 1648
spec 364 1 1648
spec 363 6 16264
mp 16204 16265 16208
mp 16260 16263 16266
mp 16193 16256 16267
intro 16268
mp 16196 16210 16269
intro 16270
mp 16199 16200 16271
intro 16272
intro 16273
mp 126 1648 1648
intro 16275
intro 16276
mp 378 1648 16277
intro 16278
dne 16279
mp 126 16274 16280
intro 16281
mp 376 1648 1648
intro 16283
intro 16284
mp 378 1648 16285
intro 16286
dne 16287
mp 376 16282 16288
intro 16289
mp 379 1648 1648
intro 16291
intro 16292
mp 381 1648 16293
intro 16294
dne 16295
mp 379 16290 16296
intro 16297
mp 381 1648 9646
intro 16299
dne 16300
mp 334 16298 16301
intro 16302
mp 382 16303 1648
mp 16177 1648 16304
intro 16305
gen 16306
mp 384 1648 16307
intro 16308
dne 16309
intro 16310
gen 16311
mp 16108 16161 16312
gen 16313
mp 387 16091 16314
intro 16315
+ 2748 1
= 16317 69
imp 16318 89
all 16319
imp 16320 89
= 25 2748
imp 16322 89
all 16323
imp 16324 89
= 118 2750
imp 16326 89
all 16327
imp 16328 89
+ 2750 1
= 16330 5
imp 16331 89
all 16332
imp 16333 89
imp 16334 126
imp 16329 16335
spec 11236 11754 11237
spec 16336 59 16337
= 5 11754
spec 3400 11754 3401
= 1 2748
refl 11754
law 16342
subst 16341 11754 5 11779 16343
mp 16339 16340 16344
mp 16325 16338 16345
= 16330 153
imp 16347 89
all 16348
imp 16349 89
imp 334 16350
imp 13369 16351
= 152 2768
imp 16353 89
all 16354
imp 16355 89
imp 113 16356
imp 4101 16357
all 16358
= 2043 117
imp 16360 89
all 16361
imp 16362 89
= 6227 153
imp 16364 89
all 16365
imp 16366 89
imp 113 16367
imp 16363 16368
all 16369
all 16370
spec 162 5 1648
spec 16371 5 16372
spec 16359 51 16373
spec 16352 1 16374
mp 9677 16375 9679
mp 334 16376 1648
mp 16321 16346 16377
intro 16378
gen 16379
gen 16380
mp 365 16316 16381
intro 16382
+ 2784 1
= 16384 2780
imp 16385 89
all 16386
imp 16387 89
= 3980 18
imp 16389 89
all 16390
imp 16391 89
imp 16392 3650
all 16393
spec 171 5 1648
spec 16394 1 16395
spec 169 51 16396
= 174 2780
imp 16398 89
all 16399
imp 16400 89
= 16384 173
imp 16402 89
all 16403
imp 16404 89
+ 4038 1
= 16406 388
imp 16407 89
all 16408
imp 16409 89
= 16406 5
imp 16411 89
all 16412
imp 16413 89
imp 4203 16414
imp 16410 16415
+ 3965 1
= 16417 17
imp 16418 89
all 16419
imp 16420 89
= 16417 5
imp 16422 89
all 16423
imp 16424 89
imp 113 16425
imp 16421 16426
all 16427
spec 130 2780 1648
spec 16428 6 16429
spec 16416 4658 16430
= 2780 6
imp 2786 16414
spec 115 2780 1648
spec 16433 6 16434
subst 16044 6 2738 2803 6894
subst 2786 2738 6 16436 2783
mp 16432 16435 16437
mp 16405 16431 16438
= 7 2780
imp 16440 89
all 16441
imp 16442 89
= 750 173
imp 16444 89
all 16445
imp 16446 89
imp 191 4203
imp 16447 16448
spec 7255 198 7256
spec 16449 4658 16450
mp 178 16451 1648
= 198 4658
spec 4212 4658 4213
subst 4661 4658 221 4660 4672
subst 4211 221 4658 16455 4674
mp 16453 16454 16456
mp 16443 16452 16457
mp 16401 16439 16458
mp 16388 16397 16459
intro 16460
gen 16461
gen 16462
mp 358 16383 16463
intro 16464
= 2769 438
imp 16466 89
all 16467
imp 16468 89
* 117 64
= 16470 69
spec 16467 64 1648
* 132 2614
= 16473 1
* 343 5
* 2768 17
= 16476 4764
refl 16475
law 16478
subst 16477 343 17 1648 16479
= 1 16476
spec 13064 1 13065
spec 12596 5 16482
subst 16481 16475 16470 16483 16479
subst 16474 16475 69 16480 16484
mp 16471 16472 16485
intro 16486
mp 16469 1648 16487
intro 16488
gen 16489
mp 346 1648 16490
intro 16491
dne 16492
intro 16493
gen 16494
gen 16495
gen 16496
mp 355 16465 16497
intro 16498
+ 13837 1
= 16500 69
imp 16501 89
all 16502
imp 16503 89
= 221 13837
imp 16505 89
all 16506
imp 16507 89
= 16500 5
imp 16509 89
all 16510
imp 16511 89
imp 16512 334
imp 16508 16513
spec 16142 13837 16143
spec 16514 59 16515
= 51 13837
= 51 1
imp 16518 334
spec 115 51 1648
spec 16519 13837 16520
= 1 13837
refl 13837
law 16523
subst 16522 13837 51 13852 16524
mp 16517 16521 16525
mp 16508 16516 16526
= 16500 153
imp 16528 89
all 16529
imp 16530 89
imp 334 16531
imp 579 16532
= 11291 2768
imp 16534 89
all 16535
imp 16536 89
imp 113 16537
imp 449 16538
all 16539
spec 11306 5 11307
spec 16540 51 16541
spec 16533 1 16542
mp 330 16543 1648
mp 334 16544 1648
mp 16504 16527 16545
intro 16546
intro 16547
gen 16548
gen 16549
mp 342 16499 16550
intro 16551
imp 102 325
spec 180 0 1648
spec 16553 1 16554
mp 102 16555 6406
gen 16556
mp 326 16552 16557
intro 16558
= 0 229
imp 16560 89
all 16561
imp 16562 89
imp 16563 89
imp 227 16564
imp 16565 89
imp 458 266
all 16567
= 0 279
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 277 16573
imp 16574 89
imp 16568 16575
imp 16568 89
= 0 293
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 292 16582
imp 16583 89
imp 16577 16584
imp 16585 89
imp 16576 16586
imp 16587 89
imp 9713 16588
imp 240 16589
all 16590
all 16591
imp 16566 89
imp 16592 16593
imp 16594 89
imp 16595 89
imp 16566 16596
imp 16597 89
imp 16598 89
all 16599
imp 16600 89
spec 318 0 1648
* 51 0
s 16603
= 221 16604
imp 16605 89
all 16606
imp 16607 89
* 1 16604
+ 16609 0
= 0 16610
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 16608 16615
imp 16616 89
* 173 0
s 16618
= 7 16619
imp 16620 89
all 16621
imp 16622 89
* 1 16619
+ 16624 5
= 0 16625
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
imp 16623 16630
imp 16631 89
* 271 0
s 16633
= 270 16634
imp 16635 89
all 16636
imp 16637 89
* 1 16634
+ 16639 6
= 0 16640
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
imp 16638 16645
imp 16646 89
imp 872 16647
= 7 16634
imp 16649 89
all 16650
imp 16651 89
+ 16639 5
= 0 16653
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 16652 16658
imp 16659 89
imp 873 16660
imp 16661 89
imp 16648 16662
imp 16663 89
imp 16632 16664
imp 240 16665
all 16666
all 16667
imp 16617 89
imp 16668 16669
imp 16670 89
imp 16671 89
imp 16617 16672
imp 16673 89
spec 16599 0 1648
+ 51 0
= 16676 16604
spec 16606 0 1648
= 16676 1
= 1 16604
= 16604 198
mul0 51
law 16682
refl 16604
law 16684
subst 16681 16603 0 16683 16685
subst 16680 16604 51 16686 16685
add0 51
law 16688
subst 16679 51 16604 16687 16689
mp 16677 16678 16690
intro 16691
mp 16608 1648 16692
* 0 16604
+ 16694 0
= 0 16695
spec 16612 0 1648
= 1 16695
= 16695 1
+ 0 0
add0 0
law 16701
= 16695 4545
= 16694 1
* 0 51
spec 49 51 1648
= 16694 48
refl 16694
law 16708
subst 16707 16604 51 16686 16709
subst 16704 16705 0 16706 16710
refl 16695
law 16712
subst 16703 16694 0 16711 16713
subst 16699 16700 0 16702 16714
subst 16698 16695 0 16715 16713
mp 16696 16697 16716
intro 16717
mp 16614 16693 16718
intro 16719
mp 16617 1648 16720
mp 16668 1648 9741
mp 16617 16722 16720
intro 16723
mp 16671 16721 16724
intro 16725
mp 16674 16675 16726
intro 16727
mp 16601 16602 16728
intro 16729
gen 16730
mp 321 16559 16731
intro 16732
spec 7255 1 7256
spec 4205 5 16734
spec 8438 1 8439
mp 113 16736 1648
mp 192 16737 1648
mp 191 16735 16738
mp 209 16739 1648
mp 9722 9723 16740
intro 16741
dne 16742
intro 16743
intro 16744
gen 16745
gen 16746
mp 220 16733 16747
intro 16748
mp 197 15775 1648
spec 1435 1 1648
+ 646 5
= 16752 1
= 1 138
refl 140
law 16755
subst 16754 140 17 1648 16756
subst 6066 17 140 16757 6068
= 16752 133
+ 4015 1
+ 3953 5
= 16761 1
+ 3953 1
= 16763 4270
spec 13719 117 13720
spec 16764 1 16765
subst 16762 3956 5808 5819 16766
= 16752 13
refl 750
law 16769
subst 16768 388 4015 12726 16770
subst 16753 16760 5808 16767 16771
subst 16753 5808 5805 5827 16772
subst 16759 198 5 15014 16773
subst 16753 140 17 16758 16774
mp 4196 16751 16775
intro 16776
mp 1437 1648 16777
intro 16778
gen 16779
mp 201 16750 16780
intro 16781
dne 16782
mp 4199 1648 16783
intro 16784
= 117 118
subst 16786 0 1 15781 5297
subst 6971 25 5 1648 16787
mp 37 1648 16788
intro 16789
dne 16790
mp 4199 1648 16791
intro 16792
mp 197 16785 16793
intro 16794
dne 16795
mp 4199 1648 16796
intro 16797
gen 16798
mp 112 1648 16799
intro 16800
dne 16801
intro 16802
intro 16803
gen 16804
gen 16805
mp 216 16749 16806
intro 16807
imp 191 89
= 8 173
imp 16810 89
all 16811
imp 16812 89
imp 16809 16813
all 16814
imp 211 16815
all 16816
imp 102 89
imp 16818 1173
all 16819
ind 211
mp 102 1648 6406
intro 16822
dne 16823
intro 16824
gen 16825
mp 16820 16821 16826
= 25 388
imp 16828 89
all 16829
imp 16830 89
spec 179 17 4243
imp 16169 453
spec 16833 1 1648
= 647 6
imp 16835 89
all 16836
imp 16837 89
imp 720 16838
spec 180 17 1648
spec 16839 1 16840
mp 126 16841 1648
subst 7252 198 5 15014 16842
mp 4199 1648 16843
intro 16844
mp 377 16834 16845
mp 369 16832 16846
subst 16165 198 5 15014 16847
mp 16831 1648 16848
intro 16849
gen 16850
mp 201 16750 16851
intro 16852
dne 16853
mp 16813 1648 16854
intro 16855
spec 102 6 1648
subst 16095 0 1 15781 16857
mp 16813 1648 16858
intro 16859
mp 197 16856 16860
intro 16861
dne 16862
intro 16863
gen 16864
intro 16865
gen 16866
mp 16817 16827 16867
mp 212 16808 16868
intro 16869
= 198 0
imp 16871 89
= 6 198
imp 16873 89
all 16874
imp 16875 89
imp 16872 16876
imp 203 16877
all 16878
= 0 0
imp 16880 89
= 0 198
imp 16882 89
all 16883
imp 16884 89
imp 16881 16885
ind 203
refl 0
law 16888
mp 16880 1648 16889
intro 16890
dne 16891
intro 16892
mp 16886 16887 16893
spec 16874 1 1648
mp 4210 16895 4216
intro 16896
intro 16897
intro 16898
gen 16899
mp 16879 16894 16900
mp 204 16870 16901
intro 16902
mp 191 16735 1648
spec 114 5 3572
subst 3578 5 1 1648 3580
mp 1146 16905 16906
mp 209 16904 16907
mp 9722 9723 16908
intro 16909
intro 16910
gen 16911
gen 16912
mp 195 16903 16913
intro 16914
nz 1
law 16916
+ 5 198
= 16918 2787
+ 1 6
= 16920 4545
= 6 0
imp 16921 16922
+ 1 173
= 16924 13
= 173 5
imp 16925 16926
all 16927
spec 46 198 1648
spec 16928 0 16929
spec 16923 5 16930
+ 17 6
= 16932 1
subst 14258 5 2787 3577 1648
+ 17 2738
= 16935 1
+ 17 221
= 16937 14267
spec 4781 51 4782
spec 16938 1 16939
subst 16936 5834 14255 14265 16940
= 16932 25
refl 16918
law 16943
subst 16942 198 221 4674 16944
subst 16933 5833 14255 16941 16945
subst 16933 14255 7 14277 16946
subst 16933 7 2787 16934 16947
mp 16919 16931 16948
mp 16871 16917 16949
mp 89 1648 16950
intro 16951
gen 16952
mp 184 1648 16953
intro 16954
dne 16955
intro 16956
gen 16957
mp 187 16915 16958
intro 16959
spec 16445 1 1648
= 2883 198
= 1 140
refl 25
law 16964
subst 16963 25 5 1648 16965
subst 3578 5 25 16966 3580
= 2883 1
+ 51 42
s 25
= 1 2884
= 2884 1
+ 42 51
+ 5 117
+ 16974 51
= 16975 1
+ 1 2740
spec 5835 17 5837
+ 1 2784
+ 5 4038
= 16980 8
refl 16979
law 16982
subst 16981 2784 2740 4037 16983
+ 16974 1
= 16985 4779
spec 22 17 5847
spec 16986 51 16987
subst 16976 16979 16977 16984 16988
subst 16976 16977 16969 16978 16989
s 42
= 1 16975
+ 42 0
s 16993
+ 16974 0
s 16995
= 16996 198
add0 42
law 16998
refl 16994
law 17000
subst 16997 16993 42 16999 17001
addS 42 0
law 17003
subst 16976 16994 16991 17002 17004
refl 16973
law 17006
subst 16992 16973 16991 17005 17007
= 2884 198
spec 2745 1 2746
refl 16970
law 17011
subst 17009 25 42 17010 17012
subst 16972 16991 16973 17008 17013
subst 16972 16973 16969 16990 17014
subst 16971 16970 16969 17015 17012
+ 4015 5
= 17017 1
+ 51 140
= 17019 221
refl 14267
law 17021
subst 17020 25 42 17010 17022
= 16760 3956
spec 13719 17 13720
spec 17024 1 17025
subst 17018 14267 16969 17023 17026
= 2883 13
refl 174
law 17029
subst 17028 173 2740 4053 17030
subst 16968 14266 16969 17027 17031
subst 16968 16969 16970 17016 17032
subst 16962 25 5 16967 17033
mp 175 16961 17034
intro 17035
mp 16447 1648 17036
intro 17037
gen 17038
mp 112 1648 17039
intro 17040
dne 17041
intro 17042
gen 17043
gen 17044
mp 181 16960 17045
intro 17046
spec 135 1 1648
+ 118 5
= 17049 18
= 3980 118
= 2702 117
imp 17051 17052
= 9197 8
= 3097 5
imp 17054 17055
all 17056
spec 40 118 1648
spec 17057 17 17058
spec 17053 5 17059
+ 2702 17
= 17061 1
+ 1 16974
+ 138 5
= 1 17064
= 17064 1
+ 3945 5
= 17067 1
+ 5 2744
spec 32 117 12012
+ 17 2702
= 17071 25
refl 4779
law 17073
subst 17072 118 2744 5816 17074
+ 3945 1
+ 17 133
= 17076 17077
spec 11662 117 11663
spec 17078 1 17079
subst 17068 4779 17069 17075 17080
subst 17068 17069 17063 17070 17081
= 17064 13
spec 4263 5 4264
refl 164
law 17085
subst 17083 140 16974 17084 17086
subst 17066 16985 17063 17082 17087
subst 17065 164 17063 17088 17086
+ 2744 5
+ 5829 17
= 17091 1
+ 1 140
+ 5 138
= 17094 8
refl 17093
law 17096
subst 17095 140 16974 17084 17097
spec 5846 5 5848
subst 17092 17093 17063 17098 17099
= 17061 42
refl 17049
law 17102
subst 17101 118 2744 5816 17103
subst 17062 17090 17063 17100 17104
subst 17062 17063 164 17089 17105
subst 17062 164 18 1648 17106
mp 17050 17060 17107
mp 119 17048 17108
intro 17109
mp 137 1648 17110
intro 17111
gen 17112
mp 167 1648 17113
intro 17114
dne 17115
intro 17116
gen 17117
gen 17118
gen 17119
mp 172 17047 17120
intro 17121
+ 1316 1
= 17123 151
imp 17124 89
all 17125
imp 17126 89
* 256 132
+ 17128 1
= 17129 1316
imp 17130 89
all 17131
imp 17132 89
+ 4773 2769
+ 1316 17134
= 17135 151
spec 17131 17134 1648
+ 12381 64
+ 17128 17138
= 17139 2618
= 1 4112
refl 561
law 17142
subst 17141 561 132 1648 17143
subst 10515 132 561 17144 10517
* 4112 5
+ 12381 17146
+ 17128 17147
* 4112 1
= 17148 17149
= 1 2702
subst 17151 118 17 1648 5690
subst 6066 17 118 17152 6068
= 17148 1
+ 4773 12489
+ 4629 17155
+ 64 17156
* 561 118
* 4112 2702
= 1 17159
= 17159 1
+ 5 454
* 17162 2744
+ 17 256
* 17164 5829
= 17165 1
+ 64 4773
+ 4629 12489
+ 17167 17168
+ 2614 12381
* 132 256
+ 11606 17171
+ 17170 17172
= 17173 1
+ 4773 17168
+ 64 17175
+ 12381 17172
+ 2614 17177
= 17178 2626
+ 12381 11633
+ 11606 13704
= 17180 17181
spec 14689 4629 14690
spec 17182 12489 17183
refl 17176
law 17185
subst 17179 17175 17156 17184 17186
+ 17170 1
+ 2614 13704
= 17188 17189
spec 12509 4773 12510
spec 17190 17168 17191
subst 17174 17176 17157 17187 17192
* 5 2744
* 454 2744
+ 17194 17195
* 17 5829
* 256 5829
+ 17197 17198
= 17199 1
+ 17167 17195
+ 17170 17198
= 17202 17188
= 17198 1
+ 4628 1316
+ 4647 17128
= 17206 1
+ 4629 1316
+ 11606 17128
= 17209 11633
spec 12218 117 12219
refl 17208
law 17212
subst 17210 1316 12489 17211 17213
+ 1 17128
= 17206 17215
refl 17205
law 17217
subst 17216 4628 4629 12220 17218
subst 17207 17208 17168 17214 17219
spec 6355 1 6356
spec 4650 117 17221
subst 17204 17205 17168 17220 17222
refl 17201
law 17224
subst 17203 17195 17168 17223 17225
+ 1 17198
= 17199 17227
= 17197 1
+ 59 4773
+ 69 12381
= 17231 14526
refl 17230
law 17233
subst 17232 59 64 13760 17234
spec 11770 1 11771
spec 72 117 17236
subst 17229 17230 17167 17235 17237
refl 17196
law 17239
subst 17228 17194 17167 17238 17240
subst 17200 17201 17169 17226 17241
* 17164 1
+ 70 4648
= 17243 17244
* 140 1
+ 343 59
= 17246 17247
all 17248
spec 80 5 1648
spec 17249 454 17250
spec 17245 2744 17251
subst 17166 17196 17169 17242 17252
subst 17166 17169 17157 17193 17253
* 17162 118
* 17164 2702
= 17256 17243
refl 17255
law 17258
subst 17257 118 2744 5816 17259
* 1 2702
= 17159 17261
spec 11861 5 11862
refl 17158
law 17264
subst 17262 561 17162 17263 17265
subst 17161 17255 17163 17260 17266
subst 17161 17163 17157 17254 17267
subst 17160 17158 17157 17268 17265
+ 4629 4773
+ 64 17270
+ 12489 17271
+ 11606 12381
+ 2614 17273
+ 17171 17274
= 17275 1
+ 12489 17270
+ 64 17277
+ 17171 17273
+ 2614 17279
= 17280 2626
= 17279 1
+ 12489 4773
+ 4629 17283
+ 17171 12381
+ 11606 17285
= 17286 11633
+ 17171 1
+ 1 17171
= 17288 17289
spec 15 12489 1648
spec 17290 4773 17291
refl 17284
law 17293
subst 17287 17283 17155 17292 17294
+ 17171 11633
+ 11606 17288
= 17296 17297
* 454 604
+ 17299 8
+ 17299 1
+ 5 17301
= 17300 17302
all 17303
spec 34 12489 1648
spec 17304 4629 17305
spec 17298 4773 17306
subst 17282 17284 17156 17295 17307
refl 17278
law 17309
subst 17281 17277 17156 17308 17310
+ 17171 2626
+ 2614 17288
= 17312 17313
spec 17304 64 17305
spec 17314 17270 17315
subst 17276 17278 17157 17311 17316
* 561 1
+ 4773 17318
+ 12489 17319
+ 17171 17147
= 17321 17288
= 17147 1
+ 64 4629
+ 4773 17324
+ 2614 11606
+ 12381 17326
= 17327 1
+ 4773 4629
+ 64 17329
+ 12381 11606
+ 2614 17331
= 17332 2626
spec 14527 4629 14528
refl 17330
law 17335
subst 17333 17329 17270 17334 17336
+ 12381 2626
= 17338 17189
spec 14689 64 14690
spec 17339 4629 17340
subst 17328 17330 17271 17337 17341
= 17147 13704
= 17146 1
* 17162 1
* 17164 5
= 17346 1
+ 59 4628
+ 69 4647
= 17349 1
+ 64 4628
+ 2614 4647
= 17352 2626
refl 17351
law 17354
subst 17353 4628 4629 12220 17355
= 17349 6322
refl 17348
law 17358
subst 17357 59 64 13760 17359
subst 17350 17351 17324 17356 17360
spec 17245 1 17251
subst 17347 17348 17324 17361 17362
= 17146 64
refl 17318
law 17365
subst 17364 561 17162 17263 17366
subst 17344 17345 17324 17363 17367
refl 17319
law 17369
subst 17343 17318 17324 17368 17370
subst 17323 17325 17271 17342 17371
refl 17320
law 17373
subst 17322 17319 17271 17372 17374
+ 1 17147
= 17148 17376
+ 1316 17319
refl 17378
law 17379
subst 17377 1316 12489 17211 17380
subst 17154 17320 17272 17375 17381
subst 17154 17272 17157 17317 17382
subst 17154 17157 17158 17269 17383
subst 17150 118 17 17153 17384
subst 17140 561 132 17145 17385
mp 17136 17137 17386
intro 17387
mp 17133 1648 17388
intro 17389
gen 17390
mp 121 1648 17391
intro 17392
dne 17393
mp 17127 1648 17394
intro 17395
gen 17396
mp 136 1648 17397
intro 17398
dne 17399
intro 17400
intro 17401
gen 17402
gen 17403
gen 17404
gen 17405
mp 163 17122 17406
intro 17407
+ 1221 1
= 17409 138
imp 17410 89
all 17411
imp 17412 89
+ 1224 1
= 17414 1221
imp 17415 89
all 17416
imp 17417 89
+ 1221 8
= 17419 138
spec 17416 8 1648
+ 1224 18
= 17422 2744
= 17422 4113
= 17422 1
+ 5 3950
+ 1 17426
+ 561 118
+ 4112 2702
= 1 17429
= 17429 1
+ 17162 2744
+ 17164 5829
= 17433 1
+ 1 3950
+ 5 17435
spec 32 3950 12012
+ 454 2744
+ 5 17438
+ 256 5829
+ 17 17440
= 17441 25
= 17440 1
+ 1 1221
+ 5 1224
= 17445 8
spec 11861 117 11862
refl 17444
law 17448
subst 17446 1221 3950 17447 17449
+ 604 8
+ 5 2053
= 17451 17452
all 17453
spec 34 454 1648
spec 17454 1 17455
spec 4029 117 17456
subst 17443 17444 17435 17450 17457
refl 17439
law 17459
subst 17442 17438 17435 17458 17460
+ 17164 1
+ 17 2048
= 17462 17463
spec 11662 454 11663
spec 17464 2744 17465
subst 17434 17439 17436 17461 17466
subst 17434 17436 17427 17437 17467
+ 17162 118
+ 17164 2702
= 17470 17462
refl 17469
law 17472
subst 17471 118 2744 5816 17473
+ 1 2702
= 17429 17475
refl 17428
law 17477
subst 17476 561 17162 17263 17478
subst 17431 17469 17432 17474 17479
subst 17431 17432 17427 17468 17480
subst 17430 17428 17427 17481 17478
+ 3950 13
+ 132 256
+ 17484 4765
= 17485 1
+ 1 17162
+ 117 17487
+ 5 17164
+ 132 17489
= 17490 1
+ 117 17162
+ 1 17492
+ 132 17164
+ 5 17494
= 17495 8
+ 132 25
= 17497 17077
spec 4275 5 4276
spec 17498 454 17499
refl 17493
law 17501
subst 17496 17492 17426 17500 17502
spec 3960 17162 12156
subst 17491 17493 17427 17503 17504
+ 454 13
+ 117 17506
+ 256 4765
+ 132 17508
= 17509 133
= 17508 1
+ 1 561
+ 5 4112
= 17513 8
refl 17512
law 17515
subst 17514 561 17162 17263 17516
spec 4029 5 17456
subst 17511 17512 17487 17517 17518
refl 17507
law 17520
subst 17510 17506 17487 17519 17521
+ 17484 1
+ 132 2048
= 17523 17524
= 6093 4272
all 17526
spec 23 117 1648
spec 17527 454 17528
spec 17525 13 17529
subst 17486 17507 17488 17522 17530
subst 17486 17488 17427 17505 17531
+ 3950 8
+ 17484 18
= 17534 17523
refl 17533
law 17536
subst 17535 8 13 11958 17537
+ 1 18
= 17422 17539
refl 17419
law 17541
subst 17540 1221 3950 17447 17542
subst 17425 17533 17483 17538 17543
subst 17425 17483 17427 17532 17544
subst 17425 17427 17428 17482 17545
subst 17424 118 17 17153 17546
subst 17423 561 132 17145 17547
mp 17420 17421 17548
intro 17549
mp 17418 1648 17550
intro 17551
gen 17552
mp 121 1648 17553
intro 17554
dne 17555
mp 17413 1648 17556
intro 17557
gen 17558
mp 136 1648 17559
intro 17560
dne 17561
intro 17562
intro 17563
gen 17564
gen 17565
gen 17566
gen 17567
mp 150 17408 17568
intro 17569
= 3958 17
spec 16361 8 1648
+ 454 18
= 17573 1
= 17573 13
= 1 3097
subst 17576 2702 117 1648 9313
refl 117
law 17578
subst 13508 117 2702 17577 17579
+ 1 5829
+ 3097 5
= 1 17582
= 17582 1
+ 9482 5
= 17585 1
+ 5 4262
spec 32 132 12012
+ 17 561
= 17589 25
spec 3971 1 3972
refl 3959
law 17592
subst 17590 133 4262 17591 17593
+ 9482 1
+ 17 2043
= 17595 17596
spec 11662 132 11663
spec 17597 1 17598
subst 17586 3959 17587 17594 17599
subst 17586 17587 17581 17588 17600
= 17582 13
spec 3971 5 3972
refl 3980
law 17604
subst 17602 2702 5829 17603 17605
subst 17584 5845 17581 17601 17606
subst 17583 3980 17581 17607 17605
+ 132 13
+ 454 4765
= 17610 1
+ 5 3097
= 17612 8
refl 17475
law 17614
subst 17613 2702 5829 17603 17615
spec 4030 1 4031
spec 4274 5 17617
subst 17611 17475 17581 17616 17618
= 17573 2043
refl 3958
law 17621
subst 17620 8 13 11958 17622
subst 17574 17609 17581 17619 17623
subst 17574 17581 3980 17608 17624
subst 17575 2702 117 17580 17625
subst 17574 118 17 17153 17626
mp 17571 17572 17627
intro 17628
mp 16363 1648 17629
intro 17630
gen 17631
mp 121 1648 17632
intro 17633
dne 17634
mp 3650 1648 17635
intro 17636
gen 17637
mp 121 1648 17638
intro 17639
dne 17640
intro 17641
intro 17642
gen 17643
gen 17644
gen 17645
mp 131 17570 17646
intro 17647
= 2787 1
spec 111 0 1648
= 2789 1
subst 17651 5 1 1648 2793
mp 17649 17650 17652
intro 17653
intro 17654
gen 17655
gen 17656
mp 116 17648 17657
intro 17658
= 4658 198
spec 105 51 1648
subst 1144 198 221 4674 4216
subst 4662 221 198 17662 4660
mp 17660 17661 17663
intro 17664
gen 17665
mp 108 17659 17666
intro 17667
spec 100 1 1648
spec 3 1 1648
mp 3 17669 17670
intro 17671
gen 17672
mp 103 17668 17673
intro 17674
= 4545 1
spec 95 0 1648
mp 17676 17677 4547
intro 17678
gen 17679
mp 98 17675 17680
intro 17681
* 1 0
= 17683 0
spec 90 0 1648
mul0 1
law 17686
mp 17684 17685 17687
intro 17688
gen 17689
mp 93 17682 17690
intro 17691
* 69 198
* 5 198
* 17 17694
= 17693 17695
imp 84 17696
all 17697
* 59 0
* 5 17683
= 17699 17700
ind 84
* 69 0
= 17703 1
= 4541 70
= 1 4539
refl 17683
law 17707
subst 17706 17683 0 17687 17708
refl 4539
law 17710
subst 17705 0 17683 17709 17711
= 1 4541
subst 17713 4539 0 4550 17711
subst 5186 4539 17700 17712 17714
mul0 59
law 17716
subst 17704 0 17700 17715 17717
mp 17701 17702 17718
* 438 6
= 17720 1
+ 82 69
* 438 5
+ 17723 438
= 17724 1
+ 83 69
+ 14936 438
= 17727 1
+ 59 5
* 17 17729
+ 69 17
* 117 17731
= 17732 343
= 1 1464
mulS 5 1
law 17735
refl 17694
law 17737
subst 17734 17694 17729 17736 17738
refl 17730
law 17740
subst 17733 17729 17694 17739 17741
= 1 17732
* 117 1452
+ 14936 343
= 17744 17745
spec 2772 59 2773
spec 17746 5 17747
subst 17743 17730 17726 17748 17741
subst 17728 17730 17695 17742 17749
= 17724 2757
refl 17722
law 17752
subst 17751 82 83 1648 17753
subst 17725 17726 17695 17750 17754
mulS 69 1
law 17756
subst 17721 17722 17695 17755 17757
intro 17758
gen 17759
mp 17698 17719 17760
gen 17761
gen 17762
mp 87 17692 17763
intro 17764
* 1181 5
= 17766 1
* 1 18
* 5 1181
= 17769 1
+ 4764 64
+ 4773 2614
= 17772 1
+ 70 64
+ 153 2614
+ 153 1
= 17775 17776
spec 66 1 1648
spec 65 5 17778
refl 17774
law 17780
subst 17777 64 59 17779 17781
= 17772 2615
spec 65 17 17778
refl 17771
law 17785
subst 17783 4764 70 17784 17786
subst 17773 17774 77 17782 17787
* 5 118
+ 4773 59
= 17789 17790
spec 73 17 11805
spec 17791 5 17792
subst 17770 17771 77 17788 17793
* 1181 1
* 1 1181
= 17795 17796
spec 66 18 1648
spec 17797 1 17798
subst 17767 17768 77 17794 17799
gen 17800
gen 17801
gen 17802
mp 81 17765 17803
intro 17804
* 17 16918
+ 69 4759
= 17806 17807
imp 72 17808
all 17809
* 5 4545
+ 59 4539
= 17811 17812
ind 72
* 17 2787
= 17815 1
= 69 1
+ 59 0
+ 69 0
= 17819 1452
refl 17818
law 17821
subst 17820 0 4539 17714 17822
= 1 17819
add0 59
law 17825
subst 17824 17818 59 17826 17822
subst 17817 17818 17812 17823 17827
= 17815 70
refl 17811
law 17830
subst 17829 4545 1 4547 17831
subst 17816 59 17812 17828 17832
mp 17813 17814 17833
* 117 16932
= 17835 1
* 17 9
s 18
* 117 17838
= 17839 1
+ 68 17
* 117 18
+ 17842 117
= 17843 1
+ 71 17
+ 438 153
+ 17846 117
= 17847 1
+ 70 17
+ 69 17849
+ 153 117
+ 438 17851
= 17852 2688
= 1 4767
mulS 17 1
law 17855
subst 17854 4759 17849 17856 4813
refl 17850
law 17858
subst 17853 17849 4759 17857 17859
+ 17846 1
+ 438 17776
= 17861 17862
+ 2576 5
+ 17864 1
+ 2576 8
= 17865 17866
all 17867
spec 23 69 1648
spec 17868 70 17869
spec 17863 17 17870
subst 17848 17850 17807 17860 17871
= 17843 2744
refl 17841
law 17874
subst 17873 68 71 1648 17875
subst 17844 17845 17807 17872 17876
mulS 17 8
law 17878
subst 17840 17841 17807 17877 17879
= 17835 343
addS 5 1
law 17882
refl 17806
law 17884
subst 17881 16918 9 17883 17885
subst 17836 17837 17807 17880 17886
intro 17887
gen 17888
mp 17810 17834 17889
gen 17890
gen 17891
mp 75 17805 17892
intro 17893
= 17694 15801
imp 65 17895
all 17896
= 17683 48
ind 65
= 4539 1
* 0 5
= 1 17901
spec 49 1 1648
refl 48
law 17904
subst 17902 48 0 17903 17905
subst 17900 0 48 17906 17687
mp 17898 17899 17907
= 1464 1
= 17731 1
+ 64 5
* 6 17
= 1 17912
spec 62 1 1648
spec 61 5 17914
refl 15801
law 17916
subst 17913 15801 17911 17915 17917
= 17731 42
refl 17729
law 17920
subst 17919 59 64 1648 17921
subst 17910 17911 15801 17918 17922
subst 17909 17729 15801 17923 17736
intro 17924
gen 17925
mp 17897 17908 17926
gen 17927
mp 67 17894 17928
intro 17929
* 6 198
+ 17694 198
= 17931 17932
imp 61 17933
all 17934
+ 17683 0
= 15925 17936
ind 61
= 15929 1
+ 4539 0
= 1 17940
add0 17683
law 17942
refl 17936
law 17944
subst 17941 17936 17683 17943 17945
subst 5186 17683 17936 17946 17709
subst 17939 0 17936 17947 15933
mp 17937 17938 17948
* 173 6
= 17950 1
+ 14491 173
= 17952 1
+ 60 6
+ 69 5
+ 17955 173
= 17956 1
+ 60 5
s 17958
+ 17955 17
s 17960
= 17961 1
+ 17729 1
s 17963
+ 17731 5
s 17965
= 17966 1
+ 17729 198
+ 17731 6
= 17969 16920
refl 17968
law 17971
subst 17970 17729 17694 17739 17972
= 1 17969
addS 17729 1
law 17975
subst 17974 17968 17964 17976 17972
subst 17967 17968 17932 17973 17977
= 17961 198
+ 17955 1
+ 1452 5
= 17980 17981
+ 531 1
+ 2688 5
= 17983 17984
all 17985
spec 29 59 1648
spec 17986 1 17987
spec 17982 5 17988
refl 17959
law 17990
subst 17979 17958 17963 17989 17991
subst 17962 17964 17932 17978 17992
addS 60 5
law 17994
subst 17957 17959 17932 17993 17995
= 17952 16924
subst 17997 58 60 1648 16049
subst 17953 17954 17932 17996 17998
mulS 6 1
law 18000
subst 17951 16047 17932 17999 18001
intro 18002
gen 18003
mp 17935 17949 18004
gen 18005
mp 63 17930 18006
intro 18007
* 51 198
= 18009 198
imp 56 18010
all 18011
= 16603 0
ind 56
mp 18013 18014 16683
* 51 6
= 18016 1
+ 55 51
+ 222 51
= 18019 1
+ 55 0
s 18021
+ 222 0
s 18023
= 18024 1
s 55
= 223 198
refl 18026
law 18028
subst 18027 55 1 1648 18029
= 18024 198
add0 55
law 18032
refl 18022
law 18034
subst 18031 18021 55 18033 18035
subst 18025 18026 198 18030 18036
addS 55 0
law 18038
subst 18020 18022 198 18037 18039
mulS 51 1
law 18041
subst 18017 18018 198 18040 18042
intro 18043
gen 18044
mp 18012 18015 18045
mp 57 18008 18046
intro 18047
= 11754 1
+ 17683 1
+ 4539 5
= 18051 1
= 18051 13
refl 18050
law 18054
subst 18053 17683 0 17687 18055
subst 18052 2 1 17670 18056
mulS 1 0
law 18058
subst 18049 18050 1 18057 18059
gen 18060
mp 54 18048 18061
intro 18062
* 0 198
= 18064 0
imp 49 18065
all 18066
* 0 0
= 18068 0
ind 49
mul0 0
law 18071
mp 18069 18070 18072
* 0 6
= 18074 1
+ 48 0
+ 17901 0
= 18077 1
add0 48
law 18079
subst 18078 48 0 1648 18080
mulS 0 1
law 18082
subst 18075 18076 0 18081 18083
intro 18084
gen 18085
mp 18067 18073 18086
mp 50 18063 18087
intro 18088
= 118 25
imp 18090 6801
= 133 8
= 132 5
imp 18092 18093
all 18094
spec 40 17 1648
spec 18095 5 18096
spec 18091 1 18097
= 140 1
= 16974 1
spec 14 5 4659
subst 18100 13 8 18101 1648
subst 18099 42 8 18102 17010
mp 36 18098 18103
intro 18104
gen 18105
gen 18106
gen 18107
mp 47 18089 18108
intro 18109
+ 17 198
= 18111 16918
imp 18112 37
imp 38 18113
all 18114
= 2787 4545
imp 18116 109
ind 38
subst 17651 4545 1 4547 1648
subst 3399 2787 1 18119 3577
intro 18120
mp 18117 18118 18121
= 16970 9
inj 25 8
law 18124
+ 117 6
= 18126 1
subst 18127 16918 9 17883 1648
= 1 18126
addS 17 1
law 18130
refl 18111
law 18132
subst 18129 18111 16970 18131 18133
subst 16972 18111 9 18128 18134
mp 18123 18125 18135
mp 36 1648 18136
intro 18137
intro 18138
gen 18139
mp 18115 18122 18140
gen 18141
gen 18142
mp 41 18110 18143
intro 18144
+ 117 18
= 18146 1
+ 1181 5
= 18148 1
+ 4765 1
+ 4252 1
= 18151 12425
spec 11662 17 11663
spec 18152 1 18153
= 18148 13
refl 19
law 18156
subst 18155 18 4765 4829 18157
subst 18149 18150 31 18154 18158
= 1 18148
+ 1181 1
= 18161 12424
spec 3982 5 3983
spec 18162 1 18163
subst 18160 19 20 18164 18157
subst 18147 19 31 18159 18165
gen 18166
gen 18167
gen 18168
mp 35 18145 18169
intro 18170
+ 17 13
+ 140 17
= 1 18173
spec 3982 1 3983
spec 11661 5 18175
refl 26
law 18177
subst 18174 26 18172 18176 18178
= 18146 118
refl 20
law 18181
subst 18180 8 13 11958 18182
subst 18147 18172 26 18179 18183
subst 18149 20 26 18184 18164
gen 18185
gen 18186
gen 18187
mp 30 18171 18188
intro 18189
+ 18 198
+ 17 16918
= 18191 18192
imp 21 18193
all 18194
+ 8 0
+ 5 4545
= 18196 18197
ind 21
+ 18 0
= 18200 1
= 18 25
refl 4545
law 18203
subst 3571 4545 1 4547 18204
refl 8
law 18206
subst 18202 1 4545 18205 18207
add0 8
law 18209
subst 18201 8 18197 18208 18210
mp 18198 18199 18211
+ 1181 6
= 18213 1
s 19
s 18148
= 18216 1
s 20
s 18146
= 18219 1
+ 17 9
+ 117 17838
= 18222 118
= 1 16932
subst 18224 16918 9 17883 16944
refl 18221
law 18226
subst 18223 9 16918 18225 18227
= 1 18222
addS 17 8
law 18230
subst 18229 18221 18218 18231 18227
subst 18220 18221 18192 18228 18232
= 18216 198
refl 18215
law 18235
subst 18234 19 20 1648 18236
subst 18217 18218 18192 18233 18237
addS 18 1
law 18239
subst 18214 18215 18192 18238 18240
intro 18241
gen 18242
mp 18195 18212 18243
gen 18244
gen 18245
mp 24 18190 18246
intro 18247
= 16918 14250
imp 14 18249
all 18250
= 4545 2
ind 14
= 1 6083
refl 2
law 18255
subst 18254 2 1 17670 18256
subst 17649 1 2 18257 4547
mp 18252 18253 18258
= 17838 1
s 13
= 1 14253
spec 11 1 1648
spec 10 5 18263
subst 18262 14250 18261 18264 14283
= 17838 198
refl 9
law 18267
subst 18266 8 13 1648 18268
subst 18260 18261 14250 18265 18269
subst 16933 9 14250 18270 17883
intro 18271
gen 18272
mp 18251 18259 18273
gen 18274
mp 16 18248 18275
intro 18276
+ 6 198
s 16918
= 18278 18279
imp 10 18280
all 18281
+ 198 0
= 18283 4663
ind 10
+ 6 0
= 18286 1
subst 16873 1 4545 18205 4216
add0 198
law 18289
subst 18287 198 4663 18288 18290
mp 18284 18285 18291
+ 173 6
= 18293 1
s 7
s 14256
= 18296 1
s 9
s 17838
= 18299 198
refl 18298
law 18301
subst 18300 9 16918 18225 18302
= 18296 198
refl 18295
law 18305
subst 18304 7 9 1648 18306
subst 18297 18298 18279 18303 18307
addS 6 1
law 18309
subst 18294 18295 18279 18308 18310
intro 18311
gen 18312
mp 18282 18292 18313
gen 18314
mp 12 18277 18315
intro 18316
+ 0 198
= 18318 198
imp 3 18319
all 18320
= 16700 0
ind 3
mp 18322 18323 16702
+ 0 6
= 18325 1
s 2
s 6083
= 18328 198
refl 18327
law 18330
subst 18329 2 1 1648 18331
addS 0 1
law 18333
subst 18326 18327 198 18332 18334
intro 18335
gen 18336
mp 18321 18324 18337
mp 4 18317 18338"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 + n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n1 + n3)) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + (n1 + n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + (n0 * n4))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n0) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ (n3 + (n2 * n4))) + n7) = (Nat.succ ((Nat.succ (n1 + (n0 * n4))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + (n0 * n4))) * n6))) + (n3 + (n2 * n4)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((((n0 = 0) → (n3 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n0) → False)) → False) → ((((n0 * n3) + n7) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10))) → False)) → False) → False)) → False)) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n0) → False)) → False) → (((∀ n12 : Nat, (((n11 * n12) = n9) → False)) → False) → (n11 = (Nat.succ 0))))) → False) → ((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n1 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n2)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = (n5 + (n4 * (Nat.succ n3)))) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 + n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n1 + n3)) + n6) = (Nat.succ ((Nat.succ (n0 + n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + n2)) * n5))) + (n1 + n3))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∀ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + (n0 * n4)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n0)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n3 + (n2 * n4))) + n7) = (Nat.succ ((Nat.succ (n1 + (n0 * n4))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + (n0 * n4))) * n6))) + (n3 + (n2 * n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → ((((n0 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n0)) ∧ (((n0 * n3) + n7) = n2))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n1 + n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → ((∃ n11 : Nat, (((Nat.succ (Nat.succ n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (Nat.succ n10)))))) ∧ (((∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n0)) → ((∃ n12 : Nat, ((n11 * n12) = n9)) → (n11 = (Nat.succ 0))))) → False) → ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n10)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n1 + n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + n2)) * n8))) + n6)))))))) → (∃ n7 : Nat, ((n6 + n7) = (n5 + (n4 * (Nat.succ n3))))))))))))))))))))) :=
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
