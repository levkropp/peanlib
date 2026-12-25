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
  peanis_table% "v n6
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
v n4
= 10 11
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 9 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
= 14 11
imp 25 5
all 26
imp 27 5
v n1
+ 11 29
v n3
= 30 31
imp 28 32
+ 11 1
= 34 3
imp 35 5
all 36
imp 37 5
= 29 19
imp 38 39
imp 40 5
imp 33 41
imp 42 5
= 2 11
imp 44 5
all 45
imp 46 5
= 14 31
imp 47 48
= 34 0
imp 50 5
all 51
imp 52 5
= 1 19
imp 53 54
imp 55 5
imp 49 56
imp 57 5
+ 9 29
= 59 1
s 29
+ 61 1
= 62 31
imp 63 5
all 64
imp 65 5
+ 31 1
+ 0 67
= 14 68
imp 66 69
all 70
imp 71 5
imp 60 72
imp 73 5
imp 28 74
imp 8 75
imp 58 76
imp 43 77
imp 24 78
all 79
all 80
all 81
all 82
all 83
all 84"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 54 0
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 0
= 28 8
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 0
= 97 20
imp 98 83
all 99
imp 100 83
= 97 8
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
v n4
+ 111 0
= 112 96
imp 113 83
all 114
imp 115 83
+ 111 20
+ 117 0
+ 96 8
= 118 119
imp 120 83
all 121
imp 122 83
imp 92 123
imp 116 124
all 125
all 126
all 127
all 128
s 20
+ 130 0
= 131 9
imp 132 83
all 133
imp 134 83
imp 92 135
all 136
all 137
= 10 8
imp 139 83
all 140
imp 141 83
imp 142 83
all 143
= 0 1
imp 145 83
s 0
= 8 147
imp 148 83
all 149
imp 150 83
imp 146 151
all 152
imp 92 83
= 11 20
imp 155 83
all 156
imp 157 83
imp 154 158
all 159
all 160
imp 88 83
= 131 8
imp 163 83
all 164
imp 165 83
imp 162 166
imp 92 167
all 168
all 169
imp 158 88
imp 92 171
all 172
all 173
= 28 96
imp 175 83
all 176
imp 177 83
imp 178 155
imp 101 145
imp 180 83
imp 179 181
imp 182 83
imp 183 179
all 184
all 185
all 186
= 10 20
imp 188 83
all 189
imp 190 83
imp 154 191
all 192
all 193
imp 166 83
imp 195 158
all 196
all 197
= 96 8
= 20 0
+ 96 20
= 201 11
imp 200 202
imp 199 203
all 204
all 205
all 206
all 207
+ 54 0
= 147 209
all 210
* 1 20
+ 212 0
= 8 213
imp 88 214
all 215
all 216
all 217
v n6
v n5
+ 219 220
= 221 20
+ 111 96
= 223 8
* 219 0
+ 225 111
* 220 0
+ 227 96
+ 226 228
+ 70 8
= 229 230
imp 224 231
imp 222 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
+ 220 20
= 241 111
+ 111 8
= 243 96
+ 220 0
= 245 96
= 21 0
imp 246 247
imp 244 248
imp 242 249
all 250
all 251
all 252
all 253
all 254
all 255
= 10 96
imp 257 83
all 258
imp 259 83
+ 219 97
= 245 261
imp 260 262
all 263
hyp
+ 219 96
= 266 220
+ 219 0
= 268 111
= 201 0
imp 269 270
imp 242 271
imp 267 272
v n7
+ 274 111
= 275 219
+ 219 8
= 277 220
+ 274 0
= 279 220
= 243 0
imp 280 281
imp 278 282
imp 276 283
all 284
v n8
+ 286 20
= 287 274
+ 274 8
= 289 219
+ 286 0
= 291 219
imp 292 247
imp 290 293
imp 288 294
all 295
all 296
v n9
+ 298 20
= 299 286
+ 286 8
= 301 96
+ 298 0
= 303 96
imp 304 247
imp 302 305
imp 300 306
all 307
all 308
all 309
v n10
+ 311 20
= 312 111
+ 311 0
= 314 96
imp 315 247
imp 244 316
imp 313 317
all 318
all 319
all 320
all 321
spec 255 220 265
spec 322 111 323
spec 310 96 324
spec 297 20 325
spec 285 8 326
spec 273 0 327
mp 242 328 265
mp 244 329 265
mp 246 330 265
intro 331
imp 269 83
all 333
imp 334 83
imp 335 246
= 112 219
imp 337 83
all 338
imp 339 83
imp 340 145
imp 341 83
imp 336 342
imp 343 83
imp 280 83
all 345
imp 346 83
imp 347 269
= 245 274
imp 349 83
all 350
imp 351 83
imp 352 145
imp 353 83
imp 348 354
imp 355 83
imp 356 348
= 28 219
imp 358 83
all 359
imp 360 83
= 11 220
imp 361 362
= 268 20
imp 364 83
all 365
imp 366 83
imp 367 145
imp 368 83
imp 363 369
imp 370 83
imp 371 363
all 372
spec 186 96 265
spec 373 220 374
spec 357 0 375
mp 344 376 265
= 245 111
imp 378 83
all 379
imp 380 83
= 268 220
imp 382 83
all 383
imp 384 83
= 279 219
imp 386 83
all 387
imp 388 83
= 268 8
imp 390 83
all 391
imp 392 83
= 279 8
imp 394 83
all 395
imp 396 83
imp 393 397
imp 389 398
= 291 20
imp 400 83
all 401
imp 402 83
= 291 8
imp 404 83
all 405
imp 406 83
imp 92 407
imp 403 408
all 409
spec 109 220 265
spec 410 111 411
spec 399 96 412
mp 385 413 265
mp 381 414 265
mp 335 377 415
mp 246 332 416
intro 417
imp 381 244
= 112 220
imp 420 83
all 421
imp 422 83
= 8 1
imp 423 424
imp 425 83
imp 419 426
imp 427 83
imp 385 378
= 245 219
imp 430 83
all 431
imp 432 83
imp 433 145
imp 434 83
imp 429 435
imp 436 83
imp 437 429
spec 373 111 374
spec 438 8 439
mp 428 440 265
mp 381 441 265
mp 244 418 442
intro 443
imp 385 242
= 20 1
imp 433 446
imp 447 83
imp 445 448
imp 449 83
imp 389 382
= 268 274
imp 452 83
all 453
imp 454 83
imp 455 145
imp 456 83
imp 451 457
imp 458 83
imp 459 451
= 28 274
imp 461 83
all 462
imp 463 83
= 11 219
imp 464 465
= 279 20
imp 467 83
all 468
imp 469 83
imp 470 145
imp 471 83
imp 466 472
imp 473 83
imp 474 466
all 475
spec 186 111 265
spec 476 220 477
spec 460 20 478
mp 450 479 265
mp 385 480 265
mp 242 444 481
mp 247 265 482
+ 274 243
= 16 484
= 0 219
= 0 275
imp 389 267
= 96 1
imp 455 489
imp 490 83
imp 488 491
imp 492 83
= 291 274
imp 494 83
all 495
imp 496 83
imp 497 386
= 279 286
imp 499 83
all 500
imp 501 83
imp 502 145
imp 503 83
imp 498 504
imp 505 83
imp 506 498
= 28 286
imp 508 83
all 509
imp 510 83
= 11 274
imp 511 512
imp 403 145
imp 514 83
imp 513 515
imp 516 83
imp 517 513
all 518
spec 186 220 265
spec 519 219 520
spec 507 96 521
mp 493 522 265
mp 389 523 265
refl 266
law 525
subst 487 266 220 524 526
refl 220
law 528
subst 486 220 266 527 529
+ 275 8
= 531 0
+ 96 219
+ 0 533
= 0 484
= 484 0
+ 0 96
+ 219 537
+ 8 111
+ 274 539
= 540 0
+ 0 266
+ 8 275
= 543 11
+ 0 274
= 279 545
spec 18 219 265
spec 546 96 547
refl 542
law 549
subst 544 266 533 548 550
+ 274 11
+ 8 279
= 552 553
+ 286 11
+ 8 291
= 555 556
all 557
spec 37 219 265
spec 558 0 559
spec 554 96 560
subst 541 542 534 551 561
= 484 279
+ 0 111
= 112 564
spec 18 96 265
spec 565 0 566
refl 261
law 568
subst 563 97 537 567 569
subst 536 538 534 562 570
subst 535 261 534 571 569
+ 533 0
+ 111 274
+ 574 8
= 575 0
+ 0 219
+ 96 577
+ 111 11
+ 8 112
= 579 580
+ 220 11
+ 8 245
= 582 583
all 584
spec 37 96 265
spec 585 0 586
spec 581 219 587
+ 96 268
+ 111 289
= 590 112
spec 546 0 547
refl 589
law 593
subst 591 268 577 592 594
+ 574 0
+ 111 279
= 596 597
+ 220 8
+ 599 0
= 600 582
all 601
spec 26 96 265
spec 602 219 603
spec 598 0 604
subst 576 589 578 595 605
subst 576 578 534 588 606
= 531 16
+ 266 0
refl 609
law 610
subst 608 266 533 548 611
subst 532 573 534 607 612
subst 532 534 261 572 613
subst 485 266 220 530 614
intro 615
gen 616
mp 264 483 617
intro 618
intro 619
intro 620
intro 621
intro 622
intro 623
gen 624
gen 625
gen 626
gen 627
gen 628
gen 629
intro 630
= 11 201
imp 632 83
all 633
imp 634 83
+ 201 0
= 636 8
imp 637 83
all 638
imp 639 83
+ 223 0
= 641 8
imp 642 83
all 643
imp 644 83
= 11 223
imp 646 83
all 647
imp 648 83
imp 649 270
imp 645 650
spec 173 21 265
spec 651 0 652
= 10 201
imp 654 83
all 655
imp 656 83
imp 657 83
spec 197 0 265
spec 196 21 659
+ 220 111
+ 661 277
+ 662 201
s 663
+ 664 0
= 665 663
imp 666 83
all 667
imp 668 83
+ 223 245
+ 670 21
spec 143 671 265
+ 266 241
+ 673 111
+ 674 9
+ 675 0
= 676 663
imp 677 83
all 678
imp 679 83
= 665 675
imp 681 83
all 682
imp 683 83
+ 274 20
+ 221 685
+ 686 223
s 687
+ 688 0
+ 275 266
+ 690 220
+ 691 130
= 689 692
imp 693 83
all 694
imp 695 83
+ 692 0
= 697 8
imp 698 83
all 699
imp 700 83
= 689 8
imp 702 83
all 703
imp 704 83
imp 701 705
imp 696 706
+ 274 219
+ 286 96
+ 708 709
+ 710 661
s 711
+ 712 0
= 713 20
imp 714 83
all 715
imp 716 83
= 713 8
imp 718 83
all 719
imp 720 83
imp 92 721
imp 717 722
all 723
+ 241 243
+ 725 96
+ 726 147
s 671
spec 109 728 265
spec 724 727 729
spec 707 671 730
+ 728 1
= 732 727
spec 682 1 265
+ 664 1
= 735 0
* 54 8
* 54 20
* 54 96
* 54 111
* 54 220
+ 741 54
+ 740 742
+ 739 743
+ 738 744
+ 737 745
+ 55 746
= 0 675
= 675 0
+ 741 1
+ 740 750
+ 739 751
+ 738 752
+ 737 753
+ 51 754
* 1 8
* 1 96
* 1 111
* 1 220
+ 759 54
+ 758 760
+ 757 761
+ 212 762
+ 756 763
+ 55 764
+ 755 765
+ 754 764
= 767 746
+ 1 54
= 769 54
* 54 219
+ 771 1
+ 741 772
+ 740 773
+ 739 774
+ 738 775
* 1 219
+ 777 54
+ 759 778
+ 758 779
+ 757 780
+ 212 781
+ 776 782
+ 771 54
+ 741 784
+ 740 785
+ 739 786
+ 738 787
= 783 788
+ 51 776
+ 55 782
+ 790 791
+ 55 788
= 792 793
imp 789 794
imp 770 795
* 54 274
+ 797 1
+ 771 798
+ 741 799
+ 740 800
+ 739 801
* 1 274
+ 803 54
+ 777 804
+ 759 805
+ 758 806
+ 757 807
+ 802 808
= 809 8
+ 51 802
+ 55 808
+ 811 812
+ 55 8
= 813 814
imp 810 815
imp 770 816
all 817
= 769 20
* 54 286
+ 820 1
+ 797 821
+ 771 822
+ 741 823
+ 740 824
* 1 286
+ 826 54
+ 803 827
+ 777 828
+ 759 829
+ 758 830
+ 825 831
= 832 8
+ 51 825
+ 55 831
+ 834 835
= 836 230
imp 833 837
imp 819 838
all 839
all 840
* 54 298
+ 842 1
+ 820 843
+ 797 844
+ 771 845
+ 741 846
+ 847 96
= 848 8
+ 51 847
+ 55 96
+ 850 851
= 852 230
imp 849 853
imp 819 854
all 855
all 856
all 857
+ 51 111
+ 859 851
= 860 230
imp 224 861
imp 819 862
all 863
all 864
all 865
all 866
+ 1 220
= 868 20
+ 859 228
= 870 230
imp 224 871
imp 869 872
all 873
all 874
all 875
all 876
all 877
spec 239 1 265
spec 878 54 879
spec 867 754 880
spec 858 764 881
spec 841 54 882
spec 818 746 883
spec 796 0 884
spec 6 54 265
mp 770 885 886
+ 753 763
= 888 745
+ 54 1
= 890 54
+ 775 781
= 892 787
+ 55 775
+ 51 781
+ 894 895
+ 55 787
= 896 897
imp 893 898
imp 891 899
+ 801 807
= 901 8
+ 55 801
+ 51 807
+ 903 904
= 905 814
imp 902 906
imp 891 907
all 908
= 890 20
+ 824 830
= 911 8
+ 55 824
+ 51 830
+ 913 914
= 915 230
imp 912 916
imp 910 917
all 918
all 919
+ 846 96
= 921 8
+ 55 846
+ 51 96
+ 923 924
= 925 230
imp 922 926
imp 910 927
all 928
all 929
all 930
+ 55 111
+ 932 924
= 933 230
imp 224 934
imp 910 935
all 936
all 937
all 938
all 939
+ 54 220
= 941 20
+ 932 228
= 943 230
imp 224 944
imp 942 945
all 946
all 947
all 948
all 949
all 950
spec 239 54 265
spec 951 1 952
spec 940 753 953
spec 931 763 954
spec 920 54 955
spec 909 745 956
spec 900 8 957
spec 3 54 265
mp 891 958 959
+ 752 762
= 961 744
+ 774 780
= 963 786
+ 55 774
+ 51 780
+ 965 966
+ 55 786
= 967 968
imp 964 969
imp 891 970
+ 800 806
= 972 8
+ 55 800
+ 51 806
+ 974 975
= 976 814
imp 973 977
imp 891 978
all 979
+ 823 829
= 981 8
+ 55 823
+ 51 829
+ 983 984
= 985 230
imp 982 986
imp 910 987
all 988
all 989
+ 845 96
= 991 8
+ 55 845
+ 993 924
= 994 230
imp 992 995
imp 910 996
all 997
all 998
all 999
spec 940 752 953
spec 1000 762 1001
spec 990 54 1002
spec 980 744 1003
spec 971 20 1004
mp 891 1005 959
+ 751 761
= 1007 743
+ 773 779
= 1009 785
+ 55 773
+ 51 779
+ 1011 1012
+ 55 785
= 1013 1014
imp 1010 1015
imp 891 1016
+ 799 805
= 1018 8
+ 55 799
+ 51 805
+ 1020 1021
= 1022 814
imp 1019 1023
imp 891 1024
all 1025
+ 822 828
= 1027 8
+ 55 822
+ 51 828
+ 1029 1030
= 1031 230
imp 1028 1032
imp 910 1033
all 1034
all 1035
+ 844 96
= 1037 8
+ 55 844
+ 1039 924
= 1040 230
imp 1038 1041
imp 910 1042
all 1043
all 1044
all 1045
spec 940 751 953
spec 1046 761 1047
spec 1036 54 1048
spec 1026 743 1049
spec 1017 96 1050
mp 891 1051 959
+ 750 760
= 1053 742
+ 772 778
= 1055 784
+ 55 772
+ 51 778
+ 1057 1058
+ 55 784
= 1059 1060
imp 1056 1061
imp 891 1062
+ 798 804
= 1064 8
+ 55 798
+ 51 804
+ 1066 1067
= 1068 814
imp 1065 1069
imp 891 1070
all 1071
+ 821 827
= 1073 8
+ 55 821
+ 51 827
+ 1075 1076
= 1077 230
imp 1074 1078
imp 910 1079
all 1080
all 1081
+ 843 96
= 1083 8
+ 55 843
+ 1085 924
= 1086 230
imp 1084 1087
imp 910 1088
all 1089
all 1090
all 1091
spec 940 750 953
spec 1092 760 1093
spec 1082 54 1094
spec 1072 742 1095
spec 1063 111 1096
mp 891 1097 959
+ 55 1
+ 51 54
+ 1099 1100
+ 55 54
= 1101 1102
imp 770 1103
imp 891 1104
= 769 8
= 1101 814
imp 1106 1107
imp 891 1108
all 1109
= 1101 230
imp 1106 1111
imp 910 1112
all 1113
all 1114
+ 1 96
= 1116 8
+ 1099 924
= 1118 230
imp 1117 1119
imp 910 1120
all 1121
all 1122
all 1123
spec 940 1 953
spec 1124 54 1125
spec 1115 54 1126
spec 1110 54 1127
spec 1105 220 1128
mp 891 1129 959
mp 770 1130 886
mp 1054 1098 1131
mp 1008 1052 1132
mp 962 1006 1133
mp 889 960 1134
mp 768 887 1135
= 147 765
= 726 755
+ 756 776
= 674 1139
= 9 0
+ 1139 0
= 675 1142
imp 1141 1143
imp 1140 1144
= 691 8
= 130 0
= 692 11
imp 1147 1148
imp 1146 1149
all 1150
+ 286 220
+ 1152 275
+ 1153 219
= 1154 8
+ 1154 20
= 1156 11
imp 200 1157
imp 1155 1158
all 1159
all 1160
spec 207 726 265
spec 1161 147 1162
spec 1151 755 1163
spec 1145 765 1164
= 674 0
+ 757 751
+ 738 1167
+ 737 1168
+ 51 1169
+ 759 1
+ 758 1171
+ 739 1172
+ 212 1173
+ 756 1174
+ 51 1175
+ 1170 1176
+ 1169 1175
= 1178 754
+ 1 1
= 1180 1
+ 758 773
+ 739 1182
+ 738 1183
+ 777 1
+ 759 1185
+ 740 1186
+ 757 1187
+ 212 1188
+ 1184 1189
= 1190 776
+ 51 1184
+ 51 1189
+ 1192 1193
= 1194 790
imp 1191 1195
imp 1181 1196
+ 759 799
+ 740 1198
+ 739 1199
+ 803 1
+ 777 1201
+ 741 1202
+ 758 1203
+ 757 1204
+ 1200 1205
= 1206 8
+ 51 1200
+ 51 1205
+ 1208 1209
+ 51 8
= 1210 1211
imp 1207 1212
imp 1181 1213
all 1214
= 1180 20
+ 777 822
+ 741 1217
+ 740 1218
+ 826 1
+ 803 1220
+ 771 1221
+ 759 1222
+ 758 1223
+ 1219 1224
= 1225 8
+ 51 1219
+ 51 1224
+ 1227 1228
= 1229 230
imp 1226 1230
imp 1216 1231
all 1232
all 1233
+ 803 844
+ 771 1235
+ 741 1236
+ 1237 96
= 1238 8
+ 51 1237
+ 1240 924
= 1241 230
imp 1239 1242
imp 1216 1243
all 1244
all 1245
all 1246
+ 859 924
= 1248 230
imp 224 1249
imp 1216 1250
all 1251
all 1252
all 1253
all 1254
spec 878 1 879
spec 1255 1169 1256
spec 1247 1175 1257
spec 1234 1 1258
spec 1215 754 1259
spec 1197 0 1260
spec 3 1 265
mp 1181 1261 1262
+ 1168 1174
= 1264 753
+ 1183 1188
= 1266 775
+ 55 1183
+ 51 1188
+ 1268 1269
= 1270 894
imp 1267 1271
imp 891 1272
+ 1199 1204
= 1274 8
+ 55 1199
+ 51 1204
+ 1276 1277
= 1278 814
imp 1275 1279
imp 891 1280
all 1281
+ 1218 1223
= 1283 8
+ 55 1218
+ 51 1223
+ 1285 1286
= 1287 230
imp 1284 1288
imp 910 1289
all 1290
all 1291
+ 1236 96
= 1293 8
+ 55 1236
+ 1295 924
= 1296 230
imp 1294 1297
imp 910 1298
all 1299
all 1300
all 1301
spec 940 1168 953
spec 1302 1174 1303
spec 1292 54 1304
spec 1282 753 1305
spec 1273 8 1306
mp 891 1307 959
+ 1167 1173
= 1309 752
+ 1182 1187
= 1311 774
+ 55 1182
+ 51 1187
+ 1313 1314
= 1315 965
imp 1312 1316
imp 891 1317
+ 1198 1203
= 1319 8
+ 55 1198
+ 51 1203
+ 1321 1322
= 1323 814
imp 1320 1324
imp 891 1325
all 1326
+ 1217 1222
= 1328 8
+ 55 1217
+ 51 1222
+ 1330 1331
= 1332 230
imp 1329 1333
imp 910 1334
all 1335
all 1336
+ 1235 96
= 1338 8
+ 55 1235
+ 1340 924
= 1341 230
imp 1339 1342
imp 910 1343
all 1344
all 1345
all 1346
spec 940 1167 953
spec 1347 1173 1348
spec 1337 54 1349
spec 1327 752 1350
spec 1318 20 1351
mp 891 1352 959
+ 751 1172
= 1354 751
+ 773 1186
= 1356 773
+ 51 773
+ 55 1186
+ 1358 1359
= 1360 1011
imp 1357 1361
imp 770 1362
+ 799 1202
= 1364 8
+ 51 799
+ 55 1202
+ 1366 1367
= 1368 814
imp 1365 1369
imp 770 1370
all 1371
+ 822 1221
= 1373 8
+ 51 822
+ 55 1221
+ 1375 1376
= 1377 230
imp 1374 1378
imp 819 1379
all 1380
all 1381
+ 51 844
+ 1383 851
= 1384 230
imp 1038 1385
imp 819 1386
all 1387
all 1388
all 1389
spec 867 751 880
spec 1390 1172 1391
spec 1382 54 1392
spec 1372 751 1393
spec 1363 96 1394
mp 770 1395 886
+ 750 1171
= 1397 750
+ 772 1185
= 1399 772
+ 51 1185
+ 1057 1401
= 1402 1057
imp 1400 1403
imp 891 1404
+ 798 1201
= 1406 8
+ 51 1201
+ 1066 1408
= 1409 814
imp 1407 1410
imp 891 1411
all 1412
+ 821 1220
= 1414 8
+ 51 1220
+ 1075 1416
= 1417 230
imp 1415 1418
imp 910 1419
all 1420
all 1421
spec 1092 1171 1093
spec 1422 54 1423
spec 1413 750 1424
spec 1405 111 1425
mp 891 1426 959
+ 51 1
+ 1099 1428
= 1429 1099
imp 1181 1430
imp 891 1431
= 1180 8
= 1429 814
imp 1433 1434
imp 891 1435
all 1436
= 1429 230
imp 1433 1438
imp 910 1439
all 1440
all 1441
spec 1124 1 1125
spec 1442 54 1443
spec 1437 1 1444
spec 1432 220 1445
mp 891 1446 959
mp 1181 1447 1262
mp 1398 1427 1448
mp 1355 1396 1449
mp 1310 1353 1450
mp 1265 1308 1451
mp 1179 1263 1452
= 96 1176
= 725 1170
+ 756 1184
= 673 1456
= 111 0
+ 1456 0
= 674 1459
imp 1458 1460
imp 1457 1461
= 690 8
= 220 0
= 691 11
imp 1464 1465
imp 1463 1466
all 1467
= 1153 8
+ 1153 20
= 1470 11
imp 200 1471
imp 1469 1472
all 1473
all 1474
spec 207 725 265
spec 1475 96 1476
spec 1468 1170 1477
spec 1462 1176 1478
= 673 0
+ 758 750
+ 757 1481
+ 738 1482
+ 756 1483
+ 51 1484
+ 740 1171
+ 757 1486
+ 212 1487
+ 737 1488
+ 51 1489
+ 1485 1490
+ 1484 1489
= 1492 1169
+ 759 772
+ 758 1494
+ 739 1495
+ 212 1496
+ 741 1185
+ 758 1498
+ 757 1499
+ 738 1500
+ 1497 1501
= 1502 1184
+ 51 1497
+ 51 1501
+ 1504 1505
= 1506 1192
imp 1503 1507
imp 1181 1508
+ 777 798
+ 759 1510
+ 740 1511
+ 757 1512
+ 771 1201
+ 759 1514
+ 758 1515
+ 739 1516
+ 1513 1517
= 1518 8
+ 51 1513
+ 51 1517
+ 1520 1521
= 1522 1211
imp 1519 1523
imp 1181 1524
all 1525
+ 803 821
+ 777 1527
+ 741 1528
+ 758 1529
+ 797 1220
+ 777 1531
+ 759 1532
+ 740 1533
+ 1530 1534
= 1535 8
+ 51 1530
+ 51 1534
+ 1537 1538
= 1539 230
imp 1536 1540
imp 1216 1541
all 1542
all 1543
+ 826 843
+ 803 1545
+ 771 1546
+ 759 1547
+ 1548 96
= 1549 8
+ 51 1548
+ 1551 924
= 1552 230
imp 1550 1553
imp 1216 1554
all 1555
all 1556
all 1557
spec 1255 1484 1256
spec 1558 1489 1559
spec 1544 1 1560
spec 1526 1169 1561
spec 1509 0 1562
mp 1181 1563 1262
+ 1483 1488
= 1565 1168
+ 1496 1500
= 1567 1183
+ 51 1496
+ 55 1500
+ 1569 1570
= 1571 1268
imp 1568 1572
imp 770 1573
+ 1512 1516
= 1575 8
+ 51 1512
+ 55 1516
+ 1577 1578
= 1579 814
imp 1576 1580
imp 770 1581
all 1582
+ 1529 1533
= 1584 8
+ 51 1529
+ 55 1533
+ 1586 1587
= 1588 230
imp 1585 1589
imp 819 1590
all 1591
all 1592
+ 1547 96
= 1594 8
+ 51 1547
+ 1596 851
= 1597 230
imp 1595 1598
imp 819 1599
all 1600
all 1601
all 1602
spec 867 1483 880
spec 1603 1488 1604
spec 1593 54 1605
spec 1583 1168 1606
spec 1574 8 1607
mp 770 1608 886
+ 1482 1487
= 1610 1167
+ 1495 1499
= 1612 1182
+ 55 1495
+ 51 1499
+ 1614 1615
= 1616 1313
imp 1613 1617
imp 891 1618
+ 1511 1515
= 1620 8
+ 55 1511
+ 51 1515
+ 1622 1623
= 1624 814
imp 1621 1625
imp 891 1626
all 1627
+ 1528 1532
= 1629 8
+ 55 1528
+ 51 1532
+ 1631 1632
= 1633 230
imp 1630 1634
imp 910 1635
all 1636
all 1637
+ 1546 96
= 1639 8
+ 55 1546
+ 1641 924
= 1642 230
imp 1640 1643
imp 910 1644
all 1645
all 1646
all 1647
spec 940 1482 953
spec 1648 1487 1649
spec 1638 54 1650
spec 1628 1167 1651
spec 1619 20 1652
mp 891 1653 959
+ 1481 1486
= 1655 751
+ 1494 1498
= 1657 773
+ 51 1494
+ 51 1498
+ 1659 1660
= 1661 1358
imp 1658 1662
imp 1181 1663
+ 1510 1514
= 1665 8
+ 51 1510
+ 51 1514
+ 1667 1668
= 1669 1211
imp 1666 1670
imp 1181 1671
all 1672
+ 1527 1531
= 1674 8
+ 51 1527
+ 51 1531
+ 1676 1677
= 1678 230
imp 1675 1679
imp 1216 1680
all 1681
all 1682
+ 1545 96
= 1684 8
+ 51 1545
+ 1686 924
= 1687 230
imp 1685 1688
imp 1216 1689
all 1690
all 1691
all 1692
spec 1255 1481 1256
spec 1693 1486 1694
spec 1683 1 1695
spec 1673 751 1696
spec 1664 96 1697
mp 1181 1698 1262
+ 51 772
+ 55 1185
+ 1700 1701
= 1702 1057
imp 1400 1703
imp 770 1704
+ 51 798
+ 55 1201
+ 1706 1707
= 1708 814
imp 1407 1709
imp 770 1710
all 1711
+ 51 821
+ 55 1220
+ 1713 1714
= 1715 230
imp 1415 1716
imp 819 1717
all 1718
all 1719
+ 51 843
+ 1721 851
= 1722 230
imp 1084 1723
imp 819 1724
all 1725
all 1726
all 1727
spec 867 750 880
spec 1728 1171 1729
spec 1720 54 1730
spec 1712 750 1731
spec 1705 111 1732
mp 770 1733 886
mp 1398 1734 1448
mp 1656 1699 1735
mp 1611 1654 1736
mp 1566 1609 1737
mp 1493 1564 1738
= 243 1490
= 241 1485
+ 756 1497
= 266 1742
= 241 0
+ 1742 0
= 673 1745
imp 1744 1746
imp 1743 1747
= 275 8
= 266 0
= 690 11
imp 1750 1751
imp 1749 1752
all 1753
= 1152 8
+ 1152 20
= 1756 11
imp 200 1757
imp 1755 1758
all 1759
all 1760
spec 207 241 265
spec 1761 243 1762
spec 1754 1485 1763
spec 1748 1490 1764
+ 212 1482
+ 756 1766
+ 51 1767
+ 757 1172
+ 738 1769
+ 756 1770
+ 51 1771
+ 1768 1772
+ 1767 1771
= 1774 1484
+ 757 1495
+ 212 1776
+ 758 1186
+ 739 1778
+ 212 1779
+ 1777 1780
= 1781 1497
+ 51 1777
+ 51 1780
+ 1783 1784
= 1785 1504
imp 1782 1786
imp 1181 1787
+ 758 1511
+ 757 1789
+ 759 1202
+ 740 1791
+ 757 1792
+ 1790 1793
= 1794 8
+ 51 1790
+ 51 1793
+ 1796 1797
= 1798 1211
imp 1795 1799
imp 1181 1800
all 1801
+ 759 1528
+ 758 1803
+ 777 1221
+ 741 1805
+ 758 1806
+ 1804 1807
= 1808 8
+ 51 1804
+ 51 1807
+ 1810 1811
= 1812 230
imp 1809 1813
imp 1216 1814
all 1815
all 1816
+ 777 1546
+ 759 1818
+ 1819 96
= 1820 8
+ 51 1819
+ 1822 924
= 1823 230
imp 1821 1824
imp 1216 1825
all 1826
all 1827
all 1828
spec 1255 1767 1256
spec 1829 1771 1830
spec 1817 1 1831
spec 1802 1484 1832
spec 1788 0 1833
mp 1181 1834 1262
+ 1766 1770
= 1836 1483
+ 1776 1779
= 1838 1496
+ 51 1776
+ 51 1779
+ 1840 1841
= 1842 1569
imp 1839 1843
imp 1181 1844
+ 1789 1792
= 1846 8
+ 51 1789
+ 51 1792
+ 1848 1849
= 1850 1211
imp 1847 1851
imp 1181 1852
all 1853
+ 1803 1806
= 1855 8
+ 51 1803
+ 51 1806
+ 1857 1858
= 1859 230
imp 1856 1860
imp 1216 1861
all 1862
all 1863
+ 1818 96
= 1865 8
+ 51 1818
+ 1867 924
= 1868 230
imp 1866 1869
imp 1216 1870
all 1871
all 1872
all 1873
spec 1255 1766 1256
spec 1874 1770 1875
spec 1864 1 1876
spec 1854 1483 1877
spec 1845 8 1878
mp 1181 1879 1262
+ 1482 1769
= 1881 1482
+ 1495 1778
= 1883 1495
+ 51 1495
+ 55 1778
+ 1885 1886
= 1887 1614
imp 1884 1888
imp 770 1889
+ 1511 1791
= 1891 8
+ 51 1511
+ 55 1791
+ 1893 1894
= 1895 814
imp 1892 1896
imp 770 1897
all 1898
+ 1528 1805
= 1900 8
+ 51 1528
+ 55 1805
+ 1902 1903
= 1904 230
imp 1901 1905
imp 819 1906
all 1907
all 1908
+ 51 1546
+ 1910 851
= 1911 230
imp 1640 1912
imp 819 1913
all 1914
all 1915
all 1916
spec 867 1482 880
spec 1917 1769 1918
spec 1909 54 1919
spec 1899 1482 1920
spec 1890 20 1921
mp 770 1922 886
+ 1481 1172
= 1924 1481
+ 1494 1186
= 1926 1494
+ 51 1186
+ 1659 1928
= 1929 1659
imp 1927 1930
imp 1181 1931
+ 1510 1202
= 1933 8
+ 51 1202
+ 1667 1935
= 1936 1211
imp 1934 1937
imp 1181 1938
all 1939
+ 1527 1221
= 1941 8
+ 51 1221
+ 1676 1943
= 1944 230
imp 1942 1945
imp 1216 1946
all 1947
all 1948
spec 1693 1172 1694
spec 1949 1 1950
spec 1940 1481 1951
spec 1932 96 1952
mp 1181 1953 1262
+ 1700 1401
= 1955 1700
imp 1400 1956
imp 1181 1957
+ 1706 1408
= 1959 1211
imp 1407 1960
imp 1181 1961
all 1962
+ 1713 1416
= 1964 230
imp 1415 1965
imp 1216 1966
all 1967
all 1968
+ 1721 924
= 1970 230
imp 1084 1971
imp 1216 1972
all 1973
all 1974
all 1975
spec 1255 750 1256
spec 1976 1171 1977
spec 1969 1 1978
spec 1963 750 1979
spec 1958 111 1980
mp 1181 1981 1262
mp 1398 1982 1448
mp 1925 1954 1983
mp 1882 1923 1984
mp 1837 1880 1985
mp 1775 1835 1986
= 20 1772
= 220 1768
+ 756 1777
= 219 1990
= 96 0
+ 1990 0
= 266 1993
imp 1992 1994
imp 1991 1995
= 274 8
= 275 11
imp 1458 1998
imp 1997 1999
all 2000
= 286 8
= 287 11
imp 200 2003
imp 2002 2004
all 2005
all 2006
spec 207 220 265
spec 2007 20 2008
spec 2001 1768 2009
spec 1996 1772 2010
= 0 1990
= 1990 0
spec 6 220 265
+ 1 1767
+ 1 1777
= 2016 5
= 1777 0
+ 1 1766
+ 1 1776
= 2020 5
= 1776 0
+ 1 1482
+ 1 1495
= 2024 5
= 1495 0
+ 1 1481
+ 1 1494
= 2028 5
= 1494 0
+ 1 750
+ 1 772
= 2032 5
= 772 0
+ 220 1
add0 220
law 2036
= 772 2
spec 56 220 265
refl 750
law 2040
subst 2038 741 220 2039 2041
subst 2034 2035 220 2037 2042
refl 2031
law 2044
subst 2033 750 220 2043 2045
+ 0 772
= 1494 2047
spec 52 111 265
refl 1481
law 2050
subst 2048 758 1 2049 2051
subst 2030 2031 868 2046 2052
subst 2030 868 220 2014 2053
refl 2027
law 2055
subst 2029 1481 220 2054 2056
+ 0 1494
= 1495 2058
spec 52 96 265
refl 1482
law 2061
subst 2059 757 1 2060 2062
subst 2026 2027 868 2057 2063
subst 2026 868 220 2014 2064
refl 2023
law 2066
subst 2025 1482 220 2065 2067
+ 0 1495
= 1776 2069
spec 52 20 265
refl 1766
law 2072
subst 2070 212 1 2071 2073
subst 2022 2023 868 2068 2074
subst 2022 868 220 2014 2075
refl 2019
law 2077
subst 2021 1766 220 2076 2078
+ 0 1776
= 1777 2080
spec 52 8 265
refl 1767
law 2083
subst 2081 756 1 2082 2084
subst 2018 2019 868 2079 2085
subst 2018 868 220 2014 2086
refl 2015
law 2088
subst 2017 1767 220 2087 2089
+ 0 1777
= 1990 2091
spec 52 0 265
refl 1768
law 2094
subst 2092 51 1 2093 2095
subst 2013 2015 868 2090 2096
subst 2013 868 220 2014 2097
subst 2012 1768 220 2098 2095
mp 1989 2011 2099
+ 756 1780
= 0 2101
= 2101 0
+ 1 20
spec 6 20 265
+ 1 1771
+ 1 1780
= 2107 5
= 1780 0
+ 1 1770
+ 1 1779
= 2111 5
= 1779 0
+ 20 1
add0 20
law 2115
+ 20 1769
+ 96 1778
= 2118 97
= 1778 0
add0 1
law 2121
+ 1 1172
+ 1 1186
= 2124 5
= 1186 0
+ 1 1171
+ 1 1185
= 2128 5
= 1185 0
= 1185 2
spec 52 220 265
refl 1171
law 2133
subst 2131 759 1 2132 2134
subst 2130 1180 1 2122 2135
refl 2127
law 2137
subst 2129 1171 1 2136 2138
+ 0 1185
= 1186 2140
refl 1172
law 2142
subst 2141 758 1 2049 2143
subst 2126 2127 1180 2139 2144
subst 2126 1180 1 2122 2145
refl 2123
law 2147
subst 2125 1172 1 2146 2148
+ 0 1186
= 1778 2150
refl 1769
law 2152
subst 2151 757 1 2060 2153
subst 2120 2123 1180 2149 2154
subst 2120 1180 1 2122 2155
refl 2117
law 2157
subst 2119 1769 1 2156 2158
+ 0 1778
= 1779 2160
spec 56 20 265
refl 1770
law 2163
subst 2161 738 20 2162 2164
subst 2113 2117 2114 2159 2165
subst 2113 2114 20 2116 2166
refl 2110
law 2168
subst 2112 1770 20 2167 2169
+ 0 1779
= 1780 2171
refl 1771
law 2173
subst 2172 756 1 2082 2174
subst 2109 2110 2104 2170 2175
subst 2109 2104 20 2105 2176
refl 2106
law 2178
subst 2108 1771 20 2177 2179
+ 0 1780
= 2101 2181
refl 1772
law 2183
subst 2182 51 1 2093 2184
subst 2103 2106 2104 2180 2185
subst 2103 2104 20 2105 2186
subst 2102 1772 20 2187 2184
mp 1988 2100 2188
subst 1750 1773 1485 1987 2189
mp 1741 1765 2190
+ 756 1488
+ 51 2192
+ 212 1769
+ 737 2194
+ 51 2195
+ 2193 2196
+ 2192 2195
= 2198 1489
+ 212 1500
+ 757 1778
+ 738 2201
+ 2200 2202
= 2203 1501
+ 51 2200
+ 51 2202
+ 2205 2206
= 2207 1505
imp 2204 2208
imp 1181 2209
+ 757 1516
+ 758 1791
+ 739 2212
+ 2211 2213
= 2214 8
+ 51 2211
+ 51 2213
+ 2216 2217
= 2218 1211
imp 2215 2219
imp 1181 2220
all 2221
+ 758 1533
+ 759 1805
+ 740 2224
+ 2223 2225
= 2226 8
+ 51 2223
+ 51 2225
+ 2228 2229
= 2230 230
imp 2227 2231
imp 1216 2232
all 2233
all 2234
* 1 298
+ 2236 1
+ 820 2237
+ 803 2238
+ 777 2239
+ 759 2240
+ 2241 96
= 2242 8
+ 51 2241
+ 2244 924
= 2245 230
imp 2243 2246
imp 1216 2247
all 2248
all 2249
all 2250
spec 1255 2192 1256
spec 2251 2195 2252
spec 2235 1 2253
spec 2222 1489 2254
spec 2210 0 2255
mp 1181 2256 1262
+ 1488 2194
= 2258 1488
+ 1500 2201
= 2260 1500
+ 51 1500
+ 55 2201
+ 2262 2263
= 2264 1570
imp 2261 2265
imp 770 2266
+ 1516 2212
= 2268 8
+ 51 1516
+ 55 2212
+ 2270 2271
= 2272 814
imp 2269 2273
imp 770 2274
all 2275
+ 1533 2224
= 2277 8
+ 51 1533
+ 55 2224
+ 2279 2280
= 2281 230
imp 2278 2282
imp 819 2283
all 2284
all 2285
+ 2240 96
= 2287 8
+ 51 2240
+ 2289 851
= 2290 230
imp 2288 2291
imp 819 2292
all 2293
all 2294
all 2295
spec 867 1488 880
spec 2296 2194 2297
spec 2286 54 2298
spec 2276 1488 2299
spec 2267 8 2300
mp 770 2301 886
+ 1487 1769
= 2303 1487
+ 1499 1778
= 2305 1499
+ 51 1778
+ 1615 2307
= 2308 1615
imp 2306 2309
imp 1181 2310
+ 1515 1791
= 2312 8
+ 51 1791
+ 1623 2314
= 2315 1211
imp 2313 2316
imp 1181 2317
all 2318
+ 1532 1805
= 2320 8
+ 51 1805
+ 1632 2322
= 2323 230
imp 2321 2324
imp 1216 2325
all 2326
all 2327
+ 2239 96
= 2329 8
+ 51 2239
+ 2331 924
= 2332 230
imp 2330 2333
imp 1216 2334
all 2335
all 2336
all 2337
spec 1255 1487 1256
spec 2338 1769 2339
spec 2328 1 2340
spec 2319 1487 2341
spec 2311 20 2342
mp 1181 2343 1262
+ 1486 1172
= 2345 1486
+ 1498 1186
= 2347 1498
+ 1660 1928
= 2349 1660
imp 2348 2350
imp 1181 2351
+ 1514 1202
= 2353 8
+ 1668 1935
= 2355 1211
imp 2354 2356
imp 1181 2357
all 2358
+ 1531 1221
= 2360 8
+ 1677 1943
= 2362 230
imp 2361 2363
imp 1216 2364
all 2365
all 2366
+ 2238 96
= 2368 8
+ 51 2238
+ 2370 924
= 2371 230
imp 2369 2372
imp 1216 2373
all 2374
all 2375
all 2376
spec 1255 1486 1256
spec 2377 1172 2378
spec 2367 1 2379
spec 2359 1486 2380
spec 2352 96 2381
mp 1181 2382 1262
+ 1171 1171
= 2384 1171
+ 1185 1185
= 2386 1185
+ 1701 1401
= 2388 1701
imp 2387 2389
imp 891 2390
+ 1201 1201
= 2392 8
+ 1707 1408
= 2394 814
imp 2393 2395
imp 891 2396
all 2397
+ 1220 1220
= 2399 8
+ 1714 1416
= 2401 230
imp 2400 2402
imp 910 2403
all 2404
all 2405
+ 2237 96
= 2407 8
+ 55 2237
+ 2409 924
= 2410 230
imp 2408 2411
imp 910 2412
all 2413
all 2414
all 2415
spec 940 1171 953
spec 2416 1171 2417
spec 2406 54 2418
spec 2398 1171 2419
spec 2391 111 2420
mp 891 2421 959
+ 1428 1428
= 2423 1428
imp 1181 2424
imp 1181 2425
= 2423 1211
imp 1433 2427
imp 1181 2428
all 2429
= 2423 230
imp 1433 2431
imp 1216 2432
all 2433
all 2434
+ 1428 924
= 2436 230
imp 1117 2437
imp 1216 2438
all 2439
all 2440
all 2441
spec 1255 1 1256
spec 2442 1 2443
spec 2435 1 2444
spec 2430 1 2445
spec 2426 220 2446
mp 1181 2447 1262
mp 1181 2448 1262
mp 2385 2422 2449
mp 2346 2383 2450
mp 2304 2344 2451
mp 2259 2302 2452
mp 2199 2257 2453
= 8 2196
= 111 2193
+ 756 2200
= 220 2457
+ 2457 0
= 241 2459
imp 200 2460
imp 2458 2461
= 219 8
= 266 11
imp 1992 2464
imp 2463 2465
all 2466
= 685 11
imp 200 2468
imp 1997 2469
all 2470
all 2471
spec 207 111 265
spec 2472 8 2473
spec 2467 2193 2474
spec 2462 2196 2475
= 0 2457
= 2457 0
+ 1 111
spec 6 111 265
+ 1 2192
+ 1 2200
= 2482 5
= 2200 0
+ 1 1488
+ 1 1500
= 2486 5
= 1500 0
+ 1 1487
+ 1 1499
= 2490 5
= 1499 0
+ 1 1486
+ 1 1498
= 2494 5
= 1498 0
+ 111 1
add0 111
law 2498
+ 111 1171
+ 220 1185
= 2501 245
refl 2500
law 2503
subst 2502 1171 1 2136 2504
= 1498 2140
spec 56 111 265
refl 1486
law 2508
subst 2506 740 111 2507 2509
subst 2496 2500 2497 2505 2510
subst 2496 2497 111 2499 2511
refl 2493
law 2513
subst 2495 1486 111 2512 2514
+ 0 1498
= 1499 2516
refl 1487
law 2518
subst 2517 757 1 2060 2519
subst 2492 2493 2479 2515 2520
subst 2492 2479 111 2480 2521
refl 2489
law 2523
subst 2491 1487 111 2522 2524
+ 0 1499
= 1500 2526
refl 1488
law 2528
subst 2527 212 1 2071 2529
subst 2488 2489 2479 2525 2530
subst 2488 2479 111 2480 2531
refl 2485
law 2533
subst 2487 1488 111 2532 2534
+ 0 1500
= 2200 2536
refl 2192
law 2538
subst 2537 756 1 2082 2539
subst 2484 2485 2479 2535 2540
subst 2484 2479 111 2480 2541
refl 2481
law 2543
subst 2483 2192 111 2542 2544
+ 0 2200
= 2457 2546
refl 2193
law 2548
subst 2547 51 1 2093 2549
subst 2478 2481 2479 2545 2550
subst 2478 2479 111 2480 2551
subst 2477 2193 111 2552 2549
mp 2456 2476 2553
+ 756 2202
= 0 2555
= 2555 0
+ 1 8
spec 6 8 265
+ 1 2195
+ 1 2202
= 2561 5
= 2202 0
+ 8 1
add0 8
law 2565
+ 8 2194
+ 20 2201
= 2568 28
= 2201 0
+ 1 1769
+ 1 1778
= 2572 5
refl 2571
law 2574
subst 2573 1769 1 2156 2575
= 2201 2160
refl 2194
law 2578
subst 2577 212 1 2071 2579
subst 2570 2571 1180 2576 2580
subst 2570 1180 1 2122 2581
refl 2567
law 2583
subst 2569 2194 1 2582 2584
+ 0 2201
= 2202 2586
spec 56 8 265
refl 2195
law 2589
subst 2587 737 8 2588 2590
subst 2563 2567 2564 2585 2591
subst 2563 2564 8 2566 2592
refl 2560
law 2594
subst 2562 2195 8 2593 2595
+ 0 2202
= 2555 2597
refl 2196
law 2599
subst 2598 51 1 2093 2600
subst 2557 2560 2558 2596 2601
subst 2557 2558 8 2559 2602
subst 2556 2196 8 2603 2600
mp 2455 2554 2604
subst 1744 2197 1490 2454 2605
mp 1740 2191 2606
subst 1480 1491 1170 1739 2607
mp 1455 1479 2608
+ 756 1189
= 0 2610
= 2610 0
spec 6 96 265
+ 1 1175
+ 1 1189
= 2615 5
= 1189 0
+ 1 1174
+ 1 1188
= 2619 5
= 1188 0
+ 1 1173
+ 1 1187
= 2623 5
= 1187 0
+ 96 1
add0 96
law 2627
+ 96 1172
+ 111 1186
= 2630 112
refl 2629
law 2632
subst 2631 1172 1 2146 2633
= 1187 2150
spec 56 96 265
refl 1173
law 2637
subst 2635 739 96 2636 2638
subst 2625 2629 2626 2634 2639
subst 2625 2626 96 2628 2640
refl 2622
law 2642
subst 2624 1173 96 2641 2643
+ 0 1187
= 1188 2645
refl 1174
law 2647
subst 2646 212 1 2071 2648
subst 2621 2622 1116 2644 2649
subst 2621 1116 96 2613 2650
refl 2618
law 2652
subst 2620 1174 96 2651 2653
+ 0 1188
= 1189 2655
refl 1175
law 2657
subst 2656 756 1 2082 2658
subst 2617 2618 1116 2654 2659
subst 2617 1116 96 2613 2660
refl 2614
law 2662
subst 2616 1175 96 2661 2663
+ 0 1189
= 2610 2665
refl 1176
law 2667
subst 2666 51 1 2093 2668
subst 2612 2614 1116 2664 2669
subst 2612 1116 96 2613 2670
subst 2611 1176 96 2671 2668
mp 1454 2609 2672
subst 1166 1177 755 1453 2673
mp 1138 1165 2674
+ 54 8
= 2676 0
+ 51 764
+ 756 2194
+ 55 2679
+ 2678 2680
+ 764 2679
= 2682 764
+ 212 2201
+ 782 2684
= 2685 782
+ 51 782
+ 55 2684
+ 2687 2688
= 2689 791
imp 2686 2690
imp 770 2691
+ 757 2212
+ 808 2693
= 2694 8
+ 51 808
+ 55 2693
+ 2696 2697
= 2698 814
imp 2695 2699
imp 770 2700
all 2701
+ 758 2224
+ 831 2703
= 2704 8
+ 51 831
+ 55 2703
+ 2706 2707
= 2708 230
imp 2705 2709
imp 819 2710
all 2711
all 2712
+ 2236 54
+ 826 2714
+ 803 2715
+ 777 2716
+ 759 2717
+ 2718 96
= 2719 8
+ 51 2718
+ 2721 851
= 2722 230
imp 2720 2723
imp 819 2724
all 2725
all 2726
all 2727
spec 867 764 880
spec 2728 2679 2729
spec 2713 54 2730
spec 2702 764 2731
spec 2692 0 2732
mp 770 2733 886
+ 763 2194
= 2735 763
+ 781 2201
= 2737 781
+ 51 2201
+ 895 2739
= 2740 895
imp 2738 2741
imp 1181 2742
+ 807 2212
= 2744 8
+ 51 2212
+ 904 2746
= 2747 1211
imp 2745 2748
imp 1181 2749
all 2750
+ 830 2224
= 2752 8
+ 51 2224
+ 914 2754
= 2755 230
imp 2753 2756
imp 1216 2757
all 2758
all 2759
+ 2717 96
= 2761 8
+ 51 2717
+ 2763 924
= 2764 230
imp 2762 2765
imp 1216 2766
all 2767
all 2768
all 2769
spec 1255 763 1256
spec 2770 2194 2771
spec 2760 1 2772
spec 2751 763 2773
spec 2743 8 2774
mp 1181 2775 1262
+ 762 1769
= 2777 762
+ 780 1778
= 2779 780
+ 966 2307
= 2781 966
imp 2780 2782
imp 1181 2783
+ 806 1791
= 2785 8
+ 975 2314
= 2787 1211
imp 2786 2788
imp 1181 2789
all 2790
+ 829 1805
= 2792 8
+ 984 2322
= 2794 230
imp 2793 2795
imp 1216 2796
all 2797
all 2798
+ 2716 96
= 2800 8
+ 51 2716
+ 2802 924
= 2803 230
imp 2801 2804
imp 1216 2805
all 2806
all 2807
all 2808
spec 1255 762 1256
spec 2809 1769 2810
spec 2799 1 2811
spec 2791 762 2812
spec 2784 20 2813
mp 1181 2814 1262
+ 761 1172
= 2816 761
+ 779 1186
= 2818 779
+ 1012 1928
= 2820 1012
imp 2819 2821
imp 1181 2822
+ 805 1202
= 2824 8
+ 1021 1935
= 2826 1211
imp 2825 2827
imp 1181 2828
all 2829
+ 828 1221
= 2831 8
+ 1030 1943
= 2833 230
imp 2832 2834
imp 1216 2835
all 2836
all 2837
+ 2715 96
= 2839 8
+ 51 2715
+ 2841 924
= 2842 230
imp 2840 2843
imp 1216 2844
all 2845
all 2846
all 2847
spec 1255 761 1256
spec 2848 1172 2849
spec 2838 1 2850
spec 2830 761 2851
spec 2823 96 2852
mp 1181 2853 1262
+ 760 1171
= 2855 760
+ 778 1185
= 2857 778
+ 1058 1401
= 2859 1058
imp 2858 2860
imp 1181 2861
+ 804 1201
= 2863 8
+ 1067 1408
= 2865 1211
imp 2864 2866
imp 1181 2867
all 2868
+ 827 1220
= 2870 8
+ 1076 1416
= 2872 230
imp 2871 2873
imp 1216 2874
all 2875
all 2876
+ 2714 96
= 2878 8
+ 51 2714
+ 2880 924
= 2881 230
imp 2879 2882
imp 1216 2883
all 2884
all 2885
all 2886
spec 1255 760 1256
spec 2887 1171 2888
spec 2877 1 2889
spec 2869 760 2890
spec 2862 111 2891
mp 1181 2892 1262
+ 1100 1428
= 2894 1100
imp 891 2895
imp 1181 2896
= 890 8
= 2894 1211
imp 2898 2899
imp 1181 2900
all 2901
= 2894 230
imp 2898 2903
imp 1216 2904
all 2905
all 2906
+ 54 96
= 2908 8
+ 1100 924
= 2910 230
imp 2909 2911
imp 1216 2912
all 2913
all 2914
all 2915
spec 1255 54 1256
spec 2916 1 2917
spec 2907 1 2918
spec 2902 54 2919
spec 2897 220 2920
mp 1181 2921 1262
mp 891 2922 959
mp 2856 2893 2923
mp 2817 2854 2924
mp 2778 2815 2925
mp 2736 2776 2926
mp 2683 2734 2927
= 0 2680
= 54 2678
+ 756 782
= 54 2931
+ 2931 0
= 2676 2933
imp 88 2934
imp 2932 2935
= 54 8
+ 54 20
= 2938 11
imp 200 2939
imp 2937 2940
all 2941
all 2942
spec 207 54 265
spec 2943 0 2944
spec 2942 2678 2945
spec 2936 2680 2946
= 54 764
= 54 0
+ 756 0
= 54 2950
imp 2949 2951
spec 217 0 265
spec 216 54 2953
spec 2952 764 2954
= 54 763
= 54 213
imp 2949 2957
+ 757 0
= 8 2959
imp 88 2960
all 2961
spec 217 8 265
spec 2962 54 2963
spec 2958 763 2964
= 54 762
= 54 2959
imp 2949 2967
+ 758 0
= 8 2969
imp 88 2970
all 2971
spec 217 20 265
spec 2972 54 2973
spec 2968 762 2974
= 54 761
= 54 2969
imp 2949 2977
+ 759 0
= 8 2979
imp 88 2980
all 2981
spec 217 96 265
spec 2982 54 2983
spec 2978 761 2984
= 54 760
= 54 2979
imp 2949 2987
+ 777 0
= 8 2989
imp 88 2990
all 2991
spec 217 111 265
spec 2992 54 2993
spec 2988 760 2994
= 54 54
= 54 2989
imp 2949 2997
+ 803 0
= 8 2999
imp 88 3000
all 3001
spec 217 220 265
spec 3002 54 3003
spec 2998 54 3004
refl 54
law 3006
mp 2996 3005 3007
mp 2986 2995 3008
mp 2976 2985 3009
mp 2966 2975 3010
mp 2956 2965 3011
mp 2948 2955 3012
mp 2930 2947 3013
+ 737 2684
= 0 3015
= 3015 0
add0 0
law 3018
+ 0 2679
+ 8 2684
= 3021 11
= 2684 0
+ 1 2194
+ 1 2201
= 3025 5
refl 3024
law 3027
subst 3026 2194 1 2582 3028
= 2684 2586
refl 2679
law 3031
subst 3030 756 1 2082 3032
subst 3023 3024 1180 3029 3033
subst 3023 1180 1 2122 3034
refl 3020
law 3036
subst 3022 2679 1 3035 3037
+ 0 2684
= 3015 3039
spec 56 0 265
refl 2680
law 3042
subst 3040 55 0 3041 3043
subst 3017 3020 2 3038 3044
subst 3017 2 0 3019 3045
subst 3016 2680 0 3046 3043
mp 2929 3014 3047
subst 2677 2681 765 2928 3048
spec 210 0 265
subst 1141 209 765 3049 3050
mp 1137 2675 3051
subst 749 766 747 1136 3052
refl 727
law 3054
subst 748 727 747 3053 3055
+ 51 2679
+ 747 3057
+ 746 2679
= 3059 746
+ 788 2684
= 3061 788
+ 51 2684
+ 793 3063
= 3064 793
imp 3062 3065
imp 891 3066
+ 797 54
+ 771 3068
+ 741 3069
+ 740 3070
+ 739 3071
+ 3072 2693
= 3073 8
+ 55 3072
+ 51 2693
+ 3075 3076
= 3077 814
imp 3074 3078
imp 891 3079
all 3080
+ 820 54
+ 797 3082
+ 771 3083
+ 741 3084
+ 740 3085
+ 3086 2703
= 3087 8
+ 55 3086
+ 51 2703
+ 3089 3090
= 3091 230
imp 3088 3092
imp 910 3093
all 3094
all 3095
+ 842 54
+ 820 3097
+ 797 3098
+ 771 3099
+ 741 3100
+ 3101 96
= 3102 8
+ 55 3101
+ 3104 924
= 3105 230
imp 3103 3106
imp 910 3107
all 3108
all 3109
all 3110
spec 940 746 953
spec 3111 2679 3112
spec 3096 54 3113
spec 3081 746 3114
spec 3067 0 3115
mp 891 3116 959
+ 745 2194
= 3118 745
+ 787 2201
= 3120 787
+ 897 2739
= 3122 897
imp 3121 3123
imp 891 3124
+ 3071 2212
= 3126 8
+ 55 3071
+ 3128 2746
= 3129 814
imp 3127 3130
imp 891 3131
all 3132
+ 3085 2224
= 3134 8
+ 55 3085
+ 3136 2754
= 3137 230
imp 3135 3138
imp 910 3139
all 3140
all 3141
+ 3100 96
= 3143 8
+ 55 3100
+ 3145 924
= 3146 230
imp 3144 3147
imp 910 3148
all 3149
all 3150
all 3151
spec 940 745 953
spec 3152 2194 3153
spec 3142 54 3154
spec 3133 745 3155
spec 3125 8 3156
mp 891 3157 959
+ 744 1769
= 3159 744
+ 786 1778
= 3161 786
+ 968 2307
= 3163 968
imp 3162 3164
imp 891 3165
+ 3070 1791
= 3167 8
+ 55 3070
+ 3169 2314
= 3170 814
imp 3168 3171
imp 891 3172
all 3173
+ 3084 1805
= 3175 8
+ 55 3084
+ 3177 2322
= 3178 230
imp 3176 3179
imp 910 3180
all 3181
all 3182
+ 3099 96
= 3184 8
+ 55 3099
+ 3186 924
= 3187 230
imp 3185 3188
imp 910 3189
all 3190
all 3191
all 3192
spec 940 744 953
spec 3193 1769 3194
spec 3183 54 3195
spec 3174 744 3196
spec 3166 20 3197
mp 891 3198 959
+ 743 1172
= 3200 743
+ 785 1186
= 3202 785
+ 1014 1928
= 3204 1014
imp 3203 3205
imp 891 3206
+ 3069 1202
= 3208 8
+ 55 3069
+ 3210 1935
= 3211 814
imp 3209 3212
imp 891 3213
all 3214
+ 3083 1221
= 3216 8
+ 55 3083
+ 3218 1943
= 3219 230
imp 3217 3220
imp 910 3221
all 3222
all 3223
+ 3098 96
= 3225 8
+ 55 3098
+ 3227 924
= 3228 230
imp 3226 3229
imp 910 3230
all 3231
all 3232
all 3233
spec 940 743 953
spec 3234 1172 3235
spec 3224 54 3236
spec 3215 743 3237
spec 3207 96 3238
mp 891 3239 959
+ 742 1171
= 3241 742
+ 784 1185
= 3243 784
+ 1060 1401
= 3245 1060
imp 3244 3246
imp 891 3247
+ 3068 1201
= 3249 8
+ 55 3068
+ 3251 1408
= 3252 814
imp 3250 3253
imp 891 3254
all 3255
+ 3082 1220
= 3257 8
+ 55 3082
+ 3259 1416
= 3260 230
imp 3258 3261
imp 910 3262
all 3263
all 3264
+ 3097 96
= 3266 8
+ 55 3097
+ 3268 924
= 3269 230
imp 3267 3270
imp 910 3271
all 3272
all 3273
all 3274
spec 940 742 953
spec 3275 1171 3276
spec 3265 54 3277
spec 3256 742 3278
spec 3248 111 3279
mp 891 3280 959
+ 1102 1428
= 3282 1102
imp 891 3283
imp 891 3284
= 3282 814
imp 2898 3286
imp 891 3287
all 3288
= 3282 230
imp 2898 3290
imp 910 3291
all 3292
all 3293
+ 1102 924
= 3295 230
imp 2909 3296
imp 910 3297
all 3298
all 3299
all 3300
spec 940 54 953
spec 3301 1 3302
spec 3294 54 3303
spec 3289 54 3304
spec 3285 220 3305
mp 891 3306 959
mp 891 3307 959
mp 3242 3281 3308
mp 3201 3240 3309
mp 3160 3199 3310
mp 3119 3158 3311
mp 3060 3117 3312
= 1 3057
= 728 747
+ 737 788
= 664 3316
= 1 0
+ 3316 0
= 735 3319
imp 3318 3320
imp 3317 3321
= 688 8
+ 688 1
= 3324 11
imp 3318 3325
imp 3323 3326
all 3327
= 712 8
+ 712 20
= 3330 11
imp 200 3331
imp 3329 3332
all 3333
all 3334
spec 207 728 265
spec 3335 1 3336
spec 3328 747 3337
spec 3322 3057 3338
= 664 0
+ 54 671
+ 54 663
= 3342 0
+ 55 754
+ 2678 3344
+ 764 754
= 3346 746
+ 782 776
= 3348 788
+ 55 776
+ 2687 3350
= 3351 793
imp 3349 3352
imp 770 3353
+ 808 802
= 3355 8
+ 55 802
+ 2696 3357
= 3358 814
imp 3356 3359
imp 770 3360
all 3361
+ 831 825
= 3363 8
+ 55 825
+ 2706 3365
= 3366 230
imp 3364 3367
imp 819 3368
all 3369
all 3370
spec 2728 754 2729
spec 3371 54 3372
spec 3362 746 3373
spec 3354 0 3374
mp 770 3375 886
+ 763 753
= 3377 745
+ 781 775
= 3379 787
+ 895 894
= 3381 897
imp 3380 3382
imp 770 3383
+ 807 801
= 3385 8
+ 904 903
= 3387 814
imp 3386 3388
imp 770 3389
all 3390
+ 830 824
= 3392 8
+ 914 913
= 3394 230
imp 3393 3395
imp 819 3396
all 3397
all 3398
+ 2763 851
= 3400 230
imp 2762 3401
imp 819 3402
all 3403
all 3404
all 3405
spec 867 763 880
spec 3406 753 3407
spec 3399 54 3408
spec 3391 745 3409
spec 3384 8 3410
mp 770 3411 886
+ 762 752
= 3413 744
+ 780 774
= 3415 786
+ 966 965
= 3417 968
imp 3416 3418
imp 770 3419
+ 806 800
= 3421 8
+ 975 974
= 3423 814
imp 3422 3424
imp 770 3425
all 3426
+ 829 823
= 3428 8
+ 984 983
= 3430 230
imp 3429 3431
imp 819 3432
all 3433
all 3434
+ 2802 851
= 3436 230
imp 2801 3437
imp 819 3438
all 3439
all 3440
all 3441
spec 867 762 880
spec 3442 752 3443
spec 3435 54 3444
spec 3427 744 3445
spec 3420 20 3446
mp 770 3447 886
+ 761 751
= 3449 743
+ 779 773
= 3451 785
+ 1012 1011
= 3453 1014
imp 3452 3454
imp 770 3455
+ 805 799
= 3457 8
+ 1021 1020
= 3459 814
imp 3458 3460
imp 770 3461
all 3462
+ 828 822
= 3464 8
+ 1030 1029
= 3466 230
imp 3465 3467
imp 819 3468
all 3469
all 3470
+ 2841 851
= 3472 230
imp 2840 3473
imp 819 3474
all 3475
all 3476
all 3477
spec 867 761 880
spec 3478 751 3479
spec 3471 54 3480
spec 3463 743 3481
spec 3456 96 3482
mp 770 3483 886
+ 760 750
= 3485 742
+ 778 772
= 3487 784
+ 1058 1057
= 3489 1060
imp 3488 3490
imp 770 3491
+ 804 798
= 3493 8
+ 1067 1066
= 3495 814
imp 3494 3496
imp 770 3497
all 3498
+ 827 821
= 3500 8
+ 1076 1075
= 3502 230
imp 3501 3503
imp 819 3504
all 3505
all 3506
+ 2880 851
= 3508 230
imp 2879 3509
imp 819 3510
all 3511
all 3512
all 3513
spec 867 760 880
spec 3514 750 3515
spec 3507 54 3516
spec 3499 742 3517
spec 3492 111 3518
mp 770 3519 886
+ 1100 1099
= 3521 1102
imp 891 3522
imp 770 3523
= 3521 814
imp 2898 3525
imp 770 3526
all 3527
= 3521 230
imp 2898 3529
imp 819 3530
all 3531
all 3532
+ 1100 851
= 3534 230
imp 2909 3535
imp 819 3536
all 3537
all 3538
all 3539
spec 867 54 880
spec 3540 1 3541
spec 3533 54 3542
spec 3528 54 3543
spec 3524 220 3544
mp 770 3545 886
mp 891 3546 959
mp 3486 3520 3547
mp 3450 3484 3548
mp 3414 3448 3549
mp 3378 3412 3550
mp 3347 3376 3551
= 671 3344
= 663 0
= 3342 2933
imp 3554 3555
imp 2932 3556
= 687 0
+ 54 687
= 3559 11
imp 3558 3560
imp 2937 3561
all 3562
spec 2943 671 2944
spec 3563 2678 3564
spec 3557 3344 3565
mp 2930 3566 3013
+ 212 752
+ 756 3568
+ 55 3569
+ 737 1770
+ 51 3571
+ 3570 3572
+ 3569 3571
= 3574 754
+ 757 774
+ 212 3576
+ 738 1779
+ 3577 3578
= 3579 776
+ 55 3577
+ 51 3578
+ 3581 3582
= 3583 3350
imp 3580 3584
imp 891 3585
+ 758 800
+ 757 3587
+ 739 1792
+ 3588 3589
= 3590 8
+ 55 3588
+ 51 3589
+ 3592 3593
= 3594 814
imp 3591 3595
imp 891 3596
all 3597
+ 759 823
+ 758 3599
+ 740 1806
+ 3600 3601
= 3602 8
+ 55 3600
+ 51 3601
+ 3604 3605
= 3606 230
imp 3603 3607
imp 910 3608
all 3609
all 3610
+ 777 845
+ 759 3612
+ 3613 96
= 3614 8
+ 55 3613
+ 3616 924
= 3617 230
imp 3615 3618
imp 910 3619
all 3620
all 3621
all 3622
spec 940 3569 953
spec 3623 3571 3624
spec 3611 54 3625
spec 3598 754 3626
spec 3586 0 3627
mp 891 3628 959
+ 3568 1770
= 3630 753
+ 3576 1779
= 3632 775
+ 51 3576
+ 55 1779
+ 3634 3635
= 3636 894
imp 3633 3637
imp 770 3638
+ 3587 1792
= 3640 8
+ 51 3587
+ 55 1792
+ 3642 3643
= 3644 814
imp 3641 3645
imp 770 3646
all 3647
+ 3599 1806
= 3649 8
+ 51 3599
+ 55 1806
+ 3651 3652
= 3653 230
imp 3650 3654
imp 819 3655
all 3656
all 3657
+ 3612 96
= 3659 8
+ 51 3612
+ 3661 851
= 3662 230
imp 3660 3663
imp 819 3664
all 3665
all 3666
all 3667
spec 867 3568 880
spec 3668 1770 3669
spec 3658 54 3670
spec 3648 753 3671
spec 3639 8 3672
mp 770 3673 886
+ 752 1769
= 3675 752
+ 774 1778
= 3677 774
+ 51 774
+ 3679 1886
= 3680 965
imp 3678 3681
imp 770 3682
+ 800 1791
= 3684 8
+ 51 800
+ 3686 1894
= 3687 814
imp 3685 3688
imp 770 3689
all 3690
+ 823 1805
= 3692 8
+ 51 823
+ 3694 1903
= 3695 230
imp 3693 3696
imp 819 3697
all 3698
all 3699
+ 51 845
+ 3701 851
= 3702 230
imp 992 3703
imp 819 3704
all 3705
all 3706
all 3707
spec 867 752 880
spec 3708 1769 3709
spec 3700 54 3710
spec 3691 752 3711
spec 3683 20 3712
mp 770 3713 886
+ 1011 1928
= 3715 1011
imp 1357 3716
imp 891 3717
+ 1020 1935
= 3719 814
imp 1365 3720
imp 891 3721
all 3722
+ 1029 1943
= 3724 230
imp 1374 3725
imp 910 3726
all 3727
all 3728
spec 1046 1172 1047
spec 3729 54 3730
spec 3723 751 3731
spec 3718 96 3732
mp 891 3733 959
mp 1355 3734 1449
mp 3676 3714 3735
mp 3631 3674 3736
mp 3575 3629 3737
= 21 3572
= 670 3570
+ 737 3577
= 662 3741
+ 3741 0
= 663 3743
imp 270 3744
imp 3742 3745
= 686 8
= 223 0
= 687 11
imp 3748 3749
imp 3747 3750
all 3751
= 710 8
+ 710 20
= 3754 11
imp 200 3755
imp 3753 3756
all 3757
all 3758
spec 207 670 265
spec 3759 21 3760
spec 3752 3570 3761
spec 3746 3572 3762
= 662 0
+ 739 1486
+ 212 3765
+ 756 3766
+ 51 3767
+ 55 1767
+ 3768 3769
+ 3767 1767
= 3771 3569
+ 740 1498
+ 757 3773
+ 212 3774
+ 3775 1777
= 3776 3577
+ 51 3775
+ 55 1777
+ 3778 3779
= 3780 3581
imp 3777 3781
imp 770 3782
+ 741 1514
+ 758 3784
+ 757 3785
+ 3786 1790
= 3787 8
+ 51 3786
+ 55 1790
+ 3789 3790
= 3791 814
imp 3788 3792
imp 770 3793
all 3794
+ 771 1531
+ 759 3796
+ 758 3797
+ 3798 1804
= 3799 8
+ 51 3798
+ 55 1804
+ 3801 3802
= 3803 230
imp 3800 3804
imp 819 3805
all 3806
all 3807
+ 797 2238
+ 777 3809
+ 759 3810
+ 3811 96
= 3812 8
+ 51 3811
+ 3814 851
= 3815 230
imp 3813 3816
imp 819 3817
all 3818
all 3819
all 3820
spec 867 3767 880
spec 3821 1767 3822
spec 3808 54 3823
spec 3795 3569 3824
spec 3783 0 3825
mp 770 3826 886
+ 3766 1766
= 3828 3568
+ 3774 1776
= 3830 3576
+ 51 3774
+ 3832 1840
= 3833 3634
imp 3831 3834
imp 1181 3835
+ 3785 1789
= 3837 8
+ 51 3785
+ 3839 1848
= 3840 1211
imp 3838 3841
imp 1181 3842
all 3843
+ 3797 1803
= 3845 8
+ 51 3797
+ 3847 1857
= 3848 230
imp 3846 3849
imp 1216 3850
all 3851
all 3852
+ 3810 96
= 3854 8
+ 51 3810
+ 3856 924
= 3857 230
imp 3855 3858
imp 1216 3859
all 3860
all 3861
all 3862
spec 1255 3766 1256
spec 3863 1766 3864
spec 3853 1 3865
spec 3844 3568 3866
spec 3836 8 3867
mp 1181 3868 1262
+ 3765 1482
= 3870 752
+ 3773 1495
= 3872 774
+ 51 3773
+ 3874 1885
= 3875 3679
imp 3873 3876
imp 1181 3877
+ 3784 1511
= 3879 8
+ 51 3784
+ 3881 1893
= 3882 1211
imp 3880 3883
imp 1181 3884
all 3885
+ 3796 1528
= 3887 8
+ 51 3796
+ 3889 1902
= 3890 230
imp 3888 3891
imp 1216 3892
all 3893
all 3894
+ 3809 96
= 3896 8
+ 51 3809
+ 3898 924
= 3899 230
imp 3897 3900
imp 1216 3901
all 3902
all 3903
all 3904
spec 1255 3765 1256
spec 3905 1482 3906
spec 3895 1 3907
spec 3886 752 3908
spec 3878 20 3909
mp 1181 3910 1262
+ 1486 1481
= 3912 751
+ 1498 1494
= 3914 773
+ 55 1498
+ 3916 1659
= 3917 1011
imp 3915 3918
imp 891 3919
+ 1514 1510
= 3921 8
+ 55 1514
+ 3923 1667
= 3924 814
imp 3922 3925
imp 891 3926
all 3927
+ 1531 1527
= 3929 8
+ 55 1531
+ 3931 1676
= 3932 230
imp 3930 3933
imp 910 3934
all 3935
all 3936
+ 55 2238
+ 3938 924
= 3939 230
imp 2369 3940
imp 910 3941
all 3942
all 3943
all 3944
spec 940 1486 953
spec 3945 1481 3946
spec 3937 54 3947
spec 3928 751 3948
spec 3920 96 3949
mp 891 3950 959
+ 1171 750
= 3952 750
+ 1185 772
= 3954 772
+ 1701 1700
= 3956 1057
imp 3955 3957
imp 891 3958
+ 1201 798
= 3960 8
+ 1707 1706
= 3962 814
imp 3961 3963
imp 891 3964
all 3965
+ 1220 821
= 3967 8
+ 1714 1713
= 3969 230
imp 3968 3970
imp 910 3971
all 3972
all 3973
spec 2416 750 2417
spec 3974 54 3975
spec 3966 750 3976
spec 3959 111 3977
mp 891 3978 959
+ 1428 1099
= 3980 1099
imp 1181 3981
imp 770 3982
= 3980 814
imp 1433 3984
imp 770 3985
all 3986
= 3980 230
imp 1433 3988
imp 819 3989
all 3990
all 3991
+ 1428 851
= 3993 230
imp 1117 3994
imp 819 3995
all 3996
all 3997
all 3998
spec 867 1 880
spec 3999 1 4000
spec 3992 54 4001
spec 3987 1 4002
spec 3983 220 4003
mp 770 4004 886
mp 1181 4005 1262
mp 3953 3979 4006
mp 3913 3951 4007
mp 3871 3911 4008
mp 3829 3869 4009
mp 3772 3827 4010
= 245 3769
= 223 3768
+ 756 3775
= 661 4014
= 277 0
+ 4014 0
= 662 4017
imp 4016 4018
imp 4015 4019
= 221 8
= 685 0
= 686 11
imp 4022 4023
imp 4021 4024
all 4025
= 708 8
+ 708 20
= 4028 11
imp 200 4029
imp 4027 4030
all 4031
all 4032
spec 207 223 265
spec 4033 245 4034
spec 4026 3768 4035
spec 4020 3769 4036
= 661 0
+ 2193 1176
+ 2192 1175
= 4040 3767
+ 2200 1189
= 4042 3775
+ 2205 1193
= 4044 3778
imp 4043 4045
imp 1181 4046
+ 2211 1205
= 4048 8
+ 2216 1209
= 4050 1211
imp 4049 4051
imp 1181 4052
all 4053
+ 2223 1224
= 4055 8
+ 2228 1228
= 4057 230
imp 4056 4058
imp 1216 4059
all 4060
all 4061
spec 2251 1175 2252
spec 4062 1 4063
spec 4054 3767 4064
spec 4047 0 4065
mp 1181 4066 1262
+ 1488 1174
= 4068 3766
+ 1500 1188
= 4070 3774
+ 2262 1269
= 4072 3832
imp 4071 4073
imp 1181 4074
+ 1516 1204
= 4076 8
+ 2270 1277
= 4078 1211
imp 4077 4079
imp 1181 4080
all 4081
+ 1533 1223
= 4083 8
+ 2279 1286
= 4085 230
imp 4084 4086
imp 1216 4087
all 4088
all 4089
+ 2289 924
= 4091 230
imp 2288 4092
imp 1216 4093
all 4094
all 4095
all 4096
spec 1255 1488 1256
spec 4097 1174 4098
spec 4090 1 4099
spec 4082 3766 4100
spec 4075 8 4101
mp 1181 4102 1262
+ 1487 1173
= 4104 3765
+ 1499 1187
= 4106 3773
+ 1615 1314
= 4108 3874
imp 4107 4109
imp 1181 4110
+ 1515 1203
= 4112 8
+ 1623 1322
= 4114 1211
imp 4113 4115
imp 1181 4116
all 4117
+ 1532 1222
= 4119 8
+ 1632 1331
= 4121 230
imp 4120 4122
imp 1216 4123
all 4124
all 4125
spec 2338 1173 2339
spec 4126 1 4127
spec 4118 3765 4128
spec 4111 20 4129
mp 1181 4130 1262
+ 1660 1359
= 4132 3916
imp 2348 4133
imp 770 4134
+ 1668 1367
= 4136 814
imp 2354 4137
imp 770 4138
all 4139
+ 1677 1376
= 4141 230
imp 2361 4142
imp 819 4143
all 4144
all 4145
+ 2370 851
= 4147 230
imp 2369 4148
imp 819 4149
all 4150
all 4151
all 4152
spec 867 1486 880
spec 4153 1172 4154
spec 4146 54 4155
spec 4140 1486 4156
spec 4135 96 4157
mp 770 4158 886
mp 2346 4159 2450
mp 4105 4131 4160
mp 4069 4103 4161
mp 4041 4067 4162
= 661 2459
imp 1458 4164
imp 2458 4165
= 221 11
imp 1464 4167
imp 2463 4168
all 4169
spec 2472 96 2473
spec 4170 2193 4171
spec 4166 1176 4172
mp 2456 4173 2553
mp 1454 4174 2672
subst 4038 4039 3768 4163 4175
mp 4013 4037 4176
+ 1768 2680
+ 1767 2679
= 4179 1767
+ 1777 2684
= 4181 1777
+ 1783 2688
= 4183 3779
imp 4182 4184
imp 770 4185
+ 1790 2693
= 4187 8
+ 1796 2697
= 4189 814
imp 4188 4190
imp 770 4191
all 4192
+ 1804 2703
= 4194 8
+ 1810 2707
= 4196 230
imp 4195 4197
imp 819 4198
all 4199
all 4200
+ 1822 851
= 4202 230
imp 1821 4203
imp 819 4204
all 4205
all 4206
all 4207
spec 867 1767 880
spec 4208 2679 4209
spec 4201 54 4210
spec 4193 1767 4211
spec 4186 0 4212
mp 770 4213 886
+ 1766 2194
= 4215 1766
+ 1776 2201
= 4217 1776
+ 1840 2739
= 4219 1840
imp 4218 4220
imp 1181 4221
+ 1789 2212
= 4223 8
+ 1848 2746
= 4225 1211
imp 4224 4226
imp 1181 4227
all 4228
+ 1803 2224
= 4230 8
+ 1857 2754
= 4232 230
imp 4231 4233
imp 1216 4234
all 4235
all 4236
spec 1874 2194 1875
spec 4237 1 4238
spec 4229 1766 4239
spec 4222 8 4240
mp 1181 4241 1262
+ 1885 2307
= 4243 1885
imp 1884 4244
imp 1181 4245
+ 1893 2314
= 4247 1211
imp 1892 4248
imp 1181 4249
all 4250
+ 1902 2322
= 4252 230
imp 1901 4253
imp 1216 4254
all 4255
all 4256
+ 1910 924
= 4258 230
imp 1640 4259
imp 1216 4260
all 4261
all 4262
all 4263
spec 1255 1482 1256
spec 4264 1769 4265
spec 4257 1 4266
spec 4251 1482 4267
spec 4246 20 4268
mp 1181 4269 1262
mp 1882 4270 1984
mp 4216 4242 4271
mp 4180 4214 4272
= 277 1993
imp 88 4274
imp 1991 4275
spec 2007 0 2008
spec 2471 1768 4277
spec 4276 2680 4278
mp 1989 4279 2099
mp 2929 4280 3047
subst 4016 4178 3769 4273 4281
mp 4012 4177 4282
subst 3764 3770 3570 4011 4283
mp 3740 3763 4284
+ 1772 2196
+ 1771 2195
= 4287 3571
+ 1780 2202
= 4289 3578
+ 1784 2206
= 4291 3582
imp 4290 4292
imp 1181 4293
+ 1793 2213
= 4295 8
+ 1797 2217
= 4297 1211
imp 4296 4298
imp 1181 4299
all 4300
+ 1807 2225
= 4302 8
+ 1811 2229
= 4304 230
imp 4303 4305
imp 1216 4306
all 4307
all 4308
+ 826 2237
+ 803 4310
+ 771 4311
+ 759 4312
+ 4313 96
= 4314 8
+ 51 4313
+ 4316 924
= 4317 230
imp 4315 4318
imp 1216 4319
all 4320
all 4321
all 4322
spec 1255 1771 1256
spec 4323 2195 4324
spec 4309 1 4325
spec 4301 3571 4326
spec 4294 0 4327
mp 1181 4328 1262
+ 1770 2194
= 4330 1770
+ 1779 2201
= 4332 1779
+ 1841 2263
= 4334 3635
imp 4333 4335
imp 770 4336
+ 1792 2212
= 4338 8
+ 1849 2271
= 4340 814
imp 4339 4341
imp 770 4342
all 4343
+ 1806 2224
= 4345 8
+ 1858 2280
= 4347 230
imp 4346 4348
imp 819 4349
all 4350
all 4351
+ 4312 96
= 4353 8
+ 51 4312
+ 4355 851
= 4356 230
imp 4354 4357
imp 819 4358
all 4359
all 4360
all 4361
spec 867 1770 880
spec 4362 2194 4363
spec 4352 54 4364
spec 4344 1770 4365
spec 4337 8 4366
mp 770 4367 886
+ 1769 1769
= 4369 1769
+ 1778 1778
= 4371 1778
+ 1886 2307
= 4373 1886
imp 4372 4374
imp 891 4375
+ 1791 1791
= 4377 8
+ 1894 2314
= 4379 814
imp 4378 4380
imp 891 4381
all 4382
+ 1805 1805
= 4384 8
+ 1903 2322
= 4386 230
imp 4385 4387
imp 910 4388
all 4389
all 4390
+ 4311 96
= 4392 8
+ 55 4311
+ 4394 924
= 4395 230
imp 4393 4396
imp 910 4397
all 4398
all 4399
all 4400
spec 940 1769 953
spec 4401 1769 4402
spec 4391 54 4403
spec 4383 1769 4404
spec 4376 20 4405
mp 891 4406 959
+ 1172 1172
= 4408 1172
+ 1186 1186
= 4410 1186
+ 1928 1928
= 4412 1928
imp 4411 4413
imp 1181 4414
+ 1202 1202
= 4416 8
+ 1935 1935
= 4418 1211
imp 4417 4419
imp 1181 4420
all 4421
+ 1221 1221
= 4423 8
+ 1943 1943
= 4425 230
imp 4424 4426
imp 1216 4427
all 4428
all 4429
+ 4310 96
= 4431 8
+ 51 4310
+ 4433 924
= 4434 230
imp 4432 4435
imp 1216 4436
all 4437
all 4438
all 4439
spec 1255 1172 1256
spec 4440 1172 4441
spec 4430 1 4442
spec 4422 1172 4443
spec 4415 96 4444
mp 1181 4445 1262
+ 1401 1401
= 4447 1401
imp 2387 4448
imp 1181 4449
+ 1408 1408
= 4451 1211
imp 2393 4452
imp 1181 4453
all 4454
+ 1416 1416
= 4456 230
imp 2400 4457
imp 1216 4458
all 4459
all 4460
+ 51 2237
+ 4462 924
= 4463 230
imp 2408 4464
imp 1216 4465
all 4466
all 4467
all 4468
spec 1255 1171 1256
spec 4469 1171 4470
spec 4461 1 4471
spec 4455 1171 4472
spec 4450 111 4473
mp 1181 4474 1262
mp 2385 4475 2449
mp 4409 4446 4476
mp 4370 4407 4477
mp 4331 4368 4478
mp 4288 4329 4479
= 96 2101
+ 2101 0
= 201 4482
imp 200 4483
imp 4481 4484
= 111 8
= 223 11
imp 1992 4487
imp 4486 4488
all 4489
= 220 8
= 241 11
imp 200 4492
imp 4491 4493
all 4494
all 4495
spec 207 20 265
spec 4496 8 4497
spec 4490 1772 4498
spec 4485 2196 4499
mp 1988 4500 2188
mp 2455 4501 2604
subst 270 4286 3572 4480 4502
mp 3739 4285 4503
subst 3554 3573 3344 3738 4504
mp 3553 3567 4505
subst 3343 3345 747 3552 4506
spec 210 671 265
subst 3340 3341 747 4507 4508
mp 3315 3339 4509
= 1 2679
= 1 2950
imp 3318 4512
spec 216 1 2953
spec 4513 2679 4514
= 1 2194
= 1 213
imp 3318 4517
spec 2962 1 2963
spec 4518 2194 4519
= 1 1769
= 1 2959
imp 3318 4522
spec 2972 1 2973
spec 4523 1769 4524
= 1 1172
= 1 2969
imp 3318 4527
spec 2982 1 2983
spec 4528 1172 4529
= 1 1171
= 1 2979
imp 3318 4532
spec 2992 1 2993
spec 4533 1171 4534
= 1 1
= 1 2989
imp 3318 4537
spec 3002 1 3003
spec 4538 1 4539
refl 1
law 4541
mp 4536 4540 4542
mp 4531 4535 4543
mp 4526 4530 4544
mp 4521 4525 4545
mp 4516 4520 4546
mp 4511 4515 4547
mp 3314 4510 4548
subst 736 3058 747 3313 4549
subst 736 747 727 3056 4550
mp 733 734 4551
intro 4552
mp 684 731 4553
+ 674 0
= 4555 662
imp 4556 83
all 4557
imp 4558 83
+ 691 0
= 4560 686
imp 4561 83
all 4562
imp 4563 83
+ 686 8
= 697 4565
imp 4566 83
all 4567
imp 4568 83
imp 166 4569
imp 4564 4570
+ 1154 0
= 4572 710
imp 4573 83
all 4574
imp 4575 83
+ 1156 0
+ 710 8
= 4577 4578
imp 4579 83
all 4580
imp 4581 83
imp 92 4582
imp 4576 4583
all 4584
+ 298 219
+ 4586 1152
+ 4587 274
+ 4588 0
= 4589 96
imp 4590 83
all 4591
imp 4592 83
+ 4588 20
+ 4594 0
= 4595 119
imp 4596 83
all 4597
imp 4598 83
imp 92 4599
imp 4593 4600
all 4601
all 4602
spec 128 726 265
spec 4603 670 4604
spec 4585 147 4605
spec 4571 21 4606
= 112 277
imp 4608 83
all 4609
imp 4610 83
+ 673 0
= 4612 661
imp 4613 83
all 4614
imp 4615 83
+ 690 0
= 4617 221
imp 4618 83
all 4619
imp 4620 83
= 245 8
imp 4622 83
all 4623
imp 4624 83
+ 221 8
= 4560 4626
imp 4627 83
all 4628
imp 4629 83
imp 4625 4630
imp 4621 4631
+ 1153 0
= 4633 708
imp 4634 83
all 4635
imp 4636 83
+ 1470 0
+ 708 8
= 4638 4639
imp 4640 83
all 4641
imp 4642 83
imp 92 4643
imp 4637 4644
all 4645
+ 4587 0
= 4647 96
imp 4648 83
all 4649
imp 4650 83
+ 4587 20
+ 4652 0
= 4653 119
imp 4654 83
all 4655
imp 4656 83
imp 92 4657
imp 4651 4658
all 4659
all 4660
spec 128 725 265
spec 4661 223 4662
spec 4646 96 4663
spec 4632 245 4664
+ 241 0
= 4666 111
imp 4667 83
all 4668
imp 4669 83
= 609 220
imp 4671 83
all 4672
imp 4673 83
+ 275 0
= 4675 219
imp 4676 83
all 4677
imp 4678 83
= 609 8
imp 4680 83
all 4681
imp 4682 83
= 4617 277
imp 4684 83
all 4685
imp 4686 83
imp 4683 4687
imp 4679 4688
+ 1152 0
= 4690 274
imp 4691 83
all 4692
imp 4693 83
+ 1756 0
= 4695 289
imp 4696 83
all 4697
imp 4698 83
imp 92 4699
imp 4694 4700
all 4701
+ 4586 0
= 4703 96
imp 4704 83
all 4705
imp 4706 83
+ 4586 20
+ 4708 0
= 4709 119
imp 4710 83
all 4711
imp 4712 83
imp 92 4713
imp 4707 4714
all 4715
all 4716
spec 128 241 265
spec 4717 111 4718
spec 4702 243 4719
spec 4689 96 4720
= 4675 8
imp 4722 83
all 4723
imp 4724 83
imp 1750 4725
spec 94 241 265
spec 4726 111 4727
mp 242 4728 265
mp 4674 4721 4729
imp 1744 4683
spec 94 243 265
spec 4731 96 4732
mp 244 4733 265
mp 4670 4730 4734
mp 4616 4665 4735
= 96 245
imp 1458 4625
spec 94 96 265
spec 4738 245 4739
= 0 277
refl 245
law 4742
subst 4741 245 96 265 4743
mp 4737 4740 4744
mp 4611 4736 4745
mp 4559 4607 4746
mp 657 4747 265
mp 680 4554 4748
mp 669 672 4749
intro 4750
mp 658 660 4751
mp 640 653 4752
s 201
+ 4754 0
= 4755 8
imp 4756 83
all 4757
imp 4758 83
imp 4759 83
s 223
+ 4761 0
= 4762 8
imp 4763 83
all 4764
imp 4765 83
imp 4766 83
imp 4767 649
spec 197 21 265
spec 4768 0 4769
+ 674 8
s 4771
+ 4772 0
= 4773 4771
imp 4774 83
all 4775
imp 4776 83
+ 726 0
spec 143 4778 265
+ 662 4754
+ 4780 0
= 4781 4771
imp 4782 83
all 4783
imp 4784 83
= 4773 4780
imp 4786 83
all 4787
imp 4788 83
+ 691 20
s 4790
+ 4791 0
+ 686 4761
= 4792 4793
imp 4794 83
all 4795
imp 4796 83
+ 4793 0
= 4798 8
imp 4799 83
all 4800
imp 4801 83
= 4792 8
imp 4803 83
all 4804
imp 4805 83
imp 4802 4806
imp 4797 4807
+ 1154 96
s 4809
+ 4810 0
= 4811 20
imp 4812 83
all 4813
imp 4814 83
= 4811 8
imp 4816 83
all 4817
imp 4818 83
imp 92 4819
imp 4815 4820
all 4821
s 21
+ 670 4823
s 4778
spec 109 4825 265
spec 4822 4824 4826
spec 4808 4778 4827
+ 4825 1
= 4829 4824
spec 4787 1 265
+ 4772 1
= 4832 0
= 0 4780
= 4780 0
+ 738 762
+ 737 4836
+ 51 4837
+ 3570 4838
+ 3569 4837
= 4840 746
+ 739 780
+ 738 4842
+ 3577 4843
= 4844 788
+ 51 4843
+ 3581 4846
= 4847 793
imp 4845 4848
imp 891 4849
+ 740 806
+ 739 4851
+ 3588 4852
= 4853 8
+ 51 4852
+ 3592 4855
= 4856 814
imp 4854 4857
imp 891 4858
all 4859
+ 741 829
+ 740 4861
+ 3600 4862
= 4863 8
+ 51 4862
+ 3604 4865
= 4866 230
imp 4864 4867
imp 910 4868
all 4869
all 4870
spec 3623 4837 3624
spec 4871 54 4872
spec 4860 746 4873
spec 4850 0 4874
mp 891 4875 959
+ 3568 4836
= 4877 745
+ 3576 4842
= 4879 787
+ 55 4842
+ 3634 4881
= 4882 897
imp 4880 4883
imp 770 4884
+ 3587 4851
= 4886 8
+ 55 4851
+ 3642 4888
= 4889 814
imp 4887 4890
imp 770 4891
all 4892
+ 3599 4861
= 4894 8
+ 55 4861
+ 3651 4896
= 4897 230
imp 4895 4898
imp 819 4899
all 4900
all 4901
spec 3668 4836 3669
spec 4902 54 4903
spec 4893 745 4904
spec 4885 8 4905
mp 770 4906 886
+ 55 780
+ 3679 4908
= 4909 968
imp 964 4910
imp 770 4911
+ 55 806
+ 3686 4913
= 4914 814
imp 973 4915
imp 770 4916
all 4917
+ 55 829
+ 3694 4919
= 4920 230
imp 982 4921
imp 819 4922
all 4923
all 4924
spec 3708 762 3709
spec 4925 54 4926
spec 4918 744 4927
spec 4912 20 4928
mp 770 4929 886
mp 962 4930 1133
mp 4878 4907 4931
mp 4841 4876 4932
= 4823 4838
= 4754 0
= 4780 3743
imp 4935 4936
imp 3742 4937
= 4761 0
= 4793 11
imp 4939 4940
imp 3747 4941
all 4942
spec 3759 4823 3760
spec 4943 3570 4944
spec 4938 4838 4945
mp 3740 4946 4284
+ 54 21
+ 54 201
= 4949 0
+ 2678 3572
+ 764 3571
= 4952 4837
+ 782 3578
= 4954 4843
+ 2687 3582
= 4956 4846
imp 4955 4957
imp 1181 4958
+ 808 3589
= 4960 8
+ 2696 3593
= 4962 1211
imp 4961 4963
imp 1181 4964
all 4965
+ 831 3601
= 4967 8
+ 2706 3605
= 4969 230
imp 4968 4970
imp 1216 4971
all 4972
all 4973
+ 2721 924
= 4975 230
imp 2720 4976
imp 1216 4977
all 4978
all 4979
all 4980
spec 1255 764 1256
spec 4981 3571 4982
spec 4974 1 4983
spec 4966 4837 4984
spec 4959 0 4985
mp 1181 4986 1262
+ 763 1770
= 4988 4836
+ 781 1779
= 4990 4842
+ 895 3635
= 4992 4881
imp 4991 4993
imp 770 4994
+ 807 1792
= 4996 8
+ 904 3643
= 4998 814
imp 4997 4999
imp 770 5000
all 5001
+ 830 1806
= 5003 8
+ 914 3652
= 5005 230
imp 5004 5006
imp 819 5007
all 5008
all 5009
spec 3406 1770 3407
spec 5010 54 5011
spec 5002 4836 5012
spec 4995 8 5013
mp 770 5014 886
+ 966 1886
= 5016 4908
imp 2780 5017
imp 770 5018
+ 975 1894
= 5020 814
imp 2786 5021
imp 770 5022
all 5023
+ 984 1903
= 5025 230
imp 2793 5026
imp 819 5027
all 5028
all 5029
spec 3442 1769 3443
spec 5030 54 5031
spec 5024 762 5032
spec 5019 20 5033
mp 770 5034 886
mp 2778 5035 2925
mp 4989 5015 5036
mp 4953 4987 5037
= 4949 2933
imp 270 5039
imp 2932 5040
+ 54 223
= 5042 11
imp 3748 5043
imp 2937 5044
all 5045
spec 2943 21 2944
spec 5046 2678 5047
spec 5041 3572 5048
mp 2930 5049 3013
mp 3739 5050 4503
subst 4950 4951 4838 5038 5051
spec 210 21 265
subst 4935 4948 4838 5052 5053
mp 4934 4947 5054
subst 4835 4839 747 4933 5055
refl 4824
law 5057
subst 4834 4824 747 5056 5058
= 4825 747
= 4772 3316
= 4832 3319
imp 3318 5062
imp 5061 5063
= 4791 8
+ 4791 1
= 5066 11
imp 3318 5067
imp 5065 5068
all 5069
= 4810 8
+ 4810 20
= 5072 11
imp 200 5073
imp 5071 5074
all 5075
all 5076
spec 207 4825 265
spec 5077 1 5078
spec 5070 747 5079
spec 5064 3057 5080
= 4772 0
+ 54 4778
+ 54 4771
= 5084 0
= 4778 3344
= 4771 0
= 5084 2933
imp 5087 5088
imp 2932 5089
= 4790 0
+ 54 4790
= 5092 11
imp 5091 5093
imp 2937 5094
all 5095
spec 2943 4778 2944
spec 5096 2678 5097
spec 5090 3344 5098
mp 2930 5099 3013
+ 755 2680
+ 754 2679
= 5102 754
+ 776 2684
= 5104 776
+ 790 2688
= 5106 3350
imp 5105 5107
imp 770 5108
+ 802 2693
= 5110 8
+ 811 2697
= 5112 814
imp 5111 5113
imp 770 5114
all 5115
+ 825 2703
= 5117 8
+ 834 2707
= 5119 230
imp 5118 5120
imp 819 5121
all 5122
all 5123
spec 858 2679 881
spec 5124 54 5125
spec 5116 754 5126
spec 5109 0 5127
mp 770 5128 886
+ 753 2194
= 5130 753
+ 775 2201
= 5132 775
+ 894 2739
= 5134 894
imp 5133 5135
imp 891 5136
+ 801 2212
= 5138 8
+ 903 2746
= 5140 814
imp 5139 5141
imp 891 5142
all 5143
+ 824 2224
= 5145 8
+ 913 2754
= 5147 230
imp 5146 5148
imp 910 5149
all 5150
all 5151
spec 931 2194 954
spec 5152 54 5153
spec 5144 753 5154
spec 5137 8 5155
mp 891 5156 959
+ 965 2307
= 5158 965
imp 3678 5159
imp 891 5160
+ 974 2314
= 5162 814
imp 3685 5163
imp 891 5164
all 5165
+ 983 2322
= 5167 230
imp 3693 5168
imp 910 5169
all 5170
all 5171
spec 1000 1769 1001
spec 5172 54 5173
spec 5166 752 5174
spec 5161 20 5175
mp 891 5176 959
mp 3676 5177 3735
mp 5131 5157 5178
mp 5103 5129 5179
= 4771 1142
imp 88 5181
imp 1140 5182
= 4790 11
imp 200 5184
imp 1146 5185
all 5186
spec 1161 0 1162
spec 5187 755 5188
spec 5183 2680 5189
mp 1138 5190 2674
mp 2929 5191 3047
subst 5087 5101 3344 5180 5192
mp 5086 5100 5193
subst 5085 3345 747 3552 5194
spec 210 4778 265
subst 5082 5083 747 5195 5196
mp 5060 5081 5197
mp 3314 5198 4548
subst 4833 3058 747 3313 5199
subst 4833 747 4824 5059 5200
mp 4830 4831 5201
intro 5202
mp 4789 4828 5203
+ 662 0
= 5205 674
imp 5206 83
all 5207
imp 5208 83
+ 686 0
= 5210 691
imp 5211 83
all 5212
imp 5213 83
+ 691 8
= 4798 5215
imp 5216 83
all 5217
imp 5218 83
imp 4766 5219
imp 5214 5220
+ 710 0
= 5222 1154
imp 5223 83
all 5224
imp 5225 83
+ 3754 0
+ 1154 8
= 5227 5228
imp 5229 83
all 5230
imp 5231 83
imp 92 5232
imp 5226 5233
all 5234
+ 286 274
+ 298 111
+ 5236 5237
+ 5238 0
= 5239 96
imp 5240 83
all 5241
imp 5242 83
+ 5238 20
+ 5244 0
= 5245 119
imp 5246 83
all 5247
imp 5248 83
imp 92 5249
imp 5243 5250
all 5251
all 5252
spec 128 670 265
spec 5253 726 5254
spec 5235 4823 5255
spec 5221 0 5256
+ 277 0
= 5258 111
imp 5259 83
all 5260
imp 5261 83
+ 661 0
= 5263 673
imp 5264 83
all 5265
imp 5266 83
+ 221 0
= 5268 690
imp 5269 83
all 5270
imp 5271 83
+ 685 0
= 5273 8
imp 5274 83
all 5275
imp 5276 83
+ 690 8
= 5210 5278
imp 5279 83
all 5280
imp 5281 83
imp 5277 5282
imp 5272 5283
+ 708 0
= 5285 1153
imp 5286 83
all 5287
imp 5288 83
+ 4028 0
+ 1153 8
= 5290 5291
imp 5292 83
all 5293
imp 5294 83
imp 92 5295
imp 5289 5296
all 5297
+ 5236 0
= 5299 96
imp 5300 83
all 5301
imp 5302 83
+ 5236 20
+ 5304 0
= 5305 119
imp 5306 83
all 5307
imp 5308 83
imp 92 5309
imp 5303 5310
all 5311
all 5312
spec 128 223 265
spec 5313 725 5314
spec 5298 245 5315
spec 5284 96 5316
= 112 241
imp 5318 83
all 5319
imp 5320 83
= 245 266
imp 5322 83
all 5323
imp 5324 83
= 268 275
imp 5326 83
all 5327
imp 5328 83
= 5268 531
imp 5330 83
all 5331
imp 5332 83
imp 4625 5333
imp 5329 5334
= 279 1152
imp 5336 83
all 5337
imp 5338 83
+ 1152 8
= 5273 5340
imp 5341 83
all 5342
imp 5343 83
imp 92 5344
imp 5339 5345
all 5346
= 291 96
imp 5348 83
all 5349
imp 5350 83
+ 287 0
= 5352 119
imp 5353 83
all 5354
imp 5355 83
imp 92 5356
imp 5351 5357
all 5358
all 5359
spec 128 111 265
spec 5360 241 5361
spec 5347 96 5362
spec 5335 243 5363
= 111 241
imp 1464 393
spec 94 111 265
spec 5366 241 5367
= 0 266
refl 241
law 5370
subst 5369 241 111 265 5371
mp 5365 5368 5372
mp 5325 5364 5373
= 96 243
spec 4738 243 4739
= 0 241
refl 243
law 5378
subst 5377 243 96 265 5379
mp 5375 5376 5380
mp 5321 5374 5381
mp 5267 5317 5382
imp 4016 5277
spec 94 245 265
spec 5384 96 5385
mp 246 5386 265
mp 5262 5383 5387
mp 5209 5257 5388
mp 4759 5389 265
mp 4785 5204 5390
mp 4777 4779 5391
intro 5392
mp 4760 4770 5393
mp 635 4753 5394
intro 5395
intro 5396
intro 5397
gen 5398
gen 5399
gen 5400
gen 5401
gen 5402
gen 5403
mp 256 631 5404
intro 5405
* 274 8
+ 5407 220
* 219 8
+ 5409 111
+ 5408 5410
= 5411 0
* 221 0
+ 5413 223
* 708 8
+ 5415 661
= 5416 0
+ 70 223
* 96 8
+ 5419 661
+ 5419 0
= 5420 5421
refl 5418
law 5423
subst 5422 223 8 265 5424
+ 64 661
= 5416 5426
refl 5414
law 5428
subst 5427 221 20 265 5429
subst 5417 5418 230 5425 5430
* 0 220
* 0 219
+ 96 111
+ 5433 5434
+ 5432 5435
= 0 5416
+ 5432 5433
+ 5438 5434
* 8 219
* 8 274
+ 5440 5441
+ 5442 0
+ 5441 0
+ 5440 5444
= 5443 5445
* 20 274
+ 5447 8
+ 5448 0
+ 5447 11
= 5449 5450
all 5451
spec 26 5432 265
spec 5452 5433 5453
spec 5446 5434 5454
+ 5438 223
+ 5442 661
= 5457 5443
+ 0 220
= 245 5459
spec 18 111 265
spec 5460 96 5461
refl 5456
law 5463
subst 5458 223 5434 5462 5464
+ 0 661
= 5416 5466
= 5415 0
+ 220 219
* 5469 0
+ 219 274
* 5471 8
= 5472 0
+ 227 225
+ 5409 5407
= 5475 0
+ 5432 225
+ 5440 5407
+ 5440 0
= 5478 5479
* 274 0
* 0 274
= 5481 5482
spec 66 219 265
spec 5483 0 5484
refl 5477
law 5486
subst 5480 225 5433 5485 5487
+ 0 5407
= 5475 5489
= 225 5433
spec 66 220 265
spec 5491 0 5492
refl 5474
law 5494
subst 5490 227 5432 5493 5495
subst 5476 5477 5438 5488 5496
* 5471 0
+ 225 5481
= 5498 5499
* 289 0
+ 5481 59
= 5501 5502
all 5503
spec 80 220 265
spec 5504 219 5505
spec 5500 0 5506
subst 5473 5474 5438 5497 5507
= 5415 64
spec 546 220 547
refl 5413
law 5511
subst 5509 221 5469 5510 5512
subst 5468 5470 5438 5508 5513
subst 5467 5413 5438 5514 5429
subst 5417 5456 5439 5465 5515
subst 5417 5439 5436 5455 5516
subst 5437 5414 5436 5517 5429
+ 5433 111
+ 5432 96
+ 5519 5520
+ 5441 220
+ 5440 111
+ 5522 5523
= 5524 0
+ 5432 5434
+ 5433 5526
+ 5441 5479
= 5528 5445
* 20 286
+ 5530 11
+ 5530 0
+ 8 5532
= 5531 5533
all 5534
spec 37 5433 265
spec 5535 5432 5536
spec 5529 5434 5537
+ 111 5520
+ 5433 5539
+ 220 5523
+ 5441 5541
= 5542 5444
= 5541 0
+ 5432 223
+ 5440 661
= 5546 5479
refl 5545
law 5548
subst 5547 223 5434 5462 5549
+ 220 5479
+ 5440 245
= 5551 5552
+ 219 11
+ 8 268
= 5554 5555
all 5556
spec 37 111 265
spec 5557 5432 5558
spec 5553 96 5559
subst 5544 5545 5526 5550 5560
refl 5540
law 5562
subst 5543 5539 5526 5561 5563
+ 5522 0
+ 5441 245
= 5565 5566
+ 5530 8
+ 5568 0
= 5569 5531
all 5570
spec 26 5433 265
spec 5571 111 5572
spec 5567 5520 5573
subst 5525 5540 5527 5564 5574
subst 5525 5527 5436 5538 5575
+ 5519 228
+ 5522 5410
= 5578 5565
= 5410 564
refl 228
law 5581
subst 5580 227 5432 5493 5582
refl 5577
law 5584
subst 5579 228 5520 5583 5585
+ 0 5410
= 5411 5587
= 5408 5459
refl 226
law 5590
subst 5589 225 5433 5485 5591
refl 229
law 5593
subst 5588 226 5519 5592 5594
subst 5412 5577 5521 5586 5595
subst 5412 5521 5436 5576 5596
subst 5412 5436 5414 5518 5597
subst 5412 5414 230 5431 5598
intro 5599
intro 5600
gen 5601
gen 5602
gen 5603
gen 5604
gen 5605
gen 5606
gen 5607
mp 240 5406 5608
intro 5609
+ 757 8
= 0 5611
= 5611 0
spec 6 0 265
= 5611 16
refl 213
law 5616
subst 5615 212 1 2071 5617
subst 5613 5 0 5614 5618
subst 5612 213 0 5619 5617
subst 200 0 213 5620 265
intro 5621
gen 5622
gen 5623
gen 5624
mp 218 5610 5625
intro 5626
+ 0 54
spec 18 0 265
spec 17 54 5629
+ 8 54
= 0 5631
= 5631 0
s 2
s 2564
= 5635 147
refl 5634
law 5637
subst 5636 2 0 3019 5638
addS 0 1
law 5640
subst 5633 5634 147 5639 5641
refl 5628
law 5643
subst 5632 5628 147 5642 5644
subst 1141 5628 209 5630 5645
gen 5646
mp 211 5627 5647
intro 5648
+ 8 20
+ 20 96
= 5651 28
refl 5650
law 5653
subst 5652 20 0 265 5654
= 223 537
refl 201
law 5657
subst 5656 96 8 265 5658
subst 3748 5650 11 5655 5659
intro 5660
intro 5661
gen 5662
gen 5663
gen 5664
gen 5665
mp 208 5649 5666
intro 5667
imp 158 83
spec 193 0 265
spec 192 8 5670
mp 5669 5671 265
mp 166 265 5672
intro 5673
dne 5674
intro 5675
gen 5676
gen 5677
mp 198 5668 5678
intro 5679
= 0 8
imp 5681 83
spec 169 0 265
spec 168 8 5683
imp 105 83
= 11 96
imp 5686 83
all 5687
imp 5688 83
imp 5685 5689
spec 160 8 265
spec 5690 0 5691
mp 154 5692 265
mp 158 5684 5693
imp 200 105
spec 94 8 265
spec 5695 0 5696
refl 0
law 5698
subst 5681 0 8 265 5699
mp 88 5697 5700
mp 92 265 5701
intro 5702
mp 5682 5694 5703
intro 5704
gen 5705
gen 5706
mp 194 5680 5707
intro 5708
mp 179 265 265
intro 5710
intro 5711
mp 182 265 5712
intro 5713
dne 5714
mp 178 5715 265
intro 5716
intro 5717
gen 5718
gen 5719
gen 5720
mp 187 5709 5721
intro 5722
= 131 20
imp 5724 83
all 5725
imp 5726 83
spec 143 8 265
s 96
+ 5729 0
= 5730 20
imp 5731 83
all 5732
imp 5733 83
= 5730 8
imp 5735 83
all 5736
imp 5737 83
imp 92 5738
imp 5734 5739
s 111
+ 5741 0
= 5742 20
imp 5743 83
all 5744
imp 5745 83
= 5742 8
imp 5747 83
all 5748
imp 5749 83
imp 92 5750
imp 5746 5751
all 5752
spec 109 9 265
spec 5753 0 5754
spec 5740 8 5755
imp 200 83
imp 5757 5738
imp 105 5758
spec 169 8 265
spec 5759 0 5760
mp 92 5761 265
mp 162 5762 265
mp 166 5756 5763
mp 158 5764 265
mp 5727 5728 5765
intro 5766
dne 5767
intro 5768
intro 5769
gen 5770
gen 5771
mp 174 5723 5772
intro 5773
spec 152 0 265
mp 146 5775 265
= 5742 96
imp 5777 83
all 5778
imp 5779 83
spec 5778 0 265
+ 5741 8
= 5782 0
= 0 96
= 0 117
refl 119
law 5786
subst 5785 119 20 265 5787
refl 20
law 5789
subst 5784 20 119 5788 5790
= 5782 112
= 0 20
refl 8
law 5794
subst 5793 8 147 265 5795
+ 54 537
+ 96 147
+ 111 9
= 0 5799
= 5799 0
+ 96 209
+ 111 2676
= 5803 0
+ 54 97
+ 54 243
= 5806 209
refl 5805
law 5808
subst 5807 97 537 567 5809
+ 111 209
+ 54 112
= 5811 5812
spec 585 54 586
spec 5813 0 5814
subst 5804 5805 5797 5810 5815
= 5799 112
refl 5798
law 5818
subst 5817 147 209 5646 5819
subst 5801 5802 5797 5816 5820
subst 5800 5798 5797 5821 5819
+ 2908 0
+ 54 111
+ 5824 8
= 5825 0
+ 5824 0
= 5827 5812
+ 2676 0
+ 54 11
= 5829 5830
all 5831
spec 26 54 265
spec 5832 96 5833
spec 5828 0 5834
subst 5826 5805 5797 5810 5835
= 5782 16
= 5741 0
+ 96 54
spec 565 54 566
+ 111 54
= 0 5841
= 5841 0
s 2626
s 2497
= 5845 147
refl 5844
law 5847
subst 5846 2626 96 2628 5848
addS 96 1
law 5850
subst 5843 5844 5729 5849 5851
refl 5839
law 5853
subst 5842 5839 5729 5852 5854
subst 5838 5839 2908 5840 5855
refl 5730
law 5857
subst 5837 5729 2908 5856 5858
subst 5783 5823 5797 5836 5859
subst 5783 5797 5798 5822 5860
subst 5792 147 8 5796 5861
subst 5783 119 20 5791 5862
mp 5731 5781 5863
intro 5864
mp 5780 265 5865
intro 5866
gen 5867
mp 150 5776 5868
intro 5869
dne 5870
mp 5734 265 5871
intro 5872
= 96 97
subst 5681 0 1 265 5699
= 0 2626
refl 2114
law 5877
subst 5876 2114 20 2116 5878
subst 5874 1 0 5875 5879
subst 1992 28 8 265 5880
mp 40 265 5881
intro 5882
dne 5883
mp 5734 265 5884
intro 5885
mp 146 5873 5886
intro 5887
dne 5888
mp 5734 265 5889
intro 5890
gen 5891
mp 91 265 5892
intro 5893
dne 5894
intro 5895
intro 5896
gen 5897
gen 5898
mp 170 5774 5899
intro 5900
= 11 130
imp 5902 83
all 5903
imp 5904 83
imp 195 5905
all 5906
imp 160 5907
all 5908
imp 86 83
= 11 1
imp 5911 83
all 5912
imp 5913 83
imp 5910 5914
all 5915
ind 160
spec 86 0 265
mp 86 265 5918
intro 5919
dne 5920
intro 5921
gen 5922
mp 5916 5917 5923
= 28 5729
imp 5925 83
all 5926
imp 5927 83
= 11 5741
imp 5929 83
all 5930
imp 5931 83
spec 137 0 265
spec 136 20 5933
= 112 8
imp 5935 83
all 5936
imp 5937 83
imp 5938 83
= 11 111
imp 5940 83
all 5941
imp 5942 83
imp 5939 5943
spec 5944 0 265
= 5742 9
imp 5946 83
all 5947
imp 5948 83
imp 5938 5949
spec 137 20 265
spec 5950 0 5951
mp 105 5952 265
subst 5750 147 8 5796 5953
mp 5734 265 5954
intro 5955
mp 5685 5945 5956
mp 5689 5934 5957
subst 5932 147 8 5796 5958
mp 5928 265 5959
intro 5960
gen 5961
mp 150 5776 5962
intro 5963
dne 5964
mp 5905 265 5965
intro 5966
= 11 5729
imp 5968 83
all 5969
imp 5970 83
spec 86 9 265
subst 5971 1 0 5875 5972
mp 5905 265 5973
intro 5974
mp 146 5967 5975
intro 5976
dne 5977
intro 5978
gen 5979
intro 5980
gen 5981
mp 5909 5924 5982
mp 161 5901 5983
intro 5984
= 147 1
imp 5986 83
= 9 147
imp 5988 83
all 5989
imp 5990 83
imp 5987 5991
imp 152 5992
all 5993
imp 4536 83
= 1 147
imp 5996 83
all 5997
imp 5998 83
imp 5995 5999
ind 152
mp 4536 265 4542
intro 6002
dne 6003
intro 6004
mp 6000 6001 6005
= 147 147
spec 5989 0 265
refl 147
law 6009
mp 6007 6008 6010
intro 6011
intro 6012
intro 6013
gen 6014
mp 5994 6006 6015
mp 153 5985 6016
intro 6017
nz 0
law 6019
+ 8 147
= 6021 2564
+ 0 9
= 6023 2
= 9 1
imp 6024 6025
+ 0 130
= 6027 16
= 130 8
imp 6028 6029
all 6030
spec 49 147 265
spec 6031 1 6032
spec 6026 8 6033
+ 20 9
= 6035 0
+ 130 8
= 6037 0
= 0 2114
refl 2564
law 6040
subst 6039 2564 8 2566 6041
subst 6038 8 2564 6042 265
+ 54 16
= 0 6037
+ 2938 8
= 6046 0
= 4948 209
= 28 45
spec 18 8 265
spec 6049 0 6050
refl 5830
law 6052
subst 6048 11 16 6051 6053
+ 2938 0
+ 54 28
= 6055 6056
spec 5832 8 5833
spec 6057 0 6058
subst 6047 5830 6044 6054 6059
= 6037 16
spec 6049 54 6050
+ 20 54
= 0 6063
= 6063 0
s 2114
= 6066 147
refl 5635
law 6068
subst 6067 2564 8 2566 6069
addS 8 1
law 6071
subst 6065 5635 9 6070 6072
refl 5631
law 6074
subst 6064 5631 9 6073 6075
subst 1147 5631 2676 6062 6076
refl 10
law 6078
subst 6061 9 2676 6077 6079
subst 6038 5829 6044 6060 6080
subst 6045 10 6044 6081 6079
+ 8 209
+ 20 2676
= 6084 0
+ 20 209
= 6086 6056
+ 96 11
+ 8 97
= 6088 6089
all 6090
spec 37 8 265
spec 6091 54 6092
spec 6087 0 6093
subst 6085 5830 6044 6054 6094
= 6035 28
refl 6021
law 6097
subst 6096 147 209 5646 6098
subst 6036 6083 6044 6095 6099
subst 6036 6044 10 6082 6100
subst 6036 10 2564 6043 6101
mp 6022 6034 6102
mp 5986 6020 6103
mp 83 265 6104
intro 6105
gen 6106
mp 141 265 6107
intro 6108
dne 6109
intro 6110
gen 6111
mp 144 6018 6112
intro 6113
= 5730 130
imp 6115 83
all 6116
imp 6117 83
spec 6116 0 265
+ 5729 8
= 6120 147
= 0 119
refl 28
law 6123
subst 6122 28 8 265 6124
subst 5793 8 28 6125 5795
= 6120 0
+ 54 45
s 28
s 119
= 0 6130
= 6130 0
+ 45 54
+ 8 96
+ 6134 54
= 6135 0
+ 0 2938
= 6083 5830
spec 37 0 265
spec 36 54 6139
spec 6138 20 6140
+ 0 6063
+ 8 5839
= 6143 11
= 97 537
spec 18 20 265
spec 6145 54 6146
refl 6142
law 6148
subst 6144 6063 2938 6147 6149
+ 6134 0
= 6151 6089
spec 26 0 265
spec 25 20 6153
spec 6152 54 6154
subst 6136 6142 6137 6150 6155
subst 6136 6137 6128 6141 6156
s 45
= 0 6135
+ 45 1
s 6160
+ 6134 1
s 6162
= 6163 147
add0 45
law 6165
refl 6161
law 6167
subst 6164 6160 45 6166 6168
addS 45 1
law 6170
subst 6136 6161 6158 6169 6171
refl 6133
law 6173
subst 6159 6133 6158 6172 6174
= 6130 147
spec 6145 0 6146
refl 6129
law 6178
subst 6176 28 45 6177 6179
subst 6132 6158 6133 6175 6180
subst 6132 6133 6128 6157 6181
subst 6131 6129 6128 6182 6179
+ 2908 8
= 6184 0
+ 54 119
= 6186 209
refl 6056
law 6188
subst 6187 28 45 6177 6189
= 5823 5805
spec 5832 20 5833
spec 6191 0 6192
subst 6185 6056 6128 6190 6193
= 6120 16
= 5729 0
= 0 5839
= 5839 0
= 5844 147
refl 6066
law 6200
subst 6199 2114 20 2116 6201
addS 20 1
law 6203
subst 6198 6066 130 6202 6204
refl 6063
law 6206
subst 6197 6063 130 6205 6207
subst 6196 6063 2938 6147 6208
refl 131
law 6210
subst 6195 130 2938 6209 6211
subst 6127 6055 6128 6194 6212
subst 6127 6128 6129 6183 6213
subst 6121 28 8 6126 6214
mp 132 6119 6215
intro 6216
mp 6118 265 6217
intro 6218
gen 6219
mp 91 265 6220
intro 6221
dne 6222
intro 6223
gen 6224
gen 6225
mp 138 6114 6226
intro 6227
+ 220 96
+ 6229 0
= 6230 117
imp 6231 83
all 6232
imp 6233 83
+ 219 111
+ 6235 0
= 6236 6229
imp 6237 83
all 6238
imp 6239 83
+ 6229 11
= 6241 117
spec 6238 11 265
+ 6235 21
= 6244 537
= 0 220
+ 219 20
= 0 6247
refl 599
law 6249
subst 6248 599 111 265 6250
refl 111
law 6252
subst 6246 111 599 6251 6253
+ 6247 0
= 6244 6255
= 0 243
refl 97
law 6258
subst 6257 97 20 265 6259
subst 5784 20 97 6260 5790
= 6244 0
+ 96 220
+ 8 6263
+ 0 6264
+ 599 97
+ 6247 243
= 0 6267
= 6267 0
+ 8 220
+ 6270 537
+ 20 219
+ 6272 539
= 6273 0
+ 0 6263
+ 8 6275
spec 6091 0 6092
spec 35 6263 6277
+ 220 537
+ 8 6279
+ 219 539
+ 20 6281
= 6282 28
= 6281 0
+ 0 6229
+ 8 6235
= 6286 11
= 268 577
spec 18 220 265
spec 6288 96 6289
refl 6285
law 6291
subst 6287 6229 6263 6290 6292
all 554
spec 37 220 265
spec 6294 0 6295
spec 5556 96 6296
subst 6284 6285 6275 6293 6297
refl 6280
law 6299
subst 6283 6279 6275 6298 6300
+ 6272 0
+ 20 268
= 6302 6303
+ 119 0
= 6305 6088
all 6306
spec 26 8 265
spec 6307 220 6308
spec 6304 537 6309
subst 6274 6280 6276 6301 6310
subst 6274 6276 6265 6278 6311
+ 6270 97
+ 6272 243
= 6314 6302
refl 6313
law 6316
subst 6315 97 537 567 6317
+ 0 243
= 6267 6319
spec 6288 8 6289
refl 6266
law 6322
subst 6320 599 6270 6321 6323
subst 6269 6313 6271 6318 6324
subst 6269 6271 6265 6312 6325
subst 6268 6266 6265 6326 6323
+ 6263 16
+ 111 219
+ 6329 5650
= 6330 0
+ 0 6270
+ 96 6332
+ 8 6272
+ 111 6334
= 6335 0
+ 96 6270
+ 0 6337
+ 111 6272
+ 8 6339
= 6340 11
+ 111 28
+ 20 112
= 6342 6343
spec 585 8 586
spec 6344 220 6345
refl 6338
law 6347
subst 6341 6337 6264 6346 6348
spec 581 6270 587
subst 6336 6338 6265 6349 6350
+ 220 16
+ 96 6352
+ 219 5650
+ 111 6354
= 6355 112
= 6354 0
+ 0 599
+ 8 6247
= 6359 11
refl 6358
law 6361
subst 6360 599 6270 6321 6362
spec 5556 8 6296
subst 6357 6358 6332 6363 6364
refl 6353
law 6366
subst 6356 6352 6332 6365 6367
+ 6329 0
+ 111 268
= 6369 6370
spec 602 220 603
spec 6371 16 6372
subst 6331 6353 6333 6368 6373
subst 6331 6333 6265 6351 6374
+ 6263 11
+ 6329 21
= 6377 6369
refl 6376
law 6379
subst 6378 11 16 6051 6380
+ 0 21
= 6244 6382
refl 6241
law 6384
subst 6383 6229 6263 6290 6385
subst 6262 6376 6328 6381 6386
subst 6262 6328 6265 6375 6387
subst 6262 6265 6266 6327 6388
subst 6256 97 20 6261 6389
subst 6245 599 111 6254 6390
mp 6242 6243 6391
intro 6392
mp 6240 265 6393
intro 6394
gen 6395
mp 100 265 6396
intro 6397
dne 6398
mp 6234 265 6399
intro 6400
gen 6401
mp 115 265 6402
intro 6403
dne 6404
intro 6405
intro 6406
gen 6407
gen 6408
gen 6409
gen 6410
mp 129 6228 6411
intro 6412
= 112 20
imp 6414 83
all 6415
imp 6416 83
imp 246 83
all 6418
imp 6419 83
= 579 20
spec 6418 11 265
+ 220 21
= 6423 0
= 6423 16
= 0 111
refl 96
law 6427
subst 6426 96 243 5380 6428
+ 0 539
+ 243 0
+ 241 8
= 0 6432
= 6432 0
+ 539 0
+ 20 220
+ 6436 8
= 6437 0
+ 8 564
spec 35 111 6277
+ 20 599
= 6441 28
spec 5460 0 5461
refl 580
law 6444
subst 6442 112 564 6443 6445
+ 6436 0
+ 20 245
= 6447 6448
spec 6307 111 6308
spec 6449 0 6450
subst 6438 580 6439 6446 6451
subst 6438 6439 6430 6440 6452
= 6432 16
spec 5460 8 5461
refl 6431
law 6456
subst 6454 243 539 6455 6457
subst 6434 6435 6430 6453 6458
subst 6433 6431 6430 6459 6457
+ 111 16
+ 220 5650
= 6462 0
+ 8 241
= 6464 11
refl 6319
law 6466
subst 6465 243 539 6455 6467
spec 5557 0 5558
spec 584 8 6469
subst 6463 6319 6430 6468 6470
= 6423 245
refl 579
law 6473
subst 6472 11 16 6051 6474
subst 6424 6461 6430 6471 6475
subst 6424 6430 6431 6460 6476
subst 6425 243 96 6429 6477
subst 6424 97 20 6261 6478
mp 6421 6422 6479
intro 6480
mp 6420 265 6481
intro 6482
gen 6483
mp 100 265 6484
intro 6485
dne 6486
mp 6417 265 6487
intro 6488
gen 6489
mp 100 265 6490
intro 6491
dne 6492
intro 6493
intro 6494
gen 6495
gen 6496
gen 6497
mp 110 6413 6498
intro 6499
= 2564 0
spec 90 1 265
= 2114 0
subst 6503 8 0 265 2566
mp 6501 6502 6504
intro 6505
intro 6506
gen 6507
gen 6508
mp 95 6500 6509
intro 6510
spec 84 0 265
mp 6 6512 5614
intro 6513
gen 6514
mp 87 6511 6515
intro 6516
* 201 8
= 6518 0
* 0 21
* 8 201
= 6521 0
* 0 20
+ 6523 64
* 8 96
* 8 20
+ 6525 6526
= 6527 0
+ 70 64
+ 5419 6526
= 6530 5421
spec 66 0 265
spec 65 8 6532
refl 6529
law 6534
subst 6531 64 59 6533 6535
+ 0 6526
= 6527 6537
spec 65 20 6532
refl 6524
law 6540
subst 6538 6523 70 6539 6541
subst 6528 6529 77 6536 6542
* 8 97
+ 6525 59
= 6544 6545
spec 74 0 265
spec 73 20 6547
spec 6546 8 6548
subst 6522 6524 77 6543 6549
* 201 0
* 0 201
= 6551 6552
spec 66 21 265
spec 6553 0 6554
subst 6519 6520 77 6550 6555
gen 6556
gen 6557
gen 6558
mp 81 6517 6559
intro 6560
* 20 6021
* 20 147
+ 69 6563
= 6562 6564
imp 72 6565
all 6566
* 8 2
* 8 1
+ 59 6569
= 6568 6570
ind 72
* 20 2564
= 6573 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6577 6578
* 20 1
= 0 6580
mul0 8
law 6582
refl 6569
law 6584
subst 6581 6569 1 6583 6585
refl 6576
law 6587
subst 6579 1 6569 6586 6588
= 0 6577
add0 59
law 6591
subst 6590 6576 59 6592 6588
subst 6575 6576 6570 6589 6593
= 6573 70
refl 6568
law 6596
subst 6595 2 0 3019 6597
subst 6574 59 6570 6594 6598
mp 6571 6572 6599
* 96 6035
= 6601 0
* 20 12
* 96 4823
= 6604 0
+ 68 20
* 96 21
+ 6607 96
= 6608 0
+ 71 20
* 96 20
+ 6611 5419
+ 6612 96
= 6613 0
+ 70 20
+ 69 6615
+ 5419 96
+ 6611 6617
+ 6611 0
= 6618 6619
* 96 9
= 0 6621
mulS 20 0
law 6623
refl 6563
law 6625
subst 6622 6563 6615 6624 6626
refl 6616
law 6628
subst 6620 6615 6563 6627 6629
+ 6612 0
+ 6611 5421
= 6631 6632
* 111 96
+ 6634 8
+ 6635 0
+ 6634 11
= 6636 6637
all 6638
spec 26 69 265
spec 6639 70 6640
spec 6633 20 6641
subst 6614 6616 6564 6630 6642
= 6608 537
refl 6606
law 6645
subst 6644 68 71 265 6646
subst 6609 6610 6564 6643 6647
mulS 20 11
law 6649
subst 6605 6606 6564 6648 6650
* 96 0
= 6601 6652
addS 8 0
law 6654
refl 6562
law 6656
subst 6653 6021 12 6655 6657
subst 6602 6603 6564 6651 6658
intro 6659
gen 6660
mp 6567 6600 6661
gen 6662
gen 6663
mp 75 6561 6664
intro 6665
* 8 147
* 147 8
= 6667 6668
imp 65 6669
all 6670
* 0 1
= 6672 51
ind 65
= 6569 0
= 0 756
refl 51
law 6677
subst 6676 51 1 2093 6678
mul0 0
law 6680
subst 6675 1 51 6679 6681
mp 6673 6674 6682
* 20 9
= 6684 0
+ 59 8
+ 69 20
= 6687 0
+ 64 8
* 9 20
= 0 6690
spec 62 0 265
spec 61 8 6692
refl 6668
law 6694
subst 6691 6668 6689 6693 6695
= 6687 45
refl 6686
law 6698
subst 6697 59 64 265 6699
subst 6688 6689 6668 6696 6700
mulS 8 0
law 6702
subst 6685 6686 6668 6701 6703
intro 6704
gen 6705
mp 6671 6683 6706
gen 6707
mp 67 6666 6708
intro 6709
* 9 147
+ 6667 147
= 6711 6712
imp 61 6713
all 6714
* 147 1
+ 6672 1
= 6716 6717
ind 61
* 9 1
= 6720 0
+ 6569 1
= 0 6722
add0 6672
law 6724
refl 6717
law 6726
subst 6723 6717 6672 6725 6727
= 0 6569
refl 6672
law 6730
subst 6729 6672 1 6681 6731
subst 3318 6672 6717 6728 6732
mul0 147
law 6734
subst 6721 1 6717 6733 6735
mp 6718 6719 6736
* 130 9
= 6738 0
+ 58 9
* 130 8
+ 6741 130
= 6742 0
+ 60 9
+ 69 8
+ 6745 130
= 6746 0
+ 60 8
s 6748
+ 6745 20
s 6750
= 6751 0
+ 6686 0
s 6753
+ 6687 8
s 6755
= 6756 0
+ 6686 147
+ 6687 9
= 6759 6023
= 0 6684
refl 6667
law 6762
subst 6761 6667 6686 6703 6763
refl 6758
law 6765
subst 6760 6686 6667 6764 6766
= 0 6759
addS 6686 0
law 6769
subst 6768 6758 6754 6770 6766
subst 6757 6758 6712 6767 6771
= 6751 147
+ 6745 0
+ 6578 8
= 6774 6775
+ 6611 8
+ 6777 0
+ 6619 8
= 6778 6779
all 6780
spec 32 59 265
spec 6781 0 6782
spec 6776 8 6783
refl 6749
law 6785
subst 6773 6748 6753 6784 6786
subst 6752 6754 6712 6772 6787
addS 60 8
law 6789
subst 6747 6749 6712 6788 6790
= 6742 6027
refl 6740
law 6793
subst 6792 58 60 265 6794
subst 6743 6744 6712 6791 6795
mulS 9 0
law 6797
subst 6739 6740 6712 6796 6798
intro 6799
gen 6800
mp 6715 6737 6801
gen 6802
mp 63 6710 6803
intro 6804
* 54 147
= 6806 147
imp 56 6807
all 6808
* 54 1
= 6810 1
ind 56
mul0 54
law 6813
mp 6811 6812 6814
* 54 9
= 6816 0
+ 737 54
= 6818 0
s 1099
+ 737 1
s 6821
= 6822 0
s 55
s 737
= 6825 147
refl 6824
law 6827
subst 6826 55 0 265 6828
= 6822 147
add0 55
law 6831
refl 6820
law 6833
subst 6830 1099 55 6832 6834
subst 6823 6824 147 6829 6835
addS 55 1
law 6837
subst 6819 6820 147 6836 6838
mulS 54 0
law 6840
subst 6817 1102 147 6839 6841
intro 6842
gen 6843
mp 6809 6815 6844
mp 57 6805 6845
intro 6846
* 1 147
= 6848 1
imp 52 6849
all 6850
* 1 1
= 6852 1
ind 52
mul0 1
law 6855
mp 6853 6854 6856
* 1 9
= 6858 0
+ 756 1
= 6860 0
add0 51
law 6862
subst 6861 51 1 265 6863
mulS 1 0
law 6865
subst 6859 1428 1 6864 6866
intro 6867
gen 6868
mp 6851 6857 6869
mp 53 6847 6870
intro 6871
= 97 28
= 96 20
imp 6873 6874
= 112 11
imp 6876 4486
all 6877
spec 43 20 265
spec 6878 8 6879
spec 6875 0 6880
= 119 0
= 6134 0
spec 17 8 5629
subst 6883 16 11 6884 265
subst 6882 45 11 6885 6177
mp 39 6881 6886
intro 6887
gen 6888
gen 6889
gen 6890
mp 50 6872 6891
intro 6892
+ 20 147
= 6894 6021
imp 6895 40
imp 41 6896
all 6897
= 2564 2
imp 6899 88
ind 41
subst 6503 2 0 3019 265
subst 200 2564 0 6902 6042
intro 6903
mp 6900 6901 6904
= 6129 12
inj 28 11
law 6907
+ 96 9
= 6909 0
subst 6910 6021 12 6655 265
= 0 6909
addS 20 0
law 6913
refl 6894
law 6915
subst 6912 6894 6129 6914 6916
subst 6132 6894 12 6911 6917
mp 6906 6908 6918
mp 39 265 6919
intro 6920
intro 6921
gen 6922
mp 6898 6905 6923
gen 6924
gen 6925
mp 44 6893 6926
intro 6927
+ 96 21
= 6929 0
+ 201 8
= 6931 0
+ 5650 0
+ 5651 0
+ 20 97
= 6934 6935
spec 6307 20 6308
spec 6936 0 6937
= 6931 16
spec 6145 8 6146
refl 22
law 6941
subst 6939 21 5650 6940 6942
subst 6932 6933 34 6938 6943
= 0 6931
+ 96 28
= 636 6946
= 6431 579
all 6948
spec 26 20 265
spec 6949 8 6950
spec 6947 0 6951
subst 6945 22 23 6952 6942
subst 6930 22 34 6944 6953
gen 6954
gen 6955
gen 6956
mp 38 6928 6957
intro 6958
+ 20 16
+ 119 20
= 0 6961
spec 6949 0 6950
spec 6306 8 6963
refl 29
law 6965
subst 6962 29 6960 6964 6966
= 6929 97
refl 23
law 6969
subst 6968 11 16 6051 6970
subst 6930 6960 29 6967 6971
subst 6932 23 29 6972 6952
gen 6973
gen 6974
gen 6975
mp 33 6959 6976
intro 6977
+ 21 147
+ 20 6021
= 6979 6980
imp 24 6981
all 6982
+ 11 1
+ 8 2
= 6984 6985
ind 24
+ 21 1
= 6988 0
= 21 28
= 0 2564
refl 2
law 6992
subst 6991 2 0 3019 6993
refl 11
law 6995
subst 6990 0 2 6994 6996
add0 11
law 6998
subst 6989 11 6985 6997 6999
mp 6986 6987 7000
+ 201 9
= 7002 0
s 22
s 6931
= 7005 0
s 23
s 6929
= 7008 0
+ 20 12
+ 96 4823
= 7011 97
= 0 6035
subst 7013 6021 12 6655 6098
refl 7010
law 7015
subst 7012 12 6021 7014 7016
= 0 7011
addS 20 11
law 7019
subst 7018 7010 7007 7020 7016
subst 7009 7010 6980 7017 7021
= 7005 147
refl 7004
law 7024
subst 7023 22 23 265 7025
subst 7006 7007 6980 7022 7026
addS 21 0
law 7028
subst 7003 7004 6980 7027 7029
intro 7030
gen 7031
mp 6983 7001 7032
gen 7033
gen 7034
mp 27 6978 7035
intro 7036
+ 147 8
= 6021 7038
imp 17 7039
all 7040
= 2 5
ind 17
= 0 2558
refl 5
law 7045
subst 7044 5 0 5614 7046
subst 6501 0 5 7047 3019
mp 7042 7043 7048
= 4823 0
s 16
+ 9 20
= 0 7052
spec 14 0 265
spec 13 8 7054
refl 7038
law 7056
subst 7053 7038 7051 7055 7057
= 4823 147
refl 12
law 7060
subst 7059 11 16 265 7061
subst 7050 7051 7038 7058 7062
subst 6036 12 7038 7063 6655
intro 7064
gen 7065
mp 7041 7049 7066
gen 7067
mp 19 7037 7068
intro 7069
+ 9 147
s 6021
= 7071 7072
imp 13 7073
all 7074
+ 147 1
= 7076 5634
ind 13
+ 9 1
= 7079 0
subst 5988 0 2 6994 6010
add0 147
law 7082
subst 7080 147 5634 7081 7083
mp 7077 7078 7084
+ 130 9
= 7086 0
s 10
s 6037
= 7089 0
s 12
s 4823
= 7092 147
refl 7091
law 7094
subst 7093 12 6021 7014 7095
= 7089 147
refl 7088
law 7098
subst 7097 10 12 265 7099
subst 7090 7091 7072 7096 7100
addS 9 0
law 7102
subst 7087 7088 7072 7101 7103
intro 7104
gen 7105
mp 7075 7085 7106
gen 7107
mp 15 7070 7108
intro 7109
+ 1 147
= 7111 147
imp 6 7112
all 7113
ind 6
mp 1181 7115 2122
+ 1 9
= 7117 0
s 5
s 2558
= 7120 147
refl 7119
law 7122
subst 7121 5 0 265 7123
addS 1 0
law 7125
subst 7118 7119 147 7124 7126
intro 7127
gen 7128
mp 7114 7116 7129
mp 7 7110 7130
intro 7131
gen 3019
mp 4 7132 7133"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((n1 + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → ((n0 + n5) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((((n3 + n4) = n5) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n4) → False)) → False) → ((n1 + n6) = (n0 + (n3 + n6))))) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = 0))) → ((((∃ n6 : Nat, ((n1 + n6) = n2)) → ((n1 + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n1)) → (n4 = 0))) → ((((∃ n6 : Nat, ((n0 + n6) = n2)) → ((n0 + n5) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n0)) → (n5 = 0))) → ((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n1 + n6) = n2)) → (((n3 + n4) = n5) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n4)) → ((n1 + n6) = (n0 + (n3 + n6))))))))))))))))) :=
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
