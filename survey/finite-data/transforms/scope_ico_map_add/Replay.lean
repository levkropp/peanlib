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
  peanis_table% "v n5
v n0
+ 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 3 9
v n3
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
+ 0 11
+ 25 1
+ 3 11
= 26 27
imp 28 5
all 29
imp 30 5
v n2
+ 3 32
+ 33 1
+ 11 32
= 34 35
imp 31 36
+ 27 1
= 38 25
imp 39 5
all 40
imp 41 5
= 1 19
imp 42 43
imp 44 5
imp 37 45
imp 46 5
= 9 1
s 9
+ 49 1
= 50 11
imp 51 5
all 52
imp 53 5
+ 11 2
= 55 26
imp 54 56
all 57
imp 58 5
imp 48 59
imp 60 5
imp 47 61
imp 24 62
all 63
all 64
all 65
all 66
all 67"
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
= 11 9
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 20
+ 135 0
= 136 9
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 10 8
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 0 1
imp 150 83
s 0
= 8 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 11 20
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 8
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
imp 163 93
imp 97 176
all 177
all 178
= 10 20
imp 180 83
all 181
imp 182 83
imp 159 183
all 184
all 185
= 28 101
imp 187 83
all 188
imp 189 83
imp 190 160
imp 106 150
imp 192 83
imp 191 193
imp 194 83
imp 195 191
all 196
all 197
all 198
imp 171 83
imp 200 163
all 201
all 202
= 101 8
= 20 0
+ 101 20
= 206 11
imp 205 207
imp 204 208
all 209
all 210
all 211
all 212
+ 54 0
= 152 214
all 215
* 1 20
+ 217 0
= 8 218
imp 93 219
all 220
all 221
all 222
v n6
v n5
+ 224 225
= 226 20
+ 116 101
= 228 8
* 224 0
+ 230 116
* 225 0
+ 232 101
+ 231 233
+ 70 8
= 234 235
imp 229 236
imp 227 237
all 238
all 239
all 240
all 241
all 242
all 243
all 244
+ 124 0
= 246 21
imp 247 83
all 248
imp 249 83
imp 106 250
all 251
all 252
all 253
= 122 101
+ 117 8
= 256 102
imp 257 40
imp 255 258
all 259
all 260
all 261
all 262
all 263
imp 195 192
all 265
all 266
all 267
= 10 101
imp 269 83
all 270
imp 271 83
+ 225 0
+ 101 273
+ 225 101
+ 275 0
= 274 276
imp 272 277
all 278
hyp
= 117 225
imp 281 83
all 282
imp 283 83
imp 284 83
= 273 116
imp 286 83
all 287
imp 288 83
+ 116 8
= 290 101
= 123 206
+ 225 20
= 293 116
+ 273 8
= 295 117
imp 296 40
imp 294 297
+ 224 101
= 299 225
+ 224 0
+ 301 8
= 302 273
imp 303 204
imp 300 304
all 305
v n7
+ 307 20
= 308 224
+ 307 0
+ 310 8
= 311 301
imp 312 40
imp 309 313
all 314
all 315
v n8
+ 317 20
= 318 101
+ 317 0
+ 320 8
= 321 102
imp 322 40
imp 319 323
all 324
all 325
all 326
spec 263 116 280
spec 327 101 328
spec 316 8 329
spec 306 0 330
spec 298 20 331
mp 291 332 280
mp 292 333 280
intro 334
= 276 228
imp 336 83
all 337
imp 338 83
imp 339 292
+ 228 0
= 341 275
imp 342 83
all 343
imp 344 83
imp 345 150
imp 346 83
imp 340 347
imp 348 83
+ 224 116
+ 350 0
+ 225 116
= 351 352
imp 353 83
all 354
imp 355 83
imp 356 336
+ 352 0
= 358 350
imp 359 83
all 360
imp 361 83
imp 362 150
imp 363 83
imp 357 364
imp 365 83
imp 366 357
= 28 226
imp 368 83
all 369
imp 370 83
= 11 352
imp 371 372
+ 226 0
= 374 20
imp 375 83
all 376
imp 377 83
imp 378 150
imp 379 83
imp 373 380
imp 381 83
imp 382 373
all 383
spec 198 206 280
spec 384 122 385
spec 367 0 386
mp 349 387 280
= 301 225
imp 389 83
all 390
imp 391 83
+ 224 8
+ 393 0
+ 225 8
= 394 395
imp 396 83
all 397
imp 398 83
imp 392 399
= 310 20
imp 401 83
all 402
imp 403 83
+ 307 8
+ 405 0
= 406 21
imp 407 83
all 408
imp 409 83
imp 404 410
all 411
spec 253 116 280
spec 412 101 413
spec 400 20 414
mp 289 415 280
mp 339 388 416
mp 292 335 417
intro 418
imp 289 291
= 8 1
imp 284 421
imp 422 83
imp 420 423
imp 424 83
imp 392 286
= 273 224
imp 427 83
all 428
imp 429 83
imp 430 150
imp 431 83
imp 426 432
imp 433 83
imp 434 426
= 28 224
imp 436 83
all 437
imp 438 83
= 11 225
imp 439 440
= 301 20
imp 442 83
all 443
imp 444 83
imp 445 150
imp 446 83
imp 441 447
imp 448 83
imp 449 441
all 450
spec 198 101 280
spec 451 116 452
spec 435 8 453
mp 425 454 280
mp 289 455 280
mp 291 419 456
intro 457
s 225
+ 459 0
= 460 116
imp 461 83
all 462
imp 463 83
= 273 459
imp 465 83
all 466
imp 467 83
s 224
= 301 469
imp 470 83
all 471
imp 472 83
+ 469 0
= 474 8
imp 475 83
all 476
imp 477 83
= 301 8
imp 479 83
all 480
imp 481 83
imp 478 482
imp 473 483
= 310 8
imp 485 83
all 486
imp 487 83
imp 97 488
imp 404 489
all 490
s 116
spec 114 116 280
spec 491 492 493
spec 484 101 494
spec 91 116 280
mp 468 495 496
= 273 8
imp 498 83
all 499
imp 500 83
imp 501 83
= 10 225
imp 503 83
all 504
imp 505 83
imp 502 506
spec 185 101 280
spec 507 116 508
mp 285 509 280
mp 464 497 510
mp 289 458 511
mp 93 280 512
intro 513
= 0 8
imp 366 363
imp 382 379
all 517
spec 267 206 280
spec 518 122 519
spec 516 0 520
mp 349 521 280
+ 395 0
= 523 393
imp 524 83
all 525
imp 526 83
imp 430 527
= 394 21
imp 529 83
all 530
imp 531 83
imp 445 532
all 533
spec 253 101 280
spec 534 116 535
spec 528 20 536
mp 284 537 280
mp 345 522 538
refl 0
law 540
subst 515 0 1 539 541
imp 434 431
imp 449 446
all 544
spec 267 101 280
spec 545 116 546
spec 543 8 547
mp 425 548 280
mp 284 549 280
subst 205 1 0 542 550
mp 93 280 551
intro 552
mp 285 514 553
intro 554
dne 555
mp 93 280 556
+ 116 393
= 558 0
+ 101 225
+ 0 560
+ 350 8
= 0 562
= 562 0
+ 560 0
+ 116 224
+ 566 8
= 567 0
+ 0 225
+ 101 569
+ 116 11
+ 8 117
= 571 572
+ 225 11
+ 8 273
= 574 575
all 576
spec 37 101 280
spec 577 0 578
spec 573 225 579
= 558 117
+ 0 224
= 301 582
spec 18 225 280
spec 583 0 584
refl 274
law 586
subst 581 273 569 585 587
+ 566 0
+ 116 301
= 589 590
= 523 574
all 592
spec 26 101 280
spec 593 225 594
spec 591 0 595
subst 568 274 570 588 596
subst 568 570 561 580 597
= 562 16
spec 583 101 584
refl 276
law 601
subst 599 275 560 600 602
subst 564 565 561 598 603
subst 563 276 561 604 602
subst 559 570 561 580 588
subst 559 561 276 605 606
intro 607
gen 608
mp 279 557 609
intro 610
intro 611
intro 612
gen 613
gen 614
gen 615
gen 616
gen 617
intro 618
mp 192 280 280
intro 620
intro 621
mp 194 280 622
intro 623
dne 624
mp 106 625 280
intro 626
intro 627
gen 628
gen 629
gen 630
mp 268 619 631
intro 632
= 117 8
imp 634 83
all 635
imp 636 83
= 11 116
imp 638 83
all 639
imp 640 83
= 101 0
imp 641 642
imp 637 643
spec 178 20 280
spec 644 8 645
= 136 101
imp 647 83
all 648
imp 649 83
imp 650 83
s 101
+ 652 0
= 653 8
imp 654 83
all 655
imp 656 83
imp 657 83
= 11 101
imp 659 83
all 660
imp 661 83
imp 658 662
spec 202 8 280
spec 663 20 664
+ 395 20
+ 116 666
+ 667 101
s 668
+ 669 0
= 670 668
imp 671 83
all 672
imp 673 83
+ 101 256
+ 675 20
spec 148 676 280
+ 275 290
+ 678 135
+ 679 0
= 680 668
imp 681 83
all 682
imp 683 83
= 670 679
imp 685 83
all 686
imp 687 83
+ 224 20
+ 689 101
+ 225 690
+ 691 116
s 692
+ 693 0
+ 350 293
+ 695 652
= 694 696
imp 697 83
all 698
imp 699 83
+ 696 0
= 701 8
imp 702 83
all 703
imp 704 83
= 694 8
imp 706 83
all 707
imp 708 83
imp 705 709
imp 700 710
+ 307 101
+ 712 116
+ 224 713
+ 714 225
s 715
+ 716 0
= 717 20
imp 718 83
all 719
imp 720 83
= 717 8
imp 722 83
all 723
imp 724 83
imp 97 725
imp 721 726
all 727
+ 122 102
+ 729 9
s 676
spec 114 731 280
spec 728 730 732
spec 711 676 733
+ 731 1
= 735 730
spec 686 1 280
+ 669 1
= 738 0
* 54 8
* 54 20
* 54 101
* 54 116
+ 743 54
+ 742 744
+ 741 745
+ 740 746
+ 55 747
= 0 679
= 679 0
* 1 8
+ 743 1
+ 742 752
+ 741 753
+ 751 754
+ 55 755
* 1 101
* 1 116
+ 758 54
+ 757 759
+ 217 760
+ 740 761
+ 51 762
+ 756 763
+ 755 762
= 765 747
+ 54 1
= 767 54
* 54 225
+ 769 1
+ 743 770
+ 742 771
+ 217 772
* 1 225
+ 774 54
+ 758 775
+ 757 776
+ 741 777
+ 773 778
+ 769 54
+ 743 780
+ 742 781
+ 741 782
= 779 783
+ 55 773
+ 51 778
+ 785 786
+ 55 783
= 787 788
imp 784 789
imp 768 790
* 54 224
+ 792 1
+ 769 793
+ 743 794
+ 757 795
* 1 224
+ 797 54
+ 774 798
+ 758 799
+ 742 800
+ 796 801
= 802 8
+ 55 796
+ 51 801
+ 804 805
+ 55 8
= 806 807
imp 803 808
imp 768 809
all 810
= 767 20
* 54 307
+ 813 1
+ 792 814
+ 769 815
+ 758 816
* 1 307
+ 818 54
+ 797 819
+ 774 820
+ 743 821
+ 817 822
= 823 8
+ 55 817
+ 51 822
+ 825 826
= 827 235
imp 824 828
imp 812 829
all 830
all 831
* 54 317
+ 833 1
+ 813 834
+ 792 835
+ 774 836
+ 837 101
= 838 8
+ 55 837
+ 51 101
+ 840 841
= 842 235
imp 839 843
imp 812 844
all 845
all 846
all 847
+ 55 116
+ 849 841
= 850 235
imp 229 851
imp 812 852
all 853
all 854
all 855
all 856
+ 54 225
= 858 20
+ 849 233
= 860 235
imp 229 861
imp 859 862
all 863
all 864
all 865
all 866
all 867
spec 244 54 280
spec 868 1 869
spec 857 755 870
spec 848 762 871
spec 832 54 872
spec 811 747 873
spec 791 0 874
spec 3 54 280
mp 768 875 876
+ 754 761
= 878 746
+ 1 54
= 880 54
+ 772 777
= 882 782
+ 51 772
+ 55 777
+ 884 885
+ 55 782
= 886 887
imp 883 888
imp 881 889
+ 795 800
= 891 8
+ 51 795
+ 55 800
+ 893 894
= 895 807
imp 892 896
imp 881 897
all 898
= 880 20
+ 816 821
= 901 8
+ 51 816
+ 55 821
+ 903 904
= 905 235
imp 902 906
imp 900 907
all 908
all 909
+ 836 101
= 911 8
+ 51 836
+ 55 101
+ 913 914
= 915 235
imp 912 916
imp 900 917
all 918
all 919
all 920
+ 51 116
+ 922 914
= 923 235
imp 229 924
imp 900 925
all 926
all 927
all 928
all 929
+ 1 225
= 931 20
+ 922 233
= 933 235
imp 229 934
imp 932 935
all 936
all 937
all 938
all 939
all 940
spec 244 1 280
spec 941 54 942
spec 930 754 943
spec 921 761 944
spec 910 54 945
spec 899 746 946
spec 890 8 947
spec 6 54 280
mp 881 948 949
+ 753 760
= 951 745
+ 771 776
= 953 781
+ 55 771
+ 51 776
+ 955 956
+ 55 781
= 957 958
imp 954 959
imp 768 960
+ 794 799
= 962 8
+ 55 794
+ 51 799
+ 964 965
= 966 807
imp 963 967
imp 768 968
all 969
+ 815 820
= 971 8
+ 55 815
+ 51 820
+ 973 974
= 975 235
imp 972 976
imp 812 977
all 978
all 979
+ 835 101
= 981 8
+ 55 835
+ 983 841
= 984 235
imp 982 985
imp 812 986
all 987
all 988
all 989
spec 857 753 870
spec 990 760 991
spec 980 54 992
spec 970 745 993
spec 961 20 994
mp 768 995 876
+ 752 759
= 997 744
+ 770 775
= 999 780
+ 55 770
+ 51 775
+ 1001 1002
+ 55 780
= 1003 1004
imp 1000 1005
imp 768 1006
+ 793 798
= 1008 8
+ 55 793
+ 51 798
+ 1010 1011
= 1012 807
imp 1009 1013
imp 768 1014
all 1015
+ 814 819
= 1017 8
+ 55 814
+ 51 819
+ 1019 1020
= 1021 235
imp 1018 1022
imp 812 1023
all 1024
all 1025
+ 834 101
= 1027 8
+ 55 834
+ 1029 841
= 1030 235
imp 1028 1031
imp 812 1032
all 1033
all 1034
all 1035
spec 857 752 870
spec 1036 759 1037
spec 1026 54 1038
spec 1016 744 1039
spec 1007 101 1040
mp 768 1041 876
+ 55 1
+ 51 54
+ 1043 1044
+ 55 54
= 1045 1046
imp 881 1047
imp 768 1048
= 880 8
= 1045 807
imp 1050 1051
imp 768 1052
all 1053
= 1045 235
imp 1050 1055
imp 812 1056
all 1057
all 1058
+ 1 101
= 1060 8
+ 1043 841
= 1062 235
imp 1061 1063
imp 812 1064
all 1065
all 1066
all 1067
spec 857 1 870
spec 1068 54 1069
spec 1059 54 1070
spec 1054 54 1071
spec 1049 116 1072
mp 768 1073 876
mp 881 1074 949
mp 998 1042 1075
mp 952 996 1076
mp 879 950 1077
mp 766 877 1078
= 9 763
= 729 756
+ 740 773
= 678 1082
= 135 0
+ 1082 0
= 679 1085
imp 1084 1086
imp 1083 1087
= 695 8
= 652 0
= 696 11
imp 1090 1091
imp 1089 1092
all 1093
+ 307 225
+ 1095 299
= 1096 8
+ 1096 20
= 1098 11
imp 205 1099
imp 1097 1100
all 1101
all 1102
spec 212 729 280
spec 1103 9 1104
spec 1094 756 1105
spec 1088 763 1106
= 678 0
+ 757 752
+ 741 1109
+ 751 1110
+ 51 1111
+ 758 1
+ 742 1113
+ 217 1114
+ 751 1115
+ 55 1116
+ 1112 1117
+ 1111 1116
= 1119 755
+ 758 770
+ 742 1121
+ 217 1122
+ 774 1
+ 743 1124
+ 757 1125
+ 217 1126
+ 1123 1127
= 1128 773
+ 51 1123
+ 55 1127
+ 1130 1131
= 1132 785
imp 1129 1133
imp 881 1134
+ 774 793
+ 743 1136
+ 757 1137
+ 797 1
+ 769 1139
+ 758 1140
+ 757 1141
+ 1138 1142
= 1143 8
+ 51 1138
+ 55 1142
+ 1145 1146
= 1147 807
imp 1144 1148
imp 881 1149
all 1150
+ 797 814
+ 769 1152
+ 758 1153
+ 818 1
+ 792 1155
+ 774 1156
+ 758 1157
+ 1154 1158
= 1159 8
+ 51 1154
+ 55 1158
+ 1161 1162
= 1163 235
imp 1160 1164
imp 900 1165
all 1166
all 1167
+ 818 834
+ 792 1169
+ 774 1170
+ 1171 101
= 1172 8
+ 51 1171
+ 1174 914
= 1175 235
imp 1173 1176
imp 900 1177
all 1178
all 1179
all 1180
spec 930 1111 943
spec 1181 1116 1182
spec 1168 54 1183
spec 1151 755 1184
spec 1135 0 1185
mp 881 1186 949
+ 1110 1115
= 1188 754
+ 1 1
= 1190 1
+ 1122 1126
= 1192 772
+ 51 1122
+ 51 1126
+ 1194 1195
= 1196 884
imp 1193 1197
imp 1191 1198
+ 1137 1141
= 1200 8
+ 51 1137
+ 51 1141
+ 1202 1203
+ 51 8
= 1204 1205
imp 1201 1206
imp 1191 1207
all 1208
= 1190 20
+ 1153 1157
= 1211 8
+ 51 1153
+ 51 1157
+ 1213 1214
= 1215 235
imp 1212 1216
imp 1210 1217
all 1218
all 1219
+ 1170 101
= 1221 8
+ 51 1170
+ 1223 841
= 1224 235
imp 1222 1225
imp 1210 1226
all 1227
all 1228
all 1229
+ 922 841
= 1231 235
imp 229 1232
imp 1210 1233
all 1234
all 1235
all 1236
all 1237
spec 941 1 942
spec 1238 1110 1239
spec 1230 1115 1240
spec 1220 1 1241
spec 1209 754 1242
spec 1199 8 1243
spec 3 1 280
mp 1191 1244 1245
+ 1109 1114
= 1247 753
+ 1121 1125
= 1249 771
+ 55 1121
+ 51 1125
+ 1251 1252
= 1253 955
imp 1250 1254
imp 768 1255
+ 1136 1140
= 1257 8
+ 55 1136
+ 51 1140
+ 1259 1260
= 1261 807
imp 1258 1262
imp 768 1263
all 1264
+ 1152 1156
= 1266 8
+ 55 1152
+ 51 1156
+ 1268 1269
= 1270 235
imp 1267 1271
imp 812 1272
all 1273
all 1274
+ 1169 101
= 1276 8
+ 55 1169
+ 1278 841
= 1279 235
imp 1277 1280
imp 812 1281
all 1282
all 1283
all 1284
spec 857 1109 870
spec 1285 1114 1286
spec 1275 54 1287
spec 1265 753 1288
spec 1256 20 1289
mp 768 1290 876
+ 752 1113
= 1292 752
+ 770 1124
= 1294 770
+ 51 770
+ 55 1124
+ 1296 1297
= 1298 1001
imp 1295 1299
imp 881 1300
+ 793 1139
= 1302 8
+ 51 793
+ 55 1139
+ 1304 1305
= 1306 807
imp 1303 1307
imp 881 1308
all 1309
+ 814 1155
= 1311 8
+ 51 814
+ 55 1155
+ 1313 1314
= 1315 235
imp 1312 1316
imp 900 1317
all 1318
all 1319
+ 51 834
+ 1321 914
= 1322 235
imp 1028 1323
imp 900 1324
all 1325
all 1326
all 1327
spec 930 752 943
spec 1328 1113 1329
spec 1320 54 1330
spec 1310 752 1331
spec 1301 101 1332
mp 881 1333 949
+ 51 1
+ 1043 1335
= 1336 1043
imp 1191 1337
imp 768 1338
= 1190 8
= 1336 807
imp 1340 1341
imp 768 1342
all 1343
= 1336 235
imp 1340 1345
imp 812 1346
all 1347
all 1348
spec 1068 1 1069
spec 1349 54 1350
spec 1344 1 1351
spec 1339 116 1352
mp 768 1353 876
mp 1191 1354 1245
mp 1293 1334 1355
mp 1248 1291 1356
mp 1189 1246 1357
mp 1120 1187 1358
= 102 1117
= 122 1112
+ 751 1123
= 275 1362
= 290 0
+ 1362 0
= 678 1365
imp 1364 1366
imp 1363 1367
= 350 8
= 293 0
= 695 11
imp 1370 1371
imp 1369 1372
all 1373
= 1095 8
+ 1095 20
= 1376 11
imp 205 1377
imp 1375 1378
all 1379
all 1380
spec 212 122 280
spec 1381 102 1382
spec 1374 1112 1383
spec 1368 1117 1384
= 275 0
+ 217 1109
+ 751 1387
+ 51 1388
+ 757 1113
+ 741 1390
+ 751 1391
+ 51 1392
+ 1389 1393
+ 1388 1392
= 1395 1111
+ 757 1121
+ 217 1397
+ 758 1124
+ 742 1399
+ 217 1400
+ 1398 1401
= 1402 1123
+ 51 1398
+ 51 1401
+ 1404 1405
= 1406 1130
imp 1403 1407
imp 1191 1408
+ 758 1136
+ 757 1410
+ 774 1139
+ 743 1412
+ 757 1413
+ 1411 1414
= 1415 8
+ 51 1411
+ 51 1414
+ 1417 1418
= 1419 1205
imp 1416 1420
imp 1191 1421
all 1422
+ 774 1152
+ 758 1424
+ 797 1155
+ 769 1426
+ 758 1427
+ 1425 1428
= 1429 8
+ 51 1425
+ 51 1428
+ 1431 1432
= 1433 235
imp 1430 1434
imp 1210 1435
all 1436
all 1437
+ 797 1169
+ 774 1439
+ 1440 101
= 1441 8
+ 51 1440
+ 1443 841
= 1444 235
imp 1442 1445
imp 1210 1446
all 1447
all 1448
all 1449
spec 1238 1388 1239
spec 1450 1392 1451
spec 1438 1 1452
spec 1423 1111 1453
spec 1409 0 1454
mp 1191 1455 1245
+ 1387 1391
= 1457 1110
+ 1397 1400
= 1459 1122
+ 51 1397
+ 51 1400
+ 1461 1462
= 1463 1194
imp 1460 1464
imp 1191 1465
+ 1410 1413
= 1467 8
+ 51 1410
+ 51 1413
+ 1469 1470
= 1471 1205
imp 1468 1472
imp 1191 1473
all 1474
+ 1424 1427
= 1476 8
+ 51 1424
+ 51 1427
+ 1478 1479
= 1480 235
imp 1477 1481
imp 1210 1482
all 1483
all 1484
+ 1439 101
= 1486 8
+ 51 1439
+ 1488 841
= 1489 235
imp 1487 1490
imp 1210 1491
all 1492
all 1493
all 1494
spec 1238 1387 1239
spec 1495 1391 1496
spec 1485 1 1497
spec 1475 1110 1498
spec 1466 8 1499
mp 1191 1500 1245
+ 1109 1390
= 1502 1109
+ 1121 1399
= 1504 1121
+ 51 1121
+ 55 1399
+ 1506 1507
= 1508 1251
imp 1505 1509
imp 881 1510
+ 1136 1412
= 1512 8
+ 51 1136
+ 55 1412
+ 1514 1515
= 1516 807
imp 1513 1517
imp 881 1518
all 1519
+ 1152 1426
= 1521 8
+ 51 1152
+ 55 1426
+ 1523 1524
= 1525 235
imp 1522 1526
imp 900 1527
all 1528
all 1529
+ 51 1169
+ 1531 914
= 1532 235
imp 1277 1533
imp 900 1534
all 1535
all 1536
all 1537
spec 930 1109 943
spec 1538 1390 1539
spec 1530 54 1540
spec 1520 1109 1541
spec 1511 20 1542
mp 881 1543 949
+ 51 1124
+ 1296 1545
= 1546 1296
imp 1295 1547
imp 1191 1548
+ 51 1139
+ 1304 1550
= 1551 1205
imp 1303 1552
imp 1191 1553
all 1554
+ 51 1155
+ 1313 1556
= 1557 235
imp 1312 1558
imp 1210 1559
all 1560
all 1561
+ 1321 841
= 1563 235
imp 1028 1564
imp 1210 1565
all 1566
all 1567
all 1568
spec 1238 752 1239
spec 1569 1113 1570
spec 1562 1 1571
spec 1555 752 1572
spec 1549 101 1573
mp 1191 1574 1245
mp 1293 1575 1355
mp 1503 1544 1576
mp 1458 1501 1577
mp 1396 1456 1578
= 20 1393
= 116 1389
+ 751 1398
= 225 1582
+ 1582 0
= 275 1584
imp 642 1585
imp 1583 1586
= 224 8
= 116 0
= 350 11
imp 1589 1590
imp 1588 1591
all 1592
= 307 8
= 308 11
imp 205 1595
imp 1594 1596
all 1597
all 1598
spec 212 116 280
spec 1599 20 1600
spec 1593 1389 1601
spec 1587 1393 1602
= 0 1582
= 1582 0
+ 1 116
spec 6 116 280
+ 1 1388
+ 1 1398
= 1609 5
= 1398 0
+ 1 1387
+ 1 1397
= 1613 5
= 1397 0
+ 1 1109
+ 1 1121
= 1617 5
= 1121 0
+ 1 752
+ 1 770
= 1621 5
= 770 0
+ 116 1
add0 116
law 1625
= 770 2
spec 56 116 280
refl 752
law 1629
subst 1627 743 116 1628 1630
subst 1623 1624 116 1626 1631
refl 1620
law 1633
subst 1622 752 116 1632 1634
+ 0 770
= 1121 1636
spec 52 101 280
refl 1109
law 1639
subst 1637 757 1 1638 1640
subst 1619 1620 1606 1635 1641
subst 1619 1606 116 1607 1642
refl 1616
law 1644
subst 1618 1109 116 1643 1645
+ 0 1121
= 1397 1647
spec 52 20 280
refl 1387
law 1650
subst 1648 217 1 1649 1651
subst 1615 1616 1606 1646 1652
subst 1615 1606 116 1607 1653
refl 1612
law 1655
subst 1614 1387 116 1654 1656
+ 0 1397
= 1398 1658
spec 52 8 280
refl 1388
law 1661
subst 1659 751 1 1660 1662
subst 1611 1612 1606 1657 1663
subst 1611 1606 116 1607 1664
refl 1608
law 1666
subst 1610 1388 116 1665 1667
+ 0 1398
= 1582 1669
spec 52 0 280
refl 1389
law 1672
subst 1670 51 1 1671 1673
subst 1605 1608 1606 1668 1674
subst 1605 1606 116 1607 1675
subst 1604 1389 116 1676 1673
mp 1581 1603 1677
+ 751 1401
= 0 1679
= 1679 0
+ 1 20
spec 6 20 280
+ 1 1392
+ 1 1401
= 1685 5
= 1401 0
+ 1 1391
+ 1 1400
= 1689 5
= 1400 0
+ 20 1
add0 20
law 1693
+ 20 1390
+ 101 1399
= 1696 102
= 1399 0
add0 1
law 1699
+ 1 1113
+ 1 1124
= 1702 5
= 1124 0
= 1124 2
spec 52 116 280
refl 1113
law 1707
subst 1705 758 1 1706 1708
subst 1704 1190 1 1700 1709
refl 1701
law 1711
subst 1703 1113 1 1710 1712
+ 0 1124
= 1399 1714
refl 1390
law 1716
subst 1715 757 1 1638 1717
subst 1698 1701 1190 1713 1718
subst 1698 1190 1 1700 1719
refl 1695
law 1721
subst 1697 1390 1 1720 1722
+ 0 1399
= 1400 1724
spec 56 20 280
refl 1391
law 1727
subst 1725 741 20 1726 1728
subst 1691 1695 1692 1723 1729
subst 1691 1692 20 1694 1730
refl 1688
law 1732
subst 1690 1391 20 1731 1733
+ 0 1400
= 1401 1735
refl 1392
law 1737
subst 1736 751 1 1660 1738
subst 1687 1688 1682 1734 1739
subst 1687 1682 20 1683 1740
refl 1684
law 1742
subst 1686 1392 20 1741 1743
+ 0 1401
= 1679 1745
refl 1393
law 1747
subst 1746 51 1 1671 1748
subst 1681 1684 1682 1744 1749
subst 1681 1682 20 1683 1750
subst 1680 1393 20 1751 1748
mp 1580 1678 1752
subst 1386 1394 1112 1579 1753
mp 1361 1385 1754
+ 51 1116
+ 217 1390
+ 751 1757
+ 55 1758
+ 1756 1759
+ 1116 1758
= 1761 1116
+ 757 1399
+ 217 1763
+ 1127 1764
= 1765 1127
+ 51 1127
+ 55 1764
+ 1767 1768
= 1769 1131
imp 1766 1770
imp 881 1771
+ 758 1412
+ 757 1773
+ 1142 1774
= 1775 8
+ 51 1142
+ 55 1774
+ 1777 1778
= 1779 807
imp 1776 1780
imp 881 1781
all 1782
+ 774 1426
+ 758 1784
+ 1158 1785
= 1786 8
+ 51 1158
+ 55 1785
+ 1788 1789
= 1790 235
imp 1787 1791
imp 900 1792
all 1793
all 1794
* 1 317
+ 1796 1
+ 813 1797
+ 797 1798
+ 774 1799
+ 1800 101
= 1801 8
+ 51 1800
+ 1803 914
= 1804 235
imp 1802 1805
imp 900 1806
all 1807
all 1808
all 1809
spec 930 1116 943
spec 1810 1758 1811
spec 1795 54 1812
spec 1783 1116 1813
spec 1772 0 1814
mp 881 1815 949
+ 1115 1757
= 1817 1115
+ 1126 1763
= 1819 1126
+ 51 1763
+ 1195 1821
= 1822 1195
imp 1820 1823
imp 1191 1824
+ 1141 1773
= 1826 8
+ 51 1773
+ 1203 1828
= 1829 1205
imp 1827 1830
imp 1191 1831
all 1832
+ 1157 1784
= 1834 8
+ 51 1784
+ 1214 1836
= 1837 235
imp 1835 1838
imp 1210 1839
all 1840
all 1841
+ 1799 101
= 1843 8
+ 51 1799
+ 1845 841
= 1846 235
imp 1844 1847
imp 1210 1848
all 1849
all 1850
all 1851
spec 1238 1115 1239
spec 1852 1757 1853
spec 1842 1 1854
spec 1833 1115 1855
spec 1825 8 1856
mp 1191 1857 1245
+ 1114 1390
= 1859 1114
+ 1125 1399
= 1861 1125
+ 51 1399
+ 1252 1863
= 1864 1252
imp 1862 1865
imp 1191 1866
+ 1140 1412
= 1868 8
+ 51 1412
+ 1260 1870
= 1871 1205
imp 1869 1872
imp 1191 1873
all 1874
+ 1156 1426
= 1876 8
+ 51 1426
+ 1269 1878
= 1879 235
imp 1877 1880
imp 1210 1881
all 1882
all 1883
+ 1798 101
= 1885 8
+ 51 1798
+ 1887 841
= 1888 235
imp 1886 1889
imp 1210 1890
all 1891
all 1892
all 1893
spec 1238 1114 1239
spec 1894 1390 1895
spec 1884 1 1896
spec 1875 1114 1897
spec 1867 20 1898
mp 1191 1899 1245
+ 1113 1113
= 1901 1113
+ 1124 1124
= 1903 1124
+ 1297 1545
= 1905 1297
imp 1904 1906
imp 768 1907
+ 1139 1139
= 1909 8
+ 1305 1550
= 1911 807
imp 1910 1912
imp 768 1913
all 1914
+ 1155 1155
= 1916 8
+ 1314 1556
= 1918 235
imp 1917 1919
imp 812 1920
all 1921
all 1922
+ 1797 101
= 1924 8
+ 55 1797
+ 1926 841
= 1927 235
imp 1925 1928
imp 812 1929
all 1930
all 1931
all 1932
spec 857 1113 870
spec 1933 1113 1934
spec 1923 54 1935
spec 1915 1113 1936
spec 1908 101 1937
mp 768 1938 876
+ 1335 1335
= 1940 1335
imp 1191 1941
imp 1191 1942
= 1940 1205
imp 1340 1944
imp 1191 1945
all 1946
= 1940 235
imp 1340 1948
imp 1210 1949
all 1950
all 1951
+ 1335 841
= 1953 235
imp 1061 1954
imp 1210 1955
all 1956
all 1957
all 1958
spec 1238 1 1239
spec 1959 1 1960
spec 1952 1 1961
spec 1947 1 1962
spec 1943 116 1963
mp 1191 1964 1245
mp 1191 1965 1245
mp 1902 1939 1966
mp 1860 1900 1967
mp 1818 1858 1968
mp 1762 1816 1969
= 0 1759
= 101 1756
+ 751 1127
= 116 1973
+ 1973 0
= 290 1975
imp 93 1976
imp 1974 1977
= 225 8
= 293 11
imp 205 1980
imp 1979 1981
all 1982
= 689 11
imp 205 1984
imp 1588 1985
all 1986
all 1987
spec 212 101 280
spec 1988 0 1989
spec 1983 1756 1990
spec 1978 1759 1991
= 0 1973
= 1973 0
spec 6 101 280
+ 1 1116
+ 1 1127
= 1997 5
= 1127 0
+ 1 1115
+ 1 1126
= 2001 5
= 1126 0
+ 1 1114
+ 1 1125
= 2005 5
= 1125 0
+ 101 1
add0 101
law 2009
+ 101 1113
+ 116 1124
= 2012 117
refl 2011
law 2014
subst 2013 1113 1 1710 2015
= 1125 1714
spec 56 101 280
refl 1114
law 2019
subst 2017 742 101 2018 2020
subst 2007 2011 2008 2016 2021
subst 2007 2008 101 2010 2022
refl 2004
law 2024
subst 2006 1114 101 2023 2025
+ 0 1125
= 1126 2027
refl 1115
law 2029
subst 2028 217 1 1649 2030
subst 2003 2004 1060 2026 2031
subst 2003 1060 101 1995 2032
refl 2000
law 2034
subst 2002 1115 101 2033 2035
+ 0 1126
= 1127 2037
refl 1116
law 2039
subst 2038 751 1 1660 2040
subst 1999 2000 1060 2036 2041
subst 1999 1060 101 1995 2042
refl 1996
law 2044
subst 1998 1116 101 2043 2045
+ 0 1127
= 1973 2047
refl 1756
law 2049
subst 2048 51 1 1671 2050
subst 1994 1996 1060 2046 2051
subst 1994 1060 101 1995 2052
subst 1993 1756 101 2053 2050
mp 1972 1992 2054
+ 740 1764
= 0 2056
= 2056 0
add0 0
law 2059
+ 0 1758
+ 8 1764
= 2062 11
= 1764 0
+ 1 1757
+ 1 1763
= 2066 5
= 1763 0
+ 1 1390
+ 1 1399
= 2070 5
refl 2069
law 2072
subst 2071 1390 1 1720 2073
= 1763 1724
refl 1757
law 2076
subst 2075 217 1 1649 2077
subst 2068 2069 1190 2074 2078
subst 2068 1190 1 1700 2079
refl 2065
law 2081
subst 2067 1757 1 2080 2082
+ 0 1763
= 1764 2084
refl 1758
law 2086
subst 2085 751 1 1660 2087
subst 2064 2065 1190 2083 2088
subst 2064 1190 1 1700 2089
refl 2061
law 2091
subst 2063 1758 1 2090 2092
+ 0 1764
= 2056 2094
spec 56 0 280
refl 1759
law 2097
subst 2095 55 0 2096 2098
subst 2058 2061 2 2093 2099
subst 2058 2 0 2060 2100
subst 2057 1759 0 2101 2098
mp 1971 2055 2102
subst 1364 1760 1117 1970 2103
mp 1360 1755 2104
subst 1108 1118 756 1359 2105
mp 1081 1107 2106
+ 54 8
+ 54 20
= 2109 0
+ 751 761
+ 51 2111
+ 740 1757
+ 51 2113
+ 2112 2114
+ 2111 2113
= 2116 762
+ 217 777
+ 741 1763
+ 2118 2119
= 2120 778
+ 51 2118
+ 51 2119
+ 2122 2123
= 2124 786
imp 2121 2125
imp 1191 2126
+ 757 800
+ 742 1773
+ 2128 2129
= 2130 8
+ 51 2128
+ 51 2129
+ 2132 2133
= 2134 1205
imp 2131 2135
imp 1191 2136
all 2137
+ 758 821
+ 743 1784
+ 2139 2140
= 2141 8
+ 51 2139
+ 51 2140
+ 2143 2144
= 2145 235
imp 2142 2146
imp 1210 2147
all 2148
all 2149
+ 1796 54
+ 818 2151
+ 797 2152
+ 774 2153
+ 2154 101
= 2155 8
+ 51 2154
+ 2157 841
= 2158 235
imp 2156 2159
imp 1210 2160
all 2161
all 2162
all 2163
spec 1238 2111 1239
spec 2164 2113 2165
spec 2150 1 2166
spec 2138 762 2167
spec 2127 0 2168
mp 1191 2169 1245
+ 761 1757
= 2171 761
+ 777 1763
= 2173 777
+ 51 777
+ 55 1763
+ 2175 2176
= 2177 885
imp 2174 2178
imp 881 2179
+ 800 1773
= 2181 8
+ 51 800
+ 55 1773
+ 2183 2184
= 2185 807
imp 2182 2186
imp 881 2187
all 2188
+ 821 1784
= 2190 8
+ 51 821
+ 55 1784
+ 2192 2193
= 2194 235
imp 2191 2195
imp 900 2196
all 2197
all 2198
+ 2153 101
= 2200 8
+ 51 2153
+ 2202 914
= 2203 235
imp 2201 2204
imp 900 2205
all 2206
all 2207
all 2208
spec 930 761 943
spec 2209 1757 2210
spec 2199 54 2211
spec 2189 761 2212
spec 2180 8 2213
mp 881 2214 949
+ 760 1390
= 2216 760
+ 776 1399
= 2218 776
+ 956 1863
= 2220 956
imp 2219 2221
imp 1191 2222
+ 799 1412
= 2224 8
+ 965 1870
= 2226 1205
imp 2225 2227
imp 1191 2228
all 2229
+ 820 1426
= 2231 8
+ 974 1878
= 2233 235
imp 2232 2234
imp 1210 2235
all 2236
all 2237
+ 2152 101
= 2239 8
+ 51 2152
+ 2241 841
= 2242 235
imp 2240 2243
imp 1210 2244
all 2245
all 2246
all 2247
spec 1238 760 1239
spec 2248 1390 2249
spec 2238 1 2250
spec 2230 760 2251
spec 2223 20 2252
mp 1191 2253 1245
+ 759 1113
= 2255 759
+ 775 1124
= 2257 775
+ 1002 1545
= 2259 1002
imp 2258 2260
imp 1191 2261
+ 798 1139
= 2263 8
+ 1011 1550
= 2265 1205
imp 2264 2266
imp 1191 2267
all 2268
+ 819 1155
= 2270 8
+ 1020 1556
= 2272 235
imp 2271 2273
imp 1210 2274
all 2275
all 2276
+ 2151 101
= 2278 8
+ 51 2151
+ 2280 841
= 2281 235
imp 2279 2282
imp 1210 2283
all 2284
all 2285
all 2286
spec 1238 759 1239
spec 2287 1113 2288
spec 2277 1 2289
spec 2269 759 2290
spec 2262 101 2291
mp 1191 2292 1245
+ 1044 1335
= 2294 1044
imp 768 2295
imp 1191 2296
= 767 8
= 2294 1205
imp 2298 2299
imp 1191 2300
all 2301
= 2294 235
imp 2298 2303
imp 1210 2304
all 2305
all 2306
+ 54 101
= 2308 8
+ 1044 841
= 2310 235
imp 2309 2311
imp 1210 2312
all 2313
all 2314
all 2315
spec 1238 54 1239
spec 2316 1 2317
spec 2307 1 2318
spec 2302 54 2319
spec 2297 116 2320
mp 1191 2321 1245
mp 768 2322 876
mp 2256 2293 2323
mp 2217 2254 2324
mp 2172 2215 2325
mp 2117 2170 2326
= 8 2114
= 54 2112
+ 751 2118
= 54 2330
+ 2330 0
= 2109 2332
imp 205 2333
imp 2331 2334
= 54 8
= 2308 11
imp 642 2337
imp 2336 2338
all 2339
= 2109 11
imp 205 2341
imp 2336 2342
all 2343
all 2344
spec 212 54 280
spec 2345 8 2346
spec 2340 2112 2347
spec 2335 2114 2348
= 54 2111
= 54 0
+ 751 0
= 54 2352
imp 2351 2353
spec 222 0 280
spec 221 54 2355
spec 2354 2111 2356
= 54 761
= 54 218
imp 2351 2359
+ 757 0
= 8 2361
imp 93 2362
all 2363
spec 222 8 280
spec 2364 54 2365
spec 2360 761 2366
= 54 760
= 54 2361
imp 2351 2369
+ 758 0
= 8 2371
imp 93 2372
all 2373
spec 222 20 280
spec 2374 54 2375
spec 2370 760 2376
= 54 759
= 54 2371
imp 2351 2379
+ 774 0
= 8 2381
imp 93 2382
all 2383
spec 222 101 280
spec 2384 54 2385
spec 2380 759 2386
= 54 54
= 54 2381
imp 2351 2389
+ 797 0
= 8 2391
imp 93 2392
all 2393
spec 222 116 280
spec 2394 54 2395
spec 2390 54 2396
refl 54
law 2398
mp 2388 2397 2399
mp 2378 2387 2400
mp 2368 2377 2401
mp 2358 2367 2402
mp 2350 2357 2403
mp 2329 2349 2404
+ 751 2119
= 0 2406
= 2406 0
+ 1 8
spec 6 8 280
+ 1 2113
+ 1 2119
= 2412 5
= 2119 0
+ 8 1
add0 8
law 2416
+ 8 1757
+ 20 1763
= 2419 28
refl 2418
law 2421
subst 2420 1757 1 2080 2422
= 2119 2084
spec 56 8 280
refl 2113
law 2426
subst 2424 740 8 2425 2427
subst 2414 2418 2415 2423 2428
subst 2414 2415 8 2417 2429
refl 2411
law 2431
subst 2413 2113 8 2430 2432
+ 0 2119
= 2406 2434
refl 2114
law 2436
subst 2435 51 1 1671 2437
subst 2408 2411 2409 2433 2438
subst 2408 2409 8 2410 2439
subst 2407 2114 8 2440 2437
mp 2328 2405 2441
subst 2110 2115 763 2327 2442
spec 215 8 280
subst 1084 2108 763 2443 2444
mp 1080 2107 2445
subst 750 764 748 1079 2446
refl 730
law 2448
subst 749 730 748 2447 2449
+ 51 1758
+ 748 2451
+ 747 1758
= 2453 747
+ 783 1764
= 2455 783
+ 51 1764
+ 788 2457
= 2458 788
imp 2456 2459
imp 768 2460
+ 792 54
+ 769 2462
+ 743 2463
+ 742 2464
+ 2465 1774
= 2466 8
+ 55 2465
+ 51 1774
+ 2468 2469
= 2470 807
imp 2467 2471
imp 768 2472
all 2473
+ 813 54
+ 792 2475
+ 769 2476
+ 743 2477
+ 2478 1785
= 2479 8
+ 55 2478
+ 51 1785
+ 2481 2482
= 2483 235
imp 2480 2484
imp 812 2485
all 2486
all 2487
+ 833 54
+ 813 2489
+ 792 2490
+ 769 2491
+ 2492 101
= 2493 8
+ 55 2492
+ 2495 841
= 2496 235
imp 2494 2497
imp 812 2498
all 2499
all 2500
all 2501
spec 857 747 870
spec 2502 1758 2503
spec 2488 54 2504
spec 2474 747 2505
spec 2461 0 2506
mp 768 2507 876
+ 746 1757
= 2509 746
+ 782 1763
= 2511 782
+ 887 1821
= 2513 887
imp 2512 2514
imp 768 2515
+ 2464 1773
= 2517 8
+ 55 2464
+ 2519 1828
= 2520 807
imp 2518 2521
imp 768 2522
all 2523
+ 2477 1784
= 2525 8
+ 55 2477
+ 2527 1836
= 2528 235
imp 2526 2529
imp 812 2530
all 2531
all 2532
+ 2491 101
= 2534 8
+ 55 2491
+ 2536 841
= 2537 235
imp 2535 2538
imp 812 2539
all 2540
all 2541
all 2542
spec 857 746 870
spec 2543 1757 2544
spec 2533 54 2545
spec 2524 746 2546
spec 2516 8 2547
mp 768 2548 876
+ 745 1390
= 2550 745
+ 781 1399
= 2552 781
+ 958 1863
= 2554 958
imp 2553 2555
imp 768 2556
+ 2463 1412
= 2558 8
+ 55 2463
+ 2560 1870
= 2561 807
imp 2559 2562
imp 768 2563
all 2564
+ 2476 1426
= 2566 8
+ 55 2476
+ 2568 1878
= 2569 235
imp 2567 2570
imp 812 2571
all 2572
all 2573
+ 2490 101
= 2575 8
+ 55 2490
+ 2577 841
= 2578 235
imp 2576 2579
imp 812 2580
all 2581
all 2582
all 2583
spec 857 745 870
spec 2584 1390 2585
spec 2574 54 2586
spec 2565 745 2587
spec 2557 20 2588
mp 768 2589 876
+ 744 1113
= 2591 744
+ 780 1124
= 2593 780
+ 1004 1545
= 2595 1004
imp 2594 2596
imp 768 2597
+ 2462 1139
= 2599 8
+ 55 2462
+ 2601 1550
= 2602 807
imp 2600 2603
imp 768 2604
all 2605
+ 2475 1155
= 2607 8
+ 55 2475
+ 2609 1556
= 2610 235
imp 2608 2611
imp 812 2612
all 2613
all 2614
+ 2489 101
= 2616 8
+ 55 2489
+ 2618 841
= 2619 235
imp 2617 2620
imp 812 2621
all 2622
all 2623
all 2624
spec 857 744 870
spec 2625 1113 2626
spec 2615 54 2627
spec 2606 744 2628
spec 2598 101 2629
mp 768 2630 876
+ 1046 1335
= 2632 1046
imp 768 2633
imp 768 2634
= 2632 807
imp 2298 2636
imp 768 2637
all 2638
= 2632 235
imp 2298 2640
imp 812 2641
all 2642
all 2643
+ 1046 841
= 2645 235
imp 2309 2646
imp 812 2647
all 2648
all 2649
all 2650
spec 857 54 870
spec 2651 1 2652
spec 2644 54 2653
spec 2639 54 2654
spec 2635 116 2655
mp 768 2656 876
mp 768 2657 876
mp 2592 2631 2658
mp 2551 2590 2659
mp 2510 2549 2660
mp 2454 2508 2661
= 1 2451
= 731 748
+ 740 783
= 669 2665
= 1 0
+ 2665 0
= 738 2668
imp 2667 2669
imp 2666 2670
= 693 8
+ 693 1
= 2673 11
imp 2667 2674
imp 2672 2675
all 2676
= 716 8
+ 716 20
= 2679 11
imp 205 2680
imp 2678 2681
all 2682
all 2683
spec 212 731 280
spec 2684 1 2685
spec 2677 748 2686
spec 2671 2451 2687
= 669 0
+ 54 676
+ 54 668
= 2691 0
+ 740 754
+ 55 2693
+ 2112 2694
+ 2111 2693
= 2696 747
+ 741 772
+ 2118 2698
= 2699 783
+ 55 2698
+ 2122 2701
= 2702 788
imp 2700 2703
imp 881 2704
+ 742 795
+ 2128 2706
= 2707 8
+ 55 2706
+ 2132 2709
= 2710 807
imp 2708 2711
imp 881 2712
all 2713
+ 743 816
+ 2139 2715
= 2716 8
+ 55 2715
+ 2143 2718
= 2719 235
imp 2717 2720
imp 900 2721
all 2722
all 2723
+ 2157 914
= 2725 235
imp 2156 2726
imp 900 2727
all 2728
all 2729
all 2730
spec 930 2111 943
spec 2731 2693 2732
spec 2724 54 2733
spec 2714 747 2734
spec 2705 0 2735
mp 881 2736 949
+ 761 754
= 2738 746
+ 777 772
= 2740 782
+ 55 772
+ 2175 2742
= 2743 887
imp 2741 2744
imp 881 2745
+ 800 795
= 2747 8
+ 55 795
+ 2183 2749
= 2750 807
imp 2748 2751
imp 881 2752
all 2753
+ 821 816
= 2755 8
+ 55 816
+ 2192 2757
= 2758 235
imp 2756 2759
imp 900 2760
all 2761
all 2762
spec 2209 754 2210
spec 2763 54 2764
spec 2754 746 2765
spec 2746 8 2766
mp 881 2767 949
+ 760 753
= 2769 745
+ 776 771
= 2771 781
+ 956 955
= 2773 958
imp 2772 2774
imp 881 2775
+ 799 794
= 2777 8
+ 965 964
= 2779 807
imp 2778 2780
imp 881 2781
all 2782
+ 820 815
= 2784 8
+ 974 973
= 2786 235
imp 2785 2787
imp 900 2788
all 2789
all 2790
+ 2241 914
= 2792 235
imp 2240 2793
imp 900 2794
all 2795
all 2796
all 2797
spec 930 760 943
spec 2798 753 2799
spec 2791 54 2800
spec 2783 745 2801
spec 2776 20 2802
mp 881 2803 949
+ 759 752
= 2805 744
+ 775 770
= 2807 780
+ 1002 1001
= 2809 1004
imp 2808 2810
imp 881 2811
+ 798 793
= 2813 8
+ 1011 1010
= 2815 807
imp 2814 2816
imp 881 2817
all 2818
+ 819 814
= 2820 8
+ 1020 1019
= 2822 235
imp 2821 2823
imp 900 2824
all 2825
all 2826
+ 2280 914
= 2828 235
imp 2279 2829
imp 900 2830
all 2831
all 2832
all 2833
spec 930 759 943
spec 2834 752 2835
spec 2827 54 2836
spec 2819 744 2837
spec 2812 101 2838
mp 881 2839 949
+ 1044 1043
= 2841 1046
imp 768 2842
imp 881 2843
= 2841 807
imp 2298 2845
imp 881 2846
all 2847
= 2841 235
imp 2298 2849
imp 900 2850
all 2851
all 2852
+ 1044 914
= 2854 235
imp 2309 2855
imp 900 2856
all 2857
all 2858
all 2859
spec 930 54 943
spec 2860 1 2861
spec 2853 54 2862
spec 2848 54 2863
spec 2844 116 2864
mp 881 2865 949
mp 768 2866 876
mp 2806 2840 2867
mp 2770 2804 2868
mp 2739 2768 2869
mp 2697 2737 2870
= 676 2694
= 668 0
= 2691 2332
imp 2873 2874
imp 2331 2875
= 692 0
+ 54 692
= 2878 11
imp 2877 2879
imp 2336 2880
all 2881
spec 2345 676 2346
spec 2882 2112 2883
spec 2876 2694 2884
mp 2329 2885 2404
+ 217 753
+ 740 2887
+ 55 2888
+ 2889 1393
+ 2888 1392
= 2891 2693
+ 757 771
+ 741 2893
+ 2894 1401
= 2895 2698
+ 55 2894
+ 2897 1405
= 2898 2701
imp 2896 2899
imp 768 2900
+ 758 794
+ 742 2902
+ 2903 1414
= 2904 8
+ 55 2903
+ 2906 1418
= 2907 807
imp 2905 2908
imp 768 2909
all 2910
+ 774 815
+ 743 2912
+ 2913 1428
= 2914 8
+ 55 2913
+ 2916 1432
= 2917 235
imp 2915 2918
imp 812 2919
all 2920
all 2921
+ 797 835
+ 769 2923
+ 2924 101
= 2925 8
+ 55 2924
+ 2927 841
= 2928 235
imp 2926 2929
imp 812 2930
all 2931
all 2932
all 2933
spec 857 2888 870
spec 2934 1392 2935
spec 2922 54 2936
spec 2911 2693 2937
spec 2901 0 2938
mp 768 2939 876
+ 2887 1391
= 2941 754
+ 2893 1400
= 2943 772
+ 55 2893
+ 2945 1462
= 2946 2742
imp 2944 2947
imp 768 2948
+ 2902 1413
= 2950 8
+ 55 2902
+ 2952 1470
= 2953 807
imp 2951 2954
imp 768 2955
all 2956
+ 2912 1427
= 2958 8
+ 55 2912
+ 2960 1479
= 2961 235
imp 2959 2962
imp 812 2963
all 2964
all 2965
+ 2923 101
= 2967 8
+ 55 2923
+ 2969 841
= 2970 235
imp 2968 2971
imp 812 2972
all 2973
all 2974
all 2975
spec 857 2887 870
spec 2976 1391 2977
spec 2966 54 2978
spec 2957 754 2979
spec 2949 8 2980
mp 768 2981 876
+ 753 1390
= 2983 753
+ 771 1399
= 2985 771
+ 51 771
+ 2987 1507
= 2988 955
imp 2986 2989
imp 881 2990
+ 794 1412
= 2992 8
+ 51 794
+ 2994 1515
= 2995 807
imp 2993 2996
imp 881 2997
all 2998
+ 815 1426
= 3000 8
+ 51 815
+ 3002 1524
= 3003 235
imp 3001 3004
imp 900 3005
all 3006
all 3007
+ 51 835
+ 3009 914
= 3010 235
imp 982 3011
imp 900 3012
all 3013
all 3014
all 3015
spec 930 753 943
spec 3016 1390 3017
spec 3008 54 3018
spec 2999 753 3019
spec 2991 20 3020
mp 881 3021 949
+ 1001 1545
= 3023 1001
imp 1295 3024
imp 768 3025
+ 1010 1550
= 3027 807
imp 1303 3028
imp 768 3029
all 3030
+ 1019 1556
= 3032 235
imp 1312 3033
imp 812 3034
all 3035
all 3036
spec 1036 1113 1037
spec 3037 54 3038
spec 3031 752 3039
spec 3026 101 3040
mp 768 3041 876
mp 1293 3042 1355
mp 2984 3022 3043
mp 2942 2982 3044
mp 2892 2940 3045
= 675 2889
+ 740 2894
= 667 3048
+ 3048 0
= 668 3050
imp 642 3051
imp 3049 3052
= 691 8
= 692 11
imp 1589 3055
imp 3054 3056
all 3057
= 714 8
+ 714 20
= 3060 11
imp 205 3061
imp 3059 3062
all 3063
all 3064
spec 212 675 280
spec 3065 20 3066
spec 3058 2889 3067
spec 3053 1393 3068
= 667 0
+ 740 1387
+ 55 3071
+ 1756 3072
+ 1116 3071
= 3074 2888
+ 741 1397
+ 1127 3076
= 3077 2894
+ 55 3076
+ 1767 3079
= 3080 2897
imp 3078 3081
imp 881 3082
+ 742 1410
+ 1142 3084
= 3085 8
+ 55 3084
+ 1777 3087
= 3088 807
imp 3086 3089
imp 881 3090
all 3091
+ 743 1424
+ 1158 3093
= 3094 8
+ 55 3093
+ 1788 3096
= 3097 235
imp 3095 3098
imp 900 3099
all 3100
all 3101
spec 1810 3071 1811
spec 3102 54 3103
spec 3092 2888 3104
spec 3083 0 3105
mp 881 3106 949
+ 1115 1387
= 3108 2887
+ 1126 1397
= 3110 2893
+ 55 1397
+ 1195 3112
= 3113 2945
imp 3111 3114
imp 881 3115
+ 1141 1410
= 3117 8
+ 55 1410
+ 1203 3119
= 3120 807
imp 3118 3121
imp 881 3122
all 3123
+ 1157 1424
= 3125 8
+ 55 1424
+ 1214 3127
= 3128 235
imp 3126 3129
imp 900 3130
all 3131
all 3132
+ 1845 914
= 3134 235
imp 1844 3135
imp 900 3136
all 3137
all 3138
all 3139
spec 930 1115 943
spec 3140 1387 3141
spec 3133 54 3142
spec 3124 2887 3143
spec 3116 8 3144
mp 881 3145 949
+ 1114 1109
= 3147 753
+ 1125 1121
= 3149 771
+ 1252 1506
= 3151 2987
imp 3150 3152
imp 1191 3153
+ 1140 1136
= 3155 8
+ 1260 1514
= 3157 1205
imp 3156 3158
imp 1191 3159
all 3160
+ 1156 1152
= 3162 8
+ 1269 1523
= 3164 235
imp 3163 3165
imp 1210 3166
all 3167
all 3168
spec 1894 1109 1895
spec 3169 1 3170
spec 3161 753 3171
spec 3154 20 3172
mp 1191 3173 1245
+ 1113 752
= 3175 752
+ 1124 770
= 3177 770
+ 1297 1296
= 3179 1001
imp 3178 3180
imp 768 3181
+ 1139 793
= 3183 8
+ 1305 1304
= 3185 807
imp 3184 3186
imp 768 3187
all 3188
+ 1155 814
= 3190 8
+ 1314 1313
= 3192 235
imp 3191 3193
imp 812 3194
all 3195
all 3196
spec 1933 752 1934
spec 3197 54 3198
spec 3189 752 3199
spec 3182 101 3200
mp 768 3201 876
+ 1335 1043
= 3203 1043
imp 1191 3204
imp 881 3205
= 3203 807
imp 1340 3207
imp 881 3208
all 3209
= 3203 235
imp 1340 3211
imp 900 3212
all 3213
all 3214
+ 1335 914
= 3216 235
imp 1061 3217
imp 900 3218
all 3219
all 3220
all 3221
spec 930 1 943
spec 3222 1 3223
spec 3215 54 3224
spec 3210 1 3225
spec 3206 116 3226
mp 881 3227 949
mp 1191 3228 1245
mp 3176 3202 3229
mp 3148 3174 3230
mp 3109 3146 3231
mp 3075 3107 3232
= 256 3072
= 666 0
= 667 1975
imp 3235 3236
imp 1974 3237
= 690 0
= 691 11
imp 3239 3240
imp 1979 3241
all 3242
spec 1988 256 1989
spec 3243 1756 3244
spec 3238 3072 3245
mp 1972 3246 2054
+ 55 1388
+ 3248 2114
+ 1388 2113
= 3250 3071
+ 1398 2119
= 3252 3076
+ 55 1398
+ 3254 2123
= 3255 3079
imp 3253 3256
imp 768 3257
+ 1411 2129
= 3259 8
+ 55 1411
+ 3261 2133
= 3262 807
imp 3260 3263
imp 768 3264
all 3265
+ 1425 2140
= 3267 8
+ 55 1425
+ 3269 2144
= 3270 235
imp 3268 3271
imp 812 3272
all 3273
all 3274
+ 55 1440
+ 3276 841
= 3277 235
imp 1442 3278
imp 812 3279
all 3280
all 3281
all 3282
spec 857 1388 870
spec 3283 2113 3284
spec 3275 54 3285
spec 3266 3071 3286
spec 3258 0 3287
mp 768 3288 876
+ 1387 1757
= 3290 1387
+ 1397 1763
= 3292 1397
+ 1461 2176
= 3294 3112
imp 3293 3295
imp 881 3296
+ 1410 1773
= 3298 8
+ 1469 2184
= 3300 807
imp 3299 3301
imp 881 3302
all 3303
+ 1424 1784
= 3305 8
+ 1478 2193
= 3307 235
imp 3306 3308
imp 900 3309
all 3310
all 3311
+ 1488 914
= 3313 235
imp 1487 3314
imp 900 3315
all 3316
all 3317
all 3318
spec 930 1387 943
spec 3319 1757 3320
spec 3312 54 3321
spec 3304 1387 3322
spec 3297 8 3323
mp 881 3324 949
+ 1506 1863
= 3326 1506
imp 1505 3327
imp 1191 3328
+ 1514 1870
= 3330 1205
imp 1513 3331
imp 1191 3332
all 3333
+ 1523 1878
= 3335 235
imp 1522 3336
imp 1210 3337
all 3338
all 3339
+ 1531 841
= 3341 235
imp 1277 3342
imp 1210 3343
all 3344
all 3345
all 3346
spec 1238 1109 1239
spec 3347 1390 3348
spec 3340 1 3349
spec 3334 1109 3350
spec 3329 20 3351
mp 1191 3352 1245
mp 1503 3353 1576
mp 3291 3325 3354
mp 3251 3289 3355
= 117 3248
+ 740 1398
= 395 3358
+ 3358 0
= 666 3360
imp 205 3361
imp 3359 3362
= 689 8
= 690 11
imp 642 3365
imp 3364 3366
all 3367
= 712 8
+ 712 20
= 3370 11
imp 205 3371
imp 3369 3372
all 3373
all 3374
spec 212 117 280
spec 3375 8 3376
spec 3368 3248 3377
spec 3363 2114 3378
= 395 0
+ 1389 1759
+ 1388 1758
= 3382 1388
+ 1398 1764
= 3384 1398
+ 1404 1768
= 3386 3254
imp 3385 3387
imp 881 3388
+ 1411 1774
= 3390 8
+ 1417 1778
= 3392 807
imp 3391 3393
imp 881 3394
all 3395
+ 1425 1785
= 3397 8
+ 1431 1789
= 3399 235
imp 3398 3400
imp 900 3401
all 3402
all 3403
+ 1443 914
= 3405 235
imp 1442 3406
imp 900 3407
all 3408
all 3409
all 3410
spec 930 1388 943
spec 3411 1758 3412
spec 3404 54 3413
spec 3396 1388 3414
spec 3389 0 3415
mp 881 3416 949
+ 1461 1821
= 3418 1461
imp 3293 3419
imp 1191 3420
+ 1469 1828
= 3422 1205
imp 3299 3423
imp 1191 3424
all 3425
+ 1478 1836
= 3427 235
imp 3306 3428
imp 1210 3429
all 3430
all 3431
spec 1495 1757 1496
spec 3432 1 3433
spec 3426 1387 3434
spec 3421 8 3435
mp 1191 3436 1245
mp 3291 3437 3354
mp 3383 3417 3438
= 395 1584
imp 93 3440
imp 1583 3441
spec 1599 0 1600
spec 1987 1389 3443
spec 3442 1759 3444
mp 1581 3445 1677
mp 1971 3446 2102
subst 3380 3381 3248 3439 3447
mp 3357 3379 3448
mp 2328 3449 2441
subst 3235 3249 3072 3356 3450
mp 3234 3247 3451
subst 3070 3073 2889 3233 3452
mp 3047 3069 3453
mp 1580 3454 1752
subst 2873 2890 2694 3046 3455
mp 2872 2886 3456
subst 2692 2695 748 2871 3457
spec 215 676 280
subst 2689 2690 748 3458 3459
mp 2664 2688 3460
= 1 1758
= 1 2352
imp 2667 3463
spec 221 1 2355
spec 3464 1758 3465
= 1 1757
= 1 218
imp 2667 3468
spec 2364 1 2365
spec 3469 1757 3470
= 1 1390
= 1 2361
imp 2667 3473
spec 2374 1 2375
spec 3474 1390 3475
= 1 1113
= 1 2371
imp 2667 3478
spec 2384 1 2385
spec 3479 1113 3480
= 1 1
= 1 2381
imp 2667 3483
spec 2394 1 2395
spec 3484 1 3485
refl 1
law 3487
mp 3482 3486 3488
mp 3477 3481 3489
mp 3472 3476 3490
mp 3467 3471 3491
mp 3462 3466 3492
mp 2663 3461 3493
subst 739 2452 748 2662 3494
subst 739 748 730 2450 3495
mp 736 737 3496
intro 3497
mp 688 734 3498
+ 678 0
= 3500 667
imp 3501 83
all 3502
imp 3503 83
+ 695 0
= 3505 691
imp 3506 83
all 3507
imp 3508 83
+ 691 8
= 701 3510
imp 3511 83
all 3512
imp 3513 83
imp 657 3514
imp 3509 3515
+ 1096 0
= 3517 714
imp 3518 83
all 3519
imp 3520 83
+ 1098 0
+ 714 8
= 3522 3523
imp 3524 83
all 3525
imp 3526 83
imp 97 3527
imp 3521 3528
all 3529
+ 317 224
+ 307 116
+ 3531 3532
+ 3533 0
= 3534 101
imp 3535 83
all 3536
imp 3537 83
+ 3533 20
+ 3539 0
= 3540 124
imp 3541 83
all 3542
imp 3543 83
imp 97 3544
imp 3538 3545
all 3546
all 3547
spec 133 729 280
spec 3548 675 3549
spec 3530 9 3550
spec 3516 20 3551
+ 290 0
= 3553 666
imp 3554 83
all 3555
imp 3556 83
= 276 116
imp 3558 83
all 3559
imp 3560 83
= 351 225
imp 3562 83
all 3563
imp 3564 83
+ 293 0
= 3566 8
imp 3567 83
all 3568
imp 3569 83
= 3505 395
imp 3571 83
all 3572
imp 3573 83
imp 3570 3574
imp 3565 3575
+ 1095 0
= 3577 224
imp 3578 83
all 3579
imp 3580 83
+ 1376 0
= 3582 393
imp 3583 83
all 3584
imp 3585 83
imp 97 3586
imp 3581 3587
all 3588
+ 3531 0
= 3590 101
imp 3591 83
all 3592
imp 3593 83
+ 3531 20
+ 3595 0
= 3596 124
imp 3597 83
all 3598
imp 3599 83
imp 97 3600
imp 3594 3601
all 3602
all 3603
spec 133 122 280
spec 3604 101 3605
spec 3589 102 3606
spec 3576 256 3607
= 351 8
imp 3609 83
all 3610
imp 3611 83
imp 1386 3612
spec 99 122 280
spec 3613 101 3614
mp 255 3615 280
mp 3561 3608 3616
= 102 256
imp 1364 3570
spec 99 102 280
spec 3619 256 3620
= 0 666
refl 256
law 3623
subst 3622 256 102 280 3624
mp 3618 3621 3625
mp 3557 3617 3626
mp 3504 3552 3627
mp 650 3628 280
mp 684 3499 3629
mp 674 677 3630
intro 3631
mp 651 665 3632
mp 106 646 3633
= 653 20
imp 3635 83
all 3636
imp 3637 83
imp 3638 83
+ 492 0
= 3640 8
imp 3641 83
all 3642
imp 3643 83
imp 3644 83
imp 3645 641
spec 202 20 280
spec 3646 8 3647
+ 678 20
s 3649
+ 3650 0
= 3651 3649
imp 3652 83
all 3653
imp 3654 83
+ 729 8
spec 148 3656 280
+ 667 652
+ 3658 0
= 3659 3649
imp 3660 83
all 3661
imp 3662 83
= 3651 3658
imp 3664 83
all 3665
imp 3666 83
+ 695 101
s 3668
+ 3669 0
+ 691 492
= 3670 3671
imp 3672 83
all 3673
imp 3674 83
+ 3671 0
= 3676 8
imp 3677 83
all 3678
imp 3679 83
= 3670 8
imp 3681 83
all 3682
imp 3683 83
imp 3680 3684
imp 3675 3685
+ 1096 116
s 3687
+ 3688 0
= 3689 20
imp 3690 83
all 3691
imp 3692 83
= 3689 8
imp 3694 83
all 3695
imp 3696 83
imp 97 3697
imp 3693 3698
all 3699
+ 675 135
s 3656
spec 114 3702 280
spec 3700 3701 3703
spec 3686 3656 3704
+ 3702 1
= 3706 3701
spec 3665 1 280
+ 3650 1
= 3709 0
= 0 3658
= 3658 0
+ 741 760
+ 751 3713
+ 51 3714
+ 2889 3715
+ 2888 3714
= 3717 747
+ 742 776
+ 217 3719
+ 2894 3720
= 3721 783
+ 51 3720
+ 2897 3723
= 3724 788
imp 3722 3725
imp 768 3726
+ 743 799
+ 757 3728
+ 2903 3729
= 3730 8
+ 51 3729
+ 2906 3732
= 3733 807
imp 3731 3734
imp 768 3735
all 3736
+ 769 820
+ 758 3738
+ 2913 3739
= 3740 8
+ 51 3739
+ 2916 3742
= 3743 235
imp 3741 3744
imp 812 3745
all 3746
all 3747
spec 2934 3714 2935
spec 3748 54 3749
spec 3737 747 3750
spec 3727 0 3751
mp 768 3752 876
+ 2887 3713
= 3754 746
+ 2893 3719
= 3756 782
+ 51 3719
+ 2945 3758
= 3759 887
imp 3757 3760
imp 768 3761
+ 2902 3728
= 3763 8
+ 51 3728
+ 2952 3765
= 3766 807
imp 3764 3767
imp 768 3768
all 3769
+ 2912 3738
= 3771 8
+ 51 3738
+ 2960 3773
= 3774 235
imp 3772 3775
imp 812 3776
all 3777
all 3778
spec 2976 3713 2977
spec 3779 54 3780
spec 3770 746 3781
spec 3762 8 3782
mp 768 3783 876
+ 55 776
+ 2987 3785
= 3786 958
imp 954 3787
imp 881 3788
+ 55 799
+ 2994 3790
= 3791 807
imp 963 3792
imp 881 3793
all 3794
+ 55 820
+ 3002 3796
= 3797 235
imp 972 3798
imp 900 3799
all 3800
all 3801
spec 3016 760 3017
spec 3802 54 3803
spec 3795 745 3804
spec 3789 20 3805
mp 881 3806 949
mp 952 3807 1076
mp 3755 3784 3808
mp 3718 3753 3809
= 135 3715
= 3658 3050
imp 1090 3812
imp 3049 3813
= 492 0
= 3671 11
imp 3815 3816
imp 3054 3817
all 3818
spec 3065 135 3066
spec 3819 2889 3820
spec 3814 3715 3821
mp 3047 3822 3453
= 2308 0
+ 2112 1393
+ 2111 1392
= 3826 3714
+ 2118 1401
= 3828 3720
+ 2122 1405
= 3830 3723
imp 3829 3831
imp 1191 3832
+ 2128 1414
= 3834 8
+ 2132 1418
= 3836 1205
imp 3835 3837
imp 1191 3838
all 3839
+ 2139 1428
= 3841 8
+ 2143 1432
= 3843 235
imp 3842 3844
imp 1210 3845
all 3846
all 3847
spec 2164 1392 2165
spec 3848 1 3849
spec 3840 3714 3850
spec 3833 0 3851
mp 1191 3852 1245
+ 761 1391
= 3854 3713
+ 777 1400
= 3856 3719
+ 2175 1462
= 3858 3758
imp 3857 3859
imp 1191 3860
+ 800 1413
= 3862 8
+ 2183 1470
= 3864 1205
imp 3863 3865
imp 1191 3866
all 3867
+ 821 1427
= 3869 8
+ 2192 1479
= 3871 235
imp 3870 3872
imp 1210 3873
all 3874
all 3875
+ 2202 841
= 3877 235
imp 2201 3878
imp 1210 3879
all 3880
all 3881
all 3882
spec 1238 761 1239
spec 3883 1391 3884
spec 3876 1 3885
spec 3868 3713 3886
spec 3861 8 3887
mp 1191 3888 1245
+ 956 1507
= 3890 3785
imp 2219 3891
imp 881 3892
+ 965 1515
= 3894 807
imp 2225 3895
imp 881 3896
all 3897
+ 974 1524
= 3899 235
imp 2232 3900
imp 900 3901
all 3902
all 3903
spec 2798 1390 2799
spec 3904 54 3905
spec 3898 760 3906
spec 3893 20 3907
mp 881 3908 949
mp 2217 3909 2324
mp 3855 3889 3910
mp 3827 3853 3911
= 2308 2332
imp 642 3913
imp 2331 3914
+ 54 116
= 3916 11
imp 1589 3917
imp 2336 3918
all 3919
spec 2345 20 2346
spec 3920 2112 3921
spec 3915 1393 3922
mp 2329 3923 2404
mp 1580 3924 1752
subst 3824 3825 3715 3912 3925
spec 215 20 280
subst 1090 2109 3715 3926 3927
mp 3811 3823 3928
subst 3712 3716 748 3810 3929
refl 3701
law 3931
subst 3711 3701 748 3930 3932
= 3702 748
= 3650 2665
= 3709 2668
imp 2667 3936
imp 3935 3937
= 3669 8
+ 3669 1
= 3940 11
imp 2667 3941
imp 3939 3942
all 3943
= 3688 8
+ 3688 20
= 3946 11
imp 205 3947
imp 3945 3948
all 3949
all 3950
spec 212 3702 280
spec 3951 1 3952
spec 3944 748 3953
spec 3938 2451 3954
= 3650 0
+ 54 3656
+ 54 3649
= 3958 0
= 3656 2694
= 3649 0
= 3958 2332
imp 3961 3962
imp 2331 3963
= 3668 0
+ 54 3668
= 3966 11
imp 3965 3967
imp 2336 3968
all 3969
spec 2345 3656 2346
spec 3970 2112 3971
spec 3964 2694 3972
mp 2329 3973 2404
+ 756 2114
+ 755 2113
= 3976 2693
+ 773 2119
= 3978 2698
+ 785 2123
= 3980 2701
imp 3979 3981
imp 768 3982
+ 796 2129
= 3984 8
+ 804 2133
= 3986 807
imp 3985 3987
imp 768 3988
all 3989
+ 817 2140
= 3991 8
+ 825 2144
= 3993 235
imp 3992 3994
imp 812 3995
all 3996
all 3997
spec 848 2113 871
spec 3998 54 3999
spec 3990 2693 4000
spec 3983 0 4001
mp 768 4002 876
+ 754 1757
= 4004 754
+ 772 1763
= 4006 772
+ 884 2176
= 4008 2742
imp 4007 4009
imp 881 4010
+ 795 1773
= 4012 8
+ 893 2184
= 4014 807
imp 4013 4015
imp 881 4016
all 4017
+ 816 1784
= 4019 8
+ 903 2193
= 4021 235
imp 4020 4022
imp 900 4023
all 4024
all 4025
spec 921 1757 944
spec 4026 54 4027
spec 4018 754 4028
spec 4011 8 4029
mp 881 4030 949
+ 955 1863
= 4032 955
imp 2986 4033
imp 768 4034
+ 964 1870
= 4036 807
imp 2993 4037
imp 768 4038
all 4039
+ 973 1878
= 4041 235
imp 3001 4042
imp 812 4043
all 4044
all 4045
spec 990 1390 991
spec 4046 54 4047
spec 4040 753 4048
spec 4035 20 4049
mp 768 4050 876
mp 2984 4051 3043
mp 4005 4031 4052
mp 3977 4003 4053
= 3649 1085
imp 205 4055
imp 1083 4056
= 3668 11
imp 642 4058
imp 1089 4059
all 4060
spec 1103 8 1104
spec 4061 756 4062
spec 4057 2114 4063
mp 1081 4064 2106
mp 2328 4065 2441
subst 3961 3975 2694 4054 4066
mp 3960 3974 4067
subst 3959 2695 748 2871 4068
spec 215 3656 280
subst 3956 3957 748 4069 4070
mp 3934 3955 4071
mp 2663 4072 3493
subst 3710 2452 748 2662 4073
subst 3710 748 3701 3933 4074
mp 3707 3708 4075
intro 4076
mp 3667 3705 4077
+ 667 0
= 4079 678
imp 4080 83
all 4081
imp 4082 83
+ 691 0
= 4084 695
imp 4085 83
all 4086
imp 4087 83
+ 695 8
= 3676 4089
imp 4090 83
all 4091
imp 4092 83
imp 3644 4093
imp 4088 4094
+ 714 0
= 4096 1096
imp 4097 83
all 4098
imp 4099 83
+ 3060 0
+ 1096 8
= 4101 4102
imp 4103 83
all 4104
imp 4105 83
imp 97 4106
imp 4100 4107
all 4108
+ 317 116
+ 4110 225
+ 307 4111
+ 4112 0
= 4113 101
imp 4114 83
all 4115
imp 4116 83
+ 4112 20
+ 4118 0
= 4119 124
imp 4120 83
all 4121
imp 4122 83
imp 97 4123
imp 4117 4124
all 4125
all 4126
spec 133 675 280
spec 4127 729 4128
spec 4109 135 4129
spec 4095 8 4130
+ 666 0
= 4132 290
imp 4133 83
all 4134
imp 4135 83
= 117 275
imp 4137 83
all 4138
imp 4139 83
= 273 350
imp 4141 83
all 4142
imp 4143 83
+ 690 0
= 4145 8
imp 4146 83
all 4147
imp 4148 83
= 4084 562
imp 4150 83
all 4151
imp 4152 83
imp 4149 4153
imp 4144 4154
= 301 1095
imp 4156 83
all 4157
imp 4158 83
+ 689 0
+ 1095 8
= 4160 4161
imp 4162 83
all 4163
imp 4164 83
imp 97 4165
imp 4159 4166
all 4167
= 310 101
imp 4169 83
all 4170
imp 4171 83
+ 308 0
= 4173 124
imp 4174 83
all 4175
imp 4176 83
imp 97 4177
imp 4172 4178
all 4179
all 4180
spec 133 101 280
spec 4181 122 4182
spec 4168 256 4183
spec 4155 102 4184
= 101 122
imp 1589 501
spec 99 101 280
spec 4187 122 4188
= 0 275
refl 122
law 4191
subst 4190 122 101 280 4192
mp 4186 4189 4193
mp 4140 4185 4194
imp 3235 4149
spec 99 256 280
spec 4196 102 4197
mp 257 4198 280
mp 4136 4195 4199
mp 4083 4131 4200
mp 3638 4201 280
mp 3663 4078 4202
mp 3655 3657 4203
intro 4204
mp 3639 3648 4205
mp 190 3634 4206
intro 4207
intro 4208
gen 4209
gen 4210
gen 4211
gen 4212
gen 4213
mp 264 633 4214
intro 4215
s 21
+ 4217 0
= 4218 124
imp 4219 83
all 4220
imp 4221 83
imp 4222 83
s 206
+ 4224 0
= 4225 8
imp 4226 83
all 4227
imp 4228 83
imp 4229 83
= 11 206
imp 4231 83
all 4232
imp 4233 83
imp 4230 4234
spec 202 11 280
spec 4235 28 4236
+ 20 124
s 4238
+ 4239 0
= 4240 4238
imp 4241 83
all 4242
imp 4243 83
spec 148 34 280
+ 101 4217
+ 4246 0
= 4247 4238
imp 4248 83
all 4249
imp 4250 83
= 4240 4246
imp 4252 83
all 4253
imp 4254 83
+ 101 122
s 4256
+ 4257 0
+ 116 4224
= 4258 4259
imp 4260 83
all 4261
imp 4262 83
+ 4259 0
= 4264 8
imp 4265 83
all 4266
imp 4267 83
= 4258 8
imp 4269 83
all 4270
imp 4271 83
imp 4268 4272
imp 4263 4273
+ 116 275
s 4275
+ 4276 0
= 4277 20
imp 4278 83
all 4279
imp 4280 83
= 4277 8
imp 4282 83
all 4283
imp 4284 83
imp 97 4285
imp 4281 4286
all 4287
+ 20 12
s 34
spec 114 4290 280
spec 4288 4289 4291
spec 4274 34 4292
+ 4290 1
= 4294 4289
spec 4253 1 280
+ 4239 1
= 4297 0
+ 741 54
+ 740 4299
+ 55 4300
= 0 4246
= 4246 0
+ 741 1
+ 751 4304
+ 51 4305
+ 217 54
+ 740 4307
+ 55 4308
+ 4306 4309
+ 4305 4308
= 4311 4300
+ 742 1
+ 217 4313
+ 757 54
+ 741 4315
+ 4314 4316
+ 742 54
+ 741 4318
= 4317 4319
+ 51 4314
+ 55 4316
+ 4321 4322
+ 55 4319
= 4323 4324
imp 4320 4325
imp 881 4326
+ 742 759
+ 1109 4328
= 4329 8
+ 51 1109
+ 55 4328
+ 4331 4332
= 4333 807
imp 4330 4334
imp 881 4335
all 4336
+ 743 775
+ 1121 4338
= 4339 8
+ 55 4338
+ 1506 4341
= 4342 235
imp 4340 4343
imp 900 4344
all 4345
all 4346
+ 1136 101
= 4348 8
+ 1514 914
= 4350 235
imp 4349 4351
imp 900 4352
all 4353
all 4354
all 4355
spec 930 4305 943
spec 4356 4308 4357
spec 4347 54 4358
spec 4337 4300 4359
spec 4327 0 4360
mp 881 4361 949
+ 4304 4307
= 4363 4299
+ 4313 4315
= 4365 4318
+ 51 4313
+ 55 4315
+ 4367 4368
+ 55 4318
= 4369 4370
imp 4366 4371
imp 881 4372
= 997 8
+ 51 752
+ 55 759
+ 4375 4376
= 4377 807
imp 4374 4378
imp 881 4379
all 4380
= 999 8
+ 55 775
+ 1296 4383
= 4384 235
imp 4382 4385
imp 900 4386
all 4387
all 4388
+ 793 101
= 4390 8
+ 1304 914
= 4392 235
imp 4391 4393
imp 900 4394
all 4395
all 4396
all 4397
spec 930 4304 943
spec 4398 4307 4399
spec 4389 54 4400
spec 4381 4299 4401
spec 4373 8 4402
mp 881 4403 949
spec 1049 20 1072
mp 768 4405 876
mp 881 4406 949
mp 4364 4404 4407
mp 4312 4362 4408
= 12 4309
= 20 4306
+ 751 4314
= 101 4412
= 4217 0
+ 4412 0
= 4246 4415
imp 4414 4416
imp 4413 4417
= 116 8
= 4224 0
= 4259 11
imp 4420 4421
imp 4419 4422
all 4423
all 1983
spec 212 20 280
spec 4425 12 4426
spec 4424 4306 4427
spec 4418 4309 4428
= 0 4412
= 4412 0
+ 1 4305
+ 1 4314
= 4433 5
= 4314 0
+ 1 4304
+ 1 4313
= 4437 5
= 4313 0
= 4313 2
refl 4304
law 4441
subst 4440 741 20 1726 4442
subst 4439 1692 20 1694 4443
refl 4436
law 4445
subst 4438 4304 20 4444 4446
+ 0 4313
= 4314 4448
refl 4305
law 4450
subst 4449 751 1 1660 4451
subst 4435 4436 1682 4447 4452
subst 4435 1682 20 1683 4453
refl 4432
law 4455
subst 4434 4305 20 4454 4456
+ 0 4314
= 4412 4458
refl 4306
law 4460
subst 4459 51 1 1671 4461
subst 4431 4432 1682 4457 4462
subst 4431 1682 20 1683 4463
subst 4430 4306 20 4464 4461
mp 4411 4429 4465
+ 54 11
+ 54 21
= 4468 0
+ 751 4307
+ 51 4470
+ 217 1
+ 740 4472
+ 55 4473
+ 4471 4474
+ 4470 4473
= 4476 4308
+ 217 4315
+ 757 1
+ 741 4479
+ 4478 4480
= 4481 4316
+ 51 4478
+ 55 4480
+ 4483 4484
= 4485 4322
imp 4482 4486
imp 881 4487
+ 760 1114
= 4489 8
+ 51 760
+ 55 1114
+ 4491 4492
= 4493 807
imp 4490 4494
imp 881 4495
all 4496
+ 776 1125
= 4498 8
+ 55 1125
+ 956 4500
= 4501 235
imp 4499 4502
imp 900 4503
all 4504
all 4505
+ 799 101
= 4507 8
+ 965 914
= 4509 235
imp 4508 4510
imp 900 4511
all 4512
all 4513
all 4514
spec 930 4470 943
spec 4515 4473 4516
spec 4506 54 4517
spec 4497 4308 4518
spec 4488 0 4519
mp 881 4520 949
+ 4307 4472
= 4522 4307
+ 4315 4479
= 4524 4315
+ 51 4315
+ 55 4479
+ 4526 4527
= 4528 4368
imp 4525 4529
imp 881 4530
= 2255 8
+ 51 759
+ 55 1113
+ 4533 4534
= 4535 807
imp 4532 4536
imp 881 4537
all 4538
= 2257 8
+ 1002 1297
= 4541 235
imp 4540 4542
imp 900 4543
all 4544
all 4545
+ 798 101
= 4547 8
+ 1011 914
= 4549 235
imp 4548 4550
imp 900 4551
all 4552
all 4553
all 4554
spec 930 4307 943
spec 4555 4472 4556
spec 4546 54 4557
spec 4539 4307 4558
spec 4531 8 4559
mp 881 4560 949
spec 2297 20 2320
mp 1191 4562 1245
mp 768 4563 876
mp 4523 4561 4564
mp 4477 4521 4565
= 11 4474
= 54 4471
+ 751 4478
= 54 4569
= 21 0
+ 4569 0
= 4468 4572
imp 4571 4573
imp 4570 4574
= 206 0
+ 54 206
= 4577 11
imp 4576 4578
imp 2336 4579
all 4580
spec 2345 11 2346
spec 4581 4471 4582
spec 4575 4474 4583
= 54 4470
spec 2354 4470 2356
= 54 4307
spec 2360 4307 2366
spec 2370 54 2376
mp 2388 4589 2399
mp 4587 4588 4590
mp 4585 4586 4591
mp 4568 4584 4592
+ 51 4473
+ 751 4472
+ 55 4595
+ 4594 4596
+ 4473 4595
= 4598 4473
+ 217 4479
+ 4480 4600
= 4601 4480
+ 51 4480
+ 55 4600
+ 4603 4604
= 4605 4484
imp 4602 4606
imp 881 4607
= 1859 8
+ 51 1114
+ 55 1390
+ 4610 4611
= 4612 807
imp 4609 4613
imp 881 4614
all 4615
= 1861 8
+ 1252 1507
= 4618 235
imp 4617 4619
imp 900 4620
all 4621
all 4622
+ 1140 101
= 4624 8
+ 1260 914
= 4626 235
imp 4625 4627
imp 900 4628
all 4629
all 4630
all 4631
spec 930 4473 943
spec 4632 4595 4633
spec 4623 54 4634
spec 4616 4473 4635
spec 4608 0 4636
mp 881 4637 949
+ 4472 4472
= 4639 4472
+ 4479 4479
= 4641 4479
+ 51 4479
+ 4527 4643
= 4644 4527
imp 4642 4645
imp 768 4646
= 1901 8
+ 51 1113
+ 4534 4649
= 4650 807
imp 4648 4651
imp 768 4652
all 4653
= 1903 8
= 1905 235
imp 4655 4656
imp 812 4657
all 4658
all 4659
+ 1139 101
= 4661 8
+ 1305 841
= 4663 235
imp 4662 4664
imp 812 4665
all 4666
all 4667
all 4668
spec 857 4472 870
spec 4669 4472 4670
spec 4660 54 4671
spec 4654 4472 4672
spec 4647 8 4673
mp 768 4674 876
spec 1943 20 1963
mp 1191 4676 1245
mp 1191 4677 1245
mp 4640 4675 4678
mp 4599 4638 4679
= 0 4596
= 8 4594
+ 751 4480
= 20 4683
+ 4683 0
= 21 4685
imp 93 4686
imp 4684 4687
= 122 11
imp 205 4689
imp 4419 4690
all 4691
all 4692
spec 212 8 280
spec 4693 0 4694
spec 210 4594 4695
spec 4688 4596 4696
= 0 4683
= 4683 0
+ 1 4473
+ 1 4480
= 4701 5
= 4480 0
+ 8 4472
+ 20 4479
= 4705 28
= 4479 0
= 4479 2
refl 4472
law 4709
subst 4708 217 1 1649 4710
subst 4707 1190 1 1700 4711
refl 4704
law 4713
subst 4706 4472 1 4712 4714
+ 0 4479
= 4480 4716
refl 4473
law 4718
subst 4717 740 8 2425 4719
subst 4703 4704 2415 4715 4720
subst 4703 2415 8 2417 4721
refl 4700
law 4723
subst 4702 4473 8 4722 4724
+ 0 4480
= 4683 4726
refl 4594
law 4728
subst 4727 51 1 1671 4729
subst 4699 4700 2409 4725 4730
subst 4699 2409 8 2410 4731
subst 4698 4594 8 4732 4729
mp 4682 4697 4733
+ 740 4600
= 0 4735
= 4735 0
+ 0 4595
+ 8 4600
= 4739 11
= 4600 0
+ 1 4472
+ 1 4479
= 4743 5
refl 4742
law 4745
subst 4744 4472 1 4712 4746
= 4600 4716
refl 4595
law 4749
subst 4748 751 1 1660 4750
subst 4741 4742 1190 4747 4751
subst 4741 1190 1 1700 4752
refl 4738
law 4754
subst 4740 4595 1 4753 4755
+ 0 4600
= 4735 4757
refl 4596
law 4759
subst 4758 55 0 2096 4760
subst 4737 4738 2 4756 4761
subst 4737 2 0 2060 4762
subst 4736 4596 0 4763 4760
mp 4681 4734 4764
subst 4571 4597 4474 4680 4765
mp 4567 4593 4766
subst 4469 4475 4309 4566 4767
spec 215 11 280
subst 4414 4467 4309 4768 4769
mp 4410 4466 4770
subst 4303 4310 4301 4409 4771
refl 4289
law 4773
subst 4302 4289 4301 4772 4774
+ 51 4595
+ 4301 4776
+ 4300 4595
= 4778 4300
+ 4319 4600
= 4780 4319
+ 51 4600
+ 4324 4782
= 4783 4324
imp 4781 4784
imp 768 4785
= 2550 8
+ 55 745
+ 51 1390
+ 4788 4789
= 4790 807
imp 4787 4791
imp 768 4792
all 4793
= 2552 8
= 2554 235
imp 4795 4796
imp 812 4797
all 4798
all 4799
+ 2463 101
= 4801 8
+ 2560 841
= 4803 235
imp 4802 4804
imp 812 4805
all 4806
all 4807
all 4808
spec 857 4300 870
spec 4809 4595 4810
spec 4800 54 4811
spec 4794 4300 4812
spec 4786 0 4813
mp 768 4814 876
+ 4299 4472
= 4816 4299
+ 4318 4479
= 4818 4318
+ 4370 4643
= 4820 4370
imp 4819 4821
imp 768 4822
= 2591 8
+ 55 744
+ 4825 4649
= 4826 807
imp 4824 4827
imp 768 4828
all 4829
= 2593 8
= 2595 235
imp 4831 4832
imp 812 4833
all 4834
all 4835
+ 2462 101
= 4837 8
+ 2601 841
= 4839 235
imp 4838 4840
imp 812 4841
all 4842
all 4843
all 4844
spec 857 4299 870
spec 4845 4472 4846
spec 4836 54 4847
spec 4830 4299 4848
spec 4823 8 4849
mp 768 4850 876
spec 2635 20 2655
mp 768 4852 876
mp 768 4853 876
mp 4817 4851 4854
mp 4779 4815 4855
= 1 4776
= 4290 4301
+ 740 4319
= 4239 4859
+ 4859 0
= 4297 4861
imp 2667 4862
imp 4860 4863
= 4257 8
+ 4257 1
= 4866 11
imp 2667 4867
imp 4865 4868
all 4869
= 4276 8
+ 4276 20
= 4872 11
imp 205 4873
imp 4871 4874
all 4875
all 4876
spec 212 4290 280
spec 4877 1 4878
spec 4870 4301 4879
spec 4864 4776 4880
= 4239 0
+ 54 34
+ 54 4238
= 4884 0
+ 740 4304
+ 55 4886
+ 4471 4887
+ 4470 4886
= 4889 4300
+ 741 4313
+ 4478 4891
= 4892 4319
+ 55 4891
+ 4483 4894
= 4895 4324
imp 4893 4896
imp 881 4897
= 2769 8
+ 55 753
+ 4491 4900
= 4901 807
imp 4899 4902
imp 881 4903
all 4904
= 2771 8
= 2773 235
imp 4906 4907
imp 900 4908
all 4909
all 4910
spec 4515 4886 4516
spec 4911 54 4912
spec 4905 4300 4913
spec 4898 0 4914
mp 881 4915 949
+ 4307 4304
= 4917 4299
+ 4315 4313
= 4919 4318
+ 55 4313
+ 4526 4921
= 4922 4370
imp 4920 4923
imp 881 4924
= 2805 8
+ 55 752
+ 4533 4927
= 4928 807
imp 4926 4929
imp 881 4930
all 4931
= 2807 8
= 2809 235
imp 4933 4934
imp 900 4935
all 4936
all 4937
spec 4555 4304 4556
spec 4938 54 4939
spec 4932 4299 4940
spec 4925 8 4941
mp 881 4942 949
spec 2844 20 2864
mp 881 4944 949
mp 768 4945 876
mp 4918 4943 4946
mp 4890 4916 4947
= 34 4887
= 4238 0
= 4884 4572
imp 4950 4951
imp 4570 4952
= 4256 0
+ 54 4256
= 4955 11
imp 4954 4956
imp 2336 4957
all 4958
spec 2345 34 2346
spec 4959 4471 4960
spec 4953 4887 4961
mp 4568 4962 4592
+ 55 4305
+ 4594 4964
+ 4473 4305
= 4966 4886
+ 4480 4314
= 4968 4891
+ 55 4314
+ 4603 4970
= 4971 4894
imp 4969 4972
imp 881 4973
= 3147 8
+ 55 1109
+ 4610 4976
= 4977 807
imp 4975 4978
imp 881 4979
all 4980
= 3149 8
+ 1252 1251
= 4983 235
imp 4982 4984
imp 900 4985
all 4986
all 4987
spec 4632 4305 4633
spec 4988 54 4989
spec 4981 4886 4990
spec 4974 0 4991
mp 881 4992 949
+ 4472 4304
= 4994 4304
+ 4479 4313
= 4996 4313
+ 4527 4367
= 4998 4921
imp 4997 4999
imp 768 5000
= 3175 8
+ 4534 4375
= 5003 807
imp 5002 5004
imp 768 5005
all 5006
= 3177 8
= 3179 235
imp 5008 5009
imp 812 5010
all 5011
all 5012
spec 4669 4304 4670
spec 5013 54 5014
spec 5007 4304 5015
spec 5001 8 5016
mp 768 5017 876
spec 3206 20 3226
mp 881 5019 949
mp 1191 5020 1245
mp 4995 5018 5021
mp 4967 4993 5022
= 28 4964
= 124 0
= 4238 4685
imp 5025 5026
imp 4684 5027
= 122 0
= 4256 11
imp 5029 5030
imp 204 5031
all 5032
spec 4693 28 4694
spec 5033 4594 5034
spec 5028 4964 5035
mp 4682 5036 4733
+ 4306 4596
+ 4305 4595
= 5039 4305
+ 4314 4600
= 5041 4314
+ 4321 4604
= 5043 4970
imp 5042 5044
imp 881 5045
= 1502 8
+ 4331 4611
= 5048 807
imp 5047 5049
imp 881 5050
all 5051
= 1504 8
= 1508 235
imp 5053 5054
imp 900 5055
all 5056
all 5057
spec 4356 4595 4357
spec 5058 54 5059
spec 5052 4305 5060
spec 5046 0 5061
mp 881 5062 949
+ 4304 4472
= 5064 4304
+ 4313 4479
= 5066 4313
+ 4367 4643
= 5068 4367
imp 5067 5069
imp 1191 5070
= 1292 8
+ 4375 4649
= 5073 1205
imp 5072 5074
imp 1191 5075
all 5076
= 1294 8
= 1546 235
imp 5078 5079
imp 1210 5080
all 5081
all 5082
+ 1304 841
= 5084 235
imp 4391 5085
imp 1210 5086
all 5087
all 5088
all 5089
spec 1238 4304 1239
spec 5090 4472 5091
spec 5083 1 5092
spec 5077 4304 5093
spec 5071 8 5094
mp 1191 5095 1245
spec 1339 20 1352
mp 768 5097 876
mp 1191 5098 1245
mp 5065 5096 5099
mp 5040 5063 5100
= 124 4415
imp 93 5102
imp 4413 5103
spec 4425 0 4426
spec 4692 4306 5105
spec 5104 4596 5106
mp 4411 5107 4465
mp 4681 5108 4764
subst 5025 5038 4964 5101 5109
mp 5024 5037 5110
subst 4950 4965 4887 5023 5111
mp 4949 4963 5112
subst 4885 4888 4301 4948 5113
spec 215 34 280
subst 4882 4883 4301 5114 5115
mp 4858 4881 5116
= 1 4595
spec 3464 4595 3465
= 1 4472
spec 3469 4472 3470
spec 3474 1 3475
mp 3482 5122 3488
mp 5120 5121 5123
mp 5118 5119 5124
mp 4857 5117 5125
subst 4298 4777 4301 4856 5126
subst 4298 4301 4289 4775 5127
mp 4295 4296 5128
intro 5129
mp 4255 4293 5130
= 4264 124
imp 5132 83
all 5133
imp 5134 83
imp 4229 5135
imp 121 5136
= 3566 290
imp 5138 83
all 5139
imp 5140 83
imp 97 5141
imp 289 5142
all 5143
= 301 101
imp 5145 83
all 5146
imp 5147 83
= 4160 124
imp 5149 83
all 5150
imp 5151 83
imp 97 5152
imp 5148 5153
all 5154
all 5155
spec 133 20 280
spec 5156 8 5157
spec 5144 12 5158
spec 5137 28 5159
mp 106 5160 280
mp 4222 5161 280
mp 4251 5131 5162
mp 4244 4245 5163
intro 5164
mp 4223 4237 5165
intro 5166
gen 5167
gen 5168
gen 5169
mp 254 4216 5170
intro 5171
* 307 8
+ 5173 225
* 224 8
+ 5175 116
+ 5174 5176
= 5177 0
* 226 0
+ 5179 228
+ 307 224
* 5181 8
+ 5182 352
= 5183 0
+ 70 228
* 101 8
+ 5186 352
+ 5186 0
= 5187 5188
refl 5185
law 5190
subst 5189 228 8 280 5191
+ 64 352
= 5183 5193
refl 5180
law 5195
subst 5194 226 20 280 5196
subst 5184 5185 235 5192 5197
* 0 225
* 0 224
+ 101 116
+ 5200 5201
+ 5199 5202
= 0 5183
+ 5199 5200
+ 5205 5201
* 8 224
* 8 307
+ 5207 5208
+ 5209 0
+ 5208 0
+ 5207 5211
= 5210 5212
* 20 307
+ 5214 8
+ 5215 0
+ 5214 11
= 5216 5217
all 5218
spec 26 5199 280
spec 5219 5200 5220
spec 5213 5201 5221
+ 5205 228
+ 5209 352
= 5224 5210
= 273 569
spec 18 116 280
spec 5226 101 5227
refl 5223
law 5229
subst 5225 228 5201 5228 5230
+ 0 352
= 5183 5232
= 5182 0
+ 225 224
* 5235 0
+ 224 307
* 5237 8
= 5238 0
+ 232 230
+ 5175 5173
= 5241 0
+ 5199 230
+ 5207 5173
+ 5207 0
= 5244 5245
* 307 0
* 0 307
= 5247 5248
spec 66 224 280
spec 5249 0 5250
refl 5243
law 5252
subst 5246 230 5200 5251 5253
+ 0 5173
= 5241 5255
= 230 5200
spec 66 225 280
spec 5257 0 5258
refl 5240
law 5260
subst 5256 232 5199 5259 5261
subst 5242 5243 5205 5254 5262
* 5237 0
+ 230 5247
= 5264 5265
* 405 0
+ 5247 59
= 5267 5268
all 5269
spec 80 225 280
spec 5270 224 5271
spec 5266 0 5272
subst 5239 5240 5205 5263 5273
= 5182 64
+ 0 307
= 310 5276
spec 18 224 280
spec 5277 225 5278
refl 5179
law 5280
subst 5275 226 5235 5279 5281
subst 5234 5236 5205 5274 5282
subst 5233 5179 5205 5283 5196
subst 5184 5223 5206 5231 5284
subst 5184 5206 5203 5222 5285
subst 5204 5180 5203 5286 5196
+ 5200 116
+ 5199 101
+ 5288 5289
+ 5208 225
+ 5207 116
+ 5291 5292
= 5293 0
+ 5199 5201
+ 5200 5295
+ 5208 5245
= 5297 5212
* 20 317
+ 5299 11
+ 5299 0
+ 8 5301
= 5300 5302
all 5303
spec 37 5200 280
spec 5304 5199 5305
spec 5298 5201 5306
+ 116 5289
+ 5200 5308
+ 225 5292
+ 5208 5310
= 5311 5211
= 5310 0
+ 5199 228
+ 5207 352
= 5315 5245
refl 5314
law 5317
subst 5316 228 5201 5228 5318
+ 225 5245
+ 5207 273
= 5320 5321
+ 224 11
+ 8 301
= 5323 5324
all 5325
spec 37 116 280
spec 5326 5199 5327
spec 5322 101 5328
subst 5313 5314 5295 5319 5329
refl 5309
law 5331
subst 5312 5308 5295 5330 5332
+ 5291 0
+ 5208 273
= 5334 5335
+ 5299 8
+ 5337 0
= 5338 5300
all 5339
spec 26 5200 280
spec 5340 116 5341
spec 5336 5289 5342
subst 5294 5309 5296 5333 5343
subst 5294 5296 5203 5307 5344
+ 5288 233
+ 5291 5176
= 5347 5334
+ 0 116
= 5176 5349
refl 233
law 5351
subst 5350 232 5199 5259 5352
refl 5346
law 5354
subst 5348 233 5289 5353 5355
+ 0 5176
= 5177 5357
= 5174 569
refl 231
law 5360
subst 5359 230 5200 5251 5361
refl 234
law 5363
subst 5358 231 5288 5362 5364
subst 5178 5346 5290 5356 5365
subst 5178 5290 5203 5345 5366
subst 5178 5203 5180 5287 5367
subst 5178 5180 235 5198 5368
intro 5369
intro 5370
gen 5371
gen 5372
gen 5373
gen 5374
gen 5375
gen 5376
gen 5377
mp 245 5172 5378
intro 5379
+ 757 8
= 0 5381
= 5381 0
spec 6 0 280
= 5381 16
refl 218
law 5386
subst 5385 217 1 1649 5387
subst 5383 5 0 5384 5388
subst 5382 218 0 5389 5387
subst 205 0 218 5390 280
intro 5391
gen 5392
gen 5393
gen 5394
mp 223 5380 5395
intro 5396
= 9 0
+ 0 54
spec 18 0 280
spec 17 54 5400
+ 8 54
= 0 5402
= 5402 0
s 2
s 2415
= 5406 152
refl 5405
law 5408
subst 5407 2 0 2060 5409
addS 0 1
law 5411
subst 5404 5405 152 5410 5412
refl 5399
law 5414
subst 5403 5399 152 5413 5415
subst 5398 5399 214 5401 5416
gen 5417
mp 216 5397 5418
intro 5419
= 228 0
+ 8 20
+ 20 101
= 5423 28
refl 5422
law 5425
subst 5424 20 0 280 5426
+ 0 101
= 228 5428
refl 206
law 5430
subst 5429 101 8 280 5431
subst 5421 5422 11 5427 5432
intro 5433
intro 5434
gen 5435
gen 5436
gen 5437
gen 5438
mp 213 5420 5439
intro 5440
imp 163 83
spec 185 0 280
spec 184 8 5443
mp 5442 5444 280
mp 171 280 5445
intro 5446
dne 5447
intro 5448
gen 5449
gen 5450
mp 203 5441 5451
intro 5452
mp 191 280 280
intro 5454
intro 5455
mp 194 280 5456
intro 5457
dne 5458
mp 190 5459 280
intro 5460
intro 5461
gen 5462
gen 5463
gen 5464
mp 199 5453 5465
intro 5466
imp 515 83
spec 174 0 280
spec 173 8 5469
imp 110 83
imp 5471 662
spec 165 8 280
spec 5472 0 5473
mp 159 5474 280
mp 163 5470 5475
imp 205 110
spec 99 8 280
spec 5477 0 5478
subst 515 0 8 280 541
mp 93 5479 5480
mp 97 280 5481
intro 5482
mp 5468 5476 5483
intro 5484
gen 5485
gen 5486
mp 186 5467 5487
intro 5488
= 136 20
imp 5490 83
all 5491
imp 5492 83
spec 148 8 280
imp 97 657
imp 3638 5495
= 3640 20
imp 5497 83
all 5498
imp 5499 83
imp 97 3644
imp 5500 5501
all 5502
spec 114 9 280
spec 5503 0 5504
spec 5496 8 5505
imp 205 83
imp 5507 657
imp 110 5508
spec 174 8 280
spec 5509 0 5510
mp 97 5511 280
mp 167 5512 280
mp 171 5506 5513
mp 163 5514 280
mp 5493 5494 5515
intro 5516
dne 5517
intro 5518
intro 5519
gen 5520
gen 5521
mp 179 5489 5522
intro 5523
spec 157 0 280
mp 151 5525 280
= 3640 101
imp 5527 83
all 5528
imp 5529 83
spec 5528 0 280
+ 492 8
= 5532 0
= 0 101
= 0 122
refl 124
law 5536
subst 5535 124 20 280 5537
refl 20
law 5539
subst 5534 20 124 5538 5540
= 5532 117
= 0 20
refl 8
law 5544
subst 5543 8 152 280 5545
+ 54 5428
+ 101 152
+ 116 9
= 0 5549
= 5549 0
+ 101 214
+ 116 2108
= 5553 0
+ 54 102
+ 54 290
= 5556 214
= 117 5349
spec 18 101 280
spec 5558 0 5559
refl 5555
law 5561
subst 5557 102 5428 5560 5562
+ 116 214
+ 54 117
= 5564 5565
spec 577 54 578
spec 5566 0 5567
subst 5554 5555 5547 5563 5568
= 5549 117
refl 5548
law 5571
subst 5570 152 214 5417 5572
subst 5551 5552 5547 5569 5573
subst 5550 5548 5547 5574 5572
+ 2308 0
+ 3916 8
= 5577 0
+ 3916 0
= 5579 5565
+ 2108 0
= 5581 4467
all 5582
spec 26 54 280
spec 5583 101 5584
spec 5580 0 5585
subst 5578 5555 5547 5563 5586
= 5532 16
+ 101 54
spec 5558 54 5559
+ 116 54
= 0 5591
= 5591 0
s 2008
s 1624
= 5595 152
refl 5594
law 5597
subst 5596 2008 101 2010 5598
addS 101 1
law 5600
subst 5593 5594 652 5599 5601
refl 5589
law 5603
subst 5592 5589 652 5602 5604
subst 3815 5589 2308 5590 5605
refl 653
law 5607
subst 5588 652 2308 5606 5608
subst 5533 5576 5547 5587 5609
subst 5533 5547 5548 5575 5610
subst 5542 152 8 5546 5611
subst 5533 124 20 5541 5612
mp 3635 5531 5613
intro 5614
mp 5530 280 5615
intro 5616
gen 5617
mp 155 5526 5618
intro 5619
dne 5620
mp 3638 280 5621
intro 5622
= 101 102
subst 515 0 1 280 541
= 0 2008
refl 1692
law 5627
subst 5626 1692 20 1694 5628
subst 5624 1 0 5625 5629
subst 642 28 8 280 5630
mp 40 280 5631
intro 5632
dne 5633
mp 3638 280 5634
intro 5635
mp 151 5623 5636
intro 5637
dne 5638
mp 3638 280 5639
intro 5640
gen 5641
mp 96 280 5642
intro 5643
dne 5644
intro 5645
intro 5646
gen 5647
gen 5648
mp 175 5524 5649
intro 5650
= 11 135
imp 5652 83
all 5653
imp 5654 83
imp 200 5655
all 5656
imp 165 5657
all 5658
imp 86 83
= 11 1
imp 5661 83
all 5662
imp 5663 83
imp 5660 5664
all 5665
ind 165
spec 86 0 280
mp 86 280 5668
intro 5669
dne 5670
intro 5671
gen 5672
mp 5666 5667 5673
= 28 652
imp 5675 83
all 5676
imp 5677 83
= 11 492
imp 5679 83
all 5680
imp 5681 83
spec 142 0 280
spec 141 20 5683
imp 637 83
imp 5685 641
spec 5686 0 280
= 3640 9
imp 5688 83
all 5689
imp 5690 83
imp 637 5691
spec 142 20 280
spec 5692 0 5693
mp 110 5694 280
subst 3644 152 8 5546 5695
mp 3638 280 5696
intro 5697
mp 5471 5687 5698
mp 662 5684 5699
subst 5682 152 8 5546 5700
mp 5678 280 5701
intro 5702
gen 5703
mp 155 5526 5704
intro 5705
dne 5706
mp 5655 280 5707
intro 5708
= 11 652
imp 5710 83
all 5711
imp 5712 83
spec 86 9 280
subst 5713 1 0 5625 5714
mp 5655 280 5715
intro 5716
mp 151 5709 5717
intro 5718
dne 5719
intro 5720
gen 5721
intro 5722
gen 5723
mp 5659 5674 5724
mp 166 5651 5725
intro 5726
= 152 1
imp 5728 83
= 9 152
imp 5730 83
all 5731
imp 5732 83
imp 5729 5733
imp 157 5734
all 5735
imp 3482 83
= 1 152
imp 5738 83
all 5739
imp 5740 83
imp 5737 5741
ind 157
mp 3482 280 3488
intro 5744
dne 5745
intro 5746
mp 5742 5743 5747
= 152 152
spec 5731 0 280
refl 152
law 5751
mp 5749 5750 5752
intro 5753
intro 5754
intro 5755
gen 5756
mp 5736 5748 5757
mp 158 5727 5758
intro 5759
nz 0
law 5761
+ 8 152
= 5763 2415
+ 0 9
= 5765 2
= 9 1
imp 5766 5767
+ 0 135
= 5769 16
= 135 8
imp 5770 5771
all 5772
spec 49 152 280
spec 5773 1 5774
spec 5768 8 5775
+ 20 9
= 5777 0
+ 135 8
= 5779 0
= 0 1692
refl 2415
law 5782
subst 5781 2415 8 2417 5783
subst 5780 8 2415 5784 280
+ 54 16
= 0 5779
+ 2109 8
= 5788 0
= 4468 214
= 28 45
spec 18 8 280
spec 5791 0 5792
refl 4467
law 5794
subst 5790 11 16 5793 5795
+ 2109 0
+ 54 28
= 5797 5798
spec 5583 8 5584
spec 5799 0 5800
subst 5789 4467 5786 5796 5801
= 5779 16
spec 5791 54 5792
+ 20 54
= 0 5805
= 5805 0
s 1692
= 5808 152
refl 5406
law 5810
subst 5809 2415 8 2417 5811
addS 8 1
law 5813
subst 5807 5406 9 5812 5814
refl 5402
law 5816
subst 5806 5402 9 5815 5817
subst 1084 5402 2108 5804 5818
refl 10
law 5820
subst 5803 9 2108 5819 5821
subst 5780 5581 5786 5802 5822
subst 5787 10 5786 5823 5821
+ 8 214
+ 20 2108
= 5826 0
+ 20 214
= 5828 5798
+ 101 11
+ 8 102
= 5830 5831
all 5832
spec 37 8 280
spec 5833 54 5834
spec 5829 0 5835
subst 5827 4467 5786 5796 5836
= 5777 28
refl 5763
law 5839
subst 5838 152 214 5417 5840
subst 5778 5825 5786 5837 5841
subst 5778 5786 10 5824 5842
subst 5778 10 2415 5785 5843
mp 5764 5776 5844
mp 5728 5762 5845
mp 83 280 5846
intro 5847
gen 5848
mp 146 280 5849
intro 5850
dne 5851
intro 5852
gen 5853
mp 149 5760 5854
intro 5855
= 653 135
imp 5857 83
all 5858
imp 5859 83
spec 5858 0 280
+ 652 8
= 5862 152
= 0 124
refl 28
law 5865
subst 5864 28 8 280 5866
subst 5543 8 28 5867 5545
= 5862 0
+ 54 45
s 28
s 124
= 0 5872
= 5872 0
+ 45 54
+ 8 101
+ 5876 54
= 5877 0
+ 0 2109
= 5825 4467
spec 37 0 280
spec 36 54 5881
spec 5880 20 5882
+ 0 5805
+ 8 5589
= 5885 11
= 102 5428
spec 18 20 280
spec 5887 54 5888
refl 5884
law 5890
subst 5886 5805 2109 5889 5891
+ 5876 0
= 5893 5831
spec 26 0 280
spec 25 20 5895
spec 5894 54 5896
subst 5878 5884 5879 5892 5897
subst 5878 5879 5870 5883 5898
s 45
= 0 5877
+ 45 1
s 5902
+ 5876 1
s 5904
= 5905 152
add0 45
law 5907
refl 5903
law 5909
subst 5906 5902 45 5908 5910
addS 45 1
law 5912
subst 5878 5903 5900 5911 5913
refl 5875
law 5915
subst 5901 5875 5900 5914 5916
= 5872 152
spec 5887 0 5888
refl 5871
law 5920
subst 5918 28 45 5919 5921
subst 5874 5900 5875 5917 5922
subst 5874 5875 5870 5899 5923
subst 5873 5871 5870 5924 5921
+ 2308 8
= 5926 0
+ 54 124
= 5928 214
refl 5798
law 5930
subst 5929 28 45 5919 5931
= 5576 5555
spec 5583 20 5584
spec 5933 0 5934
subst 5927 5798 5870 5932 5935
= 5862 16
= 0 5589
= 5589 0
= 5594 152
refl 5808
law 5941
subst 5940 1692 20 1694 5942
addS 20 1
law 5944
subst 5939 5808 135 5943 5945
refl 5805
law 5947
subst 5938 5805 135 5946 5948
subst 1090 5805 2109 5889 5949
refl 136
law 5951
subst 5937 135 2109 5950 5952
subst 5869 5797 5870 5936 5953
subst 5869 5870 5871 5925 5954
subst 5863 28 8 5868 5955
mp 137 5861 5956
intro 5957
mp 5860 280 5958
intro 5959
gen 5960
mp 96 280 5961
intro 5962
dne 5963
intro 5964
gen 5965
gen 5966
mp 143 5856 5967
intro 5968
= 276 122
imp 5970 83
all 5971
imp 5972 83
= 351 275
imp 5974 83
all 5975
imp 5976 83
+ 275 11
= 5978 122
spec 5975 11 280
+ 350 21
= 5981 5428
= 0 225
= 0 689
refl 395
law 5985
subst 5984 395 116 280 5986
refl 116
law 5988
subst 5983 116 395 5987 5989
= 5981 4160
= 0 290
refl 102
law 5993
subst 5992 102 20 280 5994
subst 5534 20 102 5995 5540
= 5981 0
+ 8 560
+ 0 5998
+ 395 102
+ 689 290
= 0 6001
= 6001 0
+ 8 225
+ 6004 5428
+ 20 224
+ 8 116
+ 6006 6007
= 6008 0
+ 8 561
spec 5833 0 5834
spec 35 560 6011
+ 225 5428
+ 8 6013
+ 224 6007
+ 20 6015
= 6016 28
= 6015 0
+ 0 275
+ 8 350
= 6020 11
refl 6019
law 6022
subst 6021 275 560 600 6023
+ 307 11
+ 8 310
= 6025 6026
all 6027
spec 37 225 280
spec 6028 0 6029
spec 5325 101 6030
subst 6018 6019 561 6024 6031
refl 6014
law 6033
subst 6017 6013 561 6032 6034
+ 6006 0
+ 20 301
= 6036 6037
= 246 5830
all 6039
spec 26 8 280
spec 6040 225 6041
spec 6038 5428 6042
subst 6009 6014 6010 6035 6043
subst 6009 6010 5999 6012 6044
+ 6004 102
+ 6006 290
= 6047 6036
refl 6046
law 6049
subst 6048 102 5428 5560 6050
+ 0 290
= 6001 6052
spec 583 8 584
refl 6000
law 6055
subst 6053 395 6004 6054 6056
subst 6003 6046 6005 6051 6057
subst 6003 6005 5999 6045 6058
subst 6002 6000 5999 6059 6056
+ 560 16
+ 566 5422
= 6062 0
+ 0 6004
+ 101 6064
+ 8 6006
+ 116 6066
= 6067 0
+ 101 6004
+ 0 6069
+ 116 6006
+ 8 6071
= 6072 11
+ 116 28
+ 20 117
= 6074 6075
spec 577 8 578
spec 6076 225 6077
refl 6070
law 6079
subst 6073 6069 5998 6078 6080
spec 573 6004 579
subst 6068 6070 5999 6081 6082
+ 225 16
+ 101 6084
+ 224 5422
+ 116 6086
= 6087 117
= 6086 0
+ 0 395
+ 8 689
= 6091 11
refl 6090
law 6093
subst 6092 395 6004 6054 6094
spec 5325 8 6030
subst 6089 6090 6064 6095 6096
refl 6085
law 6098
subst 6088 6084 6064 6097 6099
spec 591 16 595
subst 6063 6085 6065 6100 6101
subst 6063 6065 5999 6083 6102
+ 560 11
+ 566 21
= 6105 589
refl 6104
law 6107
subst 6106 11 16 5793 6108
+ 0 21
= 5981 6110
refl 5978
law 6112
subst 6111 275 560 600 6113
subst 5997 6104 6061 6109 6114
subst 5997 6061 5999 6103 6115
subst 5997 5999 6000 6060 6116
subst 5991 102 20 5996 6117
subst 5982 395 116 5990 6118
mp 5979 5980 6119
intro 6120
mp 5977 280 6121
intro 6122
gen 6123
mp 105 280 6124
intro 6125
dne 6126
mp 5973 280 6127
intro 6128
gen 6129
mp 120 280 6130
intro 6131
dne 6132
intro 6133
intro 6134
gen 6135
gen 6136
gen 6137
gen 6138
mp 134 5969 6139
intro 6140
= 117 20
imp 6142 83
all 6143
imp 6144 83
= 273 101
imp 6146 83
all 6147
imp 6148 83
= 571 20
spec 6147 11 280
+ 225 21
= 6152 0
= 6152 16
= 0 116
= 0 293
refl 290
law 6157
subst 6156 290 101 280 6158
refl 101
law 6160
subst 6155 101 290 6159 6161
+ 0 6007
+ 293 8
= 0 6164
= 6164 0
+ 6007 0
+ 20 225
+ 6168 8
= 6169 0
+ 8 5349
spec 35 116 6011
+ 20 395
= 6173 28
spec 5226 0 5227
refl 572
law 6176
subst 6174 117 5349 6175 6177
+ 6168 0
+ 20 273
= 6179 6180
spec 6040 116 6041
spec 6181 0 6182
subst 6170 572 6171 6178 6183
subst 6170 6171 6163 6172 6184
= 6164 16
spec 5226 8 5227
refl 3553
law 6188
subst 6186 290 6007 6187 6189
subst 6166 6167 6163 6185 6190
subst 6165 3553 6163 6191 6189
+ 116 16
+ 225 5422
= 6194 0
+ 8 293
= 6196 11
refl 6052
law 6198
subst 6197 290 6007 6187 6199
spec 5326 0 5327
spec 576 8 6201
subst 6195 6052 6163 6200 6202
= 6152 273
refl 571
law 6205
subst 6204 11 16 5793 6206
subst 6153 6193 6163 6203 6207
subst 6153 6163 3553 6192 6208
subst 6154 290 101 6162 6209
subst 6153 102 20 5996 6210
mp 6150 6151 6211
intro 6212
mp 6149 280 6213
intro 6214
gen 6215
mp 105 280 6216
intro 6217
dne 6218
mp 6145 280 6219
intro 6220
gen 6221
mp 105 280 6222
intro 6223
dne 6224
intro 6225
intro 6226
gen 6227
gen 6228
gen 6229
mp 115 6141 6230
intro 6231
= 2415 0
spec 95 1 280
= 1692 0
subst 6235 8 0 280 2417
mp 6233 6234 6236
intro 6237
intro 6238
gen 6239
gen 6240
mp 100 6232 6241
intro 6242
= 5399 152
spec 89 54 280
= 0 9
subst 6246 152 214 5417 5752
subst 5404 214 152 6247 5401
mp 6244 6245 6248
intro 6249
gen 6250
mp 92 6243 6251
intro 6252
spec 84 0 280
mp 6 6254 5384
intro 6255
gen 6256
mp 87 6253 6257
intro 6258
* 206 8
= 6260 0
* 0 21
* 8 206
= 6263 0
* 0 20
+ 6265 64
* 8 101
* 8 20
+ 6267 6268
= 6269 0
+ 70 64
+ 5186 6268
= 6272 5188
spec 66 0 280
spec 65 8 6274
refl 6271
law 6276
subst 6273 64 59 6275 6277
+ 0 6268
= 6269 6279
spec 65 20 6274
refl 6266
law 6282
subst 6280 6265 70 6281 6283
subst 6270 6271 77 6278 6284
* 8 102
+ 6267 59
= 6286 6287
spec 74 0 280
spec 73 20 6289
spec 6288 8 6290
subst 6264 6266 77 6285 6291
* 206 0
* 0 206
= 6293 6294
spec 66 21 280
spec 6295 0 6296
subst 6261 6262 77 6292 6297
gen 6298
gen 6299
gen 6300
mp 81 6259 6301
intro 6302
* 20 5763
* 20 152
+ 69 6305
= 6304 6306
imp 72 6307
all 6308
* 8 2
* 8 1
+ 59 6311
= 6310 6312
ind 72
* 20 2415
= 6315 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6319 6320
* 20 1
= 0 6322
mul0 8
law 6324
refl 6311
law 6326
subst 6323 6311 1 6325 6327
refl 6318
law 6329
subst 6321 1 6311 6328 6330
= 0 6319
add0 59
law 6333
subst 6332 6318 59 6334 6330
subst 6317 6318 6312 6331 6335
= 6315 70
refl 6310
law 6338
subst 6337 2 0 2060 6339
subst 6316 59 6312 6336 6340
mp 6313 6314 6341
* 101 5777
= 6343 0
* 20 12
* 101 4217
= 6346 0
+ 68 20
* 101 21
+ 6349 101
= 6350 0
+ 71 20
* 101 20
+ 6353 5186
+ 6354 101
= 6355 0
+ 70 20
+ 69 6357
+ 5186 101
+ 6353 6359
+ 6353 0
= 6360 6361
* 101 9
= 0 6363
mulS 20 0
law 6365
refl 6305
law 6367
subst 6364 6305 6357 6366 6368
refl 6358
law 6370
subst 6362 6357 6305 6369 6371
+ 6354 0
+ 6353 5188
= 6373 6374
* 116 101
+ 6376 8
+ 6377 0
+ 6376 11
= 6378 6379
all 6380
spec 26 69 280
spec 6381 70 6382
spec 6375 20 6383
subst 6356 6358 6306 6372 6384
= 6350 5428
refl 6348
law 6387
subst 6386 68 71 280 6388
subst 6351 6352 6306 6385 6389
mulS 20 11
law 6391
subst 6347 6348 6306 6390 6392
* 101 0
= 6343 6394
addS 8 0
law 6396
refl 6304
law 6398
subst 6395 5763 12 6397 6399
subst 6344 6345 6306 6393 6400
intro 6401
gen 6402
mp 6309 6342 6403
gen 6404
gen 6405
mp 75 6303 6406
intro 6407
* 8 152
* 152 8
= 6409 6410
imp 65 6411
all 6412
* 0 1
= 6414 51
ind 65
= 6311 0
= 0 751
refl 51
law 6419
subst 6418 51 1 1671 6420
mul0 0
law 6422
subst 6417 1 51 6421 6423
mp 6415 6416 6424
* 20 9
= 6426 0
+ 59 8
+ 69 20
= 6429 0
+ 64 8
* 9 20
= 0 6432
spec 62 0 280
spec 61 8 6434
refl 6410
law 6436
subst 6433 6410 6431 6435 6437
= 6429 45
refl 6428
law 6440
subst 6439 59 64 280 6441
subst 6430 6431 6410 6438 6442
mulS 8 0
law 6444
subst 6427 6428 6410 6443 6445
intro 6446
gen 6447
mp 6413 6425 6448
gen 6449
mp 67 6408 6450
intro 6451
* 9 152
+ 6409 152
= 6453 6454
imp 61 6455
all 6456
* 152 1
+ 6414 1
= 6458 6459
ind 61
* 9 1
= 6462 0
+ 6311 1
= 0 6464
add0 6414
law 6466
refl 6459
law 6468
subst 6465 6459 6414 6467 6469
= 0 6311
refl 6414
law 6472
subst 6471 6414 1 6423 6473
subst 2667 6414 6459 6470 6474
mul0 152
law 6476
subst 6463 1 6459 6475 6477
mp 6460 6461 6478
* 135 9
= 6480 0
+ 58 9
* 135 8
+ 6483 135
= 6484 0
+ 60 9
+ 69 8
+ 6487 135
= 6488 0
+ 60 8
s 6490
+ 6487 20
s 6492
= 6493 0
+ 6428 0
s 6495
+ 6429 8
s 6497
= 6498 0
+ 6428 152
+ 6429 9
= 6501 5765
= 0 6426
refl 6409
law 6504
subst 6503 6409 6428 6445 6505
refl 6500
law 6507
subst 6502 6428 6409 6506 6508
= 0 6501
addS 6428 0
law 6511
subst 6510 6500 6496 6512 6508
subst 6499 6500 6454 6509 6513
= 6493 152
+ 6487 0
+ 6320 8
= 6516 6517
+ 6353 8
+ 6519 0
+ 6361 8
= 6520 6521
all 6522
spec 32 59 280
spec 6523 0 6524
spec 6518 8 6525
refl 6491
law 6527
subst 6515 6490 6495 6526 6528
subst 6494 6496 6454 6514 6529
addS 60 8
law 6531
subst 6489 6491 6454 6530 6532
= 6484 5769
refl 6482
law 6535
subst 6534 58 60 280 6536
subst 6485 6486 6454 6533 6537
mulS 9 0
law 6539
subst 6481 6482 6454 6538 6540
intro 6541
gen 6542
mp 6457 6479 6543
gen 6544
mp 63 6452 6545
intro 6546
* 54 152
= 6548 152
imp 56 6549
all 6550
* 54 1
= 6552 1
ind 56
mul0 54
law 6555
mp 6553 6554 6556
* 54 9
= 6558 0
+ 740 54
= 6560 0
s 1043
+ 740 1
s 6563
= 6564 0
s 55
s 740
= 6567 152
refl 6566
law 6569
subst 6568 55 0 280 6570
= 6564 152
add0 55
law 6573
refl 6562
law 6575
subst 6572 1043 55 6574 6576
subst 6565 6566 152 6571 6577
addS 55 1
law 6579
subst 6561 6562 152 6578 6580
mulS 54 0
law 6582
subst 6559 1046 152 6581 6583
intro 6584
gen 6585
mp 6551 6557 6586
mp 57 6547 6587
intro 6588
* 1 152
= 6590 1
imp 52 6591
all 6592
* 1 1
= 6594 1
ind 52
mul0 1
law 6597
mp 6595 6596 6598
* 1 9
= 6600 0
+ 751 1
= 6602 0
add0 51
law 6604
subst 6603 51 1 280 6605
mulS 1 0
law 6607
subst 6601 1335 1 6606 6608
intro 6609
gen 6610
mp 6593 6599 6611
mp 53 6589 6612
intro 6613
= 102 28
= 101 20
imp 6615 6616
= 117 11
imp 6618 4419
all 6619
spec 43 20 280
spec 6620 8 6621
spec 6617 0 6622
= 5876 0
spec 17 8 5400
subst 6624 16 11 6625 280
subst 5025 45 11 6626 5919
mp 39 6623 6627
intro 6628
gen 6629
gen 6630
gen 6631
mp 50 6614 6632
intro 6633
+ 20 152
= 6635 5763
imp 6636 40
imp 41 6637
all 6638
= 2415 2
imp 6640 93
ind 41
subst 6235 2 0 2060 280
subst 205 2415 0 6643 5784
intro 6644
mp 6641 6642 6645
= 5871 12
inj 28 11
law 6648
+ 101 9
= 6650 0
subst 6651 5763 12 6397 280
= 0 6650
addS 20 0
law 6654
refl 6635
law 6656
subst 6653 6635 5871 6655 6657
subst 5874 6635 12 6652 6658
mp 6647 6649 6659
mp 39 280 6660
intro 6661
intro 6662
gen 6663
mp 6639 6646 6664
gen 6665
gen 6666
mp 44 6634 6667
intro 6668
+ 101 21
= 6670 0
+ 206 8
= 6672 0
+ 5422 0
+ 5423 0
+ 20 102
= 6675 6676
spec 6040 20 6041
spec 6677 0 6678
= 6672 16
spec 5887 8 5888
refl 22
law 6682
subst 6680 21 5422 6681 6683
subst 6673 6674 34 6679 6684
= 0 6672
+ 206 0
+ 101 28
= 6687 6688
= 3553 571
all 6690
spec 26 20 280
spec 6691 8 6692
spec 6689 0 6693
subst 6686 22 23 6694 6683
subst 6671 22 34 6685 6695
gen 6696
gen 6697
gen 6698
mp 38 6669 6699
intro 6700
+ 20 16
+ 124 20
= 0 6703
spec 6691 0 6692
spec 6039 8 6705
refl 29
law 6707
subst 6704 29 6702 6706 6708
= 6670 102
refl 23
law 6711
subst 6710 11 16 5793 6712
subst 6671 6702 29 6709 6713
subst 6673 23 29 6714 6694
gen 6715
gen 6716
gen 6717
mp 33 6701 6718
intro 6719
+ 21 152
+ 20 5763
= 6721 6722
imp 24 6723
all 6724
+ 11 1
+ 8 2
= 6726 6727
ind 24
+ 21 1
= 6730 0
= 21 28
= 0 2415
refl 2
law 6734
subst 6733 2 0 2060 6735
refl 11
law 6737
subst 6732 0 2 6736 6738
add0 11
law 6740
subst 6731 11 6727 6739 6741
mp 6728 6729 6742
+ 206 9
= 6744 0
s 22
s 6672
= 6747 0
s 23
s 6670
= 6750 0
= 4246 102
= 0 5777
subst 6753 5763 12 6397 5840
subst 6752 12 5763 6754 4774
addS 20 11
law 6756
subst 4302 4289 6749 6757 4774
subst 6751 4289 6722 6755 6758
= 6747 152
refl 6746
law 6761
subst 6760 22 23 280 6762
subst 6748 6749 6722 6759 6763
addS 21 0
law 6765
subst 6745 6746 6722 6764 6766
intro 6767
gen 6768
mp 6725 6743 6769
gen 6770
gen 6771
mp 27 6720 6772
intro 6773
+ 152 8
= 5763 6775
imp 17 6776
all 6777
= 2 5
ind 17
= 0 2409
refl 5
law 6782
subst 6781 5 0 5384 6783
subst 6233 0 5 6784 2060
mp 6779 6780 6785
s 16
+ 9 20
= 0 6788
spec 14 0 280
spec 13 8 6790
refl 6775
law 6792
subst 6789 6775 6787 6791 6793
= 4217 152
refl 12
law 6796
subst 6795 11 16 280 6797
subst 4414 6787 6775 6794 6798
subst 5778 12 6775 6799 6397
intro 6800
gen 6801
mp 6778 6786 6802
gen 6803
mp 19 6774 6804
intro 6805
+ 9 152
s 5763
= 6807 6808
imp 13 6809
all 6810
+ 152 1
= 6812 5405
ind 13
+ 9 1
= 6815 0
subst 5730 0 2 6736 5752
add0 152
law 6818
subst 6816 152 5405 6817 6819
mp 6813 6814 6820
+ 135 9
= 6822 0
s 10
s 5779
= 6825 0
s 12
s 4217
= 6828 152
refl 6827
law 6830
subst 6829 12 5763 6754 6831
= 6825 152
refl 6824
law 6834
subst 6833 10 12 280 6835
subst 6826 6827 6808 6832 6836
addS 9 0
law 6838
subst 6823 6824 6808 6837 6839
intro 6840
gen 6841
mp 6811 6821 6842
gen 6843
mp 15 6806 6844
intro 6845
+ 1 152
= 6847 152
imp 6 6848
all 6849
ind 6
mp 1191 6851 1700
+ 1 9
= 6853 0
s 5
s 2409
= 6856 152
refl 6855
law 6858
subst 6857 5 0 280 6859
addS 1 0
law 6861
subst 6854 6855 152 6860 6862
intro 6863
gen 6864
mp 6850 6852 6865
mp 7 6846 6866
intro 6867
gen 2060
mp 4 6868 6869"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n0 + n2) + n5) = (n1 + n2)) → False)) → False) → (((n0 + n2) + n4) = (n1 + n2))) → ((((∀ n5 : Nat, ((((n1 + n2) + n5) = (n0 + n2)) → False)) → False) → (n4 = 0)) → False)) → False) → (((n3 = n4) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((n2 + (n0 + n5)) = ((n0 + n2) + n5)))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (n3 = 0))) → ((((∃ n5 : Nat, (((n0 + n2) + n5) = (n1 + n2))) → (((n0 + n2) + n4) = (n1 + n2))) ∧ ((∃ n5 : Nat, (((n1 + n2) + n5) = (n0 + n2))) → (n4 = 0))) → ((n3 = n4) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) → ((n2 + (n0 + n5)) = ((n0 + n2) + n5)))))))))))) :=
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
