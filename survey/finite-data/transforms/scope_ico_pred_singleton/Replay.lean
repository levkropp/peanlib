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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
+ 1 10
v n2
= 11 12
imp 9 13
+ 4 2
= 15 1
imp 16 6
all 17
imp 18 6
= 10 0
imp 19 20
imp 21 6
imp 14 22
imp 23 6
+ 12 2
= 25 4
imp 26 6
all 27
imp 28 6
+ 10 2
= 30 12
imp 29 31
= 15 12
imp 33 6
all 34
imp 35 6
= 2 0
imp 36 37
imp 38 6
imp 32 39
imp 40 6
= 2 1
imp 9 42
imp 41 43
imp 24 44
all 45
all 46
all 47"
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
= 11 96
imp 188 83
all 189
imp 190 83
imp 183 191
all 192
all 193
all 194
= 10 20
imp 196 83
all 197
imp 198 83
imp 154 199
all 200
all 201
imp 166 83
imp 203 158
all 204
all 205
= 96 8
= 20 0
+ 96 20
= 209 11
imp 208 210
imp 207 211
all 212
all 213
all 214
all 215
+ 54 0
= 147 217
all 218
* 1 20
+ 220 0
= 8 221
imp 88 222
all 223
all 224
all 225
v n6
v n5
+ 227 228
= 229 20
+ 111 96
= 231 8
* 227 0
+ 233 111
* 228 0
+ 235 96
+ 234 236
+ 70 8
= 237 238
imp 232 239
imp 230 240
all 241
all 242
all 243
all 244
all 245
all 246
all 247
+ 54 8
= 249 20
= 0 54
imp 155 251
imp 250 252
all 253
all 254
all 255
+ 54 20
= 257 96
imp 175 251
imp 258 259
= 249 111
= 11 111
imp 262 251
imp 261 263
all 264
hyp
spec 255 20 266
spec 265 8 267
spec 260 0 268
mp 250 269 266
mp 155 270 266
intro 271
= 97 111
imp 273 83
all 274
imp 275 83
imp 276 175
imp 116 145
imp 278 83
imp 277 279
imp 280 83
imp 281 277
= 28 228
imp 283 83
all 284
imp 285 83
imp 286 262
+ 228 0
= 288 20
imp 289 83
all 290
imp 291 83
imp 292 145
imp 293 83
imp 287 294
imp 295 83
imp 296 287
all 297
spec 186 20 266
spec 298 8 299
spec 282 0 300
mp 183 301 266
mp 178 302 266
mp 155 272 303
intro 304
= 217 96
imp 306 83
all 307
imp 308 83
imp 309 250
= 97 54
imp 311 83
all 312
imp 313 83
= 8 1
imp 314 315
imp 316 83
imp 310 317
imp 318 83
= 217 111
imp 320 83
all 321
imp 322 83
imp 323 306
= 112 54
imp 325 83
all 326
imp 327 83
imp 328 145
imp 329 83
imp 324 330
imp 331 83
imp 262 83
all 333
imp 334 83
imp 332 335
= 11 228
imp 337 83
all 338
imp 339 83
imp 296 340
all 341
spec 194 20 266
spec 342 54 343
spec 336 8 344
mp 319 345 266
mp 178 305 346
intro 347
imp 332 324
spec 298 54 299
spec 349 8 350
mp 319 351 266
mp 309 352 266
mp 250 348 353
intro 354
intro 355
intro 356
gen 357
gen 358
gen 359
intro 360
= 217 8
imp 362 83
all 363
imp 364 83
= 11 54
imp 366 83
all 367
imp 368 83
spec 173 0 266
spec 172 54 370
s 54
+ 372 0
= 373 8
imp 374 83
all 375
imp 376 83
imp 377 83
imp 378 369
spec 205 54 266
spec 379 0 380
+ 257 96
+ 382 8
s 383
+ 384 0
= 385 383
imp 386 83
all 387
imp 388 83
+ 249 20
+ 390 0
spec 143 391 266
+ 96 21
+ 393 372
+ 394 0
= 395 383
imp 396 83
all 397
imp 398 83
= 385 394
imp 400 83
all 401
imp 402 83
+ 54 96
+ 404 111
+ 405 20
s 406
+ 407 0
+ 111 209
+ 409 372
= 408 410
imp 411 83
all 412
imp 413 83
+ 410 0
= 415 8
imp 416 83
all 417
imp 418 83
= 408 8
imp 420 83
all 421
imp 422 83
imp 419 423
imp 414 424
+ 54 111
+ 426 228
+ 427 96
s 428
+ 429 0
= 430 20
imp 431 83
all 432
imp 433 83
= 430 8
imp 435 83
all 436
imp 437 83
imp 92 438
imp 434 439
all 440
+ 23 372
s 391
spec 109 443 266
spec 441 442 444
spec 425 391 445
+ 443 1
= 447 442
spec 401 1 266
+ 384 1
= 450 0
* 54 8
* 54 20
+ 453 372
+ 452 454
+ 55 455
= 0 394
= 394 0
+ 453 1
+ 452 459
+ 55 460
* 1 8
+ 220 372
+ 462 463
+ 51 464
+ 461 465
+ 460 464
= 467 455
+ 54 1
= 469 54
* 54 96
+ 471 1
+ 453 472
* 1 96
+ 474 372
+ 220 475
+ 473 476
+ 471 372
+ 453 478
= 477 479
+ 55 473
+ 51 476
+ 481 482
+ 55 479
= 483 484
imp 480 485
imp 470 486
* 54 111
+ 488 1
+ 471 489
* 1 111
+ 491 372
+ 474 492
+ 490 493
= 494 8
+ 55 490
+ 51 493
+ 496 497
+ 55 8
= 498 499
imp 495 500
imp 470 501
all 502
= 469 20
* 54 228
+ 505 1
+ 488 506
* 1 228
+ 508 372
+ 491 509
+ 507 510
= 511 8
+ 55 507
+ 51 510
+ 513 514
= 515 238
imp 512 516
imp 504 517
all 518
all 519
* 54 227
+ 521 1
+ 505 522
+ 523 96
= 524 8
+ 55 523
+ 51 96
+ 526 527
= 528 238
imp 525 529
imp 504 530
all 531
all 532
all 533
+ 55 111
+ 535 527
= 536 238
imp 232 537
imp 504 538
all 539
all 540
all 541
all 542
+ 54 228
= 544 20
+ 535 236
= 546 238
imp 232 547
imp 545 548
all 549
all 550
all 551
all 552
all 553
spec 247 54 266
spec 554 1 555
spec 543 460 556
spec 534 464 557
spec 520 54 558
spec 503 455 559
spec 487 0 560
spec 3 54 266
mp 470 561 562
+ 459 463
= 564 454
+ 472 475
= 566 478
+ 55 472
+ 51 475
+ 568 569
+ 55 478
= 570 571
imp 567 572
imp 470 573
+ 489 492
= 575 8
+ 55 489
+ 51 492
+ 577 578
= 579 499
imp 576 580
imp 470 581
all 582
+ 506 509
= 584 8
+ 55 506
+ 51 509
+ 586 587
= 588 238
imp 585 589
imp 504 590
all 591
all 592
+ 522 96
= 594 8
+ 55 522
+ 596 527
= 597 238
imp 595 598
imp 504 599
all 600
all 601
all 602
spec 543 459 556
spec 603 463 604
spec 593 54 605
spec 583 454 606
spec 574 8 607
mp 470 608 562
+ 1 372
= 610 372
+ 55 1
+ 51 372
+ 612 613
+ 55 372
= 614 615
imp 611 616
imp 470 617
= 610 8
= 614 499
imp 619 620
imp 470 621
all 622
= 614 238
imp 619 624
imp 504 625
all 626
all 627
+ 1 96
= 629 8
+ 612 527
= 631 238
imp 630 632
imp 504 633
all 634
all 635
all 636
spec 543 1 556
spec 637 372 638
spec 628 54 639
spec 623 372 640
spec 618 20 641
mp 470 642 562
spec 6 372 266
mp 611 643 644
mp 565 609 645
mp 468 563 646
= 372 465
= 23 461
+ 452 473
= 393 650
= 372 0
+ 650 0
= 394 653
imp 652 654
imp 651 655
= 409 8
= 410 11
imp 652 658
imp 657 659
all 660
+ 228 231
= 662 8
+ 662 20
= 664 11
imp 208 665
imp 663 666
all 667
all 668
spec 215 23 266
spec 669 372 670
spec 661 461 671
spec 656 465 672
= 393 0
+ 462 459
+ 51 675
+ 220 1
+ 452 677
+ 55 678
+ 676 679
+ 675 678
= 681 460
+ 1 54
= 683 54
+ 220 472
+ 474 1
+ 453 686
+ 685 687
= 688 473
+ 51 685
+ 55 687
+ 690 691
= 692 481
imp 689 693
imp 684 694
+ 474 489
+ 491 1
+ 471 697
+ 696 698
= 699 8
+ 51 696
+ 55 698
+ 701 702
= 703 499
imp 700 704
imp 684 705
all 706
= 683 20
+ 491 506
+ 508 1
+ 488 710
+ 709 711
= 712 8
+ 51 709
+ 55 711
+ 714 715
= 716 238
imp 713 717
imp 708 718
all 719
all 720
+ 508 522
+ 722 96
= 723 8
+ 51 722
+ 55 96
+ 725 726
= 727 238
imp 724 728
imp 708 729
all 730
all 731
all 732
+ 51 111
+ 734 726
= 735 238
imp 232 736
imp 708 737
all 738
all 739
all 740
all 741
+ 1 228
= 743 20
+ 734 236
= 745 238
imp 232 746
imp 744 747
all 748
all 749
all 750
all 751
all 752
spec 247 1 266
spec 753 54 754
spec 742 675 755
spec 733 678 756
spec 721 54 757
spec 707 460 758
spec 695 0 759
spec 6 54 266
mp 684 760 761
+ 459 677
= 763 459
+ 472 686
= 765 472
+ 51 472
+ 55 686
+ 767 768
= 769 568
imp 766 770
imp 684 771
+ 489 697
= 773 8
+ 51 489
+ 55 697
+ 775 776
= 777 499
imp 774 778
imp 684 779
all 780
+ 506 710
= 782 8
+ 51 506
+ 55 710
+ 784 785
= 786 238
imp 783 787
imp 708 788
all 789
all 790
+ 51 522
+ 792 726
= 793 238
imp 595 794
imp 708 795
all 796
all 797
all 798
spec 742 459 755
spec 799 677 800
spec 791 54 801
spec 781 459 802
spec 772 8 803
mp 684 804 761
+ 1 1
= 806 1
+ 51 1
+ 612 808
= 809 612
imp 807 810
imp 470 811
= 806 8
= 809 499
imp 813 814
imp 470 815
all 816
= 809 238
imp 813 818
imp 504 819
all 820
all 821
spec 637 1 638
spec 822 54 823
spec 817 1 824
spec 812 20 825
mp 470 826 562
spec 3 1 266
mp 807 827 828
mp 764 805 829
mp 682 762 830
= 11 679
= 20 676
+ 462 685
= 96 834
= 21 0
+ 834 0
= 393 837
imp 836 838
imp 835 839
= 111 8
= 209 0
= 409 11
imp 842 843
imp 841 844
all 845
= 228 8
+ 228 20
= 848 11
imp 208 849
imp 847 850
all 851
all 852
spec 215 20 266
spec 853 11 854
spec 846 676 855
spec 840 679 856
= 0 834
= 834 0
+ 1 20
spec 6 20 266
+ 1 675
+ 1 685
= 863 5
= 685 0
+ 1 459
+ 1 472
= 867 5
= 472 0
+ 20 1
add0 20
law 871
= 472 2
spec 56 20 266
refl 459
law 875
subst 873 453 20 874 876
subst 869 870 20 872 877
refl 866
law 879
subst 868 459 20 878 880
+ 0 472
= 685 882
spec 52 8 266
refl 675
law 885
subst 883 462 1 884 886
subst 865 866 860 881 887
subst 865 860 20 861 888
refl 862
law 890
subst 864 675 20 889 891
+ 0 685
= 834 893
spec 52 0 266
refl 676
law 896
subst 894 51 1 895 897
subst 859 862 860 892 898
subst 859 860 20 861 899
subst 858 676 20 900 897
mp 833 857 901
+ 51 678
+ 462 677
+ 55 904
+ 903 905
+ 678 904
= 907 678
+ 220 686
+ 687 909
= 910 687
+ 51 687
+ 55 909
+ 912 913
= 914 691
imp 911 915
imp 684 916
+ 474 697
+ 698 918
= 919 8
+ 51 698
+ 55 918
+ 921 922
= 923 499
imp 920 924
imp 684 925
all 926
+ 491 710
+ 711 928
= 929 8
+ 51 711
+ 55 928
+ 931 932
= 933 238
imp 930 934
imp 708 935
all 936
all 937
* 1 227
+ 939 1
+ 505 940
+ 941 96
= 942 8
+ 51 941
+ 944 726
= 945 238
imp 943 946
imp 708 947
all 948
all 949
all 950
spec 742 678 755
spec 951 904 952
spec 938 54 953
spec 927 678 954
spec 917 0 955
mp 684 956 761
+ 677 677
= 958 677
+ 686 686
= 960 686
+ 51 686
+ 768 962
= 963 768
imp 961 964
imp 470 965
+ 697 697
= 967 8
+ 51 697
+ 776 969
= 970 499
imp 968 971
imp 470 972
all 973
+ 710 710
= 975 8
+ 51 710
+ 785 977
= 978 238
imp 976 979
imp 504 980
all 981
all 982
+ 940 96
= 984 8
+ 55 940
+ 986 527
= 987 238
imp 985 988
imp 504 989
all 990
all 991
all 992
spec 543 677 556
spec 993 677 994
spec 983 54 995
spec 974 677 996
spec 966 8 997
mp 470 998 562
+ 808 808
= 1000 808
imp 807 1001
imp 807 1002
+ 51 8
= 1000 1004
imp 813 1005
imp 807 1006
all 1007
= 806 20
= 1000 238
imp 813 1010
imp 1009 1011
all 1012
all 1013
+ 808 527
= 1015 238
imp 630 1016
imp 1009 1017
all 1018
all 1019
all 1020
+ 734 527
= 1022 238
imp 232 1023
imp 1009 1024
all 1025
all 1026
all 1027
all 1028
spec 753 1 754
spec 1029 1 1030
spec 1021 1 1031
spec 1014 1 1032
spec 1008 1 1033
spec 1003 20 1034
mp 807 1035 828
mp 807 1036 828
mp 959 999 1037
mp 908 957 1038
= 0 905
= 8 903
+ 462 687
= 20 1042
+ 1042 0
= 21 1044
imp 88 1045
imp 1043 1046
= 117 11
imp 208 1048
imp 841 1049
all 1050
all 1051
spec 215 8 266
spec 1052 0 1053
spec 213 903 1054
spec 1047 905 1055
= 0 1042
= 1042 0
+ 1 8
spec 6 8 266
+ 1 678
+ 1 687
= 1062 5
= 687 0
+ 8 1
add0 8
law 1066
+ 8 677
+ 20 686
= 1069 28
= 686 0
add0 1
law 1072
= 686 2
spec 52 20 266
refl 677
law 1076
subst 1074 220 1 1075 1077
subst 1071 806 1 1073 1078
refl 1068
law 1080
subst 1070 677 1 1079 1081
+ 0 686
= 687 1083
spec 56 8 266
refl 678
law 1086
subst 1084 452 8 1085 1087
subst 1064 1068 1065 1082 1088
subst 1064 1065 8 1067 1089
refl 1061
law 1091
subst 1063 678 8 1090 1092
+ 0 687
= 1042 1094
refl 903
law 1096
subst 1095 51 1 895 1097
subst 1058 1061 1059 1093 1098
subst 1058 1059 8 1060 1099
subst 1057 903 8 1100 1097
mp 1041 1056 1101
+ 452 909
= 0 1103
= 1103 0
add0 0
law 1106
+ 0 904
+ 8 909
= 1109 11
= 909 0
+ 1 677
+ 1 686
= 1113 5
refl 1112
law 1115
subst 1114 677 1 1079 1116
= 909 1083
refl 904
law 1119
subst 1118 462 1 884 1120
subst 1111 1112 806 1117 1121
subst 1111 806 1 1073 1122
refl 1108
law 1124
subst 1110 904 1 1123 1125
+ 0 909
= 1103 1127
spec 56 0 266
refl 905
law 1130
subst 1128 55 0 1129 1131
subst 1105 1108 2 1126 1132
subst 1105 2 0 1107 1133
subst 1104 905 0 1134 1131
mp 1040 1102 1135
subst 836 906 679 1039 1136
mp 832 902 1137
subst 674 680 461 831 1138
mp 649 673 1139
+ 54 54
= 1141 0
+ 220 54
+ 462 1143
+ 51 1144
+ 1145 1145
+ 1144 1144
= 1147 464
+ 474 54
+ 220 1149
+ 1150 1150
= 1151 476
+ 51 1150
+ 1153 1153
= 1154 482
imp 1152 1155
imp 807 1156
+ 491 54
+ 474 1158
+ 1159 1159
= 1160 8
+ 51 1159
+ 1162 1162
= 1163 1004
imp 1161 1164
imp 807 1165
all 1166
+ 508 54
+ 491 1168
+ 1169 1169
= 1170 8
+ 51 1169
+ 1172 1172
= 1173 238
imp 1171 1174
imp 1009 1175
all 1176
all 1177
+ 939 54
+ 508 1179
+ 1180 96
= 1181 8
+ 51 1180
+ 1183 527
= 1184 238
imp 1182 1185
imp 1009 1186
all 1187
all 1188
all 1189
spec 1029 1144 1030
spec 1190 1144 1191
spec 1178 1 1192
spec 1167 464 1193
spec 1157 0 1194
mp 807 1195 828
+ 1143 1143
= 1197 463
+ 1149 1149
= 1199 475
+ 51 1149
+ 1201 1201
= 1202 569
imp 1200 1203
imp 807 1204
+ 1158 1158
= 1206 8
+ 51 1158
+ 1208 1208
= 1209 1004
imp 1207 1210
imp 807 1211
all 1212
+ 1168 1168
= 1214 8
+ 51 1168
+ 1216 1216
= 1217 238
imp 1215 1218
imp 1009 1219
all 1220
all 1221
+ 1179 96
= 1223 8
+ 51 1179
+ 1225 527
= 1226 238
imp 1224 1227
imp 1009 1228
all 1229
all 1230
all 1231
spec 1029 1143 1030
spec 1232 1143 1233
spec 1222 1 1234
spec 1213 463 1235
spec 1205 8 1236
mp 807 1237 828
= 1141 372
+ 51 54
+ 1240 1240
= 1241 613
imp 1239 1242
imp 807 1243
= 1141 8
= 1241 1004
imp 1245 1246
imp 807 1247
all 1248
= 1241 238
imp 1245 1250
imp 1009 1251
all 1252
all 1253
= 404 8
+ 1240 527
= 1256 238
imp 1255 1257
imp 1009 1258
all 1259
all 1260
all 1261
spec 1029 54 1030
spec 1262 54 1263
spec 1254 1 1264
spec 1249 372 1265
spec 1244 20 1266
mp 807 1267 828
s 469
= 1269 147
refl 1269
law 1271
subst 1270 469 54 562 1272
addS 54 1
law 1274
subst 1142 1269 372 1273 1275
mp 1239 1268 1276
mp 1198 1238 1277
mp 1148 1196 1278
= 54 1145
+ 462 1150
= 54 1281
= 54 0
+ 1281 0
= 1141 1284
imp 1283 1285
imp 1282 1286
= 54 8
= 1141 11
imp 1283 1289
imp 1288 1290
all 1291
= 257 11
imp 208 1293
imp 1288 1294
all 1295
all 1296
spec 215 54 266
spec 1297 54 1298
spec 1292 1145 1299
spec 1287 1145 1300
= 54 1144
+ 462 0
= 54 1303
imp 1283 1304
spec 225 0 266
spec 224 54 1306
spec 1305 1144 1307
= 54 1143
= 54 221
imp 1283 1310
+ 474 0
= 8 1312
imp 88 1313
all 1314
spec 225 8 266
spec 1315 54 1316
spec 1311 1143 1317
= 54 54
= 54 1312
imp 1283 1320
+ 491 0
= 8 1322
imp 88 1323
all 1324
spec 225 20 266
spec 1325 54 1326
spec 1321 54 1327
refl 54
law 1329
mp 1319 1328 1330
mp 1309 1318 1331
mp 1302 1308 1332
mp 1280 1301 1333
mp 1280 1334 1333
subst 1142 1146 465 1279 1335
spec 218 54 266
subst 652 1141 465 1336 1337
mp 648 1140 1338
subst 458 466 456 647 1339
refl 442
law 1341
subst 457 442 456 1340 1342
+ 51 904
+ 456 1344
+ 455 904
= 1346 455
+ 479 909
= 1348 479
+ 51 909
+ 484 1350
= 1351 484
imp 1349 1352
imp 470 1353
+ 488 372
+ 471 1355
+ 1356 918
= 1357 8
+ 55 1356
+ 51 918
+ 1359 1360
= 1361 499
imp 1358 1362
imp 470 1363
all 1364
+ 505 372
+ 488 1366
+ 1367 928
= 1368 8
+ 55 1367
+ 51 928
+ 1370 1371
= 1372 238
imp 1369 1373
imp 504 1374
all 1375
all 1376
+ 521 372
+ 505 1378
+ 1379 96
= 1380 8
+ 55 1379
+ 1382 527
= 1383 238
imp 1381 1384
imp 504 1385
all 1386
all 1387
all 1388
spec 543 455 556
spec 1389 904 1390
spec 1377 54 1391
spec 1365 455 1392
spec 1354 0 1393
mp 470 1394 562
+ 454 677
= 1396 454
+ 478 686
= 1398 478
+ 571 962
= 1400 571
imp 1399 1401
imp 470 1402
+ 1355 697
= 1404 8
+ 55 1355
+ 1406 969
= 1407 499
imp 1405 1408
imp 470 1409
all 1410
+ 1366 710
= 1412 8
+ 55 1366
+ 1414 977
= 1415 238
imp 1413 1416
imp 504 1417
all 1418
all 1419
+ 1378 96
= 1421 8
+ 55 1378
+ 1423 527
= 1424 238
imp 1422 1425
imp 504 1426
all 1427
all 1428
all 1429
spec 543 454 556
spec 1430 677 1431
spec 1420 54 1432
spec 1411 454 1433
spec 1403 8 1434
mp 470 1435 562
+ 372 1
= 1437 372
+ 615 808
= 1439 615
imp 1438 1440
imp 470 1441
= 1437 8
= 1439 499
imp 1443 1444
imp 470 1445
all 1446
= 1439 238
imp 1443 1448
imp 504 1449
all 1450
all 1451
+ 372 96
= 1453 8
+ 615 527
= 1455 238
imp 1454 1456
imp 504 1457
all 1458
all 1459
all 1460
spec 543 372 556
spec 1461 1 1462
spec 1452 54 1463
spec 1447 372 1464
spec 1442 20 1465
mp 470 1466 562
spec 3 372 266
mp 1438 1467 1468
mp 1397 1436 1469
mp 1347 1395 1470
= 1 1344
= 443 456
+ 452 479
= 384 1474
= 1 0
+ 1474 0
= 450 1477
imp 1476 1478
imp 1475 1479
= 407 8
+ 407 1
= 1482 11
imp 1476 1483
imp 1481 1484
all 1485
= 429 8
+ 429 20
= 1488 11
imp 208 1489
imp 1487 1490
all 1491
all 1492
spec 215 443 266
spec 1493 1 1494
spec 1486 456 1495
spec 1480 1344 1496
= 384 0
+ 54 391
+ 54 383
= 1500 0
+ 453 54
+ 452 1502
+ 55 1503
+ 1145 1504
+ 1144 1503
= 1506 455
+ 471 54
+ 453 1508
+ 1150 1509
= 1510 479
+ 55 1509
+ 1153 1512
= 1513 484
imp 1511 1514
imp 684 1515
+ 488 54
+ 471 1517
+ 1159 1518
= 1519 8
+ 55 1518
+ 1162 1521
= 1522 499
imp 1520 1523
imp 684 1524
all 1525
+ 505 54
+ 488 1527
+ 1169 1528
= 1529 8
+ 55 1528
+ 1172 1531
= 1532 238
imp 1530 1533
imp 708 1534
all 1535
all 1536
+ 1183 726
= 1538 238
imp 1182 1539
imp 708 1540
all 1541
all 1542
all 1543
spec 742 1144 755
spec 1544 1503 1545
spec 1537 54 1546
spec 1526 455 1547
spec 1516 0 1548
mp 684 1549 761
+ 1143 1502
= 1551 454
+ 1149 1508
= 1553 478
+ 55 1508
+ 1201 1555
= 1556 571
imp 1554 1557
imp 684 1558
+ 1158 1517
= 1560 8
+ 55 1517
+ 1208 1562
= 1563 499
imp 1561 1564
imp 684 1565
all 1566
+ 1168 1527
= 1568 8
+ 55 1527
+ 1216 1570
= 1571 238
imp 1569 1572
imp 708 1573
all 1574
all 1575
+ 1225 726
= 1577 238
imp 1224 1578
imp 708 1579
all 1580
all 1581
all 1582
spec 742 1143 755
spec 1583 1502 1584
spec 1576 54 1585
spec 1567 454 1586
spec 1559 8 1587
mp 684 1588 761
+ 55 54
+ 1240 1590
= 1591 615
imp 1239 1592
imp 684 1593
= 1591 499
imp 1245 1595
imp 684 1596
all 1597
= 1591 238
imp 1245 1599
imp 708 1600
all 1601
all 1602
+ 1240 726
= 1604 238
imp 1255 1605
imp 708 1606
all 1607
all 1608
all 1609
spec 742 54 755
spec 1610 54 1611
spec 1603 54 1612
spec 1598 372 1613
spec 1594 20 1614
mp 684 1615 761
mp 1239 1616 1276
mp 1552 1589 1617
mp 1507 1550 1618
= 391 1504
= 383 0
= 1500 1284
imp 1621 1622
imp 1282 1623
= 406 0
+ 54 406
= 1626 11
imp 1625 1627
imp 1288 1628
all 1629
spec 1297 391 1298
spec 1630 1145 1631
spec 1624 1504 1632
mp 1280 1633 1333
+ 51 1503
+ 1635 905
+ 1503 904
= 1637 1503
+ 1509 909
= 1639 1509
+ 51 1509
+ 1641 913
= 1642 1512
imp 1640 1643
imp 684 1644
+ 1518 918
= 1646 8
+ 51 1518
+ 1648 922
= 1649 499
imp 1647 1650
imp 684 1651
all 1652
+ 1528 928
= 1654 8
+ 51 1528
+ 1656 932
= 1657 238
imp 1655 1658
imp 708 1659
all 1660
all 1661
+ 521 54
+ 505 1663
+ 1664 96
= 1665 8
+ 51 1664
+ 1667 726
= 1668 238
imp 1666 1669
imp 708 1670
all 1671
all 1672
all 1673
spec 742 1503 755
spec 1674 904 1675
spec 1662 54 1676
spec 1653 1503 1677
spec 1645 0 1678
mp 684 1679 761
+ 1502 677
= 1681 1502
+ 1508 686
= 1683 1508
+ 1555 962
= 1685 1555
imp 1684 1686
imp 470 1687
+ 1517 697
= 1689 8
+ 1562 969
= 1691 499
imp 1690 1692
imp 470 1693
all 1694
+ 1527 710
= 1696 8
+ 1570 977
= 1698 238
imp 1697 1699
imp 504 1700
all 1701
all 1702
+ 1663 96
= 1704 8
+ 55 1663
+ 1706 527
= 1707 238
imp 1705 1708
imp 504 1709
all 1710
all 1711
all 1712
spec 543 1502 556
spec 1713 677 1714
spec 1703 54 1715
spec 1695 1502 1716
spec 1688 8 1717
mp 470 1718 562
+ 1590 808
= 1720 1590
imp 470 1721
imp 470 1722
= 469 8
= 1720 499
imp 1724 1725
imp 470 1726
all 1727
= 1720 238
imp 1724 1729
imp 504 1730
all 1731
all 1732
+ 1590 527
= 1734 238
imp 1255 1735
imp 504 1736
all 1737
all 1738
all 1739
spec 543 54 556
spec 1740 1 1741
spec 1733 54 1742
spec 1728 54 1743
spec 1723 20 1744
mp 470 1745 562
mp 470 1746 562
mp 1682 1719 1747
mp 1638 1680 1748
= 390 1635
+ 462 1509
= 382 1751
+ 1751 0
= 383 1753
imp 88 1754
imp 1752 1755
= 405 8
= 406 11
imp 208 1758
imp 1757 1759
all 1760
= 427 8
+ 427 20
= 1763 11
imp 208 1764
imp 1762 1765
all 1766
all 1767
spec 215 390 266
spec 1768 0 1769
spec 1761 1635 1770
spec 1756 905 1771
= 382 0
+ 452 1143
+ 51 1774
+ 1775 676
+ 1774 675
= 1777 1503
+ 453 1149
+ 1779 685
= 1780 1509
+ 51 1779
+ 1782 690
= 1783 1641
imp 1781 1784
imp 807 1785
+ 471 1158
+ 1787 696
= 1788 8
+ 51 1787
+ 1790 701
= 1791 1004
imp 1789 1792
imp 807 1793
all 1794
+ 488 1168
+ 1796 709
= 1797 8
+ 51 1796
+ 1799 714
= 1800 238
imp 1798 1801
imp 1009 1802
all 1803
all 1804
+ 505 1179
+ 1806 96
= 1807 8
+ 51 1806
+ 1809 527
= 1810 238
imp 1808 1811
imp 1009 1812
all 1813
all 1814
all 1815
spec 1029 1774 1030
spec 1816 675 1817
spec 1805 1 1818
spec 1795 1503 1819
spec 1786 0 1820
mp 807 1821 828
+ 1143 459
= 1823 1502
+ 1149 472
= 1825 1508
+ 55 1149
+ 1827 767
= 1828 1555
imp 1826 1829
imp 470 1830
+ 1158 489
= 1832 8
+ 55 1158
+ 1834 775
= 1835 499
imp 1833 1836
imp 470 1837
all 1838
+ 1168 506
= 1840 8
+ 55 1168
+ 1842 784
= 1843 238
imp 1841 1844
imp 504 1845
all 1846
all 1847
+ 55 1179
+ 1849 527
= 1850 238
imp 1224 1851
imp 504 1852
all 1853
all 1854
all 1855
spec 543 1143 556
spec 1856 459 1857
spec 1848 54 1858
spec 1839 1502 1859
spec 1831 8 1860
mp 470 1861 562
+ 1240 612
= 1863 1590
imp 470 1864
imp 684 1865
= 1863 499
imp 1724 1867
imp 684 1868
all 1869
= 1863 238
imp 1724 1871
imp 708 1872
all 1873
all 1874
spec 1610 1 1611
spec 1875 54 1876
spec 1870 54 1877
spec 1866 20 1878
mp 684 1879 761
mp 470 1880 562
mp 1824 1862 1881
mp 1778 1822 1882
= 249 1775
+ 462 1779
= 257 1885
= 96 0
+ 1885 0
= 382 1888
imp 1887 1889
imp 1886 1890
= 111 0
= 405 11
imp 1892 1893
imp 1255 1894
all 1895
= 426 8
+ 426 20
= 1898 11
imp 208 1899
imp 1897 1900
all 1901
all 1902
spec 215 249 266
spec 1903 20 1904
spec 1896 1775 1905
spec 1891 676 1906
= 257 0
+ 1145 903
+ 1144 678
= 1910 1774
+ 1150 687
= 1912 1779
+ 1153 912
= 1914 1782
imp 1913 1915
imp 807 1916
+ 1159 698
= 1918 8
+ 1162 921
= 1920 1004
imp 1919 1921
imp 807 1922
all 1923
+ 1169 711
= 1925 8
+ 1172 931
= 1927 238
imp 1926 1928
imp 1009 1929
all 1930
all 1931
spec 1190 678 1191
spec 1932 1 1933
spec 1924 1774 1934
spec 1917 0 1935
mp 807 1936 828
+ 1143 677
= 1938 1143
+ 1149 686
= 1940 1149
+ 1201 768
= 1942 1827
imp 1941 1943
imp 684 1944
+ 1158 697
= 1946 8
+ 1208 776
= 1948 499
imp 1947 1949
imp 684 1950
all 1951
+ 1168 710
= 1953 8
+ 1216 785
= 1955 238
imp 1954 1956
imp 708 1957
all 1958
all 1959
spec 1583 677 1584
spec 1960 54 1961
spec 1952 1143 1962
spec 1945 8 1963
mp 684 1964 761
+ 1240 808
= 1966 1240
imp 470 1967
imp 807 1968
= 1966 1004
imp 1724 1970
imp 807 1971
all 1972
= 1966 238
imp 1724 1974
imp 1009 1975
all 1976
all 1977
spec 1262 1 1263
spec 1978 1 1979
spec 1973 54 1980
spec 1969 20 1981
mp 807 1982 828
mp 470 1983 562
mp 1939 1965 1984
mp 1911 1937 1985
= 257 1284
imp 208 1987
imp 1282 1988
= 404 11
imp 1887 1990
imp 1288 1991
all 1992
spec 1297 8 1298
spec 1993 1145 1994
spec 1989 903 1995
mp 1280 1996 1333
mp 1041 1997 1101
subst 1908 1909 1775 1986 1998
mp 1884 1907 1999
mp 833 2000 901
subst 1773 1776 1635 1883 2001
mp 1750 1772 2002
mp 1040 2003 1135
subst 1621 1636 1504 1749 2004
mp 1620 1634 2005
subst 1501 1505 456 1619 2006
spec 218 391 266
subst 1498 1499 456 2007 2008
mp 1473 1497 2009
= 1 904
= 1 1303
imp 1476 2012
spec 224 1 1306
spec 2013 904 2014
= 1 677
= 1 221
imp 1476 2017
spec 1315 1 1316
spec 2018 677 2019
= 1 1
= 1 1312
imp 1476 2022
spec 1325 1 1326
spec 2023 1 2024
refl 1
law 2026
mp 2021 2025 2027
mp 2016 2020 2028
mp 2011 2015 2029
mp 1472 2010 2030
subst 451 1345 456 1471 2031
subst 451 456 442 1343 2032
mp 448 449 2033
intro 2034
mp 403 446 2035
+ 393 0
= 2037 382
imp 2038 83
all 2039
imp 2040 83
+ 409 0
= 2042 405
imp 2043 83
all 2044
imp 2045 83
+ 405 8
= 415 2047
imp 2048 83
all 2049
imp 2050 83
imp 377 2051
imp 2046 2052
+ 662 0
= 2054 427
imp 2055 83
all 2056
imp 2057 83
+ 664 0
+ 427 8
= 2059 2060
imp 2061 83
all 2062
imp 2063 83
imp 92 2064
imp 2058 2065
all 2066
+ 228 111
+ 227 2068
+ 2069 0
= 2070 96
imp 2071 83
all 2072
imp 2073 83
+ 2069 20
+ 2075 0
= 2076 119
imp 2077 83
all 2078
imp 2079 83
imp 92 2080
imp 2074 2081
all 2082
all 2083
spec 128 23 266
spec 2084 390 2085
spec 2067 372 2086
spec 2053 0 2087
= 22 96
imp 2089 83
all 2090
imp 2091 83
= 97 257
imp 2093 83
all 2094
imp 2095 83
= 112 404
imp 2097 83
all 2098
imp 2099 83
+ 209 0
= 2101 8
imp 2102 83
all 2103
imp 2104 83
+ 404 8
= 2042 2106
imp 2107 83
all 2108
imp 2109 83
imp 2105 2110
imp 2100 2111
= 288 426
imp 2113 83
all 2114
imp 2115 83
+ 848 0
+ 426 8
= 2117 2118
imp 2119 83
all 2120
imp 2121 83
imp 92 2122
imp 2116 2123
all 2124
+ 227 0
= 2126 96
imp 2127 83
all 2128
imp 2129 83
+ 227 20
+ 2131 0
= 2132 119
imp 2133 83
all 2134
imp 2135 83
imp 92 2136
imp 2130 2137
all 2138
all 2139
spec 128 20 266
spec 2140 249 2141
spec 2125 11 2142
spec 2112 20 2143
= 20 249
= 112 8
imp 2146 83
all 2147
imp 2148 83
imp 1887 2149
spec 94 20 266
spec 2150 249 2151
= 0 257
refl 249
law 2154
subst 2153 249 20 266 2155
mp 2145 2152 2156
mp 2096 2144 2157
imp 836 2105
spec 94 11 266
spec 2159 20 2160
mp 155 2161 266
mp 2092 2158 2162
mp 2041 2088 2163
mp 377 2164 266
mp 399 2036 2165
mp 389 392 2166
intro 2167
mp 378 381 2168
mp 369 371 2169
= 10 54
imp 2171 83
all 2172
imp 2173 83
imp 2174 83
spec 205 0 266
spec 204 54 2176
+ 393 54
s 2178
+ 2179 0
= 2180 2178
imp 2181 83
all 2182
imp 2183 83
+ 23 54
spec 143 2185 266
+ 382 9
+ 2187 0
= 2188 2178
imp 2189 83
all 2190
imp 2191 83
= 2180 2187
imp 2193 83
all 2194
imp 2195 83
+ 409 54
s 2197
+ 2198 0
+ 405 130
= 2199 2200
imp 2201 83
all 2202
imp 2203 83
+ 2200 0
= 2205 8
imp 2206 83
all 2207
imp 2208 83
= 2199 8
imp 2210 83
all 2211
imp 2212 83
imp 2209 2213
imp 2204 2214
+ 662 54
s 2216
+ 2217 0
= 2218 20
imp 2219 83
all 2220
imp 2221 83
= 2218 8
imp 2223 83
all 2224
imp 2225 83
imp 92 2226
imp 2222 2227
all 2228
+ 390 147
s 2185
spec 109 2231 266
spec 2229 2230 2232
spec 2215 2185 2233
+ 2231 1
= 2235 2230
spec 2194 1 266
+ 2179 1
= 2238 0
= 0 2187
= 2187 0
+ 55 1144
+ 1635 2242
+ 1503 1144
= 2244 455
+ 1509 1150
= 2246 479
+ 55 1150
+ 1641 2248
= 2249 484
imp 2247 2250
imp 684 2251
+ 1518 1159
= 2253 8
+ 55 1159
+ 1648 2255
= 2256 499
imp 2254 2257
imp 684 2258
all 2259
+ 1528 1169
= 2261 8
+ 55 1169
+ 1656 2263
= 2264 238
imp 2262 2265
imp 708 2266
all 2267
all 2268
spec 1674 1144 1675
spec 2269 54 2270
spec 2260 455 2271
spec 2252 0 2272
mp 684 2273 761
+ 1502 1143
= 2275 454
+ 1508 1149
= 2277 478
+ 1555 1201
= 2279 571
imp 2278 2280
imp 470 2281
+ 1517 1158
= 2283 8
+ 1562 1208
= 2285 499
imp 2284 2286
imp 470 2287
all 2288
+ 1527 1168
= 2290 8
+ 1570 1216
= 2292 238
imp 2291 2293
imp 504 2294
all 2295
all 2296
spec 1713 1143 1714
spec 2297 54 2298
spec 2289 454 2299
spec 2282 8 2300
mp 470 2301 562
+ 1590 1240
= 2303 615
imp 1239 2304
imp 470 2305
= 2303 499
imp 1245 2307
imp 470 2308
all 2309
= 2303 238
imp 1245 2311
imp 504 2312
all 2313
all 2314
spec 1740 54 1741
spec 2315 54 2316
spec 2310 372 2317
spec 2306 20 2318
mp 470 2319 562
mp 1239 2320 1276
mp 2276 2302 2321
mp 2245 2274 2322
= 147 2242
= 9 0
= 2187 1753
imp 2325 2326
imp 1752 2327
= 130 0
= 2200 11
imp 2329 2330
imp 1757 2331
all 2332
spec 1768 147 1769
spec 2333 1635 2334
spec 2328 2242 2335
mp 1750 2336 2002
= 249 0
+ 1145 905
+ 1144 904
= 2340 1144
+ 1150 909
= 2342 1150
+ 1153 913
= 2344 2248
imp 2343 2345
imp 684 2346
+ 1159 918
= 2348 8
+ 1162 922
= 2350 499
imp 2349 2351
imp 684 2352
all 2353
+ 1169 928
= 2355 8
+ 1172 932
= 2357 238
imp 2356 2358
imp 708 2359
all 2360
all 2361
spec 1544 904 1545
spec 2362 54 2363
spec 2354 1144 2364
spec 2347 0 2365
mp 684 2366 761
+ 1201 962
= 2368 1201
imp 1941 2369
imp 807 2370
+ 1208 969
= 2372 1004
imp 1947 2373
imp 807 2374
all 2375
+ 1216 977
= 2377 238
imp 1954 2378
imp 1009 2379
all 2380
all 2381
spec 1232 677 1233
spec 2382 1 2383
spec 2376 1143 2384
spec 2371 8 2385
mp 807 2386 828
mp 1939 2387 1984
mp 2341 2367 2388
= 249 1284
imp 88 2390
imp 1282 2391
spec 1297 0 1298
spec 1296 1145 2393
spec 2392 905 2394
mp 1280 2395 1333
mp 1040 2396 1135
subst 2338 2339 2242 2389 2397
spec 218 0 266
subst 2325 217 2242 2398 2399
mp 2324 2337 2400
subst 2241 2243 456 2323 2401
refl 2230
law 2403
subst 2240 2230 456 2402 2404
= 2231 456
= 2179 1474
= 2238 1477
imp 1476 2408
imp 2407 2409
= 2198 8
+ 2198 1
= 2412 11
imp 1476 2413
imp 2411 2414
all 2415
= 2217 8
+ 2217 20
= 2418 11
imp 208 2419
imp 2417 2420
all 2421
all 2422
spec 215 2231 266
spec 2423 1 2424
spec 2416 456 2425
spec 2410 1344 2426
= 2179 0
+ 54 2185
+ 54 2178
= 2430 0
= 2185 1504
= 2178 0
= 2430 1284
imp 2433 2434
imp 1282 2435
= 2197 0
+ 54 2197
= 2438 11
imp 2437 2439
imp 1288 2440
all 2441
spec 1297 2185 1298
spec 2442 1145 2443
spec 2436 1504 2444
mp 1280 2445 1333
+ 461 1145
+ 460 1144
= 2448 1503
+ 473 1150
= 2450 1509
+ 481 1153
= 2452 1512
imp 2451 2453
imp 470 2454
+ 490 1159
= 2456 8
+ 496 1162
= 2458 499
imp 2457 2459
imp 470 2460
all 2461
+ 507 1169
= 2463 8
+ 513 1172
= 2465 238
imp 2464 2466
imp 504 2467
all 2468
all 2469
spec 534 1144 557
spec 2470 54 2471
spec 2462 1503 2472
spec 2455 0 2473
mp 470 2474 562
+ 459 1143
= 2476 1502
+ 472 1149
= 2478 1508
+ 568 1201
= 2480 1555
imp 2479 2481
imp 470 2482
+ 489 1158
= 2484 8
+ 577 1208
= 2486 499
imp 2485 2487
imp 470 2488
all 2489
+ 506 1168
= 2491 8
+ 586 1216
= 2493 238
imp 2492 2494
imp 504 2495
all 2496
all 2497
spec 603 1143 604
spec 2498 54 2499
spec 2490 1502 2500
spec 2483 8 2501
mp 470 2502 562
+ 612 1240
= 2504 1590
imp 684 2505
imp 470 2506
= 683 8
= 2504 499
imp 2508 2509
imp 470 2510
all 2511
= 2504 238
imp 2508 2513
imp 504 2514
all 2515
all 2516
spec 637 54 638
spec 2517 54 2518
spec 2512 54 2519
spec 2507 20 2520
mp 470 2521 562
mp 684 2522 761
mp 2477 2503 2523
mp 2449 2475 2524
= 2178 653
imp 1283 2526
imp 651 2527
= 2197 11
imp 1283 2529
imp 657 2530
all 2531
spec 669 54 670
spec 2532 461 2533
spec 2528 1145 2534
mp 649 2535 1139
mp 1280 2536 1333
subst 2433 2447 1504 2525 2537
mp 2432 2446 2538
subst 2431 1505 456 1619 2539
spec 218 2185 266
subst 2428 2429 456 2540 2541
mp 2406 2427 2542
mp 1472 2543 2030
subst 2239 1345 456 1471 2544
subst 2239 456 2230 2405 2545
mp 2236 2237 2546
intro 2547
mp 2196 2234 2548
+ 382 0
= 2550 393
imp 2551 83
all 2552
imp 2553 83
+ 405 0
= 2555 409
imp 2556 83
all 2557
imp 2558 83
+ 409 8
= 2205 2560
imp 2561 83
all 2562
imp 2563 83
imp 166 2564
imp 2559 2565
+ 427 0
= 2567 662
imp 2568 83
all 2569
imp 2570 83
+ 1763 0
+ 662 8
= 2572 2573
imp 2574 83
all 2575
imp 2576 83
imp 92 2577
imp 2571 2578
all 2579
+ 544 227
+ 2581 0
= 2582 96
imp 2583 83
all 2584
imp 2585 83
+ 2581 20
+ 2587 0
= 2588 119
imp 2589 83
all 2590
imp 2591 83
imp 92 2592
imp 2586 2593
all 2594
all 2595
spec 128 390 266
spec 2596 23 2597
spec 2580 147 2598
spec 2566 54 2599
= 97 21
imp 2601 83
all 2602
imp 2603 83
+ 257 0
= 2605 96
imp 2606 83
all 2607
imp 2608 83
+ 404 0
= 2610 111
imp 2611 83
all 2612
imp 2613 83
+ 111 8
= 2555 2615
imp 2616 83
all 2617
imp 2618 83
imp 2149 2619
imp 2614 2620
+ 426 0
= 2622 228
imp 2623 83
all 2624
imp 2625 83
+ 1898 0
+ 228 8
= 2627 2628
imp 2629 83
all 2630
imp 2631 83
imp 92 2632
imp 2626 2633
all 2634
+ 544 0
= 2636 96
imp 2637 83
all 2638
imp 2639 83
+ 544 20
+ 2641 0
= 2642 119
imp 2643 83
all 2644
imp 2645 83
imp 92 2646
imp 2640 2647
all 2648
all 2649
spec 128 249 266
spec 2650 20 2651
spec 2635 20 2652
spec 2621 11 2653
= 2610 8
imp 2655 83
all 2656
imp 2657 83
imp 1908 2658
spec 94 249 266
spec 2659 20 2660
mp 250 2661 266
mp 2609 2654 2662
= 20 11
spec 2150 11 2151
= 0 21
refl 11
law 2667
subst 2666 11 20 266 2668
mp 2664 2665 2669
mp 2604 2663 2670
mp 2554 2600 2671
mp 2174 2672 266
mp 2192 2549 2673
mp 2184 2186 2674
intro 2675
mp 2175 2177 2676
mp 365 2170 2677
intro 2678
intro 2679
gen 2680
gen 2681
gen 2682
mp 256 361 2683
intro 2684
v n7
* 2686 8
+ 2687 228
* 227 8
+ 2689 111
+ 2688 2690
= 2691 0
* 229 0
+ 2693 231
+ 2686 227
* 2695 8
+ 2696 2068
= 2697 0
+ 70 231
* 96 8
+ 2700 2068
+ 2700 0
= 2701 2702
refl 2699
law 2704
subst 2703 231 8 266 2705
+ 64 2068
= 2697 2707
refl 2694
law 2709
subst 2708 229 20 266 2710
subst 2698 2699 238 2706 2711
* 0 228
* 0 227
+ 96 111
+ 2714 2715
+ 2713 2716
= 0 2697
+ 2713 2714
+ 2719 2715
* 8 227
* 8 2686
+ 2721 2722
+ 2723 0
+ 2722 0
+ 2721 2725
= 2724 2726
* 20 2686
+ 2728 8
+ 2729 0
+ 2728 11
= 2730 2731
all 2732
spec 26 2713 266
spec 2733 2714 2734
spec 2727 2715 2735
+ 2719 231
+ 2723 2068
= 2738 2724
+ 0 228
= 288 2740
spec 18 111 266
spec 2741 96 2742
refl 2737
law 2744
subst 2739 231 2715 2743 2745
+ 0 2068
= 2697 2747
= 2696 0
+ 228 227
* 2750 0
+ 227 2686
* 2752 8
= 2753 0
+ 235 233
+ 2689 2687
= 2756 0
+ 2713 233
+ 2721 2687
+ 2721 0
= 2759 2760
* 2686 0
* 0 2686
= 2762 2763
spec 66 227 266
spec 2764 0 2765
refl 2758
law 2767
subst 2761 233 2714 2766 2768
+ 0 2687
= 2756 2770
= 233 2714
spec 66 228 266
spec 2772 0 2773
refl 2755
law 2775
subst 2771 235 2713 2774 2776
subst 2757 2758 2719 2769 2777
* 2752 0
+ 233 2762
= 2779 2780
+ 2686 8
* 2782 0
+ 2762 59
= 2783 2784
all 2785
spec 80 228 266
spec 2786 227 2787
spec 2781 0 2788
subst 2754 2755 2719 2778 2789
= 2696 64
+ 2686 0
+ 0 2686
= 2792 2793
spec 18 227 266
spec 2794 228 2795
refl 2693
law 2797
subst 2791 229 2750 2796 2798
subst 2749 2751 2719 2790 2799
subst 2748 2693 2719 2800 2710
subst 2698 2737 2720 2746 2801
subst 2698 2720 2717 2736 2802
subst 2718 2694 2717 2803 2710
+ 2714 111
+ 2713 96
+ 2805 2806
+ 2722 228
+ 2721 111
+ 2808 2809
= 2810 0
+ 2713 2715
+ 2714 2812
+ 2722 2760
= 2814 2726
v n8
* 20 2816
+ 2817 11
+ 2817 0
+ 8 2819
= 2818 2820
all 2821
spec 37 2714 266
spec 2822 2713 2823
spec 2815 2715 2824
+ 111 2806
+ 2714 2826
+ 228 2809
+ 2722 2828
= 2829 2725
= 2828 0
+ 2713 231
+ 2721 2068
= 2833 2760
refl 2832
law 2835
subst 2834 231 2715 2743 2836
+ 228 2760
+ 2721 288
= 2838 2839
+ 227 11
+ 8 2126
= 2841 2842
all 2843
spec 37 111 266
spec 2844 2713 2845
spec 2840 96 2846
subst 2831 2832 2812 2837 2847
refl 2827
law 2849
subst 2830 2826 2812 2848 2850
+ 2808 0
+ 2722 288
= 2852 2853
+ 2817 8
+ 2855 0
= 2856 2818
all 2857
spec 26 2714 266
spec 2858 111 2859
spec 2854 2806 2860
subst 2811 2827 2813 2851 2861
subst 2811 2813 2717 2825 2862
+ 2805 236
+ 2808 2690
= 2865 2852
+ 0 111
= 2690 2867
refl 236
law 2869
subst 2868 235 2713 2774 2870
refl 2864
law 2872
subst 2866 236 2806 2871 2873
+ 0 2690
= 2691 2875
= 2688 2740
refl 234
law 2878
subst 2877 233 2714 2766 2879
refl 237
law 2881
subst 2876 234 2805 2880 2882
subst 2692 2864 2807 2874 2883
subst 2692 2807 2717 2863 2884
subst 2692 2717 2694 2804 2885
subst 2692 2694 238 2712 2886
intro 2887
intro 2888
gen 2889
gen 2890
gen 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 248 2685 2896
intro 2897
+ 474 8
= 0 2899
= 2899 0
spec 6 0 266
= 2899 16
refl 221
law 2904
subst 2903 220 1 1075 2905
subst 2901 5 0 2902 2906
subst 2900 221 0 2907 2905
subst 208 0 221 2908 266
intro 2909
gen 2910
gen 2911
gen 2912
mp 226 2898 2913
intro 2914
+ 0 54
spec 18 0 266
spec 17 54 2917
+ 8 54
= 0 2919
= 2919 0
s 2
s 1065
= 2923 147
refl 2922
law 2925
subst 2924 2 0 1107 2926
addS 0 1
law 2928
subst 2921 2922 147 2927 2929
refl 2916
law 2931
subst 2920 2916 147 2930 2932
subst 2325 2916 217 2918 2933
gen 2934
mp 219 2915 2935
intro 2936
= 231 0
+ 8 20
+ 20 96
= 2940 28
refl 2939
law 2942
subst 2941 20 0 266 2943
+ 0 96
= 231 2945
refl 209
law 2947
subst 2946 96 8 266 2948
subst 2938 2939 11 2944 2949
intro 2950
intro 2951
gen 2952
gen 2953
gen 2954
gen 2955
mp 216 2937 2956
intro 2957
imp 158 83
spec 201 0 266
spec 200 8 2960
mp 2959 2961 266
mp 166 266 2962
intro 2963
dne 2964
intro 2965
gen 2966
gen 2967
mp 206 2958 2968
intro 2969
= 0 8
imp 2971 83
spec 169 0 266
spec 168 8 2973
imp 105 83
imp 2975 191
spec 160 8 266
spec 2976 0 2977
mp 154 2978 266
mp 158 2974 2979
imp 208 105
spec 94 8 266
spec 2981 0 2982
refl 0
law 2984
subst 2971 0 8 266 2985
mp 88 2983 2986
mp 92 266 2987
intro 2988
mp 2972 2980 2989
intro 2990
gen 2991
gen 2992
mp 202 2970 2993
intro 2994
imp 101 83
= 16 20
spec 189 8 266
= 2939 0
mp 179 266 266
intro 3000
intro 3001
mp 182 266 3002
intro 3003
dne 3004
imp 2149 83
imp 3006 335
spec 160 20 266
spec 3007 8 3008
mp 2996 3009 266
mp 178 3005 3010
spec 17 8 2917
subst 2999 11 20 3011 3012
mp 2997 2998 3013
intro 3014
mp 191 266 3015
intro 3016
mp 180 266 266
intro 3018
intro 3019
mp 182 266 3020
intro 3021
dne 3022
mp 101 3023 266
subst 2971 0 1 3024 2985
spec 86 20 266
subst 335 1 0 3025 3026
mp 191 266 3027
intro 3028
mp 2996 3017 3029
intro 3030
dne 3031
intro 3032
gen 3033
gen 3034
gen 3035
mp 195 2995 3036
intro 3037
mp 178 3005 266
intro 3039
intro 3040
gen 3041
gen 3042
gen 3043
mp 187 3038 3044
intro 3045
= 131 20
imp 3047 83
all 3048
imp 3049 83
spec 143 8 266
s 96
+ 3052 0
= 3053 20
imp 3054 83
all 3055
imp 3056 83
= 3053 8
imp 3058 83
all 3059
imp 3060 83
imp 92 3061
imp 3057 3062
s 111
+ 3064 0
= 3065 20
imp 3066 83
all 3067
imp 3068 83
= 3065 8
imp 3070 83
all 3071
imp 3072 83
imp 92 3073
imp 3069 3074
all 3075
spec 109 9 266
spec 3076 0 3077
spec 3063 8 3078
imp 208 83
imp 3080 3061
imp 105 3081
spec 169 8 266
spec 3082 0 3083
mp 92 3084 266
mp 162 3085 266
mp 166 3079 3086
mp 158 3087 266
mp 3050 3051 3088
intro 3089
dne 3090
intro 3091
intro 3092
gen 3093
gen 3094
mp 174 3046 3095
intro 3096
spec 152 0 266
mp 146 3098 266
= 3065 96
imp 3100 83
all 3101
imp 3102 83
spec 3101 0 266
+ 3064 8
= 3105 0
= 0 96
= 0 117
refl 119
law 3109
subst 3108 119 20 266 3110
refl 20
law 3112
subst 3107 20 119 3111 3113
= 3105 112
= 0 20
refl 8
law 3117
subst 3116 8 147 266 3118
+ 54 2945
+ 96 147
+ 111 9
= 0 3122
= 3122 0
+ 96 217
+ 111 249
= 3126 0
+ 54 97
+ 54 2615
= 3129 217
= 112 2867
spec 18 96 266
spec 3131 0 3132
refl 3128
law 3134
subst 3130 97 2945 3133 3135
+ 111 217
+ 54 112
= 3137 3138
+ 228 11
+ 8 288
= 3140 3141
all 3142
spec 37 96 266
spec 3143 54 3144
spec 3139 0 3145
subst 3127 3128 3120 3136 3146
= 3122 112
refl 3121
law 3149
subst 3148 147 217 2934 3150
subst 3124 3125 3120 3147 3151
subst 3123 3121 3120 3152 3150
= 2118 0
= 2622 3138
+ 249 0
+ 54 11
= 3156 3157
all 3158
spec 26 54 266
spec 3159 96 3160
spec 3155 0 3161
subst 3154 3128 3120 3136 3162
= 3105 16
= 3064 0
+ 96 54
spec 3131 54 3132
+ 111 54
= 0 3168
= 3168 0
+ 96 1
s 3171
+ 111 1
s 3173
= 3174 147
add0 96
law 3176
refl 3172
law 3178
subst 3175 3171 96 3177 3179
addS 96 1
law 3181
subst 3170 3172 3052 3180 3182
refl 3166
law 3184
subst 3169 3166 3052 3183 3185
subst 3165 3166 404 3167 3186
refl 3053
law 3188
subst 3164 3052 404 3187 3189
subst 3106 2610 3120 3163 3190
subst 3106 3120 3121 3153 3191
subst 3115 147 8 3119 3192
subst 3106 119 20 3114 3193
mp 3054 3104 3194
intro 3195
mp 3103 266 3196
intro 3197
gen 3198
mp 150 3099 3199
intro 3200
dne 3201
mp 3057 266 3202
intro 3203
= 96 97
subst 2971 0 1 266 2985
= 0 3171
refl 870
law 3208
subst 3207 870 20 872 3209
subst 3205 1 0 3206 3210
subst 1887 28 8 266 3211
mp 40 266 3212
intro 3213
dne 3214
mp 3057 266 3215
intro 3216
mp 146 3204 3217
intro 3218
dne 3219
mp 3057 266 3220
intro 3221
gen 3222
mp 91 266 3223
intro 3224
dne 3225
intro 3226
intro 3227
gen 3228
gen 3229
mp 170 3097 3230
intro 3231
= 11 130
imp 3233 83
all 3234
imp 3235 83
imp 203 3236
all 3237
imp 160 3238
all 3239
imp 86 83
= 11 1
imp 3242 83
all 3243
imp 3244 83
imp 3241 3245
all 3246
ind 160
spec 86 0 266
mp 86 266 3249
intro 3250
dne 3251
intro 3252
gen 3253
mp 3247 3248 3254
= 28 3052
imp 3256 83
all 3257
imp 3258 83
= 11 3064
imp 3260 83
all 3261
imp 3262 83
spec 137 0 266
spec 136 20 3264
spec 3007 0 266
= 3065 9
imp 3267 83
all 3268
imp 3269 83
imp 2149 3270
spec 137 20 266
spec 3271 0 3272
mp 105 3273 266
subst 3073 147 8 3119 3274
mp 3057 266 3275
intro 3276
mp 2975 3266 3277
mp 191 3265 3278
subst 3263 147 8 3119 3279
mp 3259 266 3280
intro 3281
gen 3282
mp 150 3099 3283
intro 3284
dne 3285
mp 3236 266 3286
intro 3287
= 11 3052
imp 3289 83
all 3290
imp 3291 83
spec 86 9 266
subst 3292 1 0 3206 3293
mp 3236 266 3294
intro 3295
mp 146 3288 3296
intro 3297
dne 3298
intro 3299
gen 3300
intro 3301
gen 3302
mp 3240 3255 3303
mp 161 3232 3304
intro 3305
= 147 1
imp 3307 83
= 9 147
imp 3309 83
all 3310
imp 3311 83
imp 3308 3312
imp 152 3313
all 3314
imp 2021 83
= 1 147
imp 3317 83
all 3318
imp 3319 83
imp 3316 3320
ind 152
mp 2021 266 2027
intro 3323
dne 3324
intro 3325
mp 3321 3322 3326
= 147 147
spec 3310 0 266
refl 147
law 3330
mp 3328 3329 3331
intro 3332
intro 3333
intro 3334
gen 3335
mp 3315 3327 3336
mp 153 3306 3337
intro 3338
nz 0
law 3340
+ 8 147
= 3342 1065
+ 0 9
= 3344 2
= 9 1
imp 3345 3346
+ 0 130
= 3348 16
= 130 8
imp 3349 3350
all 3351
spec 49 147 266
spec 3352 1 3353
spec 3347 8 3354
+ 20 9
= 3356 0
+ 130 8
= 3358 0
= 0 870
refl 1065
law 3361
subst 3360 1065 8 1067 3362
subst 3359 8 1065 3363 266
+ 54 16
= 0 3358
+ 257 8
= 3367 0
+ 54 21
= 3369 217
= 28 45
spec 18 8 266
spec 3371 0 3372
refl 3157
law 3374
subst 3370 11 16 3373 3375
+ 54 28
= 2605 3377
spec 3159 8 3160
spec 3378 0 3379
subst 3368 3157 3365 3376 3380
= 3358 16
spec 3371 54 3372
+ 20 54
= 0 3384
= 3384 0
s 870
= 3387 147
refl 2923
law 3389
subst 3388 1065 8 1067 3390
addS 8 1
law 3392
subst 3386 2923 9 3391 3393
refl 2919
law 3395
subst 3385 2919 9 3394 3396
subst 2329 2919 249 3383 3397
refl 10
law 3399
subst 3382 9 249 3398 3400
subst 3359 3156 3365 3381 3401
subst 3366 10 3365 3402 3400
+ 8 217
+ 20 249
= 3405 0
+ 20 217
= 3407 3377
+ 96 11
+ 8 97
= 3409 3410
all 3411
spec 37 8 266
spec 3412 54 3413
spec 3408 0 3414
subst 3406 3157 3365 3376 3415
= 3356 28
refl 3342
law 3418
subst 3417 147 217 2934 3419
subst 3357 3404 3365 3416 3420
subst 3357 3365 10 3403 3421
subst 3357 10 1065 3364 3422
mp 3343 3355 3423
mp 3307 3341 3424
mp 83 266 3425
intro 3426
gen 3427
mp 141 266 3428
intro 3429
dne 3430
intro 3431
gen 3432
mp 144 3339 3433
intro 3434
= 3053 130
imp 3436 83
all 3437
imp 3438 83
spec 3437 0 266
+ 3052 8
= 3441 147
= 0 119
refl 28
law 3444
subst 3443 28 8 266 3445
subst 3116 8 28 3446 3118
= 3441 0
+ 54 45
s 28
s 119
= 0 3451
= 3451 0
+ 45 54
+ 8 96
+ 3455 54
= 3456 0
+ 0 257
= 3404 3157
spec 37 0 266
spec 36 54 3460
spec 3459 20 3461
+ 0 3384
+ 8 3166
= 3464 11
= 97 2945
spec 18 20 266
spec 3466 54 3467
refl 3463
law 3469
subst 3465 3384 257 3468 3470
+ 3455 0
= 3472 3410
spec 26 0 266
spec 25 20 3474
spec 3473 54 3475
subst 3457 3463 3458 3471 3476
subst 3457 3458 3449 3462 3477
s 45
= 0 3456
+ 45 1
s 3481
+ 3455 1
s 3483
= 3484 147
add0 45
law 3486
refl 3482
law 3488
subst 3485 3481 45 3487 3489
addS 45 1
law 3491
subst 3457 3482 3479 3490 3492
refl 3454
law 3494
subst 3480 3454 3479 3493 3495
= 3451 147
spec 3466 0 3467
refl 3450
law 3499
subst 3497 28 45 3498 3500
subst 3453 3479 3454 3496 3501
subst 3453 3454 3449 3478 3502
subst 3452 3450 3449 3503 3500
= 2106 0
+ 54 119
= 3506 217
refl 3377
law 3508
subst 3507 28 45 3498 3509
= 2610 3128
spec 3159 20 3160
spec 3511 0 3512
subst 3505 3377 3449 3510 3513
= 3441 16
= 3052 0
= 0 3166
= 3166 0
= 3172 147
refl 3387
law 3520
subst 3519 870 20 872 3521
addS 20 1
law 3523
subst 3518 3387 130 3522 3524
refl 3384
law 3526
subst 3517 3384 130 3525 3527
subst 3516 3384 257 3468 3528
refl 131
law 3530
subst 3515 130 257 3529 3531
subst 3448 2605 3449 3514 3532
subst 3448 3449 3450 3504 3533
subst 3442 28 8 3447 3534
mp 132 3440 3535
intro 3536
mp 3439 266 3537
intro 3538
gen 3539
mp 91 266 3540
intro 3541
dne 3542
intro 3543
gen 3544
gen 3545
mp 138 3435 3546
intro 3547
+ 228 96
+ 3549 0
= 3550 117
imp 3551 83
all 3552
imp 3553 83
+ 227 111
+ 3555 0
= 3556 3549
imp 3557 83
all 3558
imp 3559 83
+ 3549 11
= 3561 117
spec 3558 11 266
+ 3555 21
= 3564 2945
= 0 228
= 0 2131
refl 2628
law 3568
subst 3567 2628 111 266 3569
refl 111
law 3571
subst 3566 111 2628 3570 3572
= 3564 2132
= 0 2615
refl 97
law 3576
subst 3575 97 20 266 3577
subst 3107 20 97 3578 3113
= 3564 0
+ 96 228
+ 8 3581
+ 0 3582
+ 2628 97
+ 2131 2615
= 0 3585
= 3585 0
+ 8 228
+ 3588 2945
+ 20 227
+ 8 111
+ 3590 3591
= 3592 0
+ 0 3581
+ 8 3594
spec 3412 0 3413
spec 35 3581 3596
+ 228 2945
+ 8 3598
+ 227 3591
+ 20 3600
= 3601 28
= 3600 0
+ 0 3549
+ 8 3555
= 3605 11
+ 0 227
= 2126 3607
spec 18 228 266
spec 3608 96 3609
refl 3604
law 3611
subst 3606 3549 3581 3610 3612
+ 2686 11
+ 8 2792
= 3614 3615
all 3616
spec 37 228 266
spec 3617 0 3618
spec 2843 96 3619
subst 3603 3604 3594 3613 3620
refl 3599
law 3622
subst 3602 3598 3594 3621 3623
+ 3590 0
+ 20 2126
= 3625 3626
+ 119 0
= 3628 3409
all 3629
spec 26 8 266
spec 3630 228 3631
spec 3627 2945 3632
subst 3593 3599 3595 3624 3633
subst 3593 3595 3583 3597 3634
+ 3588 97
+ 3590 2615
= 3637 3625
refl 3636
law 3639
subst 3638 97 2945 3133 3640
+ 0 2615
= 3585 3642
spec 3608 8 3609
refl 3584
law 3645
subst 3643 2628 3588 3644 3646
subst 3587 3636 3589 3641 3647
subst 3587 3589 3583 3635 3648
subst 3586 3584 3583 3649 3646
+ 3581 16
+ 111 227
+ 3652 2939
= 3653 0
+ 0 3588
+ 96 3655
+ 8 3590
+ 111 3657
= 3658 0
+ 96 3588
+ 0 3660
+ 111 3590
+ 8 3662
= 3663 11
+ 111 28
+ 20 112
= 3665 3666
spec 3143 8 3144
spec 3667 228 3668
refl 3661
law 3670
subst 3664 3660 3582 3669 3671
+ 111 11
+ 8 112
= 3673 3674
spec 3143 0 3144
spec 3675 3588 3676
subst 3659 3661 3583 3672 3677
+ 228 16
+ 96 3679
+ 227 2939
+ 111 3681
= 3682 112
= 3681 0
+ 0 2628
+ 8 2131
= 3686 11
refl 3685
law 3688
subst 3687 2628 3588 3644 3689
spec 2843 8 3619
subst 3684 3685 3655 3690 3691
refl 3680
law 3693
subst 3683 3679 3655 3692 3694
+ 3652 0
+ 111 2126
= 3696 3697
+ 2628 0
= 3699 3140
all 3700
spec 26 96 266
spec 3701 228 3702
spec 3698 16 3703
subst 3654 3680 3656 3695 3704
subst 3654 3656 3583 3678 3705
+ 3581 11
+ 3652 21
= 3708 3696
refl 3707
law 3710
subst 3709 11 16 3373 3711
+ 0 21
= 3564 3713
refl 3561
law 3715
subst 3714 3549 3581 3610 3716
subst 3580 3707 3651 3712 3717
subst 3580 3651 3583 3706 3718
subst 3580 3583 3584 3650 3719
subst 3574 97 20 3579 3720
subst 3565 2628 111 3573 3721
mp 3562 3563 3722
intro 3723
mp 3560 266 3724
intro 3725
gen 3726
mp 100 266 3727
intro 3728
dne 3729
mp 3554 266 3730
intro 3731
gen 3732
mp 115 266 3733
intro 3734
dne 3735
intro 3736
intro 3737
gen 3738
gen 3739
gen 3740
gen 3741
mp 129 3548 3742
intro 3743
= 112 20
imp 3745 83
all 3746
imp 3747 83
= 288 96
imp 3749 83
all 3750
imp 3751 83
= 3673 20
spec 3750 11 266
+ 228 21
= 3755 0
= 3755 16
= 0 111
= 0 848
refl 2615
law 3760
subst 3759 2615 96 266 3761
refl 96
law 3763
subst 3758 96 2615 3762 3764
+ 0 3591
+ 2615 0
+ 848 8
= 0 3768
= 3768 0
+ 3591 0
+ 20 228
+ 3772 8
= 3773 0
+ 8 2867
spec 35 111 3596
+ 20 2628
= 3777 28
spec 2741 0 2742
refl 3674
law 3780
subst 3778 112 2867 3779 3781
+ 3772 0
+ 20 288
= 3783 3784
spec 3630 111 3631
spec 3785 0 3786
subst 3774 3674 3775 3782 3787
subst 3774 3775 3766 3776 3788
= 3768 16
spec 2741 8 2742
refl 3767
law 3792
subst 3790 2615 3591 3791 3793
subst 3770 3771 3766 3789 3794
subst 3769 3767 3766 3795 3793
+ 111 16
+ 228 2939
= 3798 0
+ 8 848
= 3800 11
refl 3642
law 3802
subst 3801 2615 3591 3791 3803
spec 2844 0 2845
spec 3142 8 3805
subst 3799 3642 3766 3804 3806
= 3755 288
refl 3673
law 3809
subst 3808 11 16 3373 3810
subst 3756 3797 3766 3807 3811
subst 3756 3766 3767 3796 3812
subst 3757 2615 96 3765 3813
subst 3756 97 20 3579 3814
mp 3753 3754 3815
intro 3816
mp 3752 266 3817
intro 3818
gen 3819
mp 100 266 3820
intro 3821
dne 3822
mp 3748 266 3823
intro 3824
gen 3825
mp 100 266 3826
intro 3827
dne 3828
intro 3829
intro 3830
gen 3831
gen 3832
gen 3833
mp 110 3744 3834
intro 3835
= 1065 0
spec 90 1 266
= 870 0
subst 3839 8 0 266 1067
mp 3837 3838 3840
intro 3841
intro 3842
gen 3843
gen 3844
mp 95 3836 3845
intro 3846
spec 84 0 266
mp 6 3848 2902
intro 3849
gen 3850
mp 87 3847 3851
intro 3852
* 209 8
= 3854 0
* 0 21
* 8 209
= 3857 0
* 0 20
+ 3859 64
* 8 96
* 8 20
+ 3861 3862
= 3863 0
+ 70 64
+ 2700 3862
= 3866 2702
spec 66 0 266
spec 65 8 3868
refl 3865
law 3870
subst 3867 64 59 3869 3871
+ 0 3862
= 3863 3873
spec 65 20 3868
refl 3860
law 3876
subst 3874 3859 70 3875 3877
subst 3864 3865 77 3872 3878
* 8 97
+ 3861 59
= 3880 3881
spec 74 0 266
spec 73 20 3883
spec 3882 8 3884
subst 3858 3860 77 3879 3885
* 209 0
* 0 209
= 3887 3888
spec 66 21 266
spec 3889 0 3890
subst 3855 3856 77 3886 3891
gen 3892
gen 3893
gen 3894
mp 81 3853 3895
intro 3896
* 20 3342
* 20 147
+ 69 3899
= 3898 3900
imp 72 3901
all 3902
* 8 2
* 8 1
+ 59 3905
= 3904 3906
ind 72
* 20 1065
= 3909 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3913 3914
* 20 1
= 0 3916
mul0 8
law 3918
refl 3905
law 3920
subst 3917 3905 1 3919 3921
refl 3912
law 3923
subst 3915 1 3905 3922 3924
= 0 3913
add0 59
law 3927
subst 3926 3912 59 3928 3924
subst 3911 3912 3906 3925 3929
= 3909 70
refl 3904
law 3932
subst 3931 2 0 1107 3933
subst 3910 59 3906 3930 3934
mp 3907 3908 3935
* 96 3356
= 3937 0
* 20 12
s 21
* 96 3940
= 3941 0
+ 68 20
* 96 21
+ 3944 96
= 3945 0
+ 71 20
* 96 20
+ 3948 2700
+ 3949 96
= 3950 0
+ 70 20
+ 69 3952
+ 2700 96
+ 3948 3954
+ 3948 0
= 3955 3956
* 96 9
= 0 3958
mulS 20 0
law 3960
refl 3899
law 3962
subst 3959 3899 3952 3961 3963
refl 3953
law 3965
subst 3957 3952 3899 3964 3966
+ 3949 0
+ 3948 2702
= 3968 3969
* 111 96
+ 3971 8
+ 3972 0
+ 3971 11
= 3973 3974
all 3975
spec 26 69 266
spec 3976 70 3977
spec 3970 20 3978
subst 3951 3953 3900 3967 3979
= 3945 2945
refl 3943
law 3982
subst 3981 68 71 266 3983
subst 3946 3947 3900 3980 3984
mulS 20 11
law 3986
subst 3942 3943 3900 3985 3987
* 96 0
= 3937 3989
addS 8 0
law 3991
refl 3898
law 3993
subst 3990 3342 12 3992 3994
subst 3938 3939 3900 3988 3995
intro 3996
gen 3997
mp 3903 3936 3998
gen 3999
gen 4000
mp 75 3897 4001
intro 4002
* 8 147
* 147 8
= 4004 4005
imp 65 4006
all 4007
* 0 1
= 4009 51
ind 65
= 3905 0
= 0 462
refl 51
law 4014
subst 4013 51 1 895 4015
mul0 0
law 4017
subst 4012 1 51 4016 4018
mp 4010 4011 4019
* 20 9
= 4021 0
+ 59 8
+ 69 20
= 4024 0
+ 64 8
* 9 20
= 0 4027
spec 62 0 266
spec 61 8 4029
refl 4005
law 4031
subst 4028 4005 4026 4030 4032
= 4024 45
refl 4023
law 4035
subst 4034 59 64 266 4036
subst 4025 4026 4005 4033 4037
mulS 8 0
law 4039
subst 4022 4023 4005 4038 4040
intro 4041
gen 4042
mp 4008 4020 4043
gen 4044
mp 67 4003 4045
intro 4046
* 9 147
+ 4004 147
= 4048 4049
imp 61 4050
all 4051
* 147 1
+ 4009 1
= 4053 4054
ind 61
* 9 1
= 4057 0
+ 3905 1
= 0 4059
add0 4009
law 4061
refl 4054
law 4063
subst 4060 4054 4009 4062 4064
= 0 3905
refl 4009
law 4067
subst 4066 4009 1 4018 4068
subst 1476 4009 4054 4065 4069
mul0 147
law 4071
subst 4058 1 4054 4070 4072
mp 4055 4056 4073
* 130 9
= 4075 0
+ 58 9
* 130 8
+ 4078 130
= 4079 0
+ 60 9
+ 69 8
+ 4082 130
= 4083 0
+ 60 8
s 4085
+ 4082 20
s 4087
= 4088 0
+ 4023 0
s 4090
+ 4024 8
s 4092
= 4093 0
+ 4023 147
+ 4024 9
= 4096 3344
= 0 4021
refl 4004
law 4099
subst 4098 4004 4023 4040 4100
refl 4095
law 4102
subst 4097 4023 4004 4101 4103
= 0 4096
addS 4023 0
law 4106
subst 4105 4095 4091 4107 4103
subst 4094 4095 4049 4104 4108
= 4088 147
+ 4082 0
+ 3914 8
= 4111 4112
+ 3948 8
+ 4114 0
+ 3956 8
= 4115 4116
all 4117
spec 32 59 266
spec 4118 0 4119
spec 4113 8 4120
refl 4086
law 4122
subst 4110 4085 4090 4121 4123
subst 4089 4091 4049 4109 4124
addS 60 8
law 4126
subst 4084 4086 4049 4125 4127
= 4079 3348
refl 4077
law 4130
subst 4129 58 60 266 4131
subst 4080 4081 4049 4128 4132
mulS 9 0
law 4134
subst 4076 4077 4049 4133 4135
intro 4136
gen 4137
mp 4052 4074 4138
gen 4139
mp 63 4047 4140
intro 4141
* 54 147
= 4143 147
imp 56 4144
all 4145
* 54 1
= 4147 1
ind 56
mul0 54
law 4150
mp 4148 4149 4151
* 54 9
= 4153 0
+ 452 54
= 4155 0
s 612
+ 452 1
s 4158
= 4159 0
s 55
s 452
= 4162 147
refl 4161
law 4164
subst 4163 55 0 266 4165
= 4159 147
add0 55
law 4168
refl 4157
law 4170
subst 4167 612 55 4169 4171
subst 4160 4161 147 4166 4172
addS 55 1
law 4174
subst 4156 4157 147 4173 4175
mulS 54 0
law 4177
subst 4154 1590 147 4176 4178
intro 4179
gen 4180
mp 4146 4152 4181
mp 57 4142 4182
intro 4183
* 1 147
= 4185 1
imp 52 4186
all 4187
* 1 1
= 4189 1
ind 52
mul0 1
law 4192
mp 4190 4191 4193
* 1 9
= 4195 0
+ 462 1
= 4197 0
add0 51
law 4199
subst 4198 51 1 266 4200
mulS 1 0
law 4202
subst 4196 808 1 4201 4203
intro 4204
gen 4205
mp 4188 4194 4206
mp 53 4184 4207
intro 4208
= 97 28
= 96 20
imp 4210 4211
= 112 11
imp 4213 841
all 4214
spec 43 20 266
spec 4215 8 4216
spec 4212 0 4217
= 119 0
= 3455 0
subst 4220 16 11 3012 266
subst 4219 45 11 4221 3498
mp 39 4218 4222
intro 4223
gen 4224
gen 4225
gen 4226
mp 50 4209 4227
intro 4228
+ 20 147
= 4230 3342
imp 4231 40
imp 41 4232
all 4233
= 1065 2
imp 4235 88
ind 41
subst 3839 2 0 1107 266
subst 208 1065 0 4238 3363
intro 4239
mp 4236 4237 4240
= 3450 12
inj 28 11
law 4243
+ 96 9
= 4245 0
subst 4246 3342 12 3992 266
= 0 4245
addS 20 0
law 4249
refl 4230
law 4251
subst 4248 4230 3450 4250 4252
subst 3453 4230 12 4247 4253
mp 4242 4244 4254
mp 39 266 4255
intro 4256
intro 4257
gen 4258
mp 4234 4241 4259
gen 4260
gen 4261
mp 44 4229 4262
intro 4263
+ 209 8
= 4265 0
+ 2939 0
+ 2940 0
+ 20 97
= 4268 4269
spec 3630 20 3631
spec 4270 0 4271
= 4265 16
spec 3466 8 3467
refl 22
law 4275
subst 4273 21 2939 4274 4276
subst 4266 4267 34 4272 4277
= 0 4265
+ 96 28
= 2101 4280
= 3767 3673
all 4282
spec 26 20 266
spec 4283 8 4284
spec 4281 0 4285
subst 4279 22 23 4286 4276
subst 674 22 34 4278 4287
gen 4288
gen 4289
gen 4290
mp 38 4264 4291
intro 4292
+ 20 16
+ 119 20
= 0 4295
spec 4283 0 4284
spec 3629 8 4297
refl 29
law 4299
subst 4296 29 4294 4298 4300
= 393 97
refl 23
law 4303
subst 4302 11 16 3373 4304
subst 674 4294 29 4301 4305
subst 4266 23 29 4306 4286
gen 4307
gen 4308
gen 4309
mp 33 4293 4310
intro 4311
+ 21 147
+ 20 3342
= 4313 4314
imp 24 4315
all 4316
+ 11 1
+ 8 2
= 4318 4319
ind 24
+ 21 1
= 4322 0
= 21 28
= 0 1065
refl 2
law 4326
subst 4325 2 0 1107 4327
subst 4324 0 2 4328 2668
add0 11
law 4330
subst 4323 11 4319 4329 4331
mp 4320 4321 4332
+ 209 9
= 4334 0
s 22
s 4265
= 4337 0
s 23
s 393
= 4340 0
+ 20 12
+ 96 3940
= 4343 97
= 0 3356
subst 4345 3342 12 3992 3419
refl 4342
law 4347
subst 4344 12 3342 4346 4348
= 0 4343
addS 20 11
law 4351
subst 4350 4342 4339 4352 4348
subst 4341 4342 4314 4349 4353
= 4337 147
refl 4336
law 4356
subst 4355 22 23 266 4357
subst 4338 4339 4314 4354 4358
addS 21 0
law 4360
subst 4335 4336 4314 4359 4361
intro 4362
gen 4363
mp 4317 4333 4364
gen 4365
gen 4366
mp 27 4312 4367
intro 4368
+ 147 8
= 3342 4370
imp 17 4371
all 4372
= 2 5
ind 17
= 0 1059
refl 5
law 4377
subst 4376 5 0 2902 4378
subst 3837 0 5 4379 1107
mp 4374 4375 4380
= 3940 0
s 16
+ 9 20
= 0 4384
spec 14 0 266
spec 13 8 4386
refl 4370
law 4388
subst 4385 4370 4383 4387 4389
= 3940 147
refl 12
law 4392
subst 4391 11 16 266 4393
subst 4382 4383 4370 4390 4394
subst 3357 12 4370 4395 3992
intro 4396
gen 4397
mp 4373 4381 4398
gen 4399
mp 19 4369 4400
intro 4401
+ 9 147
s 3342
= 4403 4404
imp 13 4405
all 4406
+ 147 1
= 4408 2922
ind 13
+ 9 1
= 4411 0
subst 3309 0 2 4328 3331
add0 147
law 4414
subst 4412 147 2922 4413 4415
mp 4409 4410 4416
+ 130 9
= 4418 0
s 10
s 3358
= 4421 0
s 12
s 3940
= 4424 147
refl 4423
law 4426
subst 4425 12 3342 4346 4427
= 4421 147
refl 4420
law 4430
subst 4429 10 12 266 4431
subst 4422 4423 4404 4428 4432
addS 9 0
law 4434
subst 4419 4420 4404 4433 4435
intro 4436
gen 4437
mp 4407 4417 4438
gen 4439
mp 15 4402 4440
intro 4441
+ 1 147
= 4443 147
imp 6 4444
all 4445
ind 6
mp 807 4447 1073
+ 1 9
= 4449 0
s 5
s 1059
= 4452 147
refl 4451
law 4454
subst 4453 5 0 266 4455
addS 1 0
law 4457
subst 4450 4451 147 4456 4458
intro 4459
gen 4460
mp 4446 4448 4461
mp 7 4442 4462
intro 4463
gen 1107
mp 4 4464 4465"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n1 = 0))) → ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (n2 = (Nat.succ 0)))))))) :=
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
