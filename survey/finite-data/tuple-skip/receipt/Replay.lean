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
v n4
= 0 1
v n1
v n3
= 3 4
imp 2 5
bot
imp 2 7
v n2
= 3 9
imp 8 10
imp 11 7
imp 6 12
imp 13 7
v n0
= 15 4
imp 2 16
= 15 9
imp 8 18
imp 19 7
imp 17 20
imp 21 7
= 3 15
imp 22 23
imp 14 24
all 25
all 26
all 27
all 28
all 29
all 30
s 3
+ 32 15
= 33 9
imp 34 7
all 35
imp 36 7
s 9
= 33 38
imp 39 7
all 40
imp 41 7
imp 37 42
all 43
all 44
s 32
+ 46 15
= 47 38
imp 48 7
all 49
imp 50 7
imp 37 51
all 52
all 53
s 4
+ 55 15
= 56 1
imp 57 7
all 58
imp 59 7
imp 60 10
+ 1 15
= 62 4
imp 63 7
all 64
imp 65 7
= 3 38
imp 66 67
imp 68 7
imp 61 69
imp 70 7
imp 60 18
= 15 38
imp 66 73
imp 74 7
imp 72 75
imp 76 7
imp 77 23
imp 71 78
all 79
all 80
all 81
all 82
+ 38 15
z
= 84 85
imp 86 7
all 87
imp 88 7
= 15 3
imp 89 90
+ 85 15
= 92 9
imp 93 7
all 94
imp 95 7
= 15 32
imp 96 97
imp 98 7
imp 91 99
imp 100 7
imp 101 97
all 102
all 103
= 84 1
imp 105 7
all 106
imp 107 7
= 84 4
imp 109 7
all 110
imp 111 7
imp 112 90
+ 4 15
= 114 9
imp 115 7
all 116
imp 117 7
imp 118 97
imp 119 7
imp 113 120
imp 121 7
s 1
= 33 123
imp 124 7
all 125
imp 126 7
imp 122 127
imp 108 128
all 129
all 130
all 131
all 132
imp 133 7
imp 104 134
imp 135 7
imp 136 7
imp 83 137
imp 138 7
imp 139 7
imp 54 140
imp 141 7
imp 142 7
imp 45 143
imp 144 7
imp 145 7
imp 31 146
imp 147 7"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 8 6
imp 82 77
all 83
imp 84 77
all 85
= 5 1
= 25 5
imp 88 77
all 89
imp 90 77
imp 87 91
all 92
all 93
v n3
+ 95 1
= 96 17
imp 97 77
all 98
imp 99 77
= 96 5
imp 101 77
all 102
imp 103 77
imp 91 104
imp 100 105
all 106
all 107
all 108
s 17
+ 110 1
= 111 6
imp 112 77
all 113
imp 114 77
imp 91 115
all 116
all 117
= 1 0
imp 119 77
s 1
= 5 121
imp 122 77
all 123
imp 124 77
imp 120 125
all 126
imp 91 77
= 8 17
imp 129 77
all 130
imp 131 77
imp 128 132
all 133
all 134
imp 87 77
= 111 5
imp 137 77
all 138
imp 139 77
imp 136 140
imp 91 141
all 142
all 143
v n5
v n4
= 145 146
= 5 95
imp 147 148
imp 147 77
= 5 17
imp 150 151
imp 152 77
imp 149 153
imp 154 77
= 1 95
imp 147 156
= 1 17
imp 150 158
imp 159 77
imp 157 160
imp 161 77
imp 162 87
imp 155 163
all 164
all 165
all 166
all 167
all 168
all 169
= 7 17
imp 171 77
all 172
imp 173 77
= 7 110
imp 175 77
all 176
imp 177 77
imp 174 178
all 179
all 180
s 6
+ 182 1
= 183 110
imp 184 77
all 185
imp 186 77
imp 174 187
all 188
all 189
imp 128 174
all 191
all 192
imp 140 77
imp 194 132
all 195
all 196
s 95
+ 198 1
= 199 146
imp 200 77
all 201
imp 202 77
imp 203 151
+ 146 1
= 205 95
imp 206 77
all 207
imp 208 77
= 5 110
imp 209 210
imp 211 77
imp 204 212
imp 213 77
imp 203 158
= 1 110
imp 209 216
imp 217 77
imp 215 218
imp 219 77
imp 220 87
imp 214 221
all 222
all 223
all 224
all 225
= 111 0
imp 227 77
all 228
imp 229 77
= 1 5
imp 230 231
= 2 17
imp 233 77
all 234
imp 235 77
= 1 6
imp 236 237
imp 238 77
imp 232 239
imp 240 77
imp 241 237
all 242
all 243
= 111 146
imp 245 77
all 246
imp 247 77
= 111 95
imp 249 77
all 250
imp 251 77
imp 252 231
imp 100 237
imp 254 77
imp 253 255
imp 256 77
s 146
= 7 258
imp 259 77
all 260
imp 261 77
imp 257 262
imp 248 263
all 264
all 265
all 266
all 267
imp 268 77
imp 244 269
imp 270 77
imp 271 77
imp 226 272
imp 273 77
imp 274 77
imp 190 275
imp 276 77
imp 277 77
imp 181 278
imp 279 77
hyp
mp 170 281 281
mp 181 281 281
mp 190 281 281
mp 226 281 281
mp 244 281 281
mp 268 286 281
intro 287
mp 271 285 288
intro 289
mp 274 284 290
intro 291
mp 277 283 292
intro 293
mp 280 282 294
intro 295
intro 296
imp 252 77
s 145
= 7 299
imp 300 77
all 301
imp 302 77
mp 254 281 281
intro 304
intro 305
mp 256 281 306
intro 307
dne 308
= 199 5
imp 310 77
all 311
imp 312 77
imp 313 77
= 8 95
imp 315 77
all 316
imp 317 77
imp 314 318
spec 196 5 281
spec 319 17 320
mp 298 321 281
mp 100 309 322
refl 1
law 324
subst 231 1 6 323 325
= 7 145
imp 327 77
all 328
imp 329 77
= 183 299
imp 331 77
all 332
imp 333 77
imp 330 334
spec 189 95 281
spec 335 5 336
mp 248 337 281
subst 303 6 1 326 338
mp 262 281 339
intro 340
mp 253 281 281
intro 342
intro 343
mp 256 281 344
intro 345
dne 346
mp 252 347 281
subst 231 1 5 348 325
imp 330 303
spec 180 95 281
spec 350 5 351
mp 248 352 281
subst 303 5 1 349 353
mp 262 281 354
intro 355
mp 298 341 356
intro 357
dne 358
intro 359
intro 360
gen 361
gen 362
gen 363
gen 364
mp 268 297 365
intro 366
mp 238 281 281
intro 368
intro 369
mp 240 281 370
intro 371
dne 372
spec 80 5 281
mp 236 373 374
intro 375
gen 376
gen 377
mp 244 367 378
intro 379
imp 203 77
= 17 1
mp 217 281 281
intro 383
intro 384
mp 219 281 385
intro 386
dne 387
+ 258 1
= 389 5
imp 390 77
all 391
imp 392 77
imp 393 77
= 8 146
imp 395 77
all 396
imp 397 77
imp 394 398
spec 196 17 281
spec 399 95 400
mp 381 401 281
mp 209 388 402
subst 231 1 110 403 325
mp 211 281 281
intro 405
intro 406
mp 213 281 407
intro 408
dne 409
mp 209 410 402
subst 382 110 1 404 411
mp 87 281 412
intro 413
mp 215 281 281
intro 415
intro 416
mp 219 281 417
intro 418
dne 419
mp 203 420 281
subst 231 1 17 421 325
mp 204 281 281
intro 423
intro 424
mp 213 281 425
intro 426
dne 427
mp 203 428 281
subst 382 17 1 422 429
mp 87 281 430
intro 431
mp 381 414 432
intro 433
dne 434
intro 435
intro 436
gen 437
gen 438
gen 439
gen 440
mp 226 380 441
intro 442
imp 132 77
spec 192 1 281
spec 191 5 445
mp 444 446 281
mp 140 281 447
intro 448
dne 449
intro 450
gen 451
gen 452
mp 197 443 453
intro 454
imp 231 77
spec 143 1 281
spec 142 5 457
imp 104 77
imp 459 318
spec 134 5 281
spec 460 1 461
mp 128 462 281
mp 132 458 463
imp 382 104
spec 93 5 281
spec 465 1 466
subst 231 1 5 281 325
mp 87 467 468
mp 91 281 469
intro 470
mp 456 464 471
intro 472
gen 473
gen 474
mp 193 455 475
intro 476
s 110
+ 478 1
= 479 6
imp 480 77
all 481
imp 482 77
imp 140 483
spec 117 121 281
spec 484 5 485
mp 174 486 281
intro 487
gen 488
gen 489
mp 190 477 490
intro 491
= 25 110
imp 493 77
all 494
imp 495 77
imp 104 140
imp 252 497
= 199 17
imp 499 77
all 500
imp 501 77
imp 91 313
imp 502 503
all 504
spec 108 121 281
spec 505 5 506
spec 498 6 507
mp 174 508 281
spec 85 5 281
mp 496 509 510
intro 511
gen 512
gen 513
mp 181 492 514
intro 515
mp 159 281 281
intro 517
intro 518
mp 161 281 519
intro 520
dne 521
mp 150 522 281
subst 231 1 17 523 325
mp 152 281 281
intro 525
intro 526
mp 154 281 527
intro 528
dne 529
mp 150 530 281
subst 382 17 1 524 531
mp 87 281 532
intro 533
mp 157 281 281
intro 535
intro 536
mp 161 281 537
intro 538
dne 539
mp 147 540 281
subst 231 1 95 541 325
mp 149 281 281
intro 543
intro 544
mp 154 281 545
intro 546
dne 547
mp 147 548 281
subst 382 95 1 542 549
mp 87 281 550
intro 551
mp 150 534 552
intro 553
dne 554
intro 555
intro 556
gen 557
gen 558
gen 559
gen 560
gen 561
gen 562
mp 170 516 563
intro 564
spec 126 1 281
mp 120 566 281
= 389 95
imp 568 77
all 569
imp 570 77
spec 569 1 281
+ 258 5
= 573 1
+ 95 5
+ 146 17
= 1 576
refl 575
law 578
subst 577 575 17 281 579
refl 17
law 581
subst 156 17 575 580 582
= 573 205
refl 5
law 585
subst 158 5 121 281 586
+ 1 95
+ 39 588
+ 95 121
+ 146 6
= 1 591
= 591 1
+ 39 1
+ 95 594
+ 39 5
+ 146 596
= 597 1
+ 39 96
+ 146 5
+ 39 600
= 601 594
+ 1 146
= 205 603
spec 15 95 281
spec 604 1 605
refl 599
law 607
subst 602 96 588 606 608
+ 146 594
+ 39 205
= 610 611
+ 145 8
+ 145 1
+ 5 614
= 613 615
all 616
spec 34 95 281
spec 617 39 618
spec 612 1 619
subst 598 599 589 609 620
= 591 205
= 6 1
+ 1 39
spec 15 1 281
spec 14 39 625
+ 5 39
= 1 627
= 627 1
+ 1 0
s 630
+ 5 0
s 632
= 633 121
add0 1
law 635
refl 631
law 637
subst 634 630 1 636 638
addS 1 0
law 640
subst 629 631 121 639 641
refl 624
law 643
subst 628 624 121 642 644
subst 623 624 594 626 645
refl 590
law 647
subst 622 121 594 646 648
subst 593 595 589 621 649
subst 592 590 589 650 648
+ 39 95
+ 652 1
+ 39 146
+ 654 5
= 655 1
+ 654 1
= 657 611
+ 596 1
+ 39 8
= 659 660
all 661
spec 23 39 281
spec 662 95 663
spec 658 1 664
subst 656 599 589 609 665
= 573 13
= 258 1
+ 95 39
spec 604 39 605
+ 146 39
= 1 671
= 671 1
+ 95 0
s 674
+ 146 0
s 676
= 677 121
add0 95
law 679
refl 675
law 681
subst 678 674 95 680 682
addS 95 0
law 684
subst 673 675 198 683 685
refl 669
law 687
subst 672 669 198 686 688
subst 668 669 652 670 689
refl 199
law 691
subst 667 198 652 690 692
subst 574 653 589 666 693
subst 574 589 590 651 694
subst 584 121 5 587 695
subst 574 575 17 583 696
mp 499 572 697
intro 698
mp 571 281 699
intro 700
gen 701
mp 124 567 702
intro 703
dne 704
mp 502 281 705
intro 706
= 17 5
= 95 1
= 95 96
subst 231 1 0 281 325
= 1 674
+ 17 0
add0 17
law 714
refl 713
law 716
subst 712 713 17 715 717
subst 710 0 1 711 718
subst 709 25 5 281 719
mp 708 281 720
intro 721
dne 722
mp 502 281 723
intro 724
mp 120 707 725
intro 726
dne 727
mp 502 281 728
intro 729
gen 730
mp 90 281 731
intro 732
dne 733
intro 734
intro 735
gen 736
gen 737
mp 144 565 738
intro 739
= 8 110
imp 741 77
all 742
imp 743 77
imp 194 744
all 745
imp 134 746
all 747
imp 80 77
= 8 0
imp 750 77
all 751
imp 752 77
imp 749 753
all 754
ind 134
spec 80 1 281
mp 80 281 757
intro 758
dne 759
intro 760
gen 761
mp 755 756 762
= 25 198
imp 764 77
all 765
imp 766 77
= 8 258
imp 768 77
all 769
imp 770 77
spec 117 1 281
spec 116 17 772
= 205 5
imp 774 77
all 775
imp 776 77
imp 777 77
imp 778 398
spec 779 1 281
= 389 6
imp 781 77
all 782
imp 783 77
imp 777 784
spec 117 17 281
spec 785 1 786
mp 104 787 281
subst 393 121 5 587 788
mp 502 281 789
intro 790
mp 459 780 791
mp 318 773 792
subst 771 121 5 587 793
mp 767 281 794
intro 795
gen 796
mp 124 567 797
intro 798
dne 799
mp 744 281 800
intro 801
= 8 198
imp 803 77
all 804
imp 805 77
spec 80 6 281
subst 806 0 1 711 807
mp 744 281 808
intro 809
mp 120 802 810
intro 811
dne 812
intro 813
gen 814
intro 815
gen 816
mp 748 763 817
mp 135 740 818
intro 819
= 121 0
imp 821 77
= 6 121
imp 823 77
all 824
imp 825 77
imp 822 826
imp 126 827
all 828
= 0 0
imp 830 77
= 0 121
imp 832 77
all 833
imp 834 77
imp 831 835
ind 126
refl 0
law 838
mp 830 281 839
intro 840
dne 841
intro 842
mp 836 837 843
= 121 121
spec 824 1 281
refl 121
law 847
mp 845 846 848
intro 849
intro 850
intro 851
gen 852
mp 829 844 853
mp 127 820 854
intro 855
= 199 110
imp 857 77
all 858
imp 859 77
spec 858 1 281
+ 198 5
= 862 121
= 1 575
refl 25
law 865
subst 864 25 5 281 866
subst 158 5 25 867 586
= 862 1
+ 1 17
+ 39 870
s 25
s 575
= 1 873
= 873 1
+ 870 39
+ 5 95
+ 877 39
= 878 1
+ 39 17
+ 1 880
+ 5 594
= 882 660
spec 34 1 281
spec 33 39 884
spec 883 17 885
+ 17 39
+ 1 887
+ 5 669
= 889 8
= 96 588
spec 15 17 281
spec 891 39 892
refl 888
law 894
subst 890 887 880 893 895
+ 877 1
+ 5 96
= 897 898
spec 23 1 281
spec 22 17 900
spec 899 39 901
subst 879 888 881 896 902
subst 879 881 871 886 903
s 870
= 1 878
+ 870 0
s 907
+ 877 0
s 909
= 910 121
add0 870
law 912
refl 908
law 914
subst 911 907 870 913 915
addS 870 0
law 917
subst 879 908 905 916 918
refl 876
law 920
subst 906 876 905 919 921
= 873 121
spec 891 1 892
refl 872
law 925
subst 923 25 870 924 926
subst 875 905 876 922 927
subst 875 876 871 904 928
subst 874 872 871 929 926
+ 880 1
+ 652 5
= 932 1
+ 39 25
+ 39 575
= 935 594
refl 934
law 937
subst 936 25 870 924 938
= 653 599
spec 662 17 663
spec 940 1 941
subst 933 934 871 939 942
= 862 13
= 198 1
= 1 669
= 669 1
s 713
= 675 121
refl 948
law 950
subst 949 713 17 715 951
addS 17 0
law 953
subst 947 948 110 952 954
refl 887
law 956
subst 946 887 110 955 957
subst 945 887 880 893 958
refl 111
law 960
subst 944 110 880 959 961
subst 869 931 871 943 962
subst 869 871 872 930 963
subst 863 25 5 868 964
mp 112 861 965
intro 966
mp 860 281 967
intro 968
gen 969
mp 90 281 970
intro 971
dne 972
intro 973
gen 974
gen 975
mp 118 856 976
intro 977
= 205 17
imp 979 77
all 980
imp 981 77
= 614 95
imp 983 77
all 984
imp 985 77
+ 146 8
= 987 17
spec 984 8 281
+ 145 18
= 990 1
= 1 600
refl 96
law 993
subst 992 96 17 281 994
subst 156 17 96 995 582
= 990 13
= 1 146
+ 145 17
= 1 999
refl 600
law 1001
subst 1000 600 95 281 1002
refl 95
law 1004
subst 998 95 600 1003 1005
+ 5 146
+ 1 1007
+ 600 1
+ 999 5
= 1 1010
= 1010 1
+ 1007 1
+ 17 145
+ 1014 5
= 1015 1
+ 5 603
+ 95 8
= 1018 898
all 1019
spec 34 5 281
spec 1020 1 1021
spec 32 146 1022
+ 5 205
+ 145 5
+ 17 1025
= 1026 25
+ 1 145
= 614 1028
spec 15 146 281
spec 1029 1 1030
refl 1024
law 1032
subst 1027 205 603 1031 1033
+ 1014 1
+ 17 614
= 1035 1036
+ 575 1
= 1038 1018
all 1039
spec 23 5 281
spec 1040 146 1041
spec 1037 1 1042
subst 1016 1024 1017 1034 1043
subst 1016 1017 1008 1023 1044
= 1010 13
spec 1029 5 1030
refl 1009
law 1048
subst 1046 600 1007 1047 1049
subst 1012 1013 1008 1045 1050
subst 1011 1009 1008 1051 1049
+ 146 13
+ 5 17
+ 145 1054
= 1055 1
+ 1 600
+ 5 999
= 1058 8
refl 1057
law 1060
subst 1059 600 1007 1047 1061
v n6
+ 1063 8
+ 1063 1
+ 5 1065
= 1064 1066
all 1067
spec 34 146 281
spec 1068 1 1069
spec 616 5 1070
subst 1056 1057 1008 1062 1071
= 990 614
= 25 870
spec 15 5 281
spec 1074 1 1075
refl 987
law 1077
subst 1073 8 13 1076 1078
subst 991 1053 1008 1072 1079
subst 991 1008 1009 1052 1080
subst 997 600 95 1006 1081
subst 991 96 17 996 1082
mp 988 989 1083
intro 1084
mp 986 281 1085
intro 1086
gen 1087
mp 99 281 1088
intro 1089
dne 1090
mp 982 281 1091
intro 1092
gen 1093
mp 99 281 1094
intro 1095
dne 1096
intro 1097
intro 1098
gen 1099
gen 1100
gen 1101
mp 109 978 1102
intro 1103
= 632 1
spec 89 0 281
= 713 1
add0 5
law 1108
subst 1107 5 1 281 1109
mp 1105 1106 1110
intro 1111
intro 1112
gen 1113
gen 1114
mp 94 1104 1115
intro 1116
= 624 121
spec 83 39 281
subst 237 121 594 646 848
subst 629 594 121 1120 626
mp 1118 1119 1121
intro 1122
gen 1123
mp 86 1117 1124
intro 1125
spec 78 1 281
spec 3 1 281
mp 3 1127 1128
intro 1129
gen 1130
mp 81 1126 1131
intro 1132
* 57 121
* 5 121
* 17 1135
= 1134 1136
imp 72 1137
all 1138
* 47 0
* 1 0
* 5 1141
= 1140 1142
ind 72
* 57 0
= 1145 1
= 0 1
* 5 0
* 17 0
= 1149 58
= 1 1148
mul0 1
law 1152
refl 1141
law 1154
subst 1151 1141 0 1153 1155
refl 1148
law 1157
subst 1150 0 1141 1156 1158
= 1 1149
mul0 5
law 1161
subst 1160 1148 0 1162 1158
subst 1147 1148 1142 1159 1163
mul0 47
law 1165
subst 1146 0 1142 1164 1166
mp 1143 1144 1167
* 95 17
* 1169 6
= 1170 1
+ 70 57
* 1169 5
+ 1173 1169
= 1174 1
+ 71 57
* 95 57
+ 1177 1169
= 1178 1
+ 47 5
* 17 1180
+ 57 17
* 95 1182
* 95 1
= 1183 1184
* 17 6
= 1 1186
mulS 5 1
law 1188
refl 1135
law 1190
subst 1187 1135 1180 1189 1191
refl 1181
law 1193
subst 1185 1180 1135 1192 1194
= 1 1183
+ 57 1
* 95 1197
+ 1177 1184
= 1198 1199
* 146 8
* 146 5
* 146 1
+ 1202 1203
= 1201 1204
all 1205
spec 62 17 281
spec 1206 47 1207
spec 1200 5 1208
subst 1196 1181 1176 1209 1194
subst 1179 1181 1136 1195 1210
+ 1 1169
= 1174 1212
refl 1172
law 1214
subst 1213 70 71 281 1215
subst 1175 1176 1136 1211 1216
mulS 57 1
law 1218
subst 1171 1172 1136 1217 1219
intro 1220
gen 1221
mp 1139 1168 1222
gen 1223
gen 1224
mp 75 1133 1225
intro 1226
+ 95 17
* 1228 5
= 1229 1
* 1 18
* 5 1228
= 1232 1
* 1 17
+ 1234 52
* 5 95
* 5 17
+ 1236 1237
= 1238 1
+ 58 52
* 95 5
+ 1241 1237
+ 1241 1
= 1242 1243
spec 54 1 281
spec 53 5 1245
refl 1240
law 1247
subst 1244 52 47 1246 1248
+ 1 1237
= 1238 1250
spec 53 17 1245
refl 1235
law 1253
subst 1251 1234 58 1252 1254
subst 1239 1240 65 1249 1255
* 5 96
+ 1236 47
= 1257 1258
spec 62 1 281
spec 61 17 1260
spec 1259 5 1261
subst 1233 1235 65 1256 1262
* 1228 1
* 1 1228
= 1264 1265
spec 54 18 281
spec 1266 1 1267
subst 1230 1231 65 1263 1268
gen 1269
gen 1270
gen 1271
mp 69 1227 1272
intro 1273
+ 5 121
* 17 1275
* 17 121
+ 57 1277
= 1276 1278
imp 60 1279
all 1280
* 5 630
+ 47 1148
= 1282 1283
ind 60
* 17 632
= 1286 1
= 57 1
+ 47 0
+ 57 0
= 1290 1197
refl 1289
law 1292
subst 1291 0 1148 1163 1293
= 1 1290
add0 47
law 1296
subst 1295 1289 47 1297 1293
subst 1288 1289 1283 1294 1298
= 1286 58
refl 1282
law 1301
subst 1300 630 1 636 1302
subst 1287 47 1283 1299 1303
mp 1284 1285 1304
+ 17 6
* 95 1306
= 1307 1
* 17 9
s 18
* 95 1310
= 1311 1
+ 56 17
* 95 18
+ 1314 95
= 1315 1
+ 59 17
+ 1169 1241
+ 1318 95
= 1319 1
+ 58 17
+ 57 1321
+ 1241 95
+ 1169 1323
+ 1169 1
= 1324 1325
* 95 6
= 1 1327
mulS 17 1
law 1329
refl 1277
law 1331
subst 1328 1277 1321 1330 1332
refl 1322
law 1334
subst 1326 1321 1277 1333 1335
+ 1318 1
+ 1169 1243
= 1337 1338
* 146 95
+ 1340 5
+ 1341 1
+ 1340 8
= 1342 1343
all 1344
spec 23 57 281
spec 1345 58 1346
spec 1339 17 1347
subst 1320 1322 1278 1336 1348
= 1315 588
refl 1313
law 1351
subst 1350 56 59 281 1352
subst 1316 1317 1278 1349 1353
mulS 17 8
law 1355
subst 1312 1313 1278 1354 1356
= 1307 1184
addS 5 1
law 1359
refl 1276
law 1361
subst 1358 1275 9 1360 1362
subst 1308 1309 1278 1357 1363
intro 1364
gen 1365
mp 1281 1305 1366
gen 1367
gen 1368
mp 63 1274 1369
intro 1370
* 121 5
= 1135 1372
imp 53 1373
all 1374
= 1141 36
ind 53
= 1148 1
* 0 5
= 1 1379
spec 37 1 281
refl 36
law 1382
subst 1380 36 0 1381 1383
subst 1378 0 36 1384 1153
mp 1376 1377 1385
= 1186 1
= 1182 1
+ 52 5
* 6 17
= 1 1390
spec 50 1 281
spec 49 5 1392
refl 1372
law 1394
subst 1391 1372 1389 1393 1395
= 1182 870
refl 1180
law 1398
subst 1397 47 52 281 1399
subst 1388 1389 1372 1396 1400
subst 1387 1180 1372 1401 1189
intro 1402
gen 1403
mp 1375 1386 1404
gen 1405
mp 55 1371 1406
intro 1407
* 6 121
+ 1135 121
= 1409 1410
imp 49 1411
all 1412
* 121 0
+ 1141 0
= 1414 1415
ind 49
* 6 0
= 1418 1
+ 1148 0
= 1 1420
add0 1141
law 1422
refl 1415
law 1424
subst 1421 1415 1141 1423 1425
subst 1147 1141 1415 1426 1156
mul0 121
law 1428
subst 1419 0 1415 1427 1429
mp 1416 1417 1430
* 110 6
= 1432 1
+ 46 6
* 110 5
+ 1435 110
= 1436 1
+ 48 6
+ 57 5
+ 1439 110
= 1440 1
+ 48 5
s 1442
+ 1439 17
s 1444
= 1445 1
+ 1180 1
s 1447
+ 1182 5
s 1449
= 1450 1
+ 1180 121
+ 1182 6
+ 1 6
= 1453 1454
refl 1452
law 1456
subst 1455 1180 1135 1192 1457
= 1 1453
addS 1180 1
law 1460
subst 1459 1452 1448 1461 1457
subst 1451 1452 1410 1458 1462
= 1445 121
+ 1439 1
+ 1197 5
= 1465 1466
+ 1169 5
+ 1468 1
+ 1325 5
= 1469 1470
all 1471
spec 29 47 281
spec 1472 1 1473
spec 1467 5 1474
refl 1443
law 1476
subst 1464 1442 1447 1475 1477
subst 1446 1448 1410 1463 1478
addS 48 5
law 1480
subst 1441 1443 1410 1479 1481
+ 1 110
= 1436 1483
refl 1434
law 1485
subst 1484 46 48 281 1486
subst 1437 1438 1410 1482 1487
mulS 6 1
law 1489
subst 1433 1434 1410 1488 1490
intro 1491
gen 1492
mp 1413 1431 1493
gen 1494
mp 51 1408 1495
intro 1496
* 39 121
= 1498 121
imp 44 1499
all 1500
* 39 0
= 1502 0
ind 44
mul0 39
law 1505
mp 1503 1504 1506
* 39 6
= 1508 1
+ 43 39
* 39 5
+ 1511 39
= 1512 1
+ 43 0
s 1514
+ 1511 0
s 1516
= 1517 1
s 43
s 1511
= 1520 121
refl 1519
law 1522
subst 1521 43 1 281 1523
= 1517 121
add0 43
law 1526
refl 1515
law 1528
subst 1525 1514 43 1527 1529
subst 1518 1519 121 1524 1530
addS 43 0
law 1532
subst 1513 1515 121 1531 1533
mulS 39 1
law 1535
subst 1509 1510 121 1534 1536
intro 1537
gen 1538
mp 1501 1507 1539
mp 45 1497 1540
intro 1541
* 5 39
= 1543 1
+ 1141 1
+ 1148 5
= 1546 1
= 1546 13
refl 1545
law 1549
subst 1548 1141 0 1153 1550
subst 1547 2 1 1128 1551
mulS 1 0
law 1553
subst 1544 1545 1 1552 1554
gen 1555
mp 42 1542 1556
intro 1557
* 0 121
= 1559 0
imp 37 1560
all 1561
* 0 0
= 1563 0
ind 37
mul0 0
law 1566
mp 1564 1565 1567
* 0 6
= 1569 1
+ 36 0
+ 1379 0
= 1572 1
add0 36
law 1574
subst 1573 36 0 281 1575
mulS 0 1
law 1577
subst 1570 1571 0 1576 1578
intro 1579
gen 1580
mp 1562 1568 1581
mp 38 1558 1582
intro 1583
+ 95 18
= 1585 1
+ 1228 5
= 1587 1
+ 1054 1
+ 17 95
+ 1590 1
+ 17 96
= 1591 1592
spec 1040 17 1041
spec 1593 1 1594
= 1587 13
spec 891 5 892
refl 19
law 1598
subst 1596 18 1054 1597 1599
subst 1588 1589 31 1595 1600
= 1 1587
+ 1228 1
+ 95 25
= 1603 1604
= 1009 987
all 1606
spec 23 17 281
spec 1607 5 1608
spec 1605 1 1609
subst 1602 19 20 1610 1599
subst 1586 19 31 1601 1611
gen 1612
gen 1613
gen 1614
mp 35 1584 1615
intro 1616
+ 17 13
+ 575 17
= 1 1619
spec 1607 1 1608
spec 1039 5 1621
refl 26
law 1623
subst 1620 26 1618 1622 1624
= 1585 96
refl 20
law 1627
subst 1626 8 13 1076 1628
subst 1586 1618 26 1625 1629
subst 1588 20 26 1630 1610
gen 1631
gen 1632
gen 1633
mp 30 1617 1634
intro 1635
+ 18 121
+ 17 1275
= 1637 1638
imp 21 1639
all 1640
+ 8 0
+ 5 630
= 1642 1643
ind 21
+ 18 0
= 1646 1
= 18 25
= 1 632
refl 630
law 1650
subst 1649 630 1 636 1651
refl 8
law 1653
subst 1648 1 630 1652 1654
add0 8
law 1656
subst 1647 8 1643 1655 1657
mp 1644 1645 1658
+ 1228 6
= 1660 1
s 19
s 1587
= 1663 1
s 20
s 1585
= 1666 1
+ 17 9
+ 95 1310
= 1669 96
= 1 1306
refl 1275
law 1672
subst 1671 1275 9 1360 1673
refl 1668
law 1675
subst 1670 9 1275 1674 1676
= 1 1669
addS 17 8
law 1679
subst 1678 1668 1665 1680 1676
subst 1667 1668 1638 1677 1681
= 1663 121
refl 1662
law 1684
subst 1683 19 20 281 1685
subst 1664 1665 1638 1682 1686
addS 18 1
law 1688
subst 1661 1662 1638 1687 1689
intro 1690
gen 1691
mp 1641 1659 1692
gen 1693
gen 1694
mp 24 1636 1695
intro 1696
+ 121 5
= 1275 1698
imp 14 1699
all 1700
= 630 2
ind 14
+ 0 5
= 1 1704
refl 2
law 1706
subst 1705 2 1 1128 1707
subst 1105 1 2 1708 636
mp 1702 1703 1709
= 1306 1
= 1310 1
s 13
+ 6 17
= 1 1714
spec 11 1 281
spec 10 5 1716
refl 1698
law 1718
subst 1715 1698 1713 1717 1719
= 1310 121
refl 9
law 1722
subst 1721 8 13 281 1723
subst 1712 1713 1698 1720 1724
subst 1711 9 1698 1725 1360
intro 1726
gen 1727
mp 1701 1710 1728
gen 1729
mp 16 1697 1730
intro 1731
+ 6 121
s 1275
= 1733 1734
imp 10 1735
all 1736
+ 121 0
= 1738 631
ind 10
+ 6 0
= 1741 1
subst 823 1 630 1652 848
add0 121
law 1744
subst 1742 121 631 1743 1745
mp 1739 1740 1746
+ 110 6
= 1748 1
s 7
+ 110 5
s 1751
= 1752 1
s 9
s 1310
= 1755 121
refl 1754
law 1757
subst 1756 9 1275 1674 1758
= 1752 121
refl 1750
law 1761
subst 1760 7 9 281 1762
subst 1753 1754 1734 1759 1763
addS 6 1
law 1765
subst 1749 1750 1734 1764 1766
intro 1767
gen 1768
mp 1737 1747 1769
gen 1770
mp 12 1732 1771
intro 1772
+ 0 121
= 1774 121
imp 3 1775
all 1776
+ 0 0
= 1778 0
ind 3
add0 0
law 1781
mp 1779 1780 1782
+ 0 6
= 1784 1
s 2
s 1704
= 1787 121
refl 1786
law 1789
subst 1788 2 1 281 1790
addS 0 1
law 1792
subst 1785 1786 121 1791 1793
intro 1794
gen 1795
mp 1777 1783 1796
mp 4 1773 1797"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 = n1) → (n4 = n2)) → ((((n0 = n1) → False) → (n4 = n3)) → False)) → False) → (((((n0 = n1) → (n5 = n2)) → ((((n0 = n1) → False) → (n5 = n3)) → False)) → False) → (n4 = n5))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = 0) → False)) → False) → (n1 = n0)) → ((((∀ n2 : Nat, (((0 + n2) = n0) → False)) → False) → (n1 = (Nat.succ n0))) → False)) → False) → (n1 = (Nat.succ n0))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ n0)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 = n1) → (n4 = n2)) ∧ (((n0 = n1) → False) → (n4 = n3))) → ((((n0 = n1) → (n5 = n2)) ∧ (((n0 = n1) → False) → (n5 = n3))) → (n4 = n5))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n2 = (Nat.succ n1)))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = (Nat.succ n1)))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = 0)) → (n1 = n0)) ∧ ((∃ n2 : Nat, ((0 + n2) = n0)) → (n1 = (Nat.succ n0)))) → (n1 = (Nat.succ n0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = n2)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (n3 = (Nat.succ n2)))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ n0)))))))))))))) :=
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
